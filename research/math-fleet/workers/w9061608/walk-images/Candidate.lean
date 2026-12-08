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
  unfold PackedBoard.bitSurvivors
  rw [b.diagram.guardedPre_eq]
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
    let (slot,k) := p.natural p.oldTree j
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
  (0x6af873e192ea567fa30c40 <<< 4008)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x626160504f4e4c888786181785844b838281, 0x100, 0x0, 0x0, 0x1020081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P06

namespace W402.LongestPath.Fixed.P07

private def page (_i : Nat) : Nat :=
  (0x763793a1eab14747b3b1a0d17f0b40cc780db3d662f79f53101c20 <<< 3880)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x62301d1c696160504e8d8c18176a514c8b8a4b898887868584838281, 0x1008102, 0x606, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  (0xde87e13842249ac9e7a739c93ade69b903e8a5b57a9c9977f2a8dee197f62a960b0bd15256a0 <<< 3792)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x6f6c6a614e4d30201d1c9190514f8f8e8d178c8b4b8a8969888786604c18858483528281, 0x20181, 0x505, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  (0x983690fea97ff92c3af62fc4abeb2fad40ca935df9d377ea576d7271c54e8b8c9050 <<< 3824)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d1e4f8d6b6968628c18508b8a52894c534b60881787868584838281, 0x1008102, 0x0, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  (0xa56931bf40407ad5011157c126b541e2d26c901148e5b1f6223af2bcd73fa8fa5c1b92ac874cbae29fb0aa8c5e75fab5effd97e6c0c35ff8386adf2c2dd5c030cd3346153c2f2ba6f8e415ff5575dc3b5b7c545557bc0fc3cc29f7cd07d6fc3049266260151356be3862f3cd98d85abe <<< 3200)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x73721f1e98636151503021976b699662954f949368534e4d201d549291908f4b188e8d8c8b8a8988174c8760868584838281, 0x104830002038281, 0x606, 0x3020181, 0x104038382028100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  (0xe7805bc32747f495a4ca1d1cacd3fdfa2a9f4959702b3153a699452d27459a7fbf45d12ffcd8e7e562eaa857d4e648899f2dd40b8570b7c32e421d62174ca496dc54f1ba76113894156cf731eb1d8649f6f76601709a5fcf5acd8ec373b7d8d806f2edc86ef358a3205525ac16c21d7eec5f584db68e9f7da3910e26c7f5edf8f5dfeb1c28be678ca9a5bf3454dc335c4070aeb30b74166818be2e4e33f8035256eb9aad8db8279d36184db49d06ab5a741236020644f5792f677bc181696bd33540 <<< 2544)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x6f656353231f6c9d9c4f9b1c699a625099986a514e1e1d97964b9561944d302221209354929190178f8e8d8c524c8b608a5589888718868584838281, 0x30182000281, 0x607, 0x2030181, 0x30102820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0xe3c20372579d1647a4984d2ec7a24bac58c984d2ec7a24df64aeabb173a1ae05755ae9ed8b734bb1e9f96326938bb5e8997db2d8b8fab755d702a9ff61f03ac3dbbb5789cba6abfe7cf2e97b572e9742f6bb1553f46d40763ec3027eab02b7aa5b1520dd0626b00efc802d24ceebd3e11dd01edd2d18419b81cfd0fc5e8e1e656d0f5bc4e4b322a4757e8ebd45281b131a63d4528d68d209751e8a1960afadabbc362634c6d65ed68d229759eb784440a05ee2c3367a8bc9be9b0b0f5fbcd8a1f6a61755c475b7be39f81050b7dd79c0a34a1a24181de281d1af7b3b6a59ef3d6cedf4c36bb781fbf3addbef5e052bd7deba91c29dd5eaa9615605612b878cc86f871e130b4106ff7f7b97125b550e2c1a163c1b06ec1bfdfdeb332fd8951b971628a2aaa16e5b0f9d0f4bbd6b3cd4d077362fa455b6361e742ced6eb7d1dfd533771912055b8f2c9596d8de8e87b09fcb0f6126c819c9001b4ae8df277707728e1279beedca9ac9ec895d3dc071577402beb332e26173bf8077545fe7ecfef72545842fe80254ab0850bfde82b1d55dc5d34ce137b16b242c9ce7c2acba5739cc14ced63092164156f0a693777078d705bfffc2f705bb9599705ffeb0531ba6785fd3448001a114ea0476377092aeec17ddffe17f6a705bb358a5dd82fff098698c14c6664d536c87393403694d1a054b380d957e3eef0bfb7e0b3ecccd723c (0xe6788468f8d8a6effa276419126e9a00 <<< 3968))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2f23a764a673715451a5226ba4241f1b726e686350a3204ba24f4da121a06f6a61551e9f9e4e1c6c9d9c9b9a99695298971d969562941893929117908f308e538d4c8c608b8a89568887868584838281, 0x301028300048281, 0x804058307820681, 0x20482030181, 0x401028382030081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402.LongestPath.Fixed.P13

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0xfdfc94b3a67bc4a94a57b56c755ead8f7670b617c6d738537da3694706af54eab8f7630ae16c6cf3d97684a9c7dc83e543cde378a5b9d94f83de734709f2e43b1db47d82b58e68aa6f13e214dffae73b18a6776f0ce1ac6b3cedecc3f0d5eb1d671eeb18670d6359e7b5ecc42f50f940e7611aa65fe003ed6df3ac5652cf07cdc6834caafb7b68f6d3e59a65fb05babcfef07587fb69e8166ad64b9edd558be89cfb866a7761346f6ce7b6b5b34e7d9fbb5cb7878ed573bd9ce79747e1c39c7f9fbc435d58fdc3b55cd979ed5be227ab7d0ed5739ed7f60eb868389f07b39e943a96add77dc3a96f7c431d59c8752dbeb46fca1ca8cf7d6998f7e1f9bfe4fe8937864de20de4ad4f499b9f1cfa68c9e95befbe4ccced271f72371bf2270049bf74e75befd9ac9db5fd7ecdf9379bf9efe7fb55cf8d4e7cb5202b76bab9c38bd97c1c4c9c3d53272bb0c54c9eab52d4c9bea709e9fdb9506bede85ed7be8f3b0e97723f923f2f34b1c367fc1741b8441db90695ad78d2ceb7a2775a5986f1ad033b61eac158c6916742d13bb8acc058dc4198283580867694d1c83ffe2d9390043e3c62e2b7b8837c1cbaf00599a1cb04d1833cf6c1ae74439735e3bdd7c498199d46b14cf37c7a18f8bc566e64778b98130de01af17307047fe42343f8b3f9310d01ffa7194485f1a99bb8e9cc311d32d59ced52a7afd837a609660ae759e93e (0xa7a19ef44a52659984baecd5e386e2efb49a498d3df4daf18fc34f3e095d2aeeef92a629de45ed83bb72870ade2f5e70b3a0e89ddeae0b050a0511043e098e03d5bc471c096749d13bbc2c142810497c4c1f19560052c5167c5752823203d73556f83e2281b8667c74c391bc7256554513b78f52a8f906b86dd6a13838e3b4833f8300ac1a7c563d57bec9cf567f3bd0377a8cc7aef142f1920e4a686d24af98784e0de3b150f464e1de9aa19a39c5bdb5536c3c6516abb38ed275e0081049679372aa2996706f94acfcd5fabbe5ab5108d0cb632d96be856c3642bf13fe7c16b1c9319b72bd50ed0e86a2814e944be2ba1a8356a60c186f6abd46a2a3d036e751f60ded46a7e8a355ed46a28ded46addea19c68eabfddbd36b4f53babaea86a92d3046b25fcdbdb6b4fe65e6963f14a9de09d8a1e8e0175b44ee33c703507a400ef0f6a358d80df86350006ad2d9496f3df2bcd541df46aeaf29fbfdadb2d36aebf9beceeb781c8e06a0ae5d6d50bb751c0d40299f6c5b4686992be39e1e6be74eac5afcb6276aea1a1c0d455e2eb4f990ed5d470358e24a09266db06f1a24af8c7879c7e67d4c486872381a8abcde2d53c5675b36ed9e68a7ecba455d2f5d2fda5dc30c8d6ccb72cd330 <<< 424))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x71256867ac197c756bab632faa7372a9504b1f551b6aa8a71c24a67051a5a422a369564d206ca2a1a09f4f4e1e6f9e231d619d9c539b9a999854974c969562522194939291908f308e178d8c8b8a608988875718868584838281, 0x402030182008381, 0x409088382068107, 0x70605850484038382028101, 0x1050284038382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 2 (branch 1 0x6766e7f35d5ea518f39f59f5a3fdca9da3b67cb77b8a29685aebc5758d63f3b039f59f5a3fdc8ca9da3b67c8cb772d0b5fb05a61494e378c6af519879d839ef1e35b07ddffc6c5e90029a440bbbf3bf779788a60ba9acbbeb465d007de2ea3fd78bacbacb4873af298f288bf61f632d4c75d75ee16f12e2fd8753b96ebaf3af3e8ba92d11e78ba9af2235e75e73c65d26752983bcbe54832bce34c3a54f968f8bf39ea65d115a014d06934136dd0a477e7330f56f433fdcc8e19c43e6333ef309895a5caa58573e83e847fb989c23867ccbb9702e3f03c52aaeb696e95b3c685d04ea7798d305d65df5e502e7218a6d682155a85cbef339a057cf14d12ed4bfbf982eaf7a703e6e1e62e8a2b2c2654c432e46e21eeb4ae65dcb9541bcf60962abec59571b56aec7ecb0e8857bcdea2057e5431c63fbda729824a79f6169e6df50c6cbd63dedd1b2b114ba6910383fbdeb9d114f1748baf3bfd82c46bed79576263a4463a85af837fa2bf638cc78ba9af18ea03be308e36a55e06e5c9252dd2efd1963dd8c5cde7697deb1a06fd2f7aa0bdfac7e9569eca8d09a13639c0efa2865a8c71bba838328e991c558f8ef65777651588b1fac4b5ee57f5e5ed5c398b1f1ddcaf2b8b973e2c72b6ef3052bb6175908f96994d2a185995b69ad3c58fb6d35b67279163e69579cfcba93499bb16423e5a64b2da54abc7567aed1a95c79c75 0x18e355e06b531cebb4537d4a6fd09677158afac8fd6a83b18536f31ef6845b522b18553eb1571a6bcec3da9147aa537e77faf71ea9e616c8856a8c603c50ec61dea9174c7cc7671baa2dded27ec481dd36a38f469f28575569e51a7ca15d72d5fd2e9acaf6b4bddcaf7ea53d37cfca38f4baef1abcfcb4f294d41564353ceebce9aaab20b8dd8a8d17d3a4f36a4e767fe29de794356814fcec779506e78afdf0fcec7f5973467fe6dcf2bc1edcf76777e7bb7d7f223da01cad448ecd779ef385b8f5bc8d5eb9761a4ea5ade1a5362b548f55c6844dd7854b03dd2d2350d9adbc73745abded47eccb47b8da91464fdf5caa55228c9eae917ba45015ef7beccb7e0c4a4af76ebd7648e8db7c7f1e69212d6cf1fdd8e978b8f89fdb6f36d8db77377319a03a49a50a78b9402cf89edb5bf99d79fa29ca0d1cf07a5bc3d9799d701ca8bdab3e2eb59749ce028a2ed5bfbcfabd50e239e0f4a787b2e739e03896f3e3eddd455ccf0754e2b2e132e109c5e765a7152f7942a2f0bc614f4052422628713e6332c1044862e2ffa11f7c0729e687a87339c3af14989e1f87d8289e3a50acbeeb96cbebd3405c170e7055262e2fece09ce02c620904819b822ff6bd772e8a3fa8738600fda7d15ad9c0b8090528ebc16310e5a309b58fa1a898f941e1e2345c6970a1c2927c7dfd473013c55f77a2ba3c9ed4984ce7587e9725dfeb8581c4) (branch 3 0x44dfa78027e4277f83751a93be81bf2ebd078bb4080d48eb4545ddadb34868c78abf9ed4fc3aaa7e1b15de30fec47ff80d7ac3a14ffddabdbdff7a37b1bc3338e727aab5a488388378a773a92052073cd6e4033278d7a9fc79ec902a3b6f4378e7c55ccff509b5ea5ea9a47f57d287e36e4ee5eecf7695b19a86d1efbc9c5ca2fb7de5fe5b8e123285bff32edc8dcc92707af2bc3dc91d723924e0cbe5f0869e4153cb85c9065cf07af2bc3dc927065f2f859b1e3cbc5ffc0ee1612e1f7cbbfb9030207de279b82492ee218703d79d5fbb07fe2ccbe178868936deee03d78a4c71c4f32f87d14596702ddea2e024bc83450b9a8e06aebd0dddcc9ef5c4f7f7a48177781c24ea128c048ef8ba8126da53c526ff2f80b82edfaef9997c383e8bbfbd9c0b8092cd9be6945df9f53a9aaffd297fddd95f848f7d04ea2197a5131bbe6608f1df997a527aec197c032da65f61e857fc5ccb984ca729e932e6139c048128bb80d22df3488c273809e6dbccb6df0fde9205fe103bb07e761e90889a115e67317fe61408f2dddc778deb8443afd8ae4758697248e570b36af800f894dc92c37c2ee9185b750d7824982f6ee9dda1af24c82f02f55bb4bf9ca921de40b8360b00b36040c2646bb85ad1e5e5f2b6ddc59af37cb9af34e611c2ae0ffc8d71ef17a3429270bc0bc4ebc26dcf2877edc91e5f7f7bca88fe1ee943c1e5f771b9db (0x3a56d662b5524ae0e167bda2c6f2e0df4df2e6492b927062f1797c20e14ae96bdf17e2e62f0daba78bf63f6397c2d7b18bf5e5537c2ccbd58d80385fc1a1ced3cf1785e02e0b865ce7a98b32f2498b53178bc0249b475e789bde3fef2ed6421240dc22d313905c0e43958b20b2176d775a00d352480b86e73454fa137fe2cb5ba36bb5a291effc0dd26783c5ecf3b2e66bbda8c8e343669fc2fdefc6fe6f7cbe1172fd102ba7bbd7261f5fc4b97c2d7b177d874fe2de8a96b54cd2ca71f3cbc5b5a85dd432e1f58207a7a0cd0c5e5efc0da8d170e16a9ea31665f34cbe19a0203ffd1af7aef5ade913e2ade9f2492edee721ebc124f2f105be683d7e4bcd1bef93146e6910f5e59298b972fcddf77134664a3e691c3b5be803838d31c60575e9d6668dbb1d9a62f00a048024611047ec57f5656baf4fab99f42d42157b7f599c083761948c22e699a62d6134cd306dcdadbbe116cd3f6b1734ce31d9a62f09a45c3c5858bce334c2f4d8b36317970c024a1508fec56dacaf420c9766d1eb2f178ac76698bcbcfe692430e55165e2f34c5df9b177d8b360360cc390dc23fb15b2b2bf6bed9abb15cae2b38cd31797888e8b97860100910621240a0460cfff838bf0be34d9936cca36538c0b06a1903c1c1c028180 <<< 352)))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x706e677175aead74ac736856ab2faa6b6aa952634b26a8724c25542257202362a7a6691e51a524536150a41f4f6f4da31c1ba2a1a09f9e1d9d219c9b9a9955986c974e9695949318309291908f8e8d178c8b8a6089588887868584838281, 0x5010284048303008281, 0x9040584088306828107, 0x60705858404028382038101, 0x5018402830382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 4 (branch 2 (branch 1 0x2391a06e245feeaa4669704cc74e6a2d4025d7e050253eff140a80ac706084a129df06784977e0b3177de9c3f5e0fbde9c130449223852963e64e09a2cb813093e2af00a00a4505790f92049c4a4587a903af21fc3e0a5839e7fcf3b613ff318e79fe6c1ddd79ef03a3d70aa5cf5863caf55340f30613c06568e9cc01504e19a7f3a9cf255a4ac58a943a4d707f954851d2668079641548f9e0ab2a328071f98077974a2cbba4cb2fb2953ea4d0df52b8e0ab3fcaf7bdae134f155903d3aad2e285734a5d66821d292d3137c83ab46b3e5bbdf4976f30361474c4d79a8ff706cee15a18f304b2965f64f2a7d4fa89815b9d20eba2f923cd3d1d23e8b1ddc1777494c79294fa925bbeeae1ce184c19feb87dc75c984335f9d876c73b2ff7570df7a7d19bc4d2bc1c2bce06b5e3c50db6281b81c0e0a914e26b8f8c4e1462a8d4e3a8d4b09a1270d3397035136c503703814184aa7136138161229c784d0942d51ebd5e3b60b842fa5e767af578f0b5972c39e0c526fce1efac31d367e71927c28ebeae0f1649e428ebe69e5d5ead259572952b4cf8e0db3c9bfd8329c31f5e70da522e4753283de9d32363a951e4df0a3ea849cf83f1f2c87ac070e044b49a8fc786c7c5b9ad1c30c79824e938770d620d5a57bd1f186b94be30ad395f9e27927bfd1d7b09838f529f19adc4ad712ea3ab3d2e0f51be8bb2a87c78fbe891c29e3 0x952b4ad0f0d373f1e18652a71e8f2e4e951d38382970a3f1fc609ce77e1b0cb29f871e5dad52ebd851aeaf1f083020034bb5ea5d7a6c6bdaf52ea070713e14813c40dfa7a04e42e0e7c06f282d68d1fb10c5dfd8a2ac24d1d61ac5e01e7ea139e2fcf7c1a208838840ab1c7586b1618c675681c3999a6c03b54247af9e3367fa781479a19fafaeb3a6bc68f61b8318672c3161fe11104424428558ab19648eb1e191b81715028e10d1907fec5e3fd8d20c828eb196284341e5fd7c5254fa571f8a4c220f2feb95162fb143a384367e44e33fd919ed58be26d328e3ca7fac5f383cdcfd65cb990cb14ca3cba54da18ae3eb17ec50d1f709593219b9fb07974a9ea1eeee29d66390df632ee281c213fd8f3c1c313f7583c09f0c4cb043dc68c2fb20629640eb2164f0273ee24d87a09dc252c51f551c6054d818a86118c71e95c26c35559194fd4de865c30cc499cb9f083a4ab7a0d854b147db24927ea6ad8a83de0e977db9f9d60ee0f3c51c2a91e5df4a73cb9f8f0f249e8eb01aacb026e1eb83ac0e15a6a9c11cc564d46b256970f360eb192656e347334758f2b4a01f7f717851495be5450bd912b192854f1fd893738783d2b07a5c651e5d2a6fcc53f1e1e70d1ed1c274fb7321a13990d09cf4328643494ead36604ff760c0247582aeaafff63c495c761eb8f12576782f3874e4f339e4c230965c3a7efb25f264db58a) (branch 3 0xdbecb0e75823bc3edfa521f60c11d60676311d407c1c77e18d3e978cf84ac64a165812658c86e29ef613f0993e86aefb429626cea2582ba0c1b070d73e583e6f1cebbb84a58f0ed68ea21dcfcea258205c3a6e167510ef86cf0ebaef3cea25d1e1143b5a35ca2862c211cfb35ea284239e5b9b755c21842de2782f941081b05c512b9754a163fe9a2b34190d2eac929be81db4d27b9f2ff6352e4fb7143218f8b9f1e29f436006fb1a97cb48990df43714e28c1ea54d6aa5db80506fe0360e3ced59ca8eb3a7c751df54bdf94ad9fa7cef477e03bd9fa6a1e53466fa337f1c6048576e770e2a1a3b3f4f50ad51aec7db7e52da90e34767e9cdea0ab139071e76c36df051e6f51ee1cdec2a36094cf4752077cfbf1c3d1dc22837ec3a3cef554720e3be4dee1cdf1d476852cf851db4568f8f1dec3a3863476d12ba3c71986dea5d13309bf8ec3156577d4cdf3b613963eadb14bd8546da14bda5c2d674eb8871d826ccc038ec1367df670d8df8a0da9c38ec1366a55c89105e8554685b563ced3fa01d253140a3c2cf46aab8e9329e2584ba4ab82f55a95a558f3b4fe8074c5028f0b3d6955bc74caad3c67cebb1f4c3e4c4562bf5d5a71d474ae3cdeff77d5ac0fdd5ac9a0b05cfe3fdd59a62702b8f9f9701fee1dca56133f3fa8f739ed6a25fdce6ceeeb8f97253c61b6d607dfdc92ee2b8e920ff24ee52b099f9fd4793cf 0x6b800bf93cd9dd25f24e1b6d6507bf922cadcd9cebfc9c8b13a775061fcf6cc041fdc78f6f15e8f5ae29e5ef5a1ee929b4af468d6ef443af30d47afd3ca28575c5387b5e894ad2e0ff3a56698bce8f15eeda155574cf31ec28c0749bf0d3afae29e630e9ce91758116e798f78e6755a7db09478b1708a8991dddb09db98bc2760ef379af145d19d2bf0f744f8b01c83c1c05568eac5785ee7cf85667e250ab2a00f3b3bf15567103c5695f9acbb8ea578bc773589ecba9770bb65e97a3e15ca786927cd8b2c701f0ff45ebcfce53c34ec5d2948081f9b394f0d24f8f29e2b3c7bc8a4c8dabab5e30ff2d40e1d30956e614f9fa4e749bc8bc9bf7d002e136e9f547773c5d8771d196d5db3bbdbf231c751f7a6a6582a2a49c172959a62971f1cd667394acd23fbcae72999e28f28aafbc51eacc582e52b34c5cf41e90015ca786926be9f7dc738efd22b94f0d24d72a022d62c409ca7869e9df31e6835709fb94f0d24fae3ca28fee53c34e7e1eb7d581cf13d6a82d9ab29e1a5ac5eed73eae3422eae2f9a3b5ffb593e45e6ff726a452a9d5aaf576a6e4da7a994896b86a3960649cbfc6ff192469e858d84ed5b6e9af59d7871f83da70fa63261da63c6dfe71b0c26ee9f4fd5f6297e7831440ca4eb5213276627e580001f5dfc60159fd2772657b0d960161c71cba9099163003edfb0108c7dfec6c5862f6000290ac9fd89f)) (branch 6 (branch 5 0xe002a909921810c757f6080290ac82a909921743195f67e6b9cacdd7b35876627e580001fe300ccf0b72bc4fbf82c38e397d9ec16301c6dfb0107c7dfe9f1616f601f6cdcafec5ff01d9ac21810c656f609f6cdca1766b085d09d5b672e11fefecfbaaf829e17d6d983fb3fdfd86eb0b6761002011d4e0c2d3ce9593d33c16685d7142ff4fa66b9d9d5cf95da29d32f47ec53abfd7e99ab35a4d16f9e77f87e1f801d361f8347d81877ef00758a0ab962ac6ec13f15602c55758dffc07f4fa4fc1a3d62cfd7c962f60180c3903fc05fd8d627f60987fc82bfb03d8be7ac058a9f67cc11e7f48c31a1fd8bf8344158bd820c2ac658b604341ff639e76e43e79ff8444c13fd8f8b367f45cd6ce29acf6459fb072b89805d809db88e5ee4021d980583cfb02273f4982fac6fa2c1dc928afff2182a1ecacf6d92c81fb23268fd8317877d1767b1b4c3bac405dff058f5ac65914863ce379f373ff0e8e6e9b763cb206505598b3567d9eb4a811b9cde7c73db3db71d59d9253f61b94a9f383c7077fc22337e94cb32ccddf0b433bea7ee33bf773c01ae6fa7a6b82cba8ef9a4933ffadf66d8c8323d097d5597f89c6be64719d394fbacaf3ee4293d0aacb8646ea21b666a1f6624dac7dc9c066eb30108fd2503de7c6cf8541ce576ea04c5959d195862d9d99bbf719c20cf3f3fab565acc0619d0cdff933f6c9527b3acb599fb106 0x1a5d967b32bcf3d5ab3218d61ecf015b0c6b1e02b6cd335cd0fb3ac486369cf3f3ce155ab2f71130b3d8cb30a9cd1d3d63ec9e574fd279b09fb2cdee2cdee5cdd315ab3162d86b69c2f40f1907d932f5e3c0469f08d3f0f9bcfd3e7ee3e38fb612893f71b1dd3f7069f71a1c99286aa7d8b3543857ec4ade99aa19a7653e333532d42d56fe5ec5dc8b4333e4e78003fcbc61774302ad57d9f7b916866a01f7f978c2ee4e055b609f3916866db377daffaf9bbe6e756cd9177cd476b23efba6e2902c35f74003f971c3ee2f8bd25e7e2d02965a752180b9131fae7d95eaceb987633930bfd4fdc674c3f9b1fa6967e3a0399ba5af140c33c11e822b32122cbfcd58031fed88b0164e6cf3f585c9c8c3dca631888b0336767d7dd4002ff334502e4e5e7eb30f7272ecff0005df59e662681ab1613a93f38675924e85829f272013a1e60ac310164fb23345393a06fa09fb87aec78acb1a3a3742db727a73c5ec168a7c224b580a7373acfbba7727551f7c718dd187ddb8dde9d99bc65e3646364e35e4b6859962659396650bb2c7c9f1db4871dacc246b22b5dd5877f4087cf8bfe6771b7ebf340426a7f75d1cf67f3f279753abc99fbf84dfbfb153c97f60182bffc055f0993fb2febfac4498679dbff15faf9ebb368cba9b664b3bf84df17b00e3fc061329fb2febfacd278edd1f9cbb3f4a5e6ebfac0d9f3cd57f731cee40bf) (branch 7 0xac20068dc6fde2dfbc6a63c2dfdbf66b9d980df93c8e1bf7f2a04b9fe97343f65fd6761615fa8887c6f013fd8fdfd211121a20ac7ecbfafeb36ecbe6e2bf3d9bf627ea3cfa1fd1fffbbf81ecbfafeb03cff45dfcc45fd67383efdfc7efebfa91279c9f677f6fc83ee24dd053adfda7fbb237ed5bfb4afebfaccddcd1e5d66e6c46fd89f62152b47ebf3c38e9e5fa97f59fb072adcdd9a97f59dfd360f3ff641e79f9ed7f3d9ce0f3dcdc6fcfbf53694d7f5951df9edf907d25372940cddcf7ea646216ef18fd393ebf3f357aea571b37fb9fda5ed4b2c64fae7d672af75fee9fad963fdfd67b44a8f3faf369d67c34a6b1feef3f492b0455dd68d3f9689ffd897f32d4fe3f837f5fd666ef6aee298b7ec4bad1b0afdcd1e9fdbf446fd3cc34f2adecefedd49bdca9bdfb131bf53fa98b11655fd672bae7c0dd05fae324df5e59beca281d0a077f79ec635292f2489829a943ce0dfd7f73b3dfd669407f8fbe9abfe3444acdb31816fe2a9d1b839adfbadceb155e8dfa962ac06e34ef7f0f7f6d597dfe6a276b13df6babe3debefdef21f7f7dbf669ecc6b627cb47df220f25d25ed4af7f59911f6c234b3f778d27a6ca975f5f9164ec337680ef5c297c52002b90fb353fbedc762abd97cf1bf02f37fe03b5df8c6c0c7479d301e3869d75e8812ca42735e294ca30cf22ca882ad4f7c884caf6dd7cad8802c5f7c884eac4e533 (branch 8 0x5e6ff76b50cc2b8ec3d7f38d471c79af48f960e7818befb232f32b72be5d172b72bca06d378dad8fb72a8a04d47e3a6c757ab7d831de093383d071726fbec82882772bf2c08eec2211a9e96f5809f468ce0630960daec61afeb32c5cafc55804e0765aed77f588a401e7f61b82f7ef24f82e2c6037ef3dfd6155d68f3fb0dc2e0e36bbfacd5cf4dcf1c5e94dabc1d99bb49fd5d8fea71da49627ee1ffe59b869f6ba6b0f66b6ae52cdd2cbfaf2a1e8f3fb0bd35dfd67ec1cad94d7d96bbfacec7a6bb5d96b03d78b4d74feb5d8f4d74feb5dfd67ae2a5fd1e05cbf6ba6ba62bad6c3535daf376af35abc695595fac883feedfb5fabc86af331bf46811103640d5e5cacf19f888dfb57eafde744aaff2d149c02e52f304520bfefacbfb25ec08963677462aef2d0de6afd36be8fd5885381c47dd2c82c8105c3eb3d047dc81645dc7cb4686ff746249ef2fb66bb1d9abe9e4bc73f74ac0f2d0ab539ae31b1bfcff5e3eec7e711bc2ef3bdefe0f4bb17ec26e9416fd4747168018baba7b5c5c5880e2c6518b1c32c0cafcacb5dfd625afbe7b9e701401168179f9e21d3fd9bb95afdbf5f6bbfacd5cf6fd3dc8b47579bcb0351e6ed7668a704023ea3c5abf1768b5fb2b4cd000b1c6f720fb1a8c5a68efeb5d9b9f97e04e79bfbfad764c3d1f7e55b0a3ed8d945b0441e7f7f76ba68a6bed76bbfb7572fc73cfed7daed766fdfbe (0xd1ec02a3d35dae3c0bcfefeed74d74feb5dfdb8b97973cfed74feb5dfdabcd7b3ca9e67aa35693613f12b2eb2b63cd16ed5ebed8d650342deacd5f266e5dac7dd2c82c87d0fa89390be2eb3b2fb001d8656156589858959e96be8544c9b35a9758096be5193311b56dd57169724643e55d94ebb442becefeed1dd74a0771c3b2703d3fe7fa357938c56016c665552f6bff2357641745e36bb234857ec081141857dfd4eb817f53215e5f6e3c653afd9575da2feb3defb27d6fbcf30d4a4cc484ac940537a5532369cd715d99b5d87a7aaeb4df4aa64b47bdda161d3ac24cd6a5a42aed16bbf9d22d16655e4bcbee7dd5768dae7b5492ba17c969175e33afeb1208d5e2ba42ad65939775da2c484b41d7e755a92e4b3513da4f4d46c949725a0cb3a92d1668c559686dd22e4baed765afd85ec1f41ef0d4a4b890944df8aa145af8aeccdae8e35843f8fba12d22d16b74245a2cca4c9797d62591a805d2d22d5725d768b5d8ac485f2305f9d2ed5725a2cdc59edfa7b49eb5dfdec3f687aef47ef0d4a4b8909f89bc8257c46a8575f25dff725d768b5dfc98ab4b5f21d7c97725a2d7eefb33d89ec8f7bef1d7d7fdd76bbf9a445a6ffb55d768b5dfc4f08e6fb3bfbb5f68c7e363db8f96fbee7a2f3fd3fa4f2bdffba0 <<< 336)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x65647d767467b877b7b6197a79b568b4b37570b2636eb16b57b073af4b71ae1c5150271bad546f53acab6a2faa72a92062a8241ea761a623a54e4d26a44f4c1f52a369a2a117a09f9e9d219c9b1d9a6c22999897585625559695309418939291908f8e8d8c8b8a8959608887868584838281, 0x2018405830403008281, 0x4030a8605858409070608838281, 0x103070806850584830402828681, 0x2010384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 7 (branch 3 (branch 1 0xd4750836a1d691d14bbf4c454e88f50e966a553d5168ad94d60d860b57c9e846c15c358bad91767417aec14c41c5e2b2270498f6ccc817699e6bec6a69cf3e4b5d5bc2343e894c3913dae6af294d116429f0f0e695e5b0fa0f495094bc34f6929f952e14f92c3e77a3a367c2b0f99e7f84f9283e15d334e8285d4a95179ab310959bf70de22eb73cd7d6296f20f92bb5680621f2d4a7865e52758a4d5f27cda3253a5527e1fcca9cfc2f91e1b74d07d13b7cf50df01b3a351caa163e8a5bf9d448a60f4557c36635ace02efa34f45cf7ac7a3b96dc77a2d4689b3954405b00b2f94ab01cb2fb152aa856a2a52a92ad3a3d4556751e4fea20e8a9d2ff2a56ad4a55255a751559f9322940ff558d7516ea81fe56ad15910520affb900fd6bd105e75559f5039645c3fbd1c39955a07ce4580e8f4ba2b6353fde8a2b9800c1a8bfabdfbfa446f43ea072e1fde8e609df07a9cdeabfbd155e5fe56af0d4d59eb73fcbd5e94cd82ec51a04ebac1980ba2f06c7e64ad54b34b44ec363cfd14983fd56ac8c81c6ab1a8b4bd1fee87fef47ea07de5873755b3f9a2bc20eb0eecb38b823d45acd1ac4f6d101424cfceb259746c0e8f56567979f9c7d63a3d63e684665590747a8e32e579d6ff40e7e1e467a5f43f919c8a73d16b2c2af9fe9331a4e7d1043a41e8b61f2733f47a2f939bd1733f07a2e7be07d63d5792e7c1e8b58a579d50 (branch 2 0x277835545b0e7fe0f61cf7c1e8f56ef472d03bd16c3504287d6a7fe1b07fd5ed25f7bc92de897d429625682d0d52976ad0a5f519ce856a3ccae4add5a356a4afa8aa4ea2abcbaecea2abcdf33673e15d4b5682c5d6a97179af318961bf72bc45da679afb1a9a730f92d756c08d0f9ea5bca5e52b58e4d5f37d255255a5727e5fa3adcfc8f33cadd483feaf68b129eb5282f3aaabac2abb3e8b52e759fdf91fd22d071b0a857cbcc6a27046f26b3fea8cf7d9dea9dcb5cfff3d45668af3eb5dff170fd7effbe61ffe2b42168b06bb1babfaad5b25992d52e13adafb1d9acf9d6fa4fd841f5b4f9af552dd2e13b3e763f4d23407c3fde88d45fd5b6f87ec3f866dc61cf7a07fef45fefff8b861b1b68dcef8ebe9bebffdb1d2b3fd7fd567f9ffbc8f77f4c554d3553cd370a42ab4dab370aad45779fe79ffec1eaf4e47c5b2f685a2ced76cb68467bc06f7e7de49279db5dffe179e47d9fefffaaad27e20a1a4ffdac7d13b7f5569ccf000ff7d55a55cdf77507ffabdffa07af7aab55b5760fac09789bd3225e20117beffa12e507b79121397a4c708712217c9444ee5e16889b5838d5bc178ef2243243a778ef25e6cef05e1bc578fdcbb01e79614bd8065490fcbc1cbe850a84284a6ade848948a4ef374b52bd39de4bcdee7f7413dfc37c0b634986fb393b3ef4be8554854884fa5b95e7cfdc92364cf851b804f1ae5b91b8a 0x777bf677b28b0727fd0f44c84b2cf836c02979653eb50a9d28426ad96f25e74884894fafab5e8cecb793d4fb9dfd6fed81f5ba721f7c0385bb858cbee222912ade748848a4ef45e9ced36fbc9ee7dc2c1f5f608e489e1cf9de74453dc7d7ce41707fbf7c77c55246403937d09ac7cf71b9ca3b0a3e244921d123c3bd0242e7f9357b2cd0f0cef7df1be44c1ffab2f7f578731707d7291838d5647390967d84fcb93f843c86270d9bdecfeaf659a89480790d246d67260e5efeaf3e8fa470ecdc983ec2bfb8b73bd99df42707bd99b2b9b93e5ebe0ab8a473b925be1bd97c7641f0decbe3d1748f7c43c6483ecf27ef638866f5fb97c41846c0925f995db9ad24b737b6489f92431c86e776c3c48fb8c7e09fa1bf77fb3bed7e6fd6c2f9e59cc249ffee54437f732a90e94404ef2dffcefddfef73130e8fa4725a6d21fe1261bd8c2e126c8c38497ce90279ebfe4b108f468caeeeb0ee1b23e11a3eaf9f79521921d3f4344bcd9d13dca8c3a0e91e44a0f5f855eba6c3d33268c73d790dfe84bf4da22c7aa97e90c9fa1e877fbcb9d9ba6fa3d76ec81b7bc17e3346f39bffbf3920c0d793ea92189f370877968c81ecbf07feb4c9763efebc39a401127d3b7e779adbf8083d97e0fcc964c53cef3121dda8c7de9ce41507b4ecfc3ee72747cdc57507fbde4c6f4874c9a3c823391f76efcbfcef77ab98d246d6725783fdebffab)) (branch 5 (branch 4 0xc39f4fd23e7be0f7dddf67bb7187de210573efc8aff79d014f5f622477d98fbe4c897fbe93d087ff193bea2cfd15edbde4f3c9df1089e6195ea93bdf9f5756461d6748fea8fe7afb173d6d3cfd148ec1ef0f7a123be193ad47c1ecb61c1dfadcfd7e983d96c39be62e0f6db53da5e4ebda2fba9d3d7d8af4e8ef938a36399118fff1d9b9ef3a38ff6399d2645a622f661567e82d56bd9cfdfb61bd3dedb0f85cf4c3f83f3ac24e3e1732767b1df7f0b9e94cf44f0b9e9cf62f78e7e80f93fbc732deb34b99fb3d9fbcc2332dacf9bfbc4bcf5f62cda6f78e7fe3a5e5f790f395783d96c23318e760ff07f7567a523fbab3d2d47eeb08ccfbb51f37b2e6962f47afb15a55f71fbf3d567d22b0ddf513b97f4a26ca8f62b4f716c39fa9279e8f5f693da7329f2b3f0fea6c7a3407a3d7f959f87fea9e8f5fe5667c1e8f9846fa73d1ebed3eeccfd49eac9e8f5feecccbb70d3a47a3d7e6d39f0e4f48f47cf7bea7b46f07be1eec3f9e8f5f6252af7ae7e1ea4b27a3e7e1f7bd67ad7b45f1df9e8f5f69cfc3fa9fe0d551ed3eeccf4972e549cad11aba3fb9f3f0ed6596b95733a3dc8d753a3d7de9b4d836afa7ad2217f9a3651f08e469b4fcec6ff5e5e7309d1f5ff21e85e4e5e969a35f2767643e4f835cc5d9ec8ebfa395afcd1508be147d3cd7be1974f391af747ddf0c9d64f9aab42f63d1b7cecafadb2ae6b897a7a39ffe 0x87bbfa68146767b45a80cbdc2e48ee8381b4cecff38eabd2d1cfff43ddfd340a33b45a808bdc2c891cb27190d33a4f9abf48b27d3fe42ad4e5ec7a78cef7f63676a2f70b2447d2cb526746decd2ef5dcdcbd955592e5e17cfd02bf9e77b3aab27cb8709d7b9bf9c3ef2f84ffcdcdfd7dff5c88fd56eeee8dbda5b412fd54a70f6519eecd64b6cdfb95927cacb793bd95cfffaeb7d34fb6d74699e7acbb72e4c8de53b2dab6bda390a17b9afb0eb0184d0584bca076f98e4844edb78f3b7de1bc5bbecfae6cbc800176fc131f65e1676fbc3fde821280b3eb9bce4059cbd6dfc1b1f65e11740e20b779742a7becf6f72d73db6f0af91967f9f3b97658e5d02ddf67fae4db658ef615d926e6f0fd6cec7cfc0b00b5be366f3de6e6f0ecbae3fdd7b9bc3b352f58753bfd797b352192ae680d0173c1f01c3873b7de1bc5a739b583e65938c0299dbfeb63fb601daf3a08529bceee1c7ac2aac8731b9c21d39f875eb0ac1f3e7649bf72724de4f3bac2ee5db97264076bcec5e9bceee1da68ff2a7de5f04beb96147583e7bc9e777d75bff34de7770ed3f5f7fd7223bc9e7727a73d1f3fa9f649aaa3d86a36acafa3aea10b9ab75b00660b72025c2fcebeb09e7fb3fb34f3073fd6338ab69ad80330e75ff557fef22ddad803399fda79d7feb55a1736430cebd760abcf66b044030e1970e2cef100fb39e7b088bd99354f3d8850e6) (branch 6 0x45579ec4012cb33bc2afe095a81beba0133bc7ce1bda12c4a6622f3af00ab16bd7acbf3bc80b5f3cda55b90df640686766fecbe124c9b12e11721bf4cd3982c9c845c5e5f9fcdd569ef3af9776cff9f77497765b5dcd2e41003eb19e75cf367cbf9004fac65f3dc94a22f573ad7ac5917ab9d6370dc0e9dcbe7e0d2ade75abfd97c349902211d9ce3767cbc91c9c155f3f2efdcafcf6a7bd34e8ed24eb9f8d0509e6d5d5ceba3ed5169b2d86bec4d851b6b2b05aaa2894f6eb6d753555fa8486a56a475447f578fe2f7642fd76ed9b17097d388c92793bfa22287b279139f17bb0be5822c776f08fc3fc05ed332e1d9ac5edf03fbb784442023a962f7677080bdda4844752c1009c6265ea674e39066b360d962793969cd94dc2259b0753329d9c6cccab0d4ce9b4e39074bbb53cd5ca14accdb0271499525d856b32eff2072157db9bf0e0501a99a96183915a99a9c780ce043533a7d37aac729bd4cd4ac9666536a99d3e8bd5fb96cd8e4b3a99a94ea674fa9f5d628d295679af97e7ddb1c83359b06fa5b873653a59b0773329e1c6cccaf0f4176b5639076bbc53fd5cc152ccdbfa032b4b10b9665c0e79afbc0a03cfcdbab3e485e7e6dabac3810f3eedea7d06394c79eacb269995e7ddbd17aef725831c963cf564f9f76f55ee0b0462b10747f0f6354694edc4e925176d6231fb367d8d630b5cf62164e8fa34bfece8fe 0xecc1d1ffe360d1ba5edaf9f4bdb5b09a3041d890aeacee35e5c6edb248ec1ec4afa6cb7709822ec49becf697edb236f60b15ab074e3bc422f1eff974da0489fc174a0b13f838090dc1325176cbcf0fa4907221b5de4bcb8e53cbc1332b782f25af1c9789de0bcb6b8cde220791286d284465d5973f8713cdb09fc582178d8e52ec8a13a6655c38039c3a635e0bcf5b8e4ae9894dc3a01b7a2b6322b81c79122408942625c50de8c7284cccade7bd18e4884ef3c6dc441c5b0c8cac63144e73fc893f1a560f3654e31f83912319b61f351294c45c4915d5598fe04caab3f9660420a77f95578e8d20bce476c9fa83f106a392bec12f60f5d4b8e33fe2ff53612f9128dc445c250e89de2f123f827dc9d4d41d10a0adebbdb7bb1c9189decbc97ae3053376e1738b893e09594a171464ffab6343ae376748d2b0e976928e83bc62681c7e18d210cfb68f8d88d85e457dd731234b93787db27cbc765790ef460e4ec1fbe0e4fded77edb20bce46563792f7bde40efec1680c7dbff027fb9803a9a42f4e5769e3514661e50e893f274a23147c3b49ed3c7e9e9df08dff3f756bbeea4e31d161a6cc76dc6727f0c6179c8affe0fb6c8ed904b955547f4c03819320a1cf918ff42415d21517af42dd595887a0bc87dce14f6ba77780a841fe08471ed740f51fcab0fba7ddf192adc7911bf4eb4d45f550af777bd6625c3a58aa8beb2b))) (branch 10 (branch 8 0x11b958c1e1ff38fb4bfba231d87624de1dba4d39c7da6a2fafb92304bd8926ede0f5b7d792e68e0f7d7b6c9dac9a9ae71fcab0f22c369a8bd779ea9ea2f5de70569ce3f9161b4debbcfd890bcfcad2ad351547604cbbc2549bcba6e926edada749aaac1cc24358d8b99b8f624356da8c83b121acecc630d6f6994e8b0b9c794b7677322866650539328477904daaf24cd12a779e323ee71e47605e433329d9c99417bc826d53344a9de48ca76e7607764758c59b9dda326e71e446d4af7904a39ef20a8e5e9327570769b888dc227f8533049582bb676c66147cad08cad0ff8dbc9cec3a50f4764886248881e4444ff1ba608ab20465e36f264fa50f47d371f2b4ed709822b2b03b636f273b0e943d3958238aad28f38f1b51a4aa2d2ba942fb7fe645de37fc2f3f7515f4caf66762f53af423f1cbe79aa0d2b7afc9a894a49054e7735f1b0cfdaf18ed52031e74af8cf1901cfde2033f8af4d1ce324b3cfe3dcf8476d90d117c3d0544a624a22e71c17c4ee7a9701dce307a61738e0be24c164d1a7c662fb9c701dce3233738e08dda449d8915d327227738c1deab037c7a6ab460f53b54abcfe037463317de7f08dd99190e99d2fa4fe8696aaf32d57b6c0d5df1bcf3f39badf4544bd57beab50975ab6b65aef6f1be6370cce033bd878d0661f183f607da2fcf5a66f461f169b9638d218998f33b78ca7169bc4ccef0698d (branch 9 0xc185aaf54f563b1350ed5c5d16a989acc5665dd5ac38541d58d5069761dab32e4261e6bef55efc4d24357d5ab7e2686f57aac729856dea9ad5914ccad6dea9dbeedf77d7e3a0e0e35df2ece3b0ffff67f48fffa479e5b83bafe7e7d8ec4d42d6628e2707ad38349059972f30f35f7db13497d5d589a1f77e394eebffd1676cccad7f3f34f757bdad58e83838ddac9a3007fff6bbfff01677a55e5f63956d57ab1d07071b7764e3e55e5e2687fb8fd3fbbb63145ae71f1a493edf1ee16afeeed3b731f061576e937ae7bd5c728ced3647b541eeec18b1fb7a0e4a7d283c3b6371921475990db1af2e37e5df9cabf3ba4300fc6e15f6a1a8ad5da48f06156927e3d0ebed5071bb749d8937d9f8f50bdbc7863f1c9c3b6c8f5f6a83c073cb33e32f6d347f9be34b0f8c4fe3313fa55f089f3437e31ca28731cccadf91277e2f9e3a0e0e37564275e69a72419437c77d3e960f7d99937c7e67d5cf068c1c7971366e61e26871ca35332b7e71d07071b7359e5cdfd8a18ccded9fc5dd1ab955718b83cb9be7f6f19efcab27caabc7465ce38e771c5ffae9834f0bfb4ffaed519b972bfe6c3f474402f1dbdb0fef8fc7b06f1df64aec21fe5e3b275220dfe56fe5ffbfd400c741c1c63bc53a0e6fec78eff18593f1f4cfc77fbf81db377f071f8e34ecbcb837b3bf55deeeee2adab1d07071a560f358ae3a0e0e33c9838d61f1b80d6b 0x6eef3cb8f97171c4d0cc6ff57dd92cc390e37d83fe355f764ab4a37627dd9f6f18646edd2146c1e5e5e3488819c7cbacedb57f57c6e12acd46af8c204d707f41e5f8c40ed5c1c6eb7ede30ffb06f38c43fab8ddba40abb07b8f9acbd9c7860bcf2e5ee3b65aa0ded41ffd82c43b71f8ed3a4c3bb6c397ce168ddf63d8374849bbc1c1c66f8d1b2d103f8f1ee7f220c6563dcb2d047e563c78bab7b28018e83838c1f73749ce3c6c46971a3c1f72623f61d5edbdba4771f359c786379b61d82ffd8f60dd2f3a4de0d415f686d518f97eeede4396d5a06e1da7f87d872c6618d1b37ffb08dab4f423f1c3f995a33076463a37072f70464160ff63c773d24ff63c773ff9ca0777cebbdc1a27be631d84d3d366076fdf318fb598fdb8d34cb0797e6bbc6e3b2334322077bfd2ff78f9ac1f3598e5a77eed5791570ff99d865467246bffc773f55ee4c741c1c671f3598eeffb0f55615a77b6fdde4830704bb56ced9f6b5f5ebf7619f0cc342723662a3176939ce6edaf9563fd7ed07d9bf7d9ebe62bb49905e7af83ecd7a2ee9b8939562f2adf07db24de4e24e62b4f7ec3307bb0faf7aaeee224e3642ebaf7beee3b7ebdf6d6dafbdc637b87754f4eef9d7fb789edc76bec48f5d5f07ad75ed03ea6ea90585f8df44988f1eb43772adf066e7f330cce847df8f5d127cab7c1f19238dcf1b796171272ff693146e7f830ccf247dc4)) (branch 12 (branch 11 0x9cc523b61ef99323f1be89383d60efd81dde74f4fcbc97bf723f9c2b075caa32a70db4ccd070718cc9b743e637955c83de6ef07dac9264bfa9ba99b7b69de0d774ab8a278e2c3a05efb40ea98a8ddf5d27fc61fdea12e76c398a8dcdd138f24d4ee3ce39266c28449cedb4af4fec3b592558c1b0ffe9bd35fd5f4866e77f7f649bf53afda5df5bcb55d5c217a6e24e7e2976ec49af8dff3c6d3922de7e2e50e69ddf3224bc466d636f201dde7da7e604abeab8ad677398a8d867e030cc3ed647b5f37088d2aa957b59dce62a3619fb836b757e40eef4b786babdafa778ad73f63d31faa506d557aaa6b6f15ec83d42b22db60047ec05b4b03605c7d81ede39076ec1fb47f845a21b1a4e67719c0bef74fdd89e2221bc13f063a048120e35cb8171f8e2fbc61fe135f13d98f6118120e34d13f83ef8c9bef8c9bebf84c4e04838dc25924e7c30241f558aef83e1811f138310edc7e3b6fdfa3fc26cc7b08afc4e0e375a421c1376907c3b7efc1fe120e34ac1e6cb07185c1f0c9cfbfe18120f840fd983f848ddba4df077c3c26c8e3f5f8ed90683e71f8e737aad864ed3e562351467c07f76a51cfbbbb21838c154dce2f3a473ad1169daa04836416890241c63bdc21270985cd1269ef075a22d3811d688b4f8ec8c98f9b2e39689782db061603085b78004b976c85f8dfdfb855de30bce72a6609d1e48da71bf8912ca43db50 0x9708769b8910498ddc2121de7122093eedc16370985f8433a9339623ea8c8036dbaca8364dc48824e76784f1b8589b893e3dc1dbe7394ee832015ed012eb55948df2012eb1db750d30b8edb1393bb27a6226bb1111d4b1af84784b6c2847956d39f08ea5840bf6f199d465a64b0a8120e35129a2db38ef8bf021a2cb0d93cc4e28efb478757689c7eb910edeed39eb4e6150241c6e12c9c7642be071f88868e4f6930ed1e1e58891bb6c9b8e072f8f366f94e98aa305bd891026ca49e6c44417f19b0f6c4e377310ec0f9d12f1471ef6cc60e3485c1f95b8709b871ee07c198e97ca37afae2d00b8c65197dbeba83aeb558890a8ddca43b39c5fc448546e3c3df8f6c0f29b8b07dbe10775f11236c7f07db8c4e0fb7af1b8f640bbb48ad2fdc7e27888b54b44c550a813bbc87ee75a262a854091bba0903e26e0981bb574f2ce738986dbd21260daf6d3e937f41ae0def9d3ade4dfd37aa12a12277227f8cdcfcd4f0df630cf55f07d7de9f75aff4f9256e0e2fc5129fa59d1cfbfe0a6dd44a7649dfa860bdec66b6f558ec4f18d09ceae12db026bccd323dbe132ad529077af8c7cab8f4771f68110fa3f2ba3aafb78cca8c96238120e3555129ddfbbcf63daffdd5d16fbaa10c8c767e8c2ee88f7ae3d5b1c09071b9564e12c9dac9bb30616c76ee8dd394e98891b649bfb1f474d8c286b3d8fa30dedb249061fa370e5387) (branch 13 0x8e18aa0408bb12299b122ff084dca2643ff7475a8116c6b5511c091a69cd126c648bce80ceebcd62381237624d830bae31e16449363160fc26d9c7b634dc720c2c1ecbd57a4b638dd1d912d9ec6b635aa5a24470241cd126aa6c64f3d8e2381237624e3c2c229b9d6c6b448135366f635b1ad52d1169c0907355f73d8d6c6b445a70241b7f63c4e0dd6c6b4e04830966e058788710301bb564f54fa712756eb7aebaf25dd4126c723dd7e8afbcbd7b248efafbcd44b819c5bdf6645215d6de808e894eef37bc2f7a9de895563122093fbbae24f19b9faba8249f510c8c5f7e3db384db17d14c8cc10c32a6ed758eb3551c6e8ec9d7e76bb9b28475544a777aa9e0e75ed7d8aaa894eea53bb50bc45ec75ea63d1d57d8c821f11c1c6aaa25da31cf63af37aade798f5af87c1c6e5593b5924660db5eeaf5af879327b1c6edd276d90583f29b16be1f07cfc9022ec489bd7ad8e1f11c1f7490cd126bdb3af8cf5eb637b1ad543e23830e30ac2c05ed593c13e9d52788d96ef09b23d17a3dbe4edb9bd8ebf94d906962d9d12aac70f8120de1f18c7982186f6387c08f4e895511c1ea1b217aab1d7c3a1f11c2a359aaa9dc7b7cf63af8743e375b64e3b276b20b06eec70e87bc39eaabe1f1180c1e81c01202f6a79e69f4e73a45f436aa773c39e89550f856a152af44aa8961d0f88e150246acb1d129dc5599e8912c3a1f0a8dc (0xdb274764e12c9c764ed6401c39c3b0270201b6a19d73e9ce71278e717509937a74484c3a1f11c2a0483b157d8eaa894ee7a7448743e15020421ea148708202808009e9c261f11c0906f02c262587c470a8120c <<< 3432)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x74656db358757077b2646873b14bb0afaeadac714c1e4fab6a63511c6f6e1baa7254211d25a9a822625269a7a62653a5205523a44e611f504d2827a3a26ca1a0599f9e9d9c56579b9a992498979695309493921891908f8e8d178c8b608a5a898887868584838281, 0x50085040206018303828481, 0x504850a0984068308828107, 0x103090b0887078606858405830482028881, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 8 (branch 4 (branch 2 (branch 1 0x43d0e825438a414baa5d1343daa727f6a39b64ed54cfdaa93cea075d04ea42ad15ceb36b506ee0a4e09d41f5770917387e09d79cf3e9b6bdc699d60807c369feff976a1c2ddb55e3777bff6fc9f3d0f53753f7f17cd771ffb3e0feffed992a0a5d53689e1ed5413fb53276aaa7ed5c9e7505ae8675415e8b275bb5c837f072705ea13ac3858b9c5f04ec4e79f50db17226759202710d3f07cfb52e26edabf06ef7feef97e8d1753f55f7f1fd0a23ff6fc3f07f7489a029cad3cf0c60eb38dda4a62fc516b4cc3a4e3cdb768ddbba717da7171627fed8a5f3ff6ac9b0c29da4824e0a6522d2e9a0daadabef7a0a2eabeaceeeea33ddd41f0fc502980e155a76af6b3bde8fab3ab7ba43d0fc5f1c500386792838679a007b3c30038670aa68b571702b3a3a7738f05441661d14317bf7c02789cf1459fe2254e1c2ad2ccb45e6ba3cd9bd252f57f5877454e7a4a5f9b9b5656816e1ccbc5e9db0db1ef7a6a8758f5977513d37cff422c073c4f13041d58e8cb3900f50a8cd00304e89c4e18e78c7c5d3ee9e3d607f9e46186833651831e227f816a0d076726304f0e039e2713886576d053abb060a6e34f1334d27150dc4be2bb93e1bb6829f7f9788ad41bb61c4e4e0376d01e2c09a49004d06eda03fc1c0c380ddb4078a8155db41523ff77a4c38a783a4c27c1dae053b792cb610e102bcb61debbba75c17f3768c2765b67c3c 0x9cfbb4a0d39b9447ad78945cfbb46737c13b639e7d576d906e74533add06e408f15d3777d4db241b9ccddb5f77784fb41bb7bbbe97d6a6eaf41bbaceeeeeeef9fead48f777cbf47e6f7c29754fa2e87b55e4fed849dab29fb67279d44b5d4676419e8d276bb6c80dc4e4e0bd453adf8ac5ce97c13b839e7d5f6e1d44ceb940a717d3f3fd6db0749bb6cfc1bbdfe5fabf62a5d5dd5fdfd3faf4c7feefa3f3fcb227414e0a79e1d8759e09f227a25c8302fcb617768c0f4d4fcdd258605f8f4c274e8178d2efc2c560c23f0a53fca1909d66786069b1e349ae8db4d536df6e3bdea754abf5c75cf7583d4ea9f5bebc0d2038b5d3b6fb71def57eb8eb9eeb07aa7d6fae1ac1d8e06e74749c78b5583849cd5a16e2f7ef899eb15625a6191bc62df1c96db9d5d4986f58acf5cf5df756acd68f56acfd8e24b3740e647518b7c7261b77a76f36f7bdeb55cebdebeeeb35d3d67edfdc59d40717893ddeb9d7bd7ddd74f5bfb9040270038e09bd4713c4183b5e8f4f5c0f60e38fb801d6b4e89e4801838e1f26fe32592d6f74f1f7175eebf3fde85fe1c7163ec00b8ad0018f75fb00fc4c900801458fb062e69a71dec2e84e85eec2b10ff869e038fdc5ee9d060c7700e0c679fdc009e209871c9854ebc4858f123fd6fbf622d41c753d27fac02d4fdc9a4e27151afad2604c60e33c33d838ce4d071d78ff7e18c1c671ac9feb27c352) (branch 3 0xa9d7ac3dfeafe0721ad41a96e70daa5ee4d87139380d4aa670dea678b02692400d4aa75e3fd3868353af1fe9cd809f8dc540eaa553b0ce275b00cec33badbd6ad06177b179261eb2678bf4674e601e1e4edc6a103a408deff8ffb0df8fa21fa5f892e9e40d35eb1b6af6fcfbd8d5eebf40fa081d115fb03bafd81639eb55fb02c6f8bef7b578517fd2a5d3b01b11def5eb1fa23a27bb20f5efbff8e8f41493086468b0936828e5b8923b0e9daedbfef7af75ff40775f3fcbf7a25c18737e6c13cf5e927d84e34bba731bf571fe54e830f6ee83922bb0a4fe1ed35ed80d88ef7b1fa23a27bb20f5efbff8e9d061e8615e13909e07e832008a20ee9cd0ec5bcc23c98f1fc2274ec56c59f7b2ba2d047e8cb1fbb1ecb3d7ec7b23f27f2a41101c44fafa9ec8cc49dc1c457afa9ec98854071e1167b2b91e4d118c1c6790461845e9867e4ac33d9565a3418058becf652780e38701c45fa1b30efc99867b2acd885e1563a38fd0f44878088bf7269ecfb411a0e33bb9df7b8c13f23c941578faa2f79eb88bd80e33e622038fd7d103f1c1c6337fa9d3e1c347d2d95bfba0a4f6cacc88b3d73f2ad0743be8341b28f14de9413f254540f70918496b28f685a3f959e0279c58e24bd1393a2b49d1612777214d9c9e6562ce62dfed729c8ef7b2fff0f957d84ff8a906fc0d987dabc8994f700f4eca91407b9f0d67cca7471d71f86bd7 0xf072c6f68d8b69f54a087d096b775ab4ec33da36ad6ac5b4fe0f6a708a2ed3309f5e9d86410f65ec3ef7b0ed6e97e9aeec3b64f5ab0ff17f591a3b1df2760e64e4bae09bbe8a3cb520c22c249193c22db3a3ecb93ad4452e1d5dc1d04a1984faf4d6ac3d86d97ef7ad5add2fd35dd876c9eb561fe2feb6747277c9d866c569bbe8ad30e44b50737672e6fcfcf5a789797751c967786409a2b29b260bf90de26b0f0f58d3b0db2fdef61bece5ed6ea5e97eed63d87623c4b033c3b037e2ff64895005b4660dd4a9867fd2b1730c7381357397e8a9ed48a80ac85f63f5f5cfcf6b225d8719fdcac27e6c92cb2541c4d7a369f458a76efd1cc3ee63bfeff2dc40229ee91cdedbe9ee9feede3db36e57edbfdd80040623914f798f7e5b7b76f0dfa7fa881ddbe7b6edd8a40fde44e19501ec4ff67b7a23f01b655c72468ffb56ca3a0e33c068ee0db71f3309f398701bb6ce9e038fdfa5df97a2d338c1b58e8c982788fe193b1fac8881bd55e32220ed110b3c0f6fdd01740a28808327408822cf7403a9df674193bd568b3a380bb569bd5aba9582274741c7a4fee62c0d4fcbf260368cc4bfe647c59ed1ce0071cde74f866ffcd4bc6b3f471b7b74bee8290dcc77b7b3242cf6659b68f08e3efb3a09d1c02cd67e5e8a816c7e2e0e25c5c4dbc74b9e0337dbc7474036de38c7e2f3f6a3911c353b2bd90ffaaa4a8896f6880c9db5)) (branch 6 (branch 5 0x441fd8ee733dc0885f3c62e9f3f963bf96e80ba04ff9567da374023c353cd107c0887f7fa774075113a88bdfcb7415d087ba03fa0f3a3c1ef93a0d4f3fddd5bcb9361a99dd77225b61a9d95102c9d9e535f84f7fa6e2e57a883d443efe572f2b7411ff2ac1794d7fd0112e41addab679ff55e3974139c362fbf3e73273daadba14de20d4ecacfd1c77fa79d86a674767995c85c2c56746b8fc904835ebb130d157ba6222af7d46f7661ffb2c5b1d60d01af5d89888abdfc4aecffd963e620ca806d916c9d19ad41b20e9e03615b88ffbc75e7a0d92746304e983c36547e39fa38c7e31f65a56ce82b459d1c1c76ce1b28fa2c1a9d9566e62ba7caedfa2a4d9c87e07ec1ff2bf36c9f7c366bcf93ce07bb00ff9bae0a0f67476183ceb4309d6e1a9d95dfd339361a9d95d9e19d6006cb393b0d9c786561b2ce3651e1e1a9d9566ba6cfdfd374d9cff95f9b0500aa9d95d9d6d80ca9d95d9d69ee138d4eca3c341af5d960abc4ff7ff146bc712701af5d9609fefe7a04b5e3c12a0015e38d9070fea76559b46ac162437df4e78e952be9fa6e0e59152c489eb639c13d0bc6123fe9321e76f86ce2f0f72515e4ffb5f56cfeb61bb6a76559b62eff8dfa7fd03ef86ca7bf27b05c5bb9ff051a393be595a0ddb0f9e0b3a17de268376d947e096b3bb7de1b36811e1bb6cdb22657187cffdbf051674773be86c14dda7fed0aeed3ad4 0x1bb61f3ff6c5805b76d9c7fed868376d9a7e109b3af7de715ee56e1bb6a7b9c9a3b3df2360b6edb28e18ddb651e2a13d2604f0ddb53b28ffdbf941c5db669c3abb6ca3ff6c3470f7c3769ffb62a43c376d95669ffb7f2b3a0ddb669e0d86ed3bafac4961bb4ffdb170ddb53b2acf3ff6fe7aca906edb3ff78ffda8d86edb2acffde3e71c376d9ffbc726ce7b673b3ac3a1bd06176fe11ffb6563738a423199c167375f8bc0eff19eeb47abd649b0cce0e5ebecf579a584f619a72f3f4f873f83f72674371cfe2e83e79e0b09e671c8c5275afbd5df66f607df8e775d3d66b44d85275af5f67aca7b0a5d69f0eb83f726743782c2799d0a9e39bbfbf5f74177609eb5e1dd63bf5df5f775d3a12d44ef8e6fb9eba274fc73f5a48e3515e6762c8c73f9df775d3a7c39fc1f0584f8bed2372982d72af09fe327b0799879e4e6c2786c372af43cd2c13b3ecb4541354c27992fd23574c16ababc27f870f60f17879e5d9184f0d86aeaf4393b3bf595504d5309f4cd686c3acf33d17a00157c713f9c2d25e8084fb078c7204b9aee818f61d8b378d5eecd129eecd63912cc10f79eecb0e0b8e44b3043de7bb2c39a2c6b3a253dd8b49639cbc7267add4ad4de3b34568946e6ba7939decda66ac3727e84c639373616fe33378d5ec2dfc2e393616e393bf214c1850dcd847f109696b71b08fe2143d8c726e4f378d5cfc8b2658c724f) (branch 7 0x3789e2e73e6d0d04f35b19361c8c1cf7a93c31418649e6f26ce7bd4c314279a7ea1dc4f2b0bb7d38d62906c43a4261e48569b1b63363c8343642c5b3bca1d1fdd9c7b16c6f12ecf93872710c7b1609d0238761c9c431ec501b1c01c8fa77f73847f38b193e1b1a1d39162b3817f5c4a70c3da063f9c58b26c30f1d3e1a08748ace25fd54ee38d2578fd863e07a2b1452cda9fce24b8c2af1e8a0df5f6296821a7003ee1a1a1e2f726cfd8fa53a466967dcdb7eba18ccf3adc3d9e1b0eb3cd2c412c710c6bee09f2715685ab40af877f535a41ed3f9c389ce93a87d45741d726bbb7e218d736a985741d777abdddb8ae86f05c5741d777bba69a119e2ba0ebbbd5f7e6d5bdd86d5ae2ba0ebbbd5f7837e6ef55b85d76a9a6820f3589b3a572d5ba7cf5b86af1fc726ceb58762e70e6d35b1ae8ca9aa757d55118e4578ade0925fd9e8a92991e1dabf28756f7487a2e209d8669b19c9a461c55a4b7b3d1524d15078e2af6b7ca1d5fdd31e8a920562c8c722dc3ecf49aadd23917e2cb86497f8927a8d3703ef87d2fecf4c8c509fd7489f4c117a2f1c93ba04f2b2b2b4673c57da9b4cbed57824dfc6dd5c6ae4f53ab5639b75af1168b15f6aba1e092de05a2bdb4d3c7d37759dfb3d5bcede6d4729e385bf67ab4cdc52de38b9762c33d9eb0fb54e072ef76d03ee5a7b77129c0cd230aeb7a0be3690acfb58ceec39d88fb6c05c 0x4e691b5af4b6d278ddabed57c6df573e241ead58f51bb70b73d5b882e86b5ea2d1629373d5a092ddeb457129fef855f6adcf567db9b2314385b9ead9c94ef5a7f5af5a4e752c2b2b5b36e6848a4dc57daba3aaaf0bcf9e7f28d0fb55857470b7f0890a33cf564721c2de79eacfb6eacfb7367dbf7a3c3873cf505b84e4e5348c2bed5d17dabe7f28ba3602e0788cf5cb76cd144f8afb5745f6801fca376ad7799685f72d3c7b897f692a85ee2bedd571e951e19b33adcb496ef5a288aeec6ed5f6ae8cfe67df0ae8cf3ba39b2dc3769fbf51bb57466a47f2e79ebb7de7eb70ee795bd1d768292a414d51745750fe76cbaf5857754ee654955b0ee296810e872470caf3a7594b2b599680d16f8e2dfaba1e899b24d3cfdf2fd2d4cafa34f1f56c85fdb8e27e3eae7cfdbccbf37ca37aeb057d1cb8d9a759b78815e31e386ca0c3fe3aa373bef091cf3fe5aeed738d33acd00f85d3f27d7fbc57dacf0af9fbfd3fb7f4a8cafd59e01dff77d8f968db969f0e195e752b2c656b768bbc716fd670f44d1926de7ef97e96aa57d1b78fab842fedcf15f1f579e7edf65f9bf51dd75b2be8f1c8cd3addbe40bf1bf1c3850801f1e51d9dff84ce79ff4abdb66e44ceb4404e25a7e5fb1f8457dadf0bf9fbfd5fbbf4e90afd5be07dfc1f6fe95237854a0c504fcff385c1379d275912d207746dc959614e72df9febedba71c2fcff3854ec))) (branch 12 (branch 10 (branch 9 0x39c2cfde0d85bc8b9073ea04e0a81feec9c12b826fc03f2e8761a357396ddfef513341cfa82974b7e15f9749b0d1b77fbd26b10682a5bfc9c482da06efcb92682a9b2bf2dc4704e5e18e9aad5cafb73e7ef55ac15fae6afdd56af586e2a9b66e7897c4bcd3f6f83f20006403202901c816c6e40274e8401775216916e57d8330c43fcfd870238af18522722b7aad63f0ec22bf41f9ddd8f15e30a3dc8555ac7ddb09be741c0d90ba692bedf79fbd56ba57ebeeeab5d6f26025f37878554bc4beedb9780e06d9d5dff72bf5b77556e4e025e25e5db72db21340f8677e25834871fab8288d09a7761378b85570c6bcdf3cb4fff1d7e36af02e88d30716db23d13f4241e479e15b211e77ad91c60becfc9e47b3f2dce47b57e2a81c3f104e5858e1e1a21bf370e9b12c52bec2f9fbd856215fa17bb0ac46fc4f2bc80f097897cdcbc1dddfe1c04bc4bc9ba3002df0511a67944fb0aaa5578e94706e02cb47d2e0ec117828df909f8d8b7c142e88d0ba41827c2aa8fd7771968fa5c1168cbf9c9adf8ebf17c0fb17c8f454ce90f17d9d20f2fa2c8883196aa5898e09cbc139688aeef4339233fd7c57b3c7c95c933b6fafd71dd91556e1b0962628fc7c1162a39fbb788f2467f9feb2de467f44817bd9257e8af3bbb1e37c935bb25bc1c2a9e162a2ede5bb95faf3bb26b6df0516d83cc1300f6df5c5c4d05315147f9275a34edbe7 0x80962b3c9fd7b6f04a80576dd3c051fd65d13e1f5d71f8c7da0a0b727d1ece983f0772517d9d111793c00c55b0b31bf595f4cff0f6a385484dff08af3cf831e4dfc25214e3b4978f212bd3ef7e1176d07964323cb533a418a7d8391e8299d16a776659edc0d55f55a8b6dbd7ac2b3491dd5f17059c737e3cfe74f2a19838be47a0a23d0533a2be2fa086fb08f6746fd72353af58566eff8bf5c38af58566978eff919eeb4e2b7e4c5b86a75eddbbf2eb0a1e1a9d84df0511b3cbb674967277cf2a7595d52d583589125293727779ceef225e4e30e35df4f96129240138ad4262a516b748393d73e27e5c03f45813eafe521eaf14ade76662eee69291f578a579f2ddeb2767d2865f7644f40e22ec8a695c5c3bf2ec8aea4a01c25d91751b8787c8aaa65ac64a32b3cda4f4d4bcfdb320fec954ea5e7b45eed16f9f8c3da7cfdb320feda54bcf68bdd4dbe91f5c1cde1b8b71962de2c928cb6f9f8b7499ee2ab3f0c9fe0db8b712f427dbc961f56f9ed9d76d070f4b7d09026de4b0b7cca7dc7d5fce9be92f0c1234961f56fb978678e957d873d5f2457b197828e966152dcbc065b7c123712ff05aa7bf7e7b7cffb1b4e1fe53ff92fd8f64632f0509b8e0a5495147a03d2fd55fa59243c846bd47abf23194baaaae0a25eed66f0727c3b97d175091f632fd62cc7d5b97d8391e82b2de506ea2fb196b87d772f0de5e0918174b) (branch 11 0xbc7f37e054fd8311fd1fcdd51979e3d2e4afab874279d6cfc83ec2feeaf169d88bf1c00e787c853fb6e9576c9f1c19a7ddb7ceef26c8c9df04511782bbd8642f4fedb93e2bbdafb6e9dc883dc5557a184525e496f2f9ba0e196bd0cbd06e5c52dc4e6b70cbcbd06f3f2f4362870530f0527cf6eff7a478f2f3e5441e68f65a8643565fc17716a586d05e72b19a7f89cdf4ad90da0df94b48da0bcec19af2dbf24e08ad22bce5e5b753c3e2bce6efdc80a97672f39be4d99f154ac2a02d4b0572d04eb670679c2ad1bb66576eb6432e7b7e557fbd6e236cb7e59c115b8db2ba4dd4e2df233ac7cb6a59564d02a5cee8f133e3146fabce4695cc71238b1d3e3ac475343ae00e515905e1ad45bf1be362c35bdf1b164e3c3fe32a56bc7879387ff17e41631f83630f5e4184ed0f3e0b10d8abb5b02f96fc32fa597d2cbe8395f897c5f61cb7c15be0ed21a3c93a7cfdc83fbf9edec92be84f1a9e62bdf8acd8bf159b17e2be3e25b5f89285f2bcc6d35a17cb807deabb5189c538a951beb5bdfeb1ca5e3e24f5f9fb2a824e5f9d4a85798aa6bf3f6772fcea5c7e2b89dd764da4572b1b26824a0aa563c71e496c76824f2978f3fce0ea798b7d76a15cac6caa0b4563c716c77ca9e3cff383bf157e8765e66feb2bef1f872ae7facac20973df13eb6b92e72c3c97cb98caf351f8af25b62cbb70ac763c97cb9bd92d88e8e824a0b8 0x56348f24a96f971bd93fdf6e15f620ebc95ee10fb26dcf3f1ef64d99fa56ad8e576c29e6fdeccfd4b56c72bb61f8aad8ef6395db10ce5a70bbe5472ba44f7b2ec72bb61e315e0fcbe21854f17f63bcf1ded5b1caed8b7397350fbd9365d996395db183e1c7656185deca7a8a9ca597f063bd8e576c1717bd8e576c609b40fb577cab857e559c5ef665b4576c6f95bedab1caed8e46cbfdf2a615ecb87f7b70afc94fe6dc96d86fc43916550bc25fe2c6c2d7270c21b1515bc3b441b0a5d2ddfe022dd3e1b161d1fbeac1bee25f4d2cb77f9b49616eb07e2f8c0cb9166d2c587f7f3e0965bc81be3b0af73173e1ca1d45fa1b7c76105fb8d8b628c54d3e105b27937d96edf1d857a9194376b70d423f9bbff83ff10f61730e39da42371551f18c3d2dde277c386ddb192bc2530a279fee32dfce9bc9616f3641a361ba944b996b40ae9d91870ec7dfcd5f3dbc753c5a585cc5ff4171ccb1b58cac5d01dd18f9edbf7a879ed86c3753ed88172e0d5bc9716e06d437f373cf6efe55165ade54ed4f24b42df5bcc9da9fb423f563a46591f9c3778c5d0741553137e82c72d86ef13be7c66d354becf92f62bc6234af266a2dc61fdfcdc6e2dcbe8388d09dee868fac8d09def82dc42d857d1ceb371c921c2e9cda37034870d86f070e4b75b9b1b243a48718285d1badcf0ac8cd8a9a9f0935b616c4bc978c6d895b0b98bff16a1331)) (branch 14 (branch 13 0x6d2240f624f6e95784a614c3f950a59eaf9b9715a452b74abc2e7c43585cc5ff358f47500b2a73f48b7f3f2ddbc8bc6e18da88430f18d9ea012db17d0ec01d8d53b12c5dfcc9f29f9ede50d1d2fce238d1d49026829a1c47a14390a3c8aa29718a4fa13c652c4fa13e53718bda94f5da6bd32b95828bd38517c79cef9c792cfb70ac145d369af4ff6caec562b61bdfa9414bfc7caa8e63c6e5e365cde5f69b6caec562b61be5160a0cb931c92be3d25762b15b0ddcb2a88e614aaaf89d696ef3325930196aaddb09f0e4e3b6d8a32d8addca2fcb6fc5f071749b083a6c20e2e9efa71a32c5571fbc5f8ca7bbf93315b0df28bca795d6a0cb4ff1b15b0dcbc058ad86e9e032d558b11cc327aaabc74e0e6ee51bf780fcba9d7b960f6effbe930196aaddcbbd03b1f8e4cbb6d8adc89c1971f27e372f0b2f197dacbe2b13ca2b61b8e43d1795d51fc6e5e152ad3e38a203e3037bb99bdeccdef95b15b0df9332ba7c39286c55db966cc5728bbd6c97de0f73877fdf602f9ef959749b007718db6d86e515ca3b1b16de8786d66ee59efe6361b82f18b665b76eb15bca79ca4911f0072fa6f5b9244093a6fc64e0e50f2d1074def7ba189109528a59910fbe81b3b70fcdfe945a7c2dfab023155c914be30d86e9f0b15f10a50aece6def34a3d75ac6590948d8aa160f1212b15caa0f82ef97f88eb1e8a599c2df38ddc71f82abef7 0xa4d0addca5d8387c15cbcb3d6c55b0ddcb8ffcad8528ee844bb8a56ee5d623a97a256ddf4e4586e286b75498c871ef46ff2ff1ee185bb6394f71435baa4c04ecaa4382a94f6e2ddb1bbc90622287df9c84abd34b1fcdc484ae5e198add4fdbd7c450896597c955f905e0be9bfd13b7385becca799871923774218209bdb188d2762fa192481fd18b5b85beb364cb99d73bd19f905609156efb2b0f49bd517f7e950d229486c5350d469bad0d8a7218b4b5b0f5529295e5ca27c95051971d263a64ddefe5c7681418971da032f7c65c7682418434ca4fbf2049152a18b4b971d7a3abc7528c543894a328a7281c68e276c2a1b8dcab6f837f57f9fc7d9f124121fc92a4c524b4762b61bd2dc662b0ca361ff64d5f14b5587e1f7f4be4c79886d1d8ad86ee5953e25508d4196f4a198fb32793ca4d86eff7a909a0cbc6f1f0b6fc98fcb889907273bfc2ac7db973d5e3f0b938787f2b97858d1db0ddd52bf6db0cb8d1da3b15b0de23a82f1f8a68edc9a03e9a20455eea910797f279a013c58ad86ed1f4440195105ca4aabcd01ebe0b18adf28bef865c62b15b0ddf191a74172f0cc57c646ff36e58caf0d0654417292aaf3407ab61bfbc065b15b0dc65e3462dbb17688232a2139495e3e10aaf0e0bcd031a3c6c37ca8f304c31a3c6c361bbca2e7292f2fe576c7b16b86425cb61e3a3be11dd94b4f19a8e54bcb1790de387b9) (branch 15 0x4b781e469552f257c2e54b663b45c93ab4ae1dae5c8bb4825b77142ef03ee363f8b0aa4102431fc61bff0d879aa592bab7096dc5304b6e93fb7ae1db6d7d99b50b47492dbf4b71f657dce803a5ba0296e2b4ba11c7953c74af38f25407413d0ec356232ba78e0ee5078c58d1d53cfc87b40ff911a3c691c648ffff8f9546d465a3b15b0dec7a5b8be07586578a83fe465a471b78c8eeda3b4762b61bbc79539654fe5523c401e514abf90a47e497918337f7602a5b61ba636c32dfef51500e96f230278f8137e36fcbb4891cbf948f1ff047fc7cb1a43486f958ca2e54845e6180845e7e8ed218ad86efcbbd90679276f06c8d95213a0bc7e19cbc331402cb4762b78682ecfd4af16eaf16f1a4361bbc8953140a564f8e3f3da3bc7301c92bbc74e55c6572b05472a4782e5a47e43c729523fe465e3e5a472946911a3b4868ed86fd8c6911a3c62b4762e54798ce18d1e315a3b15b8c690d1dbc691ecde18c568ec56efcba6b0c62b15bd2c30c318adde39772c724e57691cdbca1c4f9bf819532ecafd72af1e451f5d8d7bbe5ded52bcffb75d98f01ca2fd766d2dfcdeee72afdcb4501a52d9045d29b50ac214523c19ba05ea6d42b046972e821456f92bb6e12e5fd2a9213f172f0cf1f8662ebb05490a154c42ab879645655d3575c91e790c76f95b5b0dde44a9e06a2c50f6e2c7b231e590e632dfc4853085482a478c292 (branch 16 0x35a94948ea1638cd1db0dfabc31a5b1ec8690d1d8bc735db54b7a85691eabd85f7af8b2148eb8d4f6421d64f1a754f7e77aa0b1a3a87d0039e33fffc28fa8e31d8ad86f63d2deb00c34ea80fcea1f272dfe7cb48e407809718ec56c3778f2a7f2a880a0054eecbc3c8c0a31dba360ea9dcfb4377fdf3fde930e834ef21f9e3bf463b15cf9b7203f2edc01a7d2e78aadce791463c690c76f958ca2e51f315869d6c631dbbf2e446b3b27eff0372e6d94792834f5c8c78d21bb9654e79507518f1a4468ec762b7e23c89ca7cdb2a65df5faf1e265e77b60dff2fb00af33ed7f6027fc6ce0ac6b1ef511efe7ffde7656070f63d2dff71c40392bc977cb97f63a8750ea154c49e36453d458eddcf2a72caaed9d5d6787b1e96ffc15c087524636453d1e38dfe379003f8f1a428361b1da4361bd8763dc5e4b2c36453d1c61b0d8ed86eef4a9f12a7f2a4e81d5914f46c363e761b229dbbfefbb0f69e8e34863b4875caf28b9430e29e8dbb47e29c9dca3c6b9b654cba2bf5f0baa9f916559b8bfdd5d7fb5fd80bad48b6ae70763dc5ff45dd52161b1dba8350aa62c743b2d236453b0186c7690dea76452dc5f0b4c36453b0186c76eedca9e44a9cb2a7c4a9fca98bc5b9679539b39bf9b65ae9afd7c2e55e42e1a5096e2c764580c363b4868ed86e87f634adb180c363b4868ec5aad1d42c7a5b8bf99e25c85cafc3705c539b10f9 (0x6560a2951ca9082520ba825a02718e45e56e6ee1f80e23cd80 <<< 3896))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x76754319110c08046d7abf6759bebdbc777470bb64bab9b871734b2fb7b6b5b4b36a296bb2b172b01e50636eaf4e511bae6f284dad6855acabaa535620a94fa8541d4c25a72624216922a66127521fa51c6223a46ca3581757a2a1a09f9e9d9c9b9a9998979695949392919030188f8e5a8d8c8b608a8988875b868584838281, 0x20685010084830504038281, 0x5030a8685040984830608828107, 0x1030a000989880b8708860706858405830402828a81, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 15 (branch 7 (branch 3 (branch 1 0xd97b2b0418c764395eaca59a267a96d1a269a0da826ba96d982805db6fe35bed375fdd9bebab87eab07f5beffce0bb8dfd9f2abf33c5ea729e083bf3987efe8534c1fe745ba3f5e20da73ffb1685dcf3afec1b629d7bfe9e2838b3add65da78d6c81ba03ddefa1eddaf1a9bb3afb1a6fefeb9f6afb765b0db2a9b33ffe29a01fbd56d82d92ddcffd33e7bf6d3303d5adba6d8addafdf6de5bbedd16ebb7c3658389989c10cc17c9577cb1c12c72bd59cb444d352dab44d741b604db52dbb2edf7f1add1a70bfbb38d7572fd560feb787f392ee77f6742abf34c5ea749e283bf3a87efea535c1fe765babf5faf206d79d3f62d4bbae76fd836e53bf7f44f241c5a56ed2f13cab660dd81c1efa1dfb6ef7954e19dbd8d38f7f6cfbd7dbbad8ed9d4dd9d3fc53503d1eaafdb62b66b607d3a69cffeda6807b357edbaed92ddefff6df5b0dbaaddb6e8bd9907f776983b4edd59ff347cd27f9ffafafe7d11338c3e5270f569d7d7d1034a0fe6a43f7e6b3fdbf5bd0ff437afaa7edf61687efeebedf186fefa7ff629f0dfdef6a0fea1fafa3d9f441837ebe8f60b0dfbec2cd8c6cfbea3a34c540e42bed8cc06bdfca6b5366aabf9f43ebd3669b757f3ecf5f45baadd7f50636756f52f534a9af555fcfab4d7a6cd5fcfafdb745baa0803f6f67831f74691e35f5f40e00d5d34e9af57d5edba22803e8d2398b5f5f40eadea2d3d239 (branch 2 0x93e960fa90dacc6d8afa608a1b7abe98357d7e996c1f7d4beafa60be57bd3f9ad23c5f56f8e5306f81b6c6f8bdb8c1da4e009bf18dc342e260e8e52b7d17d1a8dcc5af7894e9df854eaf0eaabef785e4d3ae9db57def0bcbebc2f15b1db24fd85c20b97473be8d46e82d7bc6a7553b6aabcba76d3beaf13cdebc4f1db25b2c141f4fb060cc7163c7a380395fa1be940d7dbe00e5ca88e2c7317bbcc07e8eafa500b98fa1a6f868660f4c78fa1a1a7e8682abdd318f86ea2f7764cf27cee91cbacf2eaf27af2bcd0e0c7c37517152ae9db4efabc8f37b6ca14618e4e1d7dcedc644dc83e517d5d4756bebc9f4018f03ab5f619683d7d1bac454fd0d0cc1da88657a076c6377cfb9e3e4f14f19cb8239e69e7f6ddcf3cf1c3831f3ee1e35f42b0df73c7afa6fbb5f4c2a0df73c7afb7d01461bc83c7b14d85d7d0b063e7dc3c6bedbba7f5f82cefb9e3f9dd2b63d5e6f6dddf506fbb5f6f7741bedfd1d5efd0063c0eaf61883f62802f0fb7d1e3951be279bb718f829e1fafb9e3797db77cf2c3831f3ee1e3db778541beef6ddf050162f80cecc205831f3f478f67d11506fd78fd7960c1bf5f73c7edbbc78974052537d0c1494c366dbf7d40547d44330433043303ead8fc14ec7fea2198206b8df829e3ea25d3036a77e9f4fcd4882730a78df829e209e3fb71f5fe6f5dc2fefce917a9de7df077e790ea7a83fd5b4febd01bc 0x97a5dec37c53ef7e39ea838ba2daf4fd3d9dbb34bf037ff7d0ef729ff35f63403bf5cf72fb66b6d53be69fe29e81c7aab6efb6cb6f7a74e1a74d6daadb9e3f6ddd6d16cd6ef038e57ab797089d2a5bbe89e6837a09eea5be65df6fe35b1e9fafeecff5d407eab07f5bdff802e06fecc6aafce917a814c041df8187efd0a7983fc116d1fac106f399bec5dd7079afec1be282f7e3982838ba2dac8698358206101ddefa1edb58353f66bec69ffbf5cf6afb6cb01b0553e666fe29dc1c7eab6016096dcf369d33bfeda700756b6d36056dafbfdb775b7db45b5db1dedf07da0bab87e74fcefafafbde689c1c7ca52fabbebebcdf4b905d03bc1beef9e42db1addc1fd7a27dd7e8ba3eefdd7dbee37dff42fa7e9c51c6fbfded82e0fb9e6f679a0d1beef4bcfa70bd631bdeed803d7a9f14fbaaaf53d9a7dd3f6af53dbedb5db67d418ded40462f53e29f7555ea7b34fba7ed5ea7b7db6bb6c81ee0c780fe97cfb17c5ebe997dfb1f4a8ebe9df006398bdfaabe2cfec3d43abeabd3f9ee07802802809fb18dff4a003b2f028d57bdea04a07aaaf7305a07a09abdcf7b07ebdf6036053d30bfc101782441302e0d55ec1282282eaab09a0ba0dab0beb036076090d06bd41141755584d05d06d585f6c0ec13e80ed007ec18395869f48495fb1afa60401ebedf0072a398bd1d5f54670d3f557c37a7f0581e00a00a21a40a21a620d8)) (branch 5 (branch 4 0xe507ebea21561f42742b561989f587b089ed083c1112a00916391715ec4285285eaab10c5685e866ac5fac4584d8576a0fd22bd3805e31f30bf539951a1ec03db0585da0c7c3c6be903afa77d014618f1ec52d87e85831f30b7d3afb14618ecf6fa0ff4757bf40430063c0eaf429683f478fb10c34f298147d82ec6f6b0ac54b7e40f0051e9ac056116dd60c37fdf743405304f49bda70bd22286fbbee03e0c1fdddb06f5450dca2c07eff74347dd0d1d411c41b0946f305e1eb7123a3ffc8bff18cf174b82ffed5c4375faffe9985e83801fe2e98bd890401f171af511ef17de354498b637d1458a35562d8d64744bbc2f78bef1ba26c2b16c6eac2b16c6b25eb0ac5b1b621622006c620e0df7ef487511d125ea26a29aaac6d88b27a25a29ab1b620c9fb625622277d8be88a66828beefb199a68025c7f59b8e4ee44f0bd44944f5558d64b43b44f564192f6c46c360863de9de78f6f9763f4ccfd3ec3a0e225bfc486f591cc400ffde78ce9c508d58e512de70dc9a7ef0ea29a2abd92516517f5564ac5196d15ef23a2ec8eac8b25626cb7ac8d8ad8a76c1ee48a58fc74fac8e09001fa7d3163a62ebe3be149be543e25077934c17c7ffc7ff2832befa7ff798264865a25d4bd45fbca28c329e8a5156519565f463bc97794d1964994d59265195663d64994b16b17bc9a0e395fe5ff98dcc983565d98f59465f72a570e39 0x8d7d65e0a0ef309fff597992bec1230f5f6f278e231899ff19af32fd0df2987566bd65d996684c1aba31a37ab35ed8bf6a0fd8a83e4605cb9b466fccbf439bc929afacbb34cdc47237983b5101dc71cf45dfcf8d01e67ba7e8812180c1ccffaceb3e260c0c078b1afb80db00461fd163c7b3257e0848e4f06cccff8e19ff31bd103ab80f59267842683d7ddcfa0e3a075f5c04c95f41c7263417e9de494f592702213007eef0071d07eb829928a02fa77983ea04940b1bec4f1cba49c1a0fe60c5090c0619cf40c1ef4b39053ee626c7d61b383c7b0485287be3dde2fe9da6720c1cba47feef41c7fbf517c30150155f0dbd57c37de3ecd28ded0c0604a849841da060486df1be22e128df10389837c66097641301eee2982911cc36c7f7a609800c7e7a3bdfb6f0501da8fff8e84fe85ffe98e86ffbd0fbff7980688f60d338438cec72af5bd13a0d4b82e5a01151ce2f922ebb4d40233d85ca1822378165e8ed38cd47284bdc2b16a4377c5a918e27c8d16255710e2ca2a71138cd231c338862f570ce218b717ebdae19c4317685b448033188860cbd4875227555c46913a456ae15c4fb686b44098cded8eda3f44e871f510517ccdda882edf19e4d561c676638465c7d5b7eef80277a57bec5219487d557bdc3690fa44eaf7b88f5f65a16d0dbe330b60fd381b60fa7dc013cdcd6001cc1d3f393efee9e9bfa17cc7780d0) (branch 6 0x6a381c05219183f7f72d4f7e023666f362f6030048d1405486f21d570a50d386d21d82e9d582c0522c70de43bdec160291266f9125805a16f03071d0dfffd13afae15c46e8629c71d13afae220c144c7457f460d1be717d3eb89718268a2b5f409d8fd980bf50a360e047a63a43fa47b5f02493daf9693e3fb13e8520a57a928a4af92cab942959cae92ce4993d5c8b26e57d71ce4593b49da53e288381269ed78d29e0a672592531c5ea4aa92deaae57496ef93d25dc9eae4dcb7ae49c9814393b4a5a544499350a515d257496d5cafb694812a838e96fffe97e91a63d8b4c5ce5ba7d72ae5c4b0f5f7e2e570e3a5bfc697feb9572dba5893852f1d303ff5cbf64c20e3a67fe0a7d73139482cde30e3a57d72824d8790d0a03ec095c77a6747de9ac5377a7372d009df2a3e031eb98732e6c4c18f878d7dcd8d838efbbd3ff9ae583afa73d8f65f41c77dff1a6bd8b8063d8d4afd24a7af639965f78038efbebd9f4c17e3b71cba4bef8c1362437acb8183fa9bf1ecfb33adb1be0e3fd1282d99ae583ece520c1cba46dbec365d3ebecde838ff44b0b6e434b07d23a5d39007a198fffd3e9ccbb2ff4c17e04940de78829f8c261f031842428243615fa76a47d0fec7c486bf891de90cb1bd2340fb6d5b4c0fd8043fb43ce0004afb1c80eeeda969af293968aea8b56de38ad27bbe53be6f49570ce6757b59c729edb4b807b5 0x9c71569d138de95f6d2a45a92baab6f1ca692ba4d6ae67db69b455a537c6076c1bd3d23983a7d35b4db48e9e9fa17e850a9084637a6045eeda812bbb6a5a6b809cf6059146c074afb69c16af503527bd56de678af73ba4f77cde938e675728e6fdb69714e5322a4499ad5f60569d801c1b837000213ad0deda12d00e0f0f6e3e94e370a33ffd67b7933b25a18437d1b85f7b1f837a4681f68b3f6da5c06fa37a7db6912ecec86a09828359a21a7426d83718340fb472d180213da46701290aa9436916e0f5706e2bdb46380706e12d0b0a1106e33b2153cafc8498e76432795eae917a466ae2fdb46384ed30729e1c2da2b7429350a1996d7db16124750d96d7db16ed41b8f7012e3bdb485a037b0dcbfb6971230dcbfbdb8de91a07da62045e83bd700e2b7c1bd3e894675cbe0de91b67ffe9f4e7d6faf99b0d817a5951103fb7014851d6dab15ddfb894f6ee5ab1c9c07e3b61ff7eb6e9700ce7b6d362ae01ed6700218f73bff22f05a355715a46691fab8a71deb38e2ad17f60de9c168d56da74334775673db0bb0512e3fc32da75f58b8618df96d3afb9d58c878d817a5951197ac542a55b69d35e866b6e97e317edb4d8adba82d1b02f4b2bdb95d32e9af5b74beaf6da6c56de452ac59598d7d09adc6cebd8392075f6db229d8d98735afb69aed8362986fdf47a31342407af04faa2c093c7ee62c644e38d817a595c2b))) (branch 11 (branch 9 (branch 8 0xf7cd3f7040ab6036d39a7ef81557a7dd07d6dd39d2ab61bdb69b15c2bf7cd3f7b6cf9f60d817a5955741f42f5b74b15edb4d8ad834371b02f4b2aae83e85eb6e962bdb69b15b0684396e366f5b74fbd9aa0d8870ee19c07b687b430f47eefa364bd986c1bb8883c1b22e31f672129977f2169977fd22b014c1afb68cb76310c57d41b22e31f60181e35f6d190c21b22e31f66beda3219d0d91d7d0a4d436475f421283645c63ece42d32ef074ebeda32dd8c56f6116c8b8cd7db467d3a118c8b8cd7db467d26a1b28cb7b695de4750d9465bdde10d94f621dc2a77bf63e060486fa9868fa9edcb933605e9655f5fc57814d862c077a6db56eb0f61d68d87c4a7db69b15b75b28071bebc296dc1e8dc0a8dd7ea03fb6ebe5813180db0168bf6befc120c4a702a375f5f5c383c0a8dd7d983fb59d10831f547afa7afa760b7e04efa813a1a04b8fef0f0cb7fbbc316987fd0a18f7bfd8676cc9339138fe75e184de5e02be1987560fd79217583606ffd7dfa28d810fafb6c2160d81defd7d9e4866a3c1362f4b97a7613084c6c0bd27ad80fa106a3605e97d7afb15d9fc20c1b02f4ebe9c52ac5a19ff6fe0b19f360b3b02f4ebe9df2d46e07dbf015c6e098d121bd8a1b3a1560349d8fd8a76367fdbf82e3605e9656ffd7db6988551b02f4b2b61bafb6d378d2ac6ccfb15c6cfb34059e810c7bca87b3c37cec6ccb9cf6fe3605 0xe9655f5e01f9eb603807e7edb4d8adbafec172605e9d7d87598e5f1814d90ba41b02f4b2bafb6d215c6c0bd2caebedb4e7c900a5b8dc17a0495c7edf83645c63ec61a5d32fb34c85bdb13b41d847d41b222430f1e9b23e9c366679e84c4c564341b22e304861e3d0a10d91719ee75488029d0d91f629350d91f62a0d91718fb186f6c4ed0659d91f4fe6b61b22e33d86743645c67b3071522436f340189e4b6ede2f975fe3e03185d1bf5e15e2431fd24a6f8de2cb6b02f4b2afad9296eb8486be9be9deffa494128de68fa51779a219837982fa47c2437a79bd0cb075b05b5d83db06ee2ee54c5222fb79eff7b5c1532fe2befbbe9cb324ab7b5fdafbefdbf9e0e414e52fe1bd970afe5489443ff3e1ca29cb33db619561280a9cc8828655829399907884a21a42b9ee128e54e6bb6c4e644bbb5c2511488be67b6857df397d7e64956cbfcddfdef08251ca9cc56dcd76dccf6d86eed7bc998adbf52073f7bf520ccf90d923cf6b98dd4f3d5e1578b4f7a7cd5e27afd791e70750fcce539c1dd7d5d55d3c69ef57abd789e40738e2cd5d39e9d75793d0716df4c1c37315fa70741cbd4eaa78d5579f4f1a7bd5eaf41c80e7eb3e95ea7553c6aabcfa78d3deaf57bb0c9b0cf079f4fa5d7d4b833f52e23c2d18de0a5aba7bd3e6af5faf383a873c76b8fd1bc70b4729ed5d3e69ff57bbd7a81d7dae3f7b71edf47b31ca5cafa9) (branch 10 0x7014a82f8f1fc797c1ca5fa9703ffb47ea5c733fc798c01e7b04dcba5d1ca8fc143eac27af7b06c20fcdf328275f6eebfdec1772e97472a3f06d585f583611851c59bc5f836ac2fac2c3359ebec53cedf4cf98836cd8488efbdb46f7fb0c9387e8ffb68d83f619270fd1d47ea5c47c5a3180297d426bebdec18e780803b054ac3e91a63f4613c5a3e41d92e17a88d7d61987083bb05c2787d234c7e8f5168f90867513eb10b898f37cbddc8567ba5d01c7de83b9891f9be5eef8570422db83fa0ee627acf6fdfb67e8fb7e1c59fde1fd3f52e36fa67b8715cc14fe15f5f589bfb319206e957ea3cdf2f77efa0ef1f9bcec1fdfe8218fd4b81e8deefdf47747ef0c7ec576754ac14d71e7b7d2f97b988f410a3f37cbdcc47a0853dbe97b988f52e0e0a988f52e26206f028dee623d4b8042af867a3f5ee8ba3cf6deef410a3f37bbd042cf3df51fa9706f97bbd4b841e1f6ff6eea00c009a0b97b06a0ca0e98faa14c1b0c97ba0fab06c37a085626f098c0e033afbf4a8078ae3025375f40811e7ecc01b18193f660efd66df9df718129bec51c040f6e30380cb0becc2c1acecf7810206609ef94ea3efbbae07ec61fd4b8bee38a07d4b80323cc59edc6f6fa97106b3b0fe3c819fb87c0745d1775af30387de97ecdf71d7d4b8bf66381f7ebfee0323e8806bebeb38ffbbd4b8bf9531f7b167e9500ea8c2695eb8f8f8f8f95eb 0xfe1b9a6070c39e40906fdcf453f850fa7dbafac33130f1ed8195074bdd0ad589f586024818b47d438103afac30e78fa780333f63c5ee1b7e8f07dfe1d7981cc2f2159859741cc4fac4cc2c3c6070fb5f73d245fd984917e8d85fd0207d1cf01fe9e22bb3e9580199fb1e2e6eacebcc0e1f7a671f7febea5c5fa31e7d1f019fb6bcfdbf47e8f3f745cbe1e3d7d4b81c381ae5c3e8f07d5ea72ff3f40edb61586f67ec78bdfd660636fd2e1ea5c7db37f7ac29c1541630dea5c4c37fc3c7b63ef47a0b59966bec2c3dfbfa7ea5c41d9d8481ea3c5d00647dfffe3e86690a75019f6dffaeed0d6f78588a54ffe177f177fa6e6cede26dffca778259a53cc203859ed15b7ff2b9da29db9582e0a6386b0a63ffcca0541d9817dbd5b839ed051c541ca16c0a5ee86313ab02c4b17eb12c509c7b412e292cea1698faa18c525ee85eac0b15eb12c5cfdeda3db1d7efd348ebcdf881ccc6a0097ba05ab03ebde38afbcd7009675024c7d50a6052f740b5607d7bd89f800b0e7b4128525ee85eac0b15eb13d41734c4bb68ae82e79f5f58962a7da071a8525ee85eac57ac489147afa067b77ff34f6f33dc75f47df4ea3c7487e6f6ef850be6167b7b466beb179eecf33dc431825dcacccfb597f04c7cacde2b6c0ede2afaf6fe9a7ae098d81038486de6ae57f69db79ab6cf9876f767a95dbe6fa7b7f4d37fefd04c77fc10680f7a7f3d)) (branch 13 (branch 12 0x734f6e3901e2511d590f58f6400218c4b849d54452f744b5647d6404a8d4452f744b5647d6407331ca22064081d7d64332c88263e1859e5eb1400e2a1f35014bdd10d58ff580fb79272a5027ac929a07301862cf6fa10d7d63fe9af3c9582ecbfa7cb85cbcc405d328881337ac7b21fe7bc5667b8fb3f45f79bd62c4431662e5e9f7e9af3f958667b8cf481dfa7afbd62c4e67b8e65240914799ee3ea5c6f356744b16fecc7237e5c6067fc068c234bbf76f959bc54f3cbfde2b6f33831373ff74f73a323bc56dfd0bb7bc57d244f376cc4fde2a5fe7a294df5069655f2fb43645e79945c28ee4dd851d2e8ea43dc1d737dac780dd8f329a7a10ccb91d7d63c4a8f5f732ce233292332c83c4e3d7d7ec3c7994d399723afa1543998ff90c1defccb910207d63d21d83a4413edccb9198efd1413ca38a0bcffb76bebed7961de42caa409eb2126816ca1370b5e628e95f732dcc4e3f61e866bc192b00c1aa79945c2e5147751bee0eb9b193e40e3e837d633071221e3cca69ccb91f732e455ff3cca69f45ce2e5ccb91fd14f2bbfc3c7ee0bc8a035f5bdcc2b02f4f3362a69de78bdf40a385e896f5ab2fa9742439e92f42f47e7f97d597d4b84873dc69de78bdf44b0587589d3dd597d4b86061e34ef3c5e28ef7339202e1ca54f4c5585c69de78bc5e8f5e5df469de78bfdfa28fd8aa9f475aa69de78bdf40a3bd138d3bcf17 0xfb3f5f445e165537d028ef62f0e2f4b1c2ec31470bd1ea5c25d090e418b24c430cfc7ca0c8fb1f53c2c13ebcfb22832ad816f9616b7fdc17dcfb6568db3e8d573f9ae16ca4994db0e83719f5029725bab93d60a014fa1745d175f3240ff4158b605bb082fd8bd262ec647776c5b62d816ea940d27d0fdfb3d8ccab0572183cece7041ab00a32587c1402e2414e9d10efecbfbb36d6603e752292aecdeb642e57220bf89274a89cc802fe28fa52545766f8b2c53f6c0593b95c1606fb061d45334fcbbc8cc082c0f5473e958316a99558986481dc0f62bde4fd0f6d961ec8a9b7037634fbde1a7d8bec22c4add372a6a07083a5255b60b10b13b6c7d373a6a07ac10badbaac0ac06dd8fa69e1ab1f46bb9fcd90b6d24ca718741b90297a5baf93ee53f85d1745d7cc9002a0ac5b0ad8340ce2ec6476b6ebf81486fd941d27d0fdfbbd8ccab0d72187cc1ce084d602464b2182805c8829d3a25df82feece35984f9d49a4abb37ad92b95c982fe289d2a2b3240bf8b02152541b66f8bac17f6c0995b95c1e0ffb0619443367cbbc9cc102c0fb473ea58296b99658786501020e057bc7fa1edbac4593538e05ec69ffbc2cf02fb10b14b755ca9ac1d20ec4956d86c4ac3edb9f55ce9ac1ec0446b6ebb06b02b607d54c4d706836492978f27af7f56e74dbabeb7d9484d8e396dbe494bc54f8f255b9d38eafb1e0a7b471efdd34f6d) (branch 14 0x1f4e3c9a7eb8e9bdb60df563c9ed05242e078501c515f9c64ed5e0a67d58ee227171bebc793d7ad38a420728343bf3ea7d9ca09f6628c0f4cfb31dc5f71beb783f69c521d9b20fd42fa9f63c34cf0c5a2e285f65274df0c74e3b894f4683ea309ff41a9010235e20389f48760940f41a6097bd8f75ca83a4aaf6582b0d73a7dd5eeb027b292fa8bfff07bf6e1bf01f0423113c709df885cae4492a4327b129a5c092ab965525625492eb150cb78c406776eec6b6142c78dac67c696301ce65d564f5d5946554509699a4c0184c0d3054c1f097634649b99956e2eb17ef25326b9339ee98598fa5ee616c5ae545fc6051f1963d25468e7ba61663d63532f4bdcc2d8a58c32d73a20974ea6b1158acc7d88589b1f4ee420fb11072128e301d4534557b20c8dca88a4aac8d8a32173a23ad89b214df41a3b9931ad319b9888e347b921706a5c12baaac8dce8a6ac8b274f141afb9512495591b9d12d591a42a0d5b9d12d591a4d09248942564e98590b44c9718130ab26cadce89a5d3a9cc93254c04f184534c789f248b2c9d30bc71fed3cb5c4ec7c487754ef5736cc9d26a6471d3cbc185dfb89acf135d2724e14c98999e3016090433dd8de19064a990b6985e384e0b82ee384ee3840da2a20a3a97344c218be0fc415c194c9296732eb9a5546d7b2eccdca8d32e92ab2ecd33373a34cc6acbb30ccd33d29ade631f8d706d32 0x4e72709dab334f146114ac541f14c939c957156b489007c624ab5a64d4bc1efdbe313599e2b7a64c718131bd5ca60d8d301ac7c1c49ef893b8e3e5ae276e2420aa49d93a4c6b4ccbe3a7be83e29e3a2aa91200e9c521724c187c4d74c98dea131d8f6346877fd8138ba490da363f173337d3c4589173e9de46e69250e933a66671d1c98dea131c622c13fc5278de199676991018440ee3b7c6f8c6b5c77df8d6b7414769e0f8e13b1ad4483ddb01a10a1784326560e131d732abe143f9e9839570ae1ae7488d5c2b8670f4943f0884f5afdffae0e5ee1ee5488f2263292a9ce22970f73a4425d3a9ce1dc3d3f2231f0894afb95229c424aae21c4dce915ab887134c9886e2899248156e748ad5c4d25158a6299249fc1021e255c4a42130517c23138e1c4f9c5ab73a466ae2e9dd188356e748dd5c653f4e851aadce91dab8da6490b2bb5051dd34f647e290e29927313e5ea9fb07499f5ccab8ee6479a29143fee0e524ad0b7326b8d088689f49ce17f2181314fc67fe49ce00e7218e22448924e725385d6d0ee4598a4d1f0653bfe0710f5effcafe0427efc759331dbb95fc70886d8d6b7c7d0dc9248d8faacc5ce8ca5d3a9cc3ccc30ecc53383fb8d1b83fc22c7e4d71ddb95b9d19d6d0ec3b314c3a3d82e0f1ad2b73a11ada1d87a4dc1ab73a10974ea6b43cc3da1d87a71d663b88b10dc686492075a71fcc922a72493f)))) (branch 23 (branch 19 (branch 17 (branch 16 0x81843c4abf6e878d00ee0f20ff381882adce83eb6878b986a6643b078392449a9e344453248613248936f4f129d9038c4d622306c472a7191e63e7eb99505931c635b43d3bd07c7498d69c5212485958dc25f1a37067c457eccfd8de37825bacfb77eccfe39ca78a30f256654dc1c3838a2f1ce533d385db14f05b76edf12749f3218d824e10c6faa10cefaa93b7c4473ce4573e682037e46e0dc71ad1de41616f97e49714530fe3849c09ccfad1d391a4a011b8ee29e5d7d38ed3841243c3fc24b72e9746ae0699c77dc68ff64d58971dad32631dc5f8c5b1b024686c4a1e343b9348793563b276ac9533238ee0ec764e4d6fc1efcc43207b1a69de8386eb99744bea71486370b997c70ddcba4d07b1ac6f1c5183d2a15844a13c73949d3276f8e3a1c09dc77223b1cbce45448fd428e0f46cb38371ccf5ff383de997dc4b3712cd0cb34349d249b8371ccf5333d0f19d8cc9d4e3b89783721633c68ec66971d171ff34cb38ec323fa64c09ac0f2f8bf5981b072726b238edf12f8f8e13b8e97dbe219a2fa488e75e9659c1b3cc8d281adcdeff87a7ba5fa3a617fd891bd47ff0f427b05423f766a3fff4a0afe478edb1db32b4a25bff60e1058642ab302b760ec76ddbe0ef83211e40e9a122ebf1173824786b4c505fff63ec331cb1eff33322820c5e9db7d59bf71b5a9f666f4ee00dc6d6b787002773b771b5b5f5e76a77 0x6b63d3c3754a9c8e4bff0ea7ad005ef0a4a9c93154041def0a4d416a0e96029dfcc3a9cb4f4bd254013154041d2f7a4d416a0e16029e672392b43ad316ce4ae4ceb4c9cbcffc4e93a9debbf53c299327099df9089dd30552a6869dfce9bee94e4bcd0a3fde5dc4287e5dc4c74f147350a192662f48fff8b0492deffd69bf4685282a77b9265f1a1fde2171bc71760f97e9d3be42ee5cb803ff92c12650fcba49ba9e602486b4dfa3fda774275e6878cf10b4f378a2499afd1a505489c92bf8a37a79a84e90ba2a3972feecffd3de2179749bc112d5bfd32829245d789eb03b1e9ee893ff4f7975fe69ef160925bd34a1c3395e3a2e5fc70886dfb2922a9a343fef0dffbd9249b74f141a1a6499a786c9d605389fff4bdf4949533df677f54d0b83a6707644ebf6a9a1a62b94840e68de1e279a42d9d272771dd2274e0b8e3578e4227775272a68632f0b900e68632e0cd0c65e138cbc2e4254e32f0b90a439c65c1d26e42560ec0e48134e40e941088ff2537ee577f4aefdfbbf4affefdfbbf4afec59478149a8fff9588fdffc37314c3a4dda19967dbd4b87340e7fa3ffe98394799b49a82d59da7ee92170c60bb19c7ddf1257532f8ffe0e660d9837d619954d1f16d305668e93eecd98ea6553317ae4c4be92566ff996dec9242c6a78a17a14324cc7c592fa9fa75c6b53eb59549ca65f71d2a1efe553820f58755089d2fb) (branch 18 0xba78d0c6596663ac978cb3149b306cc7ddd6faf9a719a579c6693ebbf4719a7ae0d1c669661f59d282591ffefdf5dd72fefce182c6429503ffe759532500a8c3df947e87bebffffdfbd0d0db52ae11c130bc2168fa549749a82d5cb532451f4a92e93505ab96a579a146285ffeb9f5f2ea50ce13ee3142eb4f1150f1c3c6877ae4ed6997a393a5f1e016fe37887478e729a64ee384ee3b7c9c645eb142d2851ffafdf91851a8fdfffb3b413865e7ffcbdca74c98a714809c157cb90ff85fcb5f215ddabc0a58dfbfa5f02c9e36dc3b0bc6a5458892b95162450bfe8618a95d8054615d814621223ed44b8a705c68d48a49a82d5c4d32451a91493505ab89a51ffedb8be35bef2324d0851ce13b6f6a15c6b82479a858a7bdb71ee098547fe850fffde68c2b6928a33eb5f2573eb7ab6bdb8eb74b85e1aab99167257d3257fbad338595343276b48ac95acc5e7d7ad3becf5a7193463b843cd86a3d6998f8a0d0e408979a5192562c56b4cc0a1c2025922b9a62c57eeb4acc5e62c56b4e200e6459a38a3458595fd985482a7b242f109b30b4a91a687eb85859312a9c1a714843c616f661693d98570bd62869f5aca01d1f3557152bb25dfbeba1e87ffe57fc2dc5e9e1724c0a8fff7ee6abb21d92f37d47cb3bf1e4b3776a399eb753c2e15f4f0d74bb91b0af50baa4ae99ea9536150d22ab37f9bd42eaa4e9c770861a8d850b 0x74ce471482f37a85d54ce3248a5e6f50ba85c34acdfe6f50baa9c401b5c991b76390661c53ea2da6fadc2b8dda4987724ceb857d88b6a1c811b6101b7f1114bee179660463a1ffc0bc887b30e389940f7f3f91b90ffdf9041770cf73b3b81bb90bdc95ee41eca8b8e8d28f29045223841c27e49a5fa92897f5fe92f3935d2929308d31fff7de8994c7f562e0ea87afd68f957202c85cddfae91ef97c974002cbe8754e9300ffd9355d53692aecdeb73572ba6c17f2713a549d9cd02fe4f24a93fb37ca05a7bf5c90b24e76e6efd493ef98c983e77cdddf8294e57e53d396ba5a73eb49069706652ffc9a0f69772d77e52f39956bfafd7b93164ed2169cb4edca9220cda4a928e60598b4d5a4ad2ce42e6bfafe968d238e56e6efd749829d3a4b83ff64c5754ca4abb37adcc5cae9905fc9a4e9526e7300bf93892a4eecdf27969cfc9d7377377ea4e77ccddf8294d57e53f39d5a6c34f032e97fe87b4b39dbbfd25fbe72efd7da4ad3569eb9524c1994956d3169bb4b392b9afebfa71b8429383b95f19b9525d2558cb96b9afebfa6f4bd1dcc66bfa628e3c4d55fd38fa604c51c64e99cb62d8be38ebfa719e863e9eda3b98cb97a57fd251c92207397c5b15fc66f4bc14c5cf12978f37f6725f7d7f4e7fb88932e29ae252f1e6e3e9afe9f9365cf89736c6604e41dca172dc93a09cb628c39ce5339687477286335fd38b631)) (branch 21 (branch 20 0xdc5f71b98fdafe9923b128e6486b5c52119eceb0772878e72ce6e99cdc3a3b9afe9c5b0e5b1dc57f73292e68a67a761fcbebe48ad8a776d4f74ec3fcfc1a34fa7894b92409ac3b9ebbfd27fbe62efd7b9873b72a5024aae61ceda79cfdcd7f5fd39b36b2726ff03ec1f282cfc834df71ef29748e3bb2660deca71246f838a9e13ca1e24c45c1eeff49f5ee76e54a04955ceda79cfdcd7f5fd3737a7b1a3dbe315fd253f2749856e6bfafe98a83db92aafe93469b1dbf626ba64c6cff1e37c40a0c68c74f18fd4773ac54ef2ebcb54950f1a0ba4efd9315fd3bd5cd8b3c624d4e771d3cbc1a31d3cb589ace9931b3fca7b6f3f4ee37873f48d41b8c4176fd276fd88125d304f1276fc1749db3ffaa88d151e7e43573f4fe4b5b4d382ba93d52964f414d19cfc85b54fb7c771cb33a28951871dcb5248594bdd1ba5b95291d2a4aae89d23a574ee8ee6bfafe993a251c18d4995747735fd7f4f6d1e7f6ca4fef3a672c9afca483daa5cfc1bc2995ca745f72a5424aae91d2ba7b9afebfa78a0f752edd4d0bee54a84955d23a574f735fd7f4f6b0e9828343734c66e6f52e3468d3ffe558fb1b8d7f48e8356e6bfafe9c5b11507bd52555fd32f068f8ee3189acf6fefc4d749a13c56f4ef88b1c5526205363e8a8e94ffcf1de48a9d8dc73fda8fb8c4e9cce75148f07276ea88afe9cdb229cff4e3a0bf49df45c98afe9c5b13a4c 0x74f7d063eafe9e200c7d739f8d2bfa6745bc01e7f20cafe9c521732f07d39f8003e26b3cfc0189ae93c56e74c98c76d9fc86b3fc78f1be07adf878e2a9d3a2a5b47765463e9974edc662e9d1f121b467f8074b7d3c45ce88736e7fe3a7ea97d9e31c402f1ea74b8e8ebf2a4dbc6f0e95d3d322a36371c804467f8f1f7189d1718dfb8c0fb7edfb3f94b67e431f7df69fdfb7ecfd5b8ef38c6fd8e3f3f18f18dfb8c6fdd103f63851c0fbb503edd53afa07fd28d1da3bf2a8d155e7e3fc96b6a2ace8ad9c84347d394eb392b7c99e4ae5fddd29ff8d5e9c73bc4a5acfcb0f253cafde0a721b1825eea9d5baeb952ad255756eb5d7baab9afebfa4aad15674dfd9f9376abba7ee9d5a2afc8eb17dfcb10ac38d63b7e5e73aba5d5dca95894824aa73ad9d74ebe7574bad75cebdd5dcd7f5fd33a14d605663467ca987f1af539a4623a336a6716c70f4550bf57f4c965f41cad7f4f10074ef0079fc832bfa78aafc0f0b3d95f8fa6085e381a1cff0148f079fe92bfa77a0f3fd257f4c141585fc79fe92bfa67578e8ebf87fec6fc3ed8fe35eb53c8acd8dc6761ccb13456577fd3dbf3f1bf0b3cb39ff2474e39deb9cfc511be33fd4fe9ceca74e73b19d957f49596df4fddbacff5fee0297afcb4ffbc533b21f718fb0abb3b9afebfa64e9d8e45c51db063a47dbf530e8c7d48e9de0bee34519b5679166ccb21eaae2f22e461735) (branch 22 0xfd7f4c984dfe1b8a310c923715fd214ec5675fd32489f492af80a5ea9bfc583e54f5ce7f8aa4c57f4e7f703e01ee55fe9cc1533a7c6f14c40ff1859cfced9f8df3faf70a08d8f95422b44d8eb8ef43d961f1cfc668ad72a6ea9fff4e47d8672017f4c975f44e864ccba3a7e944da908cf1defdd0fecff43c7749e7e0d9da3b0fd39d9ced16b0896d124067f84afe9766ed2d617377e6ed67661f92d77d892b06a52fc35b1ce3e7699fdd2d5377e6bf8a64f8921f97710435a829353b41c75cc94e7e01cff0993f54d8c11c8b5d8dc73fdaf181f67e31bfc7dc62ff3cff098e133f919ce3f3fbfec7f8c0fa7675fd2a5b995c3b097dcffba9760ed6ff929cfc030dff52572ed16b092f9dc659dff3fae52569cffbb076a8f23ac55fd3271bb0a67673a7878cebfe7fdd4da96bfa64c1f3ff5fd38ee20c62d8d852bb00b8f2b917cffdababfa674b8ee32af089ad7fdd479a3c3b6dcb0b6f3ae59d0ba971eed8f9d752e3ddb526ea5c7bb6fb8d1e1db6e585b79d752e3ddb53260dd4e7fb8bf1946d83e75d0d39fee39621e8a8cfdb0e861e3e75cb3b6a4ddb67fb883193ad8cff70ed9d4dfc796c72e75d0ba976d493cea5db14f234d93742e3ddb26ff93f7c4dfe9412119c35b2e0dedbfbb3fe2e66e2c5db7d39ff1675bb7d1df2a2723f774fdd9ff173fdbedf1d16306e1f330e82bbb7a7bb5defc277fd1224a06e3b8ec1bb 0x64effa1b05c774fdd0fb80e987fa78efbba6fc67fc54f76f8ec3c35ccc3acdde5e9831d3f3fee3b6fa61a3a03fbba761facedfdc9dff44e9e9fba0c1d3f7459dbc9328a7ff3f67048330b202b1c7392ebbf8ebfa62ba2cc07f19d3884efb8ebfa7195871c3cf6e367a9c41f5fe37284ff5e78f24178ea71245fa3afe9c6e439a51e2fe8503cc1654ebfa4734a3c5fd80f61784f1ee5db82b700b9f8022b63dccb73fc1c7b9a1cd28e3e38b736d58f60950af87b29d138bf2ce7f7fc6e58ee01638a791ab402c295360e9b35fe7d668eeae5a7fe76e0651f5e68a07a41ff3fc21ce029c38d8bf460ff5fd3bdd94f2b049347fa0ff9fea33fa7539fd3b6c5d8b7eb6fddf7af3e339ff329bf4748eae69d7f4c5164067f72afe9c1fb8e32b00e24dae6039be4d1200423e3879429cff2882a687bff472681fe4c27fecf25194c9c6cf539ae43b33d66bfdb16616fd6c1bf9a616207b29491b8a979c98a6f8b3afe9c770993c656919284729f0c1fd9e63e9e6f7660fe84e9eebe983ff4e1e6c53f8ec5c8723f2bdc838e817433fdb61a2f68dbabacd11d3706e95741a4d7aab1b24d2e0926bfafe9595c71f109c7537ece4aebfa78ca9066853ffe334fd5c1a98d4c9aff8ec6e1d783702b2befd9d7f4f2eebc82c0acaa9935ff1c8417e1c89391f5e32f5ea83e69f2ce5b0750e7f262edd91888afe9c9e6c7dc7f631bc53f673ff))) (branch 27 (branch 25 (branch 24 0xeadf8ff99227c4221afe9c00d8cfc91cd3429ed39b0d9c647dc76fd2a9d28723c4aa7deb346987f82d1c9a8df87923528ca67936cd0d22f7c5e71bfa567ef34c2c431bfa78d98f34e3dc82ee1c36fd6a4eb5e3a31b871334d93a550fdebc746370e2669bd795ed859ced91fcaefd3f4790e0e41d4bce402170048fe99379b65abc6629eb34ccde4a11d7fd5e8d18fb2d83b197b299e45bfe67eeecd1e6444c6509fdc719a72764d14afeecf36226328720a5f17f533829ed7b38edfa5478e3837ef50edcf4e64e074a14e2fd389d87b3edd93fa1dbe9fbb6d33533ff208b335673f1afdddcda83f6df4e1cf307bebe943b7ecbf3cff6f1c0ba96bedfcdcbcd1f4a1e5dc4c6385a49d47901ebe2ce6e4060ebfa7ee3479901b5fd30f4be3e6e378cff374f191f49cba48f9bcde5c74c3d94f2683700b3cd3e3879fc93eecd1a38c8b91f69fdc68d1c6693c802443d990916fe99c014a1b91700bfbb3471917243c719172536fe9c1021404f1cb3064f3fdba72f1db7d30dd9ff176f8e9bd30673fdb83fe6f7c6c8fe3807613fdb606e08612b9a674d7f4ca8b16b7eb7fc76370392be315fd3c45734e4aebfa6545b29bb300820f8e59c203e3fbaeffa5394179b77fb21e3b6fa629a720062b3b7cb3ec722e9e7fb6c299e7dac18dba979a3fb980177c95f131d26869eb169c5567006231b818bbe93405e0aee3002efe3125789 0xed36029e22979b002ef3a4e9599bb380ee8b3d53bc913e000a3de280c8cc418a033f10af343801d8f7e401216fcd08a02fec3a488e79db4ff6d84b1ef63ed41f78ec0e35dbc043a4cff833ef4e6fd667ffde3ba6fcc3766fc40598a5f538f24706e3a7fbd6f4b9262907ae382cf7777ff7452e37e4d38fd8330dc1451f4e002c70f9b6f368c734717959db9621d30ddc76dadad079ee47a4a5ff734f7367720bb823be03be0c5fb657cfefc44222ae8a0bb3ffb72a03a5f87805ea8a8397212f9598f07fd8f6a6b09ebb9ba2890f6a2a9fc7d2528af63457eb1228967ae6efee8ad1fba281434225fa5141d89144b83bbfba297b12289b0fb1eb9a8aa8aafe96f514675155fa18cc7a74e7e118bfd008247296bd8fb9a8aa8aafe94d8afb077d20607197f2fb9a8aa8aafe9c8ab85cc0431cadd1591584e5ae5aa70e0d6fa0f22b515fd3732f068f22b519146ba8a9283a6a2bb71c5f91580cff00c7d455272a8f22b499fe92bfa722b4731f8e8ebf97c71f8de18fa8a3cfd435159fe6e99086c6e39158fe300764535874635efbb8c635ec8a94d7e3a689f062a540ec136dba290c6667be3fe492bb6304be34533d735155155fd3955b59894d61c1a15f735155155fd3c506bee6a2aa2abfa7b507734d7f73071f2a656e8ac8ac253915a70283afe9c5b17d075fd391490a8a3469a1f3be5df1e9d391411ba2b3fc057f4c3f) (branch 26 0xf76451e87467fb7b0fc8a5063740dc09083c2cedec2282a388083baee8a87f8a722b89ca0aa2abfa49f284e3b6f6ebfc8322afb9a8aa8aafe999c4d4a325d275154cbe28d3c8abc545147e456717499a297ba2b97e450cf9263489999cb27c54af3c514d4e5a72e1c3e4562ee8a39cbd252fc26372edbc8328f3c572e733c521ee8ac644a8f03d9aa2abfa64ec8adc6450cd362937fbf07cf15fb5fd3c507cf15735155fd391490cfeff9fdc2e65f1f2ee78ac8abc54564566f0b0d4e9a8a2239e2b9ff7dee4aa2abfa7ba5cd1dd159256de7589671f7b92a8a2847dee4aa2a4ec8adc1b39915a5878d1e495b79d7df5154f183671f7d4541a36733fdc339171e491c989671c91a6ff4a0e119c35b0bf8ebfa71db67fb68fe3b22803915b74f42a38ec8a00f06f478d35f2284f915b64f4c2a07f915b74f8a9e79fbfd99899c537ac39ec9994ea4aa2abfa7b71a77fc4751549d452d159889067d5cd530f7d51a281fc0b2a2a9c26d8afd68a57ef34c2c434e4577127301215c3600affab8983fd4553dde7e00a72288fdc95fef0ce4e29bf852f3c8a0f8315cbb2290896da7281b127183155155fd391433b451d4553514b48af4ca2aa29781e694527ff4e2485a2b228919146cebe5df721cff6e9d3f9f8f2283e0c53134cfd5a4d7f7679148b06293e2adfd23cfddd791443030063eeebee080ca7f38c7b5fabcf24836484 0x68a95eba6d156fc0863a8aafe997c71a2b22af15154d451c6fe4c607cae3dd97c75155fd3dd9e4906e322fb51591cd8a63d0a72e457f73dd06c88a4f418acff933cffceb3cb9f34525b398da948d15749dd2349c68a49a8aafe997c71a2aa2a9a8a38dfd4557f4f7671967aa2adfd2847f2bb25d931591439e3b22a4ce9cb915fdd9114b2affb8b6bf50cbfd9fa9ca997e9945667dc774fffb8c7e9d457fb8e3ff7eff463929c5358964fba2979a79c1738a4cf22931514b7f5146293a8a938c5ce293c8adc6cfd5e69e705ceb7ffceb0f38a6bc4c9f75ccdc5465c59dbfa5011c727a3f8f0be55665608d0ae833ddc3dee456dd396fe823764c52b739fffa3a37de3a6c5143f5733ff938c6ff1ccb4e29e07b593625e241c7b9de929457703f793ef11df2bb2b9ca7e3fc251e0fd05bfb6b445263fa24322b13cf151f07c7dd15915e7ffd8eb3fb61ac3d6101d89144ddfdd155aea2abfa5c53ff7138d1c42bc7c7e0993e87bbfba2ab5d4557f4e455c33fb8442a0908fa8aafe9c521797838bee6bfa66271dc56bb90c51479a383f1437fda7322947bd39fea6a2abfa721b6a021f1d6ba8aafe98125077455351574505829347ff5155fd268cf9928675fa296c8ad6ad15b6b7e9f15395e7d75fd3963b5038d1ad15cfaeb5d4557f4e7e37ed83c8a5056ba73f1be2489894d62c1a35a2bfc16a2abfa404b20ebfa44a0eb5d)) (branch 29 (branch 28 0x4557f4e7e909cae32773471e0c5614a4f3ebad74d6b5ca9a3bbf452d959494f8a39caddaf9e2ab5d392db51f1ddaf9e2ab5d4557f4e486e0eb5d454e4d353471e0eb4f8abb5d455351452268eefee8ac974073c573ac4d6ba4015227c6fd0e536d62ed9ebcd7f1c8acbe7fb7431bf8d159fed7289aa63c645757f760ec35a7c554566bcbe456de7d73c88360a205fc58a89d7ca12c7da2817157ca20cb3fd6c99dda4c17680dbe53ab8e7fd845bf5e68fff54b583fd36fcea2a9a8a38d140ff483fed8b0cff957220ff862dab0108179425c93fedfe04243eb217ff67b41fe53f393714ffb0f5bfc078dee414a20ca38a7fbee141908e29eb8d1528ab90714ff7dcc1a0104f822bb4d37dd5ac0d45d914491e7f73fdba73fa7315919fd40bf704a5fa515dc07df05dff8a2f65325061a1ca376f3762bfd3f156ba8abb108ff5f23f5d148fee826247745662ff5a2adaca451e456356d7cfff3c573e2d8eb3fb46455a3b249b8fe3191f2293ff49f633ec653ff4fc5ee48e613f5d4557f4ff4907eb5a297ece2b9f1647725364acdbfb455b5db5db15cddaeec41f6f9dd862cd78d5a2b0559f3171b3ff1ce4a4a39ddbc86fc66b276c3166bc0e62c0ec1d87fb0d661f63df7dcec1d8454e4aa2abfda2fa5252fd2c5ea7c527b7457bd777e929f1519f7a5252fe321fa23ed15737455d8a3f9dc90b3e7fc998ae7d777f66dfda2 0x88bebb5bdb15cdd1576b9c8a7b5aea2904946637f1a2a36bc2ba8ccda4c35a0cc5989c356ba8aafe99e59859c04fd9f5a0cc2c10a8b142ebbdb3f5b826da2817adc15a2b155d6b81dbf5b82714d059f5add7880331e3b1ebf3361747ac377c8a462dea67fa67141d6f533fd338ae9d9c82487eb5b724a67140ff5fd2785edb85d075155fd2b625a296fe27fe433cdb7cb09d31b14bda7041c4b66e9d9c824d4557f4e62b83f7abbb829e2714ff07fad7d4b3829e27adc53fdb6ca2f4e76e3fbad4bcdc53d71b5c68a5b12d14b7f5156c46f5c68a38daea2ad14a76ea61c13d6e29fed7d7dd9bfdc53c51a281d7276416e1c51c68ab7f483ae657adc138a6ad15dd9bfde2b7ffe2c10bd62ffd6e09f583af358cd6d62f6acd7fd5b9c14f13d6e29fefa5e5ee0341abb9229297e94525ad2c5de0fbc3f7866eca13f4dc6221f22b1f6c5cf8bf88b18b9b8c1cc357fe371a2a37f19583ac1858cad75155fd2f5b8a6c21f1a222d893f141f8c0f9fc0f51581fab5aea2abfa735dc31b840220a051e180a6620a518a44d1d7f4e2d8c521515d9070786021988214629c3048987c7715fd185c41b308f9b6c56ff9cc73e2ac54e1fdaa6c52698280470d35fd37e0f034828e9e731cf8abfa722ae1862e151450e8e3ee6e8ab624fc5ce639f1518ac55fd358a63a60279e7ea0cc28615175c0f1ff5c036d155880ce1f904e3220c54f5) (branch 30 0x15f80b827adab6756c62cd7f185fe0ec3ccc3d6e29b6cf9d58bfcf0e1a661eb714db0017abb9b1e2d95ac39bc4c1aefb6c56d798abb80ebb66dfc7f3b635ce627b16d940eb154557f4bc8cdb94684eb8d83dafa9ed81ac0f3675f9c1d4557f4e08b86445c31b876c102c1bd9988214efa360e9c5b0a9b07ce0f9cc73e2a8aa7096d5362934197d60f9c1d3dd106f173e2e7d740ea2b20f6a9a604e378b9f1503a8a8706f1545603dc1bc57629f44e1664e7dd3f50661720a8b0e281ede1d80708d0339b24138c8814d25bde266183a0751549b0740e9581ad14b7e1bab0ec233ce25f46cafbcd3661837d55d540e8c57f4bc6f138a7fb6274c6cc306faabaa81d7f4e05b8662b86455c33fb86370205837d540e8c56ba6b5cc64f54f7cf6cfae7ea0cc2e31517f16285c42eee66c6027d4f33c4e29ffdcd2f5ecae8bcdeb78998ad95d540e8c562ad74b06cc3c4f5b8a7fb6f77c6f13315b2baa81d18a701dc30c5c335dc322ae19fdc31b856beebd1bd6cc56caeaa3158aa2937f4d8a4dc49a613761b315b29a8a9f138d9909c5cc7ccacc34fd4188b98545fc58a1758a605071be5d99e99ec661e27adc53ffb9d8e2b656754dc556371d5d540c58eac55154bee60d977adc53fdb5fcf99e199d99c9e59e79f44f87fecac4ebeac75d4c5518ac55aea2a999198298d9949f6cf24fae7eb765a1b9bbfba2aed7762ef91ef13d (0xfdfdf1fde66b89f93819e89e09969f4cc1cf64f1cfe9f0 <<< 3912))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x120d08046775c2c17a76c07919bf4bbe2f777dbd746d64bc5a6b71bb2a70bab9b8b768b66f56b5b473b36ab25054b1275351b0284eaf29524f72aeadac21abaaa91c20a82562a71ba62422265761a5634d4c691f55236e1ea45ba3a2a159a06c179f9e9d9c589b9a1d9998979695943093189291908f8e8d8c8b8a8960885c87868584838281, 0x30102858404830600058281, 0xa0405850984068307828108, 0x102090b0887078606850584830403828881, 0x20103850484830682050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 22 (branch 11 (branch 5 (branch 2 (branch 1 0x4a2943044c7f590ec32f466bd9f168e2c2d2e702d58dc916b12e7f0d857de136fd6e275bff470fb211c6b338eddc0c3ad045c93980b9ee3028e9c75fd7f39a20aea5c589ed39e5d82dfe26fe7287e9a74d3a09cce8eef2e3c7bf0af7995989e54f34ec74cacf1dcbcd6bdef0565eb6ce445ef6423e6cfee70fa5b398165bf71801bf39c69d757fe53dcec4e05bb483c680bca5d22fbccd84d1b28041b5b9db5d881365ff478aca1782409813cad51ec5fca0a7682faacbe23b6c9016d90302d58c37ad9c0611be8f7b4805ca5d6c8bc2b611d709ce2e75409da11000a804fa795acc4fa9faf4bf470d9de2574e53ab3c3faefabfa951bf6400b648228d2051025e7db14fa87a57ad7a9c90acbba016d8032b381340b8bf4cf5bf59f4f9acfd9f56f6fd57d3bd81b281decd6120e36e07363581cde3176ab774fbbbeed01619cb4748912e7f4b9dd3983dc3495f784d5f5ac9d6cfd1b7ec846ee3b77030eb791704e482e3a8e5c75fd7f39a20ae65c589ce4e62ba1dfce509d173b176ee06389272cba85e8ecf2e3bfbf0af7895989e54734ebf4caaf1db964bc56b5eee565e76cb445ef4423deccee70f85b2d8165b371801bef2cb9c5f93acaffca639d89b4b67241e37cc85e522917de6664e09a796836f73b6b310277bfe88159c2f048205413cacd1d45fcd3a81667d4e2011d396b6c018175c5e437ad960611b2883b400 0x5cab56c8bc2b891d749cb577dba06aa0c5db6206047902901329e483313ea3ebd2c51b765f895cb94bacc0f33eb9ebfead46ce5ada808a39813c0a19f6d5333e9be9de41ea3292b772d6d7032b381280b6bf49f5af59f4c9ace67dbf55f48f53f4bf4dbd9d062c1d68a07dcbb0d3d3d1aa956b56c5c979cdc9124fa570d130eea1dd02c34d2ad4ad6b92b3923d25c6941dfb255c6dc13589aaad340eff5cd75fac95e724c955d5f616ab2d72e6ba363c6db9babf5994c94ad6adab933392e4df4abf30ece5cdf46b795e72571ae16b9be8d0bce6c5a0ee6843ba04d490eb657eedb8739bf4892eb21c81af372c2d1751352403ab2f3f48759f18db35d470da42e11e0dd02b81326d1b95beb343c972651c28e2ba64bf4e9415bd5c57267a6ca19c97e9fe9d750789b2b3836a84d1b95bc3c972651b28e0ba64cf4e93d5bd5c17e9b27e7267a5fa7398063e1d83a9798f42c5b000626cb1ac03b30a6f6d03b9bae8d326ab7ab82e4d93f3f4e1e0187a3751bd74c9cadeae0b93f3f4df4ee300e956e56f5c9d9fa6996e1b7e31b806101b8ab0aa993a5056f2e55a0ae797459d69ca599d67d6827464f943d3856f03e28c291b8061030b971bf2c7b159703859c9f285d88e75f01d85c3071c3db3f8a2e724e1ba2bcceb4651acd72831c0d79d9a0f8a02dda01ddbbdc6e00eac2ac2abb4031f1c99271dfbbc3720c21671aea708) (branch 3 0x5d4e10ba9e2bac8fad38c6e781d0503a588f384ed00b5f41dee24375bea0e15d4d6a0794a539428eb4765d3294a7284aaae2aecb957394a53f54f50ae9d81711b9e40e97d06268eaaec1e52a3bd1e174ca529faacaeae6aecbf54957394fd5bd49ca0fd4579ed1bbbd45c81dee643740c20bce5294c780776e8d2ae6ae8b94f3f52bf00d039d88dd2858684bce5294f0d00c750f425e766831c07518f330cc1d58540ed01854ee805ccdd744986ea0e10f6387904c756155ced77efd01799d69d6aca72a9a09bb4ca877e33ae89c215c0e176302eb744701c316dc1ea37bb6315dc906ce10de25f479faf49aeb0cb1654caf2cabdabe2e5695e5996f395e58f5a75dc0c59208de6587a3d72b147b96174cb12d2bdabe2e5896f3963d67d6bee61d2af2af4b9673f583e1e50681eac6c3dd2af8afab9665cce5af5bbb00de6957a57b5cb59facbbbd074abd2bdae5acfd64cdc7ac637bd874abd1f3d5f0a53aa3b30a7078815c1d6be5e17ead2de72d4b72bd6abb031bc69546f614abe2beafd5a5cce5796bd6fed872ad2af0af6bf5696b3f5739568f05ed5f32fab34eb56e7ab4b799d6bfad7da0c6f1a55daf1ef4abc2bdafd5a5acfd5efa3ee618f87b70af3e34c2f03d9051edc2bcc7b20b675ffb0395447ba55f15f57ead2d4b99fadd665f02da3e95707b4a756e7c4d6d532dabeabf2fd5a5dce5a96fd72ea0e957b57c (branch 4 0x5cb79fad0f6cfe8f77be20e58e8fb85237e56152fd5b39725dbb00c6ee037d52f395a5c7720c6ee1b5ab8daf31eccf74f1805de58c1e52380ea5e72c18fa553c5231d463790c5456dfdd37d4f083b50ae98c6f99d83ba04912acb2ebea6ecb06586ad5c18f7d7396fd23d665cad9760637cd24051d9e9c37d05e72dcb9f682f83e922551c179b947d85f807e9df60636fd8749037d0c20bce4ef48972b378a0c6dfa489676747aaf3f48f5937297205bc7d244ab2c9af3f48f59b3039202999c903ab87ab706155db80eec8c0e07849dc09641a2ce80eeef7dda98ce519a9225594cb38e17635d8c9cb1b4ec3aea1cd971e28fba062d02ea2ea1dd036d253eeb0ee8166939a3999630eb2cc9737d5ccbfacf732fa1d6ca061dc51c53877148ae418b7338d4f13a5ccb348af297353ba8b9e91f758ef7bf66066e538a948fa65fae7fcea04abe81c028e03410772b8c0b3957216e10ef15f40e0387dcab9130d1438a1ca3a5e23147bd20aca4ebd28844be130aca6ee30034ee481ce34d3aa7b9da90e589149e2805a45f798bc2500d45ced4ec40922ffa295580bc12989e4a68942fe551352165e8c844ad50062921a9f247ab00c226d157921e49eac85e2909ac2ad5bd5669b411fc0499e627cba5ea3ff247ab3c4a8bc90f2595bc1e20f2df31f35a20ea804512404f9d310f9879a792450a85a980ca8a02b5c47e55e65ebd 0x1267e4be5fe53e41e43fdff1d841285d2244b9fd2e774e60f708857de122fd462751ff448fb211278ed43030ea5114b4d20299a89bc75fd7f39a20a9c5c589a94d3aa79dfce509ac73b176a1818e249a62a017a28bcb8a5efc2bd4e5662792ccd365d3183c512a75637a915954da99117aa908ada9fb9c2b96a6605947dc6006b0e71a6c556792773b12416a9483c4a0bc91d22fbcc5212272401a539dac5881295ff45aaa917825b01789e4d28a02fe55535e17cba3a113f920d66060543186a9a980c223d16f5580b931ab317854c23aa04d3152ab44dd08aa02d013d3c9d6627cb3ce234a246a6f12a6f24d54e1fcdfce7cc688fc906af04513805402bcfb20a7ca3ca7cebcb22d549e4835901950404a0365f9279af99f93c419f90f98791f977937945e82050ae44d6117a7a235311aa22a3ae26ce24897c8f8447145b08d4aa3aa42e27ce25f26bb7cbef388c051e20c4910a20074ab9262d53af389e28aa0be452220e892f2f12a954b54c5c579c5114f955f71c47d125e579c51724df2e3bec1dd932e3b8ce29511f44b5e7150b02971044a12609cfc962baa5724532208942af3f2529b102f33753b18d3f7fffea12c797c484c5f451552ab00f17514e8a8ba62ef318cd549551717f984679c5de65e6375077e5ff4f983a84d1415443c5d452a29ae98bbcc2325515535f97c659c5de63e60e6d01676bd713c0c7c))) (branch 8 (branch 6 0x35005e717950a28952553caa2ceace32cceac3cc4a8d148a9aaa65556756919e67563e657e018d4a84bce313ba17e5dd99ff702eabfe30aa407c50353009504ac1c21ec4717d9c6519953b950028d555754bcceacead2338d2ec473afabfe45573941541c02af3b341f14051d463ccbb30755d503a01fffba118dd57fc61d5fd5503560ba17d5742fd42ce5dd0d90461c2e87d57c7fd63ddd7ac962db181c21ec40d583c6f45aa2dae98de388e956556d71d671bf9cf9c556bab00567fad71345b55c0f45da2f2e98e7cee3d55a55c5f9d4779f9e79cf9a3b41ff5affd6e607a2e517574c731d478ab4ab6b8eb3f3bf39bb005c031f0eccffee302b56000ff902ed011c95a756d3fd7235d53ba06c88f9a2ec76abc04557f200b3abf8fb33abaabbabc8ea3bf3d2b7fd711672ee8ec882a0d74eaeffaf463baed911f2bcceaeeaf63b8f4fffbb4c797547fd710386df94272a17680d90461c2e855bd9cb1c1da7840c6358f777dd00aeff5ef617fa7fee10ec5ba009bb5604065878de805c9f500e3e5d31bc7b1f47f00957940d71bc7d1fc02ce3ef00f9ed5b7d81581af6b0be3b3bc02801e8054035d31ec0255e5035c7d00b38fbc03e7a2d07e779ebbbcbcec581ddce4bfd1995e1fd8af33ff806bceced01df960ee8ffa070717f1de052ff81cb1e5bc04ab4ff90b8059c01806ec0c6ab860414a81a822e01e71a401f011 (branch 7 0x5579a01103504c82acea0900f33a80f80afa3ee618f87b306bcf8dec35e7ff4de34d1e9af3f60620152a06a08b80300f3f0171986bcefa0cf802b402f38037600f6375ba5dc035e7f77a0d799fff31d40e5ffa38cbd9046140b18341ff03f774bf1f3a0890b740485d00c905064ee10f66e73805ebf00eaf9d01031f8f8203f311c1700b32a5fc0e9a15700b33fb418c0f68147baf3206bccdca3ec2fc0fa08060d1fc178fa5fe01a9a382f3809016abb8b0e5f8f9799cbebccf8a36dc2eb9459a0c70e1f00c1a25f5e7ebe3a0e5f5e7ebf572e40a78fa5f8f825af3f5c739faf8e83bba5fba0bcfd7ea8dda0a24bebcf4094d1f59818344be141a0ccc7eeee11838c3abfe30e1fe8d9046ba1c6f856f7fa35149971b80e5365ff1dfb643b445b1b4bf005d81fff97e009de868372831f46c385510347d85f8071b7d81fff8b7fd050e2d1683fff2fffa2a8a5f72063e8da5f1c0a19c6d0041a2008b038b65f1c38da9aadafcbe3703eeef5d016afbbbdfe8fe9dc7db951fdd02eee31aee1618b7331636285dd661775dced1e90366d777dd02a801418ddff5bdc53dff773b471ac59a46afb15372d6bb9da38c6bb9da3ee80ed1c681897c3bffa001a4050680e3f1fe148c1bf1c2d3c03e164780400980f408e408a13c812a0e1e02406a057204a05c045f204a602782205284f20450b808b80901bc0f02b3809e09f047f05c 0x7803a7e63051020848614205d0305e21a98528762ed08818103f3cc4c0ea07e8578944390554383c06f06d02f42011409003174c06f05f83e04284a862fc13e0e8179c06f03f82bc11f3ae85f471a33945f75d0d4b2ddf2e3c11ab02680ea101e81340a5d312f81e04a842852fc0d0273897c11e077318f046ac2f3896fdf635e666bccc54603480e141c2ce036d20719fcec36a649c358338970d62fdd8db590f9c61444620e184081340a17885a610a198bb41a06040dcf31303281ba11e250ee41150c0fe0ba04e8302280e0052e9f04f83603283a852fc0fe0c8139f92f823c0c2a301f00f8283859c06d7a0ec309ceba176e718fce25ba07823502fe1345e5070f12d022812ba625f034085075095f9ec08ce25f03f81af4641d2abca0eb80d9f9ee1bb874aaf283ae0367e7ae5063961a02f3aa5becf99874aa32af2e3dcfc97e235b1316d00e2f500fe68384225bd1b18c1fdc112ffe9b4c07212a15019701a03c09ce037823e40c3d01e810ba603a84284ae0467e06f038b41e7c506307f490850980cb80d023380de0731fa49071847349c368fa827f090c29c02a81751f370380b0ff55d4503204a8681150ec87acea1d03733a83d422a1350b80f02204f830508c6309faf319c73985c70347f5d03a845f8190abe9dbca3c366e419670223c813fe07c75cfff05d9617009a02f397a3c811b49e57587ada0d1798)) (branch 9 0xf19cd8250f5f4b22f33729a833902fe35dffe07578bce3cc2835e76607c761e15270d00c29e1bbd76361a05d403419c4b01cdc46bbd82ea6efe3acd2e680e6a102be2fc6bbdcd01cd438eff01f5dfc75dfde13dc0aa866f02cd206208ffbf22fe1fb945dbd03f318685db4de2c0cff87741b1732048f2106c6a18750db83c3e69941081a1e06c0ea07f20be41b4118170357c82f906d302e06c0f820a21c82f906a88c0b81ab817036086702e06f83bc1ffc331a00fbfaf10ce88fba9134125130f414a0aae981d043c2505144d455703bc230533821e13f097c86b8790b23ba9cfe73b0ba8728bf4616872ec21b898376067b6729b6329f1e71e0f4fba9ba91345950f0f2cd046824ba659f0741150f5125f9c411ce59f08783b086d0790b2377f37769c71c40ee7a7e17af39675a5403d5e0eb3231f0f4031eef61c3d035ce50cceed62f86b6ca3af58c6a1efec52bf9c977e124eaf4009a2aaac87a2d725f87503e2f415f25f87d317eaf84ef3881cab3c97e1ca1f17a0ae2fd5f095e6903b38bf57c2179cf9c5eaa07f1663531c2acaad2e39cfce3059b9c74aad287ae0767e72e2d01a40ff3c5e703be48e950f5115c10cfc1dff5635e75697cb5e5dde78e87818c47f7e15912963839c1e827c8428290417c842982104609a897210514820b82104f3821e12f08dd418c47d42d26c89274460c43d04f9085052082f908 (branch 10 0x5304208b90826a25c841452082e08413ce08784bc23f046da84483d04e828ba609a8a28aae0a67e12f09b8268318a7a85e1ba0bce09fcb0e95145155c14cfc2776ee1fcdb13e6c214bcf0da708a2f3f9b6261b770b41b82a9c3743382951272cc330d79fcd30d79e1b7718c4cb0dd0f9b84e518b70bfd986e87fb01dc2705718c5bde2fbffde3187cb82b9c1582d05fe40e95175185c17cfc2dac1e43d7eecb2a3417230a3391a59d4660c667516f0bdf418c5fa018fff70cda530d90c5c16ce0b4178318601fcdc0f9b7d2f3b3031fdfdf31aed03e5063e1c07503818507768176ef1dfd76ef5f55f0bb40c358ad9f9b800e8186b1768028be318c749fe33cd0701a7fcc6f98c0cbfe161b07ee705e0c419fe320631ac8231b05e70660d5686cf7961035e7f282e0bcea28e40b88c6bff1be0d385eb8359c1983580d20d79fcb08daf3b871063e1c179e161af3ab8a8c98fd27ffa0b94dcb377b0da987511abb40c358ad9c377863a176a11c19a0fff1ebf060acc16364b8233ddfff0f5af3c1f6bc8d3fe2e42ea03f175077c7dab547af147f31b6a4fe5d0bfaea45d02a2906716b166977efeba9b349dd4f7bafab8ad9effab81bd6728ba9ba9ba977f56a8f5e28c259318afdbb94170b5fda9fdfbf83078483a156a5453e06fff4b9c2c8ceb75d19f867778d42c368a0f06283dcaef20ca0fcbb0333ed77b06532ec0c831 0x7947f90a72bbc8314820a4bb03170525d8190620fe70525d819e1df0f7ce3186a6c5ceb1f008233410fa0171500683cba740ee283107541146570336ddc50633f00780f086b7790af8068162c7c0386d039c6fac6a01fd91af3d640e37203ddec387a020ddc82eeb0683e0196ddd61c86a0cc7d52c6353f8b38f3feb1fcbdce165565ac9001e8a1c9bd00637c81766f4c6f00080d5bd40540a328dec571946faca12a00e71946faca10bcbfc00e28018d63f92ae37ce37c1608fc2da2d7952a02a04b8039f803e631d2a02a04b8039f802edce3d4b796a52b2f3c36ced13accd56fa96f215600c603d25c02de4b9c00803848d79fcbb46ab7f557b92d595bef52de5e4bf4040c605c5a7f827a8087a06f203a0a403cfb01d300e09a8a7201e406a3300601ae00c038319c01807e0cf09bb418c0be80ca407a0250372294c0c21b51351480282b8028304f380283e03f0660096d421b4a8a28cae0c67e13f9b3a874a8a28cae0c67e13168318a7fe33f0df8ce09c18c2c35e7f330d79e02965981dde74678a3688275622f18c53b83d8784e0fe1e17fb01a738270760f61035e7f28d9f2446bccc170418e4e42ce8028a20c7e3fff5ead51c9e2381c71fc7bf851371f07fffa4fd76a3bd1fbc0af387e1ff41be148bd4c1e80a482a3ca430760f4bab83b07a5d80b0833f3883b07a5df0fffe3d05bcc3d1fa80cba602a8328fa)))) (branch 16 (branch 13 (branch 12 0xe0f67ebbe05ba061e8fd4065d301541947d707b3f5df029fcb8fce2957e5065c05cf5891bd75dc63a55f941970173f5d38e3ce368e59d72c71c7f7efb57329b8f8edeb743f9c501b955a0fcaaba65583ca3ea40b9560fe7e712ecabe05f0f7d91c71fddba6e3e3f7ad50f406a0fae983ca3ea40b83f9f9c4ab2ef817c3dc6eb176a55f941970173f5dfafce3a541947d707b3f02f1ab1d2a0ca3eb83d9f8145060382987e7e141c8fce179d9b8fce2b778819c71ffc5e80bc03638e3f8fff324dc68f2035c01c3f9c6b803d14e841921a60f920a90290c1ecd707b47a12a1067e7107b47a10b5c01fccbc3f72981c70e8f9784c3d082842ba744f2d08148548970873f3883de1ff103b71c71fc83a6e3cc43d14a842ba610290a912e10e7e7107fcc7c40ea95ee3ffb2b14a90290ae1067e1fd09cc8a14070520ef84f3f0a7874723f09e89de0bcf091af3ab1d1be1689de1e13e1480e00621548379a8e26cac0f62a7a69240a4306e0eae0dc1d8419f8020a41df0fdd41c00782b51ea547147970773f00414f0dbb887003f8af4c02951c51e5c1dcfc01053c36eea874a8aa8e2e0de7e14fbb6a1d2a2aa38b8379f853ed07003f8aff00a601600a9238a3d05170520ee7e00829007c3785840a0052a2aa38b8379f803c2976a84560052a38a3cb83b9f803c3647179999fff178c5e7a1e38151c49f887f71a00e40cb8da58d 0x305c20a4188875c45f0234bcbcf8342f140e40cb0ce5fa8c1fcfc15e71e9f07a107f0ec71c5c3ff0a6ce2bcf83f42d474c1e5105205c1fce0f3bb00c783fe43419e5f64740751051f5c1ecfc1fb4f3373a01d2a20a3eb83d9f83cdd81c0ad0b51d3e0a50c5105c0fcfe6e0782eb4ee96cda8a575474ab72ba2e53cfd34e8dc5d1433220b3a87c0bcceb37d4ecc8e057813e6319e825c5e04be1751f3a38f9ced1f2e3f052f3c318b74b1e0a5e7f718e5896fc14bcddd5b6bcb2eeaa4decbc97ce393dd67bdf4ab62ba2fd4653ce6bd2dd6703a55b15d1729e7e977651d2ad8ae8b94f3f4b3fb038e306c7d2ae8af0b95f392fd4eba774a35e659d7999dffb9c93acd8e0547127fc6c8c3ea7c14ae8af0bf5195f3f0579c497ea7f5b08e0547127d2ae8af0bf5195f3f0579c7a9f176c9a8a4702a3893e8d45d15e32f8b34e8d6dfa8caf99a6149b8ac9f0579c7a9f0d5758ffd8bcefefb0d98f22db02a3893e8e85e15f3218b3a85cb799a6149b8ad3f0579c7abdfbd46bcef87db8c7b40af3e31b66b17feac5b979f1ab1af3bface2e14d65fd74c702a3893c478e254abe2862fd46578179f82bce3d3fd6f878238151c49f8ba957c50c5c0bcfc15e71e9feb77be5d635e7c5c705d79f85ffe31af3aea0e5fab1c155e7e15bd9f1c0a8e24fd7003d0a01d3e0ad0a01a866cf916510028afd4607e7e0af38f4fd7003d0a01f8) (branch 14 0x2ee0c038151c52a20a2cb82b9f82bce3c1eecb53c916cb407d6c7d9dcb75200e0547127d2a20a2cb82b9f82bce3d3fc1ff6e38151c49fe05a5419441703f3f0579c7a7f8176629beef718e43d98f5e7ff6ae35e6f385f7c0e074008c706dff291ecb28c183fd5c680bf51cfc1de00f3193202dd41c0e801fdb4060c0bcfc1d2640575b621c0e800bcfc1df754d954031ab4ddb36b5406ad7e2c1ec195f768a768381d002315fa8e7e0ef007dc4381d002315e7e0ef006dd83efbaa1af3e36d435e7c50703a00463835ff94ff720da306ebcfc1de00f3192b06b61c0e5e7e0ebb1354d666d991f3736b0e074005e7e0ef003baa1c0e800bcfc1de00ae4e3893cf177f6623e340fbac7cdc0d6d225a954186b176cdd70e49bff44d463ea86ead51ff87a47ca07dfe185f76d28eee2bbac5db8b7ffdbeffba9f25ae836738fe0547127c1d75d3ffa7e5e144fca7e53868f752144e8ce4b5c5a86985273d31dad3cfc15e71e9fe1d94fff1c0ad21bcf43547a08a359e7a44a33f90da0f2814eb881e8228d79dd2da55148e0ef8760efd81ee6f3d0451af3ad0765aeaa295991f813e636825c5e0432cd99fc71c71c0dcd260f3be0f6184effaf8dd3573b6946b94b394a53c21b79e5c48b9c7ebccba47ebcce3876071ffafaf372832ef1ffac7af9b8f00bccd2ec56bed8b9a57e2071f8e9f5f1bc6ae579caf5adf65acea296d3a85 (branch 15 0x36606effaf8f8c74e1ab1fafbbc71fc0a059b4a1f370bc0ff1c632fcfe673943ec3573cbe48d799668fe052f33721f7afa2cc0e3f815e0772471ffde38fe05471c38bfe635f4af3f054a1840e3f5e775c71fc0a5e6e48e3f814bceeb8b8c7f029799c71c3b91c7f02a3883abcfc15e1df971c1d5e7e1dbeeddd45238fe05470bccd30af05710d9cf22d11fc0a8e1799a615e0a721660702a38f98da8aa01fc91ff840ae38e3f8151c49ebf3ff4fcfc15e71840e3f93d79dd71c7ebcf68200ef91c7f02a3893d7e7f9f82bce1c6fc71fc0a8e24f83bafffebf3fd7fffcfc15e71e9fe1d75c40e3f8151c2f3f057c91c1d5e78671af3815f65aae48b6b20372a683bf5980e3f8151c49ebf3fcfc15e71f2463dcb5e78671af3815c5c71fc0a8e24f5f9fe7e0af38dda982dd7d9e38151c49e669b833061840efa6fd00e0570d158bf40c358bb58bf401c30df6c37dafd00bbdf48fb52a8eebdddc5768e2ff09d9a137098ebb0bf007f59d7605f8003cc35cbb489b2d12e47f02a3893e68b7ddb4a71b2a7c6cdfe89a9537a989263183c3af79b4fe8982f8bb13f3eedc4c7d5a0b7775ab778d976826e6bfa95398fa24a30697775b15ee53f28f94714fdb9dd4bedf059cff945fb4fe2bf8a6ebb15f8eeea57ee271b1487034bbb2157ec12d8f75d04f8d8a43aeb9ddb51cdd782776a57ed3ee6a5a9417f7759ca78a7edd7ec8bd9 0xff945fb021b9bafa954728fdd1f15e0d2e6fde2bfe51a954776a4eeeb7ddd6c57cb3f69fbfc53c7c08c57ffe069777ea48069db179f1a90b73bbadf76e696715ff280698b6ed4beec9771bad04efc5951ddd6e36e6f94413e3141a765a52fd49ddd6e375a09c7df753e29c7e360067775b6b28feeeb63c13f945fb22fa26a3e36006826e6bff753d9ca3bdb2c8be78fffbff7dd4feec00d8fab41767f5682f65de7c9dffe3e4d65195be50ed0ed17ed3d753f281753881dd4afb9dbb15e78fb5a34f44e34e6251921132c884c9fb3c6d236cac879228df472ce992251572e52d5d64b5c972a672449604e0288fcdd697586cefac3d1be8e59d328ab97296aeb25ae4b95339224b0270144796681a45eb0d81e48a34d1bd74c9cadeae4b92e51cc09004e3fb5638f9c8e3b9c2c46d329e4d036206f0f472a3aae99515d55dd72b6725c9c05102a74987a3651bd74c9cadeae4b9473fca5fe539c6ce681bd79c9c6bced80be6839d65b93fdfd91e36c0f25d1b28deba64e56f5725ca39812c09c3d605b8f1f31ffd9187a3651bd74c9cadeae4b947302581385b8f3c716c06d178d0360dbee5d8e76c24b93beee83d7f63ffd96c1b7dcb5e76c24e1fdd235e76c046ffd9e3721bad67a3bbcd32897257995972b4b19ca92b01447e62b96c55d875e9e979e8eef3497957a95972b4b39ca32a4ac0581e59a072c5d4ca2ae4aeab95))) (branch 19 (branch 17 0x33028bba59a0d2ae4aeab9533028d9deb3417be78f8fd2ef9e3e38f81998fb0ec7179050397dcaac78ed645afd7516479bbb4e1af31f8b23cddda70d798ea35e76c3897ecf1bb8de6e5d32b2bbabd2e59ce5802b0fceeeb0efd34abcabd2e59ce5602c0e46eead8acb0eebce56c740ee3d63f7fbfb7680c6b5db34c6bcc7ff6ed14aa6d76cd31af37a79fd9c9d89eb49c0d03d0de3f055e604e9665d1f9c8c9d89eb49c0d173f7ad95e604e9665de8f478df8d79cbb74cd79df759f3c71f5f3bf55bee1e59c90bcddd2cd0579fddebd6157bcf1f174b38b9efdfb3e37efee3a0d670f2847a39193a957e57f5cbd98176fed4e5a1caf97ece4ec1fb8f78fa5e579813a5d1f9c8c9dd1f9e579813a5de935e774cd798e472760fdfa5e739771d04777ef0c635e7c5db3235836dfd9c8c9d2c3afdc765d60f17302701625d1f9c8c9d2c3afdeeb3302701625d3c793a58e8fc3b33b60058974dccf961c7e7676c25d737f71d06b606fd28e4579db07abbad1af33e3bf6723272f31f9c8c9cbceb76fabf6723272f31f9c8c9cbcdcedc96b880f46fdddb437ef0d1872fdfd91c8c9cbcf8ca2cd23272f31ffd96e6a0ef194723272f31efd7179af344cd2e247de93c6fdc3fe168068132ed1f9502b743cbd441a21a57144802fc456e150172f01765fcc04113defd8ee7fa3ffdc2a204bd6e150572f4419cbf76e8051f7171d1fedc (branch 18 0x2a02e5fce5e32fffe0e207becd0601aceb7e5fced84be2a063c7e381ac24112bbec068ce20ade725b4bff6647c70533c7bf71a5d97fa5ce359e76c2fb8d79db0315cf1f1c13f198345f677efa676c25d725b4fff6647c7053394ba5ea6373acae52cce8e76e15d32fcb3add94f3b61295f335e775e67d1ccc39af3b617f073cceedd00a1cc7acffb65211cd24f1ba0bdd1fbebffadc17a88129cbd6e15d172f4a79cbb2fd71fbec84ff63d67a471ffdb882ae32b166fdb925de3e383d1d28fc95c51fe5db70afcb9773029cbd66478eef1f12493c6e947e94edc2ba2e53ce5dae3f7d920f9debb58791eb1fb493ff07a744933e8fcf237fb4a7fc4790b7207ff63c85ade5e72ecbf5c7efb26e931bf61eb2bce5dba663e5e767cc7c38dfaadf73df31f0f59c5c7f7cc7c388e3775fbfa3efd8fb8caad277924efea3f5b857f5cbd9cba747eb70aff94059d6fcbd9db0974e8fd6e15ff280b3adf97b3b612e9fefeeaa3efdee0b57f68596af918fac652e8fc3dcbfdbcfe6e179db09747ac2485bb58fdf651c5db2a358f1759f30dad23f1d8bb5ca529baffc767fb2ff1ee5f7e879814e5eae3f7d957498fa5207b331d99db0ba663ece52b3e63e94eff72605394cdccf94dc7f70e5ff81ebfde73b612f39bfa3efd8fac6b4d25de37387b21005c5e6397d96a398fb323c702e1bbcf2f2ef183c0f017179db0fb2d0285ffd8f9 0xde73b6816872fdf65860f4ba5c65c94a4a44fd1fcb9d1f429e37fc7c70d025eb734414ae28852f4416e1505710672f4bf10fce3c7c71f06816e688295c510a20b70a82b883397e21ae054023c7c36c0ccce5f1e8c7fd0217fe0d065fb734404ae28852fdb85405cbf9c4110dd8a3cabbcffa042fe83b6fbb7503b434197ffec2236e688095c510a5fb70a80b97f388221b9025853c70d06dcd1092b8a21c436e1509710e7104443e17ba20893c6841218bc122208bc3d0e88b10db85425c4511c439c495b9ff8c2420d0edcd1112b8a22c476e1511710c479c45127cca3a215b85435c459c43678f1d04d2449e3420a2f510edc2a22e2188f3888cc49dc852c4433c6898f44588edc2a22e23ce24dc6f44bdf3c70a6666f7a218367cbafafb67080597220e93dcf3b6883f737e99c417f1f6cb974b867c71bd9c6bfcafe3f8e4ec7bb49bebe9c58a17162fef0cac58a7b9e76e395722d270cae9e9c7b91e93d38657eefaf0cac7ffdd4931fff74df5d9fcf7039c73c7bb49e94491029e248934a6ed31ed76895b74b76e152d7156714ff4ac694dda63dae86976e689895c51362bb70a98b8af38aa2cf95186976e689895c51362bb70a98b8af38aa2c1e8c694dda6344bffbad6e1531715e7156dd83eaa934a6ed31ed76b77a7b341e53be694dda63ff6c50d2adcd12d2b8a267f4dbadab1d7155b854b5c559c5315dd3d118c)) (branch 20 0x9ffad6884b70894ee59f6bb44bb70a98b8af38aaed2f6ac6b3c767a98897ffbf53070c5cbce2a8aeaa3ff1fcbac7e6ab44bb70a98b8af38ab6e96be651af3c34ad9b1d7678ff763b9c6ff91ee71b6e4f738db736e7171b67fc4dea623724e194b3ced849a93678f0de5b723ebf927f2c24e1bcbd3d9cbd4f175b9c5dfe23ef9b82eb74b7a9895e7b8dddda5ec98d63fd897a96a3ffd8fd3db3fd2e923ee9f9a1613ba03ec277422837b3890898e26afbb7764f7bff5db44edd1b0b77cb9dd25e6b771de45d0fe5d8655d8bd59957ff66ed176818ef38d3be6361a55dba5f31b3d5bbfc7bb4a768c7379e9f977fefc6ee194ed6e56f13bff7cbb0ca1743c595865390c58b67fab0e27ed4a60eedd711b8ba1ffec328c1b2cf63ffeffd8fb81cee4b4894638919702643d4e3e48fb63d23a13c7f86eaddd4f99a291b62dc2a9e553b5c971675b95672e4659db0eedd972dcc6354ef3d97cba3cafbe7a9cfba9f3347db70aa0b8bf39725d767a1919bff5ad0396ef5dfafb2cd79db0774bdb71ac13e073d4e3eec9d2287f83d7e6d003da107acbbbdf9f76eea7be62fac7ff1ea73ef4ea7ccaf3d4e5a778f539f753e6579f76edb8b3c7d93a4f4ea7ccfc91ea7ccdb8c247a9f336e2dc6a7cca4500e7a9cfa380f59cfbb76cf18e1a9f3384adc6a7ccf6c9bcf66e1f0f778d79ead8220938f538fbb665beeddaa7493d4e7d8bfbb (branch 21 0x7660f6edefaaf3289424f93a528822811bc39edd1f7661d1c2d619eb0be64ffee18f6e9f76ee6579fca8f580e579ea79bad4e5ad4f0567b74fbd986ddccaf3b60ef1edd3eeddccaf3dc96bef0f72ab3cfef1edd3ef661b7732bce5dc246bceeca35e7c55b7733561d21cfb30cf585f3f38fb305e75c1f1ff621cfb30cf585f3c785ec1313f6a83cae3cf6e9f76ee6579c4e5c179db0fb3d1b8d1dc5427ffad68dcb76e2ae771fb3e157c9f68e6513183b2c4a72ac8a2649a9324a96e4e2cf17c876608b372844724c5b34898a75d3a29abfc55fe3452867c6d05a9235badb90b7e1ce50e382c1d1b0cac2085c45735e195983272efae9ab31c75243c32aed8b7410bb03765e30e16815e5186556a61a1d9d190be65071515b18405ee1e75698a8858924aa8fbd3a221e549c53cecbecafc4fb2efc4c362563703215535593b2fb2fb2acee2487c7712ad443bf9ce13837efaaa8ba8e28ab4b3d6785a2cf2155bd5b03584af5a626b632b1f79c5950b555c20f1d72ca855a5595bb2178aaab973aea9dabf02b4f65deccbb50bc83c2e2b175d570baad751ac9ca40b71a7668ff78bceaf95bc8055a3ed03f2a1b42b3d77f3b459e2e3be106c00bb2ef02ddfd5a0101d5e81fe8211d36f6fbd43881596f141b6bf401b965c0ff4060f9dda58102df7008453bfcd6025d975ffcffe12f66dec4fe0620554080e085e3d0246683a02 0xcf108ab47da5428355fbdc710ce3b569eb56ca16bf815bf44b3db4101c271374c2281b569f7b79ef8edf0bbc76d53d6d5942abfbf08bb37de79bf88726d2fedb676db727d5050397cb1b7a604dd30021ef3c7ef8cfb7f1dbe175f0c4c313024ded810b7e6108f20cebf91213c5298867411fbdc775fc89a621d7ec64aed2a07bfc210d00ec7d112d0e515bfa0a7d9082ba11d8a8781c8b544530f044b6ca466ca7deb44653417e411c76ca3d6ca942d063d5fd7f6ca3b6ca93e7344141cb80962628989a8a7200a8b5fdb28edb2a4f9cc2203512de75739ced9472d95274072315120bd04edf91913c85b235d7fa0dc127f913a8c0833b412c27b4ad95101d85965c73fc2f0f25754ad074b372115191202d739318789d1d5be9eef79f0745aff0d3b94ad9494d01ff01c25bd0dd97e7e805ca56ca486857faab40e105816c017b7d1f3bbf34ed8592bb4af06784e053fc37ce52b6525390d0817a17b2a067295b2921a2202e4eab6c0e2ad96824171ed5912d009164c295db94ad948ce43550b03880200341acf4200598992bb4af34f0b781e00515794ad9490d7ffed0af12807295b2919a0bfee4155681e4aed2bc13ea1e01f557fd1c400300540756fa64aed2bc05e14f2df05f9fca0ff57101f00210697257695e7be0ff097adf9a4a0df9b8e3ea9481af5be21fef1d9d7c2b794ef3c0f7699dfced1678aabab08b0b6e))))) (branch 33 (branch 27 (branch 24 (branch 23 0xcbbfbbfaadc2580395db7fda29b7b72bde761ee5cfdf43bb4b02bf88053bd176005d022ebff9ffc0decafe1220181c104c7add19afd016788079cd40c35afbdc7105e3afd968d5b0317e887e70dd300a2cfdede7be3b7c2ef1c69b9bf088337de79bf883a6e6fe3039084dbb74dd2849f1dbe1753709b7bf9cd968fbb1cf1bcea07214f36fb0176f0833938fb4e4344f14a61740ce4039dfee6ad9024c2fafd8ecec440a7f84dfaebb1f42cb421456fe819f64207680762b380e43ea189ce04373bbf1ae5194d04390071d7ec79f39b1350eddaecf57f5fce6c79f39a20ab85c00b130d4c2d43393aa87dfc6e6115ba80ef3ab9ce70bb1e7c072235010bd00adf91213c83f227d7fa0a4017f902a888825ad12c257d83d65573fc2f0fac5bdafd2cdca954484c94e72622f000009b7d3ddef3e088fdfe1806a0366beff01c241d06d97e7e8bfaa0d9a07feabf03849200380216fa02777e698185d6788f38f05c50ff0d27691b390988a9a09b2a2ced73668600b920aa8038af05b29287a0b225aea459366ad7a8cd9c84eae00e22080ee09e7a0002cc4eb2c479cf83fcc620a20ecf366adff6b3f12b86d4366bdff72675401f6c623c05e69e7de94ffa3580f000e02bdbe9da788f37f06f9ff9c7a7c94ff56b02d801504d7b3311eabe9de01f28f20929bf0d607836fb17391ee5a0d666fe9877fd1bedf4c99273fd5bd1ec6 0x8e2e4cb1939bfd6d71a0877fd1bedf4c9cff56f5c9cdc5ce3416e2c8f0f41dfd36f75c6b6f7b781e0e1ec51ee59d67efe9f4747fd2ff57594d727ca72a37acadfc2e1c1c68f72f7af77f4e97faba2e536fbd4ce3a01c952762c293b7a79e5feb6f59dbf857dc72649f862f4bfd6df7a9856d03c1c3fd8c95274a6ee2e1b393bd3adeb4f89175c3e4a9396dcbb2dbdf8c72549cb6fbf8561e0d23ca1a19f37c4a3dcb4147b97f7bea0ee7fbeea7110b9e31d6d85b7fc490f89c15a12df3d83aab6c2cb12dc5aff0d38452a29f25155a0715248ea8d362a895640711533cc4cb719d153958e56f58f89557958e56f931ab30f2c4b7e46ffa22440028b7d32c4b71079979a446ff5445cb12dc41e5be6711b73797f86f2505ec688f62dec96e070927bd3b6f41fe7e8a454d346dc0e12a6555c58dbce22f6f85117b79b7afdbe8b395a73bbbf2b69b74dc04b075681edf4a57d316829dedeb5b78cdfe1aa15912dc45cef5dd67068bc57eae44876fc9455981ca4c5a9bb54e2b55749bdabd0388b7900140762ec405b5e9ab206980e40930012757f4c78b5c7b1d516caed409ec600f64fe13aefc4a0240ea034befd37fc9dd5d0734d926e5bf98f96bfe89d952ecdfaf80a2df49494d026f9302ab16feb1e7be008b5feaf36d059a6e13795b1e67e752c37c1e40f9a0a51efd839c16207f869c229514c0e551362ab207116b3cc4) (branch 25 0xc7345ad63e255be4c6ae43f9c3fe8a4033b7d31079979d462ff5525c41e5be7318b7bd0507bfc74bfd539716b733883841c6853be2970740faa79e2a39460b370305a97f36e1ab10f19c72ffa2ddbe98b6318ce398e9feaa8b8b6318cdbf3a0fea76d5b1b61dff452b7d316e1d18bfd539716b7fa9c83d9d0261dff452b7d318bfd549718b7060686f3df84549e5bdea98d0ad24f35b4a3dfbc172585f8ba8f9b709d5d55dd17a98ee3d7faaf2e398ea3b8f5b85c2af9a473a0ad7d5ec82821dff45fb7d31f3fd57d71ec7cdea837edf85e41e0bf2e98f9feabeb8f9bfcc03a5feabeb8f9bef531a1f549e374695fddd1a557fbf0b682eb9e8082dcd0faa4fdeb34e196163e717f1fdfe60091007ced7001be1509f7b3c7567bf660ae01a1d36d0efc2da0482034b736f8b00cd0faa4f3a4e3b05731f7d1ceb882338fbbe54f7cb68629cc2e6048207df44671f37e2c208dc82c4119b7bc180fe7d406208cdbf3b0e206f8a820ee040109f9f19c7d4b7f941fdd8485be2a0fe7c5b1e99fcffb81c601c5a67cd39283f7bef23dfb41fbd104671df45e342be276bde6922f240a728e385e06845b017eb627e7d6870f9b7ddc2cb9e3032de9e131f40aa06286d42c3c0996dff40eb7d31f40af0640d7fa86ae3e81302a5bf05c0c6f5afd5ef7cc6857d278ee02b0b40a1648f56f9bb5670820cb83658b2c525d9c2a57bc55865d3 (branch 26 0x2e063fd43171f40981503205b7e746b955f0b483d950234bfd57d71f37f98074bfd57d71f373057c0d0c2f1ba3df85b4174687d5242b721415be2c03e3744f0fe382c7ce2fe3e3d0d2067c0df5a17074b35e197d7d702e0640d6e74bfd432da0b3a85c0b6f5b7bf666b6e08601f1e934db42fdd1e3744db9f1ba2dcdb9d2687d526c78e1366981628663e3d278edf940680a86ffefd02fa79e5efdb8326e668e58785347cb6f57dbf5f660687c703233043b1f7cbbe9e3b0f96e3ea07f82ada02d3865d5f719750e21668e587cb68fbe761437e7410fb1c3a3ec32db9d8f7d32dc7cddc10022293f3f5025e5b8fb8cb6f85068bc65b733e38e39a4cd15270f96e05c0d0968afa112d7b79b827dddb8510a24a4d44b989a51ee5d44ec0aa3e73b7e42e16e8e9f9b960d2e8bfad707081184d4543c118250560b3fe82505adf4c138250560b4117fa894145c1382905a08b7224904fe8a7c22ef73154eb5c92156d93710736effa0be467afdbe9235512a8a55ad461bc128291ac167fa8adb416756b5148d60a37b95b1a41543d7699e62e947bf7a03193a2880f3b0f0520b68a4293fe8056fa741677a0b682dd5005fea04bd079ded07baa00b74707409c421e0aebcd8077fd176df4c14d05c8478ff55d5c78dc15d0349739ddcbf3befc2efc2da0bad00071f3a5ddcba4cfcee3cfab8040506e06fae0e41e02bfe8b36fa602 0xc70ff5595c70df05941877fd01adf4c057fa832e02b7bb5420c1dff415b7d3051fea2ab828dcc515411741bbdb8a3388da1a2a4f3a51ea7f3f5965007adee8153fb96b6e08e63ef977d370efefa30bfbe447914d1c9be03e06ef37240dc4213424493b5ef317f8b0523ced1c5166876ee648947d7754885ee7f8bac12f426df755827f90e850ffc3dd29f5afe15d736e0a2db9fe0550ac959619dde588b3b7054aa984308e13428856ff52284eb84508e13c2882b085b9a416e3f0221fbdcc8d3adb1c855f64dc41dff424c93f5fb7d275266f08dfea496d059d456a4556d52382b08a36846deae6ee342afb5ef34846909115113f3284d499d27fe6a17e52143c267fd0ae13dbe98da13c2a7faabae11c2784d1b377647cd5d21dff424b7d31b4237faabae366e7cd5d3f7609d0effa12649fafdbe93ab6a93378da11bfd55eda0b3ab68d9b9efe171076e3c58b4bfd55d71b37de0533e748bc145e755f18a49d093e86a77994251f693a0348d01e0d0f08f48e149ff424b7d309a13e93c276934274237fa922f43e77b43eee846dea8051003c3c1c26fce449364e856decc8f4782d66062f8bde0d81e62cbabf01c07cc7d3bf1b62ffc44e9528a60f4267fa8fae13c1e6f85074bfd47d7079bef531efbd811fc6293e49f9e7526ef272e7ab1d498939b7e746872aea4d840d245837d1f91f336f8a83f81fcea1df300ec4d1))) (branch 30 (branch 28 0x7a4e1e2f1f3a45edfb2c3c5edfbae9fb48bc750ea86c1e7a0f3423e937106498e61062e841d0a3c4bbeee797fd3cfbe937abdf146905b0b83de6be6d095b91f8e79d2f2ffa5fea4d6d059d49612b7a905dc6849a39797fd2ff5295c25f35850dd1c125dedfc2be1bde460c0d27e534f3bb412a05df23f94b7d062d6b1073bc685492639841802a44a6414c63e20808ff5055c63e6be6d011bd59efe11a1f5498e696fd5ef81c77037a5febf356f8507cf7996df7a9b7dec787f482a58e1074f7cb8d5bbe5b42e4e746812afed8553c02ddd81e1fc65b7ad7d09791b7c541c2484ff300fc4071cbc9a6e5fe7b5c1b1886a46928bc722a2c73082073aaff7e2b45f25ae6d407ae973dcede947646df7dc8dc8140ee60690affc2f77fe761b4a2105d93715ffa3f79ae0137a873bc692081ef05ae0137dfc2040c0e14c6dce455db99f82e0171c7a369f8e610786d7e73e206e8c0c3e4b48e48af96d479175f0db7eaf678d15261003c7080d41cd0d2743af395e3d8e61040eef0adf30ab438ce764e7b9e69d74c8130ea849c730820737b82b1a1caf1cfca6b429f206e8e17c8dbb9238f5bf0181a20f2c545e2206872bc7be40dea178a837206872bb7a881e283bdc50ef5f41c5aec9c4efe40ef1a1caf1ec20efe8b7d6dbde821a10f229deb6dc84f7fcafeb6ddc81a1caf1eb7aa03e38ce578e7c30dd1c3e4b5b4911c206f8 (branch 29 0x40d0e39f0c372f8dca0caedce35bfb140eea1dd946730b142ea2fe34395e3d8e61037c206871cb736fa81015097606872bc2081cdf140dcb8e3f8382eac71d39c6850526578f61040ed40806e8e1f25b52489d81414395e1040e6fa10a616e38ea061cb11dc0da768077c285e50faa4e875e7a4179caf1ec730823180c89abb50c792b6ff0b1b5c9db7d67aa7858dbe53d52b3db9c2c6e3266dc59e36d95f9ba158985b786f023ed103f3e5293b8aaff9f116b3cc4c7345adb9e255be572ae4380dadf47dfc94a57d1280be03a972ded25605701cc52df0f30b6f0de047da207e7ca5277155ff3e22d679898e68b5b73c4ab7cae55c8701b5be8fbf9294afa25017c0752e5bda4ac0ae0398a5b88f062f51f68812e5bda4ae5f6fc4ce8fb6f692b971b99bd3ee19f7d8f68f5dbb971b9caee556268ab6f879adb9a3ef9d866d87849e1f722e1458407a9a34a078aff56bd69ae298da396fce8128af7d1e8c744ab7b495dbb8a5bdf23795b7c2e3052b1a4f7d16ef9dda0724e6df15c6682277719714bd25157795dbb6e24ad516d2bda4ad2bb8e9bdf235b7c16fbd4d1ae02e3b6e279d08f46be46b6e68e1cec37af3a30a44bdf05731d2d26dde2b8f17476f4b8b37979fbf6ed1cf59c7edfef6e49ead71e299a4bcaa71bcd2d26dddfe6df14ccd1c341b3a25eb1dd8540e6920f71a1f3c50b6f07b7dc8df9d06b6e8f4645ad 0xff734549e78a0f06b868b148507b7de16f6ef4006b6effaa9f7c3c39f3c5079bd5d7b985be61cdb9870a68bf9904bfcf596ff666dc1f397ccd52ac4d1c39d9dfc932ff7f71a1dbb096cff320efeb7624d1c25fe7acdbb0b853f347aba4779dbb397debf2cb7672fb7b173b5016be485ca34973b423fe7b274e506338a71adc7b29f4040a690251056019789206b9ce0760f022df4094afa08c098116f692b8130320837bb8c5e345d02eab7078d25cb0d27e68edf091b79302873496ee56692b6e1c1e349739614d0dc80bc7f9bde8061ccc2a3aeee30b7fa3b01e6fce87aa2bdf47a32290935b7b3c68a0f20ecc2d56627c390a490ab6f678c1e349b7dfef7c38006a1a66869360442f485ef15d4c10da581b76686deee3d98176fd37c8f452a53ecc0bb736fc7749ec9d39733d0483ded3201c0281810263058fa498eb9c8fba2a8eb46be08c4561edf4154afa0b690e863e821052ded2570420ab7479462f2087b7d17d2be8231f5bda4ae0837df0869386b66857fba40f34118faded2576ee3e820dd57cd0fb4ceceac5ebf2befeefec343b764450f9d963cecefe6f771a1fcb36605dbe2919bbc687da63d70b1bfc93923436e7da674bd764e9cd0fba41da647d8d7e08bd4d76edbef5319e3158d63ae72b1ec0e7615bb3ce7130261ecc4546bf55be35d80124f391a3ad1c03dbe80295f4088016f692b80edd1e518bc8)) (branch 31 0x21edf4014afa04400b7b495c076e78f1c739613d0588a31678d660b49261f180c1a9263a3ed32e06f8c2232925ef9f6998f06e3a59d2b2a687d4e9be1eef1f53a6f8c5a107a5403e6d6420b9f744bb01a3185d066ded257dd99a298182f061bd40ec4fba25d80e8336f692beeccd14c0c186fdbd9f3ec069fe3cfb01d066ded257061be133a0cdbda4ae0c37df115bf84625da8e8336f692b830deae4cc49d16aded2576ee396f57c68f2849f603a345bda4ae6dba7f8f3ec07468b7b495cdb7de0e11a039f75d403e90036dfd3f20dd16b29de380782d2d71cb7f92de5a05688cce39e3b6acdd59e3829a07fbd75fb0e7dd7500dbef533bc6b6e0c8ce01f4f60facc4fbdeec7af855da67675d80e6ccfb01bbc7afa03bb01cdfc96ba406f2d0bdaea1471ad40ef4e97e01c945bfbae9e4d1d7ce1ceb6f6f5b7c68118fa846700a6e4e0da0f5d66639ec2ade39e9343eebd6e17b54c6e301a2981900e6cb44158e71e58882528072acda50d05cd13afb497ac7e3d03b0b140f3c7e85d18fdf1f8d06ffdd070593b53fafda7631ff683d3d483aaabfa40ed67bf7f96b1f17fefa7741c7f5fb4eaa241ebf8d29d873e41e7dcfaee40a5773b0e7d776354e7df569c83776a9250abc8c57e3f3ebe1c636fe06a92573e41768e7dc7e3f3e4141d73fe41e7ced1cf9da39f5ffbc8482e42eefcbf3ec74141fcbb8955441c7341e7d8f (branch 32 0xc7f1838faa495777dbac251d6a7edfe35a803c013fb7fdba5f2a96ea9fdbfc780081fde65b7b69b4de547fbfa101ff4313e3fdfa5e7b963a77e979ea68f63cec74f3dcb1d2fe80e43601368103dfb4f8ff7e976a23375e6a0710fad4e9b74153066fc7110ad44c0b6a1e80d01afd8a065ba49a60c9f1f8a2a5ba49a60dbf4adafda8cd434eb52fedf0b298681a039854f8fd46cefedf0b298681a03985dfa51d3dfda802c3a4fa0e6477b20fd207f8e1bf4bd7aebf105bedd648531febfd080eb52a82a3826548a5cfd06395ba0f2a44010e8153bfededa6f2a44106dfefe831c2455a9540f36ffdbfc70dfa5e64966d13234d05e4901323aa06fcaa72400738395a8dd4749256a54804fe233caa725206b148ea41a0c907835921ec81cede71ebf105be9c92f640e7777bc9d5054803ca96fa52be8432a5bdbc41065fe18d126aa0cff0bff4a1fe386fd2d8ea3dfa382682a81bf2a8070913bfb7f9bf3f429255541524cd3276fcaa54640e112fe943fc70dfa5b1d69bf470aa08a6df455cdceeefc95a64e9b4fd550b2a7862123fdfd5067954e4a79237f4071647552da3ad4a9526302400283f6eb34f8fc2f86a123fdfd500f929e48dfd01c591d54b68ea549810900520fdbacf7e95da42037f9bb8a16207f8b4ef4ee817d2c01858e5fefea82afe80e2c8eae5b4698a09b759eb7dfa3feeeb7451c290aff7f5481cdb4b 0x389b759e0b12c2bfa131bf4a3fc372c2bfaeef84812c3fabfc5a048b5f5e825a951ffc919c6f524881d44e15fd189d2283ea816b7fe3be15ffc901a3a77e2b5cfd223aa01110eb5130e4c8ead29952346d36a54f06f872347f4ab056ab5130fab4a5b5f8a8e5539347f41ceb52a813214ca6ad1bca910786fc511a3fe893903eca7b34ebe0064696fa7f69fea02d736ff534d25b7f42edfeaa95412a441e06f0cc69e6f143fdb4da6f5c564a265ed4bb7fd6a94ba6f58c7cd6a8e3df6a6d511cdbdb4da6fc5c66e7ef12b69b8a938f9ee00f142dbcefb01a39ed8a0d1dfbe8df7886cc8f8e0bbaaaae71bc50ea4f7a9efd8b69bef2d5f236d373375639f3e1c37ec41e36d373bfc383c7bf631bdeb5ff7294fa8b84f7cd0faa4fdf33dd03b8b7f7294fbac6fee5233fd4394a74d46a15bbd5deda49ddf031efbac49e2ed9bc23ea93fa85294e9b7d9ab70eef183c0496d37df0306049f73078ff6fb992639887f5ba52aeb69e1de926c4d0c761b69b4df1fb524f49b6c3cff0fd216d37b79a2f73896e8ba833bbae1157a6deda6d37be468a8e1aa73bc7369be1758ed28d6b371ef88ab13a5b4da6f56d6268e1aa73bbabf9b556d615c39a0eeb140f23a37dc8dd1f1eeb60da6fb2e0eeaa3dcd0775b0c7ed493d26ef0f0e7146ebacdd1f1ee844da6f551ee636c53d4d1e2a2b69bdf967cf9b4df7f09edfb3e7bf94df9c537)))) (branch 38 (branch 35 (branch 34 0xef5b39468f1506cc0ec2c2cfbf91c39e8b146d4c0b6b499e471437f68d1c354e77756c0959c51b5302da47c6dcf756c2a51ed4c0b6b543cb148ed46b3ee69b468913506779f0e11b36bf57252aea7f49ed4c6d45d27ddabb56d211d2dd5b34300b7b62994e3fb7b69b4dd3ef4e86da6f7ccdb4dcc80776a86ec0f369b9cabbef6e9da7874fbd6f99b73e8e9aff0e9f0ef6f999f4ca7d1d049a18517b7576536f6d369becde15dc3c40a7c68f4b69b4dccdb49e87e23b1d36f6d369becd406e8b424c78b75a3b696d369bea940189345bad179b5b350061a51e3007bbb95985ac9b7d5fde018203457bb983c757edc7b263d3bee46fd000743d6c5efb745df7b73d19eb628b5e777bd4746fbdb9e8d5e8bd3b49e49fd930be7dcedc2dfc3a9ea6da6e8e7b4a3f483f1ad6d2967b394f5d063d9efbf9bf1d745cfe714fbddeb27a039d8dba0ab0bdfd24a2d36b46d369bd66a7a1276eb75826d3737ad69b69b9f734da338ffaf5d7fb4d345d419d1c30e94e296d37e7d8fb690a8a8bb805a2ee0175e9fd47f2c7d624ab3ffaf7294f24bc6a7a98fb9f74e2edfbe6d3728885487d4c636f6d369bddc6894b9f0f151f5318dbdb4da6eef02a58d076a071b5bad3e2b8ecf1a1d8efbf9b47563bf46dd1f738bd291896d3777b6944503c74c769f347dce2f154fb4de9a6d206d369bd5da801ee96518ed4c09b7778dbfb51dbd4fb4d 0x6d37d5a317933937af5d7fb3b6d37abb8ed3ef53ebd369ede8fafb778eb77224e7bbf3e4fd9fc7b7a00c457bbe2e7fa0ddcff7b4ffd0d94aba9fce6531ba1093eed8475e279cdaa6deda6d37b1ed493d73dcf4f47bef632b5ae7d14dbdb4da6fcf2849d36f6d369bd8f6a55f66a3475a08933ebd75fed37b3b6eead3b8cd414f18fb3795f8cd138ab21c83c6689c7fbffa1f295753f9145124ca636a23ec188ba833bddb4da6fbef63c10f5d9ada6e6f6b6bbb69b4df9e51eda23b69bd79f76d149ed6849d3ceba5bd910f49f54dea02ee5aac93e7d5fd537bb37ee55f6035ebb20bd5dbafb0ff40e52aea7f218da29924d1794d81903bf50a52aea3780d1a4505ce5a81c73cd149c745e7d773df7bba2f3e7bba2f3e7bbed735c029363b96a064026d3744f1f8a0b7fe2a3f10ffc5cfe35393b4a1252251552ae878f8e85612bb0af21fafaf8e081edf6eadda10f4af4aed08aa57a57616cf376db69ba6dba5fefe8ab87ebe1e0a750a3751903588689e0dc6fd4dedf4f77bcc6fd9bc1a7fbfba2c3fb0384376fb7791cebd8580dd81a0d3fdfd3fb20f50e7c3aa36db103c019b756ec4f862073fa7f61e0a7614f36f37f033fdb6db6d379fa2b9d858f6d0f8f7f5cc1f7e7ff7fbfe1e9dfa9313039fd3fb0f1bf5ea033fdb6db6d37eaddd037f57d3fbfeb003cc470bf84bfa7f61e377fb6db6da6fbbbdacd07bc1cff4706e) (branch 36 0xff71631d8a1bfabf151f6fbdeecb6d37d4645be83b16db69bd9c03436da3c8060686fe9b6da4745d806df16019d8f1fbb076e8ffbcfeda6f743882382380a898ec50dfd7fa77ea7778a0a87d7dfeb065bbf9eff9b720efeb77b036db69beef5f56fbf5f660763c70326da3a0dbb6c1e3fdc6edb6d1eed6eda6fbad39b6cdfd1b7df7f446da6ffd637385c1fb7f191f6fe00e8dfc047dbbcb8e8df7171ce6323edf792574f054ec5cebfc1edd0677867f467f3fcfbf8d26fe1ee5f3d8a9aefefffff387b576fbcb777907831065fedb6db69bf56eadbabba320763fbfcfffa5ca7fc07981dfedb6db69bf3a0ff8d6d197b877fb6db6da6e28d20ec41adffbfbadcd0fa9a36dbb6ecd0687bc1cff470833ba43b77fb9c77fdfcda6fbbd9ffa0d18d6d1959b6db4df7bcafa0db6da6fbb535981d8eec1dbcfe8e836ffc682f873a91c37b448dd89b6dbf77eef144703a5b7dd6a20cb6db4dcff7f9fdd5fdbefe836dfff7382358dbf808fb7f03bbb1d08fb7dc5bb22f3859a51f6fb8821a23886ffdd93f5b5e78c77b9ec7ed0e70be0f835b9c8f6ae0c81dfc59ddf841e0e41f7fb6db6da6e47719073edd97f9f77d0090af3fc1de8f95f4837e1cdbbfdb6db6d37a8a75714831d8fbb9dbb71bfadde29beef5fa1045ff468d2cf7bc9b6084e237638e2e2eef040366d921c7ddea375a86e62d08fbff36de888f111fdd91ec5fdef (branch 37 0xe073efcfd9ffe489dfa93a91548db897f4da6e48ff7f9f13ce9dd91eff6db69ba324dbbe16ec8fd5bead5f03437f66db6d37e741ffa7777236db4df76a6dd627757b59a0d0db6687d4d3ef62f6db69b9fe0ef757f6fbf9b4df99287feb34f14efb8aa46490126e86ff7f67bb2187437fbfbeefe306c50c64f68f4304a363f73f73763f96b8fbff7a4b494308e362ee0bb85c50194c24e309ca3f2db9458a3a3f2deff9a5ee10bbe1612c277fbfaefa3778ae748584b09dfefeb778ad19c96a3cce8cda819283da2989d25c4eeee4df7221eb4babaff91f821b6da6eb28897a82906610b6db442610b6db4dd1f6ef857c09525ea10b7dd3cb763b2570520cb6dbf0598d2f50520cb69b8cb40e10b69bdd2d2392225c97a6d37843d5a34bd4186d91943ea68ffd25bcf486f34bf1b414833091b4df9aaefdd8edcc7b9a962bea460bea377d3bf75bbbf56f4fb9ff53ac0d7181addfda1cfaee71ac7e303f43c64bfafbbc94fb13779fee7d0be9fef4936ddcffbd19db59fb1dd926b9ae1232c6d5dcfd214d1336e857f992d88799d2583cb7b6db6da6e2f181a7b5d3dae9b83c7ba15e3b6cb36e8ef62dd3dec82d0559a2f736db72b3ee6db8bcb3ee6c369e93dd0aec5ed3b3b54b74f7779ee93adf77e83bf8f75c2d965af68ec7a6c7a5668bd7aefeefe6db6b475e48f8db9b7c523b7f5e91c1b673663b8d7ac81dbabf57ffcd 0x17b9a6d6ecb4e4cd17b9ae8d87ba15c90da3dd27776f136d3df7b7a7b7f765948a7052bb9de2bbd4f1781b12da6fbbe123e36db69beec8fed9b6db4dceddeeed26d37ddda49b17abdbd9b7b70f53036da6fbb406eed233ddda4f2b345ebd09efe6db691f1f5e9bdf236fbb1dbbdba2d23da079eddbed1dbfaf4dbae137ef559f5e9b5b6e228faf47dcd17c037db08bad33af776d37fc6a04a490020dcf30f41863ed2716fedb4dfdbf6bfe31eeee46db69b83c6069b6dac5719dbbfc037befe6d37e7176218a9e938b41eebd83da512820f03daa531bf796a96fa0cf247c7bbf96ed8c3b1b4df77c2a85bbda465af6ecf1ee328dbdde8dbb6d668bd7aed8b16db6b481e46db3d2716f5fecca0a369bbbdb73d56fd6e82ab248fb071e960d103be0cda6e6da6e0f1b6db58ae33b77f80edb41839bd0601bb034f57b0dbe32f85daa5beed4d56fedfb9acfaf5ba5936db5ed6291b6ce033693e9307e7980fa12317b7b6d9ee13eb489506a61ea63ed144f9dbb48b1080dba4079806d1c525179f22f3e7bba7d1743b3a8bab73bcfbfd69238f3eaf45d68357bba44e8435dcf1b462b7a5731f75ebb31129b1214db4f476efb9a219cec12f56db747c7d7a6fbbe16ec76f41e68bd98b74f5f455dcfbf606ded58d7f73d91ae0d7bb2d241b8475dcf24462b2d337d7a8c781cda585adc4457b44766e3123ddcb916f662da57d48411))) (branch 41 (branch 39 0x1d7731194631b491cfbf763fbfb77ecb4cd3bc2ee0c5adfb6eff4985331196e9e5bb1da44481131d9bc0b498555dc6503b58e192615cc41bea5a9e8e6bf07cc464db498315dcf25cb718c1d44d9f8b4b7dbbfc6e7e229c98f2a8943ad87c3429cfe9e7f2ff96b44fcae76ebffbbff83c3e79fcb7bfe6f3f3bf2e06c78817bfb7778e3daa2cfe79e3577d422eeb1fbbf9bc58fcb567917758fef0fc69b64d6858b636ecdbb2d7fbfa7f6fa810522dea5b6eadd898b636ecdbb2d826fe9fdb286db69bcdcd609d8d0abf1fc7f7f6b6eb858db5b1e9fefe9fdbea0414b756ec4c6dad8ed04dfd3fb650db6d37dddedbabdb857022886fedcb9fdbfd159436db4df7a9bafde320686feb7f8db6da6f56dbf846471ff1b4186eff087890bc22f6dcfdd05516a42fe85c5e7d853bad8fcdcbe7b24695d3286db69be88efff89637f4888b7595d21e7b286db69bb84406da6e67f60491fd0b4b286db69bbfc1e24af294a8a76dbff024cdb6faa34e8f9cec3b5eaa845e3785155be170b6e917b9a3a93fede70184eef63bad8eeb2a2f0bda3b91d5b916db6db4dfab7ff8f7591650db6d37dd12c581a0b7dd12f796aa3bd5f82803c54ead16b6db4dff94a0db6da6ff28343dd7f1b6da6fba5354a37c4e9bc9e3d56bce3ffa5b6da6e68bdcd7777fb79dd5fcda7a293c455c71dd3c3d637f01b58efeb179d4a5b496a04e2e6d6eb23e17 (branch 40 0x6d37d22df8f8de52d43286db69bed5e10303dd2c99436f765abe46df775536af7ab83c78bd0f1db6dadde9f4409a6dcdb668bdcdd9ffdea85e3286d37650aec7dffbbe01eed8697b4bd47b0a1b6da34bda5e9b6da6e379c697b4bd47adb6e4452f71eb7720697b4bd37a887fe34bd47b0a1b9c7adeb63743bea51d5bead1a5ea13b6cbc9bcd56fbfb7a24a06d374bd25f83b1eb69ba211ebdeb3da6a8d87cf72ee3bfc41ec57f3e4f6f2f23820d66566a26decb7b6bb6f86ef613a09fb666076e07dec71aa526c536d615e0c4d2736f13e607b6db7acd03d81483737349cd4c480fb46f009bac09c209af2df69ea6948ed26dd0b505b4dfda078c0d36db5bbd3e2b8cc0db696687ba16f5efaf5dfddfcdb6d6853c869d8faf5f2c4706ee48fe58dfff1a2a3837ddf0aab7743b3d997736cf742debd36b1fb08cd58c21334df7d4ef617e11cd7b5b64b5266b3b49761ea124d7946858c47f63094fb9b6fe508ba216881d0ff06ad8548f66e6bcd93d6d3c9957ebd01bed35bfe2e6c2d4289b9a937b535747a9c51d7aeab7fb38a1b7db4984a7bd51c2f28f6ff114b0f92acdcd49b29aba1cd75f8ce393ebedd3509ef091cd467bbce0dd8515cca17705372f76dcca1637ddc77f920d8cb13735e139363694c6f228bf3d05c93ddbdb60bd9816e7dc77cfaed1505e7fcbe7fcfff2c5a4a0eef835dff575a1e1f6ed29dd1f4a545 0x1f73434d98f855a89f86e686a7bf8b440c30fb1c53c3c7c0c30fb77f86e687f2da5a84bda25afc442ddf219ec91122fe2216ef906f64df869287fe1b9a1e94229470968af630ab774e78efed0d245821f72a3286d377ea7c0bc431aa36819740e4f7a4d031f2570967f7d37774a1f4ddcfeefc24f770a736a8da7f77fa1bea31547efed7943540a456a138e82f61b456db68eae51057736db6d749b546d26a0fe707f6bdb6a89060219e936e8e5dcfbbc0688f4fdfdaf6fca3ca1fefa8078eae59437d51f37280baa32baa30fbbbc3f2fbfe78e175cf2ff2ff96d2fea8c9a7bc734102a36db497d2d40bfa3021de9330bd29ed2ea25eec7d3fd51fdfb5ede855e69398e8e9ebd628679f4ed69376a8db6d74704dcfb5e51ea8ff7f4fa87ea77384ee757359eca1b6df6a78d17aff5efad46eff9513fcbfe5bfc94354650db6d37addabaabbae2b31132f64ddbf6df6517b6fe8e1134fed9f2a8076e07fefc3a9a097a626039b28dec53e551c5bfd3134dce7aa04c076e07acc4e66f071b286fa977e7bc2daab840e062caba1cf935066d53576ff55dd8236f44689ab526e6a7f4fd16cb873950283f6a8ea096e3ed4dc206472a6a8a9a66daf6acf181aea093953ad475eb1fb26dbbc2ede6d3a82f9a3820b7e9898cf542b99427513da7ae1c397e9531fa53ef61db6da6fb52f698e89f1356a4dcd7b657254c7d17e5ea8c9bf)) (branch 42 0x53b9a6d74c4d5a9144dcd4fe75da56c9cb96b8a2da8db6ff887f45b89a289b9a9e4ced255a8e6e28ebddb53b4c47da9b85b5077a8a3f47c1cfaf7d42edf4b6a036eb85ed68e1ece6e28eb50dae8871356a451373525493b4f2ff8d539e6a28953a3526e6b500d00a00a9aa9436ead516d47b43068b835f1c79f73edad0d9cf8717bbbddb7b9401eb25bb54650da6e13517445b7dbbb547295caa72df6592a3286db7ae3f3b094aba4294fa4494ee91252a291250d6f2623b3e910a3bff6f6d2da9f1fcaee43d480cb7784b7832b79def7f6fca113ff926ef2e97aad54896ffc69a97f5465d2d46ebdf8e97f5465f1ad773ea8cbfe0a4ee28ee24061559bd169aa4ef27559436db4de289b9dd76c65ff1d9463f739edeefb286db69bea8bdb7dece25814d97925feff6d37f922ffa92e17fb286db69bef796f53590a23ddd1b7fb28d48f2da8f26eca050b0306af9a16a4113fd9437d485aaaadfc23d48946db76d94bd50167fb286eff7a103104b17fc95bb45f24a88a4bff6a2c714019e2fdd9a77f4192369be8f6ffab7d4930e3104b444dec919436db4df7f0be0916dee9ef0feecb4ffea497c0d25ffb524b505fedb6d37dddeda92f6b3c7a92fe3ebdb246507a9348c919437d49a3da9a36eca037f312fa481f5aa0fee8cba938892ff0369691923286fd5bea51d4930e31292ca1b4df7f08181ed4596ed648e550feaf6 (branch 43 0x78f6a5fc0fa5a46dea4d1ed4d1eef46ddb64504c4cfa481fddda5a44b5097a648ca1bf6a754f5b55655c2265ed57b7eca1c76ef3164fed9f5a8648dd927f8e88c12ef83edec179812606dbb2878f702a289d3aa1fc93decf1f5a46edb648f11e2a8a13aa7d6a19437649d6ade607d52451373faaececabc7697aa92289b9fd6bb4e2df37d6a1e609d52451373f9349df8d8891286f0a71ec958de52fea8cafaa25a4fda5ff39d0ecafaa25d44b955b09d8695d9eb286db69bc128fe024ff5e71c498defb9fd536d78da53286db69bebebdb5e5edbef61605ee24d9422d4822694c91be122ffa9128c91b6da6fbde4db6481ca3c49253d7d53db4b949691923546fa03bfeadf54ab9231c489691aa36db4df41f85bf8582596deebef11bffaa536d65fe05a5a44ba8d299236f4237fd493e266381ba1a1f694db6eec0a6c48fe9b6df65708a9a5d4648ddaa558540eac6b36b844cbdac76fd9af65a2f84dd2d4713b54fef23aaa0977c1f36fae886e413dc4d595144009fd356737144492534a649e49f3b5670b730778fd93ed8e176fd8153949ca4f69e9b6acc1374bd2cc533528b540b194d35449ecafb51ec0c9a44d1ca8943c8939520a49dfaf497fd3b5be452ea27393b2d3bb0a3546db69bc4b2a4dcd4fc3d639524ec5fbba27be89b692e73246db69beddbdb6a5edbbbdb757b6fbd95f8e549392d225d4648db6d756f (0xaa47554ea49d539de39524e6fbbe16eb858a072725a44ba8dbd517b6d4bdb525ecf7b49ca91249c9751a73246d7524ea95871ca91249c97519236b75c2dfc238912ea56ef57aafa8ad432aceb32b845ed67b7edaedbed53b4f11965dace8ba549b9ada58d13244772a4dcd4fda91698a25492a4e6b0d39a5354650db6d374a1b439c51123486b0d39a5324650de5a92a248a26e6a77be714448d21ac34e648dbeadf554ea49d52baa4376dd635bf502a8d55d56ad68d643df39e286b0d39a53246509c84e526913a89edbcda50c8b39a9b690d61a734a648d51b6da92258936249520fcdcd1cd3486b0d39a53246dd68550d6e56dd515735c5641cd35869cd29923546d1659da2d31ac34e694c91aa3286d768251457fbfb7d43f53f0e9d0fe55b9087269c90362b0ad7acbab6ac9acaaceac8accae0 <<< 1616)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x7c7b7667120f0c0b0703780e0ace7acd65cccb0804ca19c975c874c7c6c5c479c3c26dc1c0bf77706bbe5b7dbdbc2f4bbbba7173b9b864b74fb62bb5726ab4576fb31eb2231fb169b0531c684e282a52af54ae501b4c4d51adacabaaa924a820252163a762a6222661a5a4a327565855296ea26ca1a05c9f9e9d17599c9b9a991d98979695943093929190185a8f8e8d8c8b8a6089885d87868584838281, 0x203010484858305068281, 0x30b048705860a850684830907828108, 0x130e0d0c8d8c0b8b0a8a890908880787068685058404018303028281, 0x20103850484830582060081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 51 (branch 25 (branch 12 (branch 6 (branch 3 (branch 1 0x7d37d203801e504570170e0c5e81e13a11fa84c24156228590585e830aa282c21f087c2b01bc7dfcdd03874af3af05af191fcdd183719b01d06310d41fc63d23881366a845bfcfe6fb89655eb21827ab07bc87dc20793c28fe3342a10b17917e860c9be0a819c86707ebcc468291be37d591c46eb1071cd8391a791d2eb9038f12feccb646043ecea80c3683052119f287cdd016e2ddd130f80917feb2628c14ab2c2feb2b326819e18e5653dd9011a75472ee919725741989ca0ce48b5c731247e7b9253dd91d1a1fa22b1b23d9c5fa5d7207e7a4931ee3e4f765f8cac73f09043230f91fc9359c83fab83eb879665b746701273188b331918cc949e6af79f2e37b8fa2dca6729994cc462a02144f52f594f6137d728629f7b29be2a8c3299d06aa877a9674dbfaa0fcf733a0d51674d9d262a933c4281eadb265990ed745eb0552d5d53e5dd5f660740a2c920d74838bef2991f7f158c93661c68b237ac10bf10b23c835acc5b3575deec1feb64c468108121daea33afdd57664741ffd6d862bdd985c61fc7f0ba27a43279198c8f67610857438ca1cfe168b7699da67659d710a2d593d7251ab086d140ec369abaced885c9a069472161c84ebb07ac90c5ed91b9c3c5c92fd618629923ae0e0ed150cb6338ce6275cce8245aee078345e6619a148378d8697febcd6f9d21f114c8387660624609608032b30f0e17b363dee (branch 2 0x2139993e3ffe82c2998f87560faee20a766cd30ec237c5fd7e0d6c0db31b8f05e337cab8f940c1735b12cddc5bb866cc6c3908665b3e305d86d86899933efa3e580cacd4c49808ac6f5d83780f40e593d272e5d9f574d9c320861b75c6ebd8377cc1e8d03093b0a6db798b89361f056337c8bed5f1208f84e47c3b30ed84179838730c3a883382719bcbbc8be05eff08c8187668e2582f14f851d34e98759bc9d8703a7fe5719bcabecde0df1ae2a09206c1d8766ae2590b162073a29d266d96f12faf7debc6b88966ee32f9f7d0bc3bd2f7bd690505b00cc41d040e124d9aa0afcfe6d05f187efdd681819aa2bbc8793c1af341c10797910e844c9be0a819c84b046bcc44c291be37d583c450715d97469e458bae42173631047a3f66233643267c8d737405b8b771bc873feb2623a10f156205fd6406fb30c3157bb04a34ea3e5dd03241c87d064be5060e65acf31087e7b921bdd9011a1fa22b221999f441f9e924557b8fc248ccd8f91fc91d9c13fbd70f2cc46e8cc7490cc566ccc22497bb3011a1f253f85975df65baa0ec148d191e928d59c06282227fbd84df5ca792e51faaf14c61863d2d4d0ef52ce5fd3184d6cff175668f3396ce5314c9802104f4ed916cc859eb054fd5cd3e5dd43647e81459218ae50717de4b23efe2a390acc389960ff58210e21487906a7932cd5d07bb047ad9151a0412485ab98ce8774d 0xd983d07ff546131eec93c61fc7f0ba27a1a278758c88674504d66f19439fc2d16e9b3a6ce933a02079aa47aaca356031a1a1d869b5599d410ab269a1ec178720cae89ea44315f60fe70f1024b1518186e41eb8383a65304b25e1c2f21c67452cd7543ca8bcc8c341a764f1b0caffd79adf220ce21b82b0ec8f89181792b0e17b347dee23198d3e3ffe3793f0ea8af5dc500ec79961d80ff887afcab606d91fc77c3b8893c309ccfc4b35b16ee21b2761c87f3119f1880c350344cc29f7d0f33312611eb3fd765780f430595ea173159f572d9c3245c978b570baf6577cc9c8d031c3a4cd46f26624d87be0df4efb125fc6b2061d9876c211c918730c3ac9337897837957c4f89609c3b33b12c1f8a7c28e8c7453a3b60d41cbfef0efa57157c2bc082481b2f87666e2582f162083871d0a6a16e36fa17d7bcfbc9976ef6be05e6dc65c45e0deaf03216c0399f847c24bfc104124145825b96bdee207cc533f07f8417f972082092c10dded7b9e0e85b010c6c622c42447f20a20b2c14dcbc117135abd6208b012c6c428cfc2fe185fe0b20c20d2c18dc1104dc55c5bd98b60258ff20a20b2c14dc117123eb8826c057e416418582db826e285a165659d0aaf95bbda09ad8f82fe4144165829bb893ec4152b2ce8357ff20b20c2c16dded2b715e41b2d20f2ec6c470b2a697b0bd6153b042eace0640e21b2c1fff5fc72d06061)) (branch 4 0xa838c0f0c43e22c05d477ae418c8f212ac0ebd8351a0626db61e5a42f89b0b60fb610a30b301f584665af07e2183714f871c2cbfcb41578178706906107165ae3af0a0d6e0ab8cb8fb8b742d0b4864b7b2f8e0b0c3507181e1887c47d7212647909f5ec1a8d03146db0f21fc5307db085580fac333785f10c1b8a7c38e825fe0bbc0bc4834830838b71d78706b771971f716786405737e227f20d20e2c1addc62ac16f0602b81a91740341c2e80e87de007442c8b9be51d46198360ff88fc48bfc1906c1f20906907160d6e0fbc0b8ca701470d4580e33f10f8897f8320d900834838b06b771f718386c057039267e21f112ff2010890916416ee3ef03bd0a6bfa107446c8f1dc5873e90ee6807d2e6f947c61892d607f4ee0162789a5ef7768dcdf5ee9d9133ffe57b2ccfff97f5ac0ac1ac26e409064221442b58442cd172ad6056348122b6b584cc490af0d691397626a18a0f975142d378028aa5dda33fdea7f52b67e5fe52fe56cab58758921c88dad62489dc5415ca5ecb82e4090cde13db911bc2772dedc890b39d05b748bc0537a048121b6f642b6f50b05b7d700f1842b94d6341720377814e42b7d70145a164090ded916ef03ae02b94c19202b9a028fa03da02c18b486cbb11e8b11e505c83220423958895ece0a25e1723f0bbe13b487907e324355906646f8dfc70bfc837932590d10e1641bc892db91af2af2 (branch 5 0x6b5f30425c618ba19306831bf8e7ae43acca21eebd9211a063edb61e4ef8fe4ab6120309559c66f37e3792314f8c9d30bfde5de7c904324385bc9bce92dbbc6bcabc83c5d0ae0ca7d6adf90d10d9648929bbc955918f17057a8e232e68067d69fe46ac8bbb83bbb23fc912490d10d9648929bbc9a70172b8719f8cfc68bfc924344365929bbc8bc9786602ba349fc86c870b25b7794e680bf90d90e164b6ef2bb8da15eddccdeacf6c8ab7d74057b77357697a8e39290df91cb222d22d2eec8b9a07c764b43c43ed402415acbacf92e4e6d6b32f37b8e829bcb76991a4bfda3deb2eb8159a879ca64673645ba70158dde92db3e8563919beb80a2d0ae5323496f6c8b7d47202bb4c90aaf680b23498f0fe571030b477d02c20804211168334ec05843f2889091535afacbae19998530e627d19860fd1e6097f93e60cc2987312631201239660cc66e60cc29897c5bcff2800a010969d80a50e59ab88b2cd6f10ccc2989f45fa317f98591ce531491891cb3066337306615f12f8a1214c5a50e5de219fa2fd18bfcc2c8f1a98a4304865984ddf12f1fbd0a034e5de27e38aa1400c79434e0ee10ccc2f87fd14bfc8f30a6212192296623723dc75f09d0f80a2060cfd0fe8a5fe621229231662b723df0af89e76a1444cfc63e865fe6112192296623778f7c2ef051681646bf80a185f349ab9b2216e0e2e5b6ed0ad9e8797d22a 0x1ce93a946979818cd7118a088faa1cc0e28b7c35091e056bea54d2eeadf4898bfcc59813126392412496f3a62cc4990dcc59817c7acef28a0be91912752912eb8ae234bad02a42a4ccc5fa4b0c7fa54c72ff31e649251259663cc5994dcc7be45f242b164ea51a599fa47d24bfcc59904924945992dcc5be3df2164ea51a58fbf7ae67e90925bfa5352c671263e53f5ae2d729b98b32492925d716b96498d4d2ad73265b6b5c567219ca98b7c7be48542c9d4a34bf5453499fa430c5fa4cc52ff316641249251662cc96e62df1ef90f501662f5d7ff2462482cc76ef8a3e9891bf2482492cc86ef8eb4e585bb0854f184900b2752932f8a564fd7b8a59d2ef30cccaf8e7c74bfcc899332a4c21d24b2de74ca6e644c9bcbbcca8b7a08724ea4765d8b1b149c9d8999fa53099f4b930bfc9932892c930b79d264cb6e4c9917c9be53b42c9c67e3bf492ff320924928b325bbccbe42c9cf0ea1644a5265d8b1f54a97fcc89924944965b8e994dcc8be4bb80b227e4924945992ddf23ce42c894e5fe4924945992ddf2147c04932252952ec7f24b24c2dc74cb6e64df2bb8782faa24e72937854ee446f0952549d79cdd380ac7fd8b6ed0adab7d7015ca5557d50b275397635c4e3f5283850fcb274c210966aed21a65ed7c62de7df1e65b77c29955c2f30593bf2072472de7cc66ef60a840f277e48e4985bcf996ddf18fa0283d))) (branch 9 (branch 7 0x81de85fcfb15b0a0b274c2751e5b385fdf0a6312392616f3ef8f32dbbe35478f42c9d30bf24724c2de7df1e65b77c6ef42ff4e62b67c123c9d3084267e49a49c5bcfbe3ccd6ef8532ef99dd201661089bc23784ab4e02cc2769be0b6aed222df5c05981329cd016f84b274c7ee8396564093a6141dfde1df0da2983712c938b2b35670ab0fc8702cac9ce65d69fdc5b6f0a21656401696fae01e348595902e2dbac3eb80a2d0b2add64f5a0283d80140fc00b3160c169b8b174c5832e2d4282cac8130bf3a45e3377817c27283c310b2b203778083655b168595901ba8b7a0b2b2736e50adbb42c9cdac9fd683e0b2b2049d309bbe13b42c9cdd468542cacc2839beb42c842c165640985077edde05f09ca02a16560e6f06779d68582a44931560a5911ec0582a445959024e985303a0197942dd0ccc61c2ef543bdde8ef4310d8284071e1f908bd621317bb8a642a2c90b8717de1923efe23438e90481c4208f20d0ab25eec808d02112488cc9ee91b05740f607d2deec15c61fc7f60ae205d13d2613d633019c0211ae52d451fc2d0ce50bd82b84ebd9111a3d2667a15e310826a2a6f3f08f4e94d4f0ec329aa0ce6884e980690528d730f4d218a5b27f387a01253ae7069e1c1140e514c5460285e567312ad73c38bcce71a4fe36123ff5e6b33b88ce46c48c1760285ecccf7b8a69fff4f602ab1bd771503a207613fe2be (branch 8 0xbda80cc4e382af0267862390f12cd1c5bb8a65305580a619a1a87d4980acc7c498665627aef4904b518ce7a4da8aacf67443403b2e66fec345b0f055f2afa927fd0180accfb6125b014c33eb3ccc157d3be75f33e9990b12c878a7c4cec33b1db0467f055f06f1afa37ca908837076259a18b1079d3266960abc9be95e25e7c1cddc6df02f22f02f97719d82f2d80d621c83c71126cd509fe7f368538c3f7eeb40c15d587de43c9e1779a190868bc8ef48064df0540ce4839035e6284148df1beae071441d2360e469e52cbae424c369b047a3f671d91a938cf94fe6e80b716eea1928ffd64c5482532ae385fd6406fb30c3487bb21234eaa85dd57256cc3e833439418a396ba862b8fcf72587bb27a343f44566033a3f591f9e925a57b8fc24b6c8d3e47f25c6758fef5c3cb365ba33989759ca646b3824bcf766aa343e4a7f0b2ebbecb7556d90d1a33312f9ab3aac55844ff7b09beb94f30251faaf160b0d81e96b083bd4b281f60b0d26cff17566a9b280cefb160cd510ac7b0f66559925bd60ac4d5423e5dd8bb333a05164936bbe1c5f798047dfc58d983661d08b267ac10ef10c71e41b23346cd5457bb207ad9948d021124975416517bb0b66b741ffd92c345eeccee30fe3f85d13d2793ca4c660328c846ba5c650e7f0b45a90ca4328eca288536b1cf654a356119a2e1d8243596ca488654d234a79130e42b5463d 0x8e43199b2673878e9266d63062f981d7070520a620e6861c2f251651933aa941e0c17998c685cedee361bfffaf35beec8dc45f21e1d99989182999f870bd88def714dcdb9f1fff50cd4c3ab0fd771553b7220076133e3bebf063606d999c77d8bc09a8188e226258978b771dd9a787254cd967c62ab0490d6735e7df58c41c498665753d760ce03d26960cea173699f55019d825acd0c5abafd7b066f99a68d03513b3a24b79a389361efad748ba6cd0fa7e4fc3b362d848199b8730d8ae719be3df02f9f7d9fa0e42c3b10f12c998a7c4cecb3b28ecc6c1180a07f7c3ba3de1df5ef3e4220dc1d876216259131620f3a49d83124b791745ba65f52f9d073771b7d5be95e35e05f02e31e0d041ce87eb022660ef89fc50bfc8642842a5911b83a40bc2bc31c3dc844cfc4fe285fe432142152c88dde15e1bbb64171e260853d635815636311622e23f90c90d16496e4491af22a31e921577ac0bb1b11933f1af8e97f930874900b27b723491793798f5caef58176233f90d10e964c6e46bc9745ed90fc143cef190fc3e721ab03bf920120966037265e78b043b06484ea0452b778527d611f248106484e86c5fc904908b305bbc2832f80837e82908911a9055ae3cc36d6b817c1f28595d44d4f5848353f40e297dd3281d936c053b003d7d93a5d397df669ed369dd878e63ccd0d3d2818a21a97d4eba1eb92a33a29559d20d)) (branch 10 0x59b6c3cc799b357ead9a36c25761a35d53330efa9f52ccfc53ea076997f98f336fa57d699e4a04a6598f7d0beacd26e61ccdbe75f46f9eea2217b247ec9d338c34f4a062886a5f53f5c9519d1255ebd99e8d03566db0f357ead9a36c25761a35d533336fa9f52ccfc53ea076997fbe95f5a6792812996fa17d59a4dcc799b7cebe8df3c6602d3ddb229abbd1db6e328244e7648b0c7ef3f764e914a7b3d673da00cdd00f50057546c8ad743ea5fcd09a24a44a659a1349bbe8a5233f534a82457d55aac338af94fabad755b9a84aa704959ab055aebcd56d59d3aeb5f4afa894ec4cfd512a8915f566ab8ce2be53eb0b5d66e6a92b1c12576ac956bb1359b56752baf7d3beabca9015d55b23fcd42552562cd56efa8af6ee7f94954deacf6c8b6aeec8f1cd41554169e1d58a95700d62fa059ab35db9ac946c2b7d5d2c12cb568ab5d5aeccd59b0dad75afaeee21fcf54b5cf3e84ad4f52ae1f92c12c966c3735afafdd5d0a6f563f7737b773774056fae80aab35a9ccedb014d5db1bbab82d3d6333e6a7ed9bc2772dedc892c58cd46cfa16c667b7db015beb80a2d0b6333e6a3db22df5c059a6af680abdbec55667cd6ed8cbd95114c0fdc01d80f47abded40665d3076012ae5a55f54579a3b2ccba72d8de953bb0bcb45da9edb347e153bf93565aeb06b73603cd89b5f5b25caed199ad367ebbf5e2ff362fb7374970978b (branch 11 0x362fb5375b9ad366fb97dbae0f95704b5d96ff186b8974c5e0d7fec0f5c982cef130baf66e2340d86db61e217d879bd6c26230deaa1199b5741fafe6e629f5d3900bfdf7ee873709749805beedd0a6fb736afb77debee0ca169ebe9e699cafa7e56d0aeae6ecbb2e9de71ecbd303cdcfae92f999b7377ec0fb04bfdf7a2012f9304b7dc880dcdb9bb7dfbef3b817cd17017b277ecb920adccd9b6332169d0a9da4edba876d86a7421980b4f76c8a6a5ec9d6197b2e48a5758ed2ed35d63d7815d5f4bd4716019f5a7f960d9177646bbdfcdf8804be4c12cdf880ddf792fe60e1c67ec04c1122bec26b0c6715f29f622d509b8824c23824c36b14ab544884dab281543befdd07b602bd43199fb03ec12ff1009824c22c416efbf7407b015d6027f2609308b105bba07760a15eddccdeacf6c8ab7d74057b77357697a8e3880bd9828a60ec3cb0ac887beebbb222d2ee802b0d3d9891a9a9dabec588298c4c76b20992b541aa3c4188cdad502a8754488110ee8a982eb112f5110bb6c8bd44dd883fa95ac2261facbaa45505b5edec585db2e9de7159bb1097b30e35357662a2981f50bb800ccba60ec2bac3abe5e5633bdd98ffaeb221917d8f2b29772e9df6ebb326da9f2aa41988b11a6c7d93f6517f9b11249944cb2c4588f129b88d362e91749aea0504b3d98ddde0ff639320cc45fb27eca2ff7478924c826516e8d125b8 0x8b748ba38b42dd10ade22478658b88876c44d9b110ecb744c443b5d10582f2fb3190ec0adc454c6fb1d320992d65156a93121b5aa35d1fb602fe4c72641623b77461942f6c6edb014e676c6a6a76a5e5bbcbdb1baec8f6a1d63879c6a614c3be80a1522e807b232f2b25def4ca2b1e585a0588cc2fb2d8b3396133535c11d9c9aea7a93bab7a95533f89512e2644d2659338b12224c4b899135b89774af2c905e5657165f16619fb3becf2ff12a27133c9a0589312a25c4f6ee9b74e4ca33f65a660915f0b6b386715f29f67ad535b82882ce09339ad02ad53e26b6aca5d53ae95714f501662f1fe4164cb2c4a6ee287dac5fc82c9965894ddc52854f184160bcacbf4cc27b2d948ecce974e5f1679c8774333f68304dfb462697f89713627450266133cb12a26c4e6e26dd3ee963b2e62f6cbba1fe4c42661625b7743798885b0cceace97fc4b89a4ce2679625c4e6ee9aee02f9c0534ccfe25933099c589addd2c2da8535fc9984ce2c4d6ee96aaca477a4de17ea4cc3784b62daf2ddeb15aa471fa944b15939797d999dde88e219d5d335aedf6c87690d52f9774c2dc544d9a6dc4b89b547f2980bcba55352b81f933099a5898dcd39b774b4a9d973a9f4fd9899a4ce6b3cab54e89adad52ee98150b4b33625b1dfc99a4ce2c4d6e25d355d31333ecd4ce267b5a055aa7c4e6d6a9974d3e80a0f6076d354282f2e23bacd9)))) (branch 18 (branch 15 (branch 13 0x63d3fdd1e26133499c5b8a89addd32b9e3d8b11ff25026696e2a26377cf588ff504cd267359e55645553ae2a26b6b5cfba60f46593f9f477a1797f8e0e0bcb88eea827056c41b37fba3c4c2669338b71533e26b774ca6857542fa43fccf2502669626377cfaee9f04a1d99be23abace8023f933c9a05b8a89edc4c89b74ea685fc99a4ce2c4d6ee9951de43d0bf933499c589addd3312fbc1962d3bfcd5d3bfb1183b6fcb076dd3e9dfe6ad33047ac99b56df95b2073f647cee0ef6c8bbb83dd29b5e58ca623acb2f6c676aed45307b2fce33b07b40eb40fa6f707cb3066a4d688f123fbe5379bf8b1b92bbab0f842e12cc19a935bfeda6d3a6b77d6092c1660cd488e2d34e5df75bbea1ec042cc19a9359bbea265cd66c5a1660cd46ebbe981106fba7c1660cd488eda5e982df9a1623b75caeb98b0575a14582cc19a935a23c48fdbbea2cc39b510ff55edea82e60cd49ad11e5bb50ace733b8ec02d9eef4af607e3eb01681111edd23ae9beb6d6233c96977a9eea9f4d194f7558c6fea28605a69e77958adaf2aeb8c2a073a07626aa08ec2c2d1cf64cdd0f6adcd8bec6c31cd47eeb806d9109ed59c64f1fbb6e151105c2199ddf0b9de3f0cc21f87eaa271cdc889120366b0484ce319e1b43ed1609154ef5c9a4ca7934eaa1d7b1351a06d4890db61e224488a7f6a30dc608989f6c26ab0dc6088c13eaa6666e444ba97d (branch 14 0xa189b8a7d9c72897f9b9112245d42ea913499c4d12cdc88974eba9c506e245d32e9f74dedca6bc574c648bdc59a7ffd9debb8b3c3fda1ebdb653f8e2706cf4d031a21b4bed36099550f5c99aca89352aa5d7b13d1a06d56db0f153ed5c51b61359828d550cdd36ea7f67627e29f681c985fee91752baac4f2649334b750baa44c6efb974eba6dd239f3b07a81f463e87ae761909ce73b978c3134ba6324366fd9deb933d94c26875ecdc4681b45b6c3c50fb47132d84d260995503374ffb3737314fae9c9c5fee9b7519b84ba4ce2dd22ea1135bbc2ba65f70fc65fc84c974b371bbc27b6d97f21325d2cdc6ef094513b9bb9bf9a3d3fcfdf277f294ab5852136b585210a260a1ae966e3792b1ceeba4a6f4a3f76d37a52ab7d739566e775d053744846f09edc58de12bdb8b2c84d8b251fa427b62db5fd566e7313cb61747eef914b25363626bc59a63385ee2cf3ffed0f5dc5a21fed2f5edb2a3c7372244500da29a4634c36a7daac13aaa5eb933d95326b5553af628a340daedb61e2b7daec37314ed84d861b8c14eaac666e448ba7dd57ed0c51c53ed23938bfcdc89174dbaa5d5e28933899e59b9752bab44e6ee99750ba7dd3455d05719b62c767452c4c89ade22e38e611fcec1dd8eef25fdcce56fbc14ddf373f164ae6c5cdc6e9b9d5d05e6c6f999c83d4b89b40a61c7114366a6718cf0da1f68fae4d2653c9a7d7b 0x1351a06d46db0f11629fda989f6c26ab04faa999999752fb4313714fb38e512ff116ea175489a4c626716e9d75389adcccba65d3ee8af26a179b1bf3d82719a933133ecefb3cbfc4589c4cf2681627b774dba739b38bd99c1db698cc4dfb3becf2ff13899e4d02c4f6ee9b74ee6ceba21bd7cf67a15cde83fc9a04d12c506ee9f5cc7ace798a67ed0fb44bfc502689348b145bba7dd42e9aa32853f407ba6644ea6c5e7b053339ee882b3e62f3d82e7ba27acc5e7b05cf744aa739a27781f62f6aa661fb3c2ee4dcd9f6085d61cfed61fa06592552d02ed639ee7bd43cd1ca2b4923b4f0cbeaa4e34f8b4394d3c69a82d0eec03ad596e6ec35523314e2a7dadf6b97f8a314a29c548ac4d326a1628c536e2a5d56ea5cda40a3b4f768586a76a8cfdabf6b17f8a514e2a934c9a858a6ddd52ea42d0a56c769a15c6a772933f6afdac5fe2a93589ae58acddd52eaae356d07a6b503bc147eed035ff97ce8535a7645b71af40168e7b015513db1955dd8026cbada97db4d71b68f52f52769fb73f8b316c9b84dd2c588b3171bbadf36c82d899fb73edd2ff1709ba4de2c5d6eeb775ccde419db317f25f26e162db77deaa83d04be67edcfb74bfc5c26e9378b175bbaddd739b710b6267eddfb78bfc5d26f137cb179bbae5d75c6ea179efb7d75633f6f7dbe5fe2f137c9c058beddd76ebd55bbab3cdc42bade97fc5d26f137cb17)) (branch 16 0x9bbaef36f405fc9be4e02c5f6eebce37e02d3bfafc77e4e027096303775faae8f8175451dbdb97cf2ded91fca3ec8fe4e037854ee44f65f2c7836bcb1f9dcbe38be2b8328fdd649c361c5d9c601b91ca2eb258c318db8c5da0a3b6b38e2a07e4e32721631b716630dd8b2520c76c5fc9b44e22c616eeb27ef928bf93689c458c2ddd67bd0b4c07dd84fb15baab9f04daa5c5bf2719390b18db8c37627285a7bb55f93889c658c4ddd87bb8817966f08fd917b6455b56d7f5e58fd623f2c61736797b54e681cf6007e7340eb473cb7340eee2cbcdc7ec6c4dd1cf7842284578be6e5f9b93b4af67202d8f5c01faa9f1422bb7992831254576c5a16c5bae4f382ac578bede25a0c3e858aeda4a6eac6f4179fc506d3322fb7d688be7b4016c3939c0dd11422bb7757e742b7d68ed802c14582d8c578bffb7757a685e7a6b63e62b6a9ca3f553a2f4528b7faad869ac518b06467ac568a115e30b8d2a02b2aaaed0e3593da0eff3c6e7a0bbf4f9fa873d069ecb773cf187e77fbc8652eff3c637f4f0ca46429eed01f8dfbbe6fd696bfe7a0f5c010d85e56cbddcf64cdd1eb4071b9ee899b46ceb4e2e80726f0bd673cdedcf39cc23e5cf70a56cdb7d0e65078b116e2f7dbe4e6aaf198bbf73fdd05fe2c45bbb2c6727313a0b1622ddd7a33b7176ecd765ecd9cbe5bddda79e3397f186df4e631ce1ba3ee9f5c9d4cb393afaf632 (branch 17 0xa340dd8db61e35fdd98cf6c276b067ab5998bb76afba319714fb98e692ff768bb646527313a4b766bb5c686e2edd7aecf765e70cd94182c95d5a495b9b3cfbcc1da0fa1ed185a0fb9c8651d8f98775a057b9cbcdb7a17ac5aaef992b67dcadaf9ffd566cf35acac5bcf73dceea0e37fd34f1c5d8bc1b9939cc7406e9fba982f7ae4eb65a09d9d7b1991a06ed6db0f176367ddb8d16c2773068ab619bb5fdd38cd8a7dce73517f8bb17aed376d8cc4e7275162ec5ebb3ddb234b7765bb45d99c86414182c90915bf3b8e1ede05e2df73701fe2f137c9cc58caddd7b124039cd1c73ba912bccabb6fad8baa4ab7d7395eddb5668f752057ba2e9b6542f58b5494ca6d5b3e4ae6c5c5d6d7f557b95ee194c5d9a3e7978c3524de31be1b9bee7f5c9d0cb293a7af62ea340dd4db61e34fdd58cb6c275b065ab499bb47dcd8bb8a7dbc73397fbb35daa2e93789ce5baf5da633377d1bb2dd75e520573eeabcdbd18cc5dfb7fee62ff1949cc4e72c666e2edd7aecae6c72dd57b37c3157da3317bedffb98bfc65273139cb199bbaf5d97154e47b7c15c737ed07379679efed9f1fc9ce4e82c658ceddd9b9c9736b3633f737dce5fe33139c9d058ceddd96ecddb565fc9cc4e72c666eecb5d17a57d1554e6baacd18bd8aa72baaf97382b8e8fdb61697483ba00ba0078cff7413a8cc68fbafeec2ff7698d64ea27616ecf1adb8d176ab 0xb4bb42f374461740c6749a1fee9275198cf4d5f75fdd85feed31ac9d44ec2dda235b719e9aaed5769e6e8baa274dd3bb3a99d9d6189c6e331a6357dd5f7597f8d44eb2761635b7769bb55d38f752153acdffe4ec27696363776be762e26d98cfd9df7617f8d64ec27696363774dbb5bbb38bcf1bf26713b0b1adbba6b9b8e2677e4ec27696363776b51685eaecb20e6c815b8d75693ec73317b59f93b09da58d8dddaf9e98bf93b09da58d8dddad55c765f323aef3f75dc01635b9bb777dea055774017408d2e6edc7e376d0b9ee88ed14bb0b9ec1394e592539b21dacefb04e6c13bfdaced63be2e81eb609cd90ed673d8272973641dfe7b05eb58e7b04eff3d8273640658bcf609cd903ddb95e776f52f2efb01cbf5439a0717831996fd49dd5bcd3db41fbc7f8df1c09e24f22c6d8df1c5bbb8737702e6d61c67ef0fbc4bfc7027893c8b1c5bbb7ddc3349062b8a60af7299fbc3ef12ff1c09e24f22c716eedf770e74299fbc3ef12ff1c09e24f22c716eedf770e762e309b8cfde1f7897f8e04f12791638b776fbb876dcb13c3f27893c8b1c5bbb855b5e77217abc647e4f227996393777173017153dafc9aa4f22c716eea8af35772f9e5bcf2b23f949e6b554ab8b6a33978e3926af579257cec073bddd8556bcfabd200af5eb5710f56c4f2eb476abbe814c1af6a10bef78e89f04f96be8ab574abcc748f0dad5ce842))) (branch 21 (branch 19 0xabb4728eb777eec3cae3cfb1bbf5728d91d3f6cdc9cd5957b3cc158e363996de47418861b4f4e74bdcc757279e7b9d31b23a36e3d815ee8e8dd5ccf82b1c6c6f125a675a145829ba636474fdbed42c6c6d5e656eb28dbfaaa7731dd85ee9a4b1b2212537358f340bb3de6879e9945d41ccca7e38c719a54f7681f473c67340c555f26ffb431997cd598fa29ef3f558f5a0768397d3dcf19cbfb41cc6f5a075c63d4d14f398d558cd45f22e81de8ed034f254f5e57c767cf0101b175f5eeb7db72e170b15cd06f0bcbefbb4f6dcb9dc2733b177ac53faaf2663c4798f5f6f3078fbf23c1583c7f1e23d47b27e307827ec782c778f11e63e371e23d5d76ef7cdbd9443e3cea1e750777e50297decb7738abdc878eff7e13f4cc7afbfbeff2ff77c8fc4fd27f963bddee3f371eaefb77c7219b08305590500f8b13f837d963d371df34c0390a4bf92a13e0b1ddbbe9e68639dd4494de947eedae5cadf5ce5559a14ecf2d3a000bbd9b60bcf751053fa9e9b1fb553d62d762ba789601c85256c592b9b17361cdf19dbeb72d3caaae6c59fcb34169d00f866a478251cbd9538087facb0d325c61a66669fd98c34fef89a6561a7fcd3bedc7725c61a64f89a659a77d88eedcd3ba5df6cf540577fd681f92c92e166db77d8c5ca63bb1cb4f7e4b24b859b6ddf61cdd3b1342bc724a56d52cddcf1ccec2ae25cc5fca5e7b178ec24429f (branch 20 0x8b9801ac956bb736db51ae7466d76f1ce3d8e7b34db5bb9cd3c733b5dcc24105753be261b3b6f328bc6666fd3beb85fe6d92e1330b12dbbe6df6fca721455c466da5133f5cfb30bfc4b2661334b131bbeddd2dc5cbaa26676b3b40cfd9bf6717f89a4ce26e962e3774cba6f3ded4533f66fd9c5fe2693389ba58b8ddd32e9b76b1685f2cdfdac2b7131cb17b59db42fc99a4ce2c4d6ee99cf31337f2671374b171bba6aab8cebf061d77863ab76cf2c4d73799bbee4cbe7d57595c675b8ed653277642993bb21eb4077641dd90e7b05e7dda45a22e76b39ec173d8277642b9aeec879f1794fee74004eb1ede1377bb7f6853dd692ccd6e66c5c713817ce5fe4dd2731632b775ce7462a34c760b4f73d80fc9ba4e62c656eeb8e50bf93749cc58caddd71cb169ee7b01f93749cc58caddd739e6626385ae6a9e9dbad3d685ae6f5c64cdae6f54e42d3289899b4c1dd63be814cbb415374fe4e65d5136d2f4bdf7681fd5c07319dbddbcfeae079a5666f6873c6e7465bb9c55ee5cd70283b785fe61e5392a2d1eb40ab28ae640ca3be814f0c7c23d6814f3afb78b465bb9898e691e693fa9e0bdcbfcd34f57378a72c71eccdfdf60b9bf3f6a711e359b460aa679647e74f7cebbcfac209f5fcd3eb3bae777c2aa399baec7b88f1e7efd6098c1efefe8991ecac13183dff1323dc478f31f49fcc13183d93fe2647b2c4c8f71f9b8 0x991ee3cddf2efbdb9403e85eb0fde6fef57cbe173c6734133f7efdfe5fe3ee6218a3f13fc8802c7d8fedc79bbe5df9d82c713375dfbebefd2ff1f09fa4fe2c7d6eef377cef25ff9dcb61f466f84eed799fbf7efe2ff1e7312151f49149f458f2dddf2f89e7194cfd17efa2ff1e49f44fd2c7c6ef89779ee8a0bcfef85cf18de11bc2e78abcfdbf3256fadcaabcfc5ebe14c4f28b9638f67d7cc290f343e6b57971fa9353992b857613375d9851f3edefb95bfe616279ca32139583c93f63c963cc7c6e3ccc2baedd9026f12f672fe6fdf564bb099fbfbeff6ffc4f8d47e27fb064220232163247f6e3247cbbeddf8772d965e7e67efdfbf8bfc7d27f13fcb1f9bbbe5df6ec213f5cbcdfdf16a7067efff9005fe3ee27c6a3f910044096100dddfaefe3eacbcfccfdfff200bfc7f22008812c201bbbf5dfeec3cdff72e729160b1d2ec256e992dd87fc4f8d13409ea58e8ddd3fbdcbcf7f59ababe0f00393bbc97fef058e22f73fbb0ff4b4096ec2db977692b754f1654dcad8fcbd9a1fd61627f2867ef5609eef7c8089f625609eefff13f13d3647f2201827bbc440c4fb12c4fc4f4d10806e27e27a60bba5dfdd7a82f620399f903f209bfe102441307f220e3f963fc209b8ff7202e40f9b97b101ccfc81f904dff081220983f91071fcb1fe104dc7fb9017207c9016b97b7f6b0cfc81f9045fe10244111065841377202e40)) (branch 23 (branch 22 0xaa206ea38ca78f9048832211a42956a42420db51af5463d481c7a9063bed172096ea38f478ba88e900bd9f1c07d1049f90666103f20983bfc848ee560effc77841420c88360ee4424772c77841b71dee40dc8275f085ec417a6933f20fe4217f841910844296108dc206e415c83f388bd882e67e41fc842ff08322108852c211b840dc82b907e7545ede67e417c832ff082220c8842c20dbb90372082dd517b799f905f20cbfc2088832210b0836ee40dc820a85ec41733f20d8103f21210256040ff0818419108c08122161025840c211b840dc82b906e5888233f20fe4217f841910844296108ddc82b906eea888333f213e4297f842110a4431610addc83b908e909754442dd37134edf910c4439610cddc85737b517f22188872c219bb90ae622dd37134ec56ee9be8864532f3b21d740e7b04e6dc7721f2f6f178dd26a6e5ff682f9ffdbc9a831c82b6ad9b1ee2f77cbe78dd740734817bb429e17bae801910b15e66f3227f6a6e9988d1ecda2e339ac58f741117b40f5dfb900985f9d2e52e53747ccd302d488aa35507ecd3b66111fdf6611111a20c4c4cda9115462228e748444462df3611111a20c225bbe6c222235d33b72ccdc413cde719fb37e4497f8441112445156112ddf36e9972239c3379060524be67ecdf9125fe11044491145844b774cb910aeb34162bf3f33f227e4517fbecc22488a222cb08a6ee44 0x5c89ef25737e015ea95bf3058af79c67e44fc8a2ff7d9844911444596114ddc88b91354c76583c08c76a533f10fb34bfc4c266911258443771f74c53043ecd3abf225a450ce2be53e45ad4896e1104449c12229a46156a45c225b5a8fa91574cb911dc4096f38db3695eb59aa62b6f54adf5ca5777e52560f78401da39f2f3ef3473b97ab362de77e44491145844b77221cc6444fe445111658453772242c65bcefc88a222cb08a6ee44f9d5b315c8aaf3f194de773e58af48fa6a3e266371e69104dd55957091bd3499babcc5fb37eef2ff7d993a62c6e2779114583e62c225b93ae9976ef2200b15dc1f499babc9df46fb34bfdf662613349de593a37377c5ba63b94a67e3ff462ff31491899a5898dde75f17bc95ddf8050a0b15ccfc7fe8c5fefb331491899a5898dde75f16a3fce94bf90810f964e6ee3d087c7d231335aef2ad5ba2636b59d7c5ef25fdca95b19058af3369a4292c5799b7cdefcb336f9b99d1cf23f962bccde68dfb682153c6ce6b89e90bef8417d714cccefa1b0c5fb366297fbeccc58984cd2779662cce8dcddf3662df0ae9812192ccde68dd9cd33f4ffb34bfcc58984cd2779637377cd98b7ceba60f765c08c599bcc23b39a6237d3ceafd9ad778ce2be53e452d6f56e6e5e261334e093bda45956a4546e6d59cdadeb8b5226f9b2f7ceba60e1165979ffe48c49e599cddf15ee0a192d0621c99) (branch 24 0xbc51b9fb39beb8c4ffb34eafdded2286715f29f055a912dc6e2779c12229a45956a454225b56736b8b5cead2f9b316e9976e7816d5246e69fe9b3f26693bcb1b9bba63ccd00ae5729fc9de44516112dddb87c6c223dfedab277fe44491145844b77222efc3eacbf911244516112ddc887b9666f3f0b62dca42f0889cb15e66d822aef354c19473876c0e3039cb8b373135ef5c3c8e75e2f3c5ced8e49ba119babc72fb298267dbb131bfefb30898991ca2e12d62ebda26e9ce85be6c4c8b8ddf36113132e937d91d689666fa656e7fda9eb47a6eeeb45d08cfde7f7b37fc7527b62e80c24fa39d0b7cd8f2ddf3624c5cbb95dd5e65596573ff26e93ccb1c9bbae0edd72b8f3f742fc9ec4fa2c796eeebdb197f27b13e8b1e5bbbad47abdab2b9ff90813d8b1d5bb8f7b9666f310fda9b163ba7b39b99b8999fb4180ffbda0f6be811ffc1f1d53daa3eaf24fa39d20f632df360fccdc4e3cb77cd83f33713ba7ddd5d100599b79a67ed0fbd8bfc7527b13e8b1e5bbe6dd3eeebe65911a6661728b3358e9dfb58e7ac62b487c8a82ccd090c8cfda1f7b37fc7527b62e80c24fa39d0b7cd8f2ddf36615d3eeea15cb3379b43f6a59cd33f7b7df4dff1e49f58ba0309378e742df362eb77cd89f775bbce4bef02dae5eba9fe4384d02c4f6ef2fb6e5cbf90e1340b13dbbcb599b79af0e02cc7b0d063e7e153d5bc9a77d4bfe27c5d 0x4deaa793d8e7489e5bbbc4f8eaddf1e27dd75da1663fe4d026f162eb77c7ba7f96844598ff93789ec58eaddf1eeba16a9820493ca911e6ccc800f2bb23d8be68598e6826b85fc104864925990ddf1e08be10588b31f984fed4fe4864925990ddf1e08be163e25c0b545e7ff9049219661377103eea8bcfff2092432cc26ee207a1663f309f63fa4324939d2082ddde08990ddf1e08be13812c5b90bf9219249664377c2771324857989ec869df0ebb6e14e8d31663fe4864925990ddf1ef85e754598ff9219249664377c7be15675c85ee879666f3f374b39a6e973cdcbb24c2e7855c8372ed854e5bbab3d4faa5dd07b2482f5a7f39fef9adbb42d3bb0b791f1cc8a83398b02bd9cf65d8b6150b336c5bcc9c7310106572266ad3bea873d7db56fad0b3379fb39ac6ace773c0563bd266ad3bfc9c76df005666ad8dc86acef5cce6c8abc77d6985670559b51c666c21c40b5d0eef06861ed02b1ddfed48631717744ba096f0af8972224591dbbb8df36e43c8bd8332c7199b8b1dcfe43043e5939bbb8f585e3f3862a20c19257748f2300b337f21f2432cc26ef39d964a0233b8d929bd29ddf8053ea56fae52ac94b8b1dcfe86c87da8655ae149cd854d63f9c53e8bca3c601da39f0508e3e6ecc312633cd1cf87873e0ae7a8cdc02339f2cda99b0870c6ee9148feac7cb773fdf6ae43c944304865bc292a61377cd93af1dc))))) (branch 38 (branch 31 (branch 28 (branch 26 0x862ca0c1e486266fe43643e5939bbca437f1f486488d492ad72261b6b59d7c2192599b4f5f3666f982cda843863ffdf6890c910b785274c36ef847d1de4bf9f52b687e6d0686e52ed3f44bed4c2486492d4a2ab30ab93785321b5ae1df08782cda8e27a1ffc910924b785321b9857c3ace0a59aa04664a0187bc1666d3dfaccd6cf92ccd6f37f6ccca8c79e59b51c6669e3fc2bff2432442de15f1261b777193af8414333d0673921ffc90c910b30dbbe12438e3337e88924929a9655ae54c96d5971ae1ddc6f907c02e7a8ef059b4e53f9f256fb6cbb94d3b8ff3bdca42e59b51c666c21dd4448ff74c6487fefb5721e6192212496f0af8972226437771be6df0dc82cda843fe4884925bc2990ddf0ddb97f2442492cc86ef867c9638fe4884925990dddc6f86edc91238fd2525125b53cab5ce994dab2e35c8bb8df2566d0e924b1c666c21ff24a24b2dc88994dddc6f9b7c9e772fe4944965994ddf25ebb048118b1c666c21fe1492892da9e556488ae75c88994dab2e2ce6d44ddc6f9b7c91e198c8310547199b087fa3a4a24b6a7956b9d329b565c59cdae35dc6f9b7c93e1de0b36bfcdd00e79c95dd8b6d4747cb36a38ccd843f5e77dd4a0730034bbb17f7dab90f32892c93cb785722264cce6eee37cdb90f7ca720b36bb253ff24b24f2de14c999cddf29db97f21324a2cc96ef0b30f94ef258e3fe250072f49638c (branch 27 0xcd843f5efc84c910b30dbbb8df36e43de11e279638ccd843e38e1ffa4424a3b10e220b7c4b911325bbb8df36e43e38e1f7c3f2880b1c666fe4944965994dddc6f9b7c9e72599b4a558bfc92c93cb339b9937ca7339447f24a24b2cca6ef9232e58e2e5f7718e214b27b4ccc8e5330bbc19258e2e5eae6b022e5e226bcf61444240058e333610ff921924966437771be6dc87be17392ccdfc90c924b321bbe1399cbf9219249664377c251ee58e333610ff921924966437771be6dc87be1609ef1638ccdee159638ccd843f5e671bfb90ede3eb3ec726847e59b92bba6f9d37ce9af65bba6f382c21faf7e73e5df1bf342c71843bb96de6ba0c8e2e41638f5ef396f69b75c6e66abbe22df5a163c47b88d22ab980b721d638ccd843ab39b04bda005bcb1daaf3579df1e31cfb8735857779602de581f58eb0a618a29f2b08ffed07a9a7b2ddcbd4d3d4f628f73cf19da7cdf4f5ed4f76877a2a2de0a4f5ea7a9ea8b20c5959b515e38ccd843ca7f744baddd1da278a78963862debcdf2b94bb4bd7ab3b55843d3cef72f676ab0965666c21e51bbe6dc87e7cb2b36a10f286fa9a5bb90fe44c16566d4a534b6e43ad07dc141657f6eb08592cab7e7423e0a84e5610f28d8b0595946eb08292cad34b67d43c96569a5bf22796566d4cd729fd9daba8377cd785816566d45737cd850eb476b9654df367a182cacda8af7506f9c965 0x66d3692655bac5eb476b82828b05959b51c5bbb8d7090b4ac71fdbeb07a80bbd6705c7d007280572c52729ba85dc45438cb14aea0beb196685dc6b8577e58c37508e2172cacda8af087150fddb1bbabdc87720b2b15e38ccd843fed9e940b2b36a2bc716eeafda4b369b4972adacacda6c582cacda8aedd7247b963146dbb65f37d632c635885335ee5959b51c666b7771be6b905958e328d9f25956dd82cac7199b28df692b7e607cb9e12cc4f3059599b087946f22f78b088eb0ed42ca1fcb2b36a2bccd843b77cdb90eec165666b7da4ade6500c82cb9e17985612cac5799b0876c282cacda843ca37ce4b2b369bcc8019166375876a05e58be2f2cacda8af1c610f29fdd81bbabdc87720b2b1c651ea5b0a4b2b28dacac21db5959b528df582cdc8cd30263c96aca2b2d4b372335f33cd0b372ed27d8b3702d5166e4c25980b30263c96f50b37263aaa13819b515e38ccd843c1685bcef003dbca6e8e5c502df2c05d85d97937bb653996b6535921471cbcec7ee3f8ed8cb973d477a5dd4bcecb3da94560b78bba78abdc8bafe39f61d3c8aa4b26af9c6bee5dd49ea7b777a54541fd3c8a0bc8cfc15dcbc86e0a8e741fbaa3971fbaa4147eea82ea5d33f613300f38cbdcf4dbe744d4cd2ee732f190b7667b79d9cbbd6a67ee3f8f5dcf7a4fa5dbe4deb7bda3f6e935dc5e746455f3db9cb9c0b71fa3e611e7b773a3b77)) (branch 29 0x3a32282f3515ce83f478e6f6effd3c8bdce09ee71cf19c55c672d8ce4dee24dea14f72ee7474ddd49ebcfd4ddd4bcecb74f30719e743d7bbb08eec279dbae985a3fad1debf26aa83f52c565f3d3e7439765b197bcfc5e9e45525824f3db8fc5ef49f8b824f3147803c09a04e5af48574858016013304c15f0af8597f82882c878b26b670938553ea302b99827e15f0b2ff0510590f164d6ce1270aa72d40400519f85fc78bfc9a43c4825980dc1270a3a685a62fea56c828df5306d57a704d21528454605f0ff1e24133057c2fe845fcec098248248453a6cc16ce1476031aba176583fc78904cfd0be865fc0ec0984482486503a6cc26c0ec103b00f1eebf9209211660b6760241fd21121b514ab5c4984dd003b045f52b759a7cf9614969899f8f7d08bfcc12422432cc26ce9a760d3ac0b7295ba7c292f9d6ccfc7be845fe6092112196613674d3b045b94adaf2c5e5e9d3c56c2d900e87bf484486d452ad7126137400ec1764bf921121966136760d31a7c5e576e2b616c807764bf921121966136760bbaaf9d6ea269cb179402139c56e60bb25fc90890cb309b3b05ddc87ceb62f285edd3de6c0bddd96e5bb705fc50b96bd3e94301008a2a3ef5d4a4566b8c66617d1fe92dff30a64121b0c724998e598f321b98e7631d854fa8f658436333f47fa437fcc72486184493308b30a6437308ec63b1e9cb501f5d610d8cc (branch 30 0xfd1fe905fe63924124966437308ec63b1fce96a020267e87f472ff31891c920b31db3b08ec6efb56a02e6fe28d8c2ddb3bed5921ad369be37d4c15b0bd5b5fd547b3a730aa11fb1d36ce543164a56fcee38bf9239241663b676353e2c94adf9dc717f2472482cc76cec6a6a5fd239243524ab5c898edd003b187972d4cfd1fe905fe639241249664367631d8f4fa99fa3fd20bfcc72482492cc86cec63b1e9928047fc920924b321b98c763ad3ac72f9615d840afc777a997f2472482cc76cec6a7c2bb08205f1ddea65fc91c920b31db3b1a9e5f38aee921a3f2d402474f306754a4d67cc6c58a508ff31d259264c92cc799332db991324ecaa523ad849636311629423fa4b24c992599332db991324eca6357127fe4944965994dcc83b25d9afe4924945992d9d90bdd27ad29572ff56d725e9f5bd69dd956645396bd79c49ff92512596644ca6cec9f3a5a80849378b7f24a24b2cca6cec90b6af1bc23d5712bb1d3b61f9492cdf5306e64af4d5cfae3ccaae0d395c521660d84a33f4bfa617f99649849a5998d9d83324eca3b2dd4abd1e03e77eed1eec89b65327a5cb5a456c5fe4964985996dc8876553eb60558ff24b24c2ccb6e443b298d7f21524b2cca6ce88ecd7f21524b2cca6ce894c9660d815632b7222d3772dcc65fc85492cb329b3a20f76495f96715e5af4f033a983319d1af4d8226a5925b3b04ec69269 0xf5761306633a35cb24b67609d8d24a1a983318aadd003b18457a7319e4bc56e65564f9fc8388af712ebd3a772f55906cdaf4e632aa9f6571a9129418d280c0cc198df9259261665b67609d95c6ae77e4964985996d81d94c6bf9259261665b6076505eb31bf24b24c2ccb6ceca7bf317130d1bceb4a03307f24b24c2ccb6cecaefb34a16fe28b0005dde8fae28fdcb5983319d46ff9259261662ccb6cec13b18ecaa7d660cc6751bfe496498598b32db3b04ec63b2ab05eab96b306633bff9091231662b67609d8c741a7d660cc677ff2122462cc56cec13b18e827f64fdb07853a372dddc1b96e68d4cb96149660cc6fc848900b27b67609d8c7411f29094c198df9201231662b67609d8c74fa7c29641015c7ca598331bf2122402c9ed9d827631d069dba1ef5fc848900b27b6741a44b75e7387c575017d714042d931ecf362f4fa7dec1f59f5acd6274fce87dece9f9d0fbd9d3010b61fce8633c7df54f960216a5c11a57a12d8d7a532c79536c78e65ccc0d3d2818a21a9fd56ba1c9d92b33a44af5d4ebd99e8d03586db0f35feb0c33334ad84b4c331869575ccccc3b5bea799f8a7d400ed5e45bead330ed43b6667d162502ccc3b40ed799edccb3b38ed29aaf2665349a2d666667d3fea1c8b7d46664cfa2c49a5998d9d9d341dd9035b363dca67e9bf4fe45bea133a8b1279667367664cfef2535fcf4dcbc53fea13))) (branch 34 (branch 32 0x3a8b12896674d06e67d72de966f626f5cbf4fa2c4a0599edcce1f397fef6362a7e5eca01cb1d45859a0dccfae61f2c8f87f792f2ff56fbf2ccb999338dd0f49665b7d6e3e4b32e663676675b8592ccc99cd9d98c678c65e299f4d5ae5eda65d1624f6a8156b975cf997339ba01331eb97e99458935a9e55ae74cc6e804cb57b6e3fef6362a665b11d35855ae64cc6e801f2c9587f792ff4ec7f6ceefcb23ccbfcf92c8edf5b8592c8f32db62301d7a7d86ed87d324aa2c49a592a663732d0d99fa67275fa6b53df45b916fa82d73b6d3328b126b53cab5ce998dd003b2e67bd35fa651624d2ccc6e65bb7abda47edf7e5fde90756d8a659ebcb1d340b331bac75fa6d1624f6a8156b9f339ba01330ffc9dd7afedbdd67a95befebfbbb206b67b1956c47e91e659be43ed9feb6323b7d662fad8c8f32db7b8aa2c15b29fcbdb784b88c7457a533b439534e8be45b9999733245fa6fd3f916fa848b33a8b10b16456e659d9933eb6e582354587e5edb61f95ddeb420e37dda0da8f95e7c5e8347da51f2ba3e7979438cc1bf0ef8b722df4c9168b10b16456ce1b32fbc97962e779e2a8b01e5d1533f0ef8b722df4c9168b10b16456ce1b32eb6e5830179616aa15ceeb0234eb1cbe8f7e517bf56f974f58f9e0c3ba2bebb9444ec4a45ab3db7fefdcb693581c517e99204c4a2c4225989203722ccbadb960c3635a44752296bfe2 (branch 33 0xd21d162452c87311b90245766bf11a2c428590db903b88f5a7a9dcbcdd6edbd6f5a77655e5c80422bc66c537a8561ad36b617ab6bfaaad3acf6b6407b7bc698f6ee5d3de7a9eac7f3dd15e511a452f041990fe2df45e45be99204c4a2c422590e406ce8b32d69dcdfb6299f88f275f8a3459f45b916fa2ad62eda43a2c428d162ad62c86dd003a04c45f5dc447d77e10a733f16e4ebf066a2be8b722df4c5ac0ae26da4095a2c40cd112ad61d604872add003a2ccb2065a77823b08db0f50ac0422df59af6dce16572db63dd83f6c7a4aa3834aa7ac6c08747960748f8a51621668c956b22456e804ac1f21d3ac744d5dd63960c61eec10bf3a2ac74ec5ffdfdb6357b47fdb5efcbf85256ece0dd15c8f3e835d09fdac11351c43872f2e0f6ce1b0456dcb06631af284c1a38872c1edc1070d412556e803b35a44315b83d508522972f2b633d69ea623fc8751fde790b9fa707b47b73bcbca214f3a29deea778503162ad62c8add0083e43b36bd79df0eab4efa76eff58af2ec69ea7aa37cf745723e1df10a2c4285e5c86dc1e22bd7be21458851a2c55ac590dba0107d9b5a7a98f6ee5d3c15d4c82960e77bd1ef25fcfa95b3fb30f6ca65cb04677e5837af7e70d41bd177c45b56c83fa2afbb0e79953e91e0d95fce8ec6b32a0d95fcff595a7784545f5994b23cafe6aafbb0e799590c8e6f85f5ccac860d8343abeec39c1 0xb2bff9f58369daf7a617ac1b2bff455f761cf32b0efcdf36adf9e3557dd8736d69dcdfb62b7e796651be6de10259946f9b3e4b329ba8fe8bdcafbb0e799590c8ed9fdd654dddae7b83f9f56fa27f2e6564323c1ad9c34292e656432ad8bdd65dae633f966541adf591fc2f9fcb32a0d6c5ee8ae6564306cab670d63599506cab622b2adacca83655be88525ccac8655be02136a653114355e916e917e919e5e58fa60ec8b462fd13916fa2cc3a2c4885986dc8b23491264c4e7cbd22d48be0ff1921d31128c5fa2f22df4b3a64c4a2c43a53a4498dc8b234c39955b0a2c4b48bdfe670b2337dea5ffbc969e9145ce16a5915ba7465ec2d09d17aaf68bbb5660cd18bf1de45be892651621d2c98dc8b2349130c672f4fa7d3a795ddab77169ee7aad394efaf61684e0bcac8a817232050ff1921d31128c5fa2f22df4b3a64c4a2c43a53a4498dc8b2376df447b60cc3994e8b4b355e91730668c5f8ef22df449328b10e964c6e46922618ce5e9d3ce6f48b9b4b963eb117e35ec330ba66877a798a7db089d1a516b3db7fefd312e48e5cc3a317e99c8b7d364c98732e8b1261661ccb6e48932624ca999587db979eb5cee34339642196c779eaa60ed18bf44e45be8b244c3a2c4885986dc91264c4e794ae6d29833462fc77916fa2499458874b2637244c3efcb622d9da4adbbb90d3dda3d033c6bd23a6910d22989730e62518)) (branch 36 (branch 35 0xbf44e45be8b264c3a2c4885986dc9932a6277e516ce3efebd3734516ae3efca2d82f3a3b2f8a22f4a2d39e625d18bf4ce45be9b32e8b1261665b7312654cccb515cda5e32ad8d3acffdbd5b5e8b7db8abcf55161cff9e51547c6ed1e7aad6c48ac52d5f761cc1b038bd137d4e866f969d0f96a0d8df1be5774377fa27cfa2a0d81c5a61241be17d41b038a933f0ea0dbf6a6fafae6563572ddcb57dd87306dd1a73e9d2cfd2d41b31a8360715be356d69b0df4ca6dee6357dd8730717a2df4541c5a6124361d5f761ccdf48cdbb96afbb0e7d1a64e54c6adbb263eb257dd87306cac7cb0f4ecf53772ddc6506cafbb0e60d925af4fb74860dbb265269ee73e737216362e429e3590e46988a06c215987d29aea7d27b731b994ce28cf63eddcee732b9fb994f57ceead9d50a4b1f6ee77399598b58e0a315c429f1af4aaf6e178556dd3cb1f4c579a9462fd63916fad4d7a2c4b059aedcd49ab35a6cf655cbcd5ab5ceecd5dc79eaa62bd18bf58e45beb535e8b12c166bb73579eab35a6cf3a95cd7b07e9262b518bf57e45beb135a8b12b966b373566bd3a32f65685cf5af5618af3568c5fac722df5a9af458960b35db9ab35a6ce0f4b95d45ffbfb7e7169eed117aa3d8c1d1a72bcfaf65285cf5a1557668a07cd440e62acd1edbe88f3df2968c5fab722df579ab458958b355b9a340f9a9359d9e342ededad633b9cf2a52f 0x8d7d2a874f9662b518bf57e45beb135a8b12b966b373526acd7f5ddf47774bc645f9963e88550eafb1e39823f314fac55bd753a1fd5f973568b12c1707e3b3566bb735aba5db95f63c73047e5b1d315a8c5fabf22df589ad45895cb359b9ab35f07ed9cf295f63c73cc80377e93458958b355b990e6958dcc47ba4e50136ac8f565757b495b5636d7f557d8f1ce640693d15047b156e2af98b8efaefac4d59ad458958b83f1d9aadcd7ad81b77f5047ffe62adf42b77e536ae8f5657597f559aac60af07eead95e57a39ba3d595d6ed2726adf5b95ed1d566af956961d411fcba73feaf458960b35db9ad96a3bba5e5d7e0757d8f1cff2b7db8aafb1e39f9db0e7f98a1862b7cf28abe76c0820455f761cc1b038a026f8df2d3a1d47f2d5f761cc1b1be37cbe743e8f9f167d1506c0e2d309906f8df29feae581d41b7f5d2f396afbb0e60d8069cfa74b174b506c23db941b37d64ab51fcf84541b038add47ab6a0d842bab751e2c941b375d6117b8fe115071405be8a838b4c26436a6fa6a37e72d404455bf3211eb257dd87306ca2351e2ff469d9eeda3af9b8457a2a0d9524af657dd3762c6c7cf09d8f1f3c2762c73481b7658a4b936357602dcc7c74f73d09d80b74d29a92e9680d89ba3d2db577a62383f46f3076de7ee65715e1743edddb9ccae33e1eb64c67e4bdb32d49b2cbe95feddcf09d8f6e762c6e5cc7cb762) (branch 37 0x7ff1cd29b3c16a38c0c8668103abec78e608f0743e2945898059bedc87d8532bec78e608f3181462fd83c8b7d851028b1304b101b9bf1079d4a08f3181462fd83c8b7d851028b1304b101b9bf10707becc1fb660f49fcf95f63c7304783a063028c5fb07916fb0a2051626096203737e20cb79e53181462fd83c8b7d851028b1304b101b9bf1042aa9d195f63c73fb028b1304b101b9bf9a0972b0d69def2fcb5864286e856d643ae80883a707d39417abec78e7eb8c14a317ea9c8b7d8134e8b12a1669b721cdf83fccf12d78f6d6b36dce5c784292c3a823c1d0faa51625c2cdb6e69f3e504783a14c7ea9458970b36db9a7e7bce97892bf32c7d34a967af65cdcee047f5eb0c02e48c766fb736ea1edcb9a168e6b95573697ec0a2c4c12c406df3426dcdfcd0db3cf2f65cdd9803f60d162611620b736e6fc4011eeb996c4dd06e85e725b16dc92b6bfae62c4e6dd18a7f75ea7bbd6168de775aed2a7bb479eaae6d2f3d27cef843d0b967af4b01cca7775a04786c1cc5c74b9231d880dcdfee3394dd07e8e16e5ce4badcaab24518ae6d2bbbe0a85aad3cee8e0e2d9fdfd4385156c441d8b3dcff3cbf19a2c4b259b0dc90b462f5eef729fd4f1a192abeec398360716c7f6cdf28b42590715be7ca0d9b56fcf2beec398366e990b528366ebb02c95b17941c5b1fdbf3256c292feb5d0e8955f761cc1b038b36c559e158b 0x5d8f3cafbb0e60d9b17941c59b74ef04361495b5fd6585f2acdb09665955f761cc1b58f3e506c7f41e9733431d06d9a07d81921f343a581d983b9dde7709cd0a73b95d7142d2467b7d10aef3940762f3e0b495e7ee5833c67cd3cdbe4734f915c4090cd39b79af68cc5ac70614cd98323c8d34b88bae6869d36734243f18a2c484d4e2ad73660b7401f07d18b23d7658ecf52b7cf97e068b10c16476e02b6ef25a77f99c1fc28d9ea56c7f3504809a00e153943fae687239a121f81a2c430591db7c1f462c04d07409afc628b1211660b723f9c35f8c5162422cc16e47be2853c2117ae5805dedad6106e732c10e0ff804ef7d0cb1f501cd0d3a6ce679f5f07e6d48780c421e6341b3520733243c0125244959a723102d9eafbb0e707c4191c1d9fe9d89e8abeec39c1f23ffe7d60ffdcf3e71050341ff8feafbb0e707ff5ab1abeec39c1f107fa7d7f3fe2088ac1f106473537d51ee7ac1ffd714ff35583e20c8e0ecfe747ae839eb0783b3fd9fe795f761ce20b6f496476c2ca5a3641d9f3c6aae58db9fe797f6de92fed83b35c58836785cafbb0e707c4191dba105c92c1f23b6bd10b95f761ce476d42e1fecf57dd87307643b7d17b95f761cdbf3256f803417074c4979225327c87802c8532a644db80e005996ccf67319da677df5da7d731f59efa423a431073f0f017bb3dcba2077ef2117b9ca33dcbd767b92ef3f85)))) (branch 44 (branch 41 (branch 39 0x9747a39f06ee268ce9186515859d2371b9d9d1958d1cefd11c4d018a9dde90ce305dcece8c8796702c85e0a8efd9efe3f674647768cb839b3a321e80b29dd87eb95eb641d42479d0c670558fb893ba379d185ac5a02ca750d0f68633bcd79d191fa37aa0faf3e463382ac7dc49eca174616bf3a367c8c2e1f2b3e7bd755e28a7efd17674642a3a338165d17343f54571b38164691dc87446507f0ca07eacb1fba39f3f15273d95ebab915979d197a4946702cbad15c8ce0590ca1ee7bba2ed15c1e89f95e755178fcaefaaf5a1cca17bcd19d19745cd56b2c2a33a32cc64b99d190ca3d73b47aee881ff5c20a8ce8c874243994eeab9d196746427b238021c1c08eb78847f296547153b253f3ba59b54d9ee5bcfb0667255f4b993000d58606deb9b9ee43189bce03bb84262e74be67d4aba99ee56157ccbd7d74f3a6f37d54434c5ae31dc2631299a3efcfdafa63b28e2b23669728ecb3296a1f63aa7f34d2e254a8eb4719603b0705a0f9dd87ae1729d64fef7d86579909fc9f37d88a92bd5006b032d992a2fe08ea604eb30206fe2cbaa21dd330ce21272768b7499d2671bbf2e22741885d0261b7889ad3289bf3dc8c6685d8968c73f1a3f674feb51d68e6c0c7357be8eefb293bdeecdf463547eec023bad8d1f8f7b293f6755307ec1dc860e6e19f8f7baba79d3db298f760ee330736cae9e7e2cefe99e4b51d68e6533 (branch 40 0x7856676db9fa765119d44d0111ff3af7a396d4d6535944671ac3468ed690bd9d3989fc5a75517ced8f489ed6a0bdeb836ad549f3f9a00d5ac065037d986d6bfdb0173e71faa879d7b8b432a827b5aacabb2a427d869c1c08e8a16f34d1cd4b104d82c4feda8fe9b393698d6aa26da585b0637326ee74bec5bc148db7f1b706aae716ee24d8aaa0771dc2589bdc2d71bfa3efcfdbf571328e9c755333e7f1452e04d2b8b776a654e4ff3dc98b942909fc9f0333980dfc8e1b9eab877eee8d899d0274d475a3b173a0c63e50672725556ace63587ecd2f49ee4ea7bb165189fa22b1ef6593eda60935551fb34b90cfc7bdd9d3dbdd83b8cc1cdb31238caac1f8494eaadbf3f167f264d5599553faac4774caa8eb4731d1d95cdecae935d86a5565eec684639f8b3fb3a773fb3f0e774ab51d68eaaa1ad1d8b568edf172b05913dae90ec0760e0981ea59646b97eeb1f9ee13daec65a84f62eb8a96fe2d5c43c2b176cc3b10b15bb8a3886f0f24edab47174cc28bf470f55d0dc1196aba27958288704760e5400aad553f655134aac8233083f172cc28bc7f7ecafb2bbbd37ead7c7308ffc5c5e1473fb3a77b59196465a195410e0985470ec145ea5ae513c439ae9f17ede1b4316f0ec5db53cdc2c5eed0637b66fe14f602605708d661452a399c42eab18faede9875640f1485e653cd34e0eb21c7271da947fdf39ac1c08eba6d 0xd5a295bcc55603b077518a7871df8b38ec2c489f727fec9603b077498cf875750efc59f07590e39263551feca6184f9db04760e42aca4f1c1c08eba65d66ebd13ade632b36f0ac5dc5835cc699f7d9ac0760ee9334f0a60d4c136a9277f4a8588c92b185272d70b3499f55a99db243c4bc29832d530ee1a9c1d643a354656c16a6c11d8390a8783811d755ba8dd0a697d4f3370ac58c3b36ed849d88f8563161cc36eba4660e0475d2aecd7dfba45f0adff433914e608d4769d1ff83811d744bae5db2fa974cbe6cc2b79079d9472b9c8672d96f8d750baa5d3ee937d283b7f80fcb6520021e48875bc423f94b2a3a4e178da9ecff16ff4a992a81aae01b7ae6e7e9c63032f961a0cfa957373f376189e65ebeba59d379beaa11a619dc2629299a3efcfdafa63328e98e23477591f3492e6f4a77c1322ee68f9fd70b94ea17ef7d864f9909fc9f37d88892bd5006bb30206fe2ca3ba6599cdb4e4ed0ca3b38ddf933310ba0cdbe812e6216b4ca16fcfcf98cd0bb1291a67e347ece9fd6f906af7d1ddf65237bdd9a88d3ba491dd78f7b291f551f9ede683f7e9e33f1ef7674f6ca63dc7ef340bbf4f0b9f8b3bfa6712df1194cde1583ea19fa76509943245799fb12d1a2e7e2d444ee9982347b0d0a3b5a22f674e627f1695541f38f48585d709ad317bd706d4aa8be7f3401ab540df661b5adf6b85cf9c7ecebdc5a195313da)) (branch 42 0xd4655995113ec34b25c3a27dbcd34310ec4135cb313b6a3fa6c64d9635aa81b68e16c18daca13710c5ba148df1beaadf16e62458aa9e771dbc59a9dc2ff47df9fb7eadf651d382aa467cb4fe2825c09a3716eee1ca9c5fe7e7d8b8c2909fc9f033b92cc186e5aad9dfbb9b6267409cf7978b7d0630f2833938aaa956531aa3f623fa4f72743dd8b08d0fd1158f7b2c5f6cb048aaa0fd88fc867e3deece9edee3f7ecf85dfcf03660f195573f092155577e7e2cfe4c8aaab2a87f557cee993796c747656f7b2b84d660875587bb1991a67e2cfece9dcfecfc39dd312f2eaa66b476239476f8b5182c09ed73877b7d9f7a9654dbfb507e7b84f6ba595313d8b524bb7f11ccdfc2b172cc3b00b157b8a3886e8f24eaab306e77343acb13c375c63aae09e560a01ff0552b2ff665fda39237e60c4f76297187f1fc2e89e9a64e6ea49c6cb532b89c9568e39847fe2daf0a39fd9d3bdaa0ca832ccccb10e7392e8e1d8283d4b598278874df12335bc345c59c3b172d4f368b18fb418ddd991853d8092594e359851468e6736faac61ebb7a5caa5878a22f33886999923063934e43a3fef9cd72443afa97558976f3157246fd8c1871df8b10ec2c479f727fec8c91bf632e1d5d43bf166648c18e488a747fb258613e76cb54865238f2443ae99758bb1c4bb798c9cd3c2b173160d5319e7df66648dfb34b0a60a6c10ea9077f4a6588 (branch 43 0xa92b179272d70b3059f554d9d3242c4ac29834552cee1a1e48c18e528d0de31624d943e48875d52ea17db985f43ccdc2b15f0ecd3b61276236158bf8730d3ae119c910eba4dd92f91747be0dbfe847221cbb14ced2a3ff9221d742baddda6fa974bbe6cc1b79211d9472b1dbe72c96f8d74fbcbbe25d22f8530778e380ae217b78043f7b16666089f6ffa2d1ff983312de485308b30a60ef0ae5cf7d336ffa151ff9836f2422cc1de2e729778b250113cbbddb97fb79211660efcf7d13de4205710fbb1b1a3dbc5c2cfd567ae99b7fd168ffcc29896f243f7bf2385f7beb44c2df5979e983a1b95c45e036f336ffa3d1ff98931ade48a5989bf3f78279e8a0beba60e7aeb147b7ff6f24998c598d3237d7073d31eb95cf9859ebbfdbc90cb30b7e7ef054305b7c97306623a8f1446df9c062cfd696636fae20f248f25cc1988ea4c50ffdbc92cb322656f49325ff6f24b6a7156b9b32b7bd8cb25cc1988ee2ff6f24b2ccadf9e9827dbec25af04e0b85a17d29f723dd516b5cde17f170dfc02abf85c12e60b8d7c3013ef62fc30d3ef62fdec59acd4b798c4619a77e2c53b5393ff6330cdaa19df8b1e8ff6430d47cedb28fc733669cd488d6f318ec3503647d92c3518225518ee98b5d4651c994c352a90770d96db61e66cd3895f65b0d4c47b6133186a3047aa51999b352e8b749b7fd8d350e44a3ff3366a5d0ee9174b88b 0x6f24e2cd39a9746ba54cdde939c54fd1a8e0bbbd0170b10bbd47c2aa40426260b8042e01eec59c218d6f4c70d90064c903343978b28aca4a6519032819bbd32c3945efd94734c86b305ecfc189f47fdacd179f39aad52ccd1ffe47fe8fbe23dbcc64266360638193380daef3bf1679b686cfcbf27fed14d2aa636ca6efaa39df8b35ace15a7b11784cfc1faece9bfd767dfc4fa3fda8d6a8bcf9dad66549953e2d35ae9d752a9a6622d1ffe47fe6a44feecef476cb1177cd39a9132de63353403ef608a1b50db5f0cc1fb61366ba75d4aaa0788a6622ef61a8c13aa98774cf89aca99339356ba75d4aaab2aec116aae770dacd6d028be9b9baf756eec57df222b5bccae35bacad875aa2d567f8ac52c57ba5455fb2d35aa8b55d0369af664fc53b61369372ab9fdaaccab3053aa5195ae9d752a8aca8b2a9be69cd4ba4dd42e9b6ffb29ace05484f393a8ffad74eba8ca5b2b0cadd5377cd39a9747babdd6624dbc95681d114ab545653d955aea5d1ae9974a9a9bdc5505e0c6e863f86403da01adbcc651df8b2f93ff661df8b368ff673e76d94de388b132de63343677d9ec12aa98774cb65349a154e3b86d16db0f11e287da389b6c269304daa81988b74bba7dbfecc392a8ffc45ba4dd3aea312ede4c62c47ba65d4222ef798c85f6c8c69946624dbfecaa3ff126de4ca2c47893bfbd8bf8ec8bc8dd7bbd0befa22febbde))) (branch 47 (branch 45 0xb1622ef1d8d95fb2ba3e1969f7b77e199b9f086699895132dff66d1ff8996f2669624c4a8971337f8a140329c667c494c3897e087fb3499c6624b9b805bfecaa3ff74d8936f2651625fbaae99127785428065786628cdbfecda3ff132de4cd2c498971337f56502f8a7c437a666ff7578ab9d4143c439c1e66e5e86770f867e0b84343c3459df4073600d348cc4d89f146dff6751ff8a3136de4ce2c4e89f13779ab9573d23c5099ded9fbdb400cdbfed2a3ff146de4d22c4e89f1477f0b9605d545cf431d9e8510d03313edff6851ff89f6f2681627efe780a2266dff6851ff89f6f2681627efcfde26805c2c87a47695913223eeaf1573ab7f76982f4446df147f1f13af288efaa7e7a67b87887387883941ed2cbc1a95d309abfc359355371af2cd7d4826c26ba9fc538ad15ede4aa58a91566a6f72ae3bfefdc7df039ee69dfaa999e7fd55415ffc53c6677a6a3f854f1ef5dfeb0177af0cd4ffbd36fdfd55728cf18d54f8a56264513e93354cdfe284d75898e65ef1ec4d8f7b77bc782f8a62639a6eff14280c4cdeb1337f8b1366266f7a1ea85def417c53144fa77f8b15cd7f7faa0fcc5f14ef4dade7c1371ffc53e3a267886fe742f0ef589dbc650aca877e5e8f0c458991466a7fef933f86ba7d1731a6a6ff14268c51169de3b758bbe28aefaea3d05e8c458982d3bd37b7f8b137f7f0e7e2fad19dc19f05e8c4c8 (branch 46 0xa3bd77d53f3f0f9e5feda1bc34b73e1dc0879c340e7d8c0d1b9b8762fb46f1ce7b9ef680e785cc5c4afdc63f8bdd1f5c65ce7ee473b87a2eb95001cceb9c3c49ea3c535661fbc53566e6e7f51d63c7ea8f54d874074e93795c718a32c66b798ea60c61bafeecab49dd3b6acccb513b9831d5acee1bbdb6bc03c638ddf77b06560cd8d56c4ebab7ff6b732dc66314638cb19aedb6ffbba331cd947fe314658cd76bbb546db7938cb18e32c66bb4ddba316fae559779c7978391ff9b9bd470fdcdd58d3af9d063b0cc638cb1aadff7251ff8cb1aa31dbc9c858d318f7f8a3137c11e85b1336ffb3a8ffc4db79338b1377f3c05336ffb3a8ffc4db79338b1377f7c85f1bfb1967ab3816c7dc07d91debbd47edfeb0177fbabbc17df1af3a226fe3e275ef5555373d33dc0f72657f1ffc3a93e9d65e356fbb78bbb9d06f40fe3646db793b4b1b6366f5e876bb85eddd2ccc6db7fdded7809f47fd6adfbe375bc9df40e2ad5b6add1b6376fab1679fbcee429a77ff1bade4ef2c6edfcf017fb793bcb1bb7e7ef3be028fbe51a77f8a40578f9d063c37a9bcb7fab678a47eeef149ad8dbfdef2fc6fffbd2ee5c70b7ef15e195fdcd13a1e201e5efadf61e66e8f7cebd25f1dda9cdd87ad0e6ec3ce81dd69f7bedd16384728e71ab7af43c5dc2e0f3f7dee1fdbc9e940e2ad5caae71ca39efab1e79df782f8a7df0f4feed0a3d3bddc0 0x5f14ef4f3df9d067b7a0738395757ae57f5e6f6f51def7997df4638de7d266ac5ef7fa95de9efd11ff86c4653efa37fbcbf70dfe1f084f91fac7df4638dfee1bde82bfd8c6333bfc50bbf9d0b18f7d477aa0fcc58e7bc5dac5de7c13d386c7df46ff70dee50befa37fb86ff7bf66a2e62fb86f5e8ac6ddfee1df95ff879bbbc628c71be3a7f76bbb57875a13b2c47e8c71be3a6f5dfeac5df5747a0bc36318bfdf9f8beb4677071bd79fd8dbe314638dfbc58271bfd8c638dfbeadd1d33cbfdb9378e7203f77a8d3d53e9ff184f3d0fb7380783f1cd48fee8d5e9fbf7cc05c5abd807f3f7fbb074800f640955fbc48fea901e1fe96240d53dc80888685d096af86e877fdefae4663dc7c8fb13edff61d1ff8f70808856f261c7d27e47c8fb08089f10b7a61f434027ef1627f3840de1a0bdcde1a0bdf905d173aa9e00830b65fc53e290b65cfef0426168771b9f3900c85f90c765110e888ff123ef32b54fa905be27c20adff64b48313e8ffab243d482df721a245bc99340e220d6a40d483a909548840c20ee42c48deeb272bf21787c10c911f7b778426ba1fe43911066109085f70b7fc89a3ff721e1116f222210a58424217c42e43421f7fb879b910bec86dec87b8099842dbfe4351ff842dbc8862c21a10bbfa90c0be6ef14fbdc7ccefc53c7177fbdf4e39e81dda80be29f1d085fea42f5ef38555dce973dee3fce909)) (branch 49 (branch 48 0xbc0887169e82205931227c11419e366610f6ff91147fe10f6f2220b088844c21f7b844217c113b08849266dff22a8ffc226de44516111eea844ef775444499b7fc8aa3ff089b791145844efee453145dcac5a1116ffd1708cfe08d02c22e119bc5e44670237a27f08238652584642377bb044680fbef70fede4471611bbfdc3c439c3a91d95fc678ca446eaa17f8ede9ad8e079e1f7b76227f05fea9dee4178447c77886f4f10bfd53bc6506e9f647ee7de39d83b0a907e084dcc90d8bece39f3b8cff71bc5c0afc91c613c8a497f5feace049b9fd101f5454917e4a0cfa925e0954bb0ef9c32ff7b17524b992dea3b1a2358c260a9282ba77bdc4fc4bdcbbcbc6f793a4b839b44e6d11a261feecde499f9e826612109484ac25a12f6ff92347fe12509484bc242de448c254b09384ac688486f4488a49e1c94ee12e2ee08510b490b49f44c6ebab0e4d7709b10bbd518b40778c6da1139d1ef72bf276a497827922f2efcf3a517bd5e023ecbf827d3cfea4ed492f05027cf9ad4921ca1e656a4f549fdf09e84fdbfe5134a313e8ffad492a93b527ea516f849427613f0a1b7914140e2ad49ca93d5282a4fc27213d0a084fefaba3a4ee57e506309e7a0a1e0515492a941e0a348bd5287c949f9d26613f0a2b7fca0a3ff0a1851428e13f6f2280b09fdfe64be0a04fbdbb3309fb7fca0a3ff09fb79140584fef5f050242df27 0x4d7dedd995a93fbe13f6ff940d2884fa3feb52877c27ede4505038ab527e13fbfbdcbe29fc2d86eb2cf4c1ca00f372fb2888cdbfe51d1ff8515bc8a32c286145bf3e23df197f0b783baf77828beffd1f14ffe73ff5dfe4a2cafca37380149527f0a3e530a2d84cc28f0a34e16ff94147fe13f6f2280b0a2f1084fefaa28ac605e1e7fef789bd9418b09fdfe248a0fede45196145bfbc9787ff7be84f78228fc522f7befc2c2ebc8a4de2cbdef1378c5729b2e394a0bea9cf99bff414c00a7f054273c5ea530829ccc29e14d6ff94f47fe14b0a6b7914c5852ef72850b8229b78da6336ff94f47fe14b0a6b7914c5852efcfde77b17fce7cea53657ff053a79fd4754a6f1c3291f2ccb9a6bba6bba685a6ef4546361e7dedd8bc329f797bfc518f1e0d4a7720be387cbf10df8e0d27defaa1e340e7fe60afebbeb958dc833d50be29b1dfcf0177f882f3877e517973fedc2ffcfc46dfe7f3d04d614bf8f57ebc3bfd45cc0fd77b905e111852eff7bea8549e55113517a14bbea52e797f876e0a9721efc7ff7de69bb1e78bf5d014377abf78f9e7b9ca3d7fae8bfcdf3ea3ae4a633c7b184b8cafb8e8ec4a9aa8dbcdd1ee9a9518e858abc79697ae55da317cb9eb9d91bc2e2e97fbef85f561fe385c9c8f1146345bc98119cb75f8cf1a26fef4c0f4e8cf3a7a788f178a9ee15423f45ff055a79fdc9dc8586559fc09a42fe3ab3) (branch 50 0x99b7fdd0d2784fa3feb52aab0aa4eef85548519ede4e8a07156b0aacf21467df55f744f2bf747a27bfaee8c5ff455e564a5f3e1159ccc2aadff2ace2728ffc67b9390ab8555bc9d05bafc2ae33eff7019258bfbfa3e7b3d31e867419de8f3d552eb058bfebbdee3e6bbfc5d8b0020bd258bfef71fe7a06fc59db312f1cf7be9c73d03dee3fce9f3cafd99e9a7fd745fe6d9f51de3779e2da71d093312e2c459b7fcaba3ff12ee4e4588555bc99858b312f7d5333d317d33347873fd7394d52f7d9779980affd1cf72e8c2939fd471a66f3efee4e44cb79334b1337b942bf8fdfdbc99a5899bf3f799cf9de857f85275a47dd87f72c5f3bb0efc47a67564658bfebb9ffae73f8ee94679d1e687740dfe28c56f042b17def923bd32c7cbf5dbc282b9e325beac354af542c2523c39fbf9e02efefcbebb9fdca65f3e6b11ffbac1afef54e600fa47bd9873708779ea87d23c518d7e084cb62eff7cbef7d50f5dd6988e165ffbc282faee7fbeac39e99ef7d50aa3e797d9d9aaffe7b3e0d8dc79e17f7f8e917e37086bd58eefd6f37ac171870e09b3eac3c7523aea2333b1b8b03b4bfba5cbdda43f5ecf14f7b8996e9172862b4588a3bd36563a45f0db5e29e7b767b93aff6f2765038aac943559ab5dca18b31af7d5bbcf2bf6d70c748bfc5d96f0df26dfe8f7dcfbf8b375f8d76f26d16e9172863c459df9e99d5b40bc30958ad 0xc7efb7f8927cc27b9f6f5dfef7d09ee4a82c5fe3f7dff8bb178041aac9f258bfbf3a5cf6dabc4c3b7f2bf25ba3c31d22fc6ec74c5f095d9ffbafddbade44b16e907f42577fb8739613ed31e966320cea8e0bc31f62b73dc7f7f8926bf3dc7f9efa71bf9c977c239c92f0c59f7be537bdf8b9dfe740e3f1b1de69f7bc4def65ecbf7e5e18bf1bbaf0887bb29b978a3143c10ac5debc3bcdb47f8e194fbeab185af557b3c3fbd1efb9f796d523df636349f1dcfbbd0f53efbdf7dbebc1c8e785e3fb9119fc2feffe6ef373fc618e917e3744c19cec8ffaaff992d58f7fbdc4fc676fde9c89cde9fdc671b90511e23c63744c8c31ba2678a4cdd0f7bac4cbc35651705fe30c6e89866e558cef7dbfdc1e92c6ede7c96266f1c960c73419ea8898f3d01786acb187cd3bea4afaa1779f05e1ab2f4630c6ee7dbeae6f694bc3bc7df5a977fa879e1e8f3cf51e6e5e18d7e3b7d538f67c65e184a6f1719787df6faa7474f3ca33ba3c3130cdd9fc773edef33c316d062ef4dc19dbcf82f0c74899bea9cf694bbe2f8fcbc3565e8bb44618be66ea976d7b16af7bfdc39cb1e1a64614cf8bfbdc82f0c5f8dc677ac5fde9ab17eed5bd642def77a82ef768f3bc8c7e17a83b444c7b9787a35658c31d23719bbaef720bea88dde347debbf15394aa1f982c61898153bfd40fecc45587dcbc31c6286f175658d3bcfe5e8137f8c31d22fc4c)))))) (branch 76 (branch 63 (branch 57 (branch 54 (branch 52 0xc85afeff70e72c56699e6084e30c4cdf8b7de45f16e4c48d3efb7fa829b945d85244bdea6daa4b0a4de150a6e5beade3d02d9ef307a14dcb7bb62c4bdebbdea3072fc58bbbfdf78ee7c16c60ce0b71af5fcf87ddf8673d0a905cfbce91e387abc71f7bdb2fcf9c8135d5ff130f38dc799951863a45f8dd1322f7f766b931751aaf3bcaff32a3745e37d9fe7dfe64b7f32a377fbc5b96fe656f5bf9951b8df6fcf4c79a40aff32a308bfbf3a0ceb4674187c15fe654618ddbeabf551ce833ac3cf0f46702307a0f83d479e1619c08cce833cf2bfcca8c31322f7f77edf5d4cf4c7a18c4833ad09566547437dbd349fec86cca8c317b78b057f9951863a6faa8e74189a532a3a7fbe3a3dcaff32a30c748be2fd5bb7b9057f8e917e2678d1f7e7a62cca8bf777dfe60b32a3744cdf549c51ef33d33ac33a0c8987f2bfcca8c317e376fa94aaff64366546e899bc282cca8c31337d534592cca8c31bb7f9b96654618ddbd6654618ddbf3d305ec1db60bcb32a30c748dd1337d51fcc1074ca8dd1322f6fcf4ccd4ef0282644ca8c31322f6f7249951322f6f8c23dc99d32a30ef8bd65f8349ffa2137a53bdddc6977b08f422eb9f3616a9183a38c549c66da7a38bb49c66da4f6f40f37572ba2e7050aaf850f5a3f47a2e70b7f5bdffa2141fb84fe1700fe02e3b8ea9eb02a98fe16a9d17fe885a91ee70e8bfb9cfee7557ded53a (branch 53 0x3eb9ff1766ce77974005b19d0eaebdd13e09d6e73b43ff45da1fdfdda0fd81e8c20e36450e0d104774e4bc8b4c3bf487cc1c8be4e68d30efd22d313347c9c874c3bf48e4c2c87e49df279aba4526578422b153d0ec50b4be328045f7035a39897c9fe2a4fbe2efdd9c9fe2ede47fbb80d3b6cb6f1cc2c6594cc48d94731da1bbbef061a356ce4fa5265b49e556fe4f86f46db0f1cfef4c6db613d5836d5ccce32ca6621cd6738d1feec03b4791fea58cb299887651cde73a46ba3ea816611cd8739cd1dee7abe329ad1cc43e4ff1457df177e97c9fe2a5c8ff7601a76d96be3c5494cd1a398a41b57eec61895d1e4ffa45432a84edab5f27c3777ed878dbf7762a5b09e0c152ada67196527651cd947fa581d89c8ff45c65949d847359cdf32a8faa053b44e6d989bf8a1abe329a45338cb2998947fa5f23fd4a624caa3ea81668ef1e6a668ff45e47fa5cc4a3ea816656fefeaf8cbf8e8b69faf0696bd0a5c5abf76454a3ea81668c6bdee56f4ab85c97efebfbdb4fd78aaf8cb30a651be72beb27aa7bd5f196616f72fffaccff57c6598532b79e86ab15f70f5b33f4ba3ea816656f73d7e9747d502ccade55f76ad88ca947f019847e52fb8068762bde2212fc2933df00f8c5e2d57ff5df734ca9a31528faa059a315232ef496014847dc31fe9bf6aad7477cd1a3ea8168171537b9eb9e31f52f1bd1747d502f8de8b9a3bf 0xbcd7c6d83d5afb862b49407c62b96fbef11debc65f16ff470b1bfa3efe1c5192f8a38ec5cf7292f0bec97190b62e53c549357a1cc03ee06791feec6bb5f7c650367fbb96acb56cdf19635f23ea817902e36eff7a358732760099a3fddad773e8fc8ff782d5b77c6ca3ea8168171bf7fddabeb8cef7bd77fa9aef4ee8d9e1e0d737e81bfa3ef7a562be317ef2a3ea81638ef5fbca8faa05a05c71dee7afde547d502c71de55f16aef72eb1ef758a8fbca161e5d79787dc38cceff1762bb510a4af68fbeb83eae5dfd5b19787d719dfeaee1c5192d8af8c5358e3ff7fa3ef73d5ed1ffdfdf962bfee4d77e7a659db162b66bc9fc03d3df717a9d84a1bd8b1c639c748ebbd403c847dc007dd9cf452d02f7b9eafe3bd39639ef7a6a5de6abc2225de14d4bbfafaef5113705de7e558f8a03f0afde9c8faa058e7bede5f7a30cb97dc037a2fb87debc8faa05e40b8e9bedf5c2bfefd62a6ecfdcf5fde9afe6abc3ff5ef1762e351cc2558bbfeddb15f167b84c28ae7f99de6abee1c2677c57501f1ac99c5e94ef59841f7f0e28c96c53d71976698515f79aaef5df627f642db39c85ca5de7f62de1fc38a3255985bec09955be137e038b8c16614578b9f9cafe28fd40d34f7f1daa01fd42ab87f2bffb84c2de2d4bee130b7a80cc2df9f6cba80bd88fb6570afdcf2abfcc28aff9fcaff30b7dd405ec4d558f4cabf9a95787dc22e7)) (branch 55 0xfe28ff1d917fa855705ec495597f308990afef8bd15e2e7f55cf195d7d5f17a2bef726bbfd5ebbefc3957a330bff147ebbf8eab97ee53c65f155bea8fc97f195d7d7877fad975de16b5d7d7797c50e53ff19fca6fe616fcfc3f25fa59118660b1651aabf6770f06e747a231c5dffdb981d8f8b0cc5b8c31968ff7b723fdf116e3ad1f540b13630c658efbddeef25f7c2e77bbbaf2ef1795fcfe2ef77751f71e71ebcbc2ffee1e3b7abb9bcfb7b925f7dee3bfc44f8fbee7c7f78f762eeab219ad9ebc3c25de7d6be3becea3ea81626eff11e71b3faf2f0fbede7c7df78efcd5787878778bcbc3c3efb7fbef1defbc479f390e1c5192b16759eb66b73affb7105873747c62fbde11c87051dedfdd858b718632c75dfe280fc25f7a30719726e3b0f1600f871307ffb9a8faa05a05c618cbbfbf2f0f4439ba321ed8eeabef9c88fc7fd61b3ecf4e2ebff7351f540b40b8cbbfbf2f5effaf16cf5e8bb6afe3f75ef73c4a64b90c0b53fecf5dfc38a325fb2d8d5f219fa1fb83fc4d3fccfbdd6f7d61c87c5ccaffe3bc6b3bc3abe4389bbd626efab2fbbd5f21f8d237bb8ebbfc71ab1a73626ed11377aef4f689bbdde6390f8d7787589bbd3e226ef637a4bbd778fcc7137d495f21ef635dfefbc73baab17cf8ee7cec58bf0abc2fe0c3e8c4d895ff3e3937c51fd8bd00fea0e543e05529de7a4bbd778bd8376c5df12afd9fc655e (branch 56 0x1e8c4afea957f1350744af1acfdfe5f7b1747c6f0c177956257fe28fecfa8d77977945ecd4c2e25725f8073b70cfc8758e88bb0effd162aa33dcee8b9dd17398fa3dec7ef0e8bbcc6ef62cbf1e8bbcc6e7746aa0b8d54b8926995d2da8f314223f87592b8fa73e3400200cc79c7094c7fa3fde3c8ff7d470a3ea8163ceff794a02668ff78f23fdf51c28faa058f3bc66b4b9c041df9d308ca978787dc37b9adf081f500eafefde3c1f5d1f04033df55e7efa8e147d502c7f8f3bf87c50321bc2a2ad4ef2bf75f878a0cc6aa3fdd7c8ff7d46aa3ea81638479dfe32bcf7592f0eff3ca668ff75f23fde31aa8faa058e1bfac977a98ebdeb1abc6e5dfd1dddef2ff7fdd6aff88f92828e33bdec487f1b1233b7ef4f1051fc587fef7797ce5028fefb7fa979e5debbc2cef3caffefb7f391f25dfef748f188a23bfdf78e7755f1ce44aaffd17f061d8c6affc51fd8aefab52bfbe376f50a1beff87d687d119efee73faf4bae21075e1e87d08fb866dd3442e7c805df47d502d02e6dc7fdf9fbcefcbfbb25de551137e0c3ffeb8b11f7d8aef5de7f79922037f0f442fe9c4888fe1925620909dfd45aac41217c1063faf0efc8600a7bd2fc6c7d882a60a3b290c904ffc3d1b1f39415c1327f4b5210d143c495f0a833854ca68ff20f91fe42420a8faa05841eff794a668ff20f91fe42420a8faa05841efced47ceb0afef897f977f 0x4e10fe24e4f088558e4f0895d22cfa59908a8a0bbecfe920e11714223a87defeedce909fa4858464502a85677bbaf7bef11e9c23623fe1d787dc2c91f7bbcbefac91f7f9e5debbe847fd10c0a3ef73fcf2efe78b4238cf6dfc5af810f8a255f1dd24432a0ca3f3e73aad477c473e88f9878e767d3648ee92262fdc7449f01e5c48a5e8be127ec8b00101f6462c0f924688d3308b84651fe46723fc8ec25a5308a846422e8faa05846efaa4d8abe137ec8b0353347f919c8ff23716a5308a845d1f540b08cde0fefebfb3c7f57c267dc0cd1fedbe47f91784d4a62d51f540b08adee4d5f0993347fb6f91fe45e135298b547d502c22b7e75599e9855e1f75ffd643d6e61b9ebbd7877f1f9a97a1b6f893ee18d46634459984551fe45f23fc8c8b508aa3ea816117beaa9df295f127dc39efd61f9a8aae630f5f5971a22f867e823047d91a18894dc86663347fb15a473e8fc8ff23d6a4664333548ddf08cf71e7188947d502d02e11dbead498bcf7eb0c2c6ff7fbcae246a8244d899a3fc8ee47f91f08da3ea81611dbd9e3fa824499a3fc8ee47f91f08da3ea81611dbf3e38f892f893c48eb3d5f91effc2fe0a4d8243dd9ef624b08e847efe17f0344fa8ef3cafc8f7e487c93847d1f540b08e8496fe72cfb67592f0e43f67785b34bbe8495fe8fbc7ac7ecc87d9df971270bfc7c5f6939c8f8e7755b391ebc3845c85414935))) (branch 60 (branch 58 0x2d02f7e7ef3cf2243e49d1f540b40b8496feb25dfdf97ff7dcf9c8c49630516b0fdebde36b99fc38a3253b931b8d5dcee17f061828e0a4d9f51c6f96cfc5a90830c147fec56cf061b19bef3150618bea0c317c1eca879b54147fd8c1288149678fea0a4e784393505273c23c51ff1d8b2a0c63d2e5e6bc763ea1c6a069a608edec60947fa6dd9e6fe23ef5061828fbfcf2f0cefef8be0a3efe72c47e533ed80a48bd88e9cf8381ff8fa3893c2745ce0249b32f7e4985b7bdec7fe303bd997e24e79d24ac6ebc59851260ef02c41d5f13e1100911ed0d607c80fbbf088c966151f540b30a376fa91162af89f088f7df43a3ea816616f07b3def57c4f84402447d0e8faa05985bdc9abe27fd0e8faa05985bf3aaccf4c2abe2782447be7ad7319df50addf988d33cd41a1af478611009102117ed0a3ea8166244fdf52219ef7af441223e8b47d502cc4de55e882443d6d5cf3f78a1d22e3cc85611190ccdf6851f540b40b89fbea477bca0eb0880488f8651f540b05ef67bdeb0880488f8651f540b05efcf8e07584471d488b11952c223df74067085b45e7437395ad07f77828b6e73f77bbc1d9222aa1c216a43f3fbfbfb9cedcff89e825fdce76ee96844cbcb8af13611b22d9c73f57c86ffc31241220674253dec4ef7795f21f0c4919cf88fbf11f6cf394af90f7a824439588ef1f97862482443e23efe728927d6f72be43d (branch 59 0xfe64bbcfe7c4784a31feaf90dfe24f8ede7c95f21f0c497c47de3f2f0f0be23ef7b97877be2382441a838def5ef1b01e39b57c223352ea07e18c47fc3d17fc7860216a4ca3e23d73092c65fdce7fe88f770bdb03d1c47df1fdce76e7fe8bb770f447b3ce5623ef8ffd1f395d2ab17a2e44a89325f81c2fd5cb9dce7739f34e23c2522799df62adbe69c4784a6f051de65f57cd388fbc150651cff5e8be69c47df54a355f343e69c47dfcfd77fafe357cd388f094f75eff3ebbd9500e0a1830d5f34e129bdeabea8ae5cf89f11e129eebdf62b094dfebd5f13e129bdc9aefaedfff9f52f45f09488f13f7d5682ca5df627d4bc3bee4a07e95c8ad2147b8931164be027d1f5b02e73b70bb84bfb9d9a91ac4f90610f14c6fc65b7fc67d596ccbdff1a77176ef394df5e2d96a3b779cde0c47d545f584fae33ea2df55f7d525f51a0cf7d227cac64cb00cd1d9dbd48db5e2759586c52dbefdbb55ae9d3b38f75537ab38bbcaa9b619c2b6f05236df47aeaad0521e43c8db8118b9a23f9a8736ddd6397b88f43fd8f1d8e5ee3e7102c4ffd5163c1d179036fd3e233e5d5c03c3a601f361f8440da99d3b6ecc865e1e19f9fb3eef9c4445a99d3b6ecc8b533a466dbb2d2cbc74d96f64806487aa63299631723382b96fb6fc5bac17f17fb4b6e771dc058cfdc2d59ffa3efcfdbf5753319dc251d3c2acf45fcbe7e33a7acbf2416e2d 0xdc81d8cfd00f818ceaa1111fe7b931238e670a427f27c0cfb306191ec17b17bb0aae1dfbb7f633f40893ab3e2e741843f2833b16b9cc5a4329b7567aaf1844304dc4dea07ec67e40ebe5fcb3ae319db2f727a58cea937b246fc9660af8afd254871fb19f90cfc7bdd8ce9f33a7b7bb15b8cc67e33159b65b73f0b19db426bd59f7e7e2ceba6c559d921ceb9dd12f56763a3b2b9bf6e44c54957bb19f8cc24918e7e2d6ace7f633f119f873ba24eace6b47624cd1e8bb49a0ec19dea44ddb1c9bd975eef73dc27b49d649a13d893719e1316fb6e1932c19f08db35b73ba27eacf52676fdc9ad8cfd0610fd065ee5f281833b0235eec67e331e38c3ae75fd3e4b19fa8cbf4ec931b7447559ea4e71c673ff1717851cfece9ded27d927d92636e209da3d176944278828e26029909cb7db744ed532d4c6c6b3818e6633e2d75dbc9b6c19f1370e604d1d74cea94268a28ce712547fd833be7358cf725e1436f30936098c19f133a8c2030e3bf1204e67c579f727fed86098c19f133a4c5ec3aa491df8b7e339c4b426a8ff25d833be76c1676496e24bc4c8ce0a65c95b91b17adf6dfedf6098c19f133a4c2671260405b73bfa204b19fa8c6949cb567c5667d526b6e4d760cec0a2aaf1dc37546739e0e4da2ed82ce1e264670532e43dc9fbad469b6e4ce60cf8df873025adb9989919c14cb91d7272eaf756b7fdaf19ce5f389e3)) (branch 61 0x880a3fdb113233829975cb931724aebd74d8ad6fdbedf7cf4b372bf671dddfe30fddafb136ab61b713713786b7db7e2dd3ba6fd1c7a3fa3ef4e0a2fe5d1f2e87c2dc5bbbab2787f9f9f62f90881213f93e06b03286441dfb91d911f8b9d0637f283393c2a4698498fc75f2fe59d75decbc7c961fb3f1ef7674f6f7626f19ef08fc244c6fcfc59d744cb2491d73ba26995cdfb7226deec2391a67e2d4fecfc39dd11e6b47624ed1e8bb49f0ef5226ff2818100dbe5da40b24f89ec4a084e5bedb864ee3c59adb9dd145527b6fdc9fd84974197e7fe5230787bb19f8c3ae75fd3a0b2fd3b24e6dd3e6a4071968e7f674ef6946c946c939b71040d1e8bb4a513c414d080b7db7440b606399c6febb7a7854a40f16a8bedcd14a711d47fdf39adc9a8525bcc23d826fb9634e1c77e2eac2627dc9ff932c137dcb08dc3aa471df891c713309fa3fc9a7cedb24cf126a26e26f197256ef108db7db7fbe5826fb9456c27b1260d36dcefe9ae58b5d42e12ecfaa4fedc9b6c0a5abc1dc3751ccf0a5a2ed8789b89bc45c92b94776f8d36dc9d18bf8730266db9989b89bc05c87b9017262eb56ffb6ce5e38a1395a8ffc4dc4ddf2eb97272e475de2ecf16adfb7dbefce7cf2ce0575aff86c36fdf0fde362f8b762b45ab7db7fb7d82b5b73ba706dc9d155e3b86eaa2ed878ad1a6db93a982d305cb6e662d5d9edff6e9cbf47fe2b45abaf (branch 62 0x5da62e5bf6fb7def35c94d36c5da83316adff6ed1ff8b5172dfb7dbef1f394cdbfedba3ff16adfb7dbefef729afe7b6c978b77f8b96fdbedf7d55b3a0c7b397fb7edf6fbf38078bff7d8bde2b749787c6c58fb17b7de1dddc8fdef01d56b3a0cef72febbfbc97862b45a8b86f4a77723fef75def5cb15b7f5ce3ee4dde18ad16b7e5d0665d063cd704db75bfdd70702bf0d8747983ff975453317e33c69b7fdd147fe2f45f8d319edfb7dbefcbd307b937ccdbfee0a3ff17edfb7dbef75c16cfc6d9cfddd04bc26bf8eeab91feedcbbcf7802bbe77f5dc1f3eb0a2b67ebbe40d1f3d878911fc78840421edfb7dbefaab79927cbd1e040f1220ee111d14cc236dff23a8ffc20210f08db7edf6fbf3a0ccf4c7ae5f1b17fdbf6fb7dfef3b3eeb9801b8e7ef3bc97873d87ffdedc8fdef01bb72ef5de2a082f5aa2b46f771446dfef62c7c511dbefab7f992bfc56fedfb7dbefce833bdcbf9f8cbbf3d33bc9637889bd2977f7204172f9444d8ad1be601bc25f325cbf27137fdf974187910e44765f9389bbf2e8332f4c16e5cbf271377d4877a4b97e4e26c56dfd6e3e4888cbf271362b46fde15cb136606fcbd332f4cb047af024f2f930085fd24b74c2f01b6f493091ef7afce6e16ff1b17df384be9ac25ede63fb2e8c8efc499e4ffc9acba32abe9df893747f93af9db649ce24ec2484de12f09ab7db7f936c092604c5b73ba 0x2676e44fb024aa4d1dc32828bb61c4de13f6dc8a0604930272db9984909bc25ee4cdc9eb7fc9a3898a3ff09213784bddf6e4d5c9f84cdbf6fb7df99b49f69dacae7bf811276df2f15ff2f15b7edf6fbdeb97fb7edf6fbe9ce149805b6f978ab9b17b7df9f6c70990535b7984d1df8937c9ff93a77e24fd1fe503e76d927f894109eb7db7f93ec09ab6e7744dedc8a2a93c770ca4a2ed87851db72291813f6dccdc9cb9436ff93a713547fee4cdc9eb94709cb7edf6fbfbd0bfedf6f4eb9d61d73172ecb176ef13597a49ba49d48b2cbe16689f70a0b015270228935263d65d49f3309e850dbfe5151ff84d427213d0a1b7edf6fbd137c09d089fc3de26e6540c5f7e5ff1b7fca2a1328ffad49ca93d52877c27213d0a1b7edf6fbc72750b8de8bc45c28a5d3bfc1899850dbfe5151ffa740850dbf6fb7de8a2005205e294a85a946614df29cc2a47d91a94dbfbc14069a446151ffbef740f89d7914e23bea50e7a61e516501b6ee1532e9d038955727c228135263d4bf85442a6dfb7dbef44cf0db7336ff95342651ff5a951be1516fdbedf7b95718f1efdc7df02a4ce79ff52a414078edb99a131ed91dee602f19aeff455405dfde0bc36df2fc9c2a1ed91cea8c7d91dbfba11570a8df52a33d33ae02c2a72fa667ef1155c3d30170ac966b6f8546dfa953946534d2174266142615b727e84c169f19757da72e9cba94352b3)))) (branch 69 (branch 66 (branch 64 0x7a7f7084506f578fa98b409bef78ad045705f4d3527e1427d372937d342fbc2b947beafb97a61f98b0abb94bbd3fb7e5e67ea85a6984e1bcbde3e02d34ef44ec2661430a8fd592a37dca8b7edf6fbc672db784cc286151b75b6f099854549c3e0b6de1330a8f142c2a33f0f9e56c4a057e515bf8e9da0efc3fbdd4ef1053b8c0e526f541b29620c29902dc6cac5d4a5f58960a67f1fb2f15b6f495e91fa92c139e5af5f496291fa92ca078d21ed2072cf53f9f9473f39cbd4973f65c4b438afe25842968ffbe7e25ac2861570a5857dbedbfcac6050b029181676dcee8a5a94bb722c2a559dc32d28bb61e1470a5859db722d1814ac0b4b6e661430a5b95f6ff9610a538a4a3ff0a1851c29616572aee59c2bedfb7dbeff65161ca40501336ff94b47fe1496fdbedf78b25a740dbefa7679c853a039c2c14069a76fbc3ad34ff6fdbedf7e5ddce5f6c73866c5e5e63523acbba5282d253273cb5ea789590a5b7db7f96077459edc8b43b865b5176c3c2d6db916cc0abb6e66e59dbfe561c5951ff852dcafb96b0abb7edf6fbfc50bc4a6b7db7f958774586dc8b33b865a5176c3c2cedb9168c0a5b6e66e595bfe531c57d1ffb95772ce14b6fdbedf78b62edf79e5321692b13c4b0a740cf6ffe1570afb7edf6fbfbd8a6f6fb6fef3172ecb176fde85cbe510a537ab6dcfb11594d30a5deb4d2f5397658b0a5dbbc5865a4b34d (branch 65 0xb7345a185b3bb00e6c03a5bcb732fd69bc8b99859c2dadff2e28ffc2c84de1670b685bdbf6fb7df4d0a3969adbe1669972f3c336ff96f47fe16626eeee00ef42dadfb7dbefce83072d10b4d36dccdbfe5bd1ff85b5bf6fb7de8b7a4b848b48a5ca16a5b985d7e3977644cd4b9dfde0a6b0bafc7c4ebd4c3d55e31aa5b67a61e5de5005e53a1002f5c2fbd533d514eff4d8bc7f2ff0b8c81d3025e5f38f1a6b99784da77e3e3a97ab52ffe4e42fff85dc2f217b0be85fc26edfb7dbefa60a009cf65e4b336ff97b47fe1370bb85e5bf6fb7df92932fbb32f3fa68436f17891f9d2f65f1e5e7066dff2fa8ffc2ee1790bdb7edf6fbf3a0ca95f9e7ef17885c5645669afd4bd97fc5685e5bf6fb7dfe3017fb7edf6fbea51b980a6bfdbf6fb7df9fbcef80aee59bdc8bab5c14665db7334263db23c8bef5de8a4e3f52345eef77017d4adbbdb23974d7bf2e833d17d0177fbd03b97e0a02023f29a304e23a2b3db23fe5d51b9b83e75463ec88fa009cddbfba177d3b22034d4eee34f6e35ef487685a7707df900235cbd31dc05cbdaded91df8e4184f8c85df556cf4c585ee5f4c42203ea949d0bccbf2715b6e2b5f280d3a13f7980a2f6ae54e03b9797cd0fc6eb20f72fc9e7b7de1ddabc6077c0ebb30bb7bf76aefd52eb3cefbc14de59bc2dbbb80bd65b7df97419e32177ae5f4c45f0ffd69ea61269a73cb5dcbeb2db9e61dd 0xabacb6fd4c4ca3fd34f8dbbb11cc5d15a175158618c43ead72ff78b4f8cb7759a98952eaa62efa60a00c0194fb942ea2b19def50becc5bfa47de18816defa4c54231c6523f3dd0ba8ad97966f1ec5f1b77bde3201192034d384cf670ba192b971bfc50bbe9b1173ea838b785d456b96fbf2f4c3f31666dcb9de2ed62c3037e5e67e9390a3f42ecde5ef5de3e05390bbf2fde772e328080e5e110af85d456861feffe3b2f28b96b772b98bb7dbd30501cbcc2175fefce995ea13cfde5ef585d6ff766370302ed5fbdd7bdee9df0bab975bdcd23f7baa994d08b6cbcc2175158dcb7e7418f35d8aee5efce832a61bd05018579b96fcfc5f5a33b833e08ba0101cbcc215f0ba861edf7d342c2eb7f5e585d6f7703d6ab4d88c185d6fced32a5b0b6611a92d6175bf3f0f97a60b98b206df3ed99797e797ae5e610b385dccdcbe988472f04857c2ea187b7109cafc8eb7e5f677bc3d3b8c613e79e92c38de2d03a4bccbfb7c2f7d4b337d60b4f7de61e61e4c60a69a98b4d35315ee62635cb170b2ef738657aa629865c2368fbc3c2361670c5b6e4665b73308d8655bfe65c2ee18b47fe11b0bb859c316e65c32adfb7dbef4477496800bc7775677756cbfb6026fbc18c9a69b1b1a69b1a69b1e265c2ce18b6fb6ff330e27d816677466edd19cc996199ed343d1a384dc4de8bb6c9a019a2b533ff8656df6f0ceb6e4679c473032a)) (branch 67 0xdb995a995bee66dbfe675098719947fd6a59d4c5a9955342a66ef859c316e65dcce866dbf6fb7df527ecb9e63657bd899772cadf6dfd4b2f83f12cfc9992f3e70ee5f8d37f86542ca1976fdbedf7e35ea34d192bc5ce833c0dd944ecfedfb7dbefef622cfc6ff81ef623c65a17ae5db7fedfb7dbeff180bfdbf6fb7dee602b1ff6fdbedf7f782f09bc2dbaefeb80bc397d316dbe5f93db8a66657fb7f4e9a7ce5e7cd3acb6e1f6fbe98280337fb7edf6fbdca17fb7edf6fbcfa119dc0cf78d0c7dffc33a19f6fdbedf7d4c5cf3bef05e1a693785b7f342d34ef5deb97d315ef194bdebb7ee67e57f7bcdd397844316197fbfedf6f4c170bf3c9ba72f30f797b7de7d18e402bd342799ba72f30865edf7e74187c15ffaca18bbf2f4c5cbcbfad0ae7e5e610cacbe98ae602bd80bc0c0a967d3776c46169e9a5eef1b77e4cbb1d63ef85a69a6a6543176fc4c650065bfe669e5ff2faf9bee9332ef5c2057e0fb0100683f345d8faea9a163c9dec1a34d2fe2f7bee9f4e9a47d9014d2c222f53a00a69ef26a7a91c6b72c0c2c6a690469fa93fea9a9a6661950cf868434e1a56ff99747fe1970cf868434e1a50cab7edf6fbd197d2660e6870b490a19e639f710068a34ea65991f9ff1ed7cd87e0fb2f4d22f3f357c7612dad78a69a4225fbfb3f2f3ca997527ccad4d0a92dbe1a1096b7fcd6a1328ffad4cbabdd496a9abbe1971 (branch 68 0xee12d0d5b7edf6fbfdf54cac2286c160a034d3b7dfe64b4e81fdbf6fb7dfdee5a740a77c9debcbbf320c99798ba939477e61c8bdc385475b8f7ca6115ca5ca8336ffbf28ffc22b0ac004b08a4d98561ba3ddbf6fb7dfee1657f3727e537dca8336ff91747ff0ac8b422adfb7dbef0b56445dca8336ff92f47fe12d6fdbedf7f725e32fe16f0775eee5682f0dca83785b75dfd6e5e1cbba4557fb257cbf8972a36f6571db00bea9f46627c1ad56f46ba73e0fe4d807700cc35adff35e8ffc35e1ad6fdbedf7e5cf9d4d7ca035c8e9d348bc713e3e5e5f2c1250efa60b8661e45ef7233bfcd0bbfd5092784528b588fb042f05f527f7f9828bc3e5efa91d851a0cf542f0d34e26a1fdebbfbf2809b93bf979e889adcbc86b7e3d5ffa8e5cf8ec14045e86b6fcbd330aa4183948c5ea55a61adbfaef928b730b7d4d6cf2f0cc35f466f7fb7d26c28d9b26ffc372440afd3cbf9e03d3e9db7e980d4cc00490fcfefeec4d99ba936939e5be4db01cdc9d63efbbe777bea6631337df74edfeb82d93a986e7d533336cde8ddc6ae778ea4de9c6cdf453b8c71381cef5d978ddcc9b9a76dcb862e2de8cadffaef1854e775e770bc677ce186cc37ff86c42461b30cc86f437e1c16fdbedf7a24ba4d901bfbdddfce9d5d8bbbab3bbab5b71cdfcf7e1169df3cc72fe7faf2e7dc7d119805d383436801b7fd270a6c6df6dfc778a7c53e303 0xcc1e38acbd8f9bf2ea03d758faef5d0dba917e0dc4faefea6c7838d3ebbfa9b039c9fd1cba9f7fae6bfe254a4cc3621c16ff9b342651ff5a9b5536ea7154e3a9b1be1b50db871438e1b16fdbedf7fb3677982d26da72f17336ff9b947fe1b50dbb7edf6fbd6936d36266dff37284ca3feb536aa6def86d436edfb7dbefef25cbc5f2ecedea977e5e2f52473106ccbcc6a62bbcaf22e7f7bb3d0deea6ff3f49b6f33312dff45a3ff0da9896fdbedf7fb450f105336ff9b747fe1b56fdbedf7d71173d33cf6266d99f6c557b9fe9bfd77945cafcdbb7e13e79e937381c37283a7d3c33928f4fa7536f0c3ec6928539e5a3eb1e0cf2e33bf7d638f0c45e386d729870729730ccc382141870270b7fcc585051ff86d618e00942830da4d98639ca1896fdbedf7fb822869315215866dff36e84ca3feb5312a6d6f862436adfb7dbefa93214b1e10627cdf8e6ddf2778fd1c3b0e06e8673cbadff38684ca3feb536aa706f86d4382dfb7dbefee6db96fe9a47dff06e9c65df9e996570ae470f0d271a7ae2dcc3fe1c5863c6adfb7dbef46470ff6fdbedf7e7c57be3238e9a72ed107dfe13fdeadd4e4047370d273a5cfa9cce535399ca42dc070aa966fa6ec2e0045c2db1c190501a69f17e5fc4b9870e30b3cb85ee3816177ea619f6cb2bd9778ab05015e1a4b94e796e7899a39ee65f53313fc2e21cd0cbb7edf6fbd72f31fedfb7))) (branch 72 (branch 70 0xdbef76851cb9d85c374fedfb7dbef45cff6fdbedf7e7ef1739f3b99885e9d34e5f2837ab7539f2fafa6963e9db7194db730e8a131ecb192c4c366f774de45f7e3a6a34d186378be6c5df97ada7aeff26382d34f19aefa91d85b20c0a0bc2f65db77b2f2f2cde8e9e3a2f6ddecb192cbcb37d49fa98de8ea42c3658f7f736b2bfd4d8011f97f5346c9c47439be75bff8e535cbca2e73edf6f4c1709b3ce5e61fefc9c997dd99797d3463978b9d0679b10fef760beba1cdfefcbd32a71e14c83172f303728756fa9cd9e5eae7b1c3a72fa60c79e5f5f9f6ef5d49389cf2d453d49b86365e090e6dbaf0d8bdb1c6beb8af54aee0675f99cf97ee9380a02f67439bdd1854a0cf305011f2f2f2c87367a6617a832a4dd4d9cf2bb3938aff6ff3d4f75fa6597d5d618b0c2e9f0c31618420aa7fa740b7bbf979ef8a422fbf1dcdc5dbd49fb9b9861160731fd7373c52e64e1845cdbef465749bb6467db7c797170c586104fafe29e9d4dca93ffc372e62c79b7edf6fbfdf7982c317fb7edf6fbd618bfdbf6fb7dfde4b0c5fcfa977d34b9d53272f31a985e5f597afe5f577e6870392e4ef4e18a113dea5a61b6b407fbe27f0e3b98b09db7edf6fbfdc1618bfdbf6fb7df4e40fb0b9e98796a19d0677a02ea97ddcdc05e9c314de29bc23e4b0c5729de11c995f9cf6f3e8e0745d4aa6e4316185873729873f29fc39a1cf7316e6161cc (branch 71 0x9b30e74d96fdbedf7d4bacf4cef04d3e186165fc837854dd860008b9c0dcb2fdf96184226e9372dbd34616be2e7418a22f659ba708ebbedf7f5a161990a95b984aa30aafd3b6f9798f0c3146785fc76fa93fd782fa93e7e775edbfcb65e9b1f0808bdc3c0c11e0023f1c68bf8ff530266ccd862c30a1367983ccdcaea132a628cef32df97860bfee9f37d48ea98415233b1321786120adf52eb0b08c54c0de8afe92c6c8bb625e0cf14cddebe66c30a136ff8946acbcb37fb65ef30599b09bcbc2f79f25cbc2f7c314782f4e18b4d3bc592f4f7c26de828b299b4d39785efcba0ca95cef2f4f87d70f41c4f430a1374df72677fb81f2584deff38597a63d0c32106227fa76454ccd84defcbd33d43cf0f465d06792a9cb31213b726779f8c89e86ddc99de16acb0b4de2edb2ef190586ec2f69bee4ce74b952a7c935946155dfea9552a666c26cff3372eb7fb81f2584defc7708dd666d380e76fcbd30f8615a8332f4c7b4a5b975bc7df5a932ee5d6f0ae5e9c2ce1c772eb7af0efab765f15171b09df4f2fb2bcefca31f1f86a5861add9ccd86163bf29735b7fb7c065e9889edf52b9d822a867faa0e28618509bb9adbd144057dfee55286a4cfa269cb1e77e5f1cb2b9f727d74e14d735b7a28b8778bab229e1b1becaeb15e154615d89997dca5b997bc8a657fb785c0384d9e46de13f33618b0c284dc2d7f73972f0bb963 0x734ee635cc0dbedfdf2c27e137bd613f4d26fb7ac27e185bf2f31a96a8b184fc30a16a8b2a6f17d92d77f92d3280c27c6de13f0c584dc2d5ca72f9a55305ffffa9630b1dbeff705deb8621e69c073b7d4a80a4b09f84dd3a3edf78b761560462c27e1366fb7e7a665e987952185ca0cf72456427f7d4c57b2916509f862eff7a522d613fbf2f4cce831eab17008cf7949bb09f99bbecaef6948ba860c28fded50b050184f8dbc27f7d4a8ce833ac02e7a8cba0c0ae59021c62fedf3e2a2e32c81b7cea6d42e57fb78dbc27e66c3085ff14d4c2dbefa98797a60b0c2710665e98f7280c27c6de13f0c5feeddbfdc177bb05eb21b7862ffbf0b0ef1618b9e99d619d061fcb85af3436f09f99b0c586142d76fbfdbbc3cc976fbfadcbbea6b3b05eb21b7862c30b6fbf3d32a5985044ec27e18509b85aefa96c2cb087419e6e444427e185bfde3229213f336185bf3d32cae2dcb0bc8e5b7cf85d95ecba2a614915e1550adcb972cd6c2bfdbf09b3ce1847902b8dbc23a13f33618b0c285aedd46de11d0c586142d6a52a295fec8a299b0b551b7847431616bb70b95fedf8611e40ae36f08e84fc3161850b5dbd4b7cf4c14a30c8083146de11d9d067a82bfdbc0ae36f08e423528b3a0c3f95fede0571b78474cd862c2d546de16aec17bc86df3d330a4ef33d33bc33a0c17970b5e686de11d09f862c30a16bb7a9b21415fede36)) (branch 74 (branch 73 0xf09f86142d546de16b52fb3d333d32cbd6d550e00e0a603f95a31358de67653451a294cad4a2df0a2a3fcabe426723ff422c28a15547dbedf78f777929afe7b372f128ffa11614547dbedf7e7cddeb97fa3edf6fbf3afc5fe845de294796c47b36fbf3e67de4bfe5c19defcb13626428bf38a47a4b1377f5b8f962e75f97db32f93f966f0ebe19d45a5bb59fe26c5ca3edf6fbf3ed8f497fa3edf6fbd7fa117787ef15c45718f5b9d6a796775b1b10dbb67ff1728fb7dbefb3d77d3407ef2f2dde55b18991371160f4d1fdb73fb0875597bdeef44ab88b07a68fc8885c45838b15df521de223f2e2d4f9874c2ad92879fc4583d347fe7977e5f1c1ede5c5e9f2f17e5c5fe5c67efca2f7eec977f2a246f9d94cc99e687f3d8f1d8e74697f9789f7e5f5dfbb25de14977e6ad30f1de55b250e3c4583bdde6386d251e566cc09d94dcd5f36cff3cb087fe8fb7dbefce8d3bc97f3ea5df7fdf9661f5efcec30a4bbf9506100cae3243b330ab140df6f7b9628421f79fd851f5e14962844cdf7bf28ec23ab7cc18686ad62b97cd7840fda96733dc32f18e2db01f5dfe5d4944d8b547dbedf7f4c12499bb394e7aff47dbedf7aaf1d36ffb7dbef5e3dbe5e994a5ab8d5f1170ce42bef38c6751f6dfe6236b89b47dbedf78f96917c33b18dba3edbf89b16a8fb7dbefc54a6776775c459e33a3e14aeb5c7988ab38f137897a4b97a07 0xf47dbedf7b9758e170bf3bdcb88b18b1501e3f5c622efae558ae5f35cbd02627f422d1f7d72ac22d9eb97cd4469b3dc38c04ed51fc3edf7fbe5c57d17fa3edf6fbf26a59aeadff7e51ff1172a43c3f877347debbfa6092ecdd9bb9eb67fbffe8fb703ff6fbecfef35a59ca0eb97eb5f115cb3fa3edf6fbdecb5fe8fb7dbefcf4ce4bf7f5cbf5b88a6cdbf5bd576ecb987ef94bc3ef3bc6fc1dd9b5cbf5a17f1d1c3d9ee525b3cef4fd86afeaa2207979aa33b7cd59887fe5f19df853a0cf7cb4d98afa2cc4de3c969b37aefcbe337ba80cd5dfc5b7facc433bfdf2cc4debbfedd5988677e6aa0cf525dffd3ea23135cd0f7bcdf35de7cd7de871377d57ac37cab97cd4df089be9ab3122a622c1fdf2e2be8b356626f5df97cd6aa87f6139b67f4dde3791b2c9df3ed97bdef7fc655e4cc29ab16b1160fef966aefaad7f4d5e375abf26daf8ea6c8b988b07aae5357e3ecaaefbf1e655c4583fbe5de1cab97eb4066acc4c4583fbe5989bf2fd6aef2ae5fadc4583e5c08ce4bd2e0529be58a8e582feff0e8bad7ebee1bdefc4aeccf65cafbc17dc2845df4f9572fd6815e6545fbf3e65502bc4abfcefb3952e13f5bcf75007069422635c2d739b13a671bf65d4562560b47a2ff0be4ff276db932f93e1b47917e44c0de8fdf38f182c50a2f44c31a272551f6dfbf65e2560a70a8e71428fb7dbef678616aeb2dae6d87f12a8fb) (branch 75 0x7dbef7a6bfd1f6fb7dfdfd7114d8edebbececb57f0fb7deed67caa2b92fdfd7115153b7aef268abfc1512b1160eed7d65975267fe163d7f257e4af9cf8c782a1acf0ef4d76fbfbfae22c53c6dd3b7aef63c4a86b3ecfe4bf7f5c4574fe36e9dbd778a16a5dec78a10dc158294ffc2d3afe4aec42f8d5fb2cd403445ef71b0f43af4be62fad66a94610312a39d1f6dfc4a8a11ce3c42028fb7dbefc269063bcbd597969b39327c7d1f7a68f87a205edeb634e28bdbfd5cbc9db7f7e57f89588b14501df54acf2f66fc74fa8065baf969840d1f6dfc4a8f1080a3edf6fbf2fb61ae68a0ce2a4a02a6b84f203a6d33bf17394765fabffbdb7dfea6bef712dfc65501a71668e22c1d32f7d74792f8b5ca5334a58e6b977aefb3b6d8d70b5ce6c7c71a80d38b9326be3bc6f088ff5c1dbefacce9a80d88ffb7de0881fd4076fbd9eb9e29b7de5502bbb6edd779ffd66a05750f44cdbb1d3407b12f5a976f9cf9e3460f6366ebfbdc1ec5df0f4d19cf9e346af563c3350633f3053e9504f8b29c5c459e6dcffc2adeff59aaede96ea83abf7a639ad4fe39bbadd1f6fb7dfee78d6c97bfa763fe229b07d6b25397ef941f1af8defcb9327788b956dd0defa6ec566ab9df675b958d6c69c5e3b1f1be339fbc99b767d5718b5ff57f358b56345e2d1ff85ba79a8aa1177e6420c5b18b5bddecbed8af76153b63b25cb4cf7d66337e292b9 0x7866f0dd9fabf80c5aa1177e2834c7bbd4977d455723ed1f77abff8d83a1177f8d5d77f8dcdd6845dffd3ebef438b9422efcbed87cd62e6fc6bf2577fad3297a77764962e3fef3f7525def76132b509bac5f2b85ae7226e0ccb13afe38e9945f15984e2d3096cdf45a8ad88b07dbd6674d6c6c62d622c1c7f501137c45838bea03ee19753626ecdd9ee903d4198f422d622c1cf9ac5ac4583f123d7dc28bcc8c45838692b8add889b8333933160a8b588b07db8dbfbf5137c4583e750b515ee7859325a91dc977a6b05622d5fddea26f0562bc1f3a0ccb84d967a89b8332c76f5c8e4bd3ea0cc02be13707db9f35c26e0e2cd4198057dbe77d8c74d1fd8fa82838315b7db7fd41c18adbd77f8d1bfb1b6f4d01ffb298f97f1a37e1df2fef970a5d162d64c97efc18965e931ad3664c97ef67e7418bbeaacef31afbd8ba71779f2635dff0d51373505e2845dfee78e8c9792bbdcc6a26f6275cdf6f66e1e9f502bb926292bbf3ed97bdfa9a8240456cb9718bd570b5ce419905456dbb3c3ae2b7630546bdbf25e9caefeb8d7d8c6bcf2fcfde59eafef85aedf92f4d4557f82a2b6dd3b1ff6e7fe17387e7e1f92e2e527cedf38079ca40ccd9e6088420ebc39331d009dec8f1a49367b8548ea716b9bfccd84951f6fb7de9380af932ea611f47db7f422c23a8fb7dbef7797deb0611f47db7f08ea3edf6fbfcf7523f2d1733b6a1))))) (branch 89 (branch 82 (branch 79 (branch 77 0x177e5e67e89372efefcb44c8476229b36e898df523b3cbd612597e4d5ff8e11db70c8f5e3e3b049f9c5fe84584951f6fb7dfe7b0a0559d7977cca67872abff1e22c1fdfa80ef449b96eff73c9cc9487d71160fc95f92b97cc97deea98af07cfb60826bf5e37ccae3e3a710ceda845dfef969b29b37bd2502bd366f57ccadfe7b266d97bfa92f1e5a67bfc5cbbdcbb26492b95fa26c058df32bdc3c437fb2772efcb8079e79784077def3283af1d17df8d9a08876a89b8394009f63e3cc1613099fe84584f516a3edf6fbeb953299e193ebc73071f96c6fc6dd04b67a89b8395b7c11a0d49ee4bf9e5072b7f592880951370660395306133b767aedf95dd0c5ade7b90f05710ba64afdff5e02f88beebb04461c2ba3d93ebabf185047e843d1f6dfc7e843c27a13f47dbedf7e73e78ca57c22fdd761ffec885984661bfa4d1f6dfc7e843c22e8fb7dbefafce997bd4be3737c45b278dc1bf1e8500ff1f07d7e3f5d3c3fc3dc33f5f8fd743088a3edbfa1163f5195087a3edf6fbe995882f6cdd7c6558824558824b33766f4c8aaff88b07eb21ebcbb9c77d5ff78f5aef2f17e155fe8e0e531d9fe2bc4583ede9a3fb15b22bbc68dfd8f9e507285fdf9a3b675905ca03b7df329c963fed9d64ac767d08a3dd963e6150bf3a655b3c1cac4583edd77aef5cb9701f8897417caa020e56dc2e5deb97d7ec412b19bae5d19b371fcaa (branch 78 0xc788b07dbf9e5dfd64ac7422ab935cbdd29abf5072a8cadf995a0f9f4a54656ff395fe68a77ccad071cd9fa52b3d70e44b7665be38cfaa29fdf1c84dc1980901b7e562c30ab79ef8735660c154a110750088fefef88a0b6f1563a675efe61e36c2e6ad1f6fb7df62afef88bfd1f6fb7de0f66cac609c00f6795689988a6cdbf593d5d13172e5c57fdbe73e07488023e082db9946aff1b61746551f6fb7df963e318263a564f2eaf3eaff47c72ba02db93354fe8fb7dbeff1941d5f0d005b7dd7fbe4ca3edf6fbec55f0d0fe8fb7dbef07b3d6bfbd41d5f2602dbeebc45c0aae362af933c6f313366304e20b283792fbaf7b1fde61d4cbe6546d048033a4071d08bbd3d0cbe6546d04803519d422ef8dac609cb598cdd9bd3eb1b7de8786a60dbeae797db1f3283a7f815c12038df266fcca418cdf19d06077795f32a36e4cca77e5f6cf3dea5977d9e72977ae656d8cdfcf075e10480de9d1bd9b85941d7877a2037874446f7bb1df6cb35f0b8db9c09b83301ca05b639169a03b183d9eb9cf98d69cf8c3a8744589b833016d8e4a26f99483330539a89b83302e5c6d45026e0e5472cfb6289bae36f611cb948c84dd6f3dd326245a98248b67a89bc6d051039d7888c6a26f1b414435c459e53eb88b5713707b3611054ab940f67d9eb1b77e656d8cf7bacf5137df111c9664728cf3fb1bb6ce54985ad6f1522b42663952cd2 0xfd40b2a654202116676d422ef503dca995080dec6a07b95080845fbaf78370667182f2cdd9bfda63d4beebdee6d52c22fdd7be1167d5f6aa81654ca840422f7d8aeff5ec6b08bdf8fa89fed7f394b080845efc7fef2f7fb6d3bc0b2a654203328d5bd8d3ce10199509de0df8c1287c657eb080845d08bbd6101bf8c12999bb377b5a5de7eb5fac2037d8aefe5634296b79ef8117a2e46c8f73122652824b2f32a22422c1c8ce7c597995110a2d4b2f32a117645fe35a7355e5458af3c7482268c77980fa427a1495360db7731f22174f910b2149f2f27e2dfa2f442e0ec1b0ba626159910ba5da36172217081f8407b0867510b83d46c20a190bc6e9f22e672fe76c2dbb2aec717015cb7db7b617db07423afe9ba597e9f616dc9f15573a11d73ba7d71887e51e8bb5fc27882023ddbedba7e1ad1ccc74b274de897abe87a2fb734fea3fef9cd63edbed85f7f3074c74e92d8477e24d1cf347a2135f426171c5e057aeef099b7db7b6126fd5aed6babcec20dd872e47fa2f4420f1b016cbabdc968d76ded84663a02e977bbbedd7adfb0b616df7cec5b0afdbb7847ff2b7c7fe5de1587601d7e5f2f93fc3d9da9cf317aff59de1eb716ef9c32f1fb8e2e46cb7db7b6127c55736106faa2f4420f17236479b6f6c23317235dddedfb0b616df7d94275ba0bcbe4ff67607b85399c76fb6f6c22769dc37c517a21078ef6ded8466)) (branch 80 0x35ddb2dfb0b616df7e423e77a17dc3616dfae62ec25cf8e5bfdc33ed5b7df6f3dd997976c2f5275db2f21671c885ea407e17596c2d85b7df99baabc9c85b612f5cbd85b7dfdf0172127bd85ef23abe015fddcbb6e67616c2dfedf4877017d4adbbdb23b0b7fa7e405dfde0aff6c235b61477d85b7f7478a16d85bf2f4c77017defd37db0b616fc84832aef9e98b1ef612bff2f2172797e4f616dc57c65b17ff1dc9ff7d9cfaee5e429a76df5a43ddb2d85b7dea3f87e0ed775f1e9d85b7df90a7756bcf3bef057ff7d90b93d85b7f6fc43b80b909486df7e42419d70173e38aa3ff5a7217279f93dbeff6fe0cf4a760bd480cbcbc850ccbc3235c773e9ed9790a7f97bdec2de897b04d3fe5e691df6fbf2f33f44e217214d32f3499b90b50df4e02e5f2cd85bf21007997ef3616dfbf2f2f93f1ae3bc7fd85b776afef7f51cbd336176d98cedeeaff90a5f9797e797accd84dec25e5f27f3c1235ec2dbeff69db39f5ea07eaae78876ece6677bc4339984375783b3a49cb6fc0a013fc7727ec467af9e6250e428cdb7ed4d3b174ec5f628a053a41fa43c51e77fdeec5e37a8bdee5de378fb39dbbc8de767ed832921401e1410a3b6f6c2331ae13f0a2b7ec2d85b7df846d26aaf65fcbb016c11c79409ed4fb28433d283c27edbdb08cc2361416fd85b0b6fbfc50bca47611aac7d941b09f4221edbdb08cc2344f84ffbaadfb0 (branch 81 0xb616df78a47216c6deeeec3db40dbef5d85b7dea27edf789fde85cbe51efa11bb0b6f97e7d7612e7c72debb7df6f3c8ecaf7f4f869fec5027bdf6df8edbfaafce5f8d35dcbc85ec722fb0b6fbf214ffb50af143adbe1409a72f38336fd85b0b6fbf3a0c78a142f0b1db7d85b7df90bbcee5182f0ec2dbfba1149bd7610c82f0e42e4edbe5f93dbaf4ec9ef21532a5167a627e58f5a76f90b2f5de1947d642fedf2f34b91bee19e94be2aa71b616df7f7e5b1bdf2f08846c28b616dfb416c72f30df9090676a172f308516fce833214bf2f2f5cbcc2141b09142b9782678242376fbfdf673ef8853433f399bc43b767337823829a0d1468a5e0535caff3b63ebfa4a77e54015fdc4ffe05489fe7bc70cff3de398fc77bd80a94b6ded84237287bd1978f2f928bf8a721581d29a11fd5294cc29e1510a1b7ec2d85b7de8a2e929ac6f0bb556c2c85ebf92a353ecff1de3ac5f3e14bb4e14f490f0a5c2953c5b7b61195a94f43eef85385478aa9c6b7ec2d85b7df55cb2e2bfb2f4edefe05719eefdc9f0bf39ab6fbf214ef16f55ed463df939d060c82f0e7e4d7a764f3bfb43ad1e2aa719d87b875e4dc194e425bbcbf785cbcbe5a2397866c2de9f4fe16170e5e69b7dfb7185065e5e428267826c24533fe13301c852ccf2cdeb90a57bfd935b39f70a7a4ba546f10ce66a68f10a683fbc43399a9a02ff107fe58654afafe1e9f 0x6fcfca3fdde80ae05098c28555fc776a47d90f5de9f79422abe428c555f8f2146eaf43fd573d765f00d8433096a54ec2dbef455762ad5d3c85e7f4dff978af51bc2f14f6a7d767ca422b3f8a73a61a955e29e3330aab7ec2d85b7dfecabd90a99986365942b2bbc880abd69d85b7dfe285d85b7df90bbccbc4f2e7cef429cafb0ba95b97a6fe057a955da9631f6efd76c2b6e325bf616fc8533c65d54282f6a6dbbd97b0b7e1d0d26aafe9cc85ed4efc85de77e5535b6142b3616dfb417fb616f0a85df9797ae5fccb616c2df52b33cbd632ec24e657fa95590a0997826c2dbd9cae5e0585e10142ebe6f4fe5de13dd97c3b2178fc227f5fef119eb0a7854082c6b9b6fed2a721dfc853dcbf7017e428a555eef4333b0a82c2d4afa961b7dbef49dd5f7fa76fb61642f2f216f7d25859155cb7f02bd9145785cbe4ff8eb1854782ad217d55df2f4ef29d3bf023e7616af41fc539d30d5e93eea556fd85b7dfecabd90a981431ed06555f3a0cef258546c2dbf5ca553ff6f52a3cbf329e596e13cb3cfe116881eee5f27f0b1e530b2e530b3d87616df7f882f085476bfdf6c2dbefcf4cb285d608b285876bfdf6ff12459d346fdbfbd97f1b8ff6bfaf42c2ca1595ecbf7e5374beee47374e42846c2dbe4297a2d38444dd3b7de141785ecbc8530dbefc854caabd95f0a3419d68503fe160aaffcbc852ba9550a8c8504cf04dbe))) (branch 85 (branch 83 0xff7d9cfbd78ff77b2eb0f39a2af5e1f61dbb399be5222adfc0ae0509efa94436f0a285442b4ff19d8f70bde676165e1997346c2de9f836f0a2856f8a4cdcaba6fedb2fb7dfefb21531e822b39636f0addbefcba0cc6e1b3cbbf2f2e15bdafd85bfc41615bb0b79f25df97a60572c2670cf689b0b7ac2677e5f151f56584fefcbe2f0ad5856ec21c9acbca58e429a8dbe161ca6df7d258828dbc2b76fbdd96164d31167ef62c6de15bb7dfef62d16b0adc85e26f856d95fd16c0a36f30f211837aefa685987bc7b177e5cf9b0b6e45ba8d851721450a8856c28f616dfdf642a622e22e6df7bd058546df7e5d067a92c2a37f9a9779f051b0a2e42a215bbf2120ccba0cce83177d4a3f3ca36142b6147b0b7e7a665e9990a99d619090665d062c28a15bb0b7c2882e51b0a2e42a3616df7d5fc792c5cdbefcba0ccbd33215316141b7b285657b2eb1ae61c2d7612441b086f8af1721450a8d85b7dfc1d827d3fe79f7c91e380be5f59f1ccfe5850b1f1c142c467f2ec72fac81dec7cf63bd2697c70a81ee846b3fc772c0bf820372ec6923bb3c0be5f5902bf828772fcf53eabbc0be5f590a83e1cb02f63e786147dbf1c05fc70173e9f50f1c2e377e5a7ec16de3822e51e380bf786171b5616bb5429e3d6deb8b5b7403c57ac29d8cd56c2374cebfb878d14ccc5cbc9a8fb0b616df78bcafbb8ca75f2e56dbefcbe33d7969ec2 (branch 84 0xb1ad9d7cb95b7a46b1cb95b7edf2e56661609db0d7f5e102bef3eb502bedf7edc5efd72e56df972b58f8eed5f0f0e141a2d9c298d4fcae99d08ebfb867bae5e283fd3667f536fbd984eb63ad99f18cebedf7e42ba779a9d7b36b6275c0b8fe576955c81fdef35ebcf7555f2f4cc4ddb2f7efcc6bc275f21423615e12f5fc8558d85d7b214bd8d08e42986c2df972b31677ebc2fe75cd609f7082734617bf155067be53af4d98e8f1609dbef7a4a75f6fbf2e8316c77edffc2171ccbc1f6fff6f5028504efc85b61f358277edd8b58ab626f8df413137617be5cc3d1609def4977aefaa6def7e1cab04ec2f7cbbfb55fbe5e9dd6bfc9da0bd32aec2f7cbbd0fec2de5e4afc972a815e09d857efa8de86745cac29c43603af6fb33e2ebff1d17eda276b29dafc8518d85b7df84c20cf7ca050b0b6d14cd1f616c2dbefc31ddede1756ee5a2f9a3976c2df90a679799fab977a7ad10a2e6c2dbef19cb62ffc7b0b6f574cf2b648e0fc942efcbb0b6fda585ba41eb72ec219cafbb0d1ebf6f9e981fb7abe68f9d0f87af6c2dbefcfb6330b216d990b94ede3395f347de8790aa9e6455b1e3d841d375db77e42699ee7859b25ced3392bd31ed5fdea21f6bdbf97c7c7dafcd185ec2df5b324d075b33b8c8ffc7bd5fec6c577d31e1cbe82b4d8c6bbc411fe7b2fb62b24e5eebc38d725c8460de44c88ab626103637c0db3ddcdf474d 0x85b7ad99fe7d7841b7b8457d85470eb66771928bc57d85c942513081b474d85b750284057dbfbe5130b0b6d177e7a61f2115a784c2a6cdecfc848d33a0caba79e110ebc3bf9285ee7859b2437cbee3e37ca4bc2bf115a3f6b38e3a6c267aec2c85034f506cb8506d715f616dcd137d04ec2927960ebdbf872d8ebff6b3dc3616df7de15efdb197616df7f52972beee339d703cbe68e5db0b7fab977ac293616df7abeec33ec2dbaf0f23e3631f0a1cb7cd13a12efed607f15b1fb86147a2d3b5ec7efbaf6734673eec2dbeffbb569e7fcc3f7c4dfdc3c686c790a83ef1734617b0b7e3ca0cf4521289bb1d1a3bfb6816781e5b616dc8a55ede261029b631b3616dfdf2edf7d5b3cf2f6f8d9bc2a82e96c85b65ef7fd64b47851ec25ce7cb36a26109e0d814dd85b7c654195293cf289fb0b7829b7857fbfcf70be8f89b3419ef96f1c05e8e1778e16baa6f439a1421bb578144c2f86600bd866016d6943b0b6fbd7616df7f528b2beee3381e5c0f2f663733bfd5cbbd6143b0b7d9ca25e0527b295cfe0790b212da5b4a4b4a30f442dbefc85de55b2f0affbf2ae42846c2f7de23f76af0293d94aeb1137b4a4b4a3cd185efbdfd4977edd44c2c85e44286366c2dfe3b86976f67f463ecf2d67e30e83c94219cbd7f7d16b3cab66771944c25df785c95f928563e7b87c77fd0e28b72c1d7840afb0b7aefb119fd0dc8f2ac1977)) (branch 87 (branch 86 0xf8ea7fa1f52cf8b7b7e8c27e7b361d7840a1017d857857bf250b7d9b4fe13080a12f250b7f02831acaafa3f828b76addee8d596bc641b7dd8777780f7d16f1d4c7b47a3dabe888f92901dea62cf7797c707a942726f41450a8ac29e2bc2683feafe26e0a6824d18d811adb2f44aabec2de9b00935bfdf28142137049a11d85b7df90a998e43679e50537b62ef5de1652824d6f4f3049adebb7f94aa644df217980934677e42ef36ecdffc75d07b7fca857cd10536c937616fcb20cdbd4a4c85b60654d9b513084f06c0935b0915a261036d84172898427836d85bfbc8126944c2dfcb513081b6f07e6add1984f7d9b513c126977e42ba5e159bc7dd0782b0570f94ca6d17f3c3d74fb3c0e854ff9ee5f8eb24d7d1cef60b4f3dcb0a2173dd974936637e82da15b5853c1309af8559cb857d95a353f818b89bc28441735b336cbd137d4a145d3ecad1ab0de01604df0bb02d867025c59135bd8c12c59be68c60752d8586d996559ef17c6c48cebdd15d908c1bf6f672c4abc2c09a130a14209421fdf289850a1a6cdf850d32a242e58508250efad96f0916426142841287616f6613376797928430b9fdeba897c4dc28eb962f62d49ab7f0e167b4be5b136b1f0ae82921555852d1ea1350a185ba898427c26b7f8ea7f97c3c3cbe11760783ec5d25eda2c2d719e5f41575852d13614366d5832c26b6eac196f08184f7f439a15 0x72d1372e833168f9d0db8f72c0adc287c770e365c7a31bab0a11d0a15130ba3099969a26a0969645ab374a52f1361420509f583bf6fd0250b6ac29e2ac2621350b0e0d6f1d97d669fb1b31b8570fa4fad81eb9b625b7d98dd98477c2cf19e56e78eb1b31bb308bd7ac7cf5bfa1db30eb0a78e909a854413c111f56ba3beaaafa897d4b87d7558134c06be90eb157eef10f53a101dc0e858695c71f2e26b574c1171c8571eef5d4f39460803307c2cf7f11ecfdc6e803b9c23041d4df7491f40819e23bdbe9266d11c790aa4742e11b7c85a570e42d28457b626f184d61103b81d0978721693bcd953b846c22b24c32dc6b1ba13009300b75bed85688e25646eb26ea3d10a811c71ba13009300b742aedf6ded856880c99a2f4420f1b816e84c5b7b61688d85b7df214bb8efcafc991fde88e5677a34ee3184c584d613184c7216fb615a23896347a2150238e13184c7190b0b7db7b615a2032668bd1083c262dbdb0b446c2dbefc847ccb9f0726415fed856c2b7f09f4688d85b7df9fbc1925b7f089fbc4f78b1051fdfed116ff1dc26bdba9dc533db7446c2dbefa9319e99de4a3fda23615372efc109d44fee5a02e5f28cbe6b0b0d85b758586f58586fc114ceb72e5fa003ff612ae5d8422d6df0988586df7e670d0693d16fd3b6fdfb2f4e365c6c114e01c11e7d17b6e03c9df0466bc8bb948b7d3a39fd9cf1cf62cfee45) (branch 88 0xf446c2dbefc42a4f661e5e17cbb94db7005df22f978fe175590f6ded85a23616df79e5d82db7e1cbc7f616df7f792ec2c10d33b9780b90bc811b6f978ffbed85ee590b6c08bd045f72c06dbf3ff70cbd2b446c2dbef19422ff3e396ff70df6fea60653ff9797866c2dfda0ae5d979a6df7e2bebbb719c9b16dc473c13617630416dbe7966c2df90966faa173e49bf7fbecb9f7081a4f6209c1778878839c7f0b478854bce25eabfdb085fed1d1033b9d1d2615023840af5306d854c19bf68f68f3f357297fe7b1790a3f8d0879c74c0f1a45991082fab778de3ef54e424f9568d11b0b6fbf0caa4f6e51135b61709ae5e36e7688d85b7df97d7c582b94d10ad85c2e53b7df97d7f3ed95ceb2e39860bc36c2e1a60e5390a73cf6ef446c2dbefec62216d85c0c5c85866188ae7446c2dbefe742faa72f865bf446c2dbefcbf79530f3ac3b7f531328bf4c7213ea11b6165e19a237d26282b975b0b2f34d11b7df2f90932faa3b4118dc3979a6df7e32ccdca16d85a237e4241997419ea85e1b616f5df823bcdbf7e5374e08c8c45f3db0b446c2a60a3e15b0b78f98bdbad85bf0924cabda0a23bf2120cc852fa9879e5fdae194f8865cddefb2e70f1073bdf65e93e20e706e657fb613dc077c118b617879e924fd4046d117ee6070f2c08400db701357a1efb0447f2147ed8417e428c55baed185e1817616df7e15349a5d395f 0xed8423785711ce935c85ed688d85b7df90a99d60b823cc01e74efc85b63d25b616fc21df654bcb2fd488ca2222042304432dbe88d85bf214cf1c35d5c1134d85bfd50bbf21779dde394dd3d3b61688d85b7a60b8621e6d85b0b7cbe25265eb42f6a5cbb7e0897d487cf2feb42f0e88d85823bccfde0ce5e9f2ead190a09b0b6fda0ae5d90a59909066159aed5c33cafecb5e9db7b4471e42d2bb60e42828d103610dbc65d11b0b7a78f4ec9a2dbf18cfc85511a206c21b78cba23616df7d2e9ca3440dbc65dbef78880c31506642419657c84cbcf828dbc65dbefa90fdb97a76dc6c28cba23616f58cbb0b7d5a32fa7d908b285657f50511b440d8436fa237ae88dea3616fc847cd85b7274abfdb08d911f215c4d6a43e08b88d8436f0bc8cba23616dd11036142f232e88dfdb94dfe08a48dbc2f232ec2deb0bcdeae52ff0bc8cbbea43d52ac845942b2fd60a3610dbc30b446c2ed428dbc3096184aa3610dbe083e673e59a442bfdb0b1a0f38ca791b71be6742f232ec2dba2a86f99db0b6fbe9e5e74815c6dc6f99d0bcd85bcf2b4146dc6f99db0b7e084199d060b051b71be179bea5667418a37ef51be676fab40fcb8cbcd0df1977f3824f1be32ef85e5908b2fbf815a26f8bb44c779e5303eea978db377a8160fbb8ffe3bb45ea3af0c6f76fb47b44fbbb3e07bc2a95d6ff1cf51cfe9877808d305a61cfc07d630881d)))) (branch 95 (branch 92 (branch 90 0x719efbb8ff081dbefac3acce0280b7037061581d84c5e10eefe557f137cbe83b0b6ebbd77aec21c82eabb7b04cc2c25d998f163d4d7616df7d663c61fb36bdb1b3da4ef65333d176f9f6ca7973da4efbea585fefacc66667eccef6076167214bb2dcc9619b14cb0ef85a484c902c9859b1ecbeb9f9987834a1616616d2f21dee1d40d08dcbe7fc207e180f2dcb3dc3616df7defd795f7719ceb9d7d11bf214cfd5cbbd4e85a23616ff904bc3c8bf0891075d77e88df8ec83297be5e11220ebedf79f25dfdb95cb3446fc854cabb65f4f5dfb72af0e5f3f130847dc5cb3dc3446c2a5ef9787446f97cba0cedcb97cfdcb3616fadf26a59abb5481bf3afd3050a5ec617478f72af0ec2edcbbec61772eccd65a821ef61870bd97bdf31f6c3af218c9d8c2fa43bdf7d1ec617f2ffe3ae394f28911bf6f93b6cb376315e43bdcebd81f8601d773c9217872fdb815d577f06c6158557d173b888bc321e3bd5dd7280f44664bbd7129efe07da00f61d875c2f24297b930cdf054649edc6bdb0b216762611abe885679bed85b7ae7f4d78721766e5875f616de5f2faf8beb90bb3f70dbe5f5f678feafb8634642ecf612b0cfd8547ff8dca3211f32e7ce7a356165e49d37281b0ad114bdf2a8985cecb3f7cbe5e998a0833b72b9659ee5823b0b7e4a4b3576c19b67592ec2b34378d7872167626e0e7edfa6bc390bb3073f6e2fabecbc (branch 91 0x1a36ecc266ecfc11b5ad3cb90b3b073d6aeb7117f606e32c852f33c114185fea33c08409102611c20ce08ee3616c2df84b20cb88bc2dbf2ff5111308e11e21bf046d9711785b706ec948cc2ff085d04368d9b5137384039e0b56c22b946423e73d1ab0b85f585852a0ca7944dce100e782d5b0b7fa92839fbead4cfb378fb8e3ebab61cd12a429799f057c2dc92cbc8426146a92b44591afbf211f32e7c4cb9790a354956457efe794b2f1aa4ad85beb0b2f2413093de42130a4ad85bd910cc2725ebd65e42130a35688df8229990a99b0b21493efeb36b2f2109b89f2570d9427281612f5143f6676d9bfa766d70e179626f2570ad9a9e8829713713e4adbe7ef2aed7fbd9117fb7ecf72a62cdcebf3fe10101b375be2dec22ec0facde1e7f61b91a24297bcc99f1d60a707489d2b2f1aa4ad8556564433fafacbc6ad85822999e99908f853ea59713e3549556aa72965e352c955652a7b4b89f1ab615739911cf29635495585cd3ff69608d87869880809407c75313ebf1dc3c223663f2f8c8088bd76085407e5598f11b32ff1dc34c698f69531e101017ae11ac31f846b0ec10d08790aedd064508fb26700df1d8bbac7ad26cdd9beba4fad8dc65c67b344807bf643c9383bdf52b28bbea31f5ce7d5d986ab0b8398fa5598bf94d11168d7fb7e4280e0d80dfde15c69b23b3fe5ee3909230c25ec553bcec346e4293e793f 0x266e476088ce468c8db8d843440d1bd3b6e67b4b2f7b6ea43f28bda22d1beb80ebe5f07d84ff90a3236e6a075ce85cf11cde58223f2f553841d08ebb3199261921f8e11b09891818c0930091b6fb6f6c2b4468dd1ba23616df7c11214bcee91195f91d6f3b8ce7bf7bc4c8759f02940ae050aa4c614965c236cbc708d8526149c6611bc65bedbdb0ad11a3746e88d85b7df820f9908f99cf8f11c08a57fb7da23a4a6e1a94bcbcbe656c2b7b9fc2cfd11b0b6fbfb491616c2b7f0ae8dd11b0b6fbc52c5cbc34ec66df7f7c65d85dcb472d3b19a37617bc6cb81199fbcee5a92e0818f6176b977e8d3cb7045dbc5e73be8de1a977688c1b9cf1e0dea321751ccbcda37616df7d48dcf4cee5e92bdfd3d85b7a6e572edf8350660d419821062ec25e103e236fdcbe05c1b94642ca32f9465f3985b6c2dbf892c2db78b722ff7e0de8118190ba085b6fed25cbd8616dbcfb9616dbea5fe08a6642a62e5fa003ff612e5f24b7c23746edf7dbf891c8b7e06081087fc8541e59d7c8555e5db7a9816371b68da2f6dc68d769c853dcf3d17b212407362f9eff4d7c8be88d85b7df848526ca1590de648e5b6e346e5e37a37446c2dbefcf4cec609615f59c85b60cb96e36dbd90d1608b0b6e346e5e37b7de8c3d85b7dfde4bb0bb9880b6df2f1bd1bb0bd98a5970bffc49746efa98997db0782317d53e361edb8d1ba23616df7e0d3e)) (branch 93 0x5bfa98d94d68846b442b1b6168dd11bfb4118fc36c2d1bb7df83698ba3706ccf1fb61f542f0db0b7e0def304779b7efc9ff83611cbc1be78d1ba2361232306cc397bf9c145fd85bdcb30be00a72120cc852fa98b9e5fa3432fd57a4c9a3d10bfe3c1b1bc851bd85bf8197730709b28e691440ae0437d7e085cee63d4c8e5db7b4460df2cdf65eeeb532b974e81b0ad84ed38227b90a7b979ee79ee12688bd765d206c2ef7faee442d1bb0b6fbf091a4d908b21bcf9785f215b0b8f06ce346e88d85b7df9e99984365a22a46d97790c1787118a36c2c1a6cd85b7df820f9cd4d0b6c2c1a6cd85b7df97ef33f799789b942e0d366c2dbefc85de67ef27ae977a1706e51688d85dac5e1df8342ebe76253c1bd06feac7ca6b82219ebf2fb96c201c110cd1ba23616fc1b33c85337685c1134d1ba23616fc108332120ccba0c5d11bfbf2e0d8474ee36df6ded1b82283837cf3535e5be0db6168dd11b0b6f4c1706cc346ec2df9d064858b8997ad182008cf797cbe7a6f6826ee0d9870e08a0e5e8205702118374a76ec1b3035b6168dd11b7dfcecc2fc025ce8325decc5c1b05b616fb21b8210660da673cc5e1b616df06cbf044bf2f2f4495c468dd85bea8d9e5ea6bebf87446c24c7c1b04f5e6b78597826c2dbd9c9c5ebe708c1b4a7305ff2116ae4f67a570dc92c298a20508086bf24f190a2057028582336e5b37021182336 (branch 94 0x13840d1a34471729f0c8587f2d9bf3d2048dc111b1236dbdb0b46edf7e66d2694eca689fa90f785710344613dbae88d85b7dee4113f837931a232f9ae88d85b7df86134cc854cc23e99d4900453e5fccf1b1634473a7446fcbed87c9181975296df6fbf1c9f66085f9b7eef305f1b17837c8d11b0aa47e42db0f92db0b7e7db304507b72f5f1a34688729e3c85ef688d85b7df9e994c95fc68dd85b7df210f8ca346ec2dbefc114cae6f7828d1ae534eff807a23611f249c346db0b7d4beb2fdc90cbd3b7db77f02b80da20688d1bb0b6f8365f90a5eed1848fab82106642419974199d0628d11b08672ae42821a8d1b90a09a236fda089276ec852cd11bf3a0cab9608419836578456c3523f3caf7e88f916bd3b611ae4282c26f96f834d40af688bde1363445a346de137a23616fc70a4fbee705e5c26f7e0da6613a8d1c78828dbc26f446df79f2c2fda6627234c854cb21b894360c8265bb50dbc64d114b3f28dbc26f446df7b905c11c98dbc26f446df7e0da6608a0f672e51a206de137b0b6fbf06d30f8618c8332120cc1b4cc6f41954ec541b39f2bb4bd7d036d1b09bd85beac99a6365942b2bfa82f4f045cad1a36fa237a8dbec2debbf2e7cd85b7254537f90a94b85dd9b615c68d1a3440d8436f0bed1ba23616dfdf73828d1b0bed85bcf9666b4cced33212a1c854cc114cc751b306d0694eca3440d850bed11 0xb0b7c858369899e36142fb616f1a37b35729bf1a346c21b785f68dd11b7df9e994c95fc6c285f68dde2dd9a49cc7c651b0b46efcba7f85f4be14f4cc1b4c3d4c317106608419836998e313a91b9d062c2fb7d95f1e1060b051b0a17da377d74b3a0c3ea5df5cdc85a5f3e51b785f68dd85bf3d31617dbeaa8344548ab211650acaf65d46c21b7985a236159a86a6b521efef0b093ed068d1b086dc6f846e8dd85b751a346dc6f846ec2dbefa53b28d1a3610dbc237616de42c1b4c16188c8330420cc1b4cce83176128d1a36fb0b6fdb946dc6f846e8dd85bf3d30f530c245066424199d065942160a36e37c23746efc10832ba59d061f528df08ddf9c08cb284a37e8ddf5cdae9d908b28565f7f04e13c4dc488c60a063fce317661614db7c1be39cf35ed8c6be3bb637388c63f5021005702fa37446df06ddf1eaef97d85f6207b7ddc7b7df1ef7810da8faa3d72ab6ac3e00e090e0f0610221e10ec4521493de115448d130b616de9e5de92f7f3e5df5ca5d84aa26fb7ec963860241638582b16442cef0b3fbec70b4efcbb0b469ed5ec70ba90a72ae3e9db616dfb3772e3ec8b7b30b9f2e3ec8b7d571761289b9dec87e8ddbef3bd47b23f3e38c70bc90991ebb0b6fbd580db17c7ddbb16ec2f60890991ecaa16e22f0b06c0f3d3137b3e4997c90eeb9ada16f83f46edf7e6d1d3888315785b546c852f3de1e1131db3d6))) (branch 98 (branch 96 0xd388de99c368b9af209b1234ebd912db7df4f613d4ceb253afa237e08045d7446c2df7bf7e5d85a20ab06e5f3b12204c2a1f76153cb068911be42c1b4c428244098543eefe7cb06d0fbb0b7e7a66404b35862441d7e982486655301f213234511ec70afa8d9e58aa078469d7edcbbd8e185de2bb098e187215d1d980c8d6613371c47b114862546c852f3e1198ae49db0ebe0d3e4b51d88d4316a364297c5fdb092d8e3f546c852f3cb0d854fe276d99651b90b6c62c8863d46f6e5021bbf3a34ac9e4bbeaaec59f0bea8d82242979eea808ecc18efc3c3a8cf820488a0699d8564fbb0b7b23597366ea24450340846c2df71a1d40a1593eef646b30bb70751222c9f7616f659f921abb0b7d6f90a998ac365e126ac1a26109b823f61316bc26e0890a5e783c1c1fa159eb0441a713624463e606708b28dbea9dcb583681b649da237b36c1a973a2094c08fc4e4b8c972cc2d11efb1c2998374f5a7acf5820e1164496df7e16401e688cbd330472d7be15bc6edece2e5582048d130a81f64fbef9448da07efc1ba5f6e512344c2a07d93eefadf0974b390b4bae0de1744172047837670592c5984cf2f250b921afa970c5c108aa8d822429783a60e0a8ed9a1ffacbc8504098426e70d8add359084dce1b159796b04456db823ec414a055991ac902cc2dbf042b2112f71b7117fbdf57662cb9a751b044852f3dd720f918114 (branch 97 0xe8592179790a0d89da37616fc107cc847cce7ccc1a2972362aa5c8d8ad57dcca5978362768da88c8524cf24e1f1cfbe4a7ddc94c88cbecb8235cc1baa6236a1d3e7203de077c1b4b7d1df45df4083be5f19c118ce286339694337622f30aa360890a7baec5483a0a416683f85f477d02306e335b598fb31119bd69dc9de6909e4343ea380c23018770305101866b33e32599dc64b33102c68dadb93196662051e4f19f7b4313ef8c6fb218637d93e31bed5c637d21a2291f8a55babdbadfd65cf4aef84ff7f711a3782a5f57241446dc6c21bab5c9e519beadbabf9daa70d3ae6d7f65eef9ab77c1a73cd539b3219d3672746e88d85b7df044853f919ca7a573bbf54b7e717fa58f7260ff3af88d69cc9b4e8dd11b0b6fbf041f339f0f4a04c77fb7f4b4786e52d54335738b610dd5d85b7dfce49a36c21baba37446c2dbefce8333f79ddaa4b86ad5f616df3550660d418bb0976e2b6014ff3bbf9ff8345fb7e8ddbefcd5db2b939e98bc3b0b6fbd735582688dbefd11dd281735728c85945baa375746ec2dbd2dd25cd5e8321741a37616fc69a666ab4cecde25b7546eae8dde2dca375746efaae642657ce4ba377d577215332f4c5d84b97c92dfa376fbf100600d82bc384a9440b57977d5b6166af966fb2f771bab6df46ec2dbefcdfa4d942b2d57396dbe8dd11b0b6fbf3d339b00b142bb9f2dc85b60cb96dbd96abd05 0x1bab6df616df7e423e66a9f3bf2e0d8466ac23616dd706cc335661b7df9ab2fc1b2f5c1b30d84b836096df6f6768af5fcd5a5391ce82b3d2b86e64015dfefab90a8a0571baa34468ddbefc326936422cb55ce5f34da20688d1ba23616df7e7a67582e6af99688d1bbfdcb6f688aa0597efcb9ab08e5df546eaec2dbe6acbf06cbf214bd7612e0d8266ac13446df7e882a6ef1f6eb7e8d1baa3440d8568dd1bb0b6f65abdb93786ea8d1036168dd85bf3d3242c1b4ccd5a62708d103615a3746edf7b9c9caff6fb46e8ddf9e99560b756ca1595d46c2b46ec24e17fb2c6b7db0ad119bb4a1baa3610db8dfa376fbf82389e2446314f30a09a6694a17c73ef8ec04232fb3e0dc773571d02fbec875742a405536b6e00e0c8078220f0fe2311a7bc2513abb0b6fbd44df6fda39be9073a5ccfed88c54efcbb0b6f83727eb72ec25db88198af044ec8eb3efab7fdf97616dfadcbb7dfa205f5c119a1df46efa8e64767eacee233260864717b7391513aa26168dd85bef0af7cd581df552567c932f9266bd3375746edf7e7b788518815d5822429ee3b22c7df516203e2857560890a7bc806296ce2cb044d5130a81ba37a6b40dd853559d566f7d5edd671959aa26168ddecdf921b90a98cead9fcf9608130a81ba377d6167a6608a6642d2fa7cf9681bbf21697c96a92988588b95d5822429e5a45c688f9c37a45842f4649e58e1a)) (branch 100 (branch 99 0xf82165ce1b042604bc85041c3775746edf7f4443062ed756089e5a48ac207830811a0a3b3aacc266fd467a63cbc8470ddd5d84b211c357354f9908f82191182bab044853df24198fa8ae03afae351e81146ab014c33980b9df4859aac19c032e3306c7f0447f2247c6dc6881a35918fc56e330447efaa361545f2c6fc2a23f7d51baa036fb445baacc4645e8cd11b0b6fbe6c42722cce1066583380adc6015d919912da346688d85b7df8847cc533e673e0b049534e44c1b9a68cdbef7248560cd19a23616df7e7418ba237e8849f97c93466fb772cf4a9c38368e0421fee33178a20372dedf6dedd5c1be38d1bbabb7df8b149b2856431d59cbd2bb688cdce17757446c2dbefc212999e98e2e9644b0e7cc56c86215c1b04c1904d11bf447e98633c086e42a70cfc85e09c23045486ea8d11babb0b7e3dd26cb579b3b2bad14db7c50df77576fbfcc134706f276eaeeaedf7e0ca65baae726a07bea8d11babb7df97a655372169fb7b36b060d183610dbeeaec2c2a6934b572c183460d85babb0b7f89667546dfe6093e0cdd5d85bf06d339b6328d8436fb0b3d3306531ce4d98306df7577e7a67a8644419557b285bc1c2aecd526a4d573eb6e00e08b0782900cd17cd064c98973af6151cdc4839d2e2e88dfa2166ae5f24ccba668dde276ace3c692a69d464110829ee2ff58220d13aa2446eaefbeaf3ec50a6662a59a35 0x76fbabd30763225301e0906c8c64633099ba0c02180437446fd11f15348d10a0d8c32f26d9b5978204c2137dd5a7b33a99785bf75796693229cbd9b58204c2dd5dfbaa0dd9b6291f3a20a683341799aaceab2b5b7b353d284f2f21419a337576172cd62c4c79e5b7541f040337bfe0c4199aa833a2b2f216eaec2078220119620aa03101b033991acc2df355f48ff1acd58320ae5481bf08e8de1331bb8d1a346eab38fa2b466eae88d85b7df35a0d90a5e71d232cd58339605f35687855fbe04340b574568cd11b0b6fbf219f3069f3211f32e7cce7cdd5f8a2c19050d18375775746e88df857526c8aab21b65ab6597e7960c1a33757446fc854ccbd33d4160c1a306eaeeaefc107cc1a7ccd53e6dc93166ac14375468dd15a33446c2b2d5b24073960ad15a237e5e999e996eaacd5d15a33446fac3b2fa36a835222adb56aa8fadb803838e0f06e0c204683004e6711090ea2a498364297c4c8bf11199732a0d90a5e70531f555835f48a0758366ac1927740d0db8df79d9bd17cd58be3a45c68d1baa346333b6768cdd5d1bb0b6fbe0c9ab06c11214bcef24658366ac9c36768cdd5d85b7df830f99aa7cc107cc847ccb9f339f3bc125cd59386cedd5d859abb660cdb3276d9f4c59ab0649c3466cedd5d1bb0b7e31d26ca1590db2d5b29c172cd5d9da37616fc114cc854ccbd32ca77a82c9d24ecedf908f9820f9834f8) (branch 101 0x558360c9386eaeced19a37616dec84590db2d5b21965382e58346eae8dd85bf04533215332f4ccf4cd195cbb2eb270dd5d9db090d41b3564e1a37466eaec2dbd63d494aa254a1acaaa75742b6e00e0e383c1b83081100ea8233bf879953560890a5f2773f8339fcd5e7c31899759d3560d8224297c971321b4912f0441b3576768cd1ba23616deb1d25cbc1135746ec2decce677d9d5646b220196cf43906cd5d9da2361069924c193560d822429c1c07d23567ac1b3560ad87b3b456eae8ddbef993064d582242979ca9066ac15b0f6768ad1bb7b2856436cb56cb76ca1ac15b0f6768a49506c15b0f676eae88dbefd1150d53ea45d4b5aab547566d6c4096707981587064d582242979f443394cc5675591acc2ea1fd0b41bb0f6768ad1190cf99aa7cc1a7cc107cc847cb38f4c9ac382e0c9ab044853c10fa433f590a08d93b0f6768ad19baba23616f90e4e98b3560d851c852fe9072c85b2761eced15a33446fc867cc9c7ccd53e60d3e6083e6423e65cf9b0b6f5d4ae4544d596abf58951f58fc0281c006e0c2074411a0ea8338186267cbbe9102acbc85a2f64ec3d9da2b466eae8dd11b0b6f2d31e4e9af3560d82242979fa83e59790b64ec3d9da2b466eae88d85914f990cf988c7ccd53e60d3e6083e6423e673e56b5dbaa2d60d56ea955d2ac0acaa86a2780203607830811008d07541900cb0473e906b36ba3f4 (0x5ec3d9da2b466eae8dd85b79264399f064d58360890a7df5a5712ad95216b1aa8f5ceae5d66d433be9f0dbedbda22d1b6678423b0c6619ac0ac60d6c1476b50550eb8756eae0d66545567564d45d6a <<< 3464))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1405d246d166130a090876d00ccfce650f0719cd7acc79740bcb037cca04c9c84b7d75c7c6c5c478776d5cc36bc2c170c0bfbe6458bd2fbcbbba4e504fb9b86ab771b6731b28221c2a1e29b51fb4564cb3524db253682c556f2b7254b151b0afaeadacab62aa1d63a925212061a8266ea75924a627a5572369a45aa3a2a16ca0179f9e9d5d9c9b9a9998979695941830939291908f5b8e8d8c8b8a60895e8887868584838281, 0x5020486850301078306828481, 0xb0304870586850a0684080709838281, 0xe0d0f000c8d8e8c0b8b8a0a890988088707860685058404018303028281, 0x605020103850484078386820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W402.LongestPath.Fixed.P21

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 65 (branch 32 (branch 16 (branch 8 (branch 4 (branch 2 (branch 1 0x11911881ba0c0843e3ca14543650f8c59aa88c636bd5127cd798114145a230546e348f9a1820476c8ff3ca431b26eb162a447f292da90c3d695f79cdec58fe526f23b248a53bf3992b9a7cfb4cdd736694b77e61e6bcd7dcdd68973043057e5318cb66b498bcf39933ad29d61cc9a1d37d4e6d153a53c3fa9ff393220f99506542545ea8f19c17e5483f6952d650dd9e78cfa76500fcf19e5f7809aa97199994d593e50d94f9ae6541e6b93223aa72aad9578102ab2b3aa8db59aef80764f567b9e8a7f317b7317b2b53b2b87e028fcd7dd07e6acfd854d809aeb2bca195799586740ba536cf9d933b2665274116940968547dd043748124c8ae6e5633687f286b2b29323ac33efcf5861ed906c9910e80f28605a2885cda23f407b4787265241aab3c10d61878cf032100f19e073ce41595a1e3648424c8cdd62e40d267ca9e6eb0f5a5339290948124ccecb51d6dd5beb0fcfab8d61f9f95ca7aba179c8542bbc19d78cd77ae42bd5e0bcc0bdc1a0f01d63fd5f757ea01373d780618b90e4857ab690fc86a431b2e5941d6a57782c1ebd56fdeabd20182fdac1ecae12b4afb90e795ed66d6182e9d7a80861ea0559fb84ca0acdbb074e640c820f3c19eae85f90520d458e4383cdefbc42841a86dc3103a845651d946b94074aa84ea15429d878ccae48790a4cab50be8610dc1bcc75e519e7a9a8ba321cb58e1f3710f357c 0x40118850e8ff28288208d105a1d42ad2a3551e643b07712195f6bacebb032241d41f280263e42d2472820c1b83baeb3aa20ca7b0783043a189ec410255b83d2140412aec1e90e8388ccf5d677e8248b2bf1f9c99490a490c44f0575a561860cf07241c90b2408eb698506660099c4287d155f9160fb08b8c83924fa3008724b76a2fac3924fa2924b492a38bb2b32dab2e1a0262b2974295c6603299c4a0b415a8b5a18b2198950458458108cd030d5435d3552566de13272607d601aa8eba62603a2cf0aca7284c952b7c4bc93083147568b51b191c1d1b4f0208bcaf2b5eca4628c932924310fc4986f240d4478a0208b9e6a49a92664989825e4b58c801608004119341f4524809807e19c46aa7ac7d20d5960d51c0f0a88aca5e010257ca5eb36b002f40135081ea86bc0416b36f4f29ca021a0ca8b192cfc18179d0261546b1a40c5478930598172446a0f590fc7849b3018c955e7592f8ad75bc4ff25f9270c1485636906a2e1ea8b11650f4643c2eb2496aca3e02918725436940aa56a403d8c6ceb24920abab6fe3c279cb0230e2a38664bbf063baddaede4da1d6c13fc87e0ff1cc6811b58ba41aa504559613221a8706aa3c3c51d447d9ab3bed5947d000d566c4c04bd48d2953959e0d54b88866431bb3ac924a8c24b291a13cd5515cdc78c950cf6ac4b499644f50f0d0c80c66d7592475184756de50023ab57e) (branch 3 0x3c26dc0775ac45d835a44ff3bf9af827b551559c0d54107ab2d76445d0b0d546078665b1a73ad027f85fc3fc0ff29fceaa26b2a1aa3e1eacc08ab1440a86843c3130968721dd080d50a0f78965fc27e17f33fc6fe6ffa9e2a21ab261aa341eacb88ab1c4c88787350e7e1070c227f99fc0fe63f11fddfd2f1bbac413ff23f29f2bf0dfdffd9fd1fc5f50a7ca1b6439444c89cf5cdd7dcdee6945079af35f7375a22ca30135f946e3566b48bcf3991dad29991e3a43a91da5242fa93f3931b2943d92b8c88bf296297ad06ecf3c6453b2607e78c92fbc65b54bcc99ac7e50d9359ae64d9e6b931874e653bb27b19b29f9a2c1d941592e7a9318a4f31798bd9429d9443f1981f9afbacd735663e68533aeb4f28654665499d653a536c99f9372294a9ab2cb4aca2d0eb2c6e932d2632e694ae54fac30f68b0f3ce4cc48064c65546b0c30640c1839e72674aa640d26664c6932e89a0e82f2818273554d5af9401162e4c81464d902eca61d54155ebefbd61f9eaac0faad179c8242aec0cd7ae6afaaf179816181a1ac7ccb1d7d592ace6e7ac31720f904f555212906c82f65630a3a98abb0283d7aaafbd56005995a2f034355ae656c95a57dc83fcac2b20b0c154ebd56e187aae2b2f709931590760e91cae4ae879e06755a2fcaecaf2851c875ecdefbc1b0af280dc305f55f5687650de501d12abfd402b3aec35c87640b3279 0x407a0440f03b31d5f4339ea6a2b4c822d6382cdc1d9ab1605f60d8744f94156880d41968746d69506a8f2a73c10c42e563aeb3eec0c8207467940131f20a9211574300e086bacfa8832a0c110c10e8027b06012a1c11902820951608c8401c4167aeb3ff412409590fce4d120590e107c09d6958618339990cc86e42e3aaa60819b408ec1b0fb5f9090fb0850c33243f42c10e489ed42b587243f422489922070a62665556c0d011b5a2e85138da18a8ec6c05032a056862c8162201161090421b5950d51cba6a96ac83c2648ccbdd600ea84ba62303a14f0ad1ca13224aaf115246205d105a2d43c642074393c0822f2af20b26890e110c4386f141a3de280822e78e923a48d923265fc3af58c2c2c102301191c1f56f26b9919fccb3daa6ab506a87878545d68bc02044f95856416005f80228d07a8e5e02bbac83d3ca46b15601e57b410354183c2fca975d62f6449a0a9f058162c5c90faade110c586322179d62fc56bf87fc332c1545150f54088b2a9a181e1758a96ad0f80a261c5a034a0554550a1ec08ceb1524156c245c48230f2ac8662f7e05f72110ff94f99fc7b1804ad4588a8789915b4083544c3c5478c5acffb565415930d56404c048d41d295295920d545088668c67f3ac54950b49651359ce6aa80e6e3c62d00f6ac44c990449d030d504136326bac547514e6ea05ca00434239ebeea1045d83f21f8ef)) (branch 6 (branch 5 0x8678aa86ac886a8c07ab21764465678355041e1990c62e7fcc7cefce7c0ff24a91ad21aa241eada22a1820545439a84fc22a1d1dd66c3559d0f78895ff2df37f8df88fe4ffade9444d6386a8687ab608ab50991110ef872f0e561349feef97fc67e1ff9ffe2bc7eff8df0bf13fccfc3ff29fc87f46a8631f9aa1d51095bc744422252f477fc6fe3cd3db9aa1d51095bc744422252f477fc6fe3ed9a1439f3e511b73544aa292b7a511488b4bd5dbc7fe8fe9c62eb286e5119aa2551495bd288a445a5eaede3ff47f4eb3cd510a894ade8444a2292f4f7fc7fe89a5119aa2551495bd288a445a5eaeffa3fa668b04de36c891eb445222d2f577fc67a3fa718c19e6a89545256f4a22911697abbfe8fe90ca25e36c8a1f9aa2d51895bd688c446a5eceff8cf4ff57f5f287cf6450f1d17376461cc8dcf8a23bcf1b41e11defdf28ff521ea475bdc14965262c2940552b8c96614b02a97cfb932c1bd8f6bdcf2a04b14be53004caa6866e1993c65f3294933089bc6657596e500273bec17b1ed79b54e5662ec89d1998c66f37b1eefe53f9a546d65840a95872695bddfc97f33fce3ca224d12897b7f97fe6de4fb7bbf91fe57fb3f92e51a7c23bd47eb0a4b2931614a02a95cc2960552f9f7265837b5e54096297ca6009954d0cc9e32f994a499844de332bacb7280139df60bdcf36a9cacc5d913a33318cde6f6ff29fcd2a3ab2 0xc2054ac3934aff92fe67f9c794449a2512f77f2ffcdbc9f7fc8ff2bfdbfc9051c7ef847e6f72a3d52495bc8a2491269792effbbf91498b49fb7b45f15866f6f7aa38fd47fa92f527325337917935492a552b79444aa2592f73c93caf6f27fc8ff29ecf947f39925341549a25337b9e4551ea924aff9379144922513fc93c9f7fddfc8cd3f7ea3f35492a4d2b792449a2512f73c9f7fc8ff24b3f7efbf7c7dcd28fe525324f54a0a95cfdf10d3cc3e52dac30fd4bf3e399e3258caf6f24f2aa98299c657b54d7537e689c8dc459e32b8cd76f2af3289a29bc65719b44e753a93c647192c65b19c79179279679becf19593312669e57f97fe640923e3ca5fb99318d8b79679744ba2652f31dbcbff2dcc3d61a7894be6a98299ed535d4df9a2723711678cd76f3289a29bc66d139d4ea4f19c79bece4cc499afe5ff99c6e0a60f94ce6f30a9a54da56f30f3489944da5e6bbfe67f9854c98794d76f33ccfb3ecde616944cf7fcc2a64fdfbe66f24f23e794d77fc9ff2ef32535ea6e69bc8f67ecf9bc977acf9f7acfdbc973eff93cc33f6f220f7fcbfb3ef304fb04fdfb792f7d9bc977fc9f9fbe293e2f6bcabc8bcc2cf8f3ecde47bc66033e2f6bca8beff9504a4ded795791eff9558399bcabc8f7fcaff22b2947b5e55e45e63bfe57d49730fa96e618e983d933ef94e6df7c277189b27810de6de7009f2a0ca840a2551e006) (branch 7 0x6549201452e012eb3fca005377d82f30c2aa98666e80dd914e3336300e02e6f36f39f08aa2acf8815410834ade6de73e0be19e7d1408a34bcc3cdfc07c2b05dbce7f3df03fcfe35ec9929cf53faf585419508b0a881551e615202aa5cfb90206f3cc1814854b953014eaa8180701732a290322a701d74139400aaefb05895550ccf506bb22ac6678606c09cde7be0be2154741040aa5840a56f3df01f0ff14c22285144979ef85f89607bfe7fe0fe0be002a03f543c28b551e6c0304aa1551a56c0b048a34522583ed81f80f82498b4509fbd6f3eb0a88fdbcff615019eca3d7ea93552f1cd8261154caa74ad8261186451a29d2c1b0ddb09f0bf05ecf951f2a4cd54aaa64ad85453229d2c1306c377f09f0bacf6e6aa3552256c1a29114a9613bf82f83e279aa8d54895b068a4452a584efe0be0d5467ef55276c19f6799f7ef99b04b4a293bf83f7cca90a97553054eaa8d9520861f30c1e60879b10aaa2abc08ed559df9a2b637100ae5b0ac4252b3c0bed8b49e0627b59e05f6c5a4f0313de33e1ad8762d295a5293c0d637b3c08905606b11f12c6aaa8f8eaabf6c26559f11db15f08c5955f1ecfd9f36139f619eca56141ed84f86cc13ec13f7efdf67dfbe693e3c5e7d8862567c589efd9ed623bc090cf6bcf8bec13daf3ec4767dac1cc13e2f3ec477f118042ca8f8bcfb11daca978bcfb10c4f7ef983aa98f8538bf 0x55380dcaabd8f9959fc866c3316a91556a56c4b188ad45725886258ded8662ff90f8cda7ea47d5382aa945666aad557257f16c6a2b115c979061be218defe33e2c79fbf5239aa9d55295b108a945625e418befe1be2167efbf7c7dd656513244c7fa96e39aa9d55295b108a945625e558befe1be2399fa96f54f9aaa555895b168ac456a5e5586633bf88f8bda79aa5954e95b0c8a7454a588eff95f862963f62fb3994fef6548ff63c2ac3155b95771e79faafc0cf561819b2c7e27dcd9bf13af5557f399b1ec8312ab2559a56c7b12c922cd16896399064fb6318f627e47e4b0176551faad1d5fc73631564ab34ad8c63992459a2d12c9f6c631df23f243cfd56e6c62abd56495b228b2459a592ed8cf8ef913f55b3733c0ced8c55795960676ab3ead3cd16b1b88b3c13ed9245995a60a22d7ab649e0ab29d9e064846426c67c77c90f3f55b9b18aaf559256c63228b2459a592ed8cf8ef91d63cf3556aabd2b63915e8b24b23dfc67c74d2adcd55eab24ad9145922cd2c977f1df226b4f63cfd57fab2f5679b22ab455aa56ca22d516c963992657b647e4fe531b7d9476aaf2b23e7cacf65a5651819b24c9aa5556895b24c9a2d116a9653b64bf94f93e67401859d01f1254aaa852b6011428a24b03dff29f0093167dea953e332873601542aa24ad8145122cd2c977f01f03ccfde6aa1551256c0a289166964bbf80f81))) (branch 12 (branch 10 (branch 9 0xda79aa8554495b028a2459a592efe03e0527b66950e6aa2559a56c922cd168964fbf81f922a2f7e62cf559e7379afd9f67824c915a70b5179f317345b2581cc90ab35a7194ed9464bdeab31f37e185f31e0539e6c5f0b5c62567651b47ea9ee3f201589afe259479d64113c8b64fc5b2bdfc5b28c87f3b817b278f8b17aac47ccb6cd90558d0be9455bc2252bf896559645b22dd3f16cb77f17f21f2a3cac785b3179aadc3cd57142f4852ae611295fc4b2ccc22dd1729f8b663bf8bf97f960c7eb59b17c75f619f63cd8b0adf585719b2ccbaae557495fc4b2ccca2e9176966bbf8b65997f98f99c6e9a6c5856f9aae157295fc4b2ccc22e51749667bf8b65be5fe6167cfbf67d856e571c58be1738c4f31d758d79d07e8ecd9955450bf6655dc2252bf89661996691548ba4fc5b33dfc5b31f0ff12aa8362f2aa0f2b9e3db12cc7b362f3ecf68fecf3363d94efe5389f67d5571f6c3ad3ed8945477f0eaa83f3e67b7df37917976158b61bcf6f1fefca423f39dff31f1df2cf7ec903f3e3c5e5d86024b8f9f7fcc3c8eb3f6f2ec2fbeff98cca49e5c787d9c99efe6013e13ef2ef2ec377fcc632398fd63c31e7c7df60491f62cf8f78c8b0a3a48fcf89f7c42aa3f6c2b17efb2b0ecc13617bc0962f5551f0b579779762c1c0beff98f8ee26c5ff35d9f3362d86efe3b3379def6879866f2ec2b0de7dff31f2dccd86ef1bc7 0x9bcbf7fcc667d827c5e5d8562f5f7fcc717971e6f2fdff3143da4c5e67dbc83ca77f1c7d9bca7734fa91ec5eb3efd839cde3b73349bd6f2ec2b16c330ebfe7301f69bd6c330ea95acfb1bb7941e6f5b0defb166f5f66f5b0ddf63ca55eb79717d85326f5bcb8bef5d02d226b1f9826f5bcbf78178cc06532f5bcbf66f594dbd6f2ec2aa747cdeff9779c0cdeb7976158b17dfc5f336158bf7ded29d7ad8bec12a07ade5d8562d86efe2d60e609bd6f2ec5b0ddff2ff17f0d8023cdeb61bbf86c6e9a6f5f62cdeb79762d86eff97f8b5951bd6f2ec2b16c330fdff2ff17ccd8561fb0cdeb61fbf53018fada1ccd92e11d378586d1fcf6f2b3d7b66d6309e25c9c0ba1e2f9ed0aef9ed162af0af79cd5f63d3eafb98f486cdf30739bb2f1991d7e4003d7a80f7ac8176b07b4032098327832bf20b8824ebd61060f50798207092159f737cc85d401c870c9bdf43711410ec436a1f47f9407105ea226b923a43d309289f4508ae638b7730ba0c6b232b58e353711d357007806c61dc4687503ca0a3883a47b066a3569530a8f3a3ab023389cc8f8c3bac32401d44f28024847c90124ca80e27b5864883043a329ec448248e43c08249249e071299d19496baa1fa0924c92e0c8f9b247c87a48b410c400753bca00822c116b51ea83e5092208260ceb927471e989804f88d0fa50bf2521f612a1901252f4ac11864392a7b52ad61c) (branch 11 0x94bd2692a64a81ca9cecc3c4b314ddf649f14e2d0a2a4d6862c8a62a01161290425b51774d432a21e1304cc5dac97e2a8256e3010715a0b8ec56cc1a9192c0f833e27b158b92b143c61919321d4aa781045e45a8caf022f246495a43714a1a41045cf1d24749552564c35d26015eb190bd0604647772554c60ceb99d468619a840f105c52809bc98d442c00124cb10a0d453181f11c920d83bad9b0f3a986349328175401e195a2c8cc955a90b330c18632a179eb667f1ee8020830cd4107aa4c459031866a5c3c2ea95f0110aa3a502a2830cd4e07b10598461998691d48232214273a37f15df83324406ccb3bf80fc63970008c3354e22ab013204d4d87886d50fb564606578072a7e94a3a30c8ca9191f897ce8da4b221525cdc7545ed58a9926d04c657e271746d1d519ca005e3330cac331dd4b08bbf06416659dfcf7e3bf14cdaaf2a243d5377640aa940f0c9bc1bcd99677f35f85fc9fe4957d5021eaa61154408140a1907530c7f75221ef152b667f1bfaefc17e73f12e0500a8f87aaac4550826400861e18b75e9fc37eb3f63f97f9b67fb667e7bf3bf99fc1fe03e77f0302e8f95e6cbe2bf98033d7375f737b9a4043cd79afb9bad00881826bf209881cd69179e7302eb4a66061c1fa11b4848be8579c8772167b0662205f90d21d47cdd9e78884ec1e3f3c44afbc46ea1d30851ee50d84735cc2479ae43a389e4 0x53615c491169a2c1d85ea279ea43a42b31798bd8613b0c8fc478fcd7dd48f35663e684435d407286468c8de7517d29b649692150708ed46ad2a2d68751a6e923643ab9a43323dac30f68b0f3ce48f926243aa3fac30c192743073ce49424124ec92121d92390443a9ce50304e6a8ed41728022c5c90e40e6c939b0e8e42122d7df7ac3f3d48c3e920bce4a0092e28f5eb9abe930bcc04f8a40d63e628d7d2952a9b9eb0c5c94d25074864a992924a2d88dce0e3a4971421ebd48bbd49c0544ad78a40d4b3325a95a57dc94de49ea1d618ac4ebd4b830f52fa8eb84c1f50eec1c232604c479e28fa482fc99133aa1390e6937bef164133a98b862bb535a3eecaa4e501c014db537a94761ae4b49272615538e9c93ac52e6393551f3d4d4243276b58e79371693562c06b8b20eaab9414ad0f6a75687564b4aba54791e3c53e2f3251aea59d8193b0eac3940131f250c976a62326314faea59441917c540608752e9ec578246315124e020919c54494e0e2e73d752df4125c1291f9c87e49c92cc9f62835a561860cf6125849652570e4331f8c84002e2c83ed7e5800fb0b0232c24beeb040872203b560758725f74fe440497e3b02e82621a830d00128fdd0806210314171060a307570b43164e717e08b0b0008584a8c0d559dd350da87784c1131a6b030b57774c20c3aa17851fe509800916103220d182aa75a2d58619761d)) (branch 14 (branch 13 0x52a781045e4989e487e4b32c3e2f8366c1ab5f14041173a16442c884910731b4305ac6568b0400608c4287d2e920a603fc83b5d446a043554c1e140a8fde010007927a875800d807f5621eab3bc04caa1de9e4228dac03c9a54d86aa743c2fc8e6ba37d9121f23d8ad05d10b92fb52e867dd10632fd79d1bf8ad7f9efdebad08fd5607aae045920aa30f0ba3696a3ef8080426ea62940a8cd5e07b13f9d1b4904921a86800465aa948c37df8a2ee4a80ff17fb0fa19d1803290422aa61321254c86aaa83c46b06ea5bdab22f5141aa87130022aea94a175121aa4088861fc4b6746d2554492c80549f3555bf371e0dd4bfb56101243a0554d06aa6c4d88a5d1b47555f3754cf2801790d2b82eeaec45d83fa7fa17f3acdaaf2a203555e1ea87bb201d4a86aae43c321f06f3fc7fed3f67f98fc4a8454006aaa43d50822aa310280c3230db434309feea48355281ef0805fe37f65f427e7ff15f82700801478355481ea831154089917f0c3431d0c643629fc2febbe83fdf7e5be6d9eefe77f39fa0fc87e7bf17f87f9fd57857d422919aaa557e95b3c8bf4004b3fdfc47cf4ca92bfacb98b35005014adc0200a0125c0f7f3ff80e63eb573b8516403901fe5f902db9b805035044adc03834014044b83edc0fe0bf01837acaf3901cd40940d2b7048068089707db80fc0fe0b59e6a02a0495b814024034b82eff01f81e40668f 0xdb366902cd40d4112b70680880a9709dfe0bf075a79dc128ae40dead8107adc1201a02a5c277fd4e0ff058d419037ab6041f9a82a83256e1501901d2e1bbfea707f84fc2904cd4148376a0fd08f34c6e22849e21fb70c80f0e1408e8524f112e1fb39217111f84fc356370b6c87380166f20dc83cd0cf5088027d0a802c5eb70ce2821990d1610e0543f119984401511cfb92403708e15c338a71e010223912009a8a0c84191b891cc87492482b8935d48728005bbec170ae5545aa4aec82e324b12b9b8470ae19c57e3bf28a0d5202050f86352b708e1bf19f93fcb38e40540d4fe47f2ae33b70ce2bf17f8ffc2fe139053d6106c838b08582a1998434150ecfb9234371800d21d90f0082888c8ac476642e48f412c482ea37940027df60b92513a8fbb20a0c8fc4967f8bfc8a8654688143a18a4aff0df90fc9b8d40740b4fe3bf24e2bbfc2fe33f17f8640631707b82b83589b2429662cdc28418e007142e6f219886981f1099e22f3716e194354392b716e3503903d2e29c776e2dc37e33f1a41fd0be799e22bb714a1643449950ee87f9a63711440f11ddb8d40e870a07f4452789071dd9c91988ffc57e3485c19bcf90dccfb50e21e24ca887447cd31b88a247890edc7a084385047a2693c49390ecf1192476245c67e37f1fa869c19bc8766e3543d4412b71e8208229721db8dfc77e3c870a1e7910511c896bc48767) (branch 15 0x891722938335c8af5ace6f788d5911723d8048e0f22706614c427e2c3cd6e49c9a06209a5c976e4ff164339139b9a8a115126545ba2fe698dc45183c4b76e5505a1c282fd1949e261cb76724a625ff27f95e61eb0d388508a115e45b35175184adcab974164184b97eff2df9551630f5e45c308c76e59cbf330f5f79173ed060f9eb72a119ef5e7898232e57bc4aacdcaf6b372c799c1e7c8bebc49b9572ea347060b8572201bcf10a28e41c48e26bbfc9b9a7364739c03b35c8f3ecc3382e441fc777f93827de609b96fc7f609b85fcbf790f382e33a21db8fd67da081f39ae15c8b995fe6bbecf9ac3cf5acfb838990cf9b85efb048a7370ae47b5839827c8bb85722e67f2bdb96fc8e2345d66b5e8ac877370ae45ccf6b3718e38cdc6666e30fccfdf39ae15c8b9971fccfdb8573270711e09fbe6e15cc8b21bcdc2a487f370ae647103e44bdf22c087af6178063dfbdbb7f13c856a36e5c3c4d625c3722e55cbb8900f11fc90008548864ae27f32472502126285753dca0025efb05c8b97748a25541764251941891cdcbfe8d486a7840a3f0d1256e55cbfe87f48e7907d0892e57f3ff91743db97713f9dfd07e7b18db05112d458591e0c23f9205e27f584832422c2440a91e6124054973ee4a40dcf3a300f924c92809949c650e2933245252a1462997547ca0029efb05d4294d52dd90a8652e2a33fd17e9d48ea8c40 0xa490d0a56e57f41fa6fd4ba34214224b95fd27ea1d0f7f9ffcf7e8bf4083e707a40789f3316b373db0f9f241010fb0dcfba0011123c92009549b324f2522142ea8b940053df60ba8529aa4bb2150ca4c5467fa7525aa210291c34c95b9ffd2fea5d1210211a7f47fa8745dba0fd0fe93f3fccc040707921808b9add0210a11a5d177fa04213e91e78a25999ba0421382e7fa4678a204dcff66b3373ee8024670127be497147a936de7b13f3c5266e95d3294294a56e8dd2ba842942a4ba9edd23a574dfa7fd412583aeb1835cf33ed498938932a51d29f34c6e22951e2a3b74e8510e1429e95a4f154ea3b3ac661494d8a9ac6617e97f4f04f526d49f628d8a7352a52b4add2ba775484c850974fdba6751fa9fd2ea4c7b7927cd4a14a52b7508528549753dba6fd3fea14a0f6f3c94f6ea0948a559ebecf25662fb374e2962714bdbab25992d325da9786baa91764a898761315322671b8c034dbcf9861af26a4db3752a6e4e316224ca9974e7cd31b88a7478aec59e2e3b75cecdd8a17c3850cba7293c5c3b1ecf15325be2e5d4fedbf5c4be032f3dbef6ebd4df9e2c5d6e4e0fbfd4a9574e61aa14ad7cff4ffb4c5ce2a7b3a2bf47256e2df154edbf5aeddd522d8fdf255889e6e89d7bb75f3fdc77d9ed587cd6192ee67cdd173ef15c19ba2efb04dd13b0ed60e609f6e89d9bb7fda77fb3c538bacc6bd154c928e6e89d9)))) (branch 24 (branch 20 (branch 18 (branch 17 0x3b7ed4c0f9ba576e7ac3374b99f374a7e498f931c44ed744ed5d532a6e8b0541382e89d50b382e8924ce0ba27553159ec683e0fe5a0f22ff971ff9a3c8dafa6a0bb372ca6c8718b5cdcd28da9ca56ecdcb7edddc21c21ca5d9fed5dc76e59da7e6bf6f88f1c6c9a406befd86ed006c4e327203a53bcc9e497287abab7e5001f77d82ed1dea9f55cdd90fc65ce2f73fde29d55b8814e21bb4adda7eebf7cedd0e10ed2ed3f71fbd775dfed7f73fb701a9c06dcc2710735bb576e86c870976fdfed50d8fa719e2dd6666ed50d8e0f3769d38cf16e038382ed3b3599bb476a0353e4e7f46184933cd6b770e8d0910e52ee3bfd1924cd4e49d0932a77d3cf34c6e229e9e2efb7748770e143ce9f24f17aeefb392e7179fb8fdd4130ea3c3d9e6a72a7495bb943a43b4bbaeff71fb94393e9d678b95999bb84393ec3769d3acf1727cdda7704f6edec13e6ed3b59f33e66701d798ff7b4786ed1dc04ece03ce7c9efbcf93e8336197ceaa865b1f8bd580fcb8e318c69981c47e7897cdde3bd77ed00a7a32f558277a95bbb77aefda05182460d2ef5df34176eeddebbf680fde7d03b1e1ea7ba9f43390601df7f99cddea9fab0095bbc77ae71dfa3008c0a5a03b778ef5ce7efbf7e4760fe6733ed4f49f0932a7fd603cd31b88ac09e2ffb77c87f0e14603ac124f08177fd9c97b8407ef3f7da9e8e7c7ae03ffcce6ac02b0295b4023 0x28c125a07b77dfbffa0269ebfcce6a7eac0256efd18046052d01dfefbf7e9383f9958f58e7e7cb018bcd4f61aff95cddfbbc53056052b68046051824bbf681eddfbbcacc675faffa0269f3f95cd4c15804addfa3008c0a5a03bacc493f5ffbfd5327066e4c179baf56015814ada0118146092d03dbaffdffd01cd27b769c1fd066a42a6095baf43046012effbfd07ebc79d50d0335215224add0a1121825d7f7fa0fd0921f245045cc602c7e788f1796035604d7cf15fd9e100d0093f7ce0e2ee6b400bc6635acb05cf9f3ef69f7531c4d8a05919eda03b0302703067af9e7cfdbba8184f7ad39c0c2fbd586abf170580fcb7e5e6e23f39abfddb41b42bbf41846193fba683685eda09a0ddffe5f175b0c1858083eddd67030def3561d5884aff76d0ad0e8c323109fdd343f6effe86fa14b0105dd1e6ac3161c4995623ac4f9a6371158a392ef088eff76d0e8c44385189eb169392eb08afdd344767221b089fa17e871e7030ceea061e90ba24f356195884aff76d0cd0e8c423129fdd34334477f42fd0e586775030f9af3cd5882c48932ac5758bf34c6e22b1878436115db43344a30f0e1462bac5a4f08a689ece4446117f43fd0c18fd670731e7961e0bba8188f7ec3d5890e662bf79cff6d9b43b44a9b8c43ab16d0e95feeda1da2918b46312d0ed17db43343b44fedbe8ac42cd377501bc1fd8e6a64ac3a56ed9a191) (branch 19 0x8746212d0fdbb6fd8fd0c6eea032d7937ab6fa0cd4dcb0e24caaebac479a6371158a3c58e10fdbb16651750e14623ac5a4f08a687ecf163221b089763fb6f999b443a7c359f3e7dcd377502c7d8575fb8cd906654c94dd2b641db21ba1ca7f74ee3b64199fd8fedbd9e6ab155d256cca2e90c92ec7bf90f99c51056257505dd4065ef3537cd4e4658ab0eec52bfddbb176cd0c86e8789fdd3b1777dbb1fdc7edbd9e6a64a6e95bb64374394bb8eff63fb6c08d9526eeaad58d9a9929b25756fe2ced50d90dd2edbbfd8fed690ad243231cdb3c5aacc79bb15323f30f3c9b06137eddabb626d076d6306bf7bd9c13cf6f63cfbf67d8f3da1ebef18d551c4d99b41f64a5dd64dfb762871dbb15e2c56b3ec9ce2dd27dbb7f27070737750473cc636b762ee0ea484fef6ebcce0ed7627ac37638a849c182ec544ce039e6eab9baaf6e3dd53ba68001f62e87c9742b09e784062f7bfc4fe6be41deb41ecc21c0c37b71ed01030feff0bdfe25a1b561cdc7baaeff13f9a0ce0621c7baa1fdfe27f35843663f58f0c761cdd83447e17b04fb9a6ea7b167df99b4241fc2c1c2187063f3f6eabf59dfe6aab33a0951baaeff344b7b304e031755dfe6b15334e0bb9eff347d8b383d867e7cdc7baa6800157ebfbfc4fe6be409d38f8337f43d9c93bf89da700f38f680efe4310b99f7982705ddfebfb04dc7baa775fb6eff13f9a373cf30 0x58e7f9f0f3eff12c820519bc671eea9dd3403925fe1ff2dfbdeea9845d9f383375e248843c671ed00e497dc1fa0ea898dd8e2e7cde338f77428d83fa2eff1ee6b13334dc7fe8bbfc78b371fd9b8feff1f348d3c671eea85f3fd177f8f00d9bc671eea9dd77f8fc5d07592d21e2cfdbc671fde2681a93d216b9a1949ba5fd14c287cdc7baa680fda77f8ffd57d018ae166e3dd577f8f08d9fb78ce3ddd0bfd4f7cf69bbaeea1da46ef81378ce3ddd34076b07304de338f754ee9a01c97ec7bfc7fd018a0da6ee9a03f63d8f240e3da03b1759fe9159503c671eea9dd340392eff1ffaae67b4ddd392ec3371ee4bba87690f3778b3708e79e61903242e109138473cc86b370819b847983ccac5c239e798f3378ce3dd53ba680724e271126ea9c914cbc6774e49c4cd378ce3ddd340389c15d656cf19c7b89ccde30ba8cd20e09bc6754ee9c91b92378c2cde33aa774921af19c7baa774e48cde36c20710f87311f39b8a2ce0f3e48d7073e09a6fb8be60c33ce78117362a13c055e789ed6e79d284ac652e4c0584c81535c57e613774a0a9e67dc9761b9e74aed806e4f327a03e53f193c32c7179993292f5185c5f2eaef9400c3f7d82e95a19587abdbb231232f7086cdcf3a5fda7d08a6b5762053c86c52b73dfaffdf7d10eed0c10c93fbcfa19d8f6e79d2feabf6dfb4fd7c04c7115f39bf0f3186a644d406fe4f007a03e0)) (branch 22 (branch 21 0x9ff9614b0f9c9628c48b562b562c35e7ada282c5e58c1756cf809b82ac6e1179858e0465e29ee7dc9781baaadf9334680f6aec4c4f32c752104c061558f195432db08dcc9bc8844640657e11cbabbe500184289efb06b23937d10ebd4c2909764624621315f9baaa13937d0df467d1eac2d5d8814f21b6ed6eabe8bfa3be8877686f5682643586f93fbdfa37f5eed3bfd8fd15fbcfa13f6d179eb9b5be201ebac8c40403f3ad5f95122cfe1f5852593016132054d7309b82a799f725d875be20ed809026f93c01ea9f0cb1c5de64ca4bc43fc5eaeadb9400c2f7d82d08ac2d5e5d918719798426742621fb4fdf2aaaad840a6b0d8a57faffdefd0ced10c10c93fbbfa11d8f7fc8ff7fc4febc2903cd524aaa4ad8945521825d7f7fc8fc4eb3cd524aaa4ad8945521825d7f7fc8fc4826b44922a92c4f7fc8e37f10c33cd520a924ade451248aa4b13dff7ff220481fc3c599258d4b79145521825d7f6f23f1340c54a9230f2aaed8939a1f6799f66f221492d2b4a7b7915491c57bc0aacfb624fb304fb2aaed27f0ef7bc8af19137bfb59543def23d9f714ff12a90e6892982b530264035f26e03c01e84fbc9f9617392bd18716ac4eac506bcf5b44858acb162ead1f01350558cc22b30b1a08cbb53ccfb92ec3a96ca9ef68c00bd5b0989be4f2af84c03f563465a62ef326b25f231c322708c5d5b728002a14477d83527953 0xdff4338954855f5d902865f637e7535957d09f45fd1aa2956c2051b86d3b5fd15f467e25cd20555889906e1bd4bc8fef3f77fdee6bbfd7fd13f96fc9fe240903f7c5689240a4b89eff91aa315710f9f359fbef89f6b37bfb3ecf9481c492a88527a121c5ef5bc8842b2282c22e0a8de6124054c33ee4af0de45d18090644130c9900d54dc64b62c7322f25a21e62d9755fca003d711df60b88778a7b5697643e19698bccde47f35fbb51baaf10298432ddaff27fb6fdebaf414191082ee212e23f63fbc72ddbc8b88fc4fe8ff35f93d5247104c015c0a7a2fc73710a36a4895ba34244304b9675fdb88712e4ff35fa3e270057b80520c1cd45d46d2b7348368489747db89727f96fcd7b83e67efdc58b9c4150788450e217830751b8893830c4b66e59cd28ba8da56e6906d0c92ec7b75ff96fcd6323ae29fbf79a8ba8da56e6906d0c12ebfbfcb7e68ea273cfc4a4c5c13ee2f9a0b9c5e21b935f7d99b93eff27c5611b38ae4fbfc9ace2fb33f338bc5e45c9b96c4b7137267adc9a498418af22e4ce2c1e310a41e3c75323e4d6237e0f316d11ef198f8f9f27fc71779bb4776ef5df29aab0a95b42230a8c3a5de34376eedde3bd77dfb4fa12235398f01f4f60f27d3793f030bcb0e2c1562518acdddbbd77ca7cac5a57f44b4523148c5a7e8868aedddbbc77cd0dfbdfa2413e7ce0ad0f10f52ef3bfddcc78629ef07d8bc8) (branch 23 0x8f786273562958b4ada2918b46312d10d17dbbd779f44fd15e67062fb8bc623de38be53f38b145f714fdfbee2f1f2c49cd83366bbe8a7efdbbef7c66c5c5a446bc7086f4ffdf1e3342c398ac5758bf2c645998d8a917cb1dc31f17089998ac6ff79e11b9b45346346b44ab16ac8256d1ad1e8c82322968b68c690eda35a27e8afa3e29ccc5624f5c284f585e58be58cc2279637368968a562958b4ada2918b46392d08d18d1bdb45fd13f45552713413f7cf352556152b684461518a4b44f7fa4fa13163a92961685b2fcc5e58acda2558a562d2b68a462d18c4b45f7f44fd1513147eb17ef96305637963b08afdf7bcda2d58b56312b68b46311904b47f6d1bf457d17c316704e0633f6907356395904ada3d19046452d21db45d5a49be8dfa3f0893e7fb4ab4cf3f69ab147c60ccc672c766d16d1aac62b2095b47a3208c8a5a43b68dfa2fe8f898c3cfde707356395904ada3d19046452d21dfd1bf47f13839fac741cd59056452b69046451924b48f6d1bf47fd21845cd3abccfbf7917b2c64cc72c5e37f31717cf5640f3c2362f9f67847b4796478cd9b8a468f5a5190efe8f8990f3f79fbe20648cfac9985945f59535b49349a3268ca25a4fb694fa4a09e6ac9ab2895b49a3288caa5a53bfa4be93a07c4dccf3564d5944ada4d19446552d29dfd25f498679ab26aca256d268ca232a9694efe92fa4cfb3c2182c9965 0x396560e6d28acb2b2e95b4a34b232a8cba5a5bbfa57e94e27ef3fa3f356555964ada55196465d2d2ddfd29f4afd1eac81879e5950c2cb76d28d2bccc38bdc13ef9987ab2bdc13ef33ef89f679658da3c2cbafe8f4a75ad3c5694ad198cf096eda58f965cda503cda3da5d59538998e7c333370978beda19a47cb340e121d66fcf9eb062f59ceda5da63f49f4934d34dc0cc9e59bf3691f3eda6be92a03c4c1511fb691f7dfd259eb3ec13f7efbc0189447966e6b43348f3eda6be92ab5e260cda1b9f67d9e131a9b1e599cf8b4373eda63f485998bcda1a0f3ecf33e608671337cda441fa37b69afa4a29f60e704411b9826d2df46f714fb04cda1be95d7dfb3e2d0dc7b9a7de58e3e1938ad13d65bb692fd234ac4c99b44f619f7c4fbc24a699f71327cfcb2dac3e597466cf96703899de3de138ec5a19a45a517f4cf59a912dd9e1327032fcda19a47b696fa1b0940b2e71335cfb762d0ddf6d33f4303533d2becfb3ed60e67ecc13e469a19a45a53e8fedccfd0df489f78458bacd7489f7ecfb827daa6c8d44c673e3845bb1686691694efe86fa5559038996e384abbb68968d39125131c66d1267ace2bbb30ea875ece67c5ddb4499fd25e67c9100f3862b3762d0cd22d28d3584d6b38ad231789fb691f619fb69168604f9649d8b4334a1b4a0ba2bd22692b6e593e2ec5a19a526bb18996e22e09fb9bef8c4cd71f59e9))) (branch 28 (branch 26 (branch 25 0xb8df37df9f7e7cfdfbe3ce0af38337cfdcdc6fd7066afbeb3fc7dfbe63b4070343143a30a8d67e661c5ecc306268aa3f30e7af5f3dbcb47076f7c349134baf6fe7aa3f343daad341c293cf3c28756962f10e0c515a7f2d4410b53d6ab0a7f30da81a85a8daa40d40c5416a70a0cb54314206ad5ac18a1c2a732d6e14122a91ae18a1c2ad74a04752a39400d7b5375a7ec16a36a46ae2d7e14cb469c6280628462ab0aecda81a85a8fead56ac62829502056a5a82156256d40d42d47f55fd4cd508d3a35296a06a1faa7eae6a8eda81a8da93ea7faabea681a13e1a5fd56dd612bcb4e31482c2d402ad48c526616a8156af3ee45506d48d5206a8b5796b00d6ab5c314f855e65a891588d7e15aba5572801b0efb05a91abd5b0a565d91b118acc2bf36a4faa3eae56a69542056ae153a56d49f537d5bf58355234a8d3a7eabfabda9bbfd57d53f547d4916a47898135a09215a5d577f918bb7987ac10f8d627efed5123d4af2d2f6ea9a9369f1ec33ecfb49f6e457891592bd6e47b2247dc4d29ecd3f3e7c79f2d47bdbb43a308cfc96b6a60b5396a8585ab854c0ab59985ad055aecfb915a1b53353d20f2a6ac03085adc29b2d701af56c062ab0adccb5785348ae46c70af5d2991d4ace500365df60d42e54d62a0c314d4aebb2364314c315d885cda99a9feabfac15a818a6a560815ac6a6855495b537d53f57fd62d568d52 0x35696a6fab7f0ad55db537d51f41fd4ff54f1acdf13026b44e20325c2f7fcded0a70fd06d584e39b85683506569d2b6a6469d1a84b53f6d07f85fa9aa73437d430a8836a0f9f6b370c9370cbc42ac83386ec83f03bb796135e5a75f1ecf13985339c6a6499bcdf3fc93cdb532c899f7886e2b0cf6fb79be3d8353faf5564778bcdb5376481e6fbf7b34e7035152bcda717a2c1d29d51ac2d4e5aa1616ac156b330b5a0ab5d9f722b42d7353d29fa69ab00d696bf2d801b156c862ab0afccb5722c11b1c2c574aee500367d6d3ada82d645b3c2cd5b42db6168b9d6722cf36a7a53f477d57f582b594ae102b5f0aa92b6a7a53f457d53f58fd6ad5c8d5235696a7a53f437d5ff5935577f547d59f55fd53ab5071353c3558547d3313579ab58ad6a56d588d6a35e96aeedaa6933206aafaafeace1ab3fa6606b2932f0a4ce6d4993966ad6ab5e95b57235e8d825abfba4cc81aae933fd1f567d5de67c7e99f7499cd8e93272a4ce6c16b0e26b786bf0acfa6606c356c786ca2e6d58d60ad8ab6695b5735923668da25acfb6ae6af6b1fac3eb28a751e44fa77dfba4ee6d9ab3cad7a56d5c8d7a36096afeea3dd9f4efd5d04f356795af4adab91af46c12d5fdfd3bf57614face94f9e7d4e931714fba4ce6c8cf16be0c4d871c2bf8b55f7d996c7b89b23d7d827de16016c4b67062b55f7f5596d20f6b3e3eccf89f1f2da96da2) (branch 27 0xfd32d4ed56d3a6d5784eeb6ab49fd32d4ed57499cdbe99d9b7389b8e6087c373160e16e06e830daddae00dd96f32de81be56ff32e048bd470574bbe500385df60b5c360ab854bdbb2386317b860e6d6ff602b7d4bb102b790afd2b6b7fafbec26bb46f11bf4fd79f60b5f76d70d73f5d7d7bf5df2dc985ba06973cd2181bb2de65bd037cadfe65c0917a8e0ae977ca0070bbec16c1570a97b76470c62f70c1cfec056fa9762056f215fa57f5f7d84d768de237e9faf3ec16beedae4febafaf7ebb89ba2ddfe4fd6f3d6f60d49e640ab7c8dfe6ae02b8295fd7cd808dfa3829faf5b03ba938e35db5e5499bbebffaf8ff27062d49e65f930b787137bec56fbde62c56fe2fbcdaf15c057052b6bc6c047051c24b60f6d7ad7df5ffd8114ea26e1efdf3f79ab7eae0256d7e8e0238296c0eea24ddf5f7d7fccfd6fe0fbcf357015c14adb011c147092d83db5f7d7ff60712dfc1f707357015c14adb011c147092d83dfd7ff607b82935c53ef2e0760704f3f7cb85c3879adb051c247112d87dfd8385d87c4fde6ae12b8895b61a3888e2a5b13bfb07ec38a79ab84ae2256d868e2238a96c4efec1fb0febf359a7ae123899e183d9b61a3846187efdb6077d9fb36c0ec59f66d81dfd801827cdb03bfb00d67e6714dafcdaedb01b04daef0c13304e2b5d8bacc6931497062c56bb89c417c78f107887138beb8c1c1e6083c70b8f36 0xc3e1b983cf9f1822fdf9f1f61710f571f6c1d5c8e3fb6e3a9bc115c9cf672bcf16dab97b6929990bcf67339f3c32336c76ca6cb572463195cd6c64adb19b1db29b311c847352d8cd92d99db633b66ca6cbfb23ec788dcf571ea3c35eb91cb938537bd5cacdb19b215c757252b6c847251cb4b63b64b657751ec2fb1bec8a8ae2649fb17057c4f50b83b38e2f67220e79ab92ae5256d8cd928e3a39496c9edc5363fd91f63453d42f571ea2b528d31bec7350b571d2b6c6471d1c84b63f7f8afb1a29fefb5fbd42e919e9949acca0e6a7eac6a56e29a3102d18d4b467749ae6afdf7e2a090bf79a9fab1a95b46231a8e3a5b1bbfdf7d198b6d4fccf2c6af3cd5c757212b6c747211c94b6476d19f637d8fc4eaf1e1073839a9eab8e95b63238e8e425b1fbf7fbcfb1b35a9e98ae3ede7ef2e476d8cd8f14fdfbef3e27efdf65c71797235f6799eb17dc53ef99f7cf59eae4f6ef11ca5b642fb6c9d5c9179fb8314572b303967ab987df5cddb9c1d5cee39d31c5c786605c8e6beb9b9adb35b1d1c847392d96d9bdb65b667d8f04eaa59f9a952b9095b63a3908e625b2fbfd4fd8f8cdd65b89b8999e79aa5d53895bcda2710a92ea7bfe5bf9b8a52fb7354e295256ea50a91c84b63f7fcdfea70c30a709565c88be74158f973397344a93357395cf4adb2db391cc473d2d8ed9ddfd9bf65f0e61fbd9cecf6fd939ab9eae8256d9)) (branch 30 (branch 29 0xad9e8e723a096cfefecefb362973b6e6ae7aba095b67a3a08e8a5b43bfb3becfe5cf3cf3fb27357415d14adb411d147492da3dfd9ff68713f5d0a67eba5cd5d057452b6d047451d24b68f7f67fda18556197f64ab56797283d7973030ba1db64b65b67c53ef6987d9f665ca0f3d7d99e5ccedb2cb99aba079f70719bcba3db5505d25fd5494f35a70a7d695a3a7d9f6d9eda27aba07aba478cdb553692ba67aba82f87541e5d6c353db6501d7839e1862bb1ebb3af0d38386c619586b76da8dabfcdb6b36bc13f7efbacaf13027efdf652dd997536b6573d7fb6f7cfb39199fcdf1336caef0d30cf3e0ddb2bcff79dbb6fe6ea1bddb310bc04db47f79d827e7efed0f7dc13ef26e707df5cdedb33d9c58bdeb3ef89f7ae84eb12e155cfd7379a3a27cf0a6d9d2d9d4fa5f8f0cc45ec16c36ca6d25f3fb5baeb48ccecf0d581d63ef675db29b4bb6d6c43513e2604db2bb3ecdb2bb8a7b03eb0f5f5d7e786b361b6573edc37d950483ebd6d86d95d9f67dd54713026d86d95cfbfb283a65ec8ff3ef0d5c3482526bef6b61f7d9731b0c5afb06a1fa54fb5839fb30041f7d75b8b61b653697d55db6afd947de2f05d653a47d9f704fb8a7b7b54a93de3562b76c36ca6d2efd9f7f662b567c75f377ced8e41267c7587541af64f9eb77cedbe27c909c46fcc5f3dbf4e71c5b278eb36cc6c36ca6d26d080fccf8b61b690b36c333e 0x3b70d004e2e2f8db0db48ccc5d663a45b0d2533c7e8b36c36d233343ff7cc339049f1d67c2ab987eb3b178ed83fcbeb0f8f3dbcf5e16c183c79f3ef5f3e3cb97c60eddb045d2659f0787379c5a61b3c18bcc5eba6678fe16d4b667f33ecb9ad9133ac703b1141a30a8ec1dbda627641a3062ebb40c4ed83462c9c7df1c367876bea1a4fe59b345f52c51fdf2ee710c7fd47ec18349fcc30d93c36faeec1d9dee61f5df05b5db65b6db715dd18da18d94780636863670dccdb69b65b755de18d75785b5d2b6d76da6d96dbfb7db811e047852daedb4db3f6e37076daedb6dbdf6efdbf13b063bb7b43dbcf9eddbc3bbb3bc1b6d36e01df4780bc397880f1abc99e5e53c36a47123ccba7072801e1efb05b69b815e1a715d91e718e2c38336dcfb955e318daa6f8815e06da85c895b6d36e7dc7f7336fa3ba8f025b6bee1fb81b7fb6dafb7bee2fb738d59f1300d0f876fdf0eee5df0c2f071e3cd6db4db8dbe8eea3c096da6dfedb7bedcabfd0de3cfde6ac02bb695b6d23b68eea5b73bfdffdb55162a50c30f8e5800c2edf6efdb6b89f79600fb476cf8b8b0bbabdb9e1b988b59b8bed66efcf3f33f6e2db6b0da49b8b5600f8777881dfcc5783167c70deedb71b79b7e931a1bc79f609f0ccfdb5db4c65993ebb7db6d6d3ed1db3e3cf9fbe2ecddfafedeefb3a65e86fc5f827df1766efff17d8bace6bd1594ef1766effba5) (branch 31 0x9ebba3e23da6166430f8f3766efdb6873438180ec1abf5406efeaffa680cc97332ed81dd577f32f048dc478574cbe5003c5df60bbfabfe966e1578a9b976478c63730e1cfee0577699620573216fa55e077f57fd15f6f7dc4d968e623be977f57fd0df6d7dc2dbddfd31f6e7d961600f8882a056679fd39c35317357315db4adb691db47752db9db4c3547d97f6d522aadccfe9cf58b8349c7a66ad4ab9895b65a3988eda5b6bb68afaa3ecbe34bed625c4ead1e1f4e7b5a1aa316968aeff68935f13ee9399d00d4e062f0d7e1a9105666b0b5bc73e6b68a6a86ac46a51ad4b4535677f54713a4f923dfbcd58b56a52b6a846a51ad4b5677f457d511699baeeb17e1d41ebb7fdfa316707ad4e7854453ef89f66b3368a462ce0f10fdf1769df6713527cdda762cfbe27de1501d48ebb70091c1e2ed3bfda54febba359f9202d4f11057fd38efdda3451c50dda61145ad77e93fa71dffb2d87d3949ccea9399d7d383b7e70399c39df5b81b88314581dbf3160b66b5babba8efe6af0abc495b65b66fdbcdc28e723be96cbfb71b7bb6b76dafb83ecdd9b8303982e997cda0ab9c8ede6aeeabbe95fdb4dbc8eda3be9fb35b7bb6cb07edcfb6b8730b9df6240edc0eefba6266d9abbeaf0a56dc08f0a3c496e1edb69b73edefb8229fd882bb74dad9c634c4cdb3576d5dd4adb711dd477d2dbddfdb5f6e79976fec4f674c4cdbec 0x403ba703bfc3c3f5e65bdcf6adb79b811e147892dbcdc3dfdc1c4e97f74f7b73577d5e14adb811e147892dc3dfdbdf70452efd2fee99ab80af0a56dc08f0a3c496e1efebffb811c0383d7873c38229f7c4fb3599b5fa3807078fbefbdb03c27dc53f5e2edb870e004d67e6609fb82db8d7f04f8b6e617e693f7efd9c58a5c0b9f045f0f0fb83b79e16e0c18be71371ec1f36bff7cb81cbc408bf7040f1985e48b9faf2c5cf979b30bcfb73cd6b6e46e56e647991e74b71b7237376dc7f72f0f21fbce93e1ecf357955e64adb951e6479d2dcddfdc9f72c5acb7bb7330c33cd52eaf2a56dc88f2a3cc96e5eff96fb9389e52f596d4ab9aa5d5e54adb911e547992dcbdff2df72713fb203ce9a19b66a9757252b6c847251e54b7277fcb7d91169bdf63871a25cc3f7d7273c320fdfb8bd9c1e3df33f7ded3ece086b33f61bcb225cfb8bc392087ef986dc5df6713be7ef9791b8bb6e3827cdb8bb167d9f7481e26166dc5df13dadc5b7b8a582dadc5d8b3ecfb166dc5de1bc077cfdafb6e2eea4bdd8f98f59f9133e1e4fb4431dd2fa5f9f1c38cf0e36e2796349c4cc0ffb5a086dc58cb18294975cc1f6618663ccbc977debcb17af37b81e7076f3c59f9b71d6d67d2659f4cc67f0e6822f125e5e8f7041e3cf97a76d2659f060f1d5ea338bb3d7cf347b0781ed8b13ddf6c7bc3a8f976477afed9f7875663f399dafcf7db798))))) (branch 48 (branch 40 (branch 36 (branch 34 (branch 33 0x3ef67af9fb82787565ef5f5f0cdb65bb95ef57c52b6ed6d86f047c51f24b75b76b6c378f6dd8db2ddff777de103b47f0db3d9c6282af6a3dd9d6772654f2bde95fddaddc8f723de96ebfbb1bbbba2d93375ff3bf76f3302785c4b789ec059657b51eecd5ef57c12bfbb5bbd1ee47c12cb375fdd8ddfdbcefdddf76ace2f712dcf9f2f666af6abdc95b76a3dc8f7a5badbbbbfbb3eedda7c787b387b7357b95ef4adbb91ef47c12dd6dd8ddfdfddbf772bd862c0f681eec16edbb1bb4e283d9ed38bde67df9c5e293f868add6bc3af69c5ed656ff0d15bafba2528d94e703d959d13c5ce24f7af6e1b38cef09e99ee9b0a37e9a998e11f4a02dd8f3aaf7a3e19d25b3657c55f24adbb3eef6f147c11f24b75b76346fddcde3db75bced66b36fbc3eef1e7f4d0b0553c8c767496902bd8af6a57f46b76231c8f6a7f9d6eceeb3520fbafe8d993c7ef356395ec4adbad1ec47b52dd9dfd1bf75f99fd3559a0f7d35131d98ef61d23a8917d63f3a4b4815ed57bd2b6ee47bd1f04b47377f759a907dd9f774d3cd58f57b52b6ec47b51ef4b7777f477dd9e67f4d56683df4d799c1f7ee0c5818f8a09cdfa6a0ad1ed47bd2ddddd66a41f767b3cd536af6a56dd88f6a3de96eeeff9afbb167de1d7347f9d49c80424d67dace04dc58befb79af67162f7c62f13f7c7b307d9f7499f498bc7d4dc51f078f11733da703dfcbe14ee5402d 0xdd4d97babe28f966af9abe895fde2de68f923e896eea0cf7fbc1bcfbfbcbef1e54e74b4617d35b3de0abe28f967496a32b2eaf9a57f78b7923e48f9a7ef06f2efe96fbc7698b0559747c7357c95f34afef06f247c51f34fd2cde5dfde3f786ccb9c1cd5f157c92b6f147c91f34b7977f787de34b4e9435a7b036a79e79ad1f147c92de3dfde1ecf357c55f24adbc51f247cd2de5dfde1f78f13aa4ba52218def356255f14adbc11f147c92de3dfd11f78612d4ceab1ecc4ad3cd69465f3c223b36963820acd3da313d9f6597039fe7f72b5a344539f3efb966624c57c522be51457cf3cf2fa2c57d7cfbcdbcd5f457d92b6f547d91f74b7837a37b76de5f79fdebcce07c628bfcb0ef9e1ddebdf9d4d664afa2bea95b7a23ea8fb25bc1bc9bb9bd7bfbcfef4da62fde6af7abe295b7823e28f9a5bcbbfbbbef0da754744cea6a38a36a4895ba342447bd2ddddfe6bf463cf351b5244add1a1223de96eeeff35fa3fcb0b1e628bd4b738e6a2ea3695b9a41b4244ba3eff2df9ae245f9fbcd46d4912b7468488f7a5bbbbfcd7e8f991b17ef352457bd2b6ee47bd1f14b7877fa3fbbb9242f7e79fbcd5f157cd2b6f247cd1f44b79f7f787de5c4fd7c69e1b38d7357c55f34adbc91f347d12de7dfde1f79713a93247b5a3e28f9a5bcbbfbc0be3f7053833afb83cbc263f317ece2c533ccf2f9f78700b822d69efdf35784fce0c5) (branch 35 0xda2fce0f704f6edee857137b0789823c7f67cfcfb317347f9559f2fa7d903cf0f39a6dc104f9f16e0e3ecf9f339a08b3f6769599c9ee0ff2e2c58b8bcf31fb738bee933e3febc3cf88f1f047c1e63c78b1fc41e749967c1e3f72f5f4f704183c7afafb822c47c68aaef30bec6daadd313ef0694520aa292547e4949fc82623fb616917b7668e0eaecfce7d47f750ebddab99eb1fee0e7e79d5be86fc1ccfed76f6744db0dd4afc0c7b2bf2dec918f65b7b36c37c23f231ec8fd37b27ee96f6744df3dfdaadecdb0dd5f7bfdf10119c4ecf348ef5c5d7f174d967e6dd4afc2bf295b6c37537c23d68fca4dbe3b6d8a1d937deff7545a427130f2c2b6ae7f6babb2af5a56dd48f5a3f096f7efed8fba91d9358f3ef97acdb55ba69b2cfcfed757e15f94adbe11f947e9315be7bfb57ef7fbe1674d9f1fef59f7b4db5627e38e7f6babf2afd256deedf28fc23f496f9efed5fbe3ef7c3ab9d6ed18dccdb573fb5d5eb57e12b6f747e11f94b7c77f757dee6dab97ace46bf7f6babf109857e7afd79a637115fb3c3e7b6f847e61c28fd75fc49e1f6df3d9e1d587d7deff7c1f2f5e7d9e1d4dd45f86ea15eb4f6dd5abd7ce2a66c5da202e29b667c5e6ae6abf295b7c23f28fd25be7ba1d10fb33ef8e255ff179ab9aafca56df08fca3f496f9efeccfbe079e6ae6abf295b7c23f28fd25be7bfb33ef8db433ef4d69ed27f174d9f1f 0x59f674d9d37fdd0f9344ac36d5e55a9f7f407ab0c3aa8933f3fb5d8ca97ca94615cd4adb311cd47692c7b6cf7f6ab19f97fb336569b6ab74f2b0e063de7f6bb1eab057352b6cc47351da4fdd2e5db67bfb57e3fecce66dab9fdaeab05184adcba0c239a96ccefe3ff2eb3f7d8f36d56e9cfed755828c256e5d0611cd4fdd2d99dfdabf1ff97c0cda79aab556095b1e8b04184b97efe33e3cab72b051884c2b9bd76bcd31b88af59e1b3db66239b0e1476bafca4f0f86d9ecf03f0eafcbfd987d9a2c0fe80e7df663cfdf6be3379ed598bf2306dabf407163f03ccdb576581b6ab74eac0c58b081e14536a3d3137080e1cd1f8407d299fdaed00c0d5ae6caa257692b6806cc6d947691eb4fdd2dd5dfdaad00d99f03f6c8ea236d589cd8317e94cfed76ccab5902bb4af5a56dd48f5a3f296f8edb33ed9fbaa6d62e8c6fa34db562430ac75237e832c71c8d7c62f7f6bbc55736130aed75ebf34c6e22bf2787576db28ed43851ebebf493c3e5babb3c62e11b87c3c5fb33ed9990c7131df4a66ae6abb495b6ca3b48f5a5babb68dfb33ed9d62094f7047d11e262b2898ed62fe94cb9a7dabb509857afafcf9a637115fa3c3e3b6ea47ae1c28fcf5fb49e1f4df1d9e11b86661f2d1bf6cfdd5ab1c5cd89dacd5eb57e52b6f847e51fa4b7cf6db3f757df1f4a7f35aa6c41283bd67abf31787eb0f8fa5336f8ab5902bf2afda56d)) (branch 38 (branch 37 0xf48fda3f896fbedbe7ef8fbea67e6873de0957e6afd2bf695b7d23f68fe25befbfbe7efaf33fa3a91d9f7d1d34e2fd299d5a8794d958f4ada3918f47e92df3dfed7e8ed62094cfdc149b6afd28bf67d9f63d639b1b6ab74f2c7e335ab2b524ca8555f687227ef3fb5da39a515ab57ebb5b7ca3f4311c8fdb4727ee968e724df5dfdaad1cd29594cebeaafbe66133898f83f687bcd5ab57ebb5b7ca3f4311c8fdb4725a39bebb68eaca493eaafbe756ace2e6afd2bf695b7d23f68fe25befbfbe7efafb43d7ea2cd389fb83f687bcdbe95fb57f12b6fb47f11fd4b7e77594927df5f7dc13e7ef354aabf695b7d23f68fe25befbfe53efac0c49f3d6717354aaab52b63115a8fda5bebbfe53e33ed0cd7ea5738b062eaad36d589fb83cea57f0f385ab916fb5dbea9aef557f063e95fd6fa48c7d2dbe9bf11fd18fa47f9be92df4dfbdb7d7df7f7e72fe1b6ad275859fdaf4b0f1256795b14adac11b147612dafdfd3bf586da37eed4055062a8969dab45e67803d9b6ab37b288e25e41a9f637da1ef3aa8a5294ab3ddaea1e94d3a81030da33ccda59b69ded9bfd47e1c79c41107de6a52acf76b69d4678643a362e1d2e1dac3b70ffa8fa7688b4879c4b283ef35085294add4214a33c969ded91fc3fea209d4fe812cd4214a52b7508528cf25a77bfc3fea2a7fa60d69ecfef4a1b9e7de9a841b5f4c41f78e4a579b9f750a40a 0xcf256d3a8cf236296b0edd47e7fe9de66d7d9e6a40a5295ba842946792d3bdfe7ff51b101e6a52acf256d3a8cf236296b0eff51f4e8fac7d93658b5db403439624a6a4d7ecfbda6d7c7f60e6a88550a56c022850a52ea3bfe3fc00f3fb0735442a852b6011428529751dff1fe029d7cf43ce98540cd510aa14ad80450a14a5d477fc7f809a79aa2154295b008a14294ba8eff8ff01f60e734f35442a852b6011428529751dff1fe038441e6aa15294add4214a33c969defe03f51cea0758954ffa49f2a13cd4094812b73e8408529751dfe07f3fb4f35025204adcfa10214a5d477f81fcfe079fde54f2cfbef22059ad480db55ba62299b362e59ee781f37b750d3b0149f2cf7d9fe7c363cfcfb69d6b0e66dd3dd65455599e266e98a749f0d0f1fd9f6755dc4d8a83d67d98f36d517e7dc536d5ef6f136d5ee993c4d99b6ac4969bdbcac53eccfb9b998be63ca59ba794d260af6a703d22e68b73f818e7d69ef9bcca148cccf6f33fa8ca6bb83897fe5c7c5f7ace0c5f7ef02ff9717ded2acf7068933e46a9cde73560599b4fb6ab7af0311694324a52ca2a9a4d51f92527f20a6ae39a93fd443e084a7e6bedbf9c9bdf13c4bafea4f8f72ee99d422eea4b85864ba2f6102e5d3f7ab97673bfa7fef572eea3e6a09b7ad5367f544cff85cd576abd4af8a59c45ea11a78ba2efef5f9af9c8b553c4c92bb6f55ecbd369f988e2) (branch 39 0xe6a4ea5295fd48e89d4211a14a5d477fa6fd173a07a318a93247dac37449369f744bc0359ba2ec79b4fe7f0b9aa9149d2bfa91d3213a14a5d477f07fa6c1cdb557a3195487172bded9cccfb49b4fb06bc0359b07d87ce28f3db509b281b6c59b147ebadfa318402d6d91448e369f6f5e1494dd921feeb3fa7d835532af52bfa919c45ea02a5c277f4ffdeac1fc2fce71a49f134d2a469fcfe9f5532af52bfa919c45ea02a5c277f0bf3854cd3f95ea82c26149fa53e698dc452a391498a8efea474c84f0e1429e9624f156ea3b3c1cc54fe13f4c8bd3f7d05cf108b3f7b4d9cda6d3edab9fd3ea0aa4e95fd48e9909d0a52ea3bfa7ff09fa60d66d3fd867d90569f6d5a41c9324ff4fa94c2614aba59e698dc452f391498abefea47528550e142ceb0893c20dd5f67227f14d8aefa7ff51fa99a6d3edabc7f759a93a94a57f523a842942a4ba9efe9ffd37ea31083ea53463505d132a2a6d3edaadebc7827efef53f7c7b33ec33fdd394da6d3edaadeb9151e723d54a73fb55ca28ad3d7a514aa11e95fd49f1eea1d4a14a1527ef5753dfd3ff7afe53f5038ad19e268a574d3f9a94a95257f523a942a42c4babeff51fa9252d3edebc156792c52f84c29df584f34c6e22b2872293153841f7f523a97748550e143beb0893c20ddd76723d7157849fdebfaefd4863f5ff34a546d3edebc478fefe9f0cf8f1ecdb578cdc4a3a91 0xc54da7db55bd425543cddae91decdc62f18b43fba352c0c25ff4a565995f6967f4fba9756eb94b0654a9dba94afea4f8f752ee90ed1844ba9683efe9ffbd5d4baefd5feeb89b4fb6ac0599bab52c53b4afea47748768c225a0fbfa7ff57fbae679a9629da56ee90ed1844b41f7fabfdd0679a9629da56ee90ed1844b41f7fabfdd7325993b5612130ac7f594f34c6e22b3c7849f6d1c8c7c385194eb4493c285a4fb3c5d613bf41fd1c6b4f731d9b4fb7a8584a1eece3f6967f4fab1eaca257f52341b49a3288cf25a77bfbd5a0fe8efa4e29b4fe6ac22b1e95fd48d1c8c7a3289693efe83fa3b5d68d18df7c9b4fb7af0898baf2c2520fe832c27d3eac7c261594eb3de698dc45688e452634613bdfd48f4349a3290e1467bad1a4f0a269dece47ae346107850fdeaf47d1df49cda2fc4c512dea15c718a1fda5961158f84c2b29d67bcd31b88ad11e13bdb49a3290e1467bad1a4f0a269dece47ae0be107850fdeacbfd1df49ff2814a8834966d3edabcf9f7f4fd5ce86f3ee2cd369f6d56f5d9718ca04ea8533bf96cfe9ffb5597772aab5613b5fd48cbb41a309525a03918f840a7ef568eefe9ffbd597773f15f41f1369f6d58302af3629556ab84afea465d1708c225a0fbfa7fe2be5f99b4fe6aab55c257f5232e8b846112d07dfc57cbd55aa166debdd56686ffbd5bd75559b7ae570bfe5b352c52ded6eb10b6a4b44))) (branch 44 (branch 42 (branch 41 0xca3090814fdead07dfdeacbfeaff59ef8eb55c04b0da7dbd69ea1f853f9fd3f4a07892d5d0cd133b5584847c3289a92d40d42b5052b1ff527c7fe52948f1683458549680ea15a049157081ed3f7ad3d43ec577f7ad3d43ffacf8fd9566d3edeb48a6367f4faac14b52bfa92a47c59d6209216a5d677f7afc7fe4629b4fe6ab05124afea472282485a9759dfc7fe4789e6ab05124adc8a09216a5d677f1ff914581cc259e2456734d8f1f505eed574a8aa86922c0da7fa079e20a09f663d66c78eb036f5980e8dfb3533995fcb66a9755e76ba6f5399b45e5496899412840a7ef5723dfdeae0bf96f9b8a79aa5d57895b368bc4034b82eff96f9be279aa5d57895b368bc4034b82eff96f9b49cd9a6debc25e2e6abc503ed6e0900ea4b44ca0942053f7ab91efef5796f9bfc1568691cd5f7fccaa24da7db55bd784bed8be79e579b7c81c5089411fcfbfbd5e599b72314da7c297db51e1acaf21757dd5dbcb3374f8376d3eea6f898feeae26dabb25fb79636f5fbd5bd474b9edf3d7d9f67c4fba6371365786dece5fbfbdbf2fecdedef99f7c091ec27db9241336d56f5ef8c537a17f407ea7f05d03a23a03b3f7c7de208db55bd78f6ab2838a6efef564629b6ae40dd5d27c34f404735fdebdb8273706a1bdd8e003cfb70555bc4d04d91fbd789d3543cf46dee2d207dda29f63cfb8a7b7ef5dadea7c66bd1de342ac8dbe9d 0x5bd1dfdf5fab8a40de8fe6bbe2536f477ccfb36f53cdedc11722cdace46cfd1a564debb737b5d5e6e5f5e7c5e5b156f439228e69f6d56e96f5648097ceae3813f1ff4ffc979ed8ab8da48b9d2179dfe9fed63af33a43f3bcdcd70ecc1b0f8ede11a6bf7dcdceac39de44fecbccff1ebac873bc15ac3cc7c51d22bf30f8eb82baa2d1f1173a9de775c8f5a92948a0fe7166f1db2270783c66ae3e923f37c7cfdff5c1d707bd6bacf73b83227f9f9c15c8d51d18ba29ceff437e7e0af1968a0fba4cb3e6f1160ed0644ff19bb79f9f9c1f7ef9f6b3a638b4f6eb1e6722b646f9c8ad3c4353bfc947f10a70cc1c66e4187229a49592ace453496722381333914df537ecfeecf8cfd5bcb38644e1b30e3da7db55ba5bd5927965fe7bea3fb6ff96eeaf43d48c1176722a6af43c72262918229baca7d9869f6f564aa959fdfdebf2514d9871edaac93cb7f1bbf98f92e3595e26296663bccd98ef1951d6a6cc38f6d5796efe6369b31deda27a31962cd98efe601a85d6ccbe21cd3661b55e5bf8ddfcc60a0fa98d18c2ad0d98efe60d98ef33663bf98c1331e6edde58c2b4366192fe377f31b4d98efe6079b31daf8e609b30e3d92fe377f31f25827b4d9871ecdff1bbf981f521b281831fac79b30f21dfcc4daddb28183a4868c6366192eca1d9864bbda6cc38f6e9649e5ba8f1569fcb2ff96fd8f7f74bdc3a3cd9871ed3ec90bf) (branch 43 0xd8f714d9864bb166cc38ffd8f66cc38f69f6d564bbee695ab4dbb67724187d5e713111661a7db57bec89347bbe0899b30e3da7d9217deba09a31a09f6bceb56b6604d9871ed3ffb1ef1241d53e8c6827d945b30d3ef2dfb1ed66cc38f0c78b1e0e75bf463188588f3742ebb8c977fb1fb578cd0da5669b493b3e3fb1fb5459b48fec41ac97ddcd369b794fd8eb368bfd89fec5b547499b30e3da7dbd454af3060fd87dfcc7d3ff7abca152b30d3edaadd3f61f7f4ffdd336a6789889b30daadd3df6459b900306cc38f69f6d56f5efe63e9f826d3fd9b31d87593d18d04fb8a6cc762cd9871ed3fdfcc625c1a8dd18d04fb8a7dc53663b5cd0c41866d34e81bb3ec3fba5ba669b30d3edaac97dc5dfcc7d3ff6afc9713661a7db55bd592efed5e745bdd813661b55bd7b826dabdeb3661b55ba7bfb5789b30dabdf30e0f33661ba5bd7bfbd733663b3166cc34fb6af7f31f4fc53663be26cc77acda09b4db47ef58a6d2ec67dea19b6a37a866cc38f69f6e96f55ff2ddfcc7dd3f7af33661ba5bd45f7f31f74edace7bb602031768f174b6d6cdb4d986e96f564bbf98fbd4d98ec7d557bb56a692cddab94ce88ea6a06b3fc4c516cc77c4d98ed704dbd62d5d6bcb073e3cf8e609b30e3da7db55bd592796fe8efe63e9ffbd7e4b89b30daaf677ccd98ef5cd3661b57b59b31dc13ef6469b30deac97f477f31f7a9b31d8fa9cf 0x761e6cc38f649e43bf98f92827dc5a84d916d14d986d5efe638d3df645b4da0feec2e81713453663be26cc76e3f99b31db4facd9871ed3edaadd2deac93cb77f4ffdabf74fdebcca25986e9796fd8fe1bb0ca519871ecdfec7bc6cadca8da51addac9fe1b192d91e6cc37abcb7d87f86ec29d3661a7de43ec3ec13663ec3ef19ca08a8a90690f3694794fc30b1e522cc325f717e1bb8a6cc7dc5d8252acc7dc5dd4934a694ebb9fc32cdef6b66be68870ef2c724448bd91792658def6b6796fe44def6b66be796faecdad9af9a23edcd66f7b4418744343919e66f7b5b35f3443873290796fe5b69493cb7f2d8c97f2de5266f0b30e3da7db55ba5bd59270cf366f0b8f6f5649c36c973661b55ba5c33cdc51e6d3edaaf37062fb1f4d6e2659b4fb6ab74c13d799b6a950330f5e66cc34fb6ac5166f37ec59b4fbcdc170c936e95d2db4630f16f36d3e3cde171edd2deae19e6e69c8f29a6f0b8f79b3371fae981a318de13785c7b74cdacc7131bc2e3dba459bc2e3de6c1ab2d18c99bcd6e3e6860cd58b6e96d59a6f0b30e3da7dbd59279bd6b920759bc2e3da7ce493e26f0b8f69fe61d57e8c63784de171ed3edebae8af131463c2d3edeb99bc2cc38f31751da318de14ebdab69f6e9d5326f0b30e3da7db55920f8f13661a7db54db5433785a7db557ccde169f6d56f564b6e32cc953ce1c09bc2cc38f6d56e96f570dc4)) (branch 46 (branch 45 0xd986d570dccdb54f69bc2cc374b7a8fa8bf76acfb485d4671319bc26f0a4de171ed3edaadd2deae18a5dc7b8683eeb33a6fca81e171ed3ee18e462151bc2e3da7db55c30b83162c5e334de169f1666dab5ada4dd215440adf74e567d3299faeb33e3fc52bf7cd3ee990cfe3371989baf5fa99a19e3f42743853299f599f1ffbd35fba19e3f4e6f1fa6533eb33e3f173e3ef8fb8332a82ada6409f858eb8befdd2219f597138f045d2704fcda735d6659e0d39d9fc2c9b2388f69c1d680f759713bcc834333fd56c2f9f31fcadc7ed69c1ebe6bda2e2eabc0e99027069cacfe00882b44bcc841eb30f1a1acf7990c1f60d10cfdb801a199fd38f9d384cf3ee2eba4cb2ea1b3fd60d17e77a379fd6659c1835099fd3219faf3a4f33c1a2d9f83147e7b41586c58b8bb79fb8ade63f5a68ae7f598cfd21f149f1e7ede5f8eb068de7f598cfc383176ebf749cf1fda1edf74e8d9e8db43f714307dd40e7e0d11cfde67587ec307d9bccb0edcbba61e1993304fd4d6ca8f6182c3aab115b8179b0eaa855725708c63515a8ae4c22d8dede6610f08cf663a6b654060b0eaac456e05e6c3aaa155c95c2318d456a2b9308b637b799843c233d9f29a055508accd55aaae4ae116c6a2b115c9843b1bdbccc2321166a9a3f61e551db0fb4fdfbec13ef31e09f67d8f3da1bccad289aee1cc8ff5343cc302a0ab32ad02b95639959483516c 0xba17ca005bf7d82cb2ade86dd9170306e0b6709555750b102ab0408a5709084bb168ac458a6119096643b843c236117b4c302a0ab32ad02b95639959483516cb302dfbec165956f436ec8b8183705b3102aaaea16205560922958810102ec5a2b116291018205990ec403880d10161541e6aac556a56c622b515c9637b845c230ab33556888c2abbab1f3488f622cf043b63515c22c28b1eac927822c877a608464234135a2b515c9637b846603870479fbf5500aab515d9aac556495c2359145722c9308c647b61e12108df609ad1508ad4b19dc21fdfb1e7b765402aad45766ab155925708d64515c8b24c23191ed878484234135a2a115a9633b843f2a81691e6b04fdac0ad3f55db2c47e6b3ed16422c28b6eadd2781b82cc6b2bde9821223c383ee0571e6ab2111855b756fe6911ec459e0b76caa2d8458516fd5c24f05d96ef4c109184afbe704f35592ad92b65516c8b74b2ddc24612becf35592ad92b65516c8b74b2ddc24612becf35592ad92b65516c8b74b2ddc24612a7e6693630cfdf3dbeab76f31faaca098bf56dc7d5bf0b8e7c2f39800bd8fcd96702a04a0a95b844054074b86ed956599b8606184f663ada68eb7e79e6cb2add57895b368bc4024b81ed9584b426fd9f1e16dcf355baaf12b66d1788049703db2b09684ded3cd56cab74ad9645ba2f12cdf709584b2cfbf33e33665b71e6ab73f6795e76c) (branch 47 0xd9f7a601e7efdf67dfbe260f6cb2d28b7ee12c3fdf1c6626d063f40a704fdad16e8bc4b37dc25b69e6ab755e256cda2f10092e07b84b426fd827cd68b745e259bee12db4f355baaf12b66d1788049703dc25a137ecf355b888c2af3a05e6911ec459e207b66d10a22c28bce8124f102cdf7a6084b43890e620cd3f79e6a8555ba56cb22dd178966fb871212dec7d4b791733cd50aab74ad9645ba2f12cdf70e2425bdfb9a7b45e6a8555ba56cb22dd178966fb871212c3ea6b4e1733cd50aab74ad9645ba2f12cdf70e2425b942ecb7f734f6e6abc5024adc0a01202a5c27709b86066a4d7b4fbf7c79c1f33f7efdfb33f7efccf6ed3da3ccfdc1d97998f1fcc7cd179827c47ed1f078840a09fbe22fd05e3cc507e0239e7e84e21a60cf79b84716a18a1bdadc238c40d191081ce212e21c6f6e11c3388862e18cf663c5f20bb6607e79b86507509ed6e210246422063844b84717db84861a188d417698bcd41d4252b7108128189717dc30d0c4733e39a83a84a56e210250312e2fb861a188498b3f41f3ef4c0e18dc30a0e9edc37b3e39f20fb6609cdc4284a86256e2d0310352e33b70d0c44317b4f8f1e39a83a84a56e210250312e2fb861a1881f515aa2f507e3b4f809142f10def111e83e737df1ef4c0e18e68b70ce1969da80fdc30d37df1c11f7a839f3e39a84a86256e2d0310352e33b862218be3cf50939b34f8f 0x3d432809fbdc2475c13f7ea8b8e6c0aa894352b71881a81c971bdc20618cf663f3551286a56e310350392e37b840c319b4f3551286a56e310350392e37b840c319ccf3551286a56e310350392e37b840c319ecd68a240d4b8cee10334fdafbf70789e6aa250d4adc6206a0725c6f708186326d00f22f7cf6e6b16050c0a23f4378fa1d44684e0780ff7b088fcc7adc690e41571c9718e39ca779c302e3a18df67cdc0ec1a3f5e798f590e40f7189718e3bb8605c6431bcf69acfb40d116140ee87a4f11ce37bd30431863f359f681a22c2884e8724f11af0f7a608630d67dfb5e207d420434c7b81cd43943d2b71c81e82a9729dc3030c6c31dacf9e6a1ca1e95b8e40f4154b94ec4234423b69f1cd43943d2b71c81e82a9729d884688470f3e39a87287a56e3903d0552e53b863618ed74cc11f3da10eda7c07e6a2aa2e95b964174184b97edc743290cb2cfbf334f1e788de3cf11bb66f31f366c13f439c0f01f9a8aa8ba56e5905d0612e35cbf70c0b8e8652196f66e0760ecd43d4552b72882a82e972ddc302e3618e8653187df1d704dc088a073542287256e3503903d2e3bb8606a2fb161c30c6fb37022281cd508a1c95b8d40e40f4b8eee181a8bec5870c31a1d0f3f4d83c7df3f70479b81e1099aac14312b71681881c971bdc302f0c23e18b9a508e0785866a18a1c95b8d40e40f4b8eee18163e18b8637d8fac3a)))) (branch 56 (branch 52 (branch 50 (branch 49 0x24669b81ca1179aac14312b71681881c971bdc302f0c23e18bf734f35422ac12b63d1608189717dc38611f0c09fbdb9b03e50863e6bcc73dbee6f0a2e6f30c8b81600dc0cd3d7ef8b8149a591d704f9bcc301cfd9f3798603999fb4fbe6e0413798645c0fb827cf6fb1fc7dcdf7b41f7047cdf56100673cc5878239cdd61822c78346fcdbb3703caf07f1e23c87721f376ed79878422b30bf3798e7983cf3dbb478f9b00c6d58f9b375ec323f8cde06b9c1db00df3d7c8e71dbb47eb9baf8ed9bac8ef7079f3daf0a8f278f3dc7d98888369c043cfdfa459eb091e494459709302a4f8a4cc2500a9488f65fb92a03740e85d380a094e4a8056a58329715222cb92692a90b7156baa8e5001777d82e81d6a975555d90bc65562b737430d34358a4f5502052910a51acba933a186921ab86b9d469974224ba086a61ad743dc3450d3c34ce975213808a023cd4954986b2ea4ee974cba1325d0ba274bdc348e9b9cd4cd3808b35235251acba933a4d32e84a9742e93b8689d2ace0f70608488f9c047312c1cdd22932938d65d4a1d369974274ba2748e9bb8695d3e283521a4208f59e6a46a4a3597526749a65d0952e93b8689d2cd59fb83dc13ef4c1060808cf525526749a65d0952e93b74b8a1092d030f9f7a6059c13742e8bb86821a4d66e87b868330cdd1770d26609c182e860f707df383ce6fbe7b42a43988733ed48844 0x6148fa4b1db2e35975263c525e5dd16997423e92a4f1418a4740e8bbd304342e9759e6a422230a45d238ed971acba929e28af2ee874cba11748d278a2743de9821a07487de9800427e91415233c50de5dd0e997422e92a4f148e87bd303a20915050f9f7a6059b06e83bd30434219ba0ef4c10d0e609b07de983652067ea9b35215221acba91ba1d32e8449615d0f70d03a22a6ccfb5211118522e91c76cb8d65d494f145797743a65d08ba4693c513a1ef4c10d03a4d679a90a910d65d48dd0e9974224ba1ee1a0745ccfbd302c339bd9f7a60d619f7a60d88413f7ee022523743a65d0892e87b7458067efdc1cd488446148fa4b1db2e35975263c525e5dd16997423e92a4f148e8bbd304342e942454658e7de9835826abad32e8469745db32b3ef9cd0769ba0ef4c10d0eb3ef4c0b0cd83ef55245381743797f608e4389fcd48948c6b2ea4ae81d169974234b32e81d1770d0ba4c65e0f83a605d66b839aaf85e0cf7a606659d3e63d995214e0e8b84ce99716945d767dba03e63d9d6662ed38175eaf81521422cd48d4946b2ea4d0d0ba4d32e84496659d8681d0f70d13a559fbee0c1dab3ee6c53f575076e6abe5211acba913a0d32e8429665d07709d7438cbc1f07917462afb3c1dda7dacc59b33cc7fb831567ce0f67de98209ed17ee0cd831619f0aea29c0be1bcbf2bf808612fef65c4dcd9e740cba912918d65d) (branch 51 0x4959e745a65d17e96759767bb7410d0ba4c65e05c783f0e5f69c0bee57f9b3acf2af957e359750067b4cba2fd2cf7709d67f99e6abe55f8d65d4019ed32e8bf4b3ddc2759f55f1cdf57fdb3d99f66ce8abe4fb5e997ed9d55f1fbe7b605ffb140307bb6799f3f7de98079f799f3817fdb3dacd9d157ebd32e982b84ec875003bcfb678fde0bcd16ceb3f807b2e229fabe817f9b3ca00a423597522675d0699745f259ded9e84fba13817d3605fcdccf07707bb6759e55f088c2affa011db2e35975213c1fbcbb3da65d17fd0049e0fb3dde98213ae80fdc0bed57fa800bcf35e6783fdb3ea422230a45d238ed971acba929e28af2ee874cba11748d278a2743de9819d67e1a0748abe3d700076cf9f7a60ccf5f6936745e0eaeb5783d65cfdaa2e9f67ed679aaf84461403a431db2e35975223c505e5d9fd32e801d2149e2819fef4c109d743ee2cde707c404dac7f228a7060c1ef4c07de980fbd300bdbafde7062811114f95f519a31fa0106a4107a80a88b3b079b80d32e8be4b3bd9b3ee4319783e34c3973f515b557c78d37977a74cba22ba0093c1f7a7bd3033a6cceb5451c85ef2f097d32e8bee8024f07d9def4c0f4a228f9b323fabee79e0e9f35f67d9b32b3337a70676c530e8c8683cd514abe1acba80410d9dd32e8be4b3bdc1874b3e3cfde515043cd99cd57c2230ab9e80476cb8d65d404e42f83f79784bb31 0xa65d171d5ca4f06197ef4c0f4c275c02228fdb3302e33c1759b330433664fdbd3ec7d08feb8a7de98028aa147ef707c41acd99caa7bd303107de980fbd3044a9598b83ed83665e3f70ea8749c1f6c1c1ef4c1acfdb33dc3a83cfdc10cfdb06f1fb8748f3ec1ce082705836660f63cfb6660f3dbee6ed378fde9821d2b0cd99ee09f609f7a6059b06f1fbd301f7a601e09f6b9a6c1b33dc3a813ecf6cd3ec359fbf6ccbc7ee1d27de9835fb83b567efbd67deb1eb3f7deb3ee6acfbd30066f1fbd3043a413667bd30448af7cf6b9fdb047c183b66c18eb2fb47f3d7063acbf3dbe7b60e32f597ac7bda1c1acb95b6879fbe7ee0ee8b71ee7f655cd38171eae6b2e86f57c0b2ea0080383f904d2794406b2ea230c038fd32e802cba59784fb80ed976619d706e4229fb0c0b8114f657205f28008b2e40643a808229e00877d82e3d4428edd904461dc47e57d0c1e93ca082100359750184fc320e0f4cba00261310c7b3fdc25d9d7018cb826ab8d32e8b94b31db2eb3ecfbd307b3817102e605f40000b2ea02809910d2794446b2ea410c1b90d32e80898601c1f6cbb30ceb3ee3dcfa2e0fab93c180d66b33e7cfdf365f9f3f571cce05cd18e1d0c0be114f6400002a0822cb9109201044453c020efb059882e7d482a02ec842320313f901864349e511108f1acba8843070d0390d32e808984fc33ee0fb6620c275c038fe5733)) (branch 54 (branch 53 0x4fd82abe400c80e93ca08359751084fb83d32e800984eb3fdb8071e8be314033c1f316b36766f99fbacbc0cfdc5c173a9d81ecb8d67c2fa000f7e80fa0907220e0349e5111acba90390d32e822967dc876ceb3ee01c1b8f73f81504e25f44000a80a02644349e5111acba904306e434cba0226180707db3acfb8f73f14f2bed2794006b2ea02cfe9974004b3fdb3ae0157c7045f704fdfbee083e67ef9b3a99a09f3e7078c5d67eafaa7a07900d2794046b2ea08e034cba00a59df6e03b67dc1acfdf7c78eb59fbef5aaf8c5f9f7a6007ccc1674183ee2f2bed400fde40749e5041acba88383d32e8089707db8071f597a6f99fbe3c75acfdd4f40fb827d9f7a609a7de981679d4f40d40769c727b7ac1f13d30271c41f910b9e14478ebe7cf11fdd65e0b53d05706e3dc840087e27a210872f9118bdd4f415c845e6188ecbf38a71c9edebee19eec13ef51138e4f6f5e3178f67de98033f13dc7241dd4f415cfe0be24399cc23e9076e41cffb0cfbcf69c0231789e243bd306b827c7bce2ed38e4f6f5f7c7df67de980fbd306d0ce393dbd7bda7de9835ed3f13d108f3cfdf6e4229c33dd8679118bcfcfcfbd30390e67911edc87be3b4fbe7b76e67ee2f7d11edc87be7acfb0cfbd32f04fb0cfbf7cf3d32e0fbe7062ec2284071ccbef5f1978ae03a42e02b2f05ecf1418803ecfc65f9f6bac81fa18059c732fbd7c65e248 0xb803c642480f7ccf3ac8f911f38602048a4fc65e2b805d4ff13e2039acfb5d653b38149c5e524938e65f7ac565fbeccfb3f717bd7ee0ace3997deb14fdfbd52a7150805afb090a4e28a459e28629f6b31759764e32814a9f8cbb8014893cfdf6e879eb4c59a98bc53ae6a111f8cbae29f7ae9b023011a4fc65fa4b9e2917ef19059f8cbfbc6503a381facba7552bece3997deb1597e57bdc25d9cc64033e7dfabdc643dc14aea481f0c07be6bce180e44d2715e53dcd5d673be218035a2776253e66cbb80721cfdc1e66c53c89ba03745ed26c53807206ba9507b903f334d6b059fb83ee0f28cf7062f9ed8bb62c1e3597af4092e3b62c58b9ed9bafdc18abdb17191dc59a7c721d67011fbf49a0d65d0c0271759781f3c94693ca52359752a751a65d0a52e95d476e89d2ba682e9dd4c0467113444f54a8388a0152942ac95e93ca58359752d86a5d5e99742a4ba674f0d43a9edd2ba68ae9dd53ac8a75a8b20a93213e4a349e5291acba95434cea34cba13a61a574dde9a9d3ba9f6701345809e2c051160298b92ad2794ac6b2ea58eab4cba15a5d3ba8755dba574cea5d5d6ae7ac516c46a4c7045f704fbe27efdf7b7ccc1160f3ad52574a0a4f4d5b1341e7ee0e356df0a7f7b4e0278b01445aa6e21aa7e21054a50ab257a4f2960d65d4b61a9757a65d0a930d43a9edd33a73d353aa759ce975e2306973f95b13eb383e) (branch 55 0x9464a749e52a1acba95ba9d32e854974eea7b750eabccc5e9ab9fb83ceb3be45ee0f99a6b2f03f7078f3a9c818e9e0ce0288b014fbd4aa0fb8353d03f4ae08bc96418ba4f2968d65d4b9d4bacd32e85a9750eb3b74eea60baa756eb714104ea83ddc5ea51597e2aacb8ac5e4a749e52a1acba95ba9d32e8549753dd6a82ba7d353a87555a8fd14f8e4a749e52a1acba95ba9d32e8549753dba8755c68779baabcc5c1c94f6ea20293ee29fbf7dd4f691bc5418bcfbda6c70aaf4f6c77317076855f14fd29d8a84597d4ae8f70a657eea5d5693ca58359752d750eaf4cba1625d5f6ea1d4baa679d6632fe32e7de98225facf253dba83ee2a4d9e1783cbaca83fc65f6f85586a9631795ff7a6067a0f13ef3317dfb8293795167daeb196e2fdc1d90e19ea9683eafe0e4a749e52a1acba95ba9d32e8549753dbcab3cea1d5565ea3cfdc1e758be441acfd4354f40ea7a07afb78a753d03ef4c104fb286ef4c1c4fdf78c5d704fbd304559f753d031d0cb38e4f6f583e27bca5bdf0bfda1e32be7e52d73de4a7bbcbf759782d4f4159e79575104e24b71c6573ef38bce29f1ee29f1e3efdf67de980fbd30067e27b3d92dec1873bdbca9f7a60db99c1e3df52ddbca9edd32fded0cf8f7a65e2fb838d5025967e27b8817fe4a7bbcbf753d05679d41817f9f6cf45da0ae25facfc4f7b867b2535ab89fba9e82ba80cfc4f7becfb0 0xd67d86b38e4f6f5f7c79f714fdfbefdc5c502c33e0a76830e77bd303a8f7b73d32e7e7b14ace393dbd75ea55dfb75314fdfbec13ef5867cfbe7ec1317dfb828543ce3997debe32fe27bc6aee0bc5e95bc50eb2f05ecf1558d50159f8cbeb795e963cad65e0a78abf13db6b2ec58a7e32fe27bc6a6399e5f8cbedf0aeda71ccbef5f197f1a8379defb3f615f9f8d5c5609f8cbf1f4b33c55e0f027e32fe279e7578cef13f61d1a0fed38e65f7af8cbf8d5af89fba9ef22e7453c8a1d58c51f04fc65fbee2d41681e167d827e27bb3dbe163b4fb3efd5aace3997deaf3bdc39de271ccbef579dee0ed05671ccbef5f13cf3bdf13ef8acfbf13c18f3f13de3577df714fc4f78d4c77befc65f6f8591f8d5dbcef7ded3f1a8f9d42fdcf31e7e27bbdbe16753c7e5d6e3f731d1e71ccbef5f197ad42b8717b8715671ccbef5f197e177b61d4f14c5f1e7cf9ed1fec1c1aac4f253f19738e65f7af8cb8fda7e32e7b4fc65c79c732fbd7c65de2c38b8d5073adfa708fdedce1c5f2851e7076f8cbbcebc57538d504de55d4f89edbe16a66e81d4ede3160f3c549bcea240dd03ceba935d4883f599bcea6811f8e0fbda9062c5e3b6a885f5aa63b7dc5e7ce04b7ba93e748b17197e3b79edacbd7a3ad5b7dc5e7cf9fbf2a3e23eb2e59dd76daaf30c54c990ce392bbd4555fbf12b59781fb8bb72bfd27940c6b2ea0ce0b4cba01a58a70))) (branch 60 (branch 58 (branch 57 0x5d88e95a95829b3ce160559c72577ac4bfe3e256203e3906d2794486b2ea28e474cba09259e704e47b11d2b52b0570ae4e29f895a952ce57fa4f2818d65d419c169974034b82eea560acf385ad5a07ab51fab57378f8a71c95debc7c4af0bfe7903d2794186b2ea24e174cba0325c2f623a56a560acf382722f2fb4eb2f03caff49e5031acba83382d32e8069705db3ce147fabf38e4aef5cf6e40f49e5061acba89385d32e80c970bd88e95704e46a579eb02879d65e07062e556b8317bd303147b45b142aad383ddb15b7383cf3c4a8ff17ef5432bec79c72577a8aab817f168570fe557a4f2818d65d419c169974034b82ec474ab3cc53857ab6d337c560c1a65fe57f541a84528eab0ce392bbd7dc0bf8b903d2794146b2ea0ce134cba02a5c276cf38270b14e392bbd7de57fa4f2818d65d415c169974034b82ed9e709b76f3cf6d2abc8bdc131b95d256a6e0732fc138e6adebe357895f717803c4f679fb505a1c2b705a65d0192e09c2f752b057098cc4138e6adebe35565c57903d2794146b2ea0ce134cba02a5c276e09c2d4a9fa808af69e545a4f2818d65d415c169974034b82ed817086aa23f12bb73c81f984160f6e09c2453ef89f799f7c4fb3ef8e7db02a069c421c2074cba7a0a80d9e213b7047b43605c2c4a204fc6af12a103a9e15a73505a1c2b705a65d15e963bba9582b82708aaf3f12be79e40fcc2 0xa3fb704e138e40cfb4053cd8e0830fdb9e217039759e07acdc11e66c7384f13c0acfc4af63cfb1fe2d01e3b4f29fd27955e359750363b4cba2bd2c776f3ce08c29f59a7bf63d69cabf19eecd8ea9e81cc9f59c1e21c10abf987e81e416a5457df906ec1bcbf6c738470b02bcfceaab90aa28b9d9f7a608a7c7b8a7efb3ef4c1b4e0d6a15c1efd827de07027c6b50afb04e0ed84f7bef69f63f3382187d57f6c7733f7a65fb0cfb17b4fbda7ef4cbf619f7a65e2edc4ac4af59f10028a0d803884edc2385da75ab89fb04e103d8f3ecf20bdf6e11e5c159f63832cc3085f6e2a29fbec37abdc1982d271ccbef5f197f13de257b79ee893cf547dbab2f05ece375624719e827e256a0f8fbb8b59ad03d47b5529c53f197f6f3ddbcb9f8cbf67ded38e65f7af8cbf89ead42bec13f13de257b79e84f778cc6d384f775973f2eb41f8fbaddd130e78c744c32af3cb3c68933cf4439ec4ac48949f8cbf89ef12ac0b1ddb1d59782f6781c09f89ef12ac0b1d081eeb2fd9cbac9f671b8459bcbf89e1fe114f50e8f49f89507beccfb8a7d9f30566f50293f12bcfda413f12bdb3ddaccc5f31d28938e65f7af8cbf8953132a7e32fee28753ddf0bad9df0f56da09e450caf946cd3da3c7f8cbf89ef1a99e79e7158958a7e35302c73d1e2787f8543d43ccfc65fc6a7987b9eadb4daf150c5820af1147e32ecf2227d9f89e798835b7f) (branch 59 0x2819a7e27bc6a79e8a7e3531de2787f8561f8d553c7e4d67cfdce6479fbf63fc2bf6d25b55f0b8314ef51deaf752b318a77aa2f138ee5c271dcadef2fb26fdc18be7146f2f0698bce1c60c752b147d6cbb565ebd07dd2e3f022d6c2cc752b179d4ad607fb071989bba81ba59160d97741aa88138e6adeacd7895f06b35526997452a6b227f613ba9582b070290e39ab7ab35952e93caaf1acbaac98ed32e8af4b1ddb08c8c5366b2a5d27955e359755931da65d15e963bb61191a95d03d52a7ea95e6bf06a29c7356f566bc4ae54ba4f2abc6b2eab263b4cba2bd35913fb1ddd4ac1584647197797ad47eda71cd5bd72a5d27955e359755931da65d15e9ac89fd8eed84647df159f67de98369e54ba4f2abc6b2eab263b4cba2bd2c776c232353c7e1fef00d67d8f3e7952693caa51acbaabd84d32e8a54b09db06c73d5c4f2a4d27954a3597557b09a65d14a9613b60d8ee67952693caa51acbaabd84d32e8a54b09db06c74d359a7aa4452e7807d9b343f361306b68271cd5bd5549a65d14a9f6c276c1c538e6adeb952693caa51acbaabd84d32e8a54fb613b60d8ec65d67dcd1e09c7356f55526997452a584ed839b37c2d1caf80d09af734e39ab7ae7952693caa51acbaa9d84d32e8a54b09db06c3395e5487952e93caa71acbaabd86d32e8a74b0ddb08c76d3ca9749e5538d65d55ec36997453a586ed8463bf3c3e9d 0xde33597d127a4ac1aa3fcaacbea6a9b40fa67f2be254c6f569aaa6606549e0d4dd62f689340a6134b34d6438f858bc011f8d53634d51a15a7b15238023f1aa6a7b38d358c81eb83166c92b364958d95a9515f7aa47cce8d17bc65fc4f789560f00cce8d296365535963f1d1a52c6cad6ee858d95c1a83e674694b52b0360f00d3596ece8d958a6c1c6cac53a34a560e36566f84b395f1aa69d1a52f89560e3655cafbacb9507d3c3c671abcf4d552b03acd4a7747b7ab81665e75e60a5ea54bcf3fe0d56a81c6eaacaca774cb24c03c7679815440275a8bcf57835afbd371d6a52bd5de98369bd5dfb3ef4c01bcf9bd5e0d77a60d374d3ad4a5f06bbd37625789fbef304fc1ae3b7bd3069bb6cd3ecfc1aef4c008f3ad4a5f06ab2329ef4ddc4eb5296b2329ee69f67de980137abc1ad7de98229f7a60ac8ca6b5ca77417b588700f15e79e3aa18ea78bcf3ef73cc46e5f69d4f296b2f038dcb9e63cea794b59781c6e5ccdeea9781d6994ee8879b720ea5c530743e53ba39e49e1748f11ec79079678bea12042f3ca1a32685c66545c665419376df30c19373dbac59c5a2dd17bded8bbe97fe1341fa2f7c8247838dd19d5be413d9bcfbdcf6e36ef9049c638bbade7ce6c7257716bdef73da7ae2efde1b958bac3df26079fdf209df20939bbf5f2869bac5e7bf68f37b85f18bb77c82758f72bbe413267c7c5dfbe413af9f1)) (branch 62 (branch 61 0xdbb78ed17be4dc6f6f1cf6c93dc7987166f618be61c77eadf20938c7176087be496927a4dd26624c7d7c79ef3cd60e7cf7c93dba1a41324f49aa4cc6f904c9aa4052607978e6ddba21804370867c40d084a886a10cb88c46fa9129295267166869041db166f30eb84a6c3e2887d7c6bf2773d3c3e28870628870f9a73e394bf1e7362ae24e08ff993d5ea394f8b450f113c2a2d546bcf3ea900a5c01da3f5f9d7a3854fcf6ebec5546020f9b5e86054ed1e1d7f9ecaab01f68f1f375a78d79f8aafec1c02e1655f93b5cd5e04e62acc7cd072b7c129bac58bc041f3415e0b6bc6783cf022b8c64c972b3792f1929fccb71d71a7157457e3fa035efd7c1f320590420b105e0cd7bf79101fb488d7e7dcf3c40d7bf6c243f3c4057e8def121a88e0b43e6143cf4f7ebb3722fa714628f2a36d17ef80765fd4073d101ce37edcc5ec429d88c789e22fd24a93e6acf7c5092e2421e4ab3a8ae94db39e90f48590ac9663253e4aa4169514b43eea40dd2485faf7ec85cdaa9e4daea3d75fa74fb11afac3d3ed928af87509c9b897405879edd3877e4a252dc456baea10f1015fa6648a0f1015d3b0fc97564979592fb43c64a7c949157e6d7f9baebb924249142fc5607557c9a75d3a7361ea5878c94f923aeb7d8c34fd3114cabf4889e133c5846fef589fd34179f4d406c3c7c592ca4b1e9929bcd8dfaf11f5fc6c5c96a27f4da4b 0x692c84fd8cdd7cff530a91b84c2555cced3e4dcc79e2c3a622fc9c139afcfa39d4defbc5c04e6a8ae18af87ea77558cc3c165e9efd765a9e69c9ee2cf31cd2ac39ea63143e335d7bf0e7f344f1179a35cb018b40dd1e9d6024c5f24654c9712579351e1839861e63b03561cf5251c97d7d49065162d35d1e515750875fa643aa04f62d812bfc58dfae9d0490e2c6440038bc879231fa792e2fc9724c716bad227e9c3afd333d1c94725c495e39969fb09b0ca313fac1021c96bda9b6b0c4feb0725a89e39b3b19f84caa3c3557374d442ac199a7e9d4cc26b9a0616afae98b187961b08192c5182a402d16ac08cbe0eacd3c0822c9a672212fc9724ff0820d9206ae3c534e0d7e959d01220244249633306f24379286af4e0d20cec1f7e325592e2f13e6bc978c97eb9a0a7e02cab70f55cde025f57cc8f2715081a0f20a33255925e55506865943fc95eba25d917d183196432e45d40f35281521171a9d3c90de4a1ad765a75c6fd6f25e325facfd83b99fe4b6af43d0f097424aa829422ea4232cb1590f098bc90de4a1a276ba7523184a37f7e325592e2f92883792f192fc57e8ff7cec27f90ba830d55b8980090d9291d4006a90222195b88a87e406a5b9aaaef9b8f04a8f7b562d6483459d5486aaa84d8a287817ef24379286ce181efc5af60bc978c97ed3e80fa099e55fd190d55b07aa0eec8baa970d55e078641e0f) (branch 63 0x6409e4bc64bf49fbffc27e83e4a7ea93864e1ba850b0c069d7f90fdc7d09facfd17ccbc94fd127097864618f86b93f2dfaffd8feaff15f3cf257e54998de6f959d118a4fe65b8eb8d38aba2bf1fd01aefabe0f9904c8290bd843066baefc888fda6389679e20ebabf6141f9e202bf46f7891d44b05a1f30b9e7a7bf5d9b918d38a4347951b410765fd4073d101ce37edcc5ec469d890789e22fdd4b73567bc7cd092e2461e4ab3a8fe94db39e90f48590ac967c8d48ad2a3d687dd489ba491bf5d679109b553ca15d47aebf4e9f6235f587a7db251df0ea2b9431408170f3dba70efc946a5b88fd75d421e202bf4cc91e1e202ba761f92e3be7f23247df9baebaee491924d0bf1581d55f281d74e9cd8792cf919ba7d965a7e980bafd222784c715f1bfbd627f4c85e6033ef1611bc7ee69375f4d54da6c6fd7890afe362e4b213fa6725ac96027ec62c8cff559549dc2614aae6769f26c4dc79e2bfa602fc9c1cc7239d4defbc5c04e6a8ee18230fd4eeab198782cbd3dfaecb53cd393dc58e6399557f3d4d430327cbaeb31cfe689e22fc458180a0090c5c43d14351eb43ab85a55eaa3c9f710cf167801934a0690d7479d819520756dca009371f7e4be5604651e2cf5d1e515750875fa643aa24f62d412bfc5a5fae9d0491e2d24b3071790f2483f4f25c5f92e49ae2cb5a44fd3875fa66740488092e2422399e9fb0b043 (branch 64 0x10027f5830439103dab05ac313fac2488113c7609d94fc2675201aab9ba6a23568ccd3cc75c75f1030b57d74c5943cb0d84149648c1d59ad16ac38cbe0eac53c0822f265c799c88427f22124b92c461061b240d5c78a69c1afd2b3a1a443488492ca66128704a1abd382310c1f7c44f9b42629fae6839f815556e1eab9bc055f48764792ca8a0d0790bacf242aa83557a1e87f94feba25d917d0aead83c32e45d41f35282521171a97d0809435aec34eb8dfae83c53f59fb475d3fcaa2abc3d0f0aa61255454a117523a001ec07878543418250d1b40e9d54e30946fed31be40c1d048a7e3fe80fa1d809fe5435081aaab13014b40e94aa4a800d52084430460043f2a7a97e6aabbe6e3c12a3ded5840c8111535521aacf09b00e1e04fd020943630c1f757c22ec1a0314fd9fd0dfaa79e54fd190d55a87a825d91455401aabc0f0c098cf6759d8a7e93f7ff8afd17c44fd53d0cb43750a1610da75fe47f71f427c3fc1fc0bcecfd13d097864e19084727e5be47f65f13f01fcf3cedf993c73fd93fc4305e795428a2c00cde7a7ea9fd3afe05e7a7e89f4fc03cf5f1e73fae090553e8a1ce7eaa2d3afe01819fa2853fcf3017c135cfd13e979ebf3f027cc7ae7e8a14b017f99e73f550e9d6c04fd1429602f9f99cfc4f79e29f13ef9df13f5509f0a2e753fd800e73fe547bc7526fcf3605839faa8b4eb609819fa2892c0dfc 0x676bd5a69cfeb82739faa8b4eb6067e8a24b037ebb4a7fe660cff789e54427df3be27854662ebf27673fd9495ecf32977e6c24fd54ba75b06c24fd14bbd2c1ef612fe0057ab6b3cf8cff39faa934eb60e7e8a44b077ebb4a7e2781487c731d4bcd82e14fb67f98f5cfd150c3258461987bf80534a97953b05c739faaa34eb61e7e8a84b0cc3df2a7ce7eaa8eaa44fd3acf022fb0f3f454755293c0861efeb360a7f9cfd551a75b0f3f4542587bf5eac7c73e3b7ccaa27ef3ac0304c1cca939fb057cd2c06aaa39fbceb077cde758202bcde7580608cefd45edae5647bace28f8b8c94ab78b1700304a25c0fd7d862d1743fabf0e60165e7e004185820be42e8bac03c860c2430bc3fc886bbe444117241ea24c932da75c6fd6c932ce467f91287845045d45f1230f08c32da75208dfdc93e1b24cb32ee5e7f918185ea284c00b520192789787e450f05a48a421185ea3c4d89f878041c077d82cb7e41c7a80d455d90406456203364997fc5fe5bf413f559b2d0c9e9d6cb7e47f3ff8f64a7e8b386112cb32ff83fcbfe0192be5672adce55c56472a8a3f8011c127e1052172862d328869d37f511a004dd3cc25d14f3cd7afa2fe60182401cb58724243c90c908846492525592a095ac1cd724bc9237c8906913d60a74e0ae37d7e9592aa497921262be9604b6a593d9a8bd54a39227e9fa5d24b02baa9e8a1953d1792b04f98))))))) (branch 98 (branch 81 (branch 73 (branch 69 (branch 67 (branch 66 0xb4f15602c659c03931752e965e6cb8453bd3a17b2ce01d4878abf3a91435f7553f256ebb15a02e94bc14ba909878a94c95f930263af4f2ef8c2f0f264e4ef9147578960522d7256ea2fd2c175d2a27e9d7d2e171bf59e2af3d3ac6baf4f7dcb4ff22e4b3b11af299df8784d3a6b5d5622ea6c4df15bdc9657f12d0f09774cfc418a7155896ae95cebf46e75d2227b83d3a9cf4e85c6fe9dc96f25c06782d82f880c41e2cb3759a758d75c346ed13a74bac4bacbecb32ee03f22eb67f91224982d880c4182e0ef8cac01774cea0d59e6a6a4e305b101883c5cf60b83cdd65faa2110cb3c48c3f2464d3106788392b50e49d60be2ea4b4ab11362d21e032e9df883f15993c5aead11ce0dd62fa7be20c65a74fa4bb04f05b101883c5662e96ec929768cb380fd4fe4dd8a8a12ac16c40620f1598bc94cb8d56dd90cc9de0b62031078bd5cf632588cadc49e6782f258496d25cdf65ff5ffb5fdc4fd571d2ef1075662013e1a0868b4eb3c16c40493f255c96f25d62b6fb2ce03f2ff96fda7ec9979fa2e34c94320eb1010f05b10124562b24a392a705d96701f84fd57e47f26cbdfe16e7bae25ee0b2e2cd9f802c223e44b2290f3be82e2d463520d3ae37eb73f3fc9043c24222ea4789f878491c269d4aa37f4ae4a90d97708e8e7f924a911300494a8650628e1f9213c4249224b315525480ae197efb05c27e59d528bd48dd90 0x60648e25b3fc9fe8bf573f5127090d069d6e13f3ffa9fcbb919fa094320965dc27e2bf47f967237f59cff75c673f505d3adc24fd015227b2ee12facc4fbf373ae1913d673fdf7cefeb3be27cfe65c1ca0b285f0221e60ae282e414490531239cfd45dc269d6e11c57e4dcb4fd02d2e11c87e45c55f9661cff20a00b5118791292290521e017efb05cb28bd455d9060645625b3fc9cfd42e191d3aff21f977153f40b4fe13f2ce2af8f39728282a168239cfd44b4eb709f907233f4054fe29c25f9fe414f8872c34df38a1a6ff99cbbf2e2f99ef975d4ee10f7ef2175dfe7befca23177ea24728a442fbe5188a3906f3065e6e5a7ea42e5f4eb72ee7dd04fd0812e4dcbb9fbf378c5df2c8a6e31b9002a428479cfd491cbb9fd3adcbb9ffd13a39fa11a5cbb9ffd03a2be782f5e9f34e51897290e73f523d3add03a29fa11a5cbba07457e29ee31b90e73f523d3add14fd08d2e5dd03a2bf5da53fc8c1cb065a537ce5214ba0bfc4d37c90a6ff13df377a6f9234df167be5dfdf3ff33de0cb3bf2e6d481e1444fce5b9717befcdcf798fbf897af56df883f33972c7d753b9772072eba9eff131e72dc86672f7d753df37217e5c5c4f8f0901ee491150fc1617295c51cb27f2f82d8b3174b969cdd1ba97593f524d3add53ab7473f4244ba9754eadd6ba3bfc75ffaf7efd6b8abc48d7a5e67c65df249166efde9bfc4e6efde9bf) (branch 68 0x545ad8e29df167c65df9714f8cc462e5ef1097de7bf1077e5c5dfc47e4a8e2e324997295c573e1cd42c3c5562ad336fcb257bf8ee589bf3496f14dfdf3171c58a130fc225d7df9669be69bf2cd37f58b3be2109acfcdcf83f90971537e59054df1619cbbe77f784c098a65b9f969bf14f7ef4df167be5f9cbbe77c7cd397befcb3bf3ff334cb73e9aea7265ad35d4f7c99d77f9ef8bac13bf2e2efc55c5e23d4b0f7cb39715c8b9f7522e5cb977f8e7375ebde77c9a6fdfbef9df964d5cfdfc5493688dc7b9ffcbdf0ce5cb723fa2977f8e72c1cf12f5d3aea6bcee5f9f1dc63107e67be5d78532ee45cfba97572821b9f756734f7d79a39f7537e59b9f0491efae32be9d62dc8eb3df5e68cbbabbe62cf738ae3265eadfe36f9b9fcc9c6faf3465dcfdf9675c657cd97756eaefca7311d6fde3ebe6d880e3c77af101c77f1e3ac19b177c402b372fbf6183dcee6c53c9e4a7bbf9efe3af8efc5d707db9fcdc5f6691661839e73522f5cff27f0f0b0022eac0e2fa1e1609de69d5838dfdc8820ddd3bc77ad033fcb04060d584197832ff08187e5803c5e48824617083878186778b1883ec1774ef1deb42ab0d482bb230e3105842e6ee9defd01f424fd4edde437fa75bbcfdf7d07f433ba9fa1da5de3bdfa07e857757f0446fea76729eefe3b9f4b0793fe39bbe9fa9fbbdd3addebbe9fa1fa5de3bd77d7e5d49b5e69ef9453 0x7e73f53dd3adc9bbc9fa1ea5c9bbcbf14f714dcf739fa9f69d6ef67e87c9726ef1dedf59df9fe450f9f19694df27b341de9be4fa6cd4df167be5df9ff99ef0779dfdf2e2a9f9f9ef96e4c5efbf37317bf1275eadbe5f1f33dfbeba9dc9bbe377c75dfeefb33dfbeba9ef9bbebfbe5f197c42c01cac0f0c1084b6e2f3712c2e6ee2f16660f7cb15844ccc2ef461b36816826849fab0fa75b403966869fa302968172cd04d08d017cf7173dd81dd82ccf080c206fb40340cfd581eb0427e9d67896c206fb966809fa303a649278403405fc5d57a5eb3dfbb039cfd582d3ada067e8c125a01a06fc53ce7eac0e9d6d013f46052d017ebb49673fbe27cff2c09cd9b2eff339bbf7a6f960937cb07366cd4dfe669be69be2ce6cbbfc4f7efbfbe5c539585c4b6f3145fcf7efde7be5f1bfbb0fc62f19b2f303107be66273f3998a9f9eac5f3d58c8b9ada2a7e8c5a5a21a25a2da2af9efdd898bc736889fab13d6284fd3acf089bed113f46274c924f088688bf8bfaf4735624eff9628e6cde6d1072e2962e6f1d658c9bcf5b4465893de7c66f16879b2e90b1e3078fd066906f96137efde6d0fbf78b4df96586df331bbd2d197f59cb031bfbe96968cbf2cd37e29a6fe3242c33977c13bfbc27e58da9f63f1687e29bfc4da1e6a6f9827be5df167be6cbbe77cefcdd658edf3fe32efcb3bf2cb1fbf7df0cefcffcce6ef68706ba9c)) (branch 71 (branch 70 0xda1f5835d4f7cb213414d77f9dfdd918bc55923dfc65f9ef9a6d20efda1da23cb23bf5efbf2cf7b446fbe77c59efdf7f088d5933e2efff277eba843cebfd98849d7e99f33fc9867e7c5a1ff2de77cfe84bf89304f7d73b6fbe7befd74ee6d100172c28babf618b77fbe5dfc200f7d79deec0f9cbe32c3f33df5e14ee9dfb43b443489652bcd1dd348dfd67bebcd1a1da46fc5377ed0e62ea8ba45df827bddd3bf68839b9923af3477ed0f7e59d7195f36913691bfbb2bc32d2e6c597165f18dfc79cbe31bf5c5e7375cccb966256643899aeb37bb39178c51784ccacd71c26e26768f48288e60690785fefdb9e7d8784e6ccf608862f3467c169869d5664627061e2d02e74c4898cda6da719e69d9fab38cf69d6d32d38cf7d3ed373f46692d38cf34efd30d337cb332b3472b39c76f1db2b3db4c2d034dcff2d0c32e068bad1f9ab485a5c26f3bf0f2d348a1469cb5184dc8a38781a9eb5596ad6ad6528d1ddc8abeb5922a80d59e152b69b6a24a5a6da8daa15a38488c4dd286ec8d496ab0ab5cea2aaee07189b18a1c28b33c26e453df69bfa9a7ea5fd68bc27c4f854ba759e13384de13b2292454e1437da65a6da77ea3faa1d74fd0bf4c924f09bc27f0aac5734dfd41f513aebfc979cacd5264da1cff2cf01a056861e5a2913e8d1c3c0d277d82d46ad2527eec8d28c4fe1479fd453f5682150e9d6d323fea0fa91a7e7 0xe8cd27e9dfa8da66fefda59adfbf7678156811a1ce7ead134ee9d6d3bf50350cfd1a14b4efd3ed417f2cf187bd3b537ea8c542cf787bef924bf2e91db26df1473ff33dfb6be92233bfbe2ed524397bda745eddf7f09dcf6e2d6bf3d6ff26c75db5bda75d1d588ab32655fab2f9ba37477f763e28f1da02d0c5389a2e72b475e4bbc1569062851a518a1cda867ead369d6d42d45f52352cfd1a34b50fd46d457f8688e568e945ec32b474a2e65055a4469739fab4da75b516ffa91a967e8d1a7ea36a2bfccb460ab488d2e73f569b4ebfa91a967e8d2a7ea36a4bead21efdf7f7ef04b4b2e269b769d6d4ad4d3f46992d4b7e7e0698b4f2b51b35216a876af8f35b53b544fd1a84b55353dfe65a8df9cfd5a9d3adaa27e8d4a5aa2fef3cb5261e13f151ab89acda949f34ed9691fc6f96b77ef8a1a6ff0d71cbdbb76a6f96bf6861a6ff99f3aea7bf2f6c5dfbe2f3f2d81c4d8cbc2c36e2e2bc29a95aa0b63b4ebcd2ff338b5e697eacb89b7827bf8b544b36a83cccda9629b52df94cf969bf709dfbe2d792ede7f80df100f1d5b239606cf8c517c776d22e325cb6bc36d162e7370b295b71f897c2ccf8edc5c6c731e9ce2acea51b81db9c2537f3e7486ba66061e5e16b2fce5e6d66ee1a1a7ea72d6cd71a75b5b34e35c3b89fa1ca5ad9addae1dc5f398e6288731f178cac3e2e25676b23950f0656d36f3af263036cadbc24) (branch 72 0x51b82dd2ea2f81f33c5c61397ddc34e4fd433acef843785989ed0cd67a759e10d859c8b9c272fb43359fd6ee2e7e819a64927843616785ae22da19acfeb67177f096e672860ec3effd5ca5934156751b4ceadb329fa9be9d6e2dd5fd66eda7e86e9716d0ceafe9c76d7f69887af9302a188599cfd4df4ebfd5bb69fa16277effc5babbe600c52c848a1b961d751fc0f99df9fa88759d13f4eb3910d84e5ffdb38f9fa08699249e22f11ffab71f7d675c877c7e75ea15ea15ead3769ee19b88673f52cd3adc5bab9fa0625c7b8bbf5c3ab3dfbef8fcf7ef59ef1f2efedcf6e72c7e72f78f9bb864597b4117b081ca5916aace20a9ba30f9cfd59d757bf4eb757bfe8669c9fa30e97563ff6cd0d7f05c0b83e3b962dd5cfd0b12eaefcb2595915d673f537d3addb4fd0dd2edafa9b9ef1f7fcce95a3276c6a6e587e262f05ef8fccefef077f12ced76d6f65ddb5fdfc65c5e23c6fcc6e72ebdfa26b847ff1ddb48a21f0adcf86d8fcb6f2f3cdace7eada69d6d6ad6cd673f46d12d6ad6cd677f89cada6edb4bce7eadbe9d6d66d6ad6d3f46dd2d66d6ad6d7ebb49677ebc0a7f96d0cf86db6ed065cbd9b7de785aa65edbe5b6dfbe2f34df974856be16bc30c74960f2414dfa577b99ed0766bcf86e25832d2d6f7f046905c4c2ce5cbbf14efcffccf6f1960f1aea7e675d4f7f11e77e58fe38572881cbdbf5579cbf3077b598b9 0x7e72efcdccef8bdfc733bfc4e5b59cbbe67bf8b598ff3bf859d79d9da03ccc0c0cbc200f7b428fc252bc29acdc79604782bc252bcd2fcb3e1831d86a41793d217c9f08036b3da7be6d79a38fbf82348fe26cce59ef1f84a579a5f9749cf763de6e3efcbd9839bcebe79f4a6fe2bcc1dfbb0d592a9c5e75e439af0b6865f7f1db1788590395abe62b5fcc47ff7bb6f1719210f36bacb3e38574adc6bdf85b44dbe32546651496c70e65d6f9a2b752d1bb91633666f36cbde2b7bb666fb7c5962cf36aa6b66bb6bd9fab57a75b5bb5cb554fd1ab6b64b5bb5b35d35db5eb555f2d5c4dbeb9b347e32421f86e26d7a8f39b2b7585b4addc5e785b4bac8e552b7916be4d99e1757daea7eaddf5be13f4eb3c2f6fb5d4fd1bbd32493c2e70bbc2e9ae5aedaeafe163cce56ea26ec5c5163b79bff539b5cd56e653f52ed3add6cfd0b92d7755f993adbfbd0b8ff522fb598b375b5eadaebf136d5d57c731202152682269be4bbf52e43611394c356ea1f33792c5fd232b7dbf36b96bba4966d3f564f4eb75ed7ad253f464d2ebdaeea5b366bd692bf891af56c8b9cbdff48df9669bf2ea1343bc534dfc64aaf055bf8ca0abc4b0dfd45ce5d439777ae508c9879e73f53dd3adde4fd0f52e1dd7bbcbfc4e5efc2df39fa8469d6e1e7e810970f7ebb4abc09672f39fdf3be27cff2107171929b2efcbaaa6b8f34dfd8ace5cb4dfc11abd))) (branch 77 (branch 75 (branch 74 0xe261e7cd37f12f8aa167171929b2efc53bf2c59cb16bdf5e77e4ac7e1283986bf27a2e2efde7be69cb17bf7df94f8564bce2af10e3fce664f5fd0bbebc745ac0c31cb39b0fdfcc43e715a3f66ea7e77cfbd9bcf99a4f49a92d92523f1c1d758973bf5e3ddcbcb3f2e2f0df6b97e7b57f906667e8ba6b94b5cb5db4f3337caeb30b3fada3e56f38e7c656fc7f14c5d72eb239566d76d7d3f5703ae089fa75708e490c2fb0c0bff906be6bf9fa381a6492785de17ed76d7f7f08fd9c0395c18b177b47e5c3fa2336c0fa3db0a7eae0e9d7f906c09fa3829abecd9b02fd7ab64fcf7b5ef1fa22fcb2df35dd646629be77ccda3d5bc1f8485ff3397f443be6bba450ab339a6d1f48f12e7f47d23c4b3f53fd3addf4fd0fd2efafee7f16aafddb5d04e26ca94dae76c5bf2c9626fc53dff47ef4dff33fa3f7f13a44b1b6a6ff99d7d2457f7e183e589368fdb5db4c21c5da6d1f9dfdf2e2e17c37d58a368fdb3f39242fcbab46b8f3be6d1f7fccf7f339bb4da2488eb368939b9ed39bada24da26917c4d9628f762e2f3898ce32f5ede384534b358b47b429e115225a458a788191dff3df5e1c8b13c22a458c885be57f2cda59ac6562c1fa6e5d6472a05269fac5a2aff33dd8b8b8c93479e114162ff3f2e2a5a2afefd669be19a6fccc5d23389b68b109f3dfab1a72da59a3e5a6fe1142e69d45e6d7f7c53bff8b0ce2b4b7e7d37f 0x8cd67f9fbf34efed17375884f8b109f17b4f7bb2f3df7f16619bb2df7cefb843dff9fdfb029ef8b8c934287fb297c50335fd0f171924fd0ae2efea19561c4c60a6f9206b107e874df0ce5b58f1de9bf88bd677f79cde3f43ef9a715a59ac5031c27d509fa5beb17177f7c5a5efbb19a6ff136b194152e12f9b58a6f9b58a6f9dfd62ceff3dad6220a80c5f336b1d672c7b4b358b478017f1f2c7a7eb17097cda5a5051e97097f69b4b7e3d37da3c58740bb38336ab977c13bfbc3394177b4b358b47b42d421cd3f4b7d0b7f7058b557eedb061b4b342fe3d37ea7da46d1ff8fbed1e09ef75f2ef8b397db4fbb672de72fceff13df3f9be77c710a46e8720669cbdf7f11e09dfe673fbe19df369fbf34da7ddb07c6ff33be442febac97916b3dc81a7ddb396a9ff6f945ea5b9ceff22e77cefbb60cddb5f9ff99cb36b168f68507ea9af0a368f97506d7e67bebcd2fd457131829af34be77e5841368ffa507fef45ebdf179f19bb75a859eff3f397162ede20b4b358b47b42b448bc21788fc4bebde3f087e3afce5f1df2fbbf844f33dfe7bda17f2277f6988710f5f26be09887be621efd7ab6b396d2cd0bbefd7e26cebf131effc8dfdb9cdafa31b5d7d18d5f8984246b9f83ce6d7d03d9eb05a5b69ee2534f122d13fbf3bf8a9af56d7484e261f9885f912fdfdf2412f7b4b358b449df04f7b4b7efefe27ebf131fefeff99) (branch 76 0xb5c3487eff799fefefb58eb3ded2cd1ff59dfe27bda59a3efd7ab1df368fbf5ead9d7e2610599b4b7d6619cb8ad2cd62d0bfbc9716fe16672dac5a24ef8f3696689fd55fc498272da59ac65dfda77dac4da59ac6fd7ab035923f34482628a772da59ac5a3ea4cdf7f10fb041b47b44dfaf56a91693588e246d2cd137f89b4b5f39a6d2d7da3c8a34b6f1be4825f9eff3dcab8f3f3ba99163223fc951cba42e7f48fcfe3fb22e5da59ac5a3da15a25c512b8fee5dac5a3da15c55f38fee5da3da25c55fda72e90b9fb22d2cd0ad12e2896322d0ae281396c8b4b38ae272d66c89303645a59c513196379171534e5c7f645cbb47b44dfde0d5171314947f72f7f69b2248d91cce5b22e5cc99b229372e2e8b68c66b1d672e3fb976966857157f7e671fef9d2173f2b7963702d1ed0ae2b69c7fbf560d21756fc4c71feff1204d2ce28da3c13974bfcfd9172ed2cd62d1ed13bcf89cb6966b168931f55beed45951b4e5d2ff3f645a3da24d9172f55ed29a6c8d5934b338fec8b9769668f685bfbade2d49fbb6d2291fda3da16febab1f7668faab691b22d2ce29c55f94ba23010f53e2fa8317d2445f48217d2945f49417d5c8bf6040f0b105a4879b9fc5d0f4ef0ce2887deee9a52220e7c188f9bc77efc58713de621c7310190baf4d099823f7349b5f96bbdcdf9eb2711443f1bfe629d024eea7cf8e0370188f6abea780421c 0x39bcf9ede3362ec601f109f731f5cbd5ea88c077c71079ab07bf115bf88f0f38cfdd85f192f526f3b462ad37ccebd8e1f7e3a9df53cc05186fd5355bcf5509cbaf6387e325264afc7539eae582aa66fd0aab79951d7b1c3efc7537e8e307429be70fa9a87c7533e549ed87932520090149370ff6c449370ff6c4c3fdb1d7e87e5dea4d919543cce251cdd3815022427954e55422e77d1562d55faac86bac47beb6474f95908b846a39f6ea8de0888b84746ba8f08f7e93c93a1b04e734f91da102602a547864ce27045c8d4820b118a6927404e203bbec18453a6555d08bb22bc608c0ace1130cd4287d3aaa442646baaa982848c33b08e6234f6844b050878672114c4dfe27374e05188909e55195488b9df4550b555eaaf1aeb11efad8ed3e55e22e159473edd51ac0e11708d8d751d11efd1e92703735a7c8dd07130150a3a308e26845caca40e49f13b24e007840577d8308973aaaaa0f764558c0f8139c222199869b4eaa8102235d55308e8672114c3e9ed0898414335089622feaa33dd519e9d55235d554c469ed08961d89bf34f75467a75548d7555311a7b422587626facf7df9b9efde1541eea9e1551736274eaaa1aeaab6274f6844b10c55fe3af00a30eb3df7f5e7bf79ef61f7dfde151f33d5519b0fa75540d7554b0fa7b422588bfc4f3d3aaa06baaa587d3da112c45f59dfe69317ad7cd2715825866c15f0)) (branch 79 (branch 78 0xa8f99ef1d5112a47caaacd88d3aaac6baabd8762b4f6844b0ec4312c75f2a8895399dfd3aaabaab8edc6baabcf02afb13a7b42274c8310c75fe27baa655567a75558d7557b15a7b4225886258ebe77ce254caaacd2c45f38a3c7cb31553e77fccf7c596c4b107af3a815dcbd7cf8f15ef35f3e3aaa4aab33be35d557d57c73ee58ee7aac8f03afb1435ed0891ac83237f7f32ab3955f1733c0ebec769d55fd59476e35d408f046fb1da7b42274c8381be55e9be5657f5f33cf4ea0435d469c0e9ed0897337cf3d3a81746a3b71aea367899bee074f6844e9907357f89e7a75021aea34e074f6844b99be77f8f35f33bfcf33df165df97559ef63cf7a6fe000b3977f33177c59f333bfc4ef9df001733dc6a5c58b9ca37a8ea8f399739a7b4225cd39dbe46b7efa5a55f81b51d3bfa7b42274c839a7397f89c63f71d78f28dcbd3da112e6afeb351bd3da112e6afe9e69ee36a3ae6b4f6844b9cbe3cd46f4f6844b9abf99efbe1ef967c651bf3e32eff99ef8cfcdcd5fdf5672d97179cb0f7c72e372188f5c6635d46e3b9ea3ae686bda112e72fcfd7bd26b08d9efcc6ba8ef47a39f72c773d49cf13b7dce0d7b42246b20e9afcff00bfd67bf3cefcbab4f7ba05d9c77f23bcccd2e052183082bf30f1c5df2ef9eb3dec15f9bc62e27779cbbe2ce28bbe71633efefa8096f323d165c54df9a69be19c54df24f7e5c5e21d459fa 0x2f304ef8b3df5012d6083f3be77f5d4b791730cefa867338ac13817397f89b04e06feb3bf34f7b04e72ff99b81bee048befabf96b817397c338bbd82bfc75cff12d187739beafe5b2cefe270e2efabf96b81be0d489fb00a512ccf7b04e72f8b37397c7e677fffd1772ec06c3134f72d9729a0711a85880316eb1d9e992434d1099bb4d3ab1aeb06bab1ceb21b368cd3da112eb1da345346dfe677c05a7b9a5425c726b592e74562f4f6844bb3768d157cf26871433be7162c54dfe261a6f99c5758ecde4a62d04e5ca68a6ba7b4225d9bb4be19e7a75341aea6aecf4f6844bb4be6034ccef99bb3c9a4d38a77c13a84b8df339a72e3516eb1d99bb33d81413dcb65cb88d26cc6bbf397bf2c5cbac945558c759a7b4225d9bb468a68bbf2c3deb1ac96fde1a496cb8b2e91331cf4ea69d358edc6bab1678b4beecf4f6844e99068abea687bf887e77eb247ef338bc75bb33766714f19293824d33c9ae9d7d62e5c76e35d58c3958dc22afbb4d3da113a641a2efa9a9efe77fccf3cdda66a6a09f3972ef9df9a799df0c13be0f99c5d6ed0dda1cd3c9aed34c59bbd18bd60e11493bf8c93c96ac59ef4df0ce2cb9b7cb1916fe115bce2dfe672eff99c67cd04eb23c1f7e5f3da52472f8cac582968abe19a6f9df2c5a537f9ed792d669be19a6f963937f7d5b4b76eb38a9bfb4334dfd677de4a6edda2cc10fcefed3bfe666997) (branch 80 0x175a4d4df69f8c971dee11da79cb9bcefc9f59ef177ccfc6483e3bcdda5f3f192709e72e6dfdf5012d97b73e7ac317c66c50b239f3ccefe60e1218b4dbcf59df3bfbb231799dfe677c1a873f44115cfdb32477ea47a54e69f1dfffb09799efe32e2b84768ed8dc23b6e66609bb43dee11e4b59ef768edab24a8307ccdcbb8476d34c8c3b63f33971a89768ed8cfcc1337699d5104e623f59369768472d2b2a7c6353dc7765f88198d3248ce0c4b66d2da756806bab4cd2d0a6da7f4f6844b4b34bb52dfde7140cbe99246633d3ab3835d5a0852ed37a7b4225a59a7efa32e7de990316b3afa1dda5afd7e7f465cf7efef4c818b59efded2d7f8f3dfbe28663e565f7f19598899c89a0d9a6c6485e6d2cd3ed4ba7565c6bab54d2ed2da7b4225a5da6da7da95aa6fef9695ed97e75fc8af9df1f84a733df132b9e9d5971aeacc34b69ed089694697bf2f6e6716fed3dd959597cf4eacc0d75671a51a59a5f4f6844b4a34b34ddfccf7dfcceafad345ad32efed3dfbd37c59e884bf2e29cbac94874c95fdb2ebc772b738d96dbe2593cd3c6bd283e32d37c9fcb97165832e90b3134dfe67e25937c5ed3be77cf69c6cb71de9bf14334df3167bf8e884bfc4e90915d1097cef9d2122ba212fe9fccf7f1db2ebc2ab247eda72ebcd2f9df97c77ef1eaca9f1e3bc365996163f7df979f33bf82dcb2e7b77df967befe75f40f6d3dec 0xb54b0cf7df8a09dfff97c70960f3f33172c4ff192f12ccb34a15b89fe259a52ff33de27dfccf789f7f3a933f54b746b4a5fe32f7efdb1ddfb77cb97b7d146980b2a7bf7c4cbe677f4eacc759c8edc6bab40784ddf697d3da113a641a59a7efd7692cceff33beacb9efe3beac8aa2fcefe4ccb31beff33bfccf6dfaa6d6be1ed24f7fccf7b4a34b7acabae72d297f3f09959dfe7e13b2b2e7bc5dfcb34752da22f7cbe7e28fc4b495d225b7cbe7e2d644cf89697b69055bdfbf988238724f4bda81a1259f101b6992460f3d3ab1e35d5978504d1da7b4225dab4b5fde6036d3248c1e7a7563c6bab2f0a09a3b4f6844bb5696be67befed3972e2dfe316b2461f6d432f8d28bb3b8d28fc377cb07d366a46843972e2df97440d1a702c7d60da99a11cb2b1e72e5cbbf2f3da7bea58677e287b4efef972f9f99ef13fc4b347733df7e5f1c253963fd65da9da11677f7cb3f59a6a872d96703397be2a6ff33977f69df3be79967937f8ed38d960d37ccefef97178f99a525a0961f3f5a16af68472de67bd9069b3ceaad77e67e258f8ef64127e258fccfc4b6755613bfbac6ab71987f3db161c973e3b7d2c6b1fe75d14a9ed59c3defc6adb968b3a5bcc74ead18d75691a85a8b4f6844b51dfc51733df1345bb47b73d3ab4835d5a56a16a3d3da112d44d497fc759df93cd3df1ab6ce96f31d3ab4435d5a36a1d3da112d457f89e7)))) (branch 89 (branch 85 (branch 83 (branch 82 0xa756886bab46d43a7b4225a8afd7eceaf5631b96dfa4b5fdf0fdbab447bf3d3ab4635d5a46a2d3da112d477d67bc6e5afcdcf496df50655c08d6b3bfacb47bf7c4d26677f4ead2f5a68edc6bab4e7851e14b7da8da934f6844e9906a6bf8932d20dcb692d7f7d4195776975698fc26f3d3ab4e35d5a86a6d3da112d4f7e4f34f3d3ab4e35d5a86a6d3da112d4f7eb8aaa0cabe675f43bdfafcffe67bccefefe3b79c58eff5e73cc7c6a9047d09ab4a09eed3cb9716368bc5166ad435369ed0896a7bfbe5f9df9bc79e33a71b459e9d5a7eb511db8d756a4f0a7bed4da7b42274c83545f9b41b40f6f96aa738e4b6e9977cfc5167e6c3014e7be269e688bc77f8da2f145592342b5077f4f6844e9906a7bf5da5b4f3d3ab51d6a63b71aead51e1517da9f4f6844e9906a9bf99df56a0e392dba7cceff99b53ba2dbe0be3245700c9cf7ab51ace37240d4b0cf19df192f145ce33f7f9f9cbbe71b923f192f33bfcce5f8c94587257f69c77fbe71dfeff8f221369dfdbe10c62fce4f34e372517c515fe277f4f2cfc516fbf99dfde7e2887eb06fed38dc967c77e77e2d245515cfdafccebf955ff3df2c1a87e95f3ee5c5df2f508f33972c4ff12cd4e627f8966a7bfccf789f7c59ef49cd3a963f5fc51799ef13d866a706fba2dbe139217914fe65717f761e5c536a7bf1dfea892d59245719bce330fcf4fcc7f3db14783e7c6a3 0x6bf2eaf4251ddf2eabccd11871065f7178e6b179cbabc337a7ad1ff30c13a279d954615c9ee7d1b70eae2643084cda3f4eac80d75649deb47e9ed08986ada46fe2af99c6dc67a753e1aeac83bdd3da112d1f7fc793eb3df1b719e9d4f86bab20ef74f6844b47dfe271b719e9d4e46ba9f3b8d3da112ef6fd7eceaf5659efde3792be77f4c96f87ed0cf7398da27575579567a753e1aeac83b877ba7b42261ab68fbf8ab93eb38da2cf4ea7235d4f9dc69ed08977b7d67befe26abb4926b1eb3be1939dcfa94d298da27579e9d590eb251db8d75674f17b848df77ad1fa7b42274c834e5fc06df50655de19babf0633d3aa446baa9de434f6844b0d7e4facf3d3aa446baa9de434f6844b0d7eb8aaa88df1b446b4df8da2f2913defd559284ff192f14419ef13efe2af6867557c8de3258ab30f5ef3f1447557d5b5923f3abbfba9e5f2b91e13e1623bc5e314efc8848eff19a2a94afca2b574668b5315fe72eae4cd147cbab70945e63e3bbea8895e8cb42fe6dc0b846a460800599c6cb4b744ef26cb850e77f99c6cb4b7452d37ea58fdb4f7dfda71b2d2f8059697097e2d648fde67be69ba24df8a67ace5a65a6fed34df0fccda52a882759209d7851ed3af34bf7e587c5de6c0b99c6cb3a2779c6f8671b2ce89de43789bf34ea8b8bd37f59a6ff99b4a1cdf010a94e5ef8bc4039e6627bbcf12de28bc559f8963779e28a6) (branch 84 0x989fe25afc53f1577f179e6627bbcf12d34c4fbf7fccdde78a27086737c223c4b4813cf6cd3f12de2ace552d4fcf941734efabd17d4a09f7c50c7f1e322123bff1e755f7daafe2bf455a25ce3b4744e06502372ceaf78fd7be8c006febccdcb3abdf7f99b96be77f16599efa832adff572e29c5bb6744d4ee0542cf78ca2ac90e9de398728e5369efac92c5ca7896f304eb24b13ac92c5de19bbcf431d4fc1b91744e1de41cdb8a95235073ea8417f1db363b8426ea48eab63ac8474123a0d1d21a3aa2f03c46296004211285cfb398fe3c443a0967c4c7f110d9a8e0f1789b1fb75c3d608bdbef880738cfb043886ce75f93b6e247317dfbc896de7b443aeb604d3c8ef1da21f8e75c17d2a3bd8667cfd30e3b75338dfc7a6a27e4df8f4e38ee75fcdec9ce3efdfb9337a9dd765b9b9ecbdc975c0e0879ed3dc937c0e6b9edbdc99b926e7b7c57c915ca71c53b9f1153f9f66a393ec87cc6679e9efd766e4d74e4df6d6c534dd3ec715b14d7c9de2e7319731bf6e62f63e4ecc30f13c45fbab97cd597356587df2c7cd0b10322aa299189b87e589ab95e162b1153c54748cdb5fb04b2125ba4f173536b4a466b5b2c6e22a78aeea6cdd24ddfaf7ecb24322aa297936913c9b5d47aebf4e9e2e7b11afac3d3ed910b7e1d90ff3ad97edb573d855b2fc6235b2f96283bf2215595c2475676ae5455d421e2eabf4cc8910eae53d 0x8baae9d87e5a5ab95e1e22b1733c54891bf36bfcdd75dc9377b11a8c250b538b9913924ddec87643cb3b8b99ba7d9aad3e9b3ad605b0d618cb91618cb98df989e06c865ce1571bc7eeda4b9bafadaab6f3637eb1ad95fc6eb678dc8b113fad948b6915e27ecd83b96a99fcfb02d50cb9a42dc27d90fd5b7a4a330f0ab5e9efd765ab71a72dce157a6c1dacad8a699ba46f0cd75efdd6f456f876fe6d6cbf01c01973854c3cb838b90da192311122a7ceae560587c2cf0c0cb6832e75d5bbb21d95b1c30ec311ad97e45e2b8432e462170b3d756ea2aea10ebf4c875729eabd4f4fb0127185a5fae9d87613ec2d2459c3b21e586c5c8fd3c8a9bf7b11b5199bc3043a60726d74e835fa541ae9987970f173858ebd38ed969f4d9d71011972189d9dab8b1bb0313fae348c413c7715c5788a6b19fcfb0b6586181c4f17235b04f038eee5af46b609e918b907c5cd2f8e435b137b15ba197231781d2ad3d0ec87665aca8a5e55caf2a2bed2b62ee4635ec2dee22a78ac314385129f19bd3835fa5675cc8b991877b26629dcc29cd3e9b3acef8b913e66f9dcfd4ed133f9f6162b17322a35bcdb57e9f3714371548c6152198d7cb0f8b9c27016afd365ecd58d714ee46e2a15242c2d3ae37eb714ee7c457d29f5a3464ff2c68cb9a5d87a1e16561cdd5ed2845d4f865cd3003d84643c2ceb8a77237150a15b134eac30ccdc6f4d23)) (branch 87 (branch 86 0xf85862f70858de1619c53b9f115f48fd83f5e34e4fe7d8ac80cb9aba0d0c620c4a4fb21f93bab4e6aa5bf371e33756fed58625ec44e0c8aa8a5a522034317b847c3c06ae29dc8dc542ab6bdd3677e2e4070e29dcf88afacfeb9fa19da4fb10d6ad8354b80f0c42cfb33714ee7c457d0ff5ffd13fbdfe6e7ea9c86ca15b3624375a75bb9fcdfd53f58fd19f47fed1e6e7f7b2f65f7fd4e1ca1611c878a667935a8aaff26ee2aa29313f9f66a750f98ecf3d3dfaecdc9f69cb0f374fb3115b38f6f962738df98bd98a4ecc68f13c45fbabae6acf7859087964b4d9221ef624b2b572b4a48f4a1676ae4dd25cdfaeb3cb4b36923ca15d47aebf4e9eb0f4fb64465f87643cc3bf22315a8d75d421d7e9991481d74ec3f2d49e22b7c8a4bf375d75dc9737b11aa0b59494e503ae9d87643cb2b374fb361a7d3605b2d3646fd7357d6d05e606d70b18de3f76dfadc2b733637ebafe375b3c6e45a09fd6d645c48b113f66c9abe7f3ec0b6148cb84fb21fab734a7661af4f7ebb2d5bad396f30b3d360eda56ce399a8de996f975d663b7f344f1171607030af87a3834a45a1d2bd694bd547996fb0b6c3032dbeba43bb21d95b1c30ec311ad97e45f2b84311985b6ba43a8aba843afd321d2253d3ec04b1185bdfae9d876162b0b7916d0ec8796347e9e457dfbd85b8c2d35a44fd3875fa66760c8c1915f7b076d74fa6ceb8608627676 0xae246ec0c4feb8b230c4f1dc46b49fcfb00dad2fae93ec87971b0c2bd88e1d2d9695b166ae38c5f074b34f43b21d85b4ce45a5fbd85bfc310376c0d2bfc534e0d7e959d8d231a45a5ec99c58529a7d36759513e6723ea96c49fcfb0b5522af3f0b113f3a4e30a97ac6be59dc25016b1d365ecd595715be154358e9d71bf5b8aa8a517d4ff5bb4a4ff2cad2f03d0f0b510db52269422eac553003d84a43c2d4b8addacf1370a31b0f4ea3832da37f7e22a455c93611c7155149efa93ec1faf9aa27f3ec56369101aa61088629e7d90fcb1357bcd54b9e6e3c5b521fdab0c3bd886f4910d0c63e1190f01f38adfe2d31650acdb1f4d9d82e2aa2935f5b7d8df4e3bd9f6219d218354bb0f0c9b9f666e2aa2925f47fd7ff54fd13fb69fa85c3750ae2162c288d3aff73f57fd69f4a7d19fb27153fbd97b2fd7816c16728e73dcce7fadd94ff26b0f09b88ba9d62d21e13b765a753e8dfdc97a13e736ec84f7753f9f629d8cb69f643c9bdec461f1750f0311a6cec176427b43cfb1188197b3eccdcdbb2fdcfd0d3f51c86db4ebfda7eebe877373fbd97b2fea3873f13f39fa99e9d6eca7f7b2f65f9a75d4d9cfd4cf4eb7653fbd97b2faceb836fdecae0d099989f31acfb337693f535d3adda4fef65ecbf89bafc4dacf39fa8e69d6e6e7f7b2f65fafa1c8eb836f65fae0d00e1cbd4d56ed27f7b2f65f0f9efc5957e263beb3973) (branch 88 0xf13dd939bbfcf3fec3bface5bb2bf9866e6efd6ce26ad9c4d7b04fd47099ca6bce7e39be22b37693f535d3addb3b49fdecbd97eb655a6935ae0dce7ea6fa75bb69fdecbd97f93796fa9d1cb13efcc779f33bf7b04f09f1cb9feec3886c9fcac4610db3133736866876889fab0fa75b434fef65ecbf89bd9872c44ac4e6d113f56274eb6889fdecbd97ebf1357ab6b3979cfd589d3ada227f7b2f65fdf5d0f42f5e7d7691989f7b2f89e0561cb9fe6ef6bdaf56265afe866889fdecbd97f17bb4e5ef77b9cfd589d3afe866889fdecbd97ebf132cddedf0cefd7ab2cdded7b5df3beac39cbe7bfce7ee6ddeb177f69cbdf3fbd97eb67131626f8272f7dfc221cdeb397bddedfcc33736c5df1e77eb655ab655af64ff91c395890f8886c9f67ac5719a35b266367f3ec2c86bd3e6d117cb240e9b2f66aca88b669d71bf589d8d293fcb2b0f0b3a22ead2e1290f0b51a756a637f722a02d4b4409d8d12d4f3f9f62b5031393ec879676f6235431103119853c3c0d634669b3b05a21a27e916ab9f6231a31513eccda204ecfa3fea4faa67eac4c29cd3ada27e94fa9fe8c6889fdecbd97e8954f7598dec0cb13c3159cfd58dd3ada25a327f7b2f65fd679cfd58ad3ada267f7b2f65ff60962bdf15cfef65ecbf5cfdc31a72b201e592dd95f7333b3f9f616973be8d443b15a9d5aad3ae37eb6a99fe5aa8785ac11756c30a98785b2 0xd3ab691bfb916616d1a3da51ac67f3ec56c862ae7d90f2d65ec46d462730b187819d8551a6cec168f694fa9da727d88ce8c59cfb3368ffa93eaffad27eac842abd3ada53ea9fac7e9c68f9fdecbd97d5903df9cbbfef3ccefa4e5ef68f5d762e11fed79d754675d67ab207efd65476778ccd2e6d493f56974eb69469c6a49fdecbd97cb2bbb3bbb4a0cfb11a82d48925549a7df33bf3f559e99bd3acf09cc2924546095f69c6a4fa9d929fdecbd97e65998f949739fab3ba75ba469c9fdecbd97f24a7ef8837cb3bee68bbd97f78decc27389ef9bbef65f1677b2ff19675b14ee92f65f9bec2d29f1f5a8de3b53c67fc3543b5984666d52d573f56374eb6a76a868c9fdecbd97cb1b2c6e1f33bf3f56a34cde9d67853df6a79fdecbd97f8eb9abd6bc23ebd2f3397c7ddfe27377efbd97c59f1bd97fdf13e3afceb629f56a339fd7ec7bd97cb53c47b538b4dff7c72d41f19f6716a49a0cbfaa6f96aa58dc3cfb37b526fbd97f596c38b5271bd97fd9decbf854d6cab0672ef9dfad93f1673ec9b7b2fcd3ad864bd97f8cb9bbe5fb56c8e5d6c89347b52353e7f55dfe39eb173733bfec1cf0a7d672da901bfecda92fd750e75fecc33ad93c68f06f65fc52574eb53d79d9b257ef624fdb47b52358acace33b1ac6fe16219b47b520bbf2cefd74ed79bf1973778fad99b7bdf377ca4a3b4beb51eb592f7ecda1eedafbe3c66fb))) (branch 93 (branch 91 (branch 90 0xe32b6e21b233b38f1e1b88cecc66f86e633b386eb0b495bc93d6cb3fb9a0f1f5bdaf35e72e5efc2db5b5b35e4ff2df43c2df88bab8185ec3c2e0b5b69d5c28dfdc8c10b84d68d6cd76d78d813f9f62b82316831763178317d3ec8796fef6238786043c0e269b3b05ad9aedb0e7d88e20c60cfb336b46b66bcfaffec29fab6f0afb4eb6b46bb6bcfaf7ec0fb0dada7f7b2f65fdf336a60cfb11b79f6673f56f34ebfad9aee7f7b2f65f036e79ae7f7b2f65f336b6036e7eb799adaee7f7b2f65f0cfde73f56f34eb6bb9fdecbd97eb67f3d6c3f799fb36b46b6c4d8dfe5bc3a4371feedf57aa6b9fe5bf8785c011757061e170b4eae1c6fee46105c396d833f9f62b84317f3ec879702f62389860c3c0e2e9b3b05af5b127d88df0c614fb3397f607d873f570615fe9d7f5f7d83f5eb604fef65ecbf2cf5cff2df43c2df88bab810f0b83a7570a37f723042e13604fe7d8ae08c5f4fb21e5bfbd88e1e1810f0389a6cec16c39f6238831833eccfebffb0a7eae042bed3afebdfb03ec36bf9fdecbd97c135cfef65ecbe16f8e5f1dfc37f9b5f4fd5bfd3adafa7f7b2f65f2dfe5c05df49cb6bf1785f57e2656fce5efcef867c6f9df336bd6be5a439fdfd5be397c577b266ff9fae05781cce0e6d7cd813f56ff4eb6bf6be9fdecbd97fd9f2dfeee052fba0e97edb067d88e0e6d7dce7eadfe9d6d7fbfec06be9fdecbd97ebf134 0xd3e7c37fbf39fab81a75b5f35fcfef65ecbe5bf9a07037cbf77b2face5cdad8a76bfbf34efe17d5ead7b267038ef0b827bb85ee570fd7138716b676fcce36ff73ec471f315c8ad9c27cb932f57285e6d8ad933f571b4eb6c16c26c36c46c96c59fdecbd97fd9efce7eae169d6d833fbd97b2fd05e833ad94bf654dcb85bf9cddf9cfd5c3d3adb05b0a7f7b2f65fafc4d85ed7a5eae11fb99c3cdb0a7eae1e9d6d853fbd97b2fcb3ce7eae1e9d6d853fbd97b2fe169c4e6e73f56d74eb6b49fdecbd97ebb496736f96d66ebdf2fddecbe5c3deb3f7e67e7aeb629d5c4ce689f5d517b2f9eff7c38b37df39fb618b5cff0c1bfad77b3ebf97ec0e01eff7c78c3e6cff570bdcbfb2267130bb5b60b61cfef65ecbe1f396ae1666d82b9fdfffe6bc302bd1d5c23e21e736f9e77cef9eff636c49bdb60ad33fbf9708fdeee2cbc3125b5fcdad95107ec7bfeb8a61b5f877b2feb3ddc6a62e895bd97fd971b7ef6bfd7bef65f9a75b29f7b2feb2e46f972ef65f9677b2ffb2e4efdf7b2fd6cab0672ef8277eb64fc59cb0ef65f9675b0c97b2fe16c77e6fb3bf5b1a52b6fef7e1885c5f2e56ff67e7eebcd79fbd736bcd6b6449b01afdb07ccb85864c8c6bf7b2fa4e5b5eb6035fb60afec3397c6fe18819cb6bd6c0177eba7575febcb7cd80d7f7ebcdf770abc0e92acead923f7c6b6557dcbe35e47ecdadabc8c7658e56de7e1fb17) (branch 92 0x5379fcae2086c0f8f1f2e3c73661fcb952eac699e994be1cbc66e5ece6661735ad9b0db25b2a7f3ec573a7d90f2e7e1937b11d018b6c3361e07474d9d82d86d8cda13ec4710632463327d99b5b364b657d9f3f56ddb2616769d6d92d95f66fd86d6d3fbd97b2f96de57138ebe21cae3f1a53e71c76eb9fe5a82e54ae6df8785ceeb9f5d5622eae817464665f8785cdeba42ba75d2b9d7e8dceba444fd3aba91abb8dfd6f246948d30ba67861e18d868e7a758d75b67239fa7bd97b2fb61b633664fe7d8ae242b318cd9f643cb9ad9d7b11ce2e7e18d85dc8c3c30e1e06f3ae965d413b04ecd3677234c0ea1e1a2b6d2bd97b1aee7d88de433631a53eccba4786348d0919d7db1becffb367eae7699b8599a759e18d23270d2c34f0cdbed8df53fd87f5db66cfef65ecbf8598df0b507ab79c76ebad946d9c49fedd5c797c736bb6c36c69fab79a75b61b6335dcfef65ecbf428c3ee82b6ebf134aa62abdf9cfd5bcd3adaee7f7b2f65f59cbbfaf59fbdfb739fab79a75b5dcfef65ecbf2cb799cfd5c4d3adb0e7f7b2f65fe279cfd5c4d3adb0e7f7b2f65f5710fdd6c53e77cf5dfccefdec49cbd6d86b3be77f0c3af56df5ea8071cf8f0e56337ab9bc7673ab91b9cb5b64b66366cfef65ecbfecf872b7ece6d762673f573b4eb6c96cc6cd9fdecbd97f89e73f572b4eb6c99fdecbd97c32e51f0e6ebce7eae7699bd3acf0cc 0xc336fb66366cfef65ecbf853d7a39879e5cdbe6d98b4cb9fdf5734e5cff6f1d75b224d8de77effb3db5b278d8dbf0d1bd97c3a626891f675b278d8d7b2fd7e260cf6b63677eb655813db7eb64ecf8ebbf7b11ce397ae5ebe3c5a9db19b3165cf95d01b8797bf0cfe3b5a9effb3dad8c2efd7e26c33033ef6b538bbf5d3abaff5e097378b53b635fc30eba66bcdfd6a3787b65d781eae21cae3cfeb61cf8fbe1d0f7f4d56c769f0cdc676086c97eba227efc3187e135c38e7b4774a574f0c1e5d499d5faf336cf69a6d49fab36da3a75b68363368b4d4fef65ecbe59b95c7e20f1e7eba1cf6e18dc38f2f6cce881d29f623ab0cde677e7eaeb699bd3acf0cfc31b0d0c3470d5bed9ed8cda1f6a36acfef65ecbfbf09aa516ee03467efdae7f7b2f65fda79cfd5c7d3adb1a7f7b2f65f3bfe67ecfdfb9ad45cb467eb8feba14c654533cda0cfb11d1cdb1a98dd1d3f571f4eb6cf9bf683634fef65ecbfbc6f66d2e3eee86ee8efcdb3e7eae869d6da0d9f3fbd97b2f8f2e86fce7eae8e9d6da13fbd97b2faba27bef8fcd5d23df5b1c5ef3bfb73163f33bf7b0babbdb45699fdfa55ca06f64cd61f197c7875858f97c3afbeb9f25e73f57634eb6d56d66d79fdecbd97eb640b2eb1f1c28b8fbde91f7fd9efbd97f69efbd97c5975f883bf7decbfb4f7fb9beef65fc4dd2d389859decbe77fce6ef59f9dff7fd9b6b6449b56fcdc)) (branch 95 (branch 94 0xc5d6c811efad8a86d5bf86ad79ddec99b5e35b164b9f60bf75b32a0bac72bb13f9f60fd75b0df495cfea6f3ff5d917ebb5f592f76cf3e32bb621b233b39f110d99ede221c58aee71c2cb67771363fcf9faef579ae1b42bbfceb6674733c1bf0a7fd8fda73ecd8cabd2758b15d4ad928d9e1af49f3d5e29727faf3eca5e6daedb4dbadbedc33f56f74eb6d96dc6dd6de6e16bc9fdecbd97cb7babb1eebce6ba0ebada576b8e33621c43673afa037976c5a797774e21b233b38f3e23f57826f1e79ac5e75b10786bfaf171e786ccaf1fbe73fc3724fecf97747cfb388f1de4d73f97c75796b648b33c3670e3bedb2dc73f576b4cde9d6786be1c387161b9871e1c986cdf6d76e16e26dc6e36e46d99fdecbd97f776b69f0eee6db93f57774eb6dc9fdecbd97cf33bf3f57774cde9d6786e5f6dc9fdecbd97cefe179571bb8fddfad939c30f99ebaf4ff4e57bb7baf5d7a7cdf7b4777736dc9fabc5a75bb86dc6e19fdecbd97f739967b3bb9b6e4fd5e2d3adb71b867f7b2f65fc5c24c5d7ab6dacd9fab9f927bfdf72cef9dfa540ab6393dda9a66f36fb1dcee3ebbb5e6b2f7d2a1514cd38e6db93f578b4eb6a86cd6dca547454b6e19fdecbd97f796a733bf3f573b4cde9d67866df6cd9fdecbd97f08f1f487e262c44cc86bccf08fbed1f3f56434cde9d67847df68f9fdecbd97cb217ebd586f60f2e77bce7eaeee9d6db93fb 0xd97b2f97777e73f578b4cde9d67870df6e19fdecbd97eb884bc57f33f7beffba64687ba5f0ab7d6ca617277acefefad94c1bd837f578ce5cffdfd5b5efd2b5c21b33e1e4ad81399e5cdab5b927ead769d6d5b3fbd97b2fcb31b87ce7ead769d6d5b3fbd97b2fbfc35d4bbd0e5ccf39fab79a75b5dcfef65ecbf8569f33ddaea56fd0673f56bb4eb6ad9fdecbd97cb5d9cfd5bcd337a759e1777daee7f7b2f65faed249af6aebc09672f7cb9b7f2de1cb95e5f78724df7c6fd4e987dd315b7b4ef65fad9699663685be3cefec3c7ee5cbbd97f1374bee261e7efdfbbd97cef65fc2cf13a2cfdcdbd97e5fbe3beb668c323de7ecfccfdcb3f75e6a6bad93bf33ad912cb0cbf7b37f344fe7367f7b2f99cbc3665f7c77e1b334dafafef9fb42ad3367f7d7e7b63764be35b33497cff49b64f85ddec030c72e7f3ecdff5771f672ef636af0d7d6c8f63374cb9452572099bcc29fede9feadfeff677fee099c6c256bc797fb86ae6be6c59fdecbd97cb7feb9836d7a537ddd79ce5d839b2e9695b6d5e1df9727c32f19b99e197270f36cbfb55b827eaf2e99bd3acf0dec3830e4bedbcdc0dc93fbd97b2fefda7efdfaefe73f57874eb6de6e09fdecbd97cfde73f577f4cde9d6786f5f6de9fdecbd97d5df3ad9ec77c33bfe67efdb6f617c7c76fb9b7eb64e70d5da72e7fbbbff5d7be3c5b5756ee7f33c39b6f7daad753f56ee1b8d) (branch 96 0x3aff70dc0d753fbd97b2fef36d5ce7eadde99bd3acf0babed753fbd97b2f9f1af560ebf132c7e184b3972db578eb9fdf0ce981a04ef8edd9eee1e196dab4d510d309519b617daa1d30ba3a7eae1e9d7fb8e38cdb614fef65ecbf86057ab2c9cd6c714dbe77ef66f97ec6fab827e6dab9ed0e5e7c66dff74c46dd7e2636d5da3f5f9dfccdb75abaf9df9a7b6f96bf870fbda3fb39bdfb6c05a7b6c29fdfcb8272f8d3573f97c478b4c6764dde2db0db55a166efad82bad91607770fdcbc30bed3be5c397495adf11f2fbf7ec5b61b6acb9b5b2801cbf7e693bd97f773369b61decbe19decbe734db0da17ddecbe09fbbd97fccdb0fdeb3f7eef65fad9c4d861733972ba9e6d0bef0d33bd97f78677b2fedad956d74c7e263685fa8af65fad956fa885ed9b5b389b6720e5fbdf7c32ea6fbe77d26d77bebf3d618fb4e5cbe298cec9bbc1df2f0cbbd97f7866d877b2fd2375449f11ed877b2ff11f5b2ac1d2bf89ab6558ef8f3972dad0e5df2c74b6b4df7f0c4ad821069a6edad875d5b03f2daef6c36d5a5a1def65fddb5ad9563f677b2fe1845bcf6d8677b2f8dec2e41df1bd82ce5f16ab6e2f3bd97e598dc3b7156cca2f65fe677c7730efcd3ad9945ecbf865d6cd0e472c6edeb66517b2fcd36abad9945ecbf5b2055b20537cc9c7bdfee5d6ccaab665985796c377336f9f1e209fbe3e7ec6d7f2b814b383886c8cecf32e (branch 97 0xa5fd63f0b3e3b758386cf1aeb6f3a6972bef9b9e7e75b00f865c7ec6956c36d56856c0f32e6534d09258a997b0f0bf8de5d3db8255d797efdecbe8b33973fa6067f4d5cfe3f6359b4ab61b6ab42b65afecafb14e3f634ab6ab42cbecefe15fccdb55a15d8ae7f7e59b59b4ab6ab42aefd7ab066d66daa2efd7e262e3359b6af77cdd8d5244b69cb9fd3033f8fd8d66d0ada5dd77fdfc2c479ffc7ec6b36855dfc2cebf130b3ff8fd8d66d0b7ebe8c63ff8fd8d66d0bddfaf56092d33389abf132ebf130272e7f1fb1acda56fe1ab8a4afc4cb1faebe8c6d609b59d7e261e72e7f1fb1acda557f5d5fc312bd5804b4bde263695bf5f89859f71fb1acda56f9aefe292bf133618672e7f1fb1acda55b0db5577e598dc38bbeb3be7ccfb8fd8d86daabbf5ead4c56957ab2ebf13026d66d2adaad0b7f13a421acda16fd7ab0df987bcfd89fbf38cf36a776fb7136d822d71cd987c73661f84a886cd4941f7b70d5076fbe7ef7ef3f7bfc990fe3859afdef972c3178a4de2f5ebcf8cb079c7366215b26084a0efdf2f88ff627c67ef97c633b30b3c65f084dd31e337e3c070e2b6eb3ccefe9d42c6b3635d7a41b8ad3decbd97e6ace6dfbd9342167330ba6cccf084bed09a756146b3635d7a41b4269ef65ecbf5c93acf3d3ab0a359b1aebd20da134f7b2f65fafe44736f65f97ec0c29cad47b5e906d4fa7bd97b2fd7229df3714d 0x97b2fd7826c1619cac2e6d09a756146bada134f7b2f65fae7ed679e9d5851aeb684d3decbd97cef86b39b7f5d7ef8d9853af67f5a8074f9e9d5b21acd8d75e906d4ed63a7bd97b2f9df56a369fb96d097f56c8e5df0b7672dc55fc2c413977f0ba9753b18f677e5f3dbb43a57f677f6074afd2ddfd9ab6505d93f47eacb387f3bfef3da77ef643eb60aa6c1768fd6c90c176d05dc9decbfb45f9f39753b8ec36f0003bd7e48aa3ae30f65f521d8b5f943feb6474f9decbf5e0958d56085ace5c3f6dfd77b36d23f9b61f019b16fc884ac67183b4f2879f199fcf4ea871acd8d75e90709d78da7bd97b2fd7e5059b3f7c33bffeb367f3be3cefc3e043b4348a791632452cfca727cdb58dfd67e5393e6d9fbe1d2bd8e3cefff65ecad399409c7378d940226156733dd7cfd6c21ca175b24591cad9d64e2b4f7975b3ae6f4f7b2f65ff7e11126c903f139551bf2be61f4f7975b3ba7bd97b2fa4ea0f8f8c7faa8cef9ef61c5a77aefd6cab7aa8d67bafa8ef0ce57da7bcbad9dd3decbd97e695f642f4f7975b8ad3decbd97e84d5955477e4112aa75d1deced742537acc7e555a7bcbaf4836274f7b2f65fe3ce95be44b3bfccf7d6ca4decbf80fccf8dfc0702ab99fbad843ad91ed57cb6774f7b2f65ff7e11326c926789af4f7b2f65f59efbe7ed77c3df5632ddfccf2bed3de5d6cee9ef65ecbfc4f2bed3de5d6cee9ef65ec)))))) (branch 114 (branch 106 (branch 102 (branch 100 (branch 99 0xbe93a8386d4e95686f3bd6c21e05faae0ce5e57da7bcbad9dd3decbd97f59e57da7bcbad9dd3decbd97ebd5a30eabe3dfaefe677d26ced41d13076bd5a49a0d67beffff33df7f0377d4ecb795f6675b0872d89982eb6458f1157e96bc4c6c4decbffd875b087345dfd42f3362efef3bd97c59b177ea3f4e16440e6837e85f130b3bf2fde7ece33b187bfaaa0ef86719d97f01f8a7be550b3dfc65b16c4b3b7f79f162ef9df3c1d3dec4dffecffd67bef91a71f7e6acdc55fde77d672f8b3b7f7867c6fc61ccef90b97bf88fbfed67befff9df806dacf1b1ffdbf801ea8769d2fc8fbf5ca3953611d3e47045c2651cfb754d445c26e35d4e047bf725b8729c55b845db69f4d8a6e32c74d822e22cbdec432c5b08b80e06b60d66c074edf4d9a66f27129f55e8461b486c74f7975c3370db3b976fa7bd97b2fc9c2387bf7e4cb4f7975bb1d3decbd97f59efc9969ef2eb763a7bd97b2f9df0191efe4d56ed34f7b2f65fe61e26e30e77d4d4f7cb7637f9e75b3adc3a57b1e30d9186caf02db537139387acd7a41e9ef65ecbe77f6d58c4e4e0c61cef8071672ef87b6ad227536115874af63c61b361cd674bf23fa65e9ae4ddd8e9ef2eb768edb4f7b2f65fa4a7137349efa83f3a9677f26472c1be4d79f3bd97c9bf3bd97c59decbfcd674bf23fbad9127637c9c56c9e5fc58d79ddec9736b6655ce4d9afd9efc9969ef2eb763a 0x7bd97b2fd6c3f1d08e26d5527bea0eafee6decbf51ea8e799efbe2cefeb3f736fd4caa3d910622fe66c45fad9b25780a9da7e74bf23eb986b0016e674f7b2f65fc66fd9eb5e9ef65ecbfe3cd35e9ef65ecbf27e67bfdaf4f7b2f65f966bd3decbd97eb80127506c0afd8a736f9cdf7cd7a41e9efedf61f351acd389910f5e052c3e69c7587cf987eebc0a5e3fb4eda64f1349e8074d91acefa191b99a8386e26630fe8d067b9d55cf0ee4eb4f7975bb9d3decbd97f7d0af4d5955df9b417f1561d0a4faa98cf3cf3be7343ceffba627bfd7d03d99dfda734361435e9d7a41e9efc9f133b29b33a5f91e5cdde0efbf4d6e26de7efdd66e2b7b2fccab3acd89ef65fd67eeb3715bd97f02a903ad9a957d2fceb61f927bf5d2ecfdcc59d2fc8e1decbf2ceb66517b2ff3ad9e45cf7cdc66e4d9aaacf9b117b2f8799ef622fd5a7bb6b1677b2febc4de05667eefe67ee33b1ccdff557ccef65f0cefeba5df7c4be609353614e6f983b7d89d9e67cf4f7fccf9c39b6218535f9edf7b6fdecbfb1d24e97e47e7569e5ec43b4a8386fb5f30c31bf3faf02a5771362d01a873f7b5d73f7fc9c33736ed05af4f899bf1873be09b9b5e907a7bf187f420f7f37377cefcbf719d9ce6e0056c13efdf5b0cbef6cda0bd17c79c6767bda0c034d2afb003a84e5c6b0253ee31dff9e5823c5edf77ba7bcbaf483681d3decbd97c2c11cbcb0a77f) (branch 101 0x4f7975e906d09a7bd97b2feda547676672efb9a9386719d9aef65f2c2df8c362cefefa9d968ec3e67c76fac44bd7843dfde7efddecbfacef65fe67bef65fde77b2fd4d1fb6d66cfdfd82cf6877e59dfe359b96626b32c471d58997c434dfdd8a3bd97eb66872da590bd97ffb1cd0595ccf6efbfb4ef65ffec3bf438a3be5efa9d968eaf3da71b35be95f2dae016863f3eefdfc4d39a9386b38c766e58d9adfcefef3a9d2adfc25369dfffa22513ceff3df53b2d8edc75924e589d9e26b8b1d5070df6bda37355e04595962764be37f03b99df0cc4ecf135c7ddf967c6ff3313b2fd73f7fc9c136017a41e9efd5894630f019361e363ff58b9bd473d9eecb7395a8c78d83dda9cb58d4ed51a7bcbada55aaf4f7b2f65faf02967ce35af965b4f7975b4ae9ef65ecbf8fe675f43ddfafd06acb1c6cd4ba9a1be9077e5e623a6af6799f1e3bda5789c726777dfdbceb6034f765a92a00cb2c7c6fe9ef2ebd20da574f7b2f65ff596e7e18d26c49d41f42cbe7e19fcfc3424d926cf6b38d83df7f39b5b3f28efaf56a167be36684ece7341c4ddff79f33be36c2979f3da7be366afd479fb31e7be36684ecbd97dcd71aa63f6671b35cf6df9b5978152bfc8af67a20b3dfbc1be7bef8f3df7b2ff13bf7b3c7a51800159ef13b2f8f313b2f65fccefdecad873e7e1a326cf49cefae4d93348b38d9ae75e257f69df3bfc7d6a567befd 0x6c007b3bd97f69dfa15ed7aaacf8f60f8999ad4ebd20f4f7fda4f7b8fa8386f33be3cefffcdacde84804e6af4f7d24425c6a17c4cd41c3565acbfb4efab5c77f9f86a789a912b25378999a7e265a8d7a41e9eff1a543f149cfc4cdf8c38ecb73d5a4f3de20a2db3ecd7b758de6f4d9b347c77cbdfee06a5b571b1ff9f62d80737ea8433db2ab31e360f7009b96bd8b67f4f7975b5769ef65ecbfcce5c6c1e559a7bcbad8bd3decbd97fc7932e93df507d0b563a42f6f866f8f275561c6c1f3cefe7afcf33df7f89df362d7a41e9efd781065587900d3de5d7a41b3fa7bd97b2fd65e05b7c371000ea0e1bccef96bf76c8e56d294dfafa7a5980296200cb4fa7bcbaf4836a6d3decbd97e5867be35bfbf2d3d37cb3a7bcbada9b4f7b2f65fe671adfcb4fa7bcbada9b4f7b2f65ff1e4e7597875fc78db158672e366a36c6fe15dcce5c6cd5f932fb7c38479dfbd91b63969ce5c6b5636677cb1f5b0522f4d9e677c33971b335340f8db1bd97ea6b89a4d959be260f99c6ccd58dbbdc6d8decbf5b0fdb45d6cd03db35e77d271b6385754d1fa4d9b433977b2f9decbf26c3bfae9687e8db146bccfb13b3c5898f8cfa8386afd87b7c793ebe75e05535d2bac3dbe19019cb13b35d4d4deff32d94b13b25fba9a9bdf932f535c4d403a54e5c6b56f989d9e2c6f9df56d3cf98fdb2eb65547cd4e69a9a308bc29a3667ce5e71ddd95)) (branch 104 (branch 103 0xb2ab036ad0b8d8ffec9896218002a567e71b3427678540f8cfbe71b357f59f18d9abfc6a69501dec6a859efa83abc6cd5f0e95fd9cb1fe2e3135e3f85454d1faf649e6556d5c6ccf1bd9266c3df5b04fe7c77c75327bfdcb87c008d818d8ceb0ad0cd4d9531ef18a819331b34d69e60c8a8bfecf7b5a5f0cef9df8d9ada671b357fc6cf19bd7e18f26c93640be6afc6c7ff8cc3bb4639a9d88617d439c6669ccb546fcf4e054677ebc08c10f7f80f7cefcbf7bf8f335ef8cecad8653de1cfb39eda9d3eb5479f702a1927ddcb22c53573c6d952aab9b8998c60f6fc7366e0d7ccc1379bd60ef8c766d88e6cdca1e2c7583bf10718ccec48324ee3649e4cbc8778cd8e66f72c726b72c7366e08e41ee0f699bcc337079e60efd3648a88c551b1014c6335b13b83258c8a8e3bf4f7b319bd63d78838c667624d06f6626a3a3ae6631d9b4f7c753ba6c8e950326b3d7bf4fa6c8e9511d58be63e31d9b7dcccde3be5c6307b7f7c7549a6c161cd8e6cdc11cd9b965c19f679c622b624639bd89cf39bac10cc3078f9c622b620fdfa78e8ec63b36cc720f700f0d6e68462ae2579594ab39f8fad81ae61cd4f3ad9cd5cfdcdccc24a91fec1c5243b33c92cd876266fa67faf9c27314c2821073c57870fde23e120ef10080a77c784ceb82e4b29096c60ecbc594fe7d938401a8c254498938487a1c93ac594f654139e6825fbce892c2 0x8971b961b171961c612a24bc84243b0c46b65fb08ad3e10daeba8610908487643cb518b29ec87e9ec25fbd88d7e14c1d5cf26d74ec2121090f2758b29ecb5e9c76c34fa6cd0276adb46ec0c4feb7722d44f1ec97824d5f3f9f64e115b01965564b8195f08487616da6d84bf7b11bc195f857c2121d90f2df61741ccdde9f4d9d7004f99c164bc126ba9fcfb0b77825392d6ebf4f9b24364a90ac6be586c129c9617e0bafd365ecd5c076437650dce9d71bf5bb2f165f5735fcfe708a7432caac9715701e9c243c272ec86eca153c2bdd3e81123181a048de1b24ecbc597825f537d76ee27f3ec9c221c8c254496831813848781a776437650ad5b034d9a040592765e2cbc12fa1beaffa15a9a7d9384cb0cc93b2f165e097ed3ebafdcfee27f612c25ecbefecb3380ce5f38424b0f39f6406b5e721d7cd93add93b49fce114e67090f09d69f409d89081bb213b1da3b99fcfb2708875384878187d366810113b1a1a7d9384cdd909d8ed3f71fb99fd84b097b2f8d84e4ccf5cfe708a6b0f09ce9f409d89081bb89fcfb27088733848780eb4d9a0405dccfb27099fed3f713fb09612f65fa09025353cec2584bf99d04f58be6ed2c25ecbe7612f604d4e7082eb85eb605f939a084a1a0931d62cb3162eb63231719bb87733fb09612f65fa094bd4e8e70937961f36869fd84b097b2face709368274edfdf99ce126cfb2fefe67) (branch 105 0x7b2f8b39c24dbe587e7e7384d5a7ce7e3412fa4e70936b629da9ac21cdbf412ac5a79b5b14f612fe10d5eac061ce0cd83367e9e74108d4128137165fb80f3cfdd6c09d84bd97c99cb98e61f1a12686276673fb09612f65fa0947c5a57a3ab5061cfb33a09d1b612c25fdfccc3d7612fd04e26cb5e77e69d04e5cbe8d81f3a08a79c2353d84bd85b6bf4b1f692d950453b53decbf853d7ab2ce827583575843aed2f3397073a08a7b097b0cb5136c21cda08a7b09857d7ab65af3833ec82d0c8d856c05eba094fc2bd3aeb82ef9cfb1a1b9ebbd97eb64fce5c19a1dff3382d0d4114e6ad81f3a0912a0912768d0cd5de74100f7ec25fe79ff61df835feaf0aea093bad93baf3bcce5d049e3b9a0860bfece820e9dcdf82741074ee6fd0469576913a768d0cd5f612f65f2d84fb1da343357584bd839a9caddfc25041c410670903795e73eb7d2e58385ed7cdb96fb5d6cce9aef5d7cea0fbd75b33ac2ec36ba1211aedaf67f3ec9c2237d3848781c0d36681016ba1211aedafe7d9384cdae9aefebd9fd84b097b2fd2daa782437f66dcf96ec2df021b5d35ecfe7d938446fa1e07034d9a0405afe7d9384cdaebebd9fd84b097b2fcb30e7f3ec9c223770f037da6cd0202d7b3ec9c267f5d4fec2584bd97c0dd9d043d7383eebde6c25ecbeadf1f39f667612c25fdf2cefe5c03be939c235ed84bd985ed7e2659b5fd84afa1c8e 0xc25ec56f8e583612fd6c5b9702827ac5f49cbad8366ba6bdb097b2bb370bda08b3aeb336bfb086d75612f605bb39c240df579ccfb357005e7b3832f98d6ccdafdb027f612c25ecbf4129704f57027d94bfe87ad944ce7f612c25ecbf5f89b5700f6cfb339fd84b097b2fd04691706709970b58d04be6d83612f81c239706709af6ce1367125f3a08eead940ce0d84bd97e097176ce1339fd84b097b2fd6ca3c12e34bdb384dbb65d6ca0673fb09612f65fafc4d85d57a3ab8e7e73eccec2584bfbc6c217203cec25fcb9277d1ca3973846c6b097b0e5c1bf86357ab2cdb22c25769799cb834114f612f6171e5c1c326bd595c93d706bce682449b073fb0ec2584bf04f6d04f3ea093c6c1b097e82713412e24bd6d83b6fd7e26a093bad93b2e5504305f472ce7095b21cd74d82d91612f66d5eff84e6bf84c320336bab097f99d84bf5d3b412ad4126f5e6eb3ad9386bf6c9b09eceb60d9aff5d7d0e55da5e672e0d6c8535d360d84bd871908d746d838650272eb64d1aeac21c13975d335e6733765c095c29f87cf772834d71672e67b0eb62633f7ec3d9cd973844a7973bebbab4cc0397b3a12e825ba825783ad99f0b4f60b65b66366cfb27099b60b64b65b67cfec2584bd97cb85cb9555f98ffd324f61306c9a64f4d4fe7d93842e6584039bd73848413b34d9a0404f0cdb097b1b327d9384ccf15f7fecb9fd84b097b2f))) (branch 110 (branch 108 (branch 107 0xe2d06f80c0f9e7cb99f5ecfb33e76133ad813b097b2fd04a3d561960d315bf5f89927068229ec25ec3bd97d67610e58d91bd992d2df73f7ece09a4c1e69be5c6dfec3161decbe72c6c8a39a7ce5f7ce8243ab6439d7d84bd85cedfeeb64e1d7decbf03a05d1ad938bd97ebf135049b9efc326824e2c2172b9748ef61d04853af7597b02e99cb9f8f9b410dfcf7ed31fcba92f7cbf5d58cf1009ce675922baf2bb1eeb66742e0d7cfab667dabb5f5d8b1dbcc121733bdef1699c1168efcb1785de6da6da8db2dbb3fb09612f65f2ea40eacbe7ee5f310d820107cba086f95daa239909f99e1a986cdf6d46d99fd84b097b2feeead04ab50bddc36106f66aac3e7be07687cdcbbd5c279b6cb6ecfec2584bd97e59e73fb09612f65fa08d2ad91dad90259fb83361b4bf9768d3ef9cd9f65fa093fac8994ef65f16736fd04692a48f7c6424be7e7384cf9df825ded7384d77c79dfad93b1e72e7099dfa0956c12a63f13799cbc366bcece7097d262fbe62e6c249e46c217237c6421d6c9c5fa0937da75b271612fcb2ed56c9c5fa58f1363235e6e0491cb9ffbfb627f411cb2b65f5946427b8cf1009ce9106d38189af39d63e827d6775fde6822f266ce5d04a4edfb5a7e9db9c0ebd77a57cf2c24dce5fbaf9c584c5a578f7d774d2c933975c9d0379b3b32eb6669612f65f3f5e083dcfe823965c0f0d0470fc21cbf6bbd92bc50 0x7dd71bcaf1d11cc84ff33cdb7db867f612c25ecbfbbc1412ac3e989c4d8255f8995c53cefe677d1e53f6d896130c4dabafa31a824f70d2d9c530bcc179ebd2e57a3ebcc37e95cc5a72aa29cca8a73aa3eaecdb969cbd1d3fb09612f65f965bd0bcd060fd5d9cfec2584bd97ebd586c265e72f435dc183f575f965bc6e1faba90b31bd97fcce99e32f32e807411b5f573731d04eaca538aab673d0d841bd837d5a83f3f3a086a0fecb9f667ee824d2c2584bf4127706986dfafc4c5c4db7f33f77fcfd97328201efd7150f3da1ebb097e8255b0486f6530389b2e09b445f9a7068272e5f4624fdd04874e11a9ec25eca4a1960d341bf5f89b2ca9dfda741270d4f7b2fcba6cfbb0d84a53713614f5e6e741270d81613cb4e7073835e73ef33a090ab097b0b832eae20f86f87b65cfb2824d0e69d049a584c222bccf27258996999d13f7cf7faed7310d9341ad8ba6d279199e04cbf61d37a3d4d2c73577f7d0415e1a00ce12b645b0df3c3664c8dfbe5d19696d295da0e7d937dd5a6649391af5b0172e88e657b2fefa0956d65d86d2bd97eb671350431ecf11a77fbf5e796f23070e683f435ecbf2ce9cb7d791fa1af65f0cde46f65f9c256cab179b7c11f7d26d64dbff4357e7ac396661ce56ce94ddedbb4f558cda592a294ca8fd65ecbfe969ef791dbcef65fe74bbf762d3d041ddecbfe67cd1b3397edb61b7e8237a596f) (branch 109 0x1b66f65f83573a1ff99d04eb0be672c6c8dec1bd87e9d1cd62c31741064ee6f9f99bc8d048529d1c1971909ce1f4b1e898f08d74da4f22ee0e3212469584bf612fefa09561f4dde26c12afc4c09c1be77f59c106fd6ce263be79f9d84bf8b8da7063c23c8bb8835fa581b097ebd5ab655a8255b3a09c4d5b3898b64f23612ff99b6b36f531267612bf3d616209d841e72e0c7846ba771612fe15d34ffefd6ce26ad956a09569a72db25a1af96befd04128d841bd837cb64c5d04c92fa38a71e123f63b46ba6d2791773612f6172a3c235d3c8bb9bd97f173b4e3c23c8bb9b097ebd5a82558baf1e11da5f38f09610de46c21c7848fd8ed1ae9b4ac25ecbf34e3c247ec768d74f22ee6f65fc32282558338f091fb1da369584bd97fd724bb2f237b2fbfce977eecb3bfb4b791e11b4afd359a46da55eac36106c20df59c7846b662dac6c219c7846b66b138f08c5b58d78179561cb9fd5c67f4d2cfe3c2324ed1ae9b49e45dc584bd85b28f08c93693c8bb8b098626d336e26ba791771612bd5ab6558b6e72e7ed74ee0ec21c784649b4ac25ec9a72e7f1e1192768da4f22ee2f67b36d27913c32abd5ab655b3a57f131d7e262d81b69027570ae8f08c935d3693b8b09eb9672daeac257ab1ed2ed263c23b8af562ef4b1b42b254b669161a58d916ba771612bd586f60dfc4f632f126192c047f6594d3ad847e567c8f83a6cd0 0x2675b3ad99273da7b09612f65f02cceb611ac25ecbe791f3ad847a53fc4d322d21e83af96a39decbe674d46d324e7a4095993f4c9acceb631741d7c33bd97cc1ccef99d6c62bcc8135b4eb611f7e5667612b647b3ad99a584bd97e409ccf3b097b2fd04002cf5df38c84b097b2f9d6c62ebcef656cab50d3f7f61d84bfe67cf4d94121561369575049a6d3b09b0fe675b08fbf9c21120e81341d7e959c4dbcfdd048adecbfacef65faa0d6cc7cc3177ce8242b3a4e8aab6444e8257b3827bf9dfa087e0ceff99d04af6c42b3e7e7beb805e65cf584bfbcfdd0b2ad84bfacef9dfc4f7f67f86b317a04bfbcf4097e0e71bb3de748428eb59f3d025fde77e061733dee7afd25ead186cf79660f7df8c360677d7186c8c3ace3212c25fffd99ef33ad8471211e65cf584a90e260690a7e8291210ffb24086f32098908c8bccc78432b2b09e60d2bc367186c8845da6023e38f867cf9f3cf4f612c25ecbf48ce26de7411e99e9ec2584bd97e9b9fd7f087cef65f26bbe8755f2c3683b4f7d27cda16c262d2bcde44087180426bbf6ebbe93769612bd5838279e9ec2584bd97eb9fa409410fd4115105276136ac338c84d7612fd04546f3bfb4ef867612fd04f76df4c3f4dafeed186c0fccfdc64258433c9a8ec11d0425fbd7be824581df7f197910e19e9b2f9dff33dfacf78ec31fbbd97e447eb1d883f77b2fe32f410c63b1bb6b)) (branch 112 (branch 111 0x61f9272227fb0f9eb17412817cb15cf4e3f6af7d3125b5c031908ed0ec75fbe39aa4fc65f7642b8076f3c23da26c2504ab61121d2ecfdceb9fbfe4e0a4f7b9eb09844ae0d7f22ffdf4e469e27a30f0320b3dad137e95756df4cbf4dafa122bb4921d3583f5d3b187827190919d95cfd3359135ad7efbcb85b03ab827cadbf2de72e00be63f6d04a4e6d6cd76d7fa7b09612f65ff84fec827504c3a820fe7a7b09612f65fccc476c11db2f8b3be40e1085b7b1d7efa4eae09feeab2c34cab0b5b584a0937da77f1055e6e0033978f9e72f7d700ed835c8d612f65fab2e26de719099e9ec2584bd97e8255b0afdb4bc3f7c22999c1d3650e1e584bf4127796dcefa3787a04765612f66d37657f1655e6eb36b6b095fc88e0c68eb097b326675704ff7cf98674e127e83afd317898eff99eda090a32dbc18d1d077d700cbf7bf69eda09490f6f9bb2037b9d048ae9ec2565c4f857d2eefb612fa360624209d9e32fe24398f1ed79612f6531f89b0b6da6242584be7f09fe624278906bcb09e675704ff197f120e09d9584bd94c0e26c2bc79834d93f573f7f67fe2422b60840cfd339ecb3d073b21bb2d3d84b097b2f9e7a7b09612f65fccc476c11db2f8b3be7a04be03330b6e238205bc9d773adb33bd95b334b097b2fd0469620be13fd67612ff99d84cb6e7eb793aefdf3053bf409a0ebffd82cc3be7412147cb783c457222f 0x3aedadac25ff33704ec9adac2034ddfbbfec93c406ebdf797018559946300893a0962b097b167610ef602b3df9d84be3cf7df797f848c36460101f33f1201d84a1beed1804caba2b5ebcb8672c44bad075f1e7a0ebef2fe67e32e18f3f19788cdb14e534ab3e50ab367decbe715e5ccfdd0eafc56cc7d219cbf719d9612f67c27f646010ec2249a3afbd97f7d253d323009be95fd1e4c22c8d1971b71cf4f1908e098dbd9101b696023ee79aac23f99fb8d55f855f338d55e83af9398d55cbe71b97bd97f79c6aafc2ae3642f65fa0956a08633bd97ce3557e1579654b611aabf0ab17a0ebf411a5e671aabf0ab9366748a28c1ccfdf3d075fa4bf131e129410fc16552627678cbf8558f1736c25ec2cc78cbf855cb9b7c7989d9e32fcef65f59cd313b36df721410fc7e32faec2413f197b097b2ff8a1a3e009026b498fb097b079f3bd97d663ec273a0800aa63f26acca24025c6e474f34331213c487855b9ebd910fbc8e023ef32d57949013475052938d55b829b505994da8208a6fe208914b8d6aeff71aab70552060bfb7c39e4d9e67be627aac3f565fb38ffb096c3ef9b82a090a036eb3978e242382f0abcec267612fef38c84705612fd4155b1911e7e157cefe32f34effc22b76798908e0bc2aec25fa08d2c644fc2aeffc27fc8124d9275c6013cb7809d41118484f0abf10561209d41310c484791b09b7c33fc79) (branch 113 0x3649cc484f104f23610cc484791fecca4a26f5a23011e5da05aadc13cca4c48413b1aadc1789ed07189097c798908276355df7970e9b07ea55f677c27c24136abd0719b82f105e27a0c49ac047976857046e0aff809ae257b6bbcbb43d6ce26a08638ada0f2fe2c9c179933705e20a2b70e02346382da9312104ecff1e62425f8ad0cf2ee9a6f8591f882bd926c24f2b047074091d2f2686e08317e741337a0832681be58211b55b55b9e8c848986773808fba06896ab6b6242c20908e09e47c64623a6c4c047dda355b4a3c8c46ac5bed3ad56cfb5dbc8ba0118ace400e5219f6187a7d365ecbf343a157d0f58b461c7c2287d705a61150ec5d0ae4e9588aa98dc7848f15047eb383412bfdd6cce834c887928262a741e2827f3ec9c516241d365ecd58a7403741a7d056b741e281a267f3849c5058ad3e8134141ba0687f087f140d133f9f64e12714021753a6cd0202d0fe10ff443a09f64e12c5584bd97d847b3821394aa0c199889fcfb2714589074d97b3562b4fa0ad6d133f9c24e282c569f409a0a0dd4b44cfe7d93849c5018a687d3668101753f44344cfb270962ac25ecbf412055b2053151cac44fe5626082d0ed113ec9c258ab097b2fd76924e5cbb097b0ec21cff789f7b2f89fab1073f972049b5eef62ac25ecbf8a9af565989f612ffb313ef65fa15d277b3ccf789f612f89eac49cfe8210ec5584bf2ce7f 0x41087612f65f0ce7f7b2f9df3bf42aad99cfe823aec55f3be77ec25ec4628e850dab610da1ec5584bd875b0877b2fe11136bf38d7ab188ffb15613cb1a7410653f752d0f612f661133609cfebf133439d0453ba9af56bf3f99952cf075b2a942aa9eb67167d906289d9c786deb650628b97146b602d64d6d3ec9c258ab097b2fd262a703327c3674b2b1873f9f64e1271406cf4d9a0405aca7d9384b15612f65f0b667c6c5584bd97cef98fbe3cb6f2c19f641df5b2a91419f64e12c5584bd97d1bc2df50a1b6fb097b0ec279700e820cab8aa7fbef65765e1775d5f7e7f96f0c7fb9c55048b265d8abf04e5ce2a825025d84bd97eae0dbe663fdd84bf61124e62efb097b0ef9d842e0cfb208fdf5e1562af65f823e5d6cccb7cbaf061e1c4e10faf5adf1bb07efad954d5c43974b9c560d04afce120c5e224270dd504a0d27b8e22c11a083f14104f0b9b15612f65fa4d54e098fe337d833ec9c258ab097b2fd28777027c78d84bd97eb61ceb9fb0941bf33367384832f8c583bec5584bd97e067cf768a943db72b454a1e33b15612f65f8a7eeb60727fbf7d8ab097b2fd6c69613d5fba7cceb8aa7fbcefcff2cf9cb9c25048b1d8abe77b2fc12d14e1282502c25ecbf43a7fc4abe825026d8ab097b2fd04e26ad9c4c2ce82502f65f3bf429a562bcce5d04a050453d842e2cb8277ec22ce0ce2ab6449a7ac25f3ad93cbd97)))) (branch 122 (branch 118 (branch 116 (branch 115 0xe09ce2ab64f1a7ac25ecbf41389a824ef09eaf3bbd9e672e0c1975b2155e1562ac27b3af34bef67139667612b64cefc0cfcbad99948138fbde77b25c5ad873ad9997be35e43be983a30c2e11cb9f66b10e91f5c17494cfe0ce107cb1e3e3213dc5f8a9c541f3f39b4124f3ec163e8548b141f5ccb9b0375170b9ad96283d8bb15612f65fa69d4fd9ce2a82486c5584bd97e8255b2dd1c5bf410fdace8275f5ecbf4134f0e18637f2e318f17411082e5cd9f65048b5fa093fabe36f1a1ce7a09c4d5b389a827ad8b31f36f65fa08d2b08aaf3974118516109e71cd981d0a894e12b644ac55ff67c6854f2c55f7b282741e704e7095b2797b2fe17341389a854ef0c5af3b39c25fbd8931fff065c59c54e2ac55848272e7157e82713525cdb81d5e6f057c70c5bd9c45fb1f1e2a824772af34cd94fe9b78ac6424645414d6c44fb8f151e1039a9974128d062d04c7814a6a822b41334b157ce5a331410c74128b153411bb1e2a3c20699f658ab097b2ffadd1c5e31e2a3c245a09d1762ac25ecbfab8d4a1e26a4e68c31bd9413d6e5c50cc7c784b097b2fe18b04f8f18f09c6c25ecbe77b2fe1735b0c636286c20dec1659df38f0954041bd97e09cb8f0962ac25ecbe77e827131c50efd0481799c78469cb157b2fd8af33833848f151e128242ac2516369c78aa09343b097efd8455b9c1f3a09e4f57dd131e123f6360b1d62ac 0x25f38fd9612f65f36c1b157f0386c50d841be71e123f658ab097ef6233a7dd0aa99c78a8fd8d86d8362ac25ec2d147ec6c1b15612f65ff671fb1b06f65f0ce3c547ecbd97e96ba30ebf131b60df36c1bf82d34e3c558abf14b6d1e29b0db06c55fd677cdb046c50df59c7ec69ab15610da6ac557817966cc7ffff647848fed28d86d8362ac25ec2dd47848fed8362ac25ecbf04e3fb61b60d84bf42aac0718e3fb61df31671fdb0db06fd313461e18b5b389b09c9a72e7d91e123fb60d8abf038a6d86d82714e3fb60dfc312bd5ab655927175d6ce266c32e2c7848fed28d83612f8dec1bf7e06565c67648102e36fad953dfc633b2825be33e289d9ef79722fd6caaf18bbfd85c906572e27304ec1f412e621f8d6cb78b90271d61f11e21f773777404ec1212b654f88f10f19d85d2a651f3774c4ec1212b654e8254e93dc472e2e74125f5b2ab19d9c33e1ef1213d83bba98c96337ba4fc5078d9e02729c753f093109c3ec55ecbf31524e589155b0a362ac27b3ad851bf8a0ff87f2eab43bd9266f5620ec5584bf8cdeaeb1cdb15612f65fc66e4cdd765eaebf99cbaf731bcdd7a6d84bd986ad313b3bfe4cdd765f29c688611ec9282443d42d5b9216896124a991ab50aefaf56e419a3246b49410fad79f4c55cb10d3af63c97f60675b09f2f4150ec1fc6c5584bd97ffb33311db2b66357e824fc5988ed97b2fd8438424) (branch 117 0x3b2b66357b2fd6cc6b2c49d6c27cb8c84122a1d89a3f15b157e907c4deb0877b2f8677b2fc13ad84f87656ca0584bd97e8255b083ad8631675b09f0ecbd97e09c3b2c5584bd97e8240ac5799c18765048558433bf61167ee4d9061d9c77b44584bfecf7c3b2f65f7b2b67131efbf8447fdecf33ad84f87658ab09480e268270ecb097f1b3fb2fd5f80bd603c261ece6d6419df31f7e4931c539605ad9ecfeca863f799d6c66c3b280e8c6bf46ce0f248a2e6d7af25fd90ec3b09caf1afde4bfb2a23a774fc83b5dbd99d22855ecc3bd97fccd37ec25210fc9e425dc3c97f61939bfc567befc13be2d677cec272c23603d8f25fd81f99c3b233ce3bbefff6624fce8b8aa30d97e1d92fdc9b37d0428ef8edb21f062f11f264a7d91cd98be2fe821b07f117410a31cd98befa4a4b795c361b08f67da926ca9b8f96033de35b228f8420fb157b2fa30bacfdd04268915bb13410032c7c992c222c5584f67bc48adf62ac2027bec2491f26c93f13de245467658a1e762b5f15ef9fd0481455ef9fe027be2bdf3f915becf7c51f7c1d6716f9dfc5fd23cfdff1d2579106c1611ec753e26f23819d0a24c512287cbb157e09d0a63cbb157fc22e457c8128fc9a8555be2be13ccc48a1f1ddd8749f36858949fba144912284ecf1523ec25ec5f1a09028b809be3a094cde26f67bc4ecf1537b2f8b3be6276584c1793a6acc54134f33e3 0x18ecdbd4289224278a9f05ec55ec365ec51f82f8446b3d2a6b25d9dfd9ff04e8531ec5780920a90249cc4841ba9e58a639847b1d4b9bcabf89b09047b8f1bbeb157e8240ab6408d8471f7cdc7d8abe24211c612588d9f1211c7d84bf20a902713612c55fa092c1212c2640126c231424509d8e3ec56f1b09c4197c703a6d2d4fdc4d8471f62b59b09ed26c209142766fd677d24fd8a12284ec71f62a8e744e26ffce415450fc9361048a2b56118a1212c25ece47196611ecfe6dd4bbf63b84e2adcdec12299771f62ac25fc22641527ccdec65ec55fa1556af56b0941204b37b197bf844acdec65dc7dfa39d1320a8ab3122997b15612fe11327ccd97b157ec26022af7ccdec61048413dc7d8adfc41e278cdcd361048413ec55fd677eb9fbf92d74c43f547f673a9ac97677f65fc224c4fbed1327ad07ebd9065f089d7bf588ed919d9163b6ce23f1b2109cb00d38c27e81a11a219f79be001084d9771f62ac2626cdc7df93acd97b15612aa4555eac1a4c4f65f137278b5da40a30a6e3ec5547c0b11e6e3ec245371f6120cbe189a522b43f71ddf204e3bfbef862e5d320edcb18d34f67e15d4bb36519c67e55aef8edb28209e2c1f759219467641897b5b2ab8d9c60f9cfe999d8de8345dfa048e9171d2223ad031463363f809a6ce513231640921790e6f8e9a5a6c1811f957b18ecdb920483be3a68f3918f186cdf1d32)) (branch 120 (branch 119 0xe3a45c748a93647026fce7232a445488b8b189cd8f809a6c817bce467c8137c74d3d60ad7be3a67f391a526c93251c516e28b18e8d8fa6cdf1d27b409189cd8e2311257b29a6d93649f9626b8035d7dce1eac5d0adcf331bfd9f17e7f160f18df37e29342ea942ea62d30321c634546f9996f38d15ce85e5d17088fffecf8a8d175b33c8c8b9fcfb271538bd999a4ae7f38a93649e1f1a101ceb9f03cf2cb2668b48736b89a37c645819b9a202bcfdc1db48fcfeb86e8506c1db26c3a4d67f495cfe1161ae85df51909a762843f9dfee0e70f9121343ad95430f9880aae0bdb48ccfe4d948fcfe85d27d6436cfe6c645e9f6d22b3f9a1afce6df833637eec5d0a8fd048fc7ec8f091e2bdcdf84f8ada1ce126827362fffc57ac8cfd3ef6cff98d74f761308f8990f72048f151e2c18f179658b37b66c78ab14bc26a82122b6123e2e71538bf60ce2e1099880b90250bb2039facdeda14e5ad9498f171e281a4ad028202fdeda16e1845c78b8f14202e409412c7132d36ace51ab3beebee7a15b9c2cf0d04d3e82bffe13e28f16749d89eccf4e2b09caa7cf358d6cd3e81341549d89c7f8f17342515398f4e12b61139fc54fb2709aeaf64fcfe1046c5fc27c51e7be0f3f8a9c24e2b16761398da2be13e2a7149ef6c22b98da2be117ded9706badf81d9b48f94522a513ffffecf8af8bf27d48f585229611fb3e2e854ceb64ce 0xbccefebd3e82aaf62f1fb23ffc5c78b0cf08ac23f0958cf695b157b2fd22a4548f9145afd31b644c79cd9f67fd7cfab667d42b3eb160cd9ffc5525437160cbdb38483b67095f3ea159f4d01f50b244e11742e151e2ffb3e2c1f3f8ba16f04cddbff48a05c583076c78430f6d8aaf9f27ba179f5043cd0b604b83be3c256c242e6fb9fce2f0959999f33b097e824beb65ce38137fc7366ff8e7dff7e85ddcf16789cb177b2f88710d820104059677789e2760909410e149067e2cea95df62efeb3c59e11584ae272c5584beecda29a55ce4fe70938a09377e2cfc4e784c091424209eecdce34c69f409a0ada1bb368a68f695738e967f3ec9c24e2ac5c82a40926c93f2cf06ecda55d2cfe7d93849c558ba1545a0945af457395ef75ef789c69898745efa16c7a6d1ee85b222d7287b8b079859f766d2b3849fd7ce2b667162ab648a8548a85c8b09d74b42f3815a0a4550ebe71628568e91f43ad99c629666901a701ef8d04e8fc27a8544a8243b09d74b49fc926e74973da68218f8d04e8fa1794584ad916a1516a5147a9458e351b9cc262c5d8ab097b2fe35625b1358cbe325ba2fc1cf1fc04f02b549ec98671ff84311bd90fb157b2f9d8ab097e1f00bd1ce5ddace0293b0846efd77bec3ace2cec25fbd9e7b59c7cec27c250be77bfcb31b63e26bc128aaa3dc1973f0adb6b38c23eb311b0824250428d8ab097cef9dfc) (branch 121 0xcc46c258abf2cef90ad762ac25ecbfe6742c943792d296c25ecae7ec44ffe325264ab8ab60a6718493247a04b157b2fa4f5f762ac241a39a1ff1135f89ac5ec14ce314c2499290aafe2be1285c36f6554558c66cad83638e0bdb17d95b15612f65fd926ce314fc856b26f3f3f8bffbf0facae79aa5362667302d847b1ffe5e9372304eb61377d25543412f3a0a9b9d7a8584bd97fdd1cab6677e85695b3bffd8b3b097fcce11542a15610cec22cc1f635f7d12cfc4848764db097fd98b8765ecbec250bab19df39a2425fbd9e675b09a245c3b2c252c3898e29d6c26c3b2c25f04e1d97efd4000bd4c783952d56f1d849058167b59cc0b7dea59c7139ba6fc13bfb59c59dfdace309f9a909482e40926c9967b00b39816c23d8fd294435187ef33ad8cb122e1d959ed18c77ea34d942e04f57994fbcbd041969ec5fbd930ce5fa4be35b06b39816c23d95147ed82d9cc0b611ec7ff38bf7471b677ef6790e3d05d6c65c3b233b233ec55848c05fbd85d9c7c138cfbfb0db3920bdaf63d5186cbf30ecace718ec139c593e71dfe3bbb39edc78e7c7639b31d8e04c76821a37d242af1cd9b7446f508d8b11f4bd0bbcc6097d99167302d8a611ec7fe57c6768048c29ecce821245c2121082f4b3bf4a9e26df472ad14e92a9d84250479584bd97fe2e91bfd304f7c212c25ecbf8d956dcef410c7f0961241720493667180bb0999 0xc2134097fe2cef869362e82127c64f4b3b08b37b184bf9f38e856fa17b2be699dc4decd8bf193d2cefb0941389859b177eb5558d8bb097d26c5f8c9d845fbe75e05e39f8c9df90249ea1cfc93bf1d2cf65b338c5308f63ef27e00654209b17ee93571d05cdf6368ab177f0903a086f1b485f8be0e78c9d2439ea4a19021b1677b2ffb04d8bd05d0a775ecbf4a6d0e475b2ac09ff655627ce85c28010b3122b44878486b845584bfbcc48abf4aefe53122afe007c21f848584bf22ea409275c60123016022f3362c48a1b455844f3a1502af0259bd942aac76122f839e25e41527f38c051ec30ce605b14c23d8f3ac050e91a27b2a136118a12104ec6546d1f62bd9b0827632a2e826848826c209083690f193e7e0e782b20b92fa409ccd8462a417bc6c550bf97613e2fe2ab287ea1702f295ccd846284ec1b47fb36104ecbd9e054536106caf8d920b936584a1756362af6633bf17ffb2799cc0b629847b1ffc4bc9b87f038abdec610484690656c25f508f337b1846298b13b04f656c5d8a37b04353481b086c24536104fbf42aac781df17f15fd97f12e6c24536104fbfcfccd84bd8720b90549b24f5bcfd7b3ccf7c76f1db64760942c4f593ab4811a42c25ec10d4238208ed91de2efa24360a67302d8a611f7a9a418037b04f690656c2062fdc76fa04cf9c5df1dfc1831cf856fc6760ed6718a7dea69090acb9b1de12))) (branch 126 (branch 124 (branch 123 0x683e3f809e0a9b4832b7f6b38c53ef51ef96b8bb2859c611ea690e2be75b2ab809e05f8481cbdf5b04ecadfdace605bfe2a1a424d4627b2b612fcbdf5b04f26cf7058e90548124eaafd8a59cc0b629f7a8dec690b0823fcdec611a40dec79372f42a055e05b16b39816c53d8fff24f26e85e51c3bdf2a4fdc76fbe8589eb50cb7d0be23df4104f8f1cf855043a1ef9b1dfe64a95e871d6fdfa6c8eb78cd91c09b8a4c983ce448463b36c462136c83bf4fc7dc63f72c62136cc62136c3ec5b4dd8bb097b2fe35088a4732bb8e39f7247366e48e04dc91c17b9045382302071d3d48a7d1067e1cb4d79bffff67c5de8dcd291150a15238fd91e123c547e8efe2cc4fc50c06f3faa7db878b38b2ec25ec971fb31664a31673d9de892da4b39286f458bb15612f65f629847f622309a43ebee3b17e9bcfc1a095c58804ab6b9d59dcef458bb15612f65fa1502af0209a137df1633eb61127093fad04bb15612f65f8a4ff7ce127f5a0977a2c5d8ab097b2fd7e26aed25624e826e3bd162ec55fad1c4d42f898ef45fbd858bad1e5d62ac25fb160638c387d8bdfeeb411a71542c977a2c5d84bd97eb41fb1675eaca6877a2c5d8ab097eb471350be26a09c4d99dfa15a1c91903df62ec5584bd95a389a85f1362cebf131d8ab09e675a3caab4312c25ecad1c4d847d7e2653430fdf9d0a1d4fec5584bfeb2073fbd97eaeaad5a3dda 0x3b3e33fbd97c12cb5fc23e827abc53f762afe2ea8255ab655b330fdcfec55fad1e452ce7f612fd68d1b314efd84bd887675a06d4106d5a23f5b0977a2c5584bd877a2f9de8bf8b3a1556a0956af563ad0b4a08b4b15613cb2075b0653fbd162ec25ecf677a2c5d84afc4c762f17542aad5ead7e7e1660e5ce285c1974129b0670916b612172cf6ff469b27d91e2ef458ab097b2fd2aaa636106f4713973ec8f177a2c5d8ab097b2fd7ab44cdd5f59eb8ee821f9276106f44e1359cb9c573fa467e77e7d91e2ec5584bd97e8240ab440af42ce5f39fde8b1762afc13bd162ef65f8b495d0b35f89ab455a85fabd689dd0b9d9cbd77a2fdec3ad10e8bae5d689bd8ab097ec580fcf7c6761cba5c62b19d9067091fa27097a2c5d84bd97e97d531b1437a389eff7384bd162ec5584bd97ebd5b33ad0e6bd162efef3f33a14dab1762ab4755d6c3f612e37d5923cec25e8b1762ac25fad13ba173ba093b3b157d275a21d2e34558bb15612f6412cb5689c58bb097ebf133095a26f42e6f848d79b9cbd762ac2164a85c2ab442a3f4584bd8ace16775fc5eb8cecdbfd91e2a7171fb2c5584be37a0e3f65ecbe59ed59f311b171a123f6584bd97f896836efdb62afd7ab613a59ea14daa08da1b0837b333d7067d11fb2c55fad10238fd9612f9dfb097b11a333d345e88fd11e2a3c24fa2f458ab097b06f440d219c7e88f151e12f4) (branch 125 0x58abf5eacc2568ab1eb177a2fc53ee3c24fa2f4584bd97ebd581a4af13504e26afc4c73e8bf851e13636286c20df59c7e88f093e8b15610e3f44fa2c219c784af02f2cb1cb9fce2a7d119d11fa23c247ec8ff7a2c5d84bd859c8fd11e123f647fbd1612f65fdfc4ec5dec3ad156c26eb453609c7848fd97a2c5d84af5617491e26a6368c3afc4c71fb2f458be271fa23fd8bbf14e3f447fb177e85d5859c7e88f091fefd68e268f098510d8a1bf7f764a398bb94484ad948a0944ece322e33b309b8d171bb3cf5d6c3ce28443d6c3ac73efbbf19d1895c4ce2431ab74378a1f1fc0a0a2c7bb67fe11675a0952eb412a1f62afc13be446ff13b157f12199d68254bbf5a20477ef6189d162ac25f87c1a4d72ed7e7aaef51ed10b3bd162afd0b1ce677a2fdec1ed14fa4ec5584ad035ae35b16388b46b14fc9a81fe8ff59de8b1762ac25fcd2762ec5584bd942c6b5c6ab3b15612bf911d84bd8016498c1627469a282146c25ecfe83be77cec263549aabb0c03477a2c5decaec31c89d9b1526a5c1e277fe13fb2b4436f67f40e68ee98a7e4d524ac9429f8af84ffad109af561c59a3d8a7e49992cfcfe2bfefc3eb359c0e34d2f8d0c5308fff550293f9459bd027409090ecb1704c484b1661989d024258ba227ebf1d061d4eefb1a18a611ffc878040acde8122a10837397ffa209c212f65fab7e778a6f442106e72f65fc04a 0xf56a1556a085fbd9ed662455f3be72689361df8e84aa8c75534e634314c23ef1586a2d27f337b18462848413b21170e8de627657ab309c4d8a845dfa1756166242422efd68f761213e2fe2afc22fd590eb769f7de2f99890908b8745f845f8ec518f913d7c7b4eb14445ecd6706a72c1428c126c9316708c3584bd97c8ebd908bbd97e4d1204936666f6438bac78908276498b62af9df37b2c25fad102a09028e8647440756b51634314c23ffb3f19bfe88740e9c695c68629ffcabd4c149a37ebf72eb41fc1f393163bfc76f0fac5ab408be32f1e3109b7231d1b717bc66cce39b372c63f6cefd340cd11e1230d9a048c7ec71f22471a240d266e558f3db1884d8f1cfbfa4fae7161c7366e3c78c746dc8f09186ccd23e4f18ecdb13fc101698b18fdbb3fdf1d2474f18fdb13ec8b80918fdba3e448c9f98f9337278e68c6a31fb7228b558880bdfa7d340cd918ecdcd18fdb223e4c60b8c766e48c7ee64c624368cfe31d9b66558f3db1cfbfa4f9fbd3e3c63f6e72b4db1884d8f1cfbfa4f1893da31890da3204dd631d2474fa04199b182c66cdf1d2474fa6819a06047fdf69c4e4624368c63f6c6337186c9fe9e31fb74405c6012382f7608c58cd395693f9f64e2a78708b4f0f08b84543b2a1ee542efb42afb62c1c4ae70e8efa2c27ee3bf87acb49e3f647848fd1895812ff879fcfb27173c3a68502c402543e6fdd6c)) (branch 128 (branch 127 0x1d0bcdeb466f28b08fc3c64246454661fd228ff54927fc3c78a8fd189592864cb4939213b1762ac25ecbed0ed58d24f8e97302d21f5f6fee3bf87a8e78c642609c01f3ec9e1e5d475dea72ef44eef62ec5584bd97e90102aae81578102569be5c82e322ea1c8d5a08d384b87b097b2ff121f384b87b1762ac25ecbf5f89a71483a75a3cba9c761b87b097b2a1f89ab471350be263b0875a3caaf62111d438dab40da850da820dac25ec96496f65f3be7429697e82558ea1d69613c979d0b195041956c194fec5dec82742d615b16162ebf13568f76c50d0aab57ab5f9f824d330e5d0aa8c661fdc67d0aa8fe1e33a23e1e3f44fb2c5d84bd97e8cd4c6c20dc3f2ba39f658bb15612f65fa4b55abd5b837a8eb5d71fa4ff0f61259df1b879c22079d6887543c3a3e1ec25ec2715a2717ea1e6f5a26f42e6e75a271610e85c2ab442af664ecd0feb45537606aef158c848ce8c5f4ba1751fc3c64261009ad889a15608fd11e2e71570f62afd342a637a223c3e4feaf91f70f612f65fda4fe3f45c3d84bd97ea1eac761389ef9c558abd97eb655b177410c7e6750f0a0f7c7e8b095a26742e677ec221e1607bacb63d1f0f1fa23c547849c5d84bd94a1a9fac41ce2ef65f975495bace7676d29d8fd17b2fd0bab444a589e71fa23c25ecbf5ead50f56e2738bbd97ebd585d5bf1362906c21c7c3c784b09e494e5cfe7d938a9c5c 0xf0f5779fd5d67f19878f878f171e2a3c247ecb87b1762af60de81b87f67163e1e3c54784b87b157f69ce2ac5568ab54b55a29f38f171e123f658baf5639f658bad1563b17ccc7c78ab87bf5b2adc4ee1efcfeb455a787c5d8d8a1bd837efdc3e0d628b0abc54e31774378cb78fe28fc49812f32ed9376afa4de8130e2745843be77ee1e05a55b72ed7e7aa87624c28e71f3b097b2f9c22af64d742c0bf26593f0950f09a92ab4c9775ccdbf524f5f3f8affbf70e273404dcca2767887629a09ff9accd8b7a1c389d0245e82ae1ef45ffe88b57d56a53f3bf99d843b097eac155e66c5bd0245090970f493e26f66f4091570f7f69bd15355631212fd4f80bdf83344eade3f847490f50996490f2049364cb471d887629ffc995d46744645dec9976ee9c331ad32f3595724d846298b7a048a12134177a3dd672adf0942a050526c5090942a05410c7e53b99b08c53d024209d904d8a13b2f678d9410c66c249a24b2fe8fc3e06ffa2ba65e340621dc4314fbc566aa824b70f04decb87bd17b2ff8ec578cd1dec8b302b44621df78b48411f8fe057887e7e10fe0d78c5f17120b902107611c3dc3d849825d2621da0dd7b503ffcb3cd3ce783f1d649c388c49eb370ec84a97f90a9192ff44784908449da46523f2b3ec9c255eed89c87b102142e4b42ec926724cb590b87b15612f65f74ac5b08f63f325cdc3b212a77e43fa232) (branch 129 0x1242159cbdc790b2162ac25ecbf50102a1702a0902ad902af02f329dad032a08328f2170fec80504585c3dfafc4c75a1617ee1f2026c84a1f4b7c57fa2420788eb151fa2e1ef458abf4c2a98de646c58de81b21b4d908fd17a2c5584bd97e8255ab655859d10ca2f45ecbf42a0542e055a20562bcceb442aa1e151fa2f4584a8799d6899d0b999dfb08a9a3643ce8235e82572fc7908f1770f7a2c25f1bd0370fc4f6cfb2bc7ef45ecbf5b2ad5eac7411b471e42717612fe2006fdecf21e6e1d908fd11e2a3c2590bd162ac252e6a637a06c84136423c54784bd162ac25faf56f44a8fd7eb8ceb2e33a17561b2071fa2c858ada6e1d908f157a2c25fad956e66e1ec20decbfe0e633f8abc58e0be3278c5dd0de32de3f8d9e027817e09794a6b79c79e62dfbd075a16162f6d48f36d7e7abe272baa59c060838c62d847b282c8754bbccb8a62d847b1ff015531e66f6308c5b20242590fe8f90e26f6317642b655aa1eac6c87f6799b16c81989092689026a9a71d820e358b7b1ffe4de5e3a28f408c4a066f4387641e4a2c7ec8ff54f21ad121a434863f447c3c790bc9590b87bd162ac25ecbee1de862d8a611ec7f54c1bd0e1d90bc9590b87b15612f65fa87815688150a815048156c8157812ca75e870ec8590b87bd17eb41faa1cfd5923f5ecbd194f9bd0c83c94790b217a2c5dfa3d531b08362c6f40de4879b211e42c (branch 130 0x5d84bd97e8555a8255ab65586f242cde88f21642f65fa0902a1502a1702b08aa0370ec83c947c3de4ae1ef458bb157c6c50d8b1bd0370e37921e6e1d90bd162afd0aab504ab56cab57ab799b87640f19e1be6c847c3de8bf7b114c6f4320f251fa2c85e8b15612993531b00370e3709ca84de8641e4a3f4590b157e8255abd5b69bd0f257a2c25fa1556a0956af56c00c67c6fd8bc6ec5e6151882c47e121899c62ee86f197f1fc6cf013c0af1a3c43ac379c7a18a611ecac92dea1d6f5a16f7b04eb0a31e7b1927a18b629847b2a063aa8f2987b1846298b70f792b2170f62ec55fc6b29d6118ab2170f62afc99292424d120b9057881939b08e1ec85fbd814fb0ae1de862d8a611ff18cc588c43826c5bd0e1d90793bc9d90b87bd162ec25ecbec0b877a18a611ec7d6540e1d90793bc9de8b17612f8d841b1637a06cb0de4cde4ef277ca85c3b20f27793bd162ec25ecbfe5446c5bd0c83c9de4ec85c3d84bd94b1a98de81b871b203792da6c5b21793b87b0942aad5b2ad5eac6c5d84c001bf8cc62630b4c4f60ae0363358c55430132f3f8c9b877a18a611ec7fccd84629c3de4ec85c3ff47c87f247793b879339211934482e4086e1ef2762af8136c06326c9b877a18a611f027581665c3bd0c53d8fbc5118a0ccd8a62de8bc6bc9de4ac85e8b1762afbc9bc9320f4316d78c23d8542c5de35e4ef257a2c5584bfe544 (0x6c53d178d793bc9590b17612aaaa6362c6f40dc38d901bc91de3584bf7ec262531078c8e113897c1ac6571af7467801e367809e29bc0bf1a3c64bc64f292601e862d8ab08274e514c0bc9320f4316d02f67f231d641841189159b08c55e7ef1af27792b2170f62ec5584bef30f2ef24c4bd0c5b14c23d8f9b0978d793bc9590b15612fdecc60c18c1dc2171378cee01632d8dd8c5c6b282247b09793bc9590b87b0943ec37dec1188649bd8c25e42f1af27792b2170f7a2c5584bd8f19e4d9b70ee258b629847d5186f630978d793bc9590b87b15612b1a054420550f02aa88150b8150a815781631f01f1738bfc6fc0cc0dc67b19ac60dd07c6bf1fc0af02fc0ef10fe21bc6308c44799de2de42f3f78d793bc9590b87bd162ec5584bd8f3ef19e499070ef4316c53d8ff8c4c6dc45e2d308bc566337888c66719cc69c607c4677c771893ec9c24e2e3139b1e787189118981894193a32b6f1f18700f02310b8ca63560863258c9e33f8c8631c0 <<< 1168)))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x656776b47ab3757c7978b27db174b002af6b196daeadac2f73abaa776fa971a86a64a7701469a6a5a46872a305a20908030a0d63620c0461a1076e060ba0109f6c9e159d9c9b11179a99989796950e0f949392911830908f12138e8d8c8b8a8960881687868584838281, 0x201048603850084830607058281, 0xb0304870586850a8406098382078108, 0x0, 0x201038604850584078382060081⟩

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
