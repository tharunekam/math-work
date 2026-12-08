import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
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

namespace W402.ByteDegree

private def ones : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, x => x%2 + ones w (x/2)

private theorem ones_zero (w : Nat) : ones w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [ones] using ih

private theorem card_bits (width word : Nat) :
    (Finset.univ.filter (fun v : Fin width => word.testBit v.val = true)).card = ones width word := by
  induction width generalizing word with
  | zero => simp [ones]
  | succ width ih =>
    rw [Fin.card_filter_univ_succ']
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    rw [ih, ones]
    have low : (if word.testBit 0 = true then 1 else 0) = word % 2 := by
      by_cases odd : word % 2 = 1
      · simp [Nat.testBit_zero, odd]
      · have even : word % 2 = 0 := by omega
        simp [Nat.testBit_zero, even]
    exact congrArg (fun x : Nat => x + ones width (word / 2)) low

private theorem ones_append : ∀ k m x, ones (k+m) x = ones k x + ones m (x/2^k)
  | 0, m, x => by simp [ones]
  | k+1, m, x => by
    simp only [Nat.succ_add, ones, ones_append k m (x/2), Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm 2 (2^k), Nat.add_assoc]

private def byteWeight (word : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256))) % 16

private theorem byteWeight_eq (x : Nat) : byteWeight x = ones 8 x := by
  have entries : ∀ k : Fin 256, byteWeight k = ones 8 k := by decide +kernel
  let k : Fin 256 := ⟨x%256, Nat.mod_lt _ (by decide)⟩
  calc
    byteWeight x = byteWeight k := by simp [byteWeight, k]
    _ = ones 8 k := entries k
    _ = ones 8 x := by
      rw [← card_bits 8 k, ← card_bits 8 x]
      apply congrArg Finset.card
      ext i
      simp [k, show 256 = 2^8 by decide, Nat.testBit_mod_two_pow, i.isLt]

def weight (width word : Nat) : Nat :=
  if width ≤ 24 then
    byteWeight word + (byteWeight (word/256) + byteWeight (word/256/256))
  else ones width word

theorem weight_eq_card (width word : Nat) (h : word < 2^width) :
    weight width word = (Finset.univ.filter (fun v : Fin width => word.testBit v.val = true)).card := by
  rw [card_bits]
  unfold weight
  split
  · rename_i small
    calc
      _ = ones 8 word + (ones 8 (word/256) + ones 8 (word/256/256)) := by simp only [byteWeight_eq]
      _ = ones 8 word + ones 16 (word/256) := congrArg (ones 8 word + ·) (ones_append 8 8 (word/256)).symm
      _ = ones 24 word := (ones_append 8 16 word).symm
      _ = ones width word := by
        have pad := ones_append width (24-width) word
        rw [show width + (24-width) = 24 by omega, Nat.div_eq_of_lt h, ones_zero, Nat.add_zero] at pad
        exact pad
  · rfl

end W402.ByteDegree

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

private def coordinateTable (n : Nat) (f : Nat → Nat) : Nat → Nat :=
  let coords := Array.ofFn fun i : Fin n => f i.val
  fun i => if h : i < coords.size then coords[i] else f i

private theorem coordinateTable_eq (n : Nat) (f : Nat → Nat) : coordinateTable n f = f := by
  funext i
  by_cases h : i < n <;> simp_all [coordinateTable]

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

private def PackedBoard.weight (b : PackedBoard) (v : Fin b.size) : Nat :=
  W402.ByteDegree.weight b.size (b.rowBits v)

private theorem PackedBoard.weight_eq (b : PackedBoard) (v : Fin b.size) :
    b.weight v = (b.diagram.knownRow v).card := by
  have cap : b.rowBits v < 2^b.size := by
    rw [PackedBoard.rowBits, if_pos v.isLt]
    exact Nat.mod_lt _ (by positivity)
  rw [PackedBoard.weight, W402.ByteDegree.weight_eq_card _ _ cap]
  apply congrArg Finset.card
  ext j
  simp only [Diagram.knownRow, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((b.rowBits_mem v j).trans Diagram.mem_neighbors).trans
    ⟨fun h => h.2.2, fun h => ⟨v.isLt, j.isLt, h⟩⟩

private def degreeTable {n : Nat} (f : Fin n → Nat) : Fin n → Nat :=
  let values := Array.ofFn f
  fun v => values[v.val]?.getD 0

private theorem degreeTable_eq {n : Nat} (f : Fin n → Nat) : degreeTable f = f := by
  funext i
  simp [degreeTable]

private theorem flag_iff_inside (n i : Nat) (test : Nat → Bool) :
    (flags n test).testBit i = true ↔ i < n ∧ test i = true := by
  refine ⟨flags_true, ?_⟩
  rintro ⟨hi, active⟩
  apply (W402.EndpointMasks.member_unionMasks _ _).mpr
  refine ⟨2^i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩, ?_⟩
  · simp [active]
  · simp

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
    have inside : j < b.size := edge.2.1
    unfold PackedBoard.hazard at mark
    rw [dif_pos inside] at mark
    exact ⟨⟨j,inside⟩, edge.2.2, of_decide_eq_true mark⟩
  · rintro ⟨w, edge, mark⟩ empty
    have r := (b.rowBits_mem v w).mpr (Diagram.mem_neighbors.mpr ⟨v.isLt, w.isLt, edge⟩)
    have m := (flag_iff_inside b.size w (b.hazard deg)).mpr
      ⟨w.isLt, by simpa [PackedBoard.hazard, w.isLt] using mark⟩
    have bad := congrArg (fun a : Nat => a.testBit w) empty
    change (b.rowBits v &&& flags b.size (b.hazard deg)).testBit w = (0 : Nat).testBit w at bad
    simp [Nat.testBit_and, r, m] at bad

private def PackedBoard.quickMark (b : PackedBoard) (u : Fin b.size) : Bool :=
  let deg := degreeTable b.weight
  decide (deg u = 2 ∧ b.diagram.markSet.card < 2 ∧ ∀ v : Fin b.size,
    b.diagram.edge u v = true → b.diagram.marked v = false ∧ deg v < 4)

private theorem PackedBoard.quickMark_eq (b : PackedBoard) (u : Fin b.size) :
    b.quickMark u = b.diagram.markTest u := by
  simp only [PackedBoard.quickMark, degreeTable_eq, PackedBoard.weight_eq, Diagram.markTest]

private def PackedBoard.quickReject (b : PackedBoard) : Fin b.size → Fin b.size → Bool :=
  let deg := degreeTable b.weight
  let bad := flags b.size (b.hazard deg)
  fun u v => decide (b.diagram.edge v u = false ∧
    ((b.diagram.marked v = true ∧ 2 ≤ deg v) ∨ (3 ≤ deg v ∧ b.rowBits v &&& bad ≠ 0)))

private theorem PackedBoard.quickReject_eq (b : PackedBoard) : b.quickReject = b.diagram.quotaRejects := by
  funext u v
  suffices both : b.quickReject u v = true ↔ b.diagram.quotaRejects u v = true by
    cases l : b.quickReject u v <;> cases r : b.diagram.quotaRejects u v <;> simp_all
  simp only [PackedBoard.quickReject, degreeTable_eq, PackedBoard.meets_hazard,
    PackedBoard.weight_eq, Diagram.quotaRejects, decide_eq_true_eq]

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

  let F (test : Nat → Bool) := W402.EndpointMasks.sweepRowsAll b.diagram.cachedNeighbors b.rowBits b.size u (b.diagram.namedMask test)
  have rows (v t : Nat) : (b.rowBits v).testBit t = true ↔ t ∈ b.diagram.cachedNeighbors v := by
    rw [b.diagram.cachedNeighbors_eq]
    exact b.rowBits_mem v t
  exact (congrArg F ((congrArg (fun q => b.diagram.guardedPre q order u flag) b.quickReject_eq).trans (b.diagram.guardedPre_eq order u flag))).trans
    (W402.EndpointMasks.sweepRowsAll_eq _ _ rows _ _ _)

end W402.LongestPath

namespace W402.LongestPath

def PackedBoard.fastChoices (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List BoardEdit :=
  let d := b.diagram
  let flag := storedPivot u.val fun j => d.exposed order j (fronts j)
  let keep := b.bitSurvivors order u flag
  BoardEdit.choices b.size (b.quickMark u) (decide (b.size < 21 ∧ flag u.val = false))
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
  exact (congrArg (fun f => out f (b.quickMark u) (b.bitSurvivors order u f)) (storedPivot_eq u.val flag)).trans
    ((congrArg (fun m => out flag m (b.bitSurvivors order u flag)) (b.quickMark_eq u)).trans
      (congrArg (out flag (b.diagram.markTest u)) (b.bitSurvivors_eq order u flag)))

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
      if d.diagram.marked u = false ∧ d.weight ⟨u, inside⟩ < 3 then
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
      · simp only [decode, data, dif_pos inside, PackedBoard.weight_eq] at found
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
  commonRanks : Nat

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

def Packet.field (p : Packet) (tree cutoff offset : Nat) : Nat × Nat :=
  let (tag, next) := p.symbol tree 32 offset 0
  if tag < cutoff then (tag, next) else
    let width := tag-cutoff
    (cutoff + 2^width + p.window next width - 1, next+width)

private def Packet.rank (p : Packet) (offset : Nat) : Nat × Nat :=
  let (tag,next) := p.symbol p.mapTree 32 offset 0
  if tag < 8 then (digit 12 p.commonRanks tag, next) else
    let width := tag-8
    (2^width + p.window next width - 1, next+width)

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
      let (rank,after) := p.rank k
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
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 3).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P03

namespace W402.LongestPath.Fixed.P04

private def page (_i : Nat) : Nat :=
  (0x20 <<< 4088)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4e4b, 0x0, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 4).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P04

namespace W402.LongestPath.Fixed.P05

private def page (_i : Nat) : Nat :=
  (0xa200 <<< 4080)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 5).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P05

namespace W402.LongestPath.Fixed.P06

private def page (_i : Nat) : Nat :=
  (0x6af873e185d4f7bfdc8400 <<< 4008)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x626160504f4e4c888786181785844b838281, 0x28101, 0x0, 0x0, 0x1020081, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P06

namespace W402.LongestPath.Fixed.P07

private def page (_i : Nat) : Nat :=
  (0x763793a3d5628cd9b1a345fc2d0ccf06df759f2d73ea7c8308 <<< 3896)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x62301d1c696160504e8d8c18176a514c8b8a4b898887868584838281, 0x4830282018103, 0x0, 0x101, 0x2010081, 0x62⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  (0xde87e1384449b59bc34e739275bc15720fad4da8d4e4cfbfa5caf719ffe32c966f4b5142c0 <<< 3800)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x6f6c6a614e4d30201d1c9190514f8f8e8d178c8b4b8a8969888786604c18858483528281, 0x5030484010083028281, 0x0, 0x101, 0x2010081, 0x33⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  (0x983690fea97ff958758c5b12afacbefa83953abb674fe7bcaeddd3e41a7448f126 <<< 3832)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d1e4f8d6b6968628c18508b8a52894c534b60881787868584838281, 0x40301840502838281, 0x0, 0x101, 0x2010081, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  (0xa56931bf4042f5ac044afc1276b078b459306a452d8d62275e579ccf547d2e0dc95c874abae43f622a3179dbf657bff65f9b030d6fc1c34ef5616e6ee182566faa79fe373c723ef762eba5b3b68c0d55ef01e0ca19ce998d5bf00cfb2bb5f0344d3ad128de69d8fc7d71d0 <<< 3240)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x73721f1e98636151503021976b699662954f949368534e4d201d549291908f4b188e8d8c8b8a8988174c8760868584838281, 0xb0a09050c8f0807068e0f0d8d8c8b0103100e8a890288048786858400838281, 0x100, 0x70382080181, 0x104038382028100, 0x76057⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  (0xe7805bc32747fa568663a39994fefe56fa152ff54c5ba699452a4e8b29fdfcbc97bf37be5a2e7572fca7f24419ecd75faf97cdcc5cb21cf10bbe624b5c54f1ba761071282ad3ddbeef61927d7b6d05c252fcf5a9761b9db96806f2edcebb9bbe40ad2dd210ebefa2fba9b6a3a7d9a8e44389b1faf6fc7aefeb1c28be7f8fafbdb39a2bec09583838575985ba0b2818be2e4e27e00a97575caab1ae09e77d087d6f3b8a9ea9dc78d80b083fadc97b3bbc343d35652538 <<< 2640)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x6f656353231f6c9d9c4f9b1c699a625099986a514e1e1d97964b9561944d302221209354929190178f8e8d8c524c8b608a5589888718868584838281, 0x10907060402880803878685840583008281, 0x201830004038281, 0x70d8402830882038101, 0x30102820081, 0xf20ac050042057⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (_i : Nat) : Nat :=
  (0xe3c20372579a2c8f68984d2e07a269d8b19309a5c0f44d5f615dbd8fddeaf4aedd76bb62dcd2e07a7cb19349c5d2bd102fb4b63f3f776f5e954fec07e9d87b73aae272ed557ee7a7aed3dab2ed3bcf6bc554fd7d2a03a3f0c09f55d2b53b038375cc4d60f57fec05b44ceebd3866e80f4bb4d721066e0e7c5fbdebf0f32b687ade272532aa4757c7af0d046c4c698f0d076c34825c3e8a12c10eb6830d898d31b65b6c348a5d9f5ab1102817b8be9cfa8bc9b74d0beebf79c50fb5216ab11d6dea8e6a04142df75e6051a0b5f660750a0fc6bdecf6a99ef3cb67b7a61b47501fbf35bb7deb814af60bd1a5f853babd552c2a81584843ccccdf9c7adb7a586ffffee5c42daa87169f0b1e9b4fec1bffffacd7f12a37ee2c7c8aaa85bf6c3eef74bfad939a941f9c5f48ab6c6c3dde64b5ba747ff526e63368156fab2565b637a3c3f5bfac3f5a7303213841b4851be4d774ee51d69ed43b72a6ccfc890a5381f2aef06efacd7136f9d5c03baa2ff7f3ffdc951613fe02a956130bffd0563aabb85a71c8137b16cc9c9cef9acb92b9cec6ed635a4e4156f6e69371e0f1ae3abebcfb8efcac971faf58cdef3fe46708069229e84edf7e1255df1f8fd79ffb1e3be6b1177c7ebcb624c6669929da6721220da63a3434cf01b2afdfe3e7feac73ecea6138b219e211a3e6f73783c6659939b4c644 <<< 112)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2f23a764a673715451a5226ba4241f1b726e686350a3204ba24f4da121a06f6a61551e9f9e4e1c6c9d9c9b9a99695298971d969562941893929117908f308e538d4c8c608b8a89568887868584838281, 0x1615100908960f0e9517140c9493049291020b900113128f0d0a8e8d8c068b8a0703058988871186858400838281, 0x60504038988020110070f8786858400830e8281, 0xb0a88110587860819078502840383828101, 0x401028382030081, 0x5a04703b0220170a805d04b⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402.LongestPath.Fixed.P13

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0xfdfc94b3a67bf4a8952bdab7fd57ab63dd9e16c2f8dbce2076fed3461abd53aae3ddfe15c2d8d9f3da1b7d2a5fda07cae79b7bf52dcecd3b3dff34626b739dff6dffa15aff9a2afbf4ee207fae73b18a7f7718670d6375cee368bfcd5eb1d671eec70ce1ac6eb9ed8da3108a1f299cec236a65fd343ed4fcec6e92cd9f371acd3ec1f6e7473a6b6e343e85bb0e7f6cec5fce9c22cd85d173dbad58c444e7dc6937619a37db67db52e6fcfb3f777371878edb9ef6cf3cbbbfce3307f9fb91c53f7cedb9da1cf6bbc89afdcedb9e7b63e877268653b3db3e943ad5b7165fbe75ab8de4455ce75ab87d637d2072d1fef2ccc7bdbff7c538c4cc68c7cc95ad7a4cdcd5ca3347cf4ad1fb59999da4cfb4371bac4d8024dfd9275bec735c9db7fafd9bfe6f37e8bbf9f8157356ae6b6c80ac76f5738cfbd97fce27938dc9272cb88a49eb0ad5b326fa969c9f552a1cfaad0c5bde1f3bf74cbc9bd93ff979a58e1b3fe0ba0dc2e08dc8715bcf38b3ade89dde2cc378de033b79ea6d586748b3a1689dd656602c6b20cc106b011ab29a3907ffc5ba738087c78c6315bde20de1cbae01666e72c19a3067fed8f5fe8872e6be3bdeba1d81b5a8d62f9fef3d0c7c5e2eac84778b2013cde01ae5901c11ff908ed78c5e4c472bfd332890be7266eb3a7388e3a65aeb3b4954f5e006f6609660ac975d27d4f4247e89f949f6730956dcafc371 (0x8df693b498d361a7cf23f869e7c12baabbbbe4b314ef22f66dddbc41d5af76f1d6741d13bbb56d60a28288839f04c3f1ead787804b3a4e89dd75828a0807c487c6558015628b3e2bb2823aad7f55de1f1141b87e79d30e46f1c972ac5e9da53d5546b06be6db6a130e1e34833ecc02e0d3e2b1eb7dec9cf5cf5ef606f75198f6ef17978ebc1c95bedda4af8df84e0d7ec58dd8c9c3bb358d68e716fad69b37e691693d9c7be4eb80408067f372ac5f96706caa5d7cd2bd5df2d5d10fe874dcb74efa15add0bf89ff3e0b58e798cdbc5a43d436085053a512f8ae840d48c1830de4b410b1de9bcd47d0de411fa28d5790429bc826f750d96ff55feedd9953d4ea75482496cc1087f36faca9fccbe52fff14a9d727628770e0aad27719e1c207a400ebbc828df53fcc2000269b7525bcefe5f1283bdc275dca7eb15bb75a7cabf37d9d55c781c205cd56d0bb5070802b6f332dd9bed392be67c3c5e6ceb1b7f2d89db50e07085af553e673b6a0e143880331b36d29bf257c8f878ff99f53131c1e07085be57b69e41a5b48deb6e6fd3f65d241756b4bbfd2b011669b0da6f1b8d1 <<< 768))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x71256867ac197c756bab632faa7372a9504b1f551b6aa8a71c24a67051a5a422a369564d206ca2a1a09f4f4e1e6f9e231d619d9c539b9a999854974c969562522194939291908f308e178d8c8b8a608988875718868584838281, 0x1d159d0e0a1e1c139c0d0c1b9b161a189a11991998120f0110970396950994080b06049307029291908f8e8d8c8b178a898805878614858483008281, 0x70605118b020c8a04030f0e891088870100868584838281, 0x1d1c100f0c04931b1512920a911e0b90198f0d8e0806058d078c8b8a898887860285018483038281, 0x1050284038382040081, 0xbe0190171550680820b6051⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 2 (branch 1 0x6766e7f35d5ebd18ab9f59f5a3fdcd4ed1db3e71ded725de5d758aeb0a17e4c1cfacfad1fee2e6a768ed9f1738ee5de5d7e85a453d24f18506a323c9873383c68c3e9cfe37af4861bf48e11dd5dd7bc915485d7d4aefaaa65528fb175dfeb1752ba95a427594df28ebf47db9c537aa8ef70e3c4a2fd1d7ee58baceb3eebaf388af3175f5915aceb3991749fd7a43b4f95032be7748e95fe5afc5e733d2f7cb4029a0d3e827787429ddd5cc63eade867fb99386710f96c4778c65a5c0b9a96d5cfa0fa11fee5a708e19f33dcac4b6fc0c52b97a94b7bc6cf1ad7413d7ef2da42ea577d65029c87a9b5a09d5750a9f788941af98a6897c05fdfc85d5f7a4b7e6c79b745d5944cd3619e46887bd42b99ee5cd41be661382b9f6d95b8dab577bf651d10d7bcc6a2357e553121fdef4f29827a67d17a7cdbea98ad7adf7bee36563a96b48e0c9fdeecf3a2a98ba45eb3bfd0b15ad75954c98a158c4ead6a18fdd5fb12318bafac62743b8c224d7ab0312e52538e977f765beec6dcda0a5f7add037f7bc4505efd6fef5557b2ab4229db141077eea19d7624eea1d0ccecc9c558f9df65ef765d58eb1fad975ee57f597703873d63e77b95e5e973ce2ceab7df214bdd85d6688f9c4ccaa86d666f00d698b1f7806b6ef93ceb1f2aace755d79510ef59a23e7132b38d2bd58eacfad21af5af9debb12558166a6275a429a35e9a3a116ee 0xd639f5c5fd7571d88a57e6fbdaa6dc9622aff5c72d61af358f6e48f57a68e747d7dc7abf916ee215abb103c707623bd5e7d37e6f66dbd66e149fb1341dd36a38f469f961aead699469f961aea9abfa5e9a4bdad2fbb95efd7a5137ceaa38f4bd4e0d5f3aad32966a0ab346bf9a779aad5aacd0b986c5468be9d3f95d3f35bff14479a435681167933bc80dcd5bf7c3f267f5c868cffcaf9a5e0ebe74f3ba39d3df5fe447b40395a89ddfa9c3de32b6bf5bc5d545cbbcd275efdf0d29b15abc7aae600b375b1a96c7bde52350b86b6f4e6e5b57bdaafd99c47b8da912f27efaa54b5225e4f550adee9140578de309c7e0cd292bc5dd7660472ef0f8fe3ca9a2716efc7f767649f1f34fedb686dd6f0dd86e759a03a49a50a78bf4016f89edbf7f115a3d14e50539e0f4b787b2b65fc072a7edf3e7d7e5a8dc05175dbefed1eaf54388e783d29e1eca88de03896f5f1f7df517e2307548aca5d94b8957cd6b4ab4bde70a9f85db853d01490898a1d9f2d99c1044862edff423f7c0729e51ea0d8dc3ac526261f87d0a263a56acb5ea9b2d6eba02c2e1cc2a93176fecac6e02f6389c4e087045fed7ad35d15ff506e1803f69f756b65570138a57d60bd8e72d184dac7d0d626fcb07858468bba5e143b524f8fbd81cc04c55f774d74793dba4c2225f87e9725d1f5e1623888cdfa78327e7276910dd76a4eef437e5d743cfb55c6a) (branch 3 0x4eda845dd66dde90d18f157abda9f8756a7e1b15de30fec77ff80d7a8e85fff76af6f7fde8dec6f0c44eb93d55ad3c51c41bc52e65f12a9039a05b4a332586bd7fe3cbac4aa8edb78de39b17e23f509b5ebdd96691f7ddf4fc6dda777ee46eaadd66a1b47bef2710a2fb7de5fe58386e2859fcc8dee7339e0f5e5787b9babdd39e0c9930869e4d53cb85f29973c1ebcaf0f739e0c9930b37c7962ffe0762c52e1f6abbf840c081f6279b827372f8703d79d5fbbc7fe2fc985db613ed9723d62931c7133261f7517d955b822e027bcd850a6bb81abaf43b8f327bd04a3fbd240b8f81c2ed418602777175c13ed298a4dfe4c0585dbb5ce664c383eebbf96557013d90b685173cfafd7d5bff4a5ff71cafc376fa093b0c94b1377399823c77e64a593d4c326019da64d87a15ff10c861331a9e9321846e0270617234eb6d088c23701336c99db30fde9205a4440eef1f9ac7a72233422999cb5ff9140bf2ee3c778de80b0bff62bdd586973972b859dab6501f12cdc4d86f85c646178750d78227097df4eea35e4990902df5f74bd5ca921de50b8360bc0b3440f26468e16b47965b5b6dc17eb37c86bcd1b09d157c7fe4683ddafa3429761205665fe12be690efdbe5e4dfcbc823f87b983c1e4dcceeeecd5783315aa9257071e7bda2c6f2e0ddedb5cce6be7833f3f261070a574b6f7c4e219f86dfa62fdbfb7930bfdcff5e55 (0x37c7992add91c2f6b03769e62f1f80b0b86439ea67992739ea67e7e01ced1d79ecdef1ff7befd421c8620b6988d0f81c872b3c87908dfdea0034d4e43e1bbad153684c7f8befde8dfdfc91effc0dc9de0f3f65bb3d66bbda8c8e28d9a7f1fef7e37b378e4c27c9d11aba7bde84c36bd94b930bfdb9ae9f16e9a97ed4cab038f9e58b7f4b94c81b5973d3d06519f92ec5aa375c38f54f519e64cac9865028127e8d78d72bf7a44d8bef4f9cc8de2721ebc12ee48a2cca1ebb124a6ee7931a372a29ebcb2e93e42ecdcdccca664a3e54e8ed6ef40707159d302f6ebd66537dcee567e01bc1286e0582bf62bdab2bfaebeb733685b97aa8dec4ce0430d8652309f2b2b3d612b2b06fadfb7309ecd3f6b3e56339dcacfc254f878b6b3f19cac2eb6cdcfc80c41343505fec5785657441d919b47ac93f1ccee567e4892544c439575927e567dd8db9b6685c0201a1882ff62b76b2bbad772cd5d8ae6b8e633959f922a767c90c03402642d0e43782e0cfff8389c7f15b29f6586ce9c74380b21907874190701d <<< 992)))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x706e677175aead74ac736856ab2faa6b6aa952634b26a8724c25542257202362a7a6691e51a524536150a41f4f6f4da31c1ba2a1a09f9e1d9d219c9b9a9955986c974e9695949318309291908f8e8d178c8b8a6089588887868584838281, 0x1c28212026a71a1524a603220801a5a4141b0f2725a31f1e2305a21d04a1160c19a0109f0b09179e9d9c0d9b9a99119897960e951894020793120a9291908f138e8d8c8b8a8988068786858483008281, 0x110c0d8c040302070605008b8a8901880e87868584830f108281, 0xf0a140b1f1a11951c0e941e0493920905910d90198f1d1b8e15088d8c8b8a89880302878607018584838281, 0x5018402830382040081, 0xcf08005808f08c05f0c4057⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 4 (branch 2 (branch 1 0x2391a06e245fed5480d2e0980e9c445a804bae6050253ee78a0540563830a2b0253be8cf092ec0b31750e439af47dbbc8630a492670a574be7e244d6cb813093e2af40a00a45057b08a824e2522c10541d7b0e70814bce7b0f9e2ec2c3f3f21cf61e6f3bbaf7de87f3d7d54b3d683dd1aa9b8f706160037423a770054789335873a99e4aa92b6c5560758d7cff2af451d63346bcbe85567cf4b5b3328d71f98d779695b2eeb197dfbecbbee9a8fbab5c154ff2bbc857d3580aace3f755a5c50ae095d766a51d585aab4dfa87579acf96de925d7ab0c051d569b79b9fec183b856a0f704becbefdf5e5df77dcab0ad9d50eb95f2a79b3f3aa7d6c77705ddd62ab7929df7496df6afb9f6170679afbec75db0a1afcec0b639d91fb57da873a33789a5707d5ce06b5c7b436d8a06e0703829c9626b8fe8270ba0aba258eba2b50be0ee1a4e5c0d44db140dc0e05061692c4d84e058392c785f0b416b9ebab8edbf61fdeb5cdef5d5c7feadd6b0cf0ad3b65c3d42c31d34fcd649e14752be78b24fe8a3a8d3cb5757a5f6bf65d5ecf5c1b4f26e7544a70c4d738612a4a84757a53c81d366c771a8f26f0a3ed81273f9f8997d1eb1bc3849e5fa6e7e24303d5b9af38683dc1275b877db5d06af577ba71ed7a38f57b95f3c4f24f4fba576170712ad1eb3438ba17175d1d7df5ac1ee6fa2edaa87c48fa8091c1f1c7a5d5eaf1e89b3f 0x121a15a4f1f9e593d2e74f07cad61cfc4f1e4f39dfa30fb92f87065b5b8aec39aeae3fa15840225b728ae9ab5db94540c1a9fd4813c40dfa7a04e42c1ffe031952eb6347efc62e3ecc55d69b1d782cf8073f509ce2fcef8328220e2102af23af059c38335783ee6e69bc1bea117af9c65eff5801479a87ebebac59b90d1ed9dc18c272c3161fe10a08848850ab35c27e3af30ffb86e2a0738432c839f67c4fb8906c28eb85984373ca7af8e977d7447e3a611cf29eb972cfd987f38434fc898c9f7fcf0adbe225339c79587adbe7cf367eb2e5cca166673cb4bb794dc4d6dfb30f3ef5d593286e7ef3cb4bbdcaf6af1dd663947d596e383e82feaf383ec4fdd5be04987ecad8771f985f7f18a5fc75fd3fe04cfbf883a18ef5c0a3ed8c718176a8687598c63f57d37b6c6b2338fddb7432e1e06249cb9fd07a4aaf29b66051f7ee4963f76e9a193c1e96fa39f3ab7b6d9e28e1559e5beb2cf2cfc4872c4fceb06ab2c26c3d7ceb0e15edb17047315f878d64a12c3cde75c2c650e3f399f9d7994251afbcee2f0a3e943e54c57bfca0658aa7e7dfa6ce1c1d28074b19cf2d2ed867e2439c3cf74e13efa3994416651059f8ce328929abdb7827faec2b024756d2b55e7eaf1f058ec0d6bc7c16cf4be7874f2c8ccf260b0b52c3acb50c97c9b6f66d4ecb0cead8ef09b32909830ceb0cec5474a1fce3bf0c7efaec19fd281962b2) (branch 3 0xc24ca328e3bc8417c26df5158fbcb026ce9156d5d060dc1e1ae7cadf9be33abbbd703c2ed79d223b9f3a455b02e1d37841d223be17bc2ebabbce748aba3c1185daf35c918670b239ef6bd230b239eeacdba642cc2cb78b205f2520a360be2452aaeab41627e882b101944b56ef9a801db4d27b3e5cf7a449f5c71941eae7af1df518011f7a472d14ca3ea38ee3983dc6a6b552db8760dfc05e1af37d62aa3b5f38d47508d952b57ce63d1d8077abe2b3ca659a68cd3c6302756fe6386aacd1d5f36956a8d6f3dfb21a90d68eaf934a52ac4541af37e17efa28f34ae9be05b66a36095cf477103be65f8c3d1debec1bf7851e63d550a835df4b7c0b8d477960fea3bd8ad1ebc6f7851c2b477b12ba3c633da98a267a69e36155f6b1f712e6fc22ac7f56fd8db351b79635f170b6be56a1aea8467835d508f1f561b1b3b06d2c35d508d4abe44882f42aa342dab127687ca0eb155a5174c20f46aa88eb1958097a5a4a882f55babd5624ed0f941d56945d3083d7aab48eabaad6033ffd6f3fec264c5ac57ebab423ae94ae3cd2ff6fa9d691f6ad39346c173c8ff6ac4313815c7cf97c07fbe1dceafcd9f3fb97df39dadd12fef9cc1ddd7c7cbe4ac0617eb00fbfbe497115c75883fd89dceafcd9f3fb97d8f3b5e002fec7983bac5f2c70bf59d83dfd88b2873073af3272d89d3ba5309e76de041fdf1e3dbc57a3d6be25ca5ebc 0x78c58a6e95e8d1ac63d10fcfcd147afcb95a15d7c4b0edca894a12c19e7f56218bcfe78af7dd0aaabbf9ee3db34603fa69c3f75f5c53dc61fdcfe8bb5845b9ee3df9733aad3df858f8b170b51323bb7e117736f08b831e6935e247a33a57e1ed13e2c0720e0f855d8ebea485ecf9fd5b9f8b155b300f37bbf14d7de291c53a57e69cb71a95e2f1b9a713d96a5deb6d97a5e8f85729ecc9f7514b1c01c27c8f927ce53d9ea2d297c701f98394f664faf2b015b01ef6292e6d5d76f187ccb50387f6167b9fe3fff9dcfe9a48bd9a750002e135d3eea3bbff8bb6571d196f536ceeed94638d47c81a995b48d24e0b9464e2971f1cb0cce51931fded7fe5733c51e56ab2f147ab36c1728c9c5cfc3d2002b94f664b3a7d38ce3bf48ae53d992c97022d6d881394f67d3bea3cd069513f729ecc941c795a3cb94f679f0f58cdd039e2c16d80b66aca7b36b121accfa54d08aeaf8a34758fedaf3e45eef3dc9a915a4b5da4a5771dc9b592bd396af86a3961963973c6e78d891a7a163613b56dba6bacebc31f0768c3e98c986d11e36ff38b0f4dba7cbeafb14bf383688193bad389776627e580001f2bfc60141fceedd92586cb02c38e3974e25cb8007d4ac04231e9f718b0cfb000138abbfbf7f800a9c4ba1843ca4f6080271570a9c4ba0ac3849b3f359cadfd7b7ec3b313f2c0000ff1806078779244fbf82c38e397d5ec170071)) (branch 6 (branch 5 0xa958083e3d3e5e2c3bec03edbd95fd9ff80edfb08610e177d827db7b285dbf610560b5dd9cb8cff4f67daafbf1ffbddd983f7bfd3d86ebfd6761002033a5830ecf1657e2e67a5cdfdaf7617f97a7f9bdd2af92ba54e997e7ec4b49f274fd9adf5a2df3ceff09c270034defc197d861bf4803acc14aacd71d827e2ac16695b1bff809e9f3bf065eb167ee592c5ec030187207f80bfb8b165d8261fee15fd87b3f64b059acacf98679fd230c687f67f83282b3ec1061570b3b021b9ff573c5dc879e7fe10a6093ef38b37ffd6e686714167bfd9fbce57f6016c04dbfae5eff043b300bcf3ec0899fa4c16571f5b075ff62bffb8c15dea99e1aed903f7d3220fde62f0df5bb3dc688775f8177fc157ad70bfd218f38de64dcffc397369a3b1e59033854d555af159eeca811b39bcf5cf0cf0df35675d94fdeda954f9f3c7077fc21669d34c9ad99b7c2f19beefd8cdfb738035cdf4f4d7cae5471cd77b3cfbbf55d8c8323d097d4d5cfc4d6b267ca334e53ed6573effa93d0aab90ffb55436ccdc7bd8936bcebf4066d660233f49425bcf5b3e15ce72b6d504c5958b19586767666dfb198419e7e795dab89a830e4c2affdd9f6bb52783ab89afea830f1f659e6b5cf3d769ac38b0f0780bb87163c05dd9a7f9e3deebf438d19e7cf3855dab9bfa9859ee1352a73ceb25e75ce575969e6c27eda2dccb6e1531769aacec35b4e17a0 0x78c83eb8f5c78d8d3e114fc26693e9f3f7ca38f7e16327ef08ee9fb07bec68725d4354bd47f43849d46ade9fa19a7b25e357b8e5a85abbfcbc0bb9134ccfb738003fcbe05d68815da4d9f4b9134cdc07dfe5f02ebf40aeec13e722699afcdbef9fff798c7cd9d7737d2ef9b9dac8fbebe6e2902c35f74003fb6387d8be2f4979f8b40a5713d48602e455bf5cfb2bab16e61d199565feefd8cd30f26c7e9a59f8e80ff9ba5ae284833c11e8229ac1cae7e6a0018ff5e45827f9bff3eb0b93ff09729c48445866ffb3e8cdaa002ff335a05c9b99f5984b9372cff0005df6b7331340d59c169df9c03a7e4b4b053fd72012d3d58ac31013ff7fcd69c9686fa09fb0f5bcf6b2e23a35a6db5ff278bd82d1594115ab04b373acfb74ebf5547df1c71d187db786f4eccde36e37fc67f8c925ba1665fb27f935a1765e72ca3b6fa38ef641235915aeeac3b90211f17fccee2d9bf34042fa73ae8e783fb2cb22e96924afb826fdcc5591397601824ff80a4c2f59765cb96224c279dbff159ac9e9edea32eafdbe967704df17b00e3fc0617a5f65cb9669e3b7cfcfdecfd64f36b96060f9e22b9cfca77205cb0801e6e3638b638d5e7feb9b3fcdec06ca791c363f2a05d6ff5d6d0fd972cec2c2bf511086f0127de7b9210a41f415e7b2e5cb3553e6c563d9b113f73cfa1fd1ff9dc07b2e5cb039feb77188b9673e7d8fc7ee5ca449e727) (branch 7 0xd9dcd941f7f15053adfcf9fdb2362adfde3b972ccdb9e796b36af11b113efc54af3f5fb20d7472fdd72cfde72ade6d9bae59dc9bcf3ff7d0e79f9e171ece7cf3dcdc6c7d9a6d34d72ca8e3ced941f4ca6d4a819b73bf7646216ef18c9c9f5fb2cd4faea56366ff67f78fd55658c9f5cfac555dd7fb4fd6f2c79b9679f4a8f3faf37eeb3fb4d358ff6f65a64ac115774fb4e27d3cfbf5c65a9c3c8372e599b7b91dce42d88974fb6159cf3d39b311b3cc34f2adf67736a8b6a16c44c6ca7298bf2a972ce570e7f1ba0bf5c649a6b955faa14254284afef7dc1a949c892260afa50e706e5ce6f7b9669a03cc7df455ff1a512b37ea302dcc54b46dbfec6b73f3c54946cd2c558371a37bf87b9bd47de79a89dafde9af6be3debec77909fd367decc6ee27c9f7d110c897a4bc295ee59911f6c234b3f6f1a7a6fb4bb96bf22c9d866da03bd7d4be290015c84cddfd37c9abb28f1b0179a7f01b5e7c63618e8f3d3012387baeba204aa213cd78a52a4833c8aa4415557a2217a4b6ea2ee200b3f44416bea795ed79bfdb5ba19853c761e9fe7151c71eee548f96030f488be99197b9779265a2e5de492849a6f1b90c7f7975143ad47e3a6e3a4aefd6e3bb7d6707a9345c9bf4c8294ebb9272c23bfbd211a9e96f5809f468ce0630b41bdb186b96659e49c558138765ededcb114803cfec370dd8e49f0d8b180d8e7b9615daf3cfec (branch 8 0x3705435bdb966efa6cf1cdd34dba83b336d33fbbb1fddc6d32589fb867fb4dc1f3ded3d0ecd0ddca59be33f92543f3cfec2f4f6e59fbce57ed3decbdb96763d3dbdb2f40f5e2d3da72f6c7a7b4e5edcb3ca952e478172fded3da6256f586a7b7b9b6eff751a574acb220ffb6c57eea4375331b234088e3640dd3955c66111b157e67bde89527da8a4e017289902290dfe965ccb754a258dc9e8c52bed4379bae9bde8fd7d42581c47dd690d2043612cf291f72059177ca5a3437fb46249e92fbf55d8ecdde65b8e674ac3da84c4b35c6371fe7fee3d5c7f248de1779def703a5b17ef4da54bb34747168018bbba7bd8b8b101c58cd31638658649cbededcb16a9f3d9e701401168179f3c43a7faaf6a2bf52afbdb966efb67b9179d24de586d1cdded9a54e080cfb4716eb8bba5efaa69f001638deff9763698b4e9dcbdb37c47e04cf34f72f6c987e7d955b0e7dfb6ca2d8220f3fb9ded3a53def6f6e6f227e33cfef7bdbdb363efba7b02a3d3dbd8f02f3fb9ded3da72f6e6e679679fded397b7377fef1153d5fba8d5a4fd2613a5d54de9f2dda4a9bd2b281a16f555a8abdb9b58fbad21a42425127fa85d727298002c32fa56bb1565895e25aa43a8976dfb52eb05aa2e84de46d5b74c8b4b95321f26594d974833b3b9dd3b65281dc70ec9c0f4ff9ff4dd49c63a016c665d54bdeff91bb64368bc6b2c8d20cf610228306 (0x7729b205ca641994df38ca6cf54b65d2e59e43cffddfbdf566a526f242749a0531a557a35f1fe29edf6d76cf36c35a69a557ad4790de5ac3a358499ad5aa89974bdb8ea974b32665b94e65d32e9acf6d8a4ae8516aa5b319eb962a11abc57544c5709b96cba58a8b5075f3a6275bacda7b4f4dcd9275bae8641d3ae96686b2e8dbaa5bad97b65efbafd6fca7bd35292f121349a7155945ef14f6fb6ba5c6b08738fba16aa5d2f5d0a974b32765b94b1691a805d6aa5d8b75b2e97b62faa8a2305f3adbb16eba59b9fb67b4f5edcf7879a795f74f7a6a525e2426129218a846a857516df3b75b2e97b715698b5443a8b6dd74bdf5df35f7ef7ff21ef5d4be76cbdb8d222f1be7762d974bdb84fc239becee77bdd31fc63dbc7dabbbef9e47d9797e77ac7b9fae80 <<< 1736)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x65647d767467b877b7b6197a79b568b4b37570b2636eb16b57b073af4b71ae1c5150271bad546f53acab6a2faa72a92062a8241ea761a623a54e4d26a44f4c1f52a369a2a117a09f9e9d219c9b1d9a6c22999897585625559695309418939291908f8e8d8c8b8a8959608887868584838281, 0x3435312e2db43218b322211917b22c3330b127231b0126b0af1206ae022a20141009ad2928ac2b2fabaa03a91ca8a725240e081f15a6a5a40ba3a20d0ca11d0f1104a09f9e9d9c9b9a9998079713961a16951e9493920a91908f8e8d8c8b8a8988058786858483008281, 0xc0b128e03028d05040d06078c8b8a008901880e1087861185840f838281, 0x17120c139c209b1a9a100a14991f11980f06970b09961e1b04950e9493920d91191d90158f1c8e078d8c088b8a05890388870286850184838281, 0x2010384048382050081, 0x1890960d202809905d05a14a⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 6 (branch 3 (branch 1 0xd4750836a1d691d14afe9a8a9fc3d459f352a9eaab4571935837b05abe4e423795c36c5d6c8b97417aec14c42e2d2b2a704982d9985aed33cd7dea9a70cf92d75621d43ea94c3bdfed75b5e529b0b144fb909cd2bd4587c5f915f5297bf7fb494fc7ee14f9361f5deedfdcf82b0facf0fa3e4a1f0ae99a74142ea54a8b5ab33d4acdef7eb88badcf35f6c52def67c95dabf42c43ea14a7bf6bca4eb0d357c9f5b7f529d2a93f73eb2a73f05ef7dfbba6e7d13dce7a8b9c3f73bfb792a8347d14dcf9df6453cf4257dfb98d8f9c02dff34f42cf79a3de5cbb91de857dd132e551c2ff05d7ca4a1c975f654aafaadf6a52a92ad3bcdf69e77df27f51ce8a965fe54556a52a92ad3bed3cfc9914fb7fa51a70add507f959515920682bfe768fd6df214674ed9f7db9745f7fbe70e6557edf39160746cba2b66a7fdf28aefc05837cfe5deffb623be3efb72fbfdf398277f3d4e6f4ffdf2abcbfcacb86a6d07ad5fe5e5d27ed82ec51fb4edd4bcc02d1786c7e645552cd2d13aa5ee7eaa4f3fd2ab2320e34a37cd37cffb2fff7cfdf6fbeb0e6eab67f342e10baa9bb25c5f236856cd1ac9eda4020459faea8a8346c1d1b6cb67a8cfd71f34746def5b08ccab39d1b79197173b6fff6e7fbdee7a6c41fdee72295e856caa2be1f22cc6d39ff014d21e8554f2733ff3d0bc9cde8599fe7a167bf8f9a3d3f25cf87a15b14af3a609de1 (branch 2 0xaaa15533ffcf54cf7f3de6d0ef792fdbbd0aa97d2143eb53fd1bcffab74d7dcf26b7f8befaa5895a1421a6a5dabf54befb9cfeab7df596e4add5fbab34afbed34efb4fd45bb3bed3f5beb3657c2ba96ad058bad52e2d6bccb12c37bc6e22ed33cd7dea9a7593e4b5d5d81d43e152de3af295acb9357d6f91534ab4ae4fd47bb6dcfdefacf1eea43feadd167a3d6fa0a33a768b6155c1f45beb3b67fb1a3ec8b438debeabea331be387bbe9acfedf73df077a6ee59b3ff5efb6cd15afad77f4befd7bfdf986fe95a50bf306bb1b97e955a8aa096a9709db68ded42df676df22fd873eb69f35caa5ba5c276fb3bdf212340f87fdf237cfe56df0fdefe336e30e7bfdbffbe5feefe97d86f5b46e77cebe9b5affdd8e8a7f2ffa53f8fedf47bbda6554d3553cd370f8277eb3cdc2766576bfcf37f707abd391f56cd810bf33be2d75fe1d3de06f7e7da4d279dfeeffd16bc8f97fbbfb4efc7e40c6d3ff8f8ff8edfd3bf667800ff753bf2b9beeeb9ffb45fffb7a2f4eceff5d83eb025a4efb225a4022dfbbe89728377d121316c99c20bd10ba4f84ed168bf09c7c148ad56d259521921d3b4965a1b3aadf3abed27a46c06bcb0a5b8065490f8b42479442a10a129ab43a44a452743700a5486765a1bdc3c1c9bfc6fe2ffd27b7c1c9c1f7faf28aa42a4427c0395e19fa591b1fbe1476d0371a60ac8cc50bbec79de8058727bca755 0x642592f836c0296acfbdfd0a9d28426ad0596f04884894f9195a87ce82cbefbdc1fdfff6c1f5ba721f7c0307fdc2ccbee2252255bc12212293a1e90cefd51d97dc370bcfafb046244e0e19de088ab047d7ce417cff76f9df2a9233825dff13347cf71ab947228f922490c891c1250242e2fc99766350a6cec9b5a91261ff94b7f970e62f9f5ca479c6948e72125f613d2e4f61022313ed9b56f7f2ecc6a894e0223691c7ce4c396ff2e7ddeb85edc987d85772f5cedece9413e7b7b365737278b6d32ae2915dc92db0dbd6b6c87c36f5add575ed60ad243ece27ade710cde8ee5d20c23fc49afcc9b6e69935b9b76689e93431cedcebb0f523ce31fe4fca52bb5fceacdf2b5eec2ebcb398493fbd2110dbc1954874a20276455ace95daff83131ddeb92d1d23ff49edffe17d2608c747be74826bd1f92c8774691975ff370ca3c1d4795f0d9090c90e9f94b1436763d2118e2faf2250f470abcbbec3c8593462bd121bfd12fc8288b0554bf4864fca728bfd919d43907a3cbb7641b7aad2acd1decdffdd9c90c0d1279524353e6e0a6fad1907a0f83ef7f301b1f6f2300d20092793a8f3a1afffc073d07c1f1809329e743121ce78c7d219c82b9efdb3b0fb813f9f3715d73fdcf2669002127e79042e47c4ef57faef495731b48e3e725787fb97ff2e1cfafbaf9efe7a5377d9cedc61f5602edcfbd457ebc1014f46d448edb3)) (branch 4 0x3ef232a5feaf53d086ff325fbe67eaa9364935e4bf1093cc465e9a764e7de0ac8c75775fd33ebd1b570d6d3cfd548ec3df3e28d77c325b33e1e82a983bf7fcfc8f4f3d055337cc5f3dff66f7e792d245e753a7a36aa4347789ca3ff995183fe766d1ef3239ffff30819569916e613cfc5d9df1b2bf14b94872cac3e0b3d3dfc3f5dc273e0b32707bda53f059e93f7b1e0b3d2bdabd5b3f167e9fd5b32efe69733f07b7dd4b84665c7cf9bfab16bd1b566d37ab67fe74de7c463ce55e1e82a83319ce97ff9fdc73d36c7f71cf4c78fdf908ccf9cf1f37a0cd2c5ef346d57e57d49ea57a79f22ab0d7ef8ee5ed3e36579b55fb97ac39fbe26bde68df8f698cfbc79fb9f7d7ba340f79a3e3cfdcff23de68f8f33e1ef39875f4af79a37ef5ecfdf1eae9ef347d7b32e1dfbfa47bcd1cda73e393d7bce7bec49eadef0f69bd78faf79a36a52af53e7ee6a4ba7bce7ee77dfcf6d7ab76b6f5ef346fd9fb9f7dfc35579bf7af67a6ba8f5271a88d5de7dc33f72d6505b957303fa56babbcd1a42fd4bdabebd6910bfcd2e14783b23474ecef5fede79cc5874797fc8721792af4b4d1ae92e7511fa7c1ae62e0f513afeefad7e684117c28f279af7c32e9e7235ce8f3be192d45f352a17bdd1b6ce81f5b655cd712f5e8e77ff8f77b4fc0b79dbeab7660cb78213ba0e06fd9dbef9c655eac68e77ff8f77b4fc0b79d5bb30582de0bc48e (branch 5 0x5d38c87eceac3e6afda2e9f4ef90954e5ef74e19dbfffd9d996f05e447d319a933a3b9b34bbd77372f40aac065e178ffc1e3e799edf2ab2fb2e1c2f97b9bf9c58b9782fbf9e737f6c5fe9de7e95dddd1dcda6e2007d229c3d00cf5cd602d76f78c5f2badf4ef40e7f7d38fe9fbec35d19fbcfe0b8751e646f2ba0b3daf6f24285ee6bec3ac061341612d503a8e65c9089dff6933a8ef9d5fbbe5f5cd96a0005c3f05ffd9bab3a8ef9ffbe1094041f5cde72025cb6fffc1fff66ea2fe05e1ff7d72953df07a8dcb367bfef9af9192ff3e3a6ecffcbf83fef83fd301ed9ffbd517649b9bc3f6e1d8fac60b01fdbe366f3de79cde1d93907fb4bdcde1d93e2daa6a77fb79ec9f10c957340680b1e0f0721e79d477ceafd2b9b59ce65d38c03ecea3fb707fb802ed79fd214a6f3dddcc7aa8aac5331ab829a57ee6bd5459ce7d70b7bc916fa79eeaa3b970ea3cc8176bcf62f4de7bbb9b4de7e5562e5e04beb962f2b39cf7d3cf77d38fff3c9bcf777369fb62ff4ef3be9e7b93d2bde73fb6df669aabcd52fbb5651bcaea10b9ab75b00b305b9012e08f3a36c26bfd8bec49e6173fdff38ab7ed6c02cc39d1fa4ff9e45aeb6016758fda79d1fd6950b9b2186745760abcf5dac1100c3ce5c17e757873b2bcf5c445b99323cf5c850e645579eb9004b2bb3be6afe08aa06fae804ced275d1bda12d4a6622f3d18055942f5eb11e765 0xa17ce8692b90df640d19d43fc67d1e64d89511721bf2169cc28276e22e2d5f9fcdc9a73cf47501e7fcf75ff97766e2e0dee41003eff9e7a27433ea1e408fbfe5f3ae4a5117b44f42f594117b44f40d46a174f72f9d5d2579e857fc67dfbe640a8476571ae7d409c9f2abe791bde37cf6a7a42bbcb493d13d220a13cdabb44f45e76a8bf505528da9b0bfbb5952ecefb62bdbb6df1534e8ea121a95a91d511fd5a7d2ded42fd73d9362fa5f4a464d3c97ff8450f6a79139f16f68be5822c5ece11feffc2dd3117ddad62ddfc7dece11102c8ea58b7b5dc0b2dede4223a9602c4e3132f533a71c83359b06cb13c94b4e6ca6e152cd83a9994ece36664f0d4ce9bf639074bbb53cd5803e599b604e293269761e1665dfe40e42afab9bf055406a66a5860955a99a9c5531543533a7c87a78e537a99a95809994daa674faaf78f48a86392cea66a53a99d3efbcbad51a52a5e68cbf0878e419acd837d3721cd94e966c1dccca7871b333c61e2c3b3c720ed778a7fab4026b336fe2ccf09620b9665c0e79afaaa80f0a6dde27c90bc29b6afc02a87843f7de2f1ca63c3565884ccaf087eabcbbd2d2f1c963c3564f843f4fcad2e31588747b0f69aa3f476625c93e7656231f8367da6b1859b3da85d3a3c8fd7f83a3dbb30e8f7f334bd1bfaecaf9ff5d95b0423017db4aea0ee36f38dd8723b0f6a57c865bb8201576ddf07bf3f61))) (branch 9 (branch 7 0xb6f4bb559e0e9c778845a7bfc5fdb40913e82e94164fa0a921b0264f9d92f3c3b26825437c596c8c729e5566656ab65be31c9789d56c8be23378881c44a19942265d5973e8e27ade1f4b085e36394bb2284e99957054380108d55bc2db8e4ae9894dc0385b43db6322b838f2244811284c9728687c7284cccade143e392213bc236e239c5fec8cacc62895cfe224f4695e79a04e31fe72246336c3e6fb294c8b9245655663e82654a7d5983d414efd2a5c746905ae476c9ebe9f90b51dbabec00ec05d4b8e33fa5eefb85e2251a9117d28749da5a48fc09f4bdf141d10a15bf949b7f8e48c4edeb2dfc8c1f4ddb855c5c93c0959f21714645fcac687e46ed748d2bdc05a4a3b9de313f6e3f0c69082fb68f0d91bd6557df931236b92787db278b4eeaca76c6097b037f393d4977ec316b91959b2d92f65093da1680c7dbffc4f7068077c485e9caba70df2330f287493d25944651e0249ba70fd393b4d1bfafdc55df714e31d1634c18edb8ce4f618c2d722bff87db6476c825c65547b4f02ac99050e7c8ccffb6c415d22fb7f342d9595902816a1f700fbb1d3a4c05420fe0f51cf63a0538fe3e7887a4c64ab71e446ed2dfafb69d42bd7fea79897020c55f6d3cac8d558c14dfd71f7e7f078c763b6ef1dbba571f7ebeda7f4b1801db66ede1edb69f937347cf69fb0fb66a6b9c7f1f3bde5fafb7f2f0a6f7dbf97801e95c7 (branch 8 0xf7bcbf5fcbc3b696bf1a957ebed33b04eba9bd49beb90ecddb5b4e935552facd358dabac5c7b69ab6ccc2fb69acea06586b7bf4a75585ce08cb767711143332829c9942388c26cecb334013bc2323ce7044ec16a19994ece4ca0bc461367334013b2c653b73b0770467d18b3ce7708c9b9c112366af1184a38b7d04ce5e936eeae0ed37111a889fc1f4c895e576ceffcc28f95f88cafc7f46df4e7638004704886248881e4444fe1acc85590232f1b7d327c0023c9b8f95fbb1c2642b2bc77fedf4e7638004e5791caad28f38ad66692bedf975285f6ffc445de37f45afdc657c855ea0ec5ea75e847e397ce85f4d2b7f3c9beca53482a73b897c6c3392f18ec880c79d2be33c64073f5680cf597a68e28c92cf3d6ee0847619a22d378bbeca634a22e70adac7716a4a9dc5180a30b9c2b6b130b108d3e33179ce153b8a3233ce70ac6ede24edaae9b772277146092ab036b720568c14e76455e7a61ac633179e7a68ddac8c872174a513941a5a9facb3a4d2dabb5af09f81bb6faab178d934f50975ab6b65aef6f37cc6a333e19db879d0663e707ed07da2fc2b59bd186c6d372c71a431660984f394e369bc599242d32dc1859de33cf1d8b50ed5d5d52a98b598acebb8ab0e130e38ce1a5d812b32e4263cd7de364e2d24357c75638b4378fa78e530b6de336d5954ccadb6f19edf13e93471d0e1c6bbe5cb8ec3fefd9ed26 0x7fed267865b83ba3c29f63b16a16b31475380ad70d241665cbcc79afab38b497d5cf1687d271ca7747ffcb099995a3c29a7b8f966cf1d0e1c6ed9a300fff6d77ff602ced95bcfb4e55b3bc71d0e1c6dddd38f95bcf1687f98f73f9d5631459b38f8d269f6f9ae167fceaa7660ef0c27dbbbcd9ef1e7e8cedf647b387bbb0c58fdbd077a3fe804098dcf4a3a0c86d8dbce37e5ec6e56c6ee90c07e770a36637cb3ede478613d34fcd43a3670e376ef6ddf07e6a85279a18fcfce1d86f46ce1e039e599f32dda68fe37ce960558bf8cc9f656c244d2d0d2ac728a1cce6656f90974aad2f1d0e1c6ef1213af19ae48650df33e9ff50f7c19937cdccfa6cf0d1871e5c9b3731e2d0e3946a6656f963a1c38db9a5e5cdfd943199bdb3e976919654b18be79737c2dbc67be4ac9d2a5c7465ce38e771c5efa70034f0bdb4ff976a99b972bfc6c0a43a20169dd81857fe3f3da1bccfb24db082d169dd3a9106d7d5b4aab56bf6bcc7438718ed29d0e6fecf33fc6174fcda67e67fb4a0266efe1c7e38d3b2f2e16f6bbf4dbddddcab678e870e34af3cdb15c7438719e4f38dfdf3b80d8fb776bcb8f971738b4332dfe5ebdecc391c6fbcff8d2f5ef56946b8bebcf6f38646edd28de797978d22202e3e5d61367fcbcee12b1aa32f38409f10fe8797e7103b2c38ddfdede60fbcde73887f2c6edd09f6038f9b65bdcd0c16bcb96f33659c)) (branch 11 (branch 10 0x37b305aed0b10edc7e3b4b27b89e65f387f1afd9ed0dd224da7870e337c68d96881fccf35cfe4419959e91ed047a5679a2eadbd6bcc74387180ae6e92b8f1b236b9d1e1f4a88fdeef0b6f6ebb8f9b673431bcdb0bc2f7d9ed0dd37b49b50d415f686d531f2fd7ebc848b3d036024fe02b0911986346cd5aed11b3d3908fc70feb0b4660bd18e8d42472a164161fecf339e9a7fb3cce7fd72817bc95de5544f79463b135e98303b7ef28c7e3e63f6e34d658797eb6ef1b9e334322067b5f97fb87cdb07cdb31cb5d2bb3b2aae0b532f1933258d56b99cfd3f4b8e870e338f9b663b96b9d3e2d749a576586170036ad9ed9f6b5f457eec17c331a1392d98718b8495ce6268cafffed8f43ed6fdf07a330fb79905af461f6b5e8bb26e25caff78cdf0fb0b7d389730f4e7ed1987bb0daf78ddcbf79d90b3ed7b26ee66fd7ab3adb529dc65bde6baa7a5ef257fb389edccd7db5edd461eb5d4907df1d520b0bf3be89623cd5a1af19be19b9e9663303a3cfcd5d12f8cdf0f9eb8d5e36fac2e25cbfdfa619b9ca8c6611479c4b9868e187bcbcc8fcefa25c3d60e9583bbd74ff7cbe97bf4b7f383c1d71919538b6fd33438718cc9b743e65bc65c87bcf3bc3ed926dd7f7c75336fb89de1aee957144e1c580716fdf838cc38dd5ef7fa63fb9425ceff730e375aa27316a771e712ccd8508973db7e5e9fdeed92bfe0d87fe4deb5fde3 0xa66eb9fbfb6e9bf7cafdf9df5bcb3badc217a6e25cebe5dbb12d7c6febc6d2a45bcebf8e39a5ef2f1255e66d636ca0eef0dfbe614abea97df07714c38d86754c663ed8f7c75a84469522af7c1dc530e3619efc36b757c81dde05f3b7516bebabef89ef3d63f5461b55e355f5b6afb7a1ea15916db0023f60274fe36054ffe3dbce41cf606d1fe85b06c6d3997e62abedfcf7f8bc610d567571d11110e35cb8171f8e2f3c61fe8d7c5eccf688c4438d363f87df326d6f9936b5fd18b88871ba324af86221f4d15dfcf8621f170c43b71f8edbf1487fa3667b4457e2e1c6eff210566ed21f0edfa943fd10e34af3cd0438c2f9f0c95f7ec3110fa01b3cfe88ddbbbf9df0f40dc7ebf3364341f38fc739bd56c325d3a5646f919f01fc4d28e7dd7e90c38c139b9c5ae91ceb616bb38886c82d8888718ede8de842e6c4d7bc3ad85ae21d6c2d7cf1931f3418e5b155bfe185705842daa845cbb642fcefefde75778c2d73956647744da73bf898a021ed9845c21da6e2604b1af469dae2604be25058dd085fa0ce299cb87d53200dff75020d93713025cf67a3cdc2b93712f9ae0edf39ca5fc320152422eb3a02348845d7b7fea1a6171db62e4bda9e9889aec444752c6be11e836c188f19b4e7c23a96102fdbccce267f30107110e358ad16cb8ef8bd1068b2c6c9ecc4e28edb47871ec14e3f5c8813c4ce7bfce60e221c6e8ce785) (branch 12 0x7c1c7e3068e4f6930247811c623761ee38397879b37c774c4e307feda8136524e362220bf99b059c5c6e0d21d81d744bca39e594c61c690b87e35c3a170e6b81f0cc701ca37afae2fd8b98ca32fb7cb883aeb4f18838dd2243b2b8bd8c41c6e687bf35b008cdc587dbe88eebe311b63fe7db8c4f9f6f5e373182eede2b4bf71f8bc6169ad8c4e0e23a4c87eaeb631383888dc1f40aa6e0402ddaba704ee78c37ff22dc1b526be44bfa0d706f6975db7927f4de9893131d2d3fccdce1abc3564c67aad83ea53afbf2bfd7c2b6e0e29558afc09fde13fe0a6aeb15d4538ea182f7bd35b7a78ec5e3d42739f41b6235e6699ddbe84ab54683bd7c7bc671ee9c7da210fbbe3ee957dbccc99808ec4438d4ec5777eed7bddaffdc7aa5f7550674767ee82eeaa7bcba7ab7b110e371e74676cdd98616f6aeeedd38ee98c46d9a6fef7ba4d8c28683def761bd872430fddb871dc3a2e189c4055db54cd8917ba24dc72643fdee96a216f569c762234d73626f4916ba033bf1358ec446edbb06572e98f05e249bd161fa16ce6b634dcfc18587a0e9ba4b7b1bbb896cf7ab7ab4d6c476221cd89a737a4d7bd8ec446edbcd0b0aa6e75bd5b111a9b37bd5bd5a6b616b888734feaf7ab7ab616b8886dfdee2e1badead7110c01370501581785816ed593ce7d3c4e7badcbaeb2ddcb7bb1c99efc7457d91c8ec923bcbe86b17059cb0bdf6b2 (0x290aeb6870ed8aeef5bd4c7bd4ef629de89812febcbb7ccdcfc796f67d60ce8bcfcd6ce85b17d08ce990632a6cd75edb355d8dddce469daee6803b4ec5777a7397d71ed7daa9d8aeeab13dda85e22f7b454c7ba55f630b818ec38d4ec5da315ef689bd56f0982b46061c6e3ced92330db5bfa2b46049d3dec6eddec3161f8ed8b46061f0882aeda9bd15bd818ec3e21219b1345b3a319e8adebdead3818ec30a40f015c146d593973e9ce4e11a0bbd1b267aa747b3c9d9737bda3c76c86962d9d8a77b03110de0631826418def60621ebb14e3b0f50d90bd3bda31740c760e35429d771edd7bda31740c6eff9cf3b60b0dddec5d02f173d3a3031d0fd02805411051b53ce84fa773a45e43675dcf173d8a70307a854abd8a7008ba063b07111ad97b62bb8ab17b1008ba060e375b9ddce8ce79db0390e01782f81603f76a19e89f4ee789fb385a84c9bd762131740c760e221daa8ded3b15dcf5d88ba060e20140a70f83cc3d05b02c161eb84c0c76221bc05098040c760e2218 <<< 1072)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x74656db358757077b2646873b14bb0afaeadac714c1e4fab6a63511c6f6e1baa7254211d25a9a822625269a7a62653a5205523a44e611f504d2827a3a26ca1a0599f9e9d9c56579b9a992498979695309493921891908f8e8d178c8b608a5a898887868584838281, 0x393f3dbe323b363c052a20382d16bd1b342fbc22173e35013a37bb331cbab91a2926b82bb730b6b52e24211db4b31e13b2b131282725b01807af06aead0d0c0bac11ab0a23aaa9a81f10a7150fa62ca5a404a3a212a1a09f9e9d199c9b9a089998979614959493929103908f098e0e8d8c008b8a02898887868584838281, 0xd0c8d12078c020304058b06118a0001898887860e85840f10838281, 0x16109d239c13099b150c21200f149a0e990604981b0b9711961e1c0a951f1a9493921d91900d8f8e8d078c05088b8a19890288878603858401838281, 0x60102850384048382050081, 0x7508e1231630601a30630a3⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 8 (branch 4 (branch 2 (branch 1 0x43d0e825438a414baa5d1343754e4f6d472b25d54cfdaa938ea05aed93a90ab4573acdad410f169284ea5bd5dc262ae11c13af39e7d136bdeda675820b78269f83fe6d43856edaaf10f7bfebf27eda1753753f7f5be2584ffa5fb3e0ff5992c14baa6d13c375504f6d4c975553f6ae4e3a8b6ba14ea82bd164eb76b9003e5b250bd427ac39915758e09d89cf3ec1b62e4d33ac9013c834fecfb76a5d6b76d5f813bdff0ff3e9d5ba9faafbfdbf82ac7fd7e17ecfc3226b14ff74f3c31c1d671b52531cf142b7dc9d271e56d46d774e1ed3862f1ff58a739ff5593230a7a926d39b994852e9b66d56d5f7bdb2add57d59dd86da7b0db3e17d6814d8e155a76af6b3bdedbd59d5bdd24f42fadfb6298386793070cf34c1ecf0cc1c33855342ae18159f3a7738f16ab0598756861dfbe589f8e78a13fd6254a3855a59968735ddca5bd26e757f587756ad3d26e7c4e5565702dc3997874ed86d8f7bd12c1d63d65dd4cf44fb7f045b1cfc789841d58e8cb38a0f60a9cd30609f27138639fa3e1addd3f7581fed918236ccd9741ee267fd8b60db3b3931c13c3b1cfc71388656b6cad57a0c1484d3c4ce6938a82717fad614e8dadb2b77fe7135b06d61f1c9d8dadb0f16c9c92613836b6c3fece050ec6d6d878b02ab5b655cff87d261c53c164dcf82eb814bbc9a5b70ee056adbef5d8675c17f21d184ecb6cf8d92bc225069c854 0x4fad78bc55e1119c438276c73cfa76db2085d3a675ba085027c3b4d87e6f6c9042e25bb6bec3e15da0877b0fd7f8b44eaf410f59d87bb0fdbf3aae7b0ff3e9fc4f7452ea9f45d0dd5793db6125d594fdb3938ea2faea73b20cf4693b5db6402715250bd437d6fc3a2aeb9c13b839e7d7b6e1cdd33ae501be3da7edf8bb60ebdbb6cfc09deffcf9df02afd5dd5fdfd5f7a887fc3f4fedfe489e0a7373cf0c83acf046689b12e8302f56dd874607a256f21934302f4f4413a78178dcdf99168308fddc3ff03213accd181a38f1a4d746da69bdb7db8ef7aaa6ebdd71d73dd00f554dfc5fbd034b1c5ae9db7db8ef7af75c75cf7403d37f17ef06b05c70373e749c782d143849cd1616e1dfbe28f40a292d1191bf452b1c9adb9d5d49bde816ff5cf5df745b7ed33d16dff81c5d66f03991d7452b1c9bdbbd3b79b7bdef69d45d7bd7dddbf433dbffd9f44b3ab1c5e24f77a8baf7afbba19eecfa2826273071c1f3a2e279060baf47a7a883d829c7dcc1d6b4f93c93060a70f937fd2692dd9ba7ef70dbbafcffba17e8e38bdec0062d4007bbb129e3f1448080145ef60c337c9677bbf42742f777a7cff193d8e3f70ee9e0c1edc0383d3cfee609e2088e3937556e242f7173fc5fc4a7d6c1c755a4ff1405aaf7f949f1c54a7f164d931c1c678632838ce4e0e3b71ff1218e0e338dbe7f8a9d1abd55ba8dbfcef9ee0cb60d5f7386) (branch 3 0xd57f7f961f1c9d8d5ea8e1bd51e2d93924c1abd55b8ff54383556e3fd536c4fcd91607557aaa31c4eb6c33a31dc546ad06176e2f24dfac9f58bf467dcc034353d729c20590257bee44f61b722221f25fac974f0f69b7565b57b7e7deb2b775fa08880f7445894f776253d747b4ec4a7ab2fadfbbdab4517f92a5d3b01b11def6ebae88e89eeb8f6efc4fe91b0649b862e8b7249063e3892320e9daedbfef7b775ff4077621ff9fba25df839bffd8373dba48cf09c6e6e9fd9feae3ff13c186eef0788ae4527f0dd36ed80d88ef7bae88e89eeb8f6efc4fe93c186c334fbf82781fc19007220ca4fe40b14a984693dc89844e9d8ad8b3ef4bd16835d1975ddd58a7b12eabbf1fcb208b1c44fafa9ebb312308388af5f53d8e215638f08b3d2f3524b463838cf20846116cc3370b867a5b151c180587b3d2a7b1c70ec7117e86cc3b707c33d2ddb10b4558eec7e87a24340443eff29eb0a411c1c67745ff71c13f35260abf7aa2f71ea245ed8e33e622c71fafa207e221c63377a9d3a3868f25a5dfde0a4f69732213d45f2d20f07e09634a78be73e09f858b03dc246124d29e90a63e5cf6279c58e24bd1392c5a92c5b92f721473fce6562fa98b6fd3e3e91dbecbef8dc23ec26fa4906f9ed987ad791333dcc77cca914cf7198d67cca647dae3f7af5fece336f4c54abeea9403742533dda75f518f4c52369d4abefd9ed4a228 0xbb9984daf4ec3201b65e8ddef46a67a5fa6bba35a03da746fa5f328e381f4f41cc952eb83faf728d5b20dc5b922e4f71499e3d27275b114a8eaee0b07e8cc26d7a6d3a36c36cbf7bda74cf4bf4d7746b407b4e8df4be673c727e9e866f2dfd7b95bec244b60e6ecf39bb3e3da6e7de5dcdf8b3b46408c5a5294c1770673e2c38c2c69d86d97ef7a33d225e99ea5e97ee993d1a9f73ec0ce33037d2fd2912c016989836501619fec6a59863d813573cfd153d051602b21771fafae7c7a6512f438cfeff709f94a4d2c960e26bd1b4ec5e4f5dfa3987dcc777e271fc403939491cdebfe9ee9feea13da0b46c4afff4280058c473939531edc7eefdbc37e9fea207759cf5fda145147d0a273dbc07b13fd9ea188fd8da0571e48d1fe8d68119638cf01a1841afe3fee49f3fb080dd7e74f638fdf25df8862979c706993a3f904f11f464b8fd644407d55fa444174442cf67acf6f2d0d144083258110427b78e6ff9e0c97d5684e8ec5e9b4dead5cda6089d19638f49fdfd940d4fc6793634c4c4b7c78f84f4c673071cdc74e8cddfda9794f3e47d50ee97de0a43731daa1cc904f47bb698e12f6ff3c13a3b0b359f8862c0b63fcf6112eb113509d2e7b19baa13a32c0da84e31fe760351c88e1aaa5f6437c8a858893ed10293d6a883f66ee733dc0885b3f4567cfe3377fcb796867f96b0a62de2346ab3441d0221edfeab79d444)) (branch 6 (branch 5 0xea22f7fca8fd47a7b79f4799e3defd3c1aacfb7739e5c9d0d51ddef096c8d552c4094f4e5b5f856ff53ac4af5107a887dff1f095a8f9fe5b7ae5b5fef225d06eca46b03fc8beb209ec352f7c7cfedb3a326dd0a6f20d552e7c8fb7fab3d0d51d191c74e42e645a74d38fc90506dd69261b95ca4c472b95a8dee8e7fd2a95d2c1ac6dd69262395caf05ecffa575988f6f00daeb40747e57835c74f6377b451ef7ed79cb1b19d18e09d3068d2c7fb3e47d1fe8fd2dfbb3c15a13a3b7b5b38694fa2c1aaa5bb731593aaf5f30a6d9c87cf7d98ff2ff6d8fdd1bb5d86cf381ee9e3ff6eb8307b3a320c1c75bf8275a8d552f7f51c9d0d552f67867f003629c9906a03c3fb86c538d29e1a3554b76baacfdfd4eab39fe5fed8300aaaa5eceb48065552f675a32c271aaa53c3836eb4adeabf1ff13e90db8e24ec6dd695bd3fe2672c25b71e0fd8005b8e35c70feaa96edb6ab04921b6fa73f69511da7ea7b096454d12272dece6dc83c6123f69321e6be361c5c61c943b8c3f4fe7561d6c36b554b76d4b7fb2fbefd0fdd1a5767d9edebac3b9ff7a8e393f595c1b5878f069e07de2706d694fc596d386fbc376db11a36b76d74cafa1e3febfb2ad9e3a2fc3a0a6d4ffa8576a75b06d61e3feb16c2db5a80ffac3836b769f8493a779f79d67b95a8dad56e7271effd1d05b6b4a70c6d694f161364d9346d6aa94ffafca1c5adda70ea 0xd694ffac38e17c6d4ffac590d1b5a5bb4ffafcb9e0dadda78241b53bbc2c49a1b53feb151b5aaa5ac0ffafd82caa0dad61f427fd51d0dad2d61f427ce3c36b587d09c9d3b5b39ef8b0f02030b5fee7fd65634d62908c667070e6eb71e81dee5feed33d7adf27433383cf5f67af4d381390669e79f27473e83b7267c6e39f4560e9e78342799c623149d6bef577d9bd81f6e22ee867b7ed3274293ad7afb3dbe9c82975a7475c1db933e378342799d0278e6ef6fd7dd05ddbd3da7e03d63bf5df5f77433a134e2778737d8f4313a7c39f2df8394e2ff99d848c73e9df77433a7473e83a0d09f17da469a4c134d2bdcff068f6f786a1af1f04f0e869a572cf34e02647a4d1507ca384f325da46bc9826bcaf73fc223dbde3d0d78ac8c2787435e572ce4c8f1132aa0f94709f4cda8743acf33d0e80055d389fccadf8f40427d83c6390253543d031e8d529b86bd696894f696b1c89660832e7b4a8d07f8e44b3041973da5469a11b7f44a7b496fc639ce63931937369a9bc0e68344a34d50cf257bb9335a1a68fd098c7269abbefe0d4dc35ebbefe1e1c9bbee393bf379830069abb9fc6eb4e2dc6ee7f1bc3718e4d3479b86bc7e25244c639279b84f1576f21c13cdac64e8723076bd49e18030c93cdc4e9daf530c0279a3450ca13cac2d7d38d62906c43a4261a90ad3596c66c790706c854aa0f30747f7501ea559788b58494) (branch 7 0x72710c7a9413e08e19072710c7a900d8e00e2fd3bfb9d47f33592746b2865f128b4f657f5c4a5186e818fe66a524830d3a746d90cb8b4eb57f553b8e3495e3f618660f56a90a59be63f9993fc61569ead04ad7d8a5b6439cb07dff21c3c5ce48cfd8fa53a4669c3effbdcaf00333ceb51ecf0e8759e69c104e0e418d78427c9c55a1675b15d1dfd4d690753f9975ae749ea1f515e077a4d61df90635c4d530af03bd77af587715e0de0ff15e077aef619befccf15e077aef5edf955b9c0b6adfe2bc0ef5debdbc12b90faad45deb54df7c0f3689d3aee5ab59f3d6a35e8fa7274e2b0ec55c2e4dac6ba72a6aaaf6aa88c722bc56f16497f67ab526888d1dabf30756f7493d5b9027a19bfb309345c38ab496f67ab5266820e1c55ed6f983abfba21ead49815848c722dc3ecf49d56e91c8bf165c1125fe233d4e89c0bdd1f4bfb3d111804feba44fa608745e39277824f2b2a5d19cf15ea9b457aabda4dfc57571ab93d551681caeb5cfad08af5578783f1b9e68af6d19e3e9bb8b77ecf45f35e551893c70b7ecf4599b816e1c5cb80c33d9e80f5a9c0e7fbd09a07dce277ee253819a2e15c5f417c548457ad8cee05ce9f7ab01715345dad763b693c6d57aaba6df573e1c7a2d03d46d70b73d17902f06b5c12d08a4dcf4583f1bdcd15c5e7fba2aeeadcf457af118070b73d173fc4f734feb5ccc95cdb0acad6eda6a844526 0xe2bd574f555e1e9f3cfe53a17b548ae9e16fe13214e79e8a8c41c2de79e8af57567af1ea77a3470e79ec0b513931268b857aae9bd6be7f29ba6c05c0b89cf5f2d66809e15eaba6f5801fca76ab7fb8ed0bee713e9c4bf525507715ebaae3dc468cdf475aadf8dee68a22bbb1b55eaba73f86bdd15d39e774f8b51b53f7ea36aba73647d5db3d7d9de7cb51dcf2b7b6d0ed949ab8534dae9ae6cfe6b2edd77b0d55352a4a751acdcb621d0e48e195e74eb29a56b15a668b7c716fd5d0d899d24d3cfdf2fd2d515f469e3ead90bfb71c578fab9f3f6f32fcdf29b35d00afa397b6cd3acdbc407700f1c3652d0ff81a9b277de1739e7ff287b5cf6d33acd05bccd3f27ef7ee2bed6783bcfdfeafecfaf6d2bf5678b3bfc3f03f96d6e5a7470caf3a959652b5ae8bbc716fd670d89a524dbcfdf2fd2d38afa36f1f57085fdb9e1de3eaf3cfdbecbf37ea07aeec2be8f1c9b34eb76f903dcd9e3870a1201f2e5039dff851cf3febdbb6cdc9a675a20278be9fe7c0fee57dadf0f79fbfcef87f5524afd5be2deff67f67d7a4b7854c18a6dfcff39ac1f397275912d14776d6e4ac20a73cdfcff5f6dd38f0bf9fe7349e8739a9fbc120b791741cedb139bb63f1d939b5736df963fc8641b6ab9e6ddfa2267073b6cb9a5bf31fe4920db5bbf426b20db2afbfc9e2e16db1bbfc49a0aa6caf8b71d8279e18e9a7578afb73e7ef4ea015fa))) (branch 12 (branch 10 (branch 9 0xe6bddd3abd406e2a9b66e70974978cfdbe0fc8001900c80a407205d7e8bfd3a74200bba9be916e57d8330c43fcfd870238770050ff126f4ea07c6bb95fa0fcc3d8f0ee00a5dcde9d40f87776f9e0e06d0bcd257dbef3f7a750cafd7ddd3a86de4d8975bc34554bf177b6e5ec70365ce1ff72bf5b774e6e4ec4bf1713b6e5b684e07c33bf12c1c87df3b062384e77776f15155c31b737ce269ffe06fe36af65e2398296d946c4fe120d46beed908d7b9b23801773e26a373e2dca8dd5f8aa070f44131617b0f0d10db908e9a7ea457d85f3f7bbd3e57e85eeef4fb7e2b2bc80d12fc5d6e5edc31fe1d897e2e2374660b7c188e671227c8aaa557ed28edb80b2d1e4b82e0870637e6efe362df061788e17906d3a2aa8f50f71968f25c10a339f3fcadf81bf8be07c9751b166790d2ee79071762884418cb552c4f609e78279a22b3dda671d9f6be1dd9e3ff17239db7deeb8eeba9cdc3612c4f23d1f3658aecf9f6023c767d9f6b2de74fe8902f7b195fa2bcc3d8f36723bb2c6de0a2a9e162b9f605bb95faf3bb1dd8df062d207982353db7d7152705315c8f723d68e76df3d8962978cf5edbc1fb00aedba7b147b59789d1f5d71fe8fd4182dc9e46e7983b05e14bb9e222d4f6062addf31bb595f4cff176a3854ddbff72bcf3e0f736ff75379c7692fdcdd5cbfddfdcbd683cb20a356ccf20f2770546c199e2d9dd1eb06e06a 0xafaad8b49bdbaef76923b2ba5cde71e6fcb9fef4e5d33052ea360c46c199e2ba5d83f9f011b9e37eb91aab75deeddfe97de0e2dd77bb4bf6ff7672969dadf83ad46aaddbb77f977868d55ddbe0c474f15b3a4d393f72ef595d52d58310913f54928994e82eeeedbc9f43ea1fa7cb09924c27cb61304a2d6b20e9eb9d27a5c03d8b64f2be9487aba5dba00cc5c30d2523eae9779d5afac973b2865e1c89ed8eb6645371d621dfe64575752c70b322eb6b8443e455545aca4a32b3cda7ad357f3f6cc83fb255557f3d92ee986f9f0c374f9fb6641fdb4abf9ec97754df48fae0ade1ff16e32c5bc51128cb6f9f0b7499ee2ab3f0c9ee5adc5b8972c9e6f2687d5be7267f1b68387a5be848136f2685be6536e3eaff7a6fa4bde08ba4d0fab7dcbde7ed2aee1cf57522bd8cbc18eb86157dcbd8cb6f822ee2ffe0b556fdf9edf3eec6be87b8fbfe4ffec7b231978309ff1c19575451c847a5faabe4b2457908dbadbabf23194baaaae0c4bdd32de0a9d1dcbb15a111f632fd62fa1f56e5dc151b07c4b72c37517d8cb5c2f5dcbdef2f045c0ba5de3eb7e04a7ec188fb1f5baa32ec23d2e4f8f570842740d9f907ddff0db8b4f445f8e007eb0f9bcfedba55f613c383e93bdb7cffde36464fff04045e0af76190dd3fb6e4f0af76bedba7fe441ee2aab90c2292f236f2f90c1465ae432e41b9702d49fa5a8cbcb906f3f2e4362870) (branch 11 0x661e0c9f3dbbf4234f2f3aa883ed8f6588643562fecb096a686905d02b18cff081be95a20d20df8c748d20ba0c1f4bc56fc8f041a45740bc56ea78785740ddff8054ba81740df268ff5aaf77b616a682b968105a0c1f59cd2d1ddb32bb75a20cb9edf845fa3711b40df941820dc6d02ebb7538b7c8ce81fca0a96c76c54b9c38f131998a3beae828d2b98e263b23984733473e43ae00e515905e1ad8b7637918b0d6e7918b271e1fe728baf1e1e4e1ffc5d9058c7eda70f5e4184c90d799621a52ed6d9756ec32ecb2ecb2ec155f0974bb872de7b799da434791e9f3f720fefe7b7b195f4278d4f315cffa9bcffa9bcffaf1f12dafc4685f2bcc6e6b42f9731c1d576a3138a7150137d6b73f1638c7c7c49ebf3f65504797e750115e62b35f9fb3b97e7528bfeb13baec75895ca9d93411a02254f8e3c8da7b411f18f8f3fcc9d4f316dae822b953b2a8118a9f1c5a7be02f1e7f993bfe9fd0ec5ccded657de3f7c239f6b2a50459ef3bf546e459cb0f22f28e32bcd8ffae4569b16d12a7b1e45e51dec6d31da411a0a254e91e46a3fe516f63f83b44afb1075e35e890fb1da3e7e3dec747fb1a46e8aed2a79bb7a3fc15237457697fd2dedee8aed30cf34e6b7cad15d227bd8b745769765de0ecbcc3349f9fb1de7ede91ba2bb4da3ca3a87dec762d1ee8aed383a1f6cac335bd2b82aa718e5fc1edee8aed25c3bdd15da707 0xf6fde91df2a895f846717bd1ea315da77ca0751ae8aed3c6597fbe50e57b161eded12bf0aff76e45696fc83894aa17dd7f8b1bbeb928c2192926f0c9106452e96efc0116e9d1a9432dfdf560db712ecd385bbfe49a16eb07c2f2019716cd2ea50f6fe7c1385bc81b63bbdee263cf90fcc2fe86df1ddc2fdc6a55218b34f881688f1becb76f8eef7a8c9413b5a8d823eb77e707fe21eefc97b77b4846e2aa3e270f4b773ff1c36ed392beea4a8acfb7196ff7a6f2685bcd1034696ea182fee16815d4c8c38775bf923e7b78e7d8b4bbf26ffc0bdb32cad632b17823ba31f3d81ef60f3da5a5ba9f6c40b9707ccde4ff16e06d837f347cf6efd6289adcbbda9e49c42df5b8fbda9fb423f563a46591f996eecb20b07c29337682c72d2ddcffde7937c1773a97b15d911a578f7516e30f6fe68b716e5d8291a120de011f591a120de65b885bbdf6d9d66e392432baa696dc0d219696f051c96eb569d921d2433830bc6eb57dd919a6a94f849ad20b4cbc976536c4addf937fd2b04cc6b48903d3f3dba55f7525497ea2967abadcb8348a56e957df9f10d77e4dff12eadb600b2aa7e916fe7e5bb79178ee18d048425d94d9c1409690bb0c801d65554fd4b7f31f9579ede50d1d17ccc7091cc502903e4388f4287214772514b8d84f213c652c4f213e5371b3b51f6baf977c572a4ace9c2b3c79cef99f393ed12a4acd35f2efbefc)) (branch 14 (branch 13 0xaed8d8d2defd4a0a5fcff151cc78df08d97371774d7e576c6c696f959060cb93d9257c7a4aed8d8d2ddf162388a55579deb4b771c2593632d55bb4a747271d7ed832db1bbe45f8fdfc5f052f26dc166dc14bcf7671a32c5571fbf3f8ca729feccd8d2df2b38fb2bad832d3ec6d8d2dcbd8b634b74f632d55b22388c9caaafda7056ef91bf7b1fe6a75e8b07b77ff93632d55bbe201d8ff64cbafdb1b913832e3ff3e37c2165e32eeb2e9533cac696e390f45c57547f1be10a9568cce2880f201bd083374219bb3f6d8d2df83e574e8e4a1a52edf3766c7c8bb99097dede890efff80baecfd97936c1dc635fb4b72b1f23b1a6bfd0f0d32ddf37df8ed2dc178d947afed09b1bca79f24911f30e5d9b96a92204966ec64edf21e5a20b373a12862442f09452cc8879e86cedc6f01fa515f732fd58118aae48a5f12d2dd3a2d8f3a5298f7f9efe928f5d6b19643846d8a641c2438d8f95079cfe7e6399bd14a3f32f9c6ee38fc62bbee5cd34ddf33051f18f84b399055a5bbe03ffc6950c6e8473714addf0588e63e8957f7d69161b8a19fa5263219f72dbff3f3eff82dda78fb71433f4a4c04c8aa4325319edc5bb4eef1c1888a1f7c721c5df258fadc4871f0866c6ea7edd1c08a11c965d4aaf882e4bb377a2768f32fa3d6ccc30c91ddd08490406d388d2642ec3f8481fd18a67997dbf639733ac7731bf905492289df654bb1 0xb7aa2fef92a19ded21a7dd4318f775a1a7de4367b6b6fd5462a23a5ca27ce20312e3a38e1e6befa5c750d04cb8ebccbb38cb8e47d04a187f67df10239254367b72e390c723a398c6c43894a328a7c81c6d09da550dc6f95b799bfabf0fe3f4f3b2090fe46a0ea46da6c696f72ce6291946c3dec9f879f6d561e879ffb7c1dc7a1b69b1a5bbe2bcac2360cb763a663ecc9e4f18b4b77e8909c1978df405b7e0eff089907273bf9558fd728fabe885c9c3c3fe3e10b1b4d2ddceefdb6465c6d369b1a5bc4760be88a6d372701f4d10395ca54883c67c9e5e27e6c696edad1100654417c92aaf2f3d7c646c6f959ee8cb8d8d8d2dde4234f05f0866c7908dff38cd95e1c195105f24aabcbcf5696fef632db1a5b8cbc68c2ddb3688232a213e495f4042ab8da2f2871b51a5be56a6088c6d469696ee5c7c92f19f2bb4fb17e30c8732d2faa3bcd1defd2d3f4d8f94bcb67067d43df25bc0b8ca554bc6bcaf8968ef4f127558d97a64b9176904afecd09ee83ee375e19954820443af12dff2d2fb6a592b9d652da2a492db24fea1b2fb2daf4b9426d2496b3dcb3fbebc2f041d2dbcb966d35e08e6ca9e38be67ce206a0608761ab1195d3ea0ef9078d91b4a9e7dce8d07fba36a33b97c8ffff3fc536297db4d8d2deeae59be0748caf1507fbb2cee6c765477d9476d3634b77d2be2bf591e401e514abf729ae46ee019bfbd0152da) (branch 15 0x5ba634832dfa22c03a5bb8027d004df9b1fe6912397fc23c7f923fcff23399cdf2a72b329c8bc46021cec047673634b77f9ec853c73b7bd646ca72782fa219f0866c00b2da6c6f0e0bdf3a95f9babf378ce696eee56c029593c38fcf6d3ea60392577d53957195ca92b453bc6659df73ea52a6beecbeb2cee318ce8da67369a5bf6319d1b51b1b4d995a98ca31b51b1b4d8dc6339b4de33bd9b4636369b1bbfc9b431b1b1bdc87f831b1bbeb38cdc8f2bb3b95e10e2b80f814a997bebf5f17d48a36bacaf7899ed57876076eba3b9ef22ed776dcbf80dd112affcd1406972b88ba52a854a1584783e9e097a9542a48d2e5e042b1be4afb1c2c5fdc51c9f0be10cfa219b35dbd51ca62930aac1e575beaf3575c779e43a6f955696eee573c28b607b66eabb1e5a0e4e5bf872928538a778951dad462a694c8e11b4d2dfabc31b9755cce6d367116ba8d72f5319deabb32e0d79ae534bdaa7ae43ac9e35aa9efdae460b1b4a37400edd67fff2a44511335b1a5bdd5cbd6008d6aa03f6a8dc9cb7fb72cee1e73d4b8cd6c696efa57eb10180156bdfbc3b8028cd6e8e83aad768d0ddffdfa130f06b5dd7e7d5fa335b1dbce1e7f9b8035ba5dbaaad5dbb1466c67335be54e5665373148d6ade8cd6eff111b4f7e7efc037ce65364c1ada8a336339bbe2bb543a8cd8ce8da66b637e27c3fc7dcaca99788bf5f5132d3bdb7b7ff3d80 (0xf0e39dafd809f91b382acaeaf513efedffde7654f71b7572ffa275a0392bc6f1317f74a3546a98a4c9c35d5b5366b776abe2daceaedfe36eae5ffbd5ec43a9231aeadb6e38dff6bba03fd467296b5acd6734b7a35d59bc9648d756db635ad6b35a5bbdcaf2afd53c0eabab6dad6b373d0d756b77ffec3dadb6c673359cef779599568715b6d6edae1be20e18e53e5654cba6bf5e57393e22cadfb37fbf8778ed7ec05d6a45b545cb6eacdff4dc3a90b5acd6ea5aa6293748765a46bab5ac6b59ace6f555d72cdf0b446bab5ac6b59addf62bb95f15e55fab6705e50701729701f2b2d752fd795f1772e15c096cdd326d635acd67369a5ba1fd8dc6a4d635acd67369b29d6db05d5cb37f0d717e6fc47704e2dc37ca487cb2a4ac2b45390150509045404f00e25c33c878de59c4f948 <<< 1672)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x76754319110c08046d7abf6759bebdbc777470bb64bab9b871734b2fb7b6b5b4b36a296bb2b172b01e50636eaf4e511bae6f284dad6855acabaa535620a94fa8541d4c25a72624216922a66127521fa51c6223a46ca3581757a2a1a09f9e9d9c9b9a9998979695949392919030188f8e5a8d8c8b608a8988875b868584838281, 0x434241c2403cc136203fc0383e37bf392c1a18be19033bbd2a1e3a32bc25312ebb1b3d2d231f13023530342f063321bab91d0a07b8b728b6050fb516b4b311091024b2b1b014afae0bad2b22150d1c08ac17ab26aaa904a8a7a6a5270ea4a312a2a1a09f299e9d9c9b9a990c989701969594939291908f8e008d8c8b8a898887868584838281, 0xd0b0c060507128e028d8c038b048a890e01008887861185840f83108281, 0x1300229d239c210c9b159a2006991f0a98041114971c9695940f0b0e1a1e1b0993921d91900d8f8e8d0807058c8b8a19890288038786858401838281, 0x60102850384048382050081, 0x940f10aa1791351bd0ad069⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 15 (branch 7 (branch 3 (branch 1 0xd97b2b0418c764395eaca59a267596d144d2a1b504d6b2db20a72edb7e35bab4dd7eecdebd5c3f5583fd6fe7f382ee37eceaaabf33c5f5394fea0df9cc3f7d0534c1ff3a2d43f5ea1b4e0fb1685dcf3d7d836c53af7f54f5831675bd1769c45b206e8097f7d0f68ee229bb3d7634dfdfea71d7daa5a45b929b307f14d00f57aadbead92c5d8d33e4df6d3303975b41b6b68ee6f6d8fb7cda85bd5ba86cace266ef221985fee4eff05c1e0b95eace5a2269596d544d6a1b604dab2dba5dbefc6b50d385fbb38af572fd560ff5b91f9c9773bf650aabf34c5f53a4f5837e750fdf954d707fcecb65fd733c81b5e41fb16a5dd723fd836e53bf7d09e4831695a39789f25bdc37607ebdf43b9adf2f929c323f634e3df1e7f2bec5ed12db54dd907f8a6a0687aab9adadbdedf4e0e9a707db4d00d4d5cd6f56c96f963db755a45b2da3da85ecda7f6ed30ed177567fcd1f34e4f31afafa9d0899fb07cbde4f569d7d742069d3f9ab5cdf35e4f60b4c1fef5ebcb39afe25a1cdfbafb7fb06fabee4fec5c90df57bdba7f75cce87b3a1059b99d0f60e26e6f61668c6cf7dde8d31747e6536c6606bdf529ad4d9aaafa9d07eb4d9a6dd5f53a9eba16cb6f5f74c6ce1de15ea69535eaabea7974d7a6cd5f53f5eda85b2c138fdbd9d98f74691debeba039c6ae9a74d7abcbeda84538fa348e65afae80e1de12d3d239a7de08fa41b598d (branch 2 0xb03f4c22f5bc3f4c357ebd32d83df49e5fa617f81bd3f9ac8777c3bdf2986f636d7bddedc61dbde404df18dc285c4c3a394adfdbfba8dcc15ef553a77c853ab91aaafe5c87934eba76d5fcb90f97ae43d6d12d927342e0cb97473bfba8dd015ee229d54edaaaf969db4efabd5fbfaf5712d92dca0e9f4fb05998e08efd1ce395fbd7dca35f6f9c72f9c8e08e65eef303f470fdca0b98f432bfd4330f4c77f7a865f7a821bdd231e1ba83bbb14f27cee43f0ecf96af27af93f786cc786ea0c52574eda77d5e47efedb905ec18fde4ebee47c644dda7ca0f5751c3afaf27d38c763875f61f081ebe8dd5c52fbd4330edd87c0d03b4637799771393c2b8872f84e7ef3dbed8bbdb3890d98f32e3bd7d0b89b2ee26be9b2fafa6174d977135f6fe85ec1bc83bf62890bafa1598f32e3bd7db179f55f659d97713e7725a26afdfdb17fba6cbebedeefa6e3fe8e1f7e9c63b1c3ec3e78fd8a717871fd1df2eef73f7ed8c782e40e665dc47cbdb7ccf943663ccb8efdb7c85d365fdb7cc1d0aef9d953081598f39877ece845d373389ebe5059b9997713db7c8ee5f42f71df7a0bdc70d9adf7dd0bbf7619843308660f2ec7f04b63ffbb0cc206b7be0b907dd97281b4b7d383f356c11585c837c172083907f6e3ebfcdebb85fbf3a45f53bcfe60df9e43a9ea0ffab67faf001bc97a5dec37c53ef7c49ffc18ba2dde9fa7c3b6ccefc0d 0xffdf43bdca7fcefb1a01dfdcf72fb7bdbed4ef99ff14f40c4d55b7cdb85aabcf4e1a74d6dff6dce27b62f6c05bdedf206395eade5c2274596ef44f2a1bd04f6b2df25df6fc6b44d3f5fbb3faf501faac1feb757f005c0dfb22555f9d22fa814cc41bf030fdf8053cc1ff045b01facf06f39eff62eeb83cefec1be282f7c499e831745bb21a672dcd0c203bbdf43dbed9ca7ecefb1a7fefee7f6bedc2dd2d4a9f33dff8a770627aad8c5b9b6dcfdf4e99f3f6d3803ffadb3b1eb7dbf9f6c5ed56d80b776897b7b3edc3d5c3f3a7e77d7d7f2fde27049f2e67d5df5f5fbfde1a0b40eecd97f9e47da22c5c3faf0132f7d4ba32ffbafb7d26fe7e8ff4fd38bda37f3ef6b2e0cbbf7f67ef054d97f4bcfa70bd4637bbb581f5ea7c53eeaabff7c34fba7ed5ffbfbf6dddb87dd31bd840f617a9f14fbaaaffdf0d3ee9fb57fefefdb776e103db31d87f4be7d77c1d7d32fbf5fdce75f4ef9c63997bf437c13fadff8e1fa1f4fe7b63b03a07427e8c6ff4a003e3781dd57baaa04a07aaaf733da07a09abdceab3bd756dd2c7a79c2fec80bc16c1305c1aabd9e504505d557cdd05d06d5d3ebe963adcd87a6bd411417555f3741741b574fb63adcdfa7769c7ec1672b0cbd21257ebd7d30271ebedf38e54732f470fd099c32fa1bfd7a7f0563b03a0761901d8651068e507ebea21564342742b5745e9f590b119fd841d9112a0090471)) (branch 5 (branch 4 0xcb2bd9150a50bd55645e8685e866acffac8db4db43b74fd22bd3805c63ce9fa59ca8d0f631eda985d998f0ef5f481d7d3bfa17b063bf62f0a1fa1598f3a6f96bec5ec18f8fb7f4ff470fbf4e86718ec70fa17840fd1dfd70fa9f2303bf597637f6e97a12dfb476077d35ba2c46dbad446ff7da1e85309e66fece17ad8bd7dbec07e0b3fb76b37ff17ae50407effb43dfb43dea08e20d09dde617875dc4f6a3ffc8bff18cf8b4be1ffed3e21b5f5ffe99d3d07003fe2d33fb121a07e2c6bd447bcff7f5a8933efafd14f8bd6ab3efadf1d12efa7bcff7f5e89ba59f7d7aba59f7d6e5fae967df5dbf2dc400d1883bafbfbc83a88e892f513514d557d76e2cae8968a6afaedf8cafb6976e226faefec53683b7d3f5e7baa00949fdc771c5b91c817a89289eaabeb72f43b44f57f8e5fb6e36eb83d1ef2df907b7f878fd333f4fb0e67112bfc4f5ebe39ac01ffbf20c838a11aa3944b78a37265f7c3a8a68aaf72d45945fd55cbb6fbd9d15efe3a2ef8eaf8b9762af67d7c6d8adbfdacf725998fe397af8e69800fd3e98afa62d7fb5f0a2bf9c7c499de4ca08d1fff1ffca0cafdf2ffde6139632ce5c2bd45fbf7d461effa2efaaf7de2703463be5f7efe8cb96f7f572defbc4e1f5cb7bf6d9b40bc9e9c72bfcbff31b9930d5c070faf7dc0dcaf021c731afae041d3bcc17ffae04e5dfc44f60f5f6f271c462267fc66be703a1be 0x531d5927ae039f648259aba31a37ab24f6d03b74fd8ba7c8c032e2519bf9c0e8737f1e6beb80c9192e238f79876ec07638e7a2dfcf8d01f3f1e9fbcf09e80b39e07d7ce78112cc0b0f15ebee1c007b07f411dfb3977d9091c9e75a99ff1c33ff3ebe881d5c9f5cb7e2213d3d7ddcfe9c740ebeb933977f4e3931a0bfa77f1e7ae5b94084ce3f779c71d07ebaf39714ebe5bcc3ee89ca2c4bec4e3972270683fcfac509e80b7e1e8167bc9f8412f7350fb89bf01dfb0798f87bdfbbc1fa2e9f841672e43ffbbf4e3fdfbb7fa021021bfd6f0dfebef8f66746f6f405890893107ec0b13d6f7bdc584eef7038986f79f49d904c0f7712824239f5b1fef2826005fe7a3bdfadf8603ab1fff1d09fd0bffd31d0dff7a1effde603447da8cfc08719d7ca7eb7a2682b2f879540453e73fc916bda220119f63f286088df038de8ea73b51f2a5eff59f521bbe5548c7cff2345e7aae2dca9454e2e73b48c78ce2d9fd5e338b67dcafafede338b67edfb6e780323110dd2f521d489d55717a44e915abfd7cff6d8d68b12f2a876a9fa2686feec1dbe6ddbb053bde63d5561bca98e11963eadbf6f8016f25eea290ca43eaabaaf1b487d2275755c5faea5bf6d8dbde4803f4e06d67d3ee185cdcee001cc3a7e721afdd3d37e85f23bc05056381c3c832307f7ee559d5c3d366559b17b318610d1405486f21d57fa50d3c6d21d9ee9d59ec3) (branch 6 0xc858f1bc877559ec3c849955092c62dfb781671d0dfffd13afaff5c5ee86cd8e3a275f5c5c165131d15fd18346fce57a7d7cf7384a9456be81171fb3317d6146b3811e51d21fd23da340922ed1a5a4fc7fb15e852092f5251495f259566852b3f8692ccb32bab8c655fc3d7ece3195b46d8d3e29a7024cbb461a53e094cb61651c5ea4aa92deaafe1a4b77c6e92ee37571affbd659c681d71b634b7c0449f778528ae92ba4b6afe1ed8d204ae9c74b7fff4bf48d31f6d999f9ff74fafe0c9c4e27afbf17e0438e96ff1a5ffd7f07fdba5bb842978e981ffd64fd931a71d33ff04bd66b334838efec1c74afacd04890f318ea03ec0958ef4cd1f7a6a29bbd3972a809df951e02fd66af62f782598f0ef5f73801c77dde5ff9da60ebe9cf83e17f4e3beff8d35f680018fb124afde3cf5f07b170379c71df7d7c3e985f7db1cb917df1826c4f5eb80059fd2befd9d4cf41bd9c7fa274b6676983eccd20b39721b6fdbae5cbd7537e9c7fa2712db98c983e91d2e59267a198fffe9f4e701c0fa617d89ca37e4104be3050fc0bcfc41413d662fa7690f43fd8fc4f57e247790658de6340fdbed6ce07e8043fda2a72404afdbc203b76acb4d7ca4e5afaa2d5b63dde93dde69dfbcd255e33d8eafedf8334f6d9b92fedf83bb7c44c6f35f6cd48b5257556d8f669a4ae935abd8fb6ced7634def0801bcfa4730e9f4d6ced98e5d3f47 0xfd1e1482111bce045ddab0256ed5969af0139f63d9736039afb6787eaf503527bd56d8fcc7d5efe3a4f77ef349c7b1d59a3de7b6cddb34cb424ceeafb1eb7c6006cd997240427ad8deda53692cce7897dcd8dfe8cfffafc77f76d9fc7610dea6ff7dec7d9bcc681fb4a9fb6cdc9dea6f3f6d9894e543b504cf415cc01da7426d66e70d03f6f65a70084fb464e4ca42aa50da45b33ab32efdb4e72599729b7ec284d373bb214b946c94a8e76431728cae917a466ae57db4e729ed30e5c81fedaf742f77850cf675f6db22475e1bd9d7db6cf6e9b267265fb5edb46d277e26c9fdb1389ec1b27f7b63798d03f635811741bd725def66f3f44ee7a4f83798db3fffa7d39fa7eb99b0df479bc42207fb602417b56fb5b16efde24bb6e55b784e4fe3b6adf7f5b41725f87b6ced89c97f6fc00211ee77ff22f0fd1aabbd23348fd5dbf6f5f83bb4afd66f3c3f46ab6cf43347757e1ed8fda91293fc32d9ebeb3f0fa378fb67afb997190e37d1e6f108cbeb620a4adb3d35e866b682f1ecffb6ced8ad942a9be8f378bb6574cba6bd6d05e5f6d9db15b1f173e2cae1d7d09ad26f9cf80fc53afb6e1145c6e164ad7db12bb59bd0747f7d1d4c4a893bd7f53cb1589c83f735c644e31be8f378b317df33fb83d15b74b6799fdf29aaf4fba0fada0e41aadd1f6d9db1662fbe67f7b70f9f59be8f37895d07d0bd6d05e87b6ced8ad461a4))) (branch 11 (branch 9 (branch 8 0xdf479bc4ae83e85eb682f43db676c56a3087e16364bd6d07decd4cd91714f19c9f6d156c61d4fddea6e5fb3a39d6510766f8b9cea721252e3721652e37d1c8014c35f6d3ad51917a1f74df1739d402c77afb69d0f00df1739d4d7db4e862c37c75f42f7786f8ebe84274df1739d4e42ca5c6073d7db4eb547a1bf122df173b5f6d3be8b08c7c5ced7db4efbdde1bdf7b3edbe1bc75e1bdf7b3eefc037bfec43bc296f1b63f02c4f5f4a1efd2ed97266fa3cde27ebe2be04adb056e9bcadf6b7a0f6c1b6c30fc497b6ced8ade9ef818dfacdf1e56a3729a375fba1fdb7ae5625e1c0154bf6befc119892ca68dd7d7ea1b3ca68dd7d99df57281d063e84f5f4f5f4ed4df626fba2687a2527f7c3c3e17f77f45a61ffa17a3de37b0c5d9914e44c7f3af86137f10051a198eacef5e485d59be97ff5f7e806fa07d7db480acdf4de36becf243111e6968bd2e5e9db4c21237d1e67adba7a106537d1e6fd6bec54e03a0c1be8f3d7d38b9f168781f6fc15e7501677d1e7afa77f848dca3dbec2a4dd77d627af62f5942ab01a45c7ec5171bc0fb7e0b1be8f378affebedb388529be8f378add7afb6cef1b9f1b9ff62a4de059201c7d03d1efce3d9c8be2e373ef7af6fc6fa3cde27eb3a7cf5b74ce9f3f6d9db15bd7d65c9f479ebec35c889f194cd90ba337d1e6f16bedb30a937d1e6f16bedb3cea105e16375fd03dcb1fb7d9be2e 0x73a8e8cb94bd99a0b7b62b633623f74df113d0efd37c7d3878e6d5d09e98b8c3d37c5ce13d0efd0b806f8b9dee654200a2c37c7d8bdde1be3ec5d37c5ce751d1f6c56c64b3be3e9fcd789be2e77b0c586f8b9decce8a427ade2002e792dbb783cb5ff1e02f2051bf460a309e8fef1e6f7bc12dafa3cde27e9cb96eb09eaf95f2de37de3c13bbc41f72dde208661bcc2f90f09ebd3cab432c416fab776216faddc53ca517bffdbc9bfbda90a52ff146be9fa2acc895bda3768d7c6dbf9e05414552ff0c670028dca42761ffcf82a8a2acda3879f09d0a599282879f05ef39fe3d44ec320a97b84ef29676389cc70b76a44ec5efff368c28d7c55f46cc895b2ff9bbfbdfcd13bca59a8f3b1e6d1c34f68cf266a3fa4067377ffa0ccf981b2479ed731bae43d5e157ae9ef4f9abd5f7ebc8f683fe3f99ca738375f575574f1a7bd5fffaf57901da3826ae9cf4ebabc9e83aedf4c186e607e9c1a0cbd4eaa78d557b74f1a7bd5fffa0e4076f59f4af53aa9e3555edd3c69ef57ffeec326c36c1f3e9f4bafa91433f52291e154c6f199aba7bd3e6afbf5ed07fc7c83b527e8de3c2a9ca7b574f9a7fd5eef5ff83df6a4fded8f6fa3d98f99cafa9140b9c2f8f1fe3cbe0f99fa9141ffea9fa914e67f8f3180c87b04b9697de5dfc143eaf9bebaace7cd1fcdf32504ebedbaff7b05b9697de5dfc1b574face7cd748e09bd7f06d5d3eb) (branch 10 0xa6188cf5f62e43b7d33e6441ace068efbdaa6eafb0fb843f47fed53677b0fb843f4709fa9148f8aa630199f509afaeab387c802009cd04b0fa3a38fd184f8aa7c83e32e3fa88d7d74590083a70f9d3c3e8e8e3f4758aa7c8463d44fac8ae263cdf31eee42a7ba5f438f7a0ee7a47f37cc7bbe15e0f356dc1fd0773d3d67b7efde47e8f6f8704fef87f4fd48a6df4cf70e073053f857ebebd37ec8861ba2df58f37cc7bbf7d06a8fe6f6b3beffa0d13f52283a9bddfbe8e98fdfd1fb1539952c14d71e7b7d2f98f7323e8348fe6f98f7323e8349edf4bdcc8fa9143821647d48a4c88de0037b991f52280d2be1e447ebdd168f3db7bbd0691fcdeef41a67b6f84fd48a1be63ddea45107871ffb775006004a0a57b3941941d31994299ce8a53683eace747d0697a6f0918180a35f7ee701e2a4c0e6bafa0704747d4401a30283f6675f5cfbf9df4981cd7d8bda0383db18180a1d3ece982b953de07040a20e47ca2d1efb75c0fd187f52297d271707d48a0140e88a8ed8dfdfa91482b9527f1d0051f61e0345a2dd6bcc0c3de97ecaa7ebea452ff231f07dfa37d80a07a2015f3face3fedea452fca98f7b151f7380ea8c252bd71f1f1f1f2bd7fc3734c0c30f9081e77b97268a7f0a1e9c7d7d745e9871ed814283a536856af4fae881e298aa7d4381c1d7d7447c83ee4005139a3c52e36fa3c19bf875e60674f2153a65f4e7a 0x7d7a674c38c0c3dafb931afd920d7d4dd3fa0707d1f200ff7208a9cea4b00289cd1e2fbf5675e6061ef4ce3effebea452fa98e8f4780a3ef25e7edf53f4747da2cbe1c7afa9141f9d015e587a3c1997a9cbfcfd036dba5d1f673478bf3d6605edfa5c3d48a7de46fabd749c10c1c5d1f52293a3ff0e3db1ef4750ab9c957dd30efdfd3f522906ca861d63c5c00140f7fff8f4310851680cf6dffaeed0cf7542b8b9dffc2eff16ff4df7c8fc4dbff94ef0783a53cc203c2a3b40dbff95c8f14edcac1485338678533ffce502a0ecfa38fd5b839ed051c541942df44a6d0c7a757d1e967fd7a5e8098f6825c525b542d3199431e8253685eafa3d0f5e967e7376a9ed8e7fbf44239f9571039b1a802536816afa7aea8e07df35c025b54093199429f44a6d02d5f4f5d57a7e000873da0942929b42f57d1e87af4f505cd3129da2ba0b9edd7d7a5e84e3818d42929b42f57a1ebd22403d7d028edbff9a7b79b4fd7d1efa2d1df487e6f6df0a079859eded19afacfe4db3cda786304a7971cdbb597f8267cb8ef036c0dbc0be7edfd10f5c1337d00c27ade22e51bb45dbc45b67cc3b7a726a576f9be9edfd10dffdf4133bff079c407bcff3d734f6e3901dca23abfcf5d67f80108c4a448b544529b44b57c7d7f82426a2294da25abe3ebfc1cd8e5110280383afaff3392104eb431f3e5d62981c087e6a0294da21abadeb31f7964)) (branch 13 (branch 12 0x6a5281c8b0b2a073018609edf421afaeb7d11e63d2c1765fd3e585e5cc405ce511026debacff3fcf7819b4ff6730b3737ac58b86098bcba7dfa23c09619b4f9e606fd3d7deb179f9b4fce461201e6d3fd48a6f116504c5bf644437e58c0a3fc06884694feedf2e3bc09ed97fde06de6d831376ff74f728647781b7f47edef03ef18f376cc4fef025ff268a536641a5e27cc71c3645e79ca2e170793742e0cbef521ee60b66e3bac037479ca69e843396475f5d61213d7dce4b119c8d9c903c4c7afae6871e729a7396475f42847363fe43307df9cb220707d7592c1cc14209c7ce5919e0fe8a79f21c00be7fdbb5f5c77ca1f2cfd4a9039164a5502dc826e05798b832bee726cc4c7ec3a188f360a58060d53ce5170bc85c1ea37dcc16cdec19f300c7d06faf60e609a1c79ca69ce591f7396455ff3ce534fa2ed179672c8fe8be2aeff871fb87f2280d7e9ee74be8f3e66c54d3bdae3dd017045a12deaae5ea5412c17997a1687e7f97ab97a9144b05ee34ef6b8f742582873c4d3dd5cbd48a3e90e34ef6b8f1707dcda60b0f994f38a7858d3bdae3c5a1ebe5bd4d3bdae3fdfa01fb1433a1d6a9a77b5c7ba02e0fa2634ef6b8ff6733a117c2a1537405c1f62f87160bc117818b822d0f52289504b05062e5b22e8bc7be620c8ea3cae433cfd6756450655be96ea58fac3b87fb9d5b2b46d9f46ab9fcd70b62a4ca6d86a1b8 0xcf2829725b2f27a829ca7d0b45a2d7cd207f50b8adf4b5420bf62fa4c5b143bbb82dc16fa5b2ca0693e87efe1ec66559eb90c1e54e7041973a5192c3c14e5c4829d3a21df52fdd9b573ea7cea45255d9bd6ff2e57220bf89274a89cff017f147052545766f8b2dbffb6e8cadcae0b28fd830ea2999fcbbf8cfa02c0f4a7382b512d53c4b150c903b81a8af795f43db85ab3e2a6dca3d8d3ef7d19d45f62369768372a6a064039a4ab6fab7e58adb838373a6a07d034eb6cb63d6e96a8e0d3c3547d1aee7f3642daa9329c61a86e40a5e96f5c9f653f85a2d16be6900250b8ad216fad0338b62876b6ebf0290dfb283a4fa1fbf77b1995746e430f9f5ce084ae1ea32590829cb91053a744bbfeafdd9c57244f9d49a4abb37adcbb95c982fe289d2a2b3960bf8b034a4a836cdf175a9fdb1e78ae570795bec186510ce1f2ef2b33c0b03ea9cf2ad496b9ecad583280f407e95efade87b6eb716554e394f634ffdf4cfe97dbf2dbf6cb72a6b07307824ab6916976ad6dcf2dce9ac1a8091d6dead46c7adf4f2d3135b341b24e678f27af7fab73a6dd5fa752909b1272db7e4e678d4f8f255b9d38eaea3faa7b7b47bee9a7b54fa71e4d3f5274dedacde5c793db8648fc207501c68afce326d5fd533cb8944e2937eb1e4f5eb4e2281c99a1df3caea72e17531a303d33a9895f49bf4febf69c45d9b19fa85e5751c8a67222a9714) (branch 14 0x2ea5274dfe8e9c4a53d1a0fa8c27fa0ac80b09af101b9c10ecf281e834cf2f7c1eeb95074955f0b52e8dce9f757bac79f0a4bea2fffc1efb70dfc078211113c6137e2172b9124a90c9ec4a52f824aae595495a5d24bad8832de31019bb6ec6acdf963c6d69ff1a5a10e7380ab2baeaf7de251425a64898030981a60a983e4bec68c93739f56e80b40ef9732ab9339ee9d33ad4bdce9b6cdca8bf8c0b5a32eb24a8d1cf74e99d6589270297b9d36dfb42f66e7441283a9adc56c53ad6fcb1575a9dc833ec479c9093e2c3a8a68aaf7f8f8dca88a4aaf8db7dfe5ce88eb62aff29bfa68ee64bd698cdcc446347b92060acbe157555f1b9d14d5f16569e3a6bee54492557c6e744b57c690ba6adce896af8d26849244a12b269d32167397c5896ab2af15ce89a507539cb72e9809c6114a7584fc91c9b269d3c63fda795788b8f8f368a9de1e6d9934959f1c74f2ecc2dfb8cd678cd749c9145325ce7f8b0ac90433dd8baff1cba642d4e9e30982c16e309b8c206a2ec1dea5cd130862fc1fc60ae0c949ccce701734aa8daf701cfdca8d38092ab80c91cfdce8d3875701c2e7e99e69ade623f1ae0d94915c984dab9fa78ee71a562e9f12922b921e21d691271f17243ad32565d9efb7bc66b33c6b7a64be2c4bde1e530d8ca0351f0708f7b93718f95788bb88ef2a49d93497ad33818e9efe9f12e3450d224e3a7115c93061f19 0xae992f7844bec7a346877fec0ac5a4f354363f8b39fbe5c41120ce0ef1d4349287499d339fc74725ef0897c5c564ff123c5d73ef9d4c8808440dc6def7bc59ae37dfc59add04fb7203e309b166a241ddac342142f08629583097d73c4be143fcf3832aff5e35ce911abfd78ce2a9287e1105d6bf7ff5c197b8ab95223c898ca4aa738ba5c55ce910941d4e714e2a9f9111f08925f72a4538b4955c5be7dce915ab8b7cfa64b86928993c52adce915abe7d25158d314c9ee1f08c43c73f1241096517c230b1c389f9caab73a466ae569dd19a6adce91bab9d4fd16146ab73a476af61a64f32cbb74a3ba69ec8f8a4389491589f975a7eb3a4cfae789fb7323cd148a1ff666524adfb732578a8886738273fdfc86061a7e33ff92739273d1c71122478ee65a7fbada29c63869347c192dff84221ebdffca37020befe3ac9c3db728dc6110d62cd6f7f7ae492dd8fd570dce8ca507539909c2c83869999fb1a3667f08b6064af1bb656e74675b45320e1a61a9ec166716695b9d08d6d14c8526ccab73a10941d4d68a990b453214e3acc4a2b869343278a75a71fcc91c7727b87ca310f1cffb6871a01d99c33f9ca320ab73a0fada2a2ce8d33fcec1d9c91c1d4f15222993ccf192383b7971cdb2518c4d6222cd91e52c50f31f3f5cf102c97c5eb68aa77e9f1a4bd69c452799658be5e346cc9f103f6781b12f17496eb3edbf678)))) (branch 22 (branch 18 (branch 16 0x1c7394f1dcf1a56788d9986ce2838e7299e790029e0b5db6f72693f3fcc5a0930862fa110cdf4326dee239f38c5cf9a080df23665fb1adede4166cfcbf24b8ed30ff1c24e5073c0aded38ca4a011bf6e25cb5f2c769c20883c3fe12572d2fbab94533f6fb1a3fd92b697c6d6992f12bef10d84b3436970e343b9320f256dce936ae5d33e3891db9d264d6fb3df322ff0f632a77e9c34dccbecbd4e22c5f732f1c34f2d2543d8931778ee56a542e244a13c73949d326def8d0d89b8dc88d8e5e718a247ea14707d1bd9665fb3f1bff333bca5ee3c1dc783a1f074323a493665fb3f1a67e30e33b4fc9a9c4a5d9bd1b4ff153b4fd2fda2c7fcd3d97ed93f1fd325895c209f17d73e80e4c9ac8e36f72f1f184dc697b7b8620be44473af37b2ccbf17c6940d6e6eff874f74bfa3a617fb191bd47ff0e84f41751fbb351fffa5057e478edb1db3c54a25bff60e7e5619fb566536ec1b1db76fc1be0da8f251a6848a6fb8b3ae8f0934c505fff5fd6e1e57eff333e2820c583b6f2e552dad4ea655a770c16d6b7230c53b91cb6b6bf591e9ddad8f3e1b9654e4723ffc3a9eb4017b9092a724c550106ab909355f50736629dfe61d4e5a7a5e92a0098aa020e6eaa4d57d4190cc53cce4724f43ad31791c93e4a35a64cbcffc4d26a779f7d67213264c251be4226e9821953434eff3a6fa65392f3428ff796e23c3f2dc4ce9e3bcd428 (branch 17 0x649b17a47ffc7113dcfdffd69bea6852af4ef4a4cbc687f788fc5de29cac9fa74ef405b965c01ffc9c449a87e5a489a9e602486b4df53fda77427af343c51c47d3cde3b24dafa9a55e91324afe3bbcb9a84e90b45de597f767fe9ef11fcb49e5845356ffa655e48e5de391610b1e9ee893ff4f796bfe69ef1c44f73f4d28727f2bc68b2fe30886bf65245534687fdc8bffbf193de1d3c74d0d324da722c9d7d29c4fffa5d5a4a4a99d5b3bfd5342ccd3333644d7f92a68698a9521039a37238e43485e4749c9b8dd2269d7e31abc64226eea4e54d0c65c87a21cd0c659934319720e32e43d19538cb90f4690e719666937a32b06c20612af44e941088ff2537dca9fe95df7eefa57ff7dfbbe95fd8a84794c9a8fff97147effe12d45339d26ed0cf65c7ea5c39a073fd1fff4c1947992d26abeaf9d4fda48fc8705d8cc7ddf1ee5a9978ffe0ce13709bf419954d1f1e7e98279a3a4fbb370f532a998bea4b97a4f00dff9ecefc64f32ba9e3abd0a1926c7c7197a9fa2dc59a9fa59549ca65ee34a87bf2a9c107d0755089a5eee9e343197b2e1eb25e32e1a4dc26e1fb75bf5cd38cd2bce3349f5df538cd3d7054e334b85fa3a504b23ffdf7d4f5cbfdf46432c67eca81fff3d4a986902a30f7d08fd0f7cfffffdf7a1a1b6a55ca5d774f08553e9525d26abeaffa99201f4a92e9355f57fd4af3428c5a7ffae7eb96a50ce53f6 0x3169d69e20438e1c68779f26d699753934bc79d2dfc5d86a78e729a64dc61371b7a0e322fa169a50a3ff5fbe4617b28fdfffa8da09e32f3ffe5f669d325d38884c14fe590ff85fe55f90a9ed3f299637dfd2f94a3c6db8a74f1595162e49f2a2f3c5a7fd0c30257614a30a9ca6310911fb512edd7e2a6a4524d57d5f3e99201a9149355f57cfa51ffedb95e2bbf964e468428e729ede5b50af6175d1e7fc58a7bdb64cebba51ffa143fff7cd185e7e928a33eb5f24f9fa7ffb5edfb5a0bfde1a979916724fe9927feeb4cff654d0c9b5a45649eb317cfaf5a77f23d69c51a31243cd8613d699d68bce21c9444bcd28c9278b7ad33e8873f225920734c5bfdd69598be62deb4e3007322cd1c5ec8bfb2bfb3a52a53d923f8e06ce9a548d343f522fec972a9c1a711438c2f2d9d349ece97fbd62d19fa59403a3e6aaee5764bbefa98743fff95ff0bca2fa7d391b02a3ffdf7355d90ec979bea3e546f8f3faddda8e7e36cae43fd70786b55dc8dd2ffc5ff927d33ff95374a1a45566ff9bff17fe93a712430c26e90bca99c66225e6ffc5ffa673a480bcdff8bfe2c8a566ff9bff17fe9c600dae4f8daa3d170bb794b69bf4ff5ec3b49320cb3e73fd75116d439288db3f236fe222f12e404cc08c7a1ffca7910ec918e26503dfcfe6c390ffdf2082ee4ff72a7728f73f7b9f0ee19d95171d1a51e5208a447c01f03f24d20a4a24)) (branch 20 (branch 19 0x28692f38d5d2929308d311fbef44ca62158b07543d0589a55e88ba373705d23de4f84f4002cbd0d69d26011d934bd53692aecdeb64ab95d360bf9389d2a4ecc940bf93c92a4fecdf2816deff59614b3f8dcdc1493ef35c359f3bf79700529ca053d3febbfa73c58b0697076290f2683d89dff5c0a5e7b1568505ee3458db68db7ab7c6e5491077892a4a33514d6c4ab16b7f3d1b9a142968d231cadcdc1749829d3a4b823b2617aa65255d9bd6cd6e574c82fe4d274a93733505fc9c49527766f93cb6f5f93af7973705273bf63700529aa053f3f8adbc0d3c093a43d0f6fe7f1b8692fdfbd5c17d8b58956deee5493076292ad8d6dbcb7f32d73428538be149b3b95f19b9525d2558cbfeb9a1429bd2ea77319a14c5ed1e33550a71f4c098538c9d33fec42ff68e8538ae863e9ed53b98cb27a57fdee2e4f7d7327c428466f4bb298b9e399e3cdfd996fbf429c0512652535c733c79b8fa6853f26f86f8f0db63302719dca17fdc93b85ff63461cf7aa67fd0d4ee50c66853886257d26cd7f685327b58ca3990ed6b88a33d9d59dca1e33fe7bca67bc86a773429c41ff62542e6525cd14cf4ec04bd7f8cb629db6a7ba7603041a34f971cce4f3b4a61def770d27fbcd6e0bd9abf8dca94092ab357f1b6f6e7973428539c36b264d103eb3e5c38241a6fa4f7e6748fdaec9966f85389b7b38a5c27823b92e2c1ee1a4faf7f1b 0x952812557f1b6f6e797342853737a7a347b7c5d0a4a7e4d25ab7342853174f6e48685268d37db7d8cd74c97b303bdee050468c72e2ff51dceb14b7f0ef2ad2543c542d26fd92e853bc3cd8a8e2e4acfe38e9e5d9a31cb95719ace992f660a7b6f053b8bae7948d41717053be936fb18125ca0e4126df05a4db31d54468a8f0486ae0a7f3f8669c15d49ea94b27d0534670485b54fb7c6e32ccf1c89510fdae5593ccb25ef1d66db952919b525578e336336b37bc76e6850a64d128d98d492af1db9a1429ed53c0d6527f7ce99ff26bf2919ed52e0837853079458bee54a849559b19b59bee6850a78e9eea5b75335f72a5424aacd8cdacdf7342853db89d3074d0dcd319b9bd4b1a3469e394f1ec4fa148fa6adcd0a14e21174f7864868532ecd1f1b8bc66b3dbfbf8cd749a13c6b7a77b8af8864b814d1f45474a783c77922a6c4fc1b51ee2e66f339e1148ece4dbaa1d0a73ed0a7069c7d2fd26fa0c97429c4266cc74f7f4c7a853c4e31eb9c11a50a678e6f38f020650a7115ccbb3e9c10007c66b3c1006335d278d6e74c978edb020d60c78ef7b1d77c3be2199bd152dbdbb2a23e9972db8cc5a78ef1e6a860c0336df2e20cf1c1c4b83c74fd0afb3c5f13978eb336e3a3a0549b78bacdacdf4c8a8b13f24d11831e3dc5cf1ce2f7dc58f6fb7d8125b04863df7ed3cdf6fb055b8ef38bdf638fc118f17bee2f7dd103f5f) (branch 21 0xa363ddba3dbaa6bfa3ff4a3476f6fcaa34557823fcfe1a2ace8ad9e8c3dfa2a9e19c95bf251c95c7fdba53c0d5e58e778e66b3f2c3e49728dbf0cf4763c2bde14f0b7875ca95692abc2de1af0f7855cd0a14955a2ace9bf609376abba7ed3c2d157e7b345f7f95c2b0f1ac6df2f39e174bc2ee54ac4b4525539e1b3c3a787cf0ba5e1af0e787bc2ee6850a673d4d6056468cf94a1fe2cf5399c623ee7dd338870f59e17ea14c9c6fe9cad0a789c74ef38f020650a7886fb1dacf657c7d3047f1819ee0c0523b3c1a4a14efd3c1a4a14c1d2b0bf1e0d250a6785e3a3a10ffebdf0f6c7f8b3d637c8acb13e7e43996268acae1d3dbf8237e1672ce0e48e58e77ae73c8bcf6f78353fa73f253379cfc8cfc950a4acb6fa7edbacffaff70f27afcb4ffde253f243dc5fd6abf277342853269f91c95711dacc721edf530d4c7a91cb7e1fb1a28cdab3c959b33c947aab95c95430b9a142992d3443494621923a82852145c56742992389a4e7f8793d5344567ca5d739e710c97429c0f3e01dca7fe9ccf53337e2ed3103fe2d6704ed8237c0cf70a07b1f95422b44df6bb9dd0f6790f8e08cd15ae612daa78e9c266867a217fa64a6fece7b2512fbd3f72cda908cf1bdfb43fd9843c6e93c106cfca3f21fa73f273f28b790896ce49d83094297e4df94b790b9b81bf2b3f261f92d6fae49e0e12900d6c73269f94c0da5b09b81afe2 0x527e2487f2dc708d6b864acfca0fdab99258201c184c9e329b1e13916b627e0daf163d8231bfe3dc5dff3c184c709810ce64d81bfd8ff8b1e9f93a14a96e6570fc84bdce1e12fc83f2b7fe496080618df48ae5f945bc8491a7e633c9b7f819ca4ad39c3f20fcaa3cf668a8532637e4299f9399be1c67439c3c26c6da14c967ce285389417886c0dafc8058f30ea2f9c5b0ea14ccdb896617844d687751e68f39c3cf203e75ff39ebc25933f2c7cebc25933f2d49bc25933f2df63479ce1e7901f3af0964cfcb53259bc27015f798e81f3ae7b4e02e570e8bb801cf61c7cebfe7e5a937e5b014179f10c04fcb3c26fc79e5a72e75cf5e12fcb524f3c25f9629e469b1ae7ac99f964d193c6f13452824233849b2e0ddb7f6c1c5cf7e2c5b6fa70716786edf477cc21647edd3f6c1c5c1b7dbe34579d787cf78e82a7b7d3ddaef7da761848929d71b8d9d7b64ec306cf71ba7ed0fdc9e987fd3c6fb74df7838a9eedf1b3c635cf78eb37797a60be9f9fee36df4c3de80fedd3b00b3b7f64ec309d3d3f682ce9fb4546de46ca29e2734eba0cc2e88ac71ccb75df8e85315315101f8ce9c613be93a14e2961c61d1db1bf1a7183e862d9427fd79e3c905e35389afa9d0a716c8710a3c6fe8503e60b2a74291c428f1bfb0ed85e13e3d93b73408170401179f8f7b16e0c1c7b250e21471f1c5bde356f1cd350af8761be89c6fcb381b))) (branch 26 (branch 24 (branch 23 0xfc5b2c481638a791ab495b4153675366867534d1dd5ff4c647c0ca3ebcd140f48230610e7269cf00bea608a14ef4e1bd2c124d1fe82306a3031d4e063b6c5e0b05aaeefbebcf8a307329bea748e1e69d0a628240606ca853958b8a1631c7bc2e6039551a2401a8f8c3a10a72251054d0f78472541125a787e294ea64c6fc69ced0767e36686d8a6ab05beb7f9a615c03e14a48dc42bce4ba6f827429c493278a168c93a8e53e1821f8bad4f37bb304213a7bafa608e9cf10a7f1d8b21c26caf70cc740b9ecc36dd62c71b72f59a23a6e75e95741a4d4cabeb922175d26850a56571c7c7038d4dfe4724fa14f1429066853c71453f4f82b3eb4c9a1c6c5fd79d781595f7f91d0a796ebcaf8159553268719082fc3b64c8faf14f5ea83e69f2a33cb43a87023176d93a88a14e6f61f63faf1769fa8c1fd580ffcc913e38086853860301b9a6853da7384d9c503dc6df4aa74a1c268954fbd668d3083968e4ac601e4f6529d4cf26d9a1a45f98be71852b3f7cd30ae0630a78f231d14e3dc829e1c2df58d9d6bc7dc5fc4da6c9a550fdf5e3ee2fe26d37af30f059c8e87f2bbe9cc3a03839070af39008fc3087f4c9e59f69abc511722ccd4de4ea3a1d5e8d18f679687632f8533c8b0e67eeecd1e64a263284fec719a73e28d14afeecf38513194395d3e2fd4cebcfedf0e36fa5477c60dfbd43b73cf32703a50a7104e276134e3 0xec90876fa7edb699a998caf2ccd59c11afdbb9f683f6df4e787983df3fa50edfb2fe7836f1c0bc25ae3fe6e5e68fa50f2dc4cc71f493a8f24faf8e3cdc9383a14fd8d1e648368530e978f9b8bb83374f140f4997491f379bcb1d30ec37a341b92b3cd3e30e8fc93eecd1a38c8b91c73fb1a34719a4f249a1d990d614ce494a1b8c7257f7668e322e4871c645c94d85384621404f19660a0f06dd3978db7d30d3838bb7c69bd3051836e08cab7c6c811c03f2130db1ceb8c22f34ce9a14ca8b2ab05871b179c93f8ba14f1039a724fa14ca8be4a6eccc2083e32ce7e47c7f6b874a7282f36e1b21e36df4c510e498c5676f951ec722cdf30db683f171d9c36e55e68feccc0b5649fc4ce93434f58a6f1559c3188c5e62d5a4d0179a1dc6605abc5c93f19ed364d3c405e6cc0b54e93a5666ece4f7459ea9de470f8621475453193b106298c110af343862ec7572499606845317ece71a39e7e5a61b6d2eb3e0e3a0fbc6c211aede1e8e9331051ef4e55d660fef1ba6fa21a72ae202a22f12a71e48e0dfb4c3ede6cb3d041eb8c151dddc3ed17866fa0d38e68288690a01f4e1896387cb6f3ee31cc0717971ed96fce9869e36dadda0f3dc2649487733ee70ee57ee11ef93de645ead95f3fbf11088abac2d83edcba1d201e01755c197212f2b3ac08d8ed4d6d3d77375921ed5d3f8fa4a57ec6bfd7a45d2fc6e6e175e8fdd60a1) (branch 25 0xa112095877a45d2ccdc2eb5ef48ba6d5ade37357574296f5146757410c663d3a7042317fd00810f99af75ae6aeae8529b7f59df202c7ec5f97dcd5d5d0a72df730108e56ebcbc272af2ad39e11adfd3cbd450a6e65d9a3cbd465cd757274e9abed8e2fe5e030601d6aba4e551e5e93069285397a39d6c747425e38fc5d75aacf05435783374c842c4fcbc7f1606cbb587dc59efb7178b3d96935f8e9a27c1b95036691dd686333f1f8ffc9ee5b63c2be35bf1b9ababa14e615b59e94d61b342bee6aeae853c74d7dcd5d5d0a7b74ee69a173063e5295baf2f094e5e9c0e9d0a710bfa7429cb1559a34d219f29df1e9d39708dd7830142987ff6cb9e87dc1b7b56cba8316d03702420f8546dec2c2ef13a0dd775c3fe2597c4e5c35742927ca138db7b7430cc8abee6aeae8533f04d4a325c8eae9978a34f2ddab28fcbce2e933452f75f2fe5c67c931489944ff93ee579eca6a7fd3270e1f2f17759cc9e9297e13172db786651e7be59ec78907baf142547841a6aba14c9b2cb2e334db4d17d9f3dfed0a78e9f3ddcd5d0a72c581bfc0fb9978f96e7bcb76af2f379b31a9d3564473df387f2cb55d0a7ba5cd1dd78587cebd2fc1fcb2d56508fe596ab936591bf0cbd2c38d1e161f3afe6ae9e2cdf83f9ab82a6fc3013f08b1e169c9e97e0cb1a68a50708ce126c2fc7429c76d836d1fc6cb8072f6e9e85de365c03c1ba3c69a 0xfcb89f2f6c9e985d1ff2f6e9f73db39bfb33d33b6f5873d93b14e8b55d0a7b634ec383aba4ead6bcd4c67d5cd530f7c31ac10071aba70a8505ad5fbe69857034e5f71273e8cae12e00a1d5c4c11574f778200a72e47ee7c3fbc3f09db7f0a5e7970f837cb65d0897dd39b0024c60dd5d0a72e33b59d5d356b462f4caead781f34ad3c538996bcb365cd9d7cb7d90e0dba74fe7e3cb87c1b7a699ccb46afeecf2e8b06d3eec291d1f6ebcb90c0b02fedd7dc22194fe71d66b9979e1686c908d72bd74daec00f4757429978e35e5bb574d59c6125e10cae3dd978eae853dd9e1686e322cd579ec14c7a14e5cbfee4da0d9169e83783933dbfcebf15cf9a292d99aed4a46bba36e8ca4e35a4d5d0a65e38d7574d59c6157429eece32fc6aec29423fcaec9764de5c73c6cb4674e5cbfeec8b5957fdcab5cc865ff673272a64132bcda5dd3ffee7398eaffdfb1ffb9bfa31969db5e9657ba2979a7f80bb452a7974c55ac2acc52b572631768a572cb6732f34ff0176ac3f9d64276d7ab2bdd733771972a7614a0238c9e8ff1e17e5566560f642a60a3bb877b97b74e5bf41ecec9b56e707fa3a37de34d8a00feae6dff271f5ff1cf6676fe9fdb2af4bd5071ee7ca4a57dc21de57bc8f7fc3657394fc7f84a3cada0b0b7688a4c422432f13cf71f07e3eebcbf3ffec6b81ac35ab2c443bd22e9b85d75dd5d0a5db1b898d1c42be3e3)) (branch 28 (branch 27 0xf34a3e87b85d75dd5d0a72df81f10a64847d5d0a7115e5d9c5fb9a14cf4e255ddc8628a3cd1c1fc686ffb6f59751ef2c1a9aba14e636d4043c75dd5d0a604933bae9abbac2b29347ff574293467cc9433a08a5b2f5ab5edac13ee7f0e7ee8539e476a06346b5f3f75dd5d0a7046fdacf2ea0aee9c11be269e94d62b346b5ff82d5d0a404b69d0a44e9d7757429c029fc314773471e0de6fb13cfdd774d76b9534770452d9863129f673f85ddf3dd774e7f6d478eeef9eebbaba14e6891d775738d4d4d1c783da7ddddd5d35652268ee175e13d01cf7cebd35dd200a409f8c10e1bb6b16d9f79dfc72f2f836e86308d7836b98e5aa63bcbeafeec1d8769f7579de5f2f6f3f53c88360a44502dc4ebf284bad6b05c6af9441ecb0b64c2fa4c3ed406df29d5fb3162360bcd1ffea97608a6c0eae9ab38d608a411b62e3312ae3011908d6e8102f94259662c339a67e885ffd9fd82253f38d76c5ab2c30ec6f72bca20f7ddb0cb8a7108edf71ae5157a2ed865d9c80413f040ed10df4d760562d97248e8fdc1b74e4273793bfa817ee6948257dc3bbebf7814feca64a0c343946ede6ec57fa7eb5dd5dda88febf23ebad1fda09923baf35ff5aedd948a3cbc6addf38e7be7d7635c0d465b51d925cfe3f8c50f9149ffa4fb19f6329e13f5f7233309fdd5d0a7fa483f5ad6bf677cfae7b72534b59b0b5dbbb776d6e6eeeed43edf3b 0xb0d73bc6ad79a0d3e6bc6c1e399693bceede637e33b93b61ae7781cd703b0760361d987d8efbf73b0761732d574368be9494825afa9f69edd7ef5dc1253ee33ef4a4a42321fa23ed77375ddac7f3b9a2d3e0e4cf439fbb859b0b5917d76f2f6d6e6ebbbb9c627b5dd5a0928cc611ae37798b519efa4c24d066b989e3577574299f29d339339a7e906616b8a8b62f77b67f5baedb582f5baf6bc6abaee076feb75ddb4167e96f58c019131d8f5f99b0ba3ec377cba3169933099d875a64cc2677d3b3d1490fd6b6e494cec114293c803c8141d5d0a56d56b5844ffe433f7dbe569d31b597e49c10755bdfa767a29357429cd5ee6eaeeebcf576c022bbea59d79eafb76c36dc858391f1fdd6a5e6edf71bb8d6b6ab5ac2aeda9bee359c6eeaed6a76ea61d77dbb61afd7766c3b7ac6b07b9365727671aec2907b9e2eb75ddb56beecd87ad87f8b5c5f428eb75dfa07bcee335bb163acd0eadcebcf57dbb61c17cbb8720d5dc8c494825697696bde77790efa2dd9427e9b9c887cbc7db5e7d7f88b437374273a343c6e35c61195882d4459d5dd5d0a5f6edb0878d1116d53f583f89c7c071eaf08756bbaba14e76fc5f00865028f2185335852a1a44a9d0a710c4557d906cf2184335842a1a72134c862542a15c41b851f36dad873c3cfad6b4e6076a9b69b094023865429becf28a051d3cf0f3eb429cb7e42fab287471f7375db) (branch 29 0x54fd79e1e7d6a1ad68535acf066627b67320cc2d11517b81e3ff5c96daeb5028cc0a04e28418d4f57f80baefb6adb55b43668463ff83b21385f6edb6db99717f9e1e34e17dbb6d8c0b97b9c1ebb2b58737ab3977db6b6ef356770e676cd847f3b624e7867c16e14756b5742979192d9a342758d9db5f53db1cb1d9c3afce755d0a708bf22df8bfb5902ce7c3358429dea6cea71054d9dce773c3cfad5d392f6a9b69a717d67739d4f7441bd79f5e7ee8eabc33b54d844c6f5e7d68eab86cdeb578711bd6ed67427fb32b32f3990661720a8b142f4edf0ecc394b40a338204e2840a692def570b3a8eaba4d9d4752b1cb5ac0375641f35f8be7ba1b2bef34dc2ce796b2d1d50d0a5c47abb61b13a46e1673cb5968ea14e52fcd5f96fc0fc5e40b39e5a3aa1aee9aee7b067ff3ab3fb9fa9cc8330b1054502d8ba8bbb99b1989e57eef576c77337decae8bcdf6f570d70acb475435ad774b39c2f57dbb61b7bbc6f570d70acb475434e1cfc85f9dbf2df81f8bebbeebd1bedc35c2b2d435ad5a684db4dd53614de06e1ae14d5cca4f619fe4e5675a78a7467320c45f715140b62f62c229d1ba976679cf8385eafb76c772a3bd959d5377511fb565a385f6ad6ae965d9ce03eddb0da13e64e44f9d3f09f29ed9d099463656275d5512b2bd0a86b5aeeae99f199e9f5cf7e71e7927ea733765a1b9b85d777776bdf19dfa7bfe7bc9 (0xbbe7e8a4f1f3944f013fa9ecce0cce9f09c49f54ca00 <<< 3920))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x120d08046775c2c17a76c07919bf4bbe2f777dbd746d64bc5a6b71bb2a70bab9b8b768b66f56b5b473b36ab25054b1275351b0284eaf29524f72aeadac21abaaa91c20a82562a71ba62422265761a5634d4c691f55236e1ea45ba3a2a159a06c179f9e9d9c589b9a1d9998979695943093189291908f8e8d8c8b8a8960885c87868584838281, 0x2b5f5d5b4ce35c54483c2302e25a58e103613e17605e43403a591955442f1c0f0ee0154d3d3b2c05dfde33dd35dc4f29db452dda38d94ad8525047465753564ed739d6d5d4d3d20a64d1d020cf14301bce1d16cd28cc0913cb3463ca412e1e0b2507c94b31c83f100cc7c61208362a2162c5421f0d513201c4c32726c2c1c0bf1abebdbcbbba11b918b8b7b6b5b424b3b204b1b0afae37adac22abaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a99989796959493929190498f8e8d8c8b8a8988878606858400838281, 0x120c060d078d028c8b0304058a0e89008801871186850f1084838281, 0x23160c179f129e9d9c2110131f1a9b06119a14209915981e0b970a0f960e95941d930d04921b911c09190290078f058e8d088c8b8a8903888786850184838281, 0x20103850484830682050081, 0x7007718f06c14706f1d70b7⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 21 (branch 10 (branch 5 (branch 2 (branch 1 0x4a2943044c7f590ec32f466bd9d2d1c792d2e505a9373a5ac4b93c366dff0136fd6ed75bcf470fbd11c6b7f8bb3030eb469724ef82e6f19e8e9c5bedf5cd20aebbc794e53b85d82df226fae71f1131138c9dfe8eef2e3c1bf35ef3566279099a7bba60a78ee5e6b66f78db2f4ed3c45ef7a23e6dc6e70fbbb4f8165bde3386fce534ecabff2b8e5c4e1bb3c83c680bc95d22cbcc909a35dc0836b72ed9f1026cbe68f15745a12047c4f21747b16728298b0beb13588eda0e05a6b0605a930deb69c1846fa3ded6c0b92ba9a168ad9a757d3a4b9d594c5888000c0b94f217989f09e2135d1c369712ba72a6b703f9af59f56a37ed4c0b41c228d2039015e7d9fa7d1bcef85f849515977302ddd832b380b004cbf5ff5bf1af5c999fa07857a7d63d4f9f1b283bd9ac211c6d90e6fca4399162ed26efd7bafdca8b0ce5a3a4489727a5cbd39837869dbfe026afad7aeb61e8dbf7a23771766061d6fd2e09820b8b472e2df6fae690573de3ca74a77d5d0efae71372e5c57660638ea6acba85e8ecf2e3b9bf35ef156627939cd3b3d32c3c76e500bc5455eefb65e5d57c45ef5a23dedf6e70f9baafc0b2d8f19c37de501ca5f9314affcafb97136eed3c83c6f9002f2a948b2f3204a4269e581b7b974578813bdf3440ad22d09040189e46a8ea2ce698c2c81e123223a72cddd8302ea9790deb55e0c236510763605c8554d0b457 0x1d3ae26ad5df5ac1aace2bbba06047902b017e9e4ce627ce7c426ea36eab712b972575be1e40f26f6bf0aa3672cd1e1147302e011b3ed94c81e59ea7ccf9ccacaddcb36ce0cace03a05b5f81f0bf1af5f999c81e9f58f54f09e57e597b3e18b0eb4507dd761a7a7a3552ad6ad8b8af3932a407cef0d1e43bb8ee82c34d2ad4ad6b8ee72a78171a70efdd12e36c89989abde980e535cd7d3d415e7018ed72ff25aacb5d733a363c6db9bba7adfa63aad6adab97f38ae2cf3b7fc87675c9e8d6f2bce3bc7a42d727a342f3922f0ee68c7741325475b3a7bb6c9ce4faa4575a8e41af373c968bb9325407ef2f3f54759d31b6377386dd1731e0dd3d5f131651b95beab03c572fd1c28e2ba62bf53232b7ab8ae5ff2c91b38afd73d4ddc3c4d9d0e0dbc09a372b7878ae5fa3651c174cbfea65c56f5705f964b99cbfe57ea5cce63a3f23f0bcc7a2c5bbd189b2fca40fce1fdeda0ee6eee698b15bd5c17164b99fa91e730f46ea37ae994ab7ab82e5ccfcb3d4f19ce956e56f5ca73f2c32dc36f4c6e03081b8f1878a653232b7972ac6573cba2cea24ad99d6e56326e65c91bd48ade0f8e61f8dc06106172e37eb1efe62c0e6ce5c91aed8b96f81f92e1838a3dadf8e5ce5fc3dcaf33ab98e6ab1ce18e0d79d9e1f1c0b7680eec86e3d40fc61e30f17680c74e5f949df90c37218459c377f845dfe1177fc60ad4fad298dcd074281) (branch 3 0xd2c47f309d8d8b5fc3bdc746eb2741cd77f518795a092351d68ecba6568248d2c2b8abb2e58ce5682787e8d5c760b88dcd40e97f0c4d1d55d83cad477a3c2e995a09eb12cab9abb2fc39633827857ab39c3f395e7ae45de72e41dee7a3741842f395a083ce777b9a55cd5d1704cfd5afce681cec46e945868979cad04c34063f03d12f3b3c31c0fc18fe4c3e41f8c3c0395187877405ccdd74f986ea0e61efd032098fc61e2e7690f7e81799d44ad8824b06826eff0677e175d3f8455f1c5d84175ee47038c5b6479cdeec98aefa836730de2be8f3f5ebf5cc358bda6598695ed5f17054b30d4b79cb337785baee0c5ea08de6b0f47ae5ba8f7372e99ba0b57b57c5cdd2de73778d785fdf90e957957a5c359fb71f0f38681eac6c3dd2af8afab86a26ce0bf5bbb39bcd2af4af6b82f3f1a77240e957a57b5c179f8d19b8f498dedc2cb1d1f3d670fd3b03f387f83c4f57ceb672f0bf0a96f382e5b966b61d831bc32c0dec52af8afabf0a89b39660bf5bfbe4e58a55e15ed7e1505e7eb272c51e0bdabe65f56698aaa6f0a96f33ad9f0bfbc31bc32c6d98f7a55e15ed7e1505e7eb37f3efc863a3db2579f1f50bc0f6ed1ed92bcc7b76d9f4ff60e5811ee957c57d5f854171367eb75bf7c16d1d96307bfa762e7cfd45d32dabeabf2fc2a359c172df935dc3a55ed5f172de7e163dadfa3ddef98737747dc3f1bf718785f856 (branch 4 0x71346aece6377037de179c15133bbe98ddc68a3636bcc7bb0dd3c672ef3760f3f1c0fc2f39b8c76583c5d31f831bc8c5cadbfbf57c2610ef815d131be2ec3ba095258869d7dfddac1ee1f7aaf98f277396fd53c6a26a9a760c6f8ca8147e7d48df42f396e26fbc2f83b2a4b0385e6e73ec5f9cfd4fd831b7b859506fa3085e729f5489aab38e18dbd9521ada63d579faa78d1b9fb905bc76549621a35e7ea9e35660e540a6672a0fc70f56c8c3c5dea1ddd001c1e1d773c340f2ce81dc86fbb4719c7332549620859c71761bb0a6ac6d2e16ee39bab3c73ee831682ee5dc7741a2f94fbe81dd059fce61c8137616cb37dcc9d735fd67ed2fe3ad94185e39c7f85e3f15c862f69c7dbc4e9da59fc579fb9f6eee5cf59f7d077bd9b3066e7f8bf48fa65fae7f5d40aafe0e028e06821dd5c67b3aae4278439157f07038fbaae44468a38e39ce9788c51ef48db292de95a225f099b6535e33869dc99729a69d53dcbac6e589175e2805a4597996a12806a2e5d4fe204917cd14aad82d094c4f25144a1672a89a80b08430225697062921a9f20bba5c1844da2af23fe49ea605a5213d2956a90a9d4e188fe0319e627d108428ffc82ee95c4a8bc8ff9696a403c67db3dbfdb6a20e9708a24809f3a61ff9b3d0fcc42aa16d5e0ca8a01cae05f07f8c7884633f13f5af94799f1fff7f4ec20942e91225c9e972f4e60de1136ff80917 0xea36ba8e7a247de8893c5d3f818752b4a5a6c0298d1378b7dbeb9a4153b78f29a84d3aa79df5ce27a572e2ba7f031c753ab2a017a28bcb8a46fcd7a9d5989e5a5cd331d31b1e28953aefbd4b6caa3b57c45eaba22b6a76e70afbb57e0594778ce1ac394d3deab3c93b971246ea8e41e2505e4169165e62809139321a539777f881295f345aaa81684b605a89e50e8a02ce5553b50be88478227f2674ee0c0a8261aa6d5e0c223d16f4e702e5bea745a2a669d594eaca9561a6f0455036009e9e4f3313ed2fa890e891b56e254de55754e1fd07c87b7d11f933b6b84513800f00e73eccd3e2f9479e7b4b362a4f2674c60ca8201302bafcc7b6de3be4f19cfc7fe6cf05f443d57e2de820a15c88d845e9e88d4c0aa88a8eb9579c6213f05e1122516c2352a8ea90b89f384fd57764d7dae23028f19c49134641fa5724d9aa75e713c2d59bfa52233d125e5e2552a96a98b8739c2c51e0fbf13817a24bcaf385b9264d717ec3bba35c5e3e629502f44b5e703c582971984c24c139f89c39a9373a5323309855e7e2653632bccdd4e4c69eff9fea158f5f1d132d68a2aa556c0f221453a2a2e9910f6f87554955172d7cd90ee7221e31edf770efd7fd3fc83f0268a0aa21e4428a54535d3221e6c86154554d7eb58633910f6ff3639951676a5713c18e8d402f396a5428a254954f2a8b3a9d86333ab67b7951a29153554caaaceb))) (branch 7 (branch 6 0xe1dccebbfc62fce6352a25e7379dd17ebbbe4ffea2ef1ff08aa40f8e0d4c04a82560e61ef9714d9c310e953b950051aaf17785e6753b5870ec8776c5cb7f8ffbed620e70aa0e02af3b3c3e38147e0c7f25df20fc5de01d01ff9ba26fbbc7fc23f1fd5706ac2e8bfc5d17fd8b3aee8da9a30e2e8faae9ff58375bd67716d5c0e61ef90cf83c8345aa2dae9906511e2acaadae3cce41f21ea2bb1d580567fad11345b55c0f45da2f2e988791c6eab4ab8bf3c88f3f36f90f437787fd68ff5bf207a2e517574c423c8daab4ab6b8f33f23f2176717398e8fce7ffd702b577a3fefa2e54440ad3ab7ffeb90dde1dd06d48f9a2ec46abc01baafe401675bb1c66757954756d8f223f372b7fd732cebbb7b6a41506ba7547fd7a13bb1da91f2bccea8eade238dcffcbbfc6dbbc1ff5cc1c6eb94273c0b951b53461c5d15836758e1dff8404c6b06ebf740577faf1b0bfd3ffd50fcadd00fddf78101ac3c83402e4e28071c2e9906378e25d84557940d720c712ec239c71e49e6f5aff60ac0d79b0be3f3de01401e8054035d31bc22abca06b8e211ce38f24f371787e479ea3197918b077573bff9995e1cd8af33ff9cd79d9ca8efd60fb9ffc1c38be9de055ff03ac7ade02561ffdf5708e71243cec18d551810a540d41170f6721c49e22555e680440d41320ab3ada43d99d52788dfcfbf218e8f75ad79f19286bcfffd5e3ea8feab 0xcfd83100a95035045c490f67e23c7c86bcefe19f0052a179c497671efcdf74bb9cd79fdc9035e67fe4c7e01d7ff9c6bda9a30a04983c3fe066eb35c70e827c2dd0242ebd490507aee61eed0e708fb5c3d570e80831c8e8407ede385c239952fe07ea855c2399fde18c0dd231eebcc81af33739f62fcff410183cfe0a4766be01bd51c2f396936ab10e3c9cd71c2f339ad799f1cdb70bae72cf0c71c3e0307935af3f6b1f0e6b5e7ed7541c829e3b35c7012d7aeae219fb58f87759aee85e7ed750aef0a24d6bcf48d51c598307935850786663977d5183847e3fe11c7fe6d4d1ae8e3262a43ff34e3265c7a873fb2fe9dfb583bc9b2579ae24760ffccd7121de8786e70c76571c54e20f3ec5f9ce57fb07fe66cffc287360bc3ff335ffe54e335b9063b2bcd63828672bc480f224160e6c9ac71c6d1d5af7ebe3d47dc86ba05f1f721bff3fa711dd817fdd05d78c37516317b4c587145d6cc5d6eaef3d506ccdd7ee82ac82830f7cd4871ff7cdd5de71e82cfe357717f72d375779c61babbcfba0779c68312f8ef9e800690141e071c8e70fc60c78a2ffc03a2f4f00802644d02395a284f2b4ac48796915502b95a502e5a2f95a532d3c062ea13cad142e5a2e5a455e898be72d3d55e03fc153c01fff30851020848614205d0305a43535d43b15d03030207e798997a81fabb8944392f5bc1e2af04a05e81c228120125d3157) (branch 8 0x96fb420150950c5faabd7a2dce2af44f97f01f96e8bf9c699ce5f8dd1a4e5bbe6278237402680ea101e81340a5d309fa26552842852fcaa556709f80fa25cc27823740bce13bf278d7999af3315181a4070a0e6ce2adad8719fcb86d1c9387a03384f0f417e4068b487ca61444620e184081340a1690b4c0a8662baaa06040dcf31309503740b8943b901a920fe5b409d5584501c05d74faabc122a50750a5fa27c4a5567e27e03e542a303e01d0a0e6ce2ad6f876199cb745ded8c72709dd07823505f44d17941c3c27408a04ae984fcaa015075095f9bc039c27e89f2abd1b0e955e5075c559f9be190874aaf283ae2acfcddce18fb868179d49dfe7e7c874aa32af2e37cfc4fe235ab3165438bd407f343844277a326307370457ffead322484a85454b8aa44caace2af01f9061e80f4085d3225421425700e7e55e8917879f1c31839a484284c54b8aa01ce2af4498e524838c209a4e196f5b4fe1230ff00aa0bb9f3d470163ff8bb940c954a1a01ba87643d675bd02667589a81ad5556c89806557890a1098c24eb6a338ae66e283cfeba0ea06fcf90abffd217e1bb420f7380636caaff07c5b9fce0bb585c0268179c211b601dad4bbc9ed78345e63c2e6c0f87ae2591799b9fd553905fc6ba7fc1d5b579c6dc386bcecc1f17090a938680c29e190d761c3417701e19c27224dc4690d82efee9e2d9fdcd039f622ff17 (branch 9 0xe1ba5cd039f638bfe076e9e2dd3de125c0af6337816690310473dfbedf472e72ec901c98c345db41e2cf9ff0e28362e6fa247bea0d8d491d425c1e3e7d4a084081e0497a81fc96f2094118b6045f25bc825316c0934219510e4b79045118b6045c5b024339c5b027af7b43f8626803efb7882e889bbf134125130f414a0aae997a19f25cd4a26a2ab97bc8935670cfa2f92fe46d1417a777f9fcaec5dc7397e985e398e11afcc1bb067a6929bb929f1e53c1ebc5dfddf89a2ca878786a8234125d30d7af44450f5125fa88899c35e33ebd846c6a0bd376737768471c41dcf5e30f85e70d6c33007b6b8759e98e8f4063c86c28f41a8250cceef417c6d74a3af498d40df7176fae77bf324edad6268aaab21e8b5cad70b40f96a82be56b84d32d76d613bd44bcab3cad70aa1f2d50572d76d612bd0e5ece5aedac21790f517aa83f8b30d32855955a5c433f5182cf6c74aad287ae5ecfc838b40d207f9b579cbdf3a74a87a88ae19cfd7bffde35e75877f75b45de6d743c18c44f7e6b22558e1ca1e827c8cd052195f2334c3311245512e465452195c3322e70cf92fc89770c6226ab526c897f5120c43d04f919a0a432be46698662239122a897232a290cae199173867c97e44f8236bc2241e8274145d322a8a28aae6acfc97e8ae09e18c50d56e1ee179c8bf3c9d2a28a2ab9ab3f45bb210fe6d59f360f25e786d0845179fc 0xdab30db585e1b82bfc3dc6735552dcf387c86bcfe7d435e786dac6313dc3dc7cf54e7317aaffe70f71ffc83ea9c154c62c6f177fcde308eae076703a1f488fc83a545d46172239f8fb5b283f4f76b2a3417230a3391a59d61269e6753ef446fe18c5ca018ff370ccbcc36f45c3ece1f488cd3c339fcf51f36e25e7660c737df986ed07ce18e8e07e01cf870eed05d90c77dbb21aff17c5da0c3d054d7cf500e830f4176805174c630527f8c9341c06bc7cc3f3083dff9b0d839739119a7213f8c8318d28231b0bce424d25636dca6106bcfe70b82f3aea720b88c68ff1b20ff87c2e693390934980d61af3f9e48daf3b8730c7470bcf0f26bceb45610c7293fe505cfee5990d86d1c3f046aed061e82a6b0c8618e8bbec4a0cd07fc8fd3cd32b30f8d89e08de1d9ff1e17e6d1dd6d8d3fe2fa2fd81c8bf61d91ddd97eb6dff30e8e7f2e8beddf8ba0aea9098bd059fdd9beddfd9fceeffbdd4d68a9aef9ad037a5ce5dfddfddfbb3bb2fd6dbc259318a9d69282e6dba14fefc7c4879907570a5757c0d3fff728bd33ab4e8c9c3e6ef1a9b0cb20f34e83dc9ae44a83f1a84b3ecd76254c6a129a70028ff2d5c9ae4494826a8d424b9aa35094d386d9cd51a84bc1bc03e53186fec5cb63e4808cd087d7a22a00d07974e9e114d38194114657096db114d3cfcf7c7b08d83415f01a058b1f24c32a73907779803fbd35e7a630e37)))) (branch 15 (branch 12 (branch 11 0x20790d851e8106ea82efa0341f2496ddf40e46b298faa498d4ce2f98f3feb07d6ae517b531a62b0f450e50680320e40bb41a6418f480d60d5228143120d8ae189074c4254499c3120e98842f5af9eb8a00c6b07c4d720e720e0b1a7e3ed3e1952a02a04b8933f3df984e95015025c499f9edded8f498cb49eacbcf0dadb629a66ac1d2632156018c04a4b804f89e71ec49874d79fcc77486bfab6ae7774a6bef498cbc4fe8083181117ffe086a903d03791ea0a43d9f63d4c3d22a8a7249c8f28cc490f2e2487a69e71243de25e8aef0c6047524a407a0250372294c24436b1545224415c488322e71220f8f78960096bc21b4a8a28cae69e7e8bf376f0e95145195cd3cfd145e18c50ff19386506722cd3c3c9af3f9f21af3c052ea70390ce8c9146f245aef1698c50b83c8f3383e8f37ff20ff9c8b03401841af3f9cdb92446bccc170c31f5c8b3a014530c7239ff83765f2e08e0728fe3c7da93a3e0f9fff9f9aa86e8fdeda79c2709fa0c70fc5b4c0136890540290c0d004697034011a9b514e7ea20680235e36ff4f768661e8fd4065d336941947d70067e6bdb574187a3f501974cda50651f5c019f9af6d1fcc4fd452afca0cb9b59eefd1bcd3b84e957e5065cdacfcd1ca3d46b94b3ae49ca3fbf1db172747c7635683fa8a0372b141f96174cb10028fa902e5886d9fa88d4b1edaf00fbd3947f7629d1f1f8d6c07a0 0x3507d74c00a3ea40b86d9fa896235edaf00e3df176a55f9419736b3f35f5fa274a8328fae00cfdb5c7de3a541947d70067eda14181cd584e7ed43e9fa85e76713f5156b8833947f916cdae0193947f1f3e309d1a02bda3070fea368c1e8a7420c90d30d890554a90c019ae00d0109514e7ea200d01085b460fe31e36b94c1ca1d1fdf450f420a10ae9d8a968a5485489736f9fa8803c6de52ee2728fe4053a3dbc3d14a842ba6295215225cdbe7ea21b7b7f94baa5258ffeea052a40a42b8a73f1b6d55c285039aa06f45cfdabc187d3f45d8a305e7874d79d77ea2db628c3d17852071ee215f83f06a38998b03d8bfe9a490290c458197116068a73f3d9aa06f1b5dc38f5e0ad4052a38a3cb81b3f3d9abc8aeec4e3dfe2a537b4a8e28f2e06cfcf66af22bbf70e951551c5c45cfdabeed7874a8aa8e2e22e7ed5f7871eff153e489bdb005491c51e9a973540d9f9ecd51279170f240a3da545547171173f3df6abbee1158f6951c51e5c0d9f9ef9148e2f3333ff22d316bd0f1c5e512e621f78d00fa0f78cbe34f6b08520c442dc447023fbcbcf8205e383e83dc3e65f9cc36cfcbfa8f5c80229fe1c9ca2e1f387f6765e7da1ab6fa6005105205c36ce00776000f687c8d554fbd3a03a8828fae00cfda1a25d73a03a544147d70067ed03760e2fab6fa7cba862882e6867f3d4796d44bbbab0c295de0e956e5745c133f2c3) (branch 13 0xa3717450cc882ceba116e67559e12cf4e2feb4f984cf6d045eb4be2ee7cb28f95de7cc4fcbaf3c3096e9bbcbaf3fb84e6e96fcbaf377ef6d9965dc3137aad25f29cb8eb3c97a55b15d17e7304ce6795bace0e956c5745c133f2bbb51d2ad8ae8b8267e567f60e5183678a55d15e172ce715f84ae3bf48d799675e6677cec0493acc9c5e512e7c6c84769f2eae8af0bf399673f2fea22bf09f5b34e2f2897295745785f9ccb39f97f51e138c74130a4717944b946a2e8af197c59a6e6b6fce659ccd35d3a2a0f97f51e1386aef8fff95e77dfb1b7e85b62f289728e85e15f3218b3aad96f334d74e8a89e5fd47acdf9246bcef8fb898f2a579f1875678bffef16e5e7c7de35e77db3b387f557f5d138bca25c11e38ed2af8a18bf399662dcfcbfa8f5cf5be1e34e2f2897315a55f1431716e7e5fd47ae7addef9df1af3e3139115e7e88ffc26bceb90e17fde381cbcfc1d7b3a717944b9b4607abe074f97d5f0350cdb922ca200395f9ccd0cfcbfa8f5cda303d5f03f2db8301c5e514a8828b2e0767e5fd47b41deea7922d575fd6cf167d9ba900e2f2897295105165c0ecfcbfa8f5cf687dc4e2f28973db54a832882e6867e5fd47ae7b6b6fd5f7258c7d1eebbaf3ffb4b1af379c3e2f8397a3d9bf06d3f3f1eea68c187ff1c6817e739faf79efb7cbf36aee1cbd1eff6d03060bcfd7a5f9b4eb6d89cbd1eaf3f5efbf735d20 (branch 14 0x18d511df3a28c0356cf1e47b0597dcb277872f47b37afce73f5ef3dfbb1397a3d9bd79faf79eeb507df7ee1af3e36bc35e7c70e5e8f66fc1acfcfffb90d7306ebcfd7bcf7dbe3b835f272f2f3f5ebb63aa0d336df8f9b9b79397a3d5e7ebde7aefdc397a3d5e7ebde7b580728970f15fecda7c683efa0f9ea36bc89693e830f4176ed170e5fbe762de3b509bb2fff1ea9f383bfe30f8bb2f1df5aefa0bbd6df3f7e2f9bbff13ae06ce72ec5e512e40ceba1ffffcf80a27e7ff3fc34f77e144ec224b680a1a6ba77130d5133f2fea3d73c1a09fe9c5f76e33d097eda5eb3cf74579fc8d8d48bbae20f6d2f5e77776b1852381bc1a06fb07b0067b697af3ac677baf0c2959e9fad3e61db4117ad0cb3667f1c53940dcfe60d7641b866767dac6e8d6068bbd72b672b41308d214e3a5ce5d5e65d25d5e6728760e5df6b5e6e70cbbcbbedded66e3c05e6697bab677709a59e20e5d1ffed63786b0179cb3515f7ba74c2968860a6cc1bb3ed63a63ff0fbc7ed6ed39762e0b33237cf55e89f8e30afd7640ce46fb1b10a7ce9af32cd2ec5d799b91f6dfcb3072ec5fd12e74e5dfb4e5d8bca3871f1f30dffaf3f2f2361072eaf3bb139762ebcdce9cbb175e77625c65d8baf339470efa72ec5e51032f3f2fe0df31381979f835f8ec985239762f285e669afe5f88da685a25d8bca1799a6bf97722cc1c5e51f30e9c4c01fce9ff88bf 0x14e5d8bca25c5faefae67e5fd461072ecb8bceec4e5d5e7b1ab3bfa72ec5e512e2fd773f2fea1c6f4e5d8bca25c81b6ebfd7ebbb75ff9f97f51eb9e0ceb8839762f285e7e5fe74e065e787cc6bce2ff7ba73245a2abd81540df5981cbb17944b8bf5dcfcbfa8f9d31fb35e787cc6bce2fc6272ec5e512e2fd773f2fea366a0b77c59a717944b8669d0660c61077ff7e80e2fc347417e830f4177a0bf4038c327b0c9ebf405deffc7749df77c3beb5de71f1e8b6789d0986762fce39ad3767bf380db87a4bbe8492d1134bb17944b930b7dd979c6e9df1bb4fb17a54dba6969e9e0f11bde6d0fb170be31c4fde2ef598fbb30b77df55ae3757a4573d3e93e731f52ef07f77df62f873ff9cf9ce3ffb8bbf6befc43e727e72fda1f17c71fdd8e2f8c777ed5feb38dfc3d81fdddbcafd81fb1eec645e37f0f6bb1776bc73dfc8b77dabf68773ed693c2fefbe73fe3ffb8dfb7fd99f9cbf602b73dfe93be39fba7c5f00fee651e2f8f9cd277ddf69df7df7df62f886befff678ff8980717c7fa0feee514a80ffbb867c7da17177df7ddb3a1ac5f1f380ff365df6beee8b71efa45bf660ddf7dc6d9df3922f1b20ffaaf94bfed3befb8f7d22c71f7edf1fe3f1bbdcefbed157fdf7d8f22fce5fb7fec5bf8ddee915cf4ff7eded37ded96ffcf1ffdff7efdbfbbbdd8fbb30bb33bb30bd5633e48ffd3e5b68e60af9c778ef2fda1aeff))) (branch 18 (branch 16 0xe705fb71977ed5f8bb8e2f83c7d151a7b1634e3f1cca889961b84c9fb3c6d236ce843ca946fa39674ca91cab97256aeb15ae2b83ce548ac0a407239375a6361b3bf007a37d1cb3a639572e4ad5d62b5c57079ca91581480e47acd0348b6c36079528d346f5d32956f5725c571ce60540293fbe31c75cdec7728bbc369a9e4d036206f0f472a3aae9835755775c159c572901c803e930f46ca37ae994ab7ab92e39cff257f952e361340debce526bced85164d073aab7373f7f7a78db03c5746ca37ae994ab7ab92e39cc0560523f402e278f98e7ef4c3d1b28deba652adeae4b8e730158148b89e78e2f9077f8b4d0360dbfb3b1ced858ae53f7dc3d7f639fd96c1b7f66bced85948e6ee9af3b61446ffd9e3721baf43d1dde698e4b92bcc14b82a6ece0e0a01c8e4c5727160b0ebd3d2f3d1dde692f2af5052e0a86b38e60e0a0370f59a072c5698e55c95d5707980e5dfa66834ab92baae0f301cd9c933417be78f8fd2ec9e3e38e83b863b85c716a0a072fbaaa6fc5d307fd7517a79bbb421af31c8bd3cddda10d798fc1af3b6178efecf1bb8de7b3a60a57757a5c359cdc00a1c9dd6c3bf4d2af2af4b86b38280dc3e9bbf7b179b0eebce0ac740ee3f41fbfdfdc75246b5dbb1c6bcc73f71dd464daedd8e35e6f4f3fb394e27a6520f07a378fc1579814c351a1c9c3794e27a6520f2e7e3534bcc0a61a8d747a3c6fc6bc (branch 17 0xe3576e1af3bf1b3278e3b7ee5ff76fc47ace545e6efd33415e7f724f5b0cf79e3e2b0d62af7efddd9bf2971d06b48f508f470de534abf2bfae10cc06afba9ce3edfdfd9ca707e23c8be9795e60531a1c9c3794f47e795e60531ae935e776e1af31f4e5383f1e979ce358e823c7f786135e7c63b7e35836dfd9c3794cdcebf11f9bbc8f6730290374687270de53373afc6ef3981481ba3478f299bba3f0fce76c281ba346e7cf3738fd1ced858d3994b8e835dc37ea8e1baf3b615eaefa235e67c5fd9c3794af31c9c3794af3ab57f8fd9c3794af31c9c3794af372ec03f103d37eeecaefde1a61f7f7f7a70de52bcf8d459a1bca5798e7ef760181de351c3794af31e5171f06bcd13344c91f7a4f1bf70fe8bc078263547e540ab41e10a20d10d2afd1200d70e36bea80b84006a6bcc06627bdf93b9fe9fffaaa204216bea82b842339cd777b80a3bc62747fb5f5405cd79c2065fffc38806ff3aab0359d75cd79db0b358a809e3f141c0120895dfe41e6719a9073bb59ff67a7c50a678f7fae8d4d7d2e5359e76c2df89af3b614c5734f8a13f1983cbfcf7e4e676c2c69cee88ffb3d3e2853395ba5ea6373e8572b667473b5f574cbf2cead4133b61656bf70d79ddf067d1ccc39af3b616fa1cf33bbdc050e63f43ff7fcac239a49e37416f47efafe6a985b440824216beae8b842099c6a6babffbec7e7fb1fa1e91ef7fbaf 0xc1571ab17cbf7149769f143d1d28fc957e8ff1ab5f57e5c6b3004842cf4f1dda7c7524f1ba51fa096beae8b82671aabffbecc0ebb6ef40f23f41fb493ff0f4e89267d1f9e46ff2f3fec5e42dc807ff9790b520bce3535d5ffdf6abe931bf23f42bce3576e18eaf3b3263a3debfeedf8bdf31d1fa1c54fec98e8f787bd75bf29477f63bc6aad676a49df68fd6beafeb84338d1d1fad7d5ff280b3aeb8433b61634747eb5f57fca02cebae10ced858d1fefefdd1dfdebe7beead3dfd31db195ba3f0fd9fede7f3a179db0b1a1fa0490b77a0fdf62f18ebb1ac78ad9930dad23f1d8bb8256823afe47e7ff9be47ecfbf47980242157ff7d83fa4c765606e663f39db0b76e18ee72b59931d825f2e6e002410dcf9e08e3fc47dff41b7cbce76c2c20e6528efec76c6a224bb4dca3dbc004cbcc7dfbdd0b31f67a78e026376bcbcbb4c1a0d0132f3b617ef748c2ffec75dae5d8c71f7f7db4a60d8d17189a568ea27e97626e8fa14f1bfe3e38681085b02882957e88508466d7d505719ce109ae1ffca78f8e3a1a05b02882957e88519b5f5415c6739ae1fd5f15034f1f0daa33339ac7a63fe8137fa1a0cd76c0a20255fa214d76bea80b9af38cc3fbb647aae93fe8137f41775fdbacfda1a0cd7ff60f9b6051012afd10a6bb5f5405cd79c661fdc815853c70d06d814424abf44387f6bea84b87f9c661c4745bd10449e342090c5a)) (branch 19 0x122208b47a3a22c3fb5f5425c38c0b0ff38c5537fa612106876c0a22255fa22c0b6bea88b87f02e70e318f9a8e8856bea86b871ce1fd9a78e8269224f1a10516d10ed7d51170fe05ce1c4cc49dc855888678d131e88b02dafaa22e05ce31afaf44bdf3c70a6666f7a2183e7e637e0ed03080b13467a4f6033b5ce1fb007a6719be9f680e631319f14decfa4ffdbe9fc728e3ddf46fc1d38b642e2d9fde1ab16c9ec0676becab917d1c3574f4e3dc8fe8f4e1abf77e0c3563ffbd4c63ffbd37e0b339ebf9ce39e3ddf47a512445de248934a5a263d9aa256b5addafaa5ae07e7147f4a4d296898f66834bb6051312afd1361cdafaa62e1ce703e697e7830d2ed8144c4abf44d8736bea98b8739c0f9a51e98d296898d12fffbeb5f54c5c39ce07eb507d550694b44c7b3556ba7b431ea764d296898ffdab434ab60512d2afd133fa6f7dba5fae07dafaa5ae07e714439bb73512327ffa2d332dc2253bacfb3544bb5f54c5c39ce07ddf4f6c46b3c767a98897fefea60e3155e703e1cd4bfe9fcc6c7e7dda25dafaa62e1ce703f5a3fcd46bcf0fa5ab23aecd3fdd8ec046ffe9ec046db00f60236d816c0c54da07fde37a988dc9386a59e76c2c5893669e191b6c01dbea4fe4fa4e191bd3d907a9e2b6c0c57fef0efcf52eb756f5312bcf5f5dddf4f418d63fd897a96a3ff71fa7b40fe97e88ef4fcd161b9740ee1b974429bd9d (branch 20 0x2c44c71360eeb5a0b7bfdbb2c75acd85c7e62efd179ab58ef22e8fe6386abb67aa04b1fee6ef2ed063bce34ef9870fa577baf9873dd8bfc7bbe93bcc7379e9f98ffbf8b586a7703981e277fbf31c350ba3c5ab0d4e462d9b33d4fb89ee93d83bad388c45d1ffb86a307cd9b8ffeffb8fafe73b00e8946510de260990f53e7c91f6c7a47c4dfff1b81dd4f75148d9fb5f553caa764d132cea9aa76268633b617bad44d6c09bea9de7b5ac687abec9ea7df753dd47db5f5505cb5ce268d3bb9a4a337ffa2d3d2dde6bebed66bced8577e9edb8d609f039ea7cfbb2748a1fe1ebf32a079583f42ee4be7dd6b538e65ad4dffd3d4fbef4ea7b979ea73bb4f53efba9ee5e7dd6ad7ecd3ec9d27a753ddf3a7a9eeb5fc3a7a9eeb5fb5fd4f724500e7a9f7d1c0fd0e7dd6acd31c6a7bb0edafea7bbb40379ed043e12ed35e7bb208824e3d4f9f76812df75aaa7493d4fbecb5eeb51f3d686fa7372250972532b4661446f0e7ad67dd9b3a385ad99eb60e65cfee09eb5beeb572f3f9e0f5b3395e7a9e6eb539f53c159eb5bef66cd6ae5e76c2bb4f5adf75ab979ec03fda3f655b87f69eb5bef66cd6ae5e71ac3a6bceed46bcf8f1ad5d56ce90e7d9b33d6c1cfca7d9b179d5f3e27eef073ecd99eb60e7890bdaaa27ec31eae24f5adf75ab979c4e5c179db0bf7735163475f304fffd16a2cb76be673b89db90abe4fae6e44c6069ba0 0x92c43744c9325f8ecb7292cf2d642f66c45932340b019b2622629d94dca673f89cfe2e52867c6d05a9235badaa16fc2b9c71c20074d86ac210b88ae7061ab307ae63f5d1adf71d750f0d576feb7085d81c72f1851782bce61aaa3c347674c85f32838b95dd840b78796a20a89b89276a17bd3ac50f2a4e29aef7ef6fd8fdef7ec70df358ac0f45546a61defdefded69e3a87c5e3b51a1df5ca2706f7eaae5dce3958766d9a2f2cd42ab7ab20e0095ea209aeecac7dae2cf02f8ad083c5b9678156b8b2b76f3c5e2a8396ef0ef8fc0ad3d977b32ef816a0f0b9c62b778e1778d791ac9ba816e43ed0dfef179d5fdb7900ac37e187e51b631a7aefaef2cd2e3be106c00bbdef027bed63040756e07fa09a74dbdbefe87102f36f1419dbb59b9e6e073a920f9dcbe0409fb9c8453bdcd6025def5ffcffe12f66dec4fe0620554881c10b4f48f19b135d9a422b0df8755c355fb78a4338bbb37add9285b76056fd259bb1abe13b5ba60681b587f6efdef8bbe1778bb637adb12855bb7e62ecdf7ef37d21c9c3beedbddb6dc9f57680e5f2c6de9916e9bd21ef3c4ef8cfb7f177c2ebe493249914dbd810b7e6108f225d7f224278fd3339d047ede2f5fc89a667afd8c77b3b341fe1086bd6c7d11ddbdd15bfa0a7de882ba05b15d003916aa227a00893aef19aeff7b0f8ca682fc80f175ddeb5d942d55bd5f6fbaeeedaec9f39a414))))) (branch 32 (branch 26 (branch 23 (branch 22 0x1f7809e53d49c5514e4f6a7d7dd7776d764f9ccc406a97bf7572b975ddcb5d93a03918aa585e8276fc8c89e47d91aebfd06e25bfc89d74c419d8dcb09eceebb101d8f965c73fc2f0f1dea77627966e422b08240d8e54f4de274796fa7bbde7d7a6c7f869dc9dd7794d48fe0384b7a1165f9fa0172775de43577f57601c20b02d8111b7d1f3bbf34ed858ef677c4bd162eff0df393baef29cb48205ead59503393baef21a898172795b607156f76d20b8f6c4896bd9164d7576e4eebbc672d255681c4010154d267a0702cc4c77b3be87e3ef44c7b455e4eebbc86dd7f6aee2500e4eebbc66ed3fb92f5861e3bd9df557a37927ac3fe8e201e00380796fa63bd9df11f6af6cf2df5d919feae203800ccd22e3bd9df37f68792fd6fd0e466fcdc53ea75035ec1443fde3b3af9b6f29de6d0f77d4efaef2cd2aaeac6585b77bdf7bed6084b0072bb6ffbca6dedcaf79187b970f7f1dcbe057d2014efe2ec00ba05bd7ff3ff81bd95fc244030382089ec1e336ed766900f2153c1ad7dbc520bc5bf75437640c5fa43f50dd37b459fb77ef7c5df0bbc534d0bf31066fbf79be9074d0be981c842705ba6f1424f8bbe1753a13837d737543eefd306fdd40e429e6df602ede10672a3eff90d13c7e9ada0672499df2e7dec8126b7afd8ed2888bbfc26fd78d8fa17ba07a2b7f40cfbd103b5eb62b481c87d49274821abb941a87194d04 0x393de2dfbf64ce6f9d43ab6a3deafb7d737ec99cd20ab9bc00f29844d6a8672795d0be9b998add526fdd5cae5177ec980e446a902f402b7e4484f2d0c89f5fe829123fc815510412d87cb095f6d05955cff0bc3eeff7b6ef2cdca9552c4c75ca9a23c0002aadf4f77bcf80cbaff0c0359db35c3f80e120eaa597e7e8bfa5db34f3fab740e1248112019b7d013bbf34cf05d3a88f51e5b0aff0d276b6d9ca288a9b68b2a2ced9db349605c99a940e2bc6ebbca1eed4896bc9164ceab5e85db3945ad007110404722e7af702cc4e9844790f687b7c66883b736cdd8fed3ae2570d1ed9addfdc8ed590fbb911e23e87e71e75ff46b01b40bc059b7d3a2223d07c13d77d47ae475fead605b0179157b7d11eb1ea7c93c5f331d6fc3583c1b4d8b951fb341adfded30effa37dbe997e52ff56f47bf208b97ec652dfeb6c4d043bfe8df6fa652ff56f5ca5b8bf31a0b717a784a0ef69b7bb135b7bdbc1e0e06c51fb33adcded3e8e8ffa5feaeb045cb904836f5777db87089a3f67bfbdded3a5feae8b8237df538e80e3b29c59a53bf9e797fadbd69df6bf1397e5cc367a5feb6fbea15b41e0e07eef476530477670ddb1dfceb7a89c74bae131d94adb9765b7bf09c7652b6fbed61e0d23ca1a19f37cfa3f66828fd9fdbf505e73bc54e226f3c275b616dff1247c4e158d2df3d834ab6c2cdd2dcd8ff0d38452a29f22d7601c549d3a) (branch 24 0x854f7aa254c01c454cf3132dc3b454e5bb95bddee2555e5bb95be5bea743cdd2df82bfe8891900b6fa66e96e33e31e8702bfd5117374b719f6cf1d815b9bcbfc379282f63447b16f64b7038493de9cefe0ff3f4522a69856e0709532aae2c3bf7116ef85116efdb7afdbe8b395a72f77e56d3829d012c1d6187b7d295f4cd80a71b7ad6de1d7f86a85644b71173bd75b3be28bc57ea8090edf916a740e5266c4d1aa715aabc4dbd5b81c45bc800a02e2b8809d6fb5640d3499024de893adda636ad71bc7945b2bb522f63007b27f09d46e25012075494bf753bbc91d5e0734cc26837f6ff6c7fd13b2a5da0f5f00b6fa4a4a6ca6e13235dedfdbbcdfcf66c7fabcdb19669d09b6d7778ef9e4dcdf07907cd07e8f28c1f982c65fe1a708a5453039544f7aac81c45acf31310a2d6ef712adf2df5403fa87fd14803b6fa633e31e7937bfd549719f6cf2137b7bd070f7b8e97faa72e6c6e6719e1053429df14883a0faa6bc5473982cf5182d57f36c9aef0f0ec41ff45bb7d3364df0ec423c7faaa2e6c9be1d6fcf87f539dd91b61dff452b7d3366166f7faa72e6c6ff53b0f698130effa295be99bdfeaa4b9bdb830686f3df98a93cb7bd51342b493cd6fe8f28f05cac2fc5dcf9b649d5e551d17a988e377faaf2e211e4471bb70b878f9f439f0ad7d5e505043bfe8bf6fa6387faafae378e1bd59deb7e17b0f05fae98e1feab (branch 25 0xeb8e1bfcce74bfd57d71c37df51a1f503c7b9a57f7dcd2abfdf9b63775cf4082dcd0fa81fb6cff86b0b1c38be9fd9e601f1007c8d71eb7c3c09f7b34ea777acc15c06874db1bbf36c6d2080d2dcdbe2ce6687d40f3fce2305713efe73c11987638efed3dfdd8c8a7337302c207dfc876386fc79208dc82c661d6f78303f9354919875bf3f27196f8b841dc080427e4c3b1c52dfe70feec212df170fe4cd91b99fc9fb9f8ce73619f34efa0fdbf6a3ca341fb6330ec47d178d0af89db2334916a40a739c51683c45b017eb627e4d6370f8ef170bde7841eefe784c7117a06286d56879552dbfe81d6fa6388bf89408ff50d5c712aa2f2df96c24deb67abdef89a15f49e2f0148bc142f51fdef99056730419706d62f7175767352bdf9561ae98b6127fa862e389551784a2d6fcf9a8757c2d61ebb0234bfd57d71c37f99ce97faafae386e60af83430bc7b9efcdb1bba343ea042b721415be2ce7c7b93c278a1638717d3e250d2067c0d358d707566bc35f5f5c5b09408dce97fa865b196755b16b7adbdeb335b704301f12934db1aff73c7b936e7c7b96e6dce9343ea06c78a26cff168a189f1293c5de94078150dffdfa0bffe7af7adc1eb73347dc2429a3ab6f571bd5f660d0f8a0f4cc10e4fbfbdfff170996e38a07f97b630bfe1aeae38d75bc42cd1f70996d1df970e37e7c21f63858e30d6dcec7bff96e386ee0802229 0x3f2759e5e5b8e38d6df0e1a2f1adb99f14e21499a2a4e132dc5b0204b457d0896b719b8265ddb2510a24a4d52f989fd1fb3ac5b02a8eb977a42e1628fff9ecc1fdd1735b20e60463f50e0f11225c0e87cffa0943eb7d322c4b81d0fa223fd44a6a5c8b3543e888dc892413fa2870de76f315feed924855b41110736effa0be467afdbe923554baeaaedaba6de25cd536d0f9fea2b6c659d76d5d536d3537b9593482a87a8f99e62ff47947a923277557e461e6a87dbaa149ff402b7d3bb53bd0fb76855123fd4097b133bdb122a891ba38740a2421e0aeb6ac03bfe8bb6fa66adda4846d7faaeae36b705741a4b95df67e47df9bbf36c6eeb5ee1c7cff77d9d267e471b7eae0202837031da3720f369ff459b7d336a50ff5595ca1be0b3861dff406b7d3369fea0cb9b4deefb84183bfe82b6fa66a7fa8aae6a6e628ae11741ba5b8a3291b434549e7fa3fb7f274c25006edee82a7f75adb82389f7f7bffb874f7f30f8efe91e45347d6f80f8376b7240dc4213424493b64662cf1e45235de71cb3c771e649f476eb5d10b79ce2b6097a136f155827f91d0a1ff84ba526b67c1da807051679ce0553592bdc3e6ef2ccb3b6455295336f34723d12844a6ff52291f5cd14d1c8fc4a103a6ddb9a416e27022bdf6f323fed7472157d04441dff424c93f5fb7d2758f379a37fa925b196750eae8ab5eba381d3452bcd1b7aa175342))) (branch 29 (branch 27 0xafb6466908d21222a227e651fac79d273edb05f9f850f23cffa15c8fdbe995e47e2527faabae68e47e47a576eef4f9abfc3bfe8496fa6579a37faabae576e7cd5fff760850effa12649fafdbe93ad7ac79bcaf346ff557b632ceb5e576e7bedc43b89e2d9a5feaaeb95dbefc14cf9fe2d0a2d755d31490a127d09cef328fa3bb1faf7475f82079a3dd1c293fe8496fa647a47f63f09db1e84e9a37fa922f74277b7405d346deac8a200f0907337e7d249a0a856decf4f4062d660c5916f824d0317bd5f80e07cc7ffbd1b62ffc44ff528a60091e7fa8fae47e006f870e97fa8fae006fbea3de5047d3149d49f92758f7793ef3fbc758f12736fcf9b7babac7b08349161be9b48f99b7c5c3f81e4eb7be673b13441e93848b4f9fe2ddeb2c245bbd75d3f7f169d6f542400f41e6847d26e205262114e2b14f428f47778b9e5ff4f3bf498d5bf9286a90c2e00f6dbd5e475b91f8873fde5ff4bfd49ad8cb3ac76475bd54dd4d093441e5ff4bfd4a5723bedb44a0dd1c24bb77daf8df43060d27e7f4f3c76d0c05dfd3f9fb7d547ddf873b4d0a924c4229c017e253534cdfe532d1fea0ab9bfdb6f57968dea777d8d0fa818852dfabdf0711c09d2ff5fb6cdf0e1f3c8e5b7df56f29e13d20a92714f4f7f78fbddfdd8c24e7cd23d5fdf2553c91bbb0784f1adbd6ced550dbe2e1c8e48ffcce7e527107934d07f9ed9c366f0d48d2 (branch 28 0x5178a8a8b108a65e755cef456c4525a80501b7779fb6dfca3bd36fbc48dc814bdcc0fe15ff87c3b3f2e1978841741115f3a6c335c22deb79da692081be5ab845befb02060e25195f9f4abb733f2d8478a7a8bcfc4229f22afc8794b746063e777472457f74742ebe456fd5ecd345498a41a7149a839a1a4ede19cb31bc422997bbc29f99ab1b8f99deb92e49a7653529dead51c4229979bdc149a1cb310f9fd6353e65ba38bfa6ddce9c6edf80c1a6698b9788834396637f32deab7170dc8343965bd4c9e2876f1c76dfc39b1deb89c7ccbb4d0e598de29efb367adb7bd04681a14ef5b6e427be659f5b6ee41a1cb31bb7ab27c53396621ed36e8e3e776bc911c52df08343887b4db97c6e506596e736d7dc507771ddd2e733628bb97d3439663788452df08343883736facd75aa760d0e598a65e6f8a0dcc4e5d87017ef1c78e534282932cc6f14cbdacd6dd1c7cee8e489d8282872cc532f37d0350b89c79091cdd11c094ec6c77da8bca1f503b7867aa4672cc6f108a66f8a9135768d8f1ddd76c6d729dd7d9ea8b636f826a8ecf535b1b8cbfa9bb3c6db2cf374db130b6f0de047da207e7ca5269955ff3e22d6798988516b5338956f926aa01c0af6fa3efe4a12be89406b01e44d6f60560590108a1be12616de1bc08fb440fcf94a4d32abfe7c45acf31310a2d6a6712adf24d5403815edf47dfc94257d1280d603c89a 0xdec0ac0b2021143711e0c5b47da2044d6f605735b7e370e8fb6f60571337337a7dc3e7bfcbda3d76cc4cdce5973c589a2adbe126b6e68efcb87cb61e12787d5170e58407a9a34a0f15fead1a88b8a2578837e7c128af7d1e98e8956f60576cc50defe9bcadbe18982949a4f7f2d9e78e9e92736f8b1334113b3197143d25157795db2dc495aa2da57b02b4acc78defe9adbe0b65ea68d702e236e279f11e9afe9adb9a38e7e4debcf987e25ef82b89d2c0db38b13c56237a5c59bcbcfd9b651ee69d8fdbe5ed827bb3e3c5b8692f2a9c6f34b036cdf26df16e19a38d549d12f588ec2a0734906f1a3e7b216de0dde246fcf86b6e8f4c8b5d7ee68a93cf641a1ae1a2c50141bbc616f6ef4006b6effaa8f7c2439f3d906b7abcf730b7ee0736e61c29a2fe6a66be7e85bfddc36e0c9cd666a956268e39f9efa9335f7de3476c84b67f9a9efb6c89347135f3f436c85c3ff9a7abc47f076c9cd6f5f9e6d939adbd8b97593fce8ba8d25cba05fe7a0a9ca0c3b14635b8de09d01029a409441580648a481ae570390f00dbe81295f41195500dbd815caa84a196f753169a2e916ab7069a4b9e4d27e69dbe1d36f2f850e692ddcc0692b6e1c1a692e55853437205a7f9b7e8061ccc2a3c17530b7ca3f20d6fcf8f5457be8f4c8a424d6decd34506a0edf3d6fa7c390a490ab6f669834d26df7cbdf0e01e50d334349b02217a42f78a)) (branch 30 0xb4c33b59036c9a1b7ba9edfc5dbf4dfd3dd4629f6fe2edcdbf17a4f41539733db483ded7e1e846120813182c71018f39f4fba1c8f0235f08c4600f6fa0aa57d05b76ea18e2199aadec0ae1981cdd1ea316a087b7d17d2be8231c5bd815c32df7c21a4e1e8cd0aff754bcd04638b7b02bb6638865baaf9a1f6bfd9e58bd7e60efbdf70d1db24450f9f9b1e7e7beb7ba9a1fcf3b7f176f8ba66ed343ed7deb8796ff3ae74d0db9f6bfd2f5d054e687dd53dafc718d7e223d4d76cb7df519e3159b68f39f6c7b449d856ecdbcf78c0be7b7f8a9b6faac71aec7b01e7d347811c07b7d0052be8111edbd815c896e8f518b5043dbe80295f4088f6dec0ae44b73c79473ee1b9bb511462ee635987d0130f8c06692031e1f6bf7031c6110c405ef9f6bf8f1163c59d2b2a687d4f1be12ed3ea78df18b453e761ee6d7a20b9f752fb1e463105066dec0afbb7f7520644669b7a9eb13eea5f63d419b7b02beedfdd4819a6dfb7b327d8f27f893ec7a8336f605734dbe1b87419b7b02b9a6df7c456fb18977c1d066dec0ae69b7aa06624e8b56f60576cc41bd5c1a3d424fb1ea345bd815c96e9fe24fb1ea345bd815c96fbf0e11a039f75e43dd2004b7f4fc86e8b575da70f60b502e20dfe7779c15ad333887176c4dd59a73569e7debc7d873eebc879befa9da6b6e0f4ce1ee9eda15be9f7bdd8f5c655daff679d8f4933ec79da7ae20 (branch 31 0x3bb1e93f3baf2bde716ebc851c6b52f7a99ae1e8e96feebc79347839c73c0dedeb6f8d026ff468761193290da0f5e5d10ec1cde21d2687dd6edc2f61e3718aa2884a1e925a2074431e6e8ccad0f4b12528682e689d7d89798fc4a076177903cf13ab48c7ef89c6837cee6382f5df0fe7ed3dd8ffb41e9ea67aac3f881dacdfdfe598f8a7f7d3b98e3f9fb4ec2241ebf8d29d8e75079de76ea814aeaec73b75c6a9cefd5a8a0dd7546942af662f8c7e76f8e30ef606a8d2b9d41779cef138fcea0a0ea0fe41e75de73aef39dbe77e8482e45d7f2fcee3a0a0fe5dc4af71071cd079dc7e278df18faa34abafdc6c251d47fb7f8d6a71e713fb7fdb8be43b729fdbfc79c1033bf65b7b63637837fbf8203fe8627c73bd4bcfd98ffdea5e7f6d1efd918ffe7ecc7fbf80721b08b60206fed3e39dea5d1f19b8e6a0710fa8fa6dc0a9aa6fc522151a64747bd018067ec503ddce4d3549f1c8a2bbb9c9a6ab7a95b3f6a33508751df77c2ca6100c039854f8e546cefbbe1653080601cc2ef528ffefbace2c3fcfa0e6477b33fa40ff1c6f52f5e75f8cdbedcc90a66dd7fa101d47566a70130714393aab72b703c1c6421d007df36f6c6f071988aff7f031c24551d5979b7fedfe38dea5e64976713d1a6cde493a7a3ab2df90f932073870a8dba8e924a8eaa44fe309c87c940198ba7553aab907835921eccb977ee3d7e336fa724bd9 0x972f77bc9d59aa90f076fa52be843076f6f19908ff0c6893559cff0bff4a1fe38dea5b1d0abf4709b3565bf2181c244efbbdcdf9fa1492aab358e669c7dbf21d6100e112fe943fc71bd4b63b0d7e8e2acc516fa2ae6e5eefc95a71f4e1feaa8583f69c8e3fdfca0cf21f251c82bf80717a7550d8751d52927a6240230dadccd3e390bed248e3fdfca01f251c82bf80717a7550d8754a49911206a86d6e67bd4aefe101bfcddd90b197f8bfefe7748bd2c0185883fdfca0abf80717a7541b0d3d426dccf60afd1cf7737351c3f0aff7f29039b62c0e26dccf058ac2bf82641e947387b30afe777c8e04b0fe5f22f048b83af025a837ff20a720d639197510857f0c4ee8a0faa4760bf1d90affe4c9a3ff7a2b507a40b5644443a8d3bc9e8eb0e98390db1b20fc13c7090dfc5582b551a7a15874b67e25e43e50dfc0e751d594f6e9a51ac36f0719f22f928486ffa24e40fb28ed0faf804a43b7d3fb4ff511d403fd50f63a1fd5a1fea1d59838cf957a1243f41857fb63637abf505132f6addbfeb54add37ac27cd6a9c793d4da5885bdb1b1bf1899b93bf256c6e2a4a7cfd40f642dbceff20f39ed5a0f3bf271befc86cf4f8a1770cab9c830aea497a9ef58b637de7bfa6d8dccdd5827ce8e37ac41a6d8dcef90e0d3deb1906f5a3fb95a7d38d9ef9a1f503f64cf730ee37ffee569f711bfb958cff50e569d32e9ff6ef576ed6)))) (branch 37 (branch 34 (branch 33 0xe777c0c7bee224f15d5963ea07f50a569d383ab3b70eed306800b637df0306003ee60d3fdbe8406210fff5ba56ae688877a49b13431f936c6c6f8fdab2789d7c24ff0f9216c6f6f345ee712dd17594eee58abd36f6c6c6f7f4d151c6a84ef15b1be18d8ed68d6b389ef88ab13a5b1b1bd6bd89a38d509ddc1f3656bd8570e683b88a06a3e6f1237474f7160d8df55c1dd4bee683b8b0c7ed593c4d1e121ce1771acdd1d3dcc89b1bd4bee636ce1ea68f6515b1bdfacf9d6c6fbecf6fd993deca6fcf793baf5b3a8d1eca0d983b0b0b3efa8e39e961746816cd8f50e15bfb0d1c6a84eee0604ace1746816c474db9ee061528f46816cd2d3174ed0ab3ee6361a244d653bce8e2576cfd5c95ab93f81ec20dab7a4fbb636c048474b72d581805bd9fa6092edbdb1b1ba7de9d0db1bdfb86d8dcc80776c06ec0d6c6e72c6f2f4e88874fbd6fdc36e7d1d36ea1d3e1dedf333e982747412686145bb82ca6ded8d8df565aea3d8853e34f4b63637336c4f07223b1d36f6c6c6fab2bdc38931ecddbfc7bfe96c6c6faa2b31268b76ff16b66acacc34a3c600f77730185a836faddbc01080d15eee60d3add6e3dd19e9de246fd0007c7ad8bdf6e8bbcbcf4cf5b145af3ba5ea3e6f2f3d357a2f4ed6a27f4185f3ee76e16fa3f0f536c6e8f736b47e907e3d16d6967b3a9ebaab7b3de3e6fc5bb79c9e7bc9f7bbd41e80e7636e05585ef 0xb0145a6d86d8d8deab13c1276e6e209b1b9bd6a236373ee63619cbbd79d7fb2c345d653a38c2c12286c6fcee3e8be1515175fc2d175fc2ebd3fa15e58fbbf4ab33faf72b4f0178d4f531de77a715debe6c6e5110a90ed337dbdb1b1bdd4d12973a3d947699beded8d8ddda0a92683a3c71b3714f8b13b34d0ec778f9b0ebbf7a8dba3bcf79e948c4b63776ed688a069d311a7cd1de7bcf154fb2ce9a6d52d8d8dea8d400f73b29bf468136eed36fec88dea7d963637dd998bc99c59d79d7fb236c6f54711a7dea7d78d8f6f0fafb778eb75449cf77e753f6671ede803115eef8abfd06eaff7b4ffd0d95ab93f90820dd3449f77723c189e56ca6ded8d8dec7b564f39fb74f0f794cad6a0e8a6ded8d8df9ea1274dbdb1b1bd8f6ad5f67c1a3c08224cfaf3aff659d91b7756a3c7ca829bf8fab195f8ac138b010e41e3e5138ff67f43e56ae4fe38c2c060836ad3ec4917594ef745b637de53c10dbbe56c6e6f6a2fba2db1bf3d47a2f476c6f5e7dd16527b0b1274f3c14b7b220693ea59d447b82ea09f3b5fd4b3bab3eeabfc838351e82f5771bfc9fe81cad5c9fc7f2bc5101345e4b21297bf50a56ae483154870a5ce0b978e7985271d179dbabdf7bba2f3af7745e75eefb676b8462c88e0b84a116c6e89e3f166dff897f1d0fc50fc47c91a50929128aa95743c7c742b09590af21fafaf8a103dbedcb65087a57a56508aa) (branch 35 0x57a5642d9adda5b1ba75fa5fefe1570fd7c3cd5d5a9ba8c819886b5e0dc83d506df4f77bcc83da0cd23fdf9a2c3f207086edf6ce473ae42c55d954d23fdfc7e483d6f3f7aa8ad220781096e5b227da72f3f8fc879abb6af57f41f2a7fb4b4b6379fa2b9d858f4a1f12fe73077f3ffbfdff0ffef54989979fc7e43c83d79153fda5a5b1bf54dd06fe5fffeffac01fc88e2fa25fc7e43c82ff69696c6fb25b3c3df873fd1c377fb8b09d8a1bf97eca3bbc6f76b6c6fa1745bf8762d2d8dece73436947be830686fe34b623e5d9cdbe2ce6763c4ece1db9bfefdfdb1bdd1c42384702a2276286fe7fff7aa76514150fafbfd60f765e7bde6dc83bf9b2b03696c6fb2afac1deafb30763c507ad28f86dda41a7fb905a5b0f67b76c6fb8a736937f0dbef1f40ad8dffac3ce2e0f77b191ddec01f37b011dd94b8f9bc45c5730a3bbc6495c782a762e5be41bb98cefc67f467f3fceff1afdf47ecf9efe4a77dff3ffe61ed2dbc65b2320f34e423fda5a5b1bf54d6bf5774641d8feff3ffff73fff03f903bfda5a5b1bf3e1ff1a7613f70eff69696c6e28d61d88381ffbdbadcd0faa1b4b769b3c343df873fd1c484dce1dbbfdca77cdf5b1becacfff0d18d3b09d9b4b637df4bf86d2d8df66ab30763b3876fdfd1f0dbff1a17c73f08e37fa246ec4da5bf77eca288e074b83b8a8908d2d8dcff7f9fdc1f6f1f4456ffef3846b0ef602 (branch 36 0x3bbd81dd91f11dde22d9d179c59fd1dde2208688e21bff674fdae33c63bdcf63f78e5164190703951ed2c1903b38be6efcc1e1c21b3fda5a5b1b91dc641ceecebfcef7f0121833fc19d36d5f54afc39b77fb4b4b637aeaeae2902763eee5d9f8dfcd94537d957e81d17ff3749d9efa34821291bb1c717676504057692438fb2a8dc543731788effad2f4447888cece8f62fcef6073bf9fb33fc93fbd5275d15746dc4bf8d8dc91feff3e279ffb3a3df2d2d8dd1923b36d9d1faa7ab2f83437e4da5b1bf3e1ffff6448d2d8df66adc44ee16cf0d0da4d0faa1fdb8a5a5b1b9fe0cee0fb78f9b1bf3251fed9ff8ff788aba32480931437fbf27b3a187437fbf3ddfc6f8b143193cb74304a1c7ee7ee4d8fe59c4df3bf92d8ee308f7ac5ddf0ee6e38194c8e7199ce7e52e72c51f3f29def34b99b77642c8ec8fbfdfcefe6ca2b9fe1647647dfefe6ca2b61125a16ed840a064a0ddd489d8ea276449bc4887b0c55d7fc17c05a5b1baca225e4d52126dda5b084cdbb4b63747766d7c12a4bc9b76fb94d9cec95cd5211a5bf0589a5e4d5211b1b8cb41cdbb637bbbba392225c978d8de6dfab0d2f269b491943ea86ffd8e8cf76e334bf2bcd5212471b1bf3557f763a991ee7dac5f15d182fb9b2d3bfdf777eec69f73fea7581ae33ec1ffb6f7f5dce3583c67fd0f1929ebeed4a7813653fdcfab5a7fbd8e2dbb9ff7b08b6b3363b 0x3a4d6055f48cb2bd667e90a6899b732bfce3b621e40d8ec1e5bda5a5b1b8b4c0c7b5c7b5c6e0d3dccaf1da4b36e6ef62dd39da870ab345ee4b4b980fb92dc5ab3ee486d3d27b995d8bda64ed50dd39ba4f739d6fb2e83be9ee5b559fd8763d363d2b345ebcefbdf5a5b343511d36e6df174edfd788e1a4e498f135e98c3b707abff268bdcc6cd93b9b868bdcce8d87b995ca8d87b9ceecfe26d8f7dede3dbfb3aca4539aab33bc577a9e290244b637d9b23a6d2d8df6747f49b4b6373b676424d8df64249ef7abdb936f6bef53025b1becd7b21233d9093cacd17af04f7d696c474faf1bdfd36fb39dbb770e8f2a79edabec3b7f5e34d5f4eebd567d78d9b6e228faf0fb985f009ecfa2ec34ebdddb1bfe2309492004459e3ef41863bb1fcb7f6d8dfd3ecff84f6448d2d8dc1a60634b662c4ced9fc02778f9b1bf3de77783153d8fe5a0deb906ea509410683754731bd796a86faaa88e9ecbcb67c61f96c6fb36aad76ee8cfe9b34f5f4a34eca8dbb4acd17af3b3f62d2d9aa686d27b1fcb7aff63135363776ea6755bf60f0553091f61c1e960d103bea9b1b9b637069b4b662c4ced9fc065b030737a0c026c0d3d5ec25f847d6daa1becd5583e9f7359f5e6e764d2d9ecc5d36938a9b13e930da78f87daacc5edcb49ebfcfad2254d247dea63bbab9f3b6522c4526dd203c7c1dfe3de4945e75179d7bba7d176f275177627))) (branch 40 (branch 38 0x79dff81247bdced7a2ec3cd5eee913a6deb33caf37ade95cc77af3b6f129ef214d29e1db3dcc219cfc897ab4b7474faf1becdb673b7a0f345edbdba79f4563cefec097b5df5fdcf6468838364e906e68eb33ca937acb4c9ebc9bf81c752a1f5f88af611d933791eee269b3b6f6c57d484102d663f0c4df2bca9cefeec7f7f71fd96998ed17d4cd8dfb4df293128c7e18dca6ce769112018ff68316a4c4a5598625edde8649894e3f117ab6278733f07c7e1869499a7599e2b96e6f8191367e30edf6cfe29bf1d5cb7f21a50eb61f0d0a73f8f3f97fcb362b95cbb8ffd97f83475e7f29def379f97f2e048f6217beec8c71ed2d99cf3c6aef9517711fb2f378b1f9659a8bb88fef0f4d3ae9ec0b364afdabf6d8ff7f1f97ca20a4d9d5b2dcb644cd92bf6afdb648afe3f2c5696c6f266609c9a157e2789efbb5dae1657dafbd3fdfc7e5f288296e5b22657dafbb48afe3f2c5696c6fb25dc2f0ae08a21bf2e62fcbfd158ad2d8df7d5d7ef190686fe6f71b4b637ad7df63238ff95e69b77f843c485e117a5c9dcc5516bb77f05d9e770ff7163f3d9f3dd0b4ae315a5b1bea22fff8926fe2222dc4aeedd9ec5696c6ee11036c6e67f60923f82fec5696c6eff06925794a4a4eda7fc126696fa553a3ae5c2eb7ea845e378515d9e8885b7117b98758ffede7018fecac77163b895168b74324776245a5a5b1bf54ffa7b89162b4b6 (branch 39 0x37dcd2c583416fb9a5ef3d43757e0a01e2ff7665ad2d8dff94e1b4b637f9c343dc7e34b637dcaaa9437c4e9bc9e3d763ce3fffda5b1b9a2f733bb3fb79dc1f363d149e22a23dedcfc3dbb7b01b31dfcc52754a2d8965138ab66e247d116c6fba25f8e9bca5958ad2d8df6c58183dcec98ad3b27bfa6df64ca6d5bf57069e2943c7696cd953e99d34db9b49a2f726ccfef4bde315b1bb155d8fbe765807b3e1a5ca5e46f12834b61a5ca5e34b6371bca69729791bb4b72229731bb7720d2e52f1bd4cffa69791bc4a0dce376f5ddb99df517aa7ab0d2f247da4bc9bcd767bfa752fa06c6e97897e068ddb1ba211eb9d3ab4d2ac3e4b98f17fef03717c73a9cbcbc8e106b7eab1136f6d9db3b4f0dc6c2748be93303b703eff1c6a9e8d8a75ec2bcd3989acbc4c981edb6deab00f605222c9989ac4d2c0fae46013758138a667b67b1ea6948624db996a0b637f6034c0c696cd953e2c4cc096c59a1ee65bd73d79df7beb4b66af41a727d79f3ca386ee74fe796ffe9a2a386fb36aecdccecf6f8b9a4f732debc6cc7ec8932c66dccd371f538d85f9a399ecd34797f4e849761ea472678bab7311cd8c8e9f725bf8a8ba64220743fc1b16152379333d5d3cd112655faf009ecb1bfe28585a89424cc8b3b08ae8f5385ebceab7fb38569ed89d5273a5b78be9fc75587c9624cc8b208ae8733afc3b103ebedd32a73874e643bb29c1 0xbb5e457350bea5341ee97350bbd7e3c5ffd41b19ba4ccf458b257820de6f22fc94173af74edbc2f6fe2dcef17e4d651505e7ff7e4fc9ffdc5f4507658359feaf021e136ca53247d29291f734699d1d156ac7f0d021a9cfc5ad06309b1c5b9848e83184db3f86810fe529654b944b5f899b679427661122fe266d9e413b55fe1b043ff0d021e94229470968af630ab669cf1df943491610fb8362b6377c7f02d218c36c07bd03939d8f40c7cedc24bf3d375e943e9babf37e64e6e1426c36c7e6f9437cb8bc1fbfb3c5618522b5aac7417b0945696c3aa0882bb92d2d9d26c36c4ca7f287f67a5869060219e936e8fbdcfb280d4469fbfb3d3e2f8aff7ca0d3aa0c56fa579b9c0ba54ae950fb230fcbef79e385d4197f97fca52fe95269ce39a0803696c4be96516774f21dfc9985e94e52c697363eb9e1bf3ecf4eae3349cc7ce9ebcc519e7d3a2a4dd86d2d9d1c1343d9e2f86ff7f1f2be3ee709dcea856e315a5be8dc68bd7fae7acbb2fcac5fcbfe53f91586c5696c6f56aaf2a8eafd6fa265ed57dbf69ec5bdb4f4709573fa4f90c0edc0ffdfaf6d5c12f4cab039b177f8a7c86e2d9e99572673d2e4c076e07adf4efefc38d8adf49afcf7e2da1f6073e2d57473a994cd87b105fe9c8b046de88d2aea393327f5cd3e4b873830a0cda5eaaa6e3bb57607a707a531a66d9ecb34c0ceaaa383eb2f5e63f6abd6addbc94c62)) (branch 41 0xc9a38416fd32accf4bd731531a729e70e04bf41e3f4a7dec3b4b637d1963fd13e55d472667a4ae41e3ec4597a549be3ee63674caba8e164cc9fcf3b3ba0a5cb5c2da3696ff8e8745b9570b2664f2ff6055a8e4c2f5cda3ed7d1ddabb68f3bd38c7e8e873eb9ea88b7d4aa601b72decd386f672617acad9d10e55d470b26647603a225ff1b073cc8583e8d49a15181801401e87f436e5a5b46f683e68b83591ef73bcee8a86ce747bcf777ba5ee281ea0b761b15b1b84d45d116df6cda5e4ef21f29eda58362b4b7abff9ee4a4e490a53c9125324892929224a1ade4c4767d8428effd20b4b47f1ff6ea87ac6196ce1ddf865483b7dfd3e2a27ff31b2974bcad84896ffc69a97f4a974b2ee3bf1d2fe952f8d6bb9f4a97fc163b85ee300c574bbf8b4c3d3209d862b4b63785933baec997fc762e3f739e906fb15a5b1be94bbcae25829b0824bfdfed8dfe74bfeb0217fb15a5b1befa6faac8569ec91b7fb1758a68e8dd8a2858307c7cd16b1913fd8adf583d43f7d8f58e51a5bb494bd2e2cff62b77fbd08188258a7e76d945f31544497fe8fb1c500ee629d9da77b41986c6fa017fd53d4c614c412d44dbd9862b4b637df6f825ba41a7bf1fd93bffa98be0d25ffa392d417fb4b637d92eb05b34f581f1f5cb30c53d6148cc315beb0a3d1a8dbb1437f312fb1342b6019dcd97586224bfc094b619862b7ea9ea2f531853129 (branch 42 0x2c56c6fbec0c1e8fb2d9ec91f6ba1d5ecd3d18f8194b61a75851e8d47b2a36ed24504cab7d89a1dd94b612ca978cc315bf612a9ea2ea62afa265ed63b7ec571d8bccd2cfe93eb2b30dd98ffbda8904bbe0fb7f82f32a8c096ec578f717859d3b01fcc7bd9a7d6c3769661e23c0f854ec1f5958add98eb39799a1562164cfeb1b4a55e3b421562164cfe17da92df27acaf322d5885933faae53f8ee8c250de14e378ee3794bfa54af8696c7ed2ff90dbc95f0d2c696ed7727b99decdd8ad2d8de25cbb2d27faf29c631bdf73f87a2dc6ceb15a5b1beb82eb697794582f718d7722d6322675986f874bfeb1ca330d2d8df7d1a5980e51e311d7af87e94b752d866186df522ffaa7a9db92138c25b0c3696c6fb136df6c12f74835f7e46ffea75a565fe2d4b612c6ceb30d3a057fd4c7c4c4e04d098fb3ad2ddd829b187f1a5bebb62a6963661bb0ead953d5df55957d132f6dddbf6db76d82c84dd05ca2761ff79bda1f04bbe0f9a7adc86e413dcababb0b1ecfe58b3930b188eb3acc798f9774b6d810778fd93eeeb76fdb69375375394f1a559826e8421a8a26472c30b0c4c61a4f639ece7b2a4d84c2c1a50f224e0e6a94febd25ff53b05229634e94cd353db530da5b1bc27072664fc3d270729c53b244f79136c4ba598696c6fad17465d92ee177955f8e0e5296c258d98696cea9eaa9d43ea63aa9769c1ca5becdb72d8a0 (0xe5296c258da74a5d197582bded27071894a58da9661b3a98ea770a7071894a58d986cdcb6fb1c612c756babd6d6a1d52553b5bf57d17b1aedfb6769ec3ed704658d5699108393336b2344ca911c1c9993f6ac5a6160e3b296dcd4b3ac362b4b6374a1b439c2c61aa36e6a59d6618ade0b8ec62164cc9def9c2c61aa36e6a59869ea9ea1f531d4ef5546ed3537aeba91ae92af2b62ae6b51ef9cf0adb9a96759862a75137536131a72de4a50c8b39925aa36e6a59d66186d2d92a4dd164620e1b4998731aa36e6a59d661a6b1aa7f54d5b7538d6055fad4398db9a96759861b61659d8ddafb6e6a59d66186c56ced0a94515fefcbe57c7f86210fe42b919e50f932cfd616b66aaeb5ea0d5dad35a95bf57c <<< 1912)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x7c7b7667120f0c0b0703780e0ace7acd65cccb0804ca19c975c874c7c6c5c479c3c26dc1c0bf77706bbe5b7dbdbc2f4bbbba7173b9b864b74fb62bb5726ab4576fb31eb2231fb169b0531c684e282a52af54ae501b4c4d51adacabaaa924a820252163a762a6222661a5a4a327565855296ea26ca1a05c9f9e9d17599c9b9a991d98979695943093929190185a8f8e8d8c8b8a6089885d87868584838281, 0x60342b59562d215be24457e1614e2e43254846e001583b2f51635a5020552adf025e29543017de2c1e53dddc0b4d3e0e1adb16143511da07620f52d933d836043f39103d3cd74a0c0a455f28261bd6403ad5d44232d3d2184f31244b411d1915d15c224c475dd0cfcecdcccbcac9c8c70d37c6c5c4c303c209c1c01c1f2349bfbebdbcbbba38b9b8b7b6b5b4b312b2b108b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e279d139c9b9a9905989706969594939291908f8e008d8c8b8a898887868584838281, 0xb130c8f040506070d8e8d008c010212038b8a8988878611850e10840f838281, 0x2b262524a2a10c23a0109f22179e9d9c13211a0e9b042006149a1c990b0998971f960f11150a08951d949392191b911e0d908f8e05078d8c8b8a898887860203858401838281, 0x20103850484830582060081, 0x1a517f0981a20751591f10c1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 49 (branch 24 (branch 12 (branch 6 (branch 3 (branch 1 0x7d37d203801e504570151c1b7d03c0e840ea13020ab1142f42c1e8336b202c03e01f0580de3ef06f838759e7c305e18c8f06f99be33603a41621a83f8c7c8e21ad9aa116ff3eb7dc4955ebd1826d64ddfa3fac07ebc286719a15085b7c8b843064dd0b832a19cb7af311a0ba6e9bb59de23754e1c71c896f91ddebef8e3dabfb2accc1087c9d50086d0614908cf94306f817afbba223ea48bff5eb1460bb5560a3af6cc9a06786395dbbd72fadea8fbdd215cdbf4182b9419522d72cc491ebd5253d7206d3e78ac6cdb662fd2eba83d7ba931ea7f5eb878cac09f81043304fe9f526b3a87dac2f547ee5dcba33b549cc622c8f660b3a149e6af41fde37a9fcb41641676eca7315010a27a90aeddec0df5d8314c3db1be2a8c016575aaa1decb3b0dfd507af56575aa2cec322ec5522f88503d59c1ee643b5bc7a41549ac67f7babb9b5e8145ea41a8b87161e53d3e67158cd0b9871adc4ff58217021647e86b5915cd593bd72dfad83ed084350ed473327eeaae6a741ffd6d8457ae69e30fa7d1679e90f5e462336d9b9a10aaef19439f45e5b64cd93391664e2145ab27ae586ac2c34503b0b26aeb2a021722e9a51cabd09d6e67ace8c5e713f9c3c5f52fd6c062993bd70706c8a865b194ce0aeb995d48b5da079b8b59b068526fc6c05fff506b75c96388a649afcdae24609622865659de2dcb9fbdc4272497c7c7d0585cb (branch 2 0x32efac9bd5e20a7253603b04ff8bfa8cde581b653f8f20319b837b72e4182e0062582ce2ddc31ccabd0865dc9f182ec140344c865f7d1f33a19583b12608aa7fab9bf01e81f735709cb864fabb0cd99043050ae575b9bef996ed0c24ed3141bc8b89361f246337d4bd95c5447c27206fcb376105e42bd859d50673558cdd5af3b7dadcfc232fafcbcc4b20314f851d7a3879d9b78b6f0763fc138cdf6f7c8de4d7cabc89aa206c897e47896562c40e72a1da18a05ba75e4f7b8ae9f744cdbbc1bafdd76f62f72b9b89a417d6c033107410384eb66a82bf3eb682f8c3f7bd783031ac8efd1faf0698683820fdf220108993742e0ca84b11af31130ba6e9bb59371141c55c36f916debefa1736310a1f9fb29cce6864cf91a06f817afbb8da873febd623a10f6d53828ebd037d98618abd73556f51fdee80a41cb1d062b72830715aeacc421ebd521bd72fad3e78aca191ff441ebdd48aaf53f02466733fa7d48ecc23efaa3f7054ba3302921954673668925eb9b5b4fea9f45ef5c3bf75417245acdb4946aced58a0889f0f606faec792ec3e5de298c2cc7cb5343bd966efe98c2f4d9f02cbcd1e66ed9058a64da88413d39c54732167a4153daa47f7ba83903d028bd43150438b0f25e9f338a8e5398713dcb7eb042004290fd0d4f07b9aabaf5c47ad8a968413a85ab24caef74d721741ffd5180f7ae6878c3e9f459e7a1ad7 0x8748ca19bc4135bd719439f45e5bb0cec322ecae881e6a91eab61ab082d0d0ec361aacc8e10ab2f4687b202f4195bc3d4b462bb96f9c3c4352c560861b926eb8383b05304b15af16a1c66f12cd630f048b59826834e86e3600ffea0d6fa920f10dc917e40e24605e6def16e5e7bdc4633297c7c7c6f3577d647abc500ecb9761d85bf887a8c132c0db36f8ef67744d586138bf8960062ddc41c5b7a1fc1527c620301c1a26695f7d0f24b1261035d5fab82780f431b827a85c8b27d5bb66cc91715b16ae9eb704ef98b6d0c70ed0c1cde0fc49b0f7857d8bdce2b7c6b2fafcb376108e4edec2ceba13374ebc9afb7b8af8966aafc5cc4b2de29f0a393ce543a05b0448377fdec5c5ef22fa6f7d35440d86fc4b12c80c58820e887541c5bef75dbc9efabbe8616ef9df6b7bd5e0dd17935c4bc0d8b601ccfc23e125fe20824828b354dccee6e81e68a67e0ff082ff09041049621bbe772783e2d808636311621223f90510596486e188beaaa25e9104580963621467e17f0c2ff200830834b20b7113557917807a68b60258ff20a20b2c90dc45f543f84413602bf20b20c2c806e6aaf205e2c1333742b872b77ce6aab99ff5fc82882cb24377d51f220a82666e8370ff9059061640377ce09bc8f20cad20f6d8d88e17b4e5ec1eb053e285979c0cab886ccc3ffea38e6720861a838c0f0c43e22c202b13d5418cdb212adf75b9)) (branch 4 0xbda189b6d8799caf89b0cf2dbb0851866c2dd68cccef26f8866f8a7c38e802ff33922f7d7b13720c20e2ccef12f5376e48bc1bdbbc03a178b4865af6de3900186a0e303c310f88faa8499b6427d6e6f68628db61e58f8a65b7610ab0b75b066f5f10cdf14f871d262ff202f7d74e9b90610716f12f626edde0dedde00f0ca95cf7871fc834838b376ef0556403c19eae06c8b38341c2ce1d0fbf43a21ccb9868bac1333796fe23f122ff20cde5b92620d20e2cddb96ef7d7834ea51c372c0719f887c44bfc833797c41a41c59bb77b7782386d4ae07499f887c44bfcbe2112122c93377b77beefc535fd083a23ccf1de0039f90ee4e0fcb9868be30c496b7dfd3ea8b13c4e5e877d16e61d8e9f3267ffcaf6d33ffe5fd6b7d593569b97d24d288510ad68859a2e55adf553e5f4546d6b4ca74abd85a44edb1350c507db5902e6f7c28acbbe8b3e1ecfea56cfdbf94bf95b2ad6c553a5889cdad53a277715f5732f6d9012fa583781ede28de0776bdbc521672c806e917a94dce25f4b0dbdefab6f7164037d751e318ae66a9f2025f377bea7df56faea5178b2fa587bccb77beeba95ccc832f95c9c28f387a70b20ad21b6d88fcb11fb20249a270422ab112be6e0a4bc2fa7e0ef81dc87926f8c90d5674cc4ff8dfc70bfc935f43158868870b24d79d8acdc4fbedefa1a89f3f425c618ba19306831bf8e7aa8759db90f75b93b (branch 5 0x6863edb61e2df8fe6ddd8480c36f55a66f7af8de4ee29f1938797fbab5f57274864870b7d0dd6c566ee9f7dbde74f17c570667d4bdf90d10d964ecdbb77d0aac4f3c5fd5ee7119727067d4afe46b9977d5eef99fe4ecd090d10d964ecdbb77d0d3a9704de67e33f1a2ff34243443659b76ef3b7d0bc3352ba353f90d90e162b377dbb9385fc86c870b159bbedfb8de2bdbed9b979ef32adf59c2bdbedabb97b9c736e86fc8e7322e45cbbe65c9c7c762b21e21f6a0120ad55abab8ad16b6b51f7bd771df537b5dcc4f8adfb47bd6daed6b7a43ce6627b9e65ba752b1bb62b367f158e27b7d7528bc573313e2b3de65bea3952bb993aaaf4e1627c1ef0faae2022f3bce2c20804211178669f11610fca24848b3513eb6d6ccccd32ce0afa33085f47908bfcd5c8534cb382a651201239642994dc8534c1578b7d5f940f50084b4f88a50ed357116d35ba7199a60afa2fd18bfcd39023948a48c48e590a6537214d371578a1211a2d2876dd38cfd17e8c5fe69c814d48a43048659a5bb8abc0f7e280d3b6e9df8e2b8a0063ca1ce44e10ccd3f0ffa297f90334c1448648a5829b9037897d2e87d4a2060cfd0fe8a5fe0a2452462c8adc81be9b8af3e9051133f18fa197f9a490c914b0537781be9eff51782f4d7f01430be726ae7990bd5e2ed6dde2b67a1abe9171cb16d28d6e6d719a8a628223eb8e6ae28b7b35091eaa89f5d 0xa72ecbdf48917f9166d60a9964904925bad9160a9a8dc8b36b7cbaadf28bebe91b22da522dac5711adadc82c8593322fd25865fd2a6597f99721892892cb32e4580b732efa97860a458b6946b4cfd23e925fe459a8492494590cdc8b7cbbea2c5b4a35a3fbddf99fa42496fe94d4b194931f2e5fad62d416e4590c49492eb16b76498d4d2ad64a5db6b58acea320c8b7cbbc305c58b6946b7d729c99fa4308bf49914bfc8b350924928b22c866e45be5df51ee05345ebe1ff2462482ccb6ef147951237e49049259a8ddf2d69da16f921678c248f58b6949b78a566af5ee29672b5c79980fc73e3a5fe6a48680c1e43a4965bad80b7352435d5ae3eb00f7d0e45b48edb62c6c52716e2667e94c07fd2e0f2ff07c0492c930b75b07cbb6e0f9a9786b82ef162d33f1dfa497f9a8492494590cddc7df5162d7877162752936d8b1f54ab7f9a921892892cb789016e6a5e19dd4b13bf24924a2c866efa9e7df589d4edfc924928b219bbea28fa924c4ea52adb1fc92c930b7892edb90d707b87fafae45ae64de0a778a378152545b75add3a958ffb16dde2b6adf5d4ae65557d7162da76d8d4571faec88287ab16cd2212cd5dc86997cef945beaef972edbbe980d74f9fac5bf90392396fab994ddf30b881e2dfc91c930b7d5cbb6ef947f02fbdabbf17f3e456c2fac5b34ba8f6b3a7fbe999448e4985beaef972edbbe556d8fc5))) (branch 9 (branch 7 0x8b669fc91c930b7d5df2e5db77caefc5fe99a2b67fd23c5b34884cfc934938b7d5df2e24ddf4cbbbc97748f59a444de03781569d4b34bb9bc26d5dc88b7d752cdac05c9c2df4ac5b32fba0ab04cbe8b669913fbd8bd9b45337c4b3438b2b2259d35b1e43bd6098b5cdb5b97f7806de14c58265f0b96faea3c6b160997d7806eb63aea5178b04b75d0f5e05f7b505f3f5053459045cde005951641bc0285f58265f4d3f9d3b74f6ef7d7d2e70f0cc58265f377be41b04b62f160997cdd601efac1316b6e715b778b16b6b357d787fd60997d16cd2ddf4bbc58b5baee1716099a6446faf1650bf58265f4d3227eddefafa5ce05c5826446f20ddd78b2444e83d5648589cf6a5922272c132fa2d9a66d7a0197942dd0c58c3857d71dbdf9df8c43648101c787a845e91098b7b8a28545ea170e2c3c33a7cce23438ee848004208fd0d0aba17ae5f5a108ea446743dd21c91d03dabe96f5c91c61f4fb923881679e9335e919be676a4235056b20fa2f19045b92384eb713ad7bacead0af188413515341f80f4eb1a9e1d802d50652109d36a690528d648f4dd18a4e6af9c3d03529d57034f0e0c8041298a8c240b559924ab55f0e2d6570d27f1b09dffd41ac5ce23389f89182ec240b724bdee29a7c7d3d848aa7fabc540e4e0ec357f15f50d40653b8e48bdf45f0c472c6259798b771454c1561218241a87d49848ccbc49849553 (branch 8 0xbd5f491ab582cafa4dac8aead9bc0d00ebb897ec2f1b0f245c1b8e9abfa030918beec24b612182fd7566648bec5d72f25f4ccac4b2c629f133accecb6c183fc9178574fbde5c19441b91312c5dc5883ce1f122c917d0dc5ee9d7d5c88ddf7bed6f3b7bebddde0f60b56c06b10e41e388eb66a84ff3eb68538c3f7bd783055ad8efd1faf0b98686421adf23a120193742e0ca9072fb5e6284174dd376bb5e2883a43912df297bd7df4986d36143f3f672d9dd2719f29e0df02f5f7750528ffd7ac548253dae5851d7a06fb30c3487ae55bd5537baaa95b2cfa0c5de50628ab51c62b8f5ea961eb9abb4f9e2b37ccde7d647af752d2bd4fc096d9dcfe9f52e32007df547ee6465d19924bac82ceecc225e7ae4769fd53e8bdeb877eeaace58b591e97cd598d8ab089f0f606faec798161f2ef160b0b98f96b083bd966ebf60b0176cf8165e6a9b37566e8c5832310ac7b0dc05cc92de9056235b59fdeec5724ba0517a936b740e2c3cc0d3e67163642730e85b83fd6087408638fd0d91978e6acb7ae5f7ad80da108ea4baded997dd84e00741ffd92c2f1eb8b9c61f4fa2cf3d27ebca4466f99b5211a8bf19439f45e5aaacaab2a5996214dac73d9561ab04f68b8760aad65b392219505cd29e275e856b6a3d8fa3198e0fe70f1dd4cdaa7862f9b5eb8382aa53107176f16a5166d499d5940f208b594f342e75c5c6c2e9ffa835 0xb8b313f88be58bf24b12305317ef16e5abdee29b8a0be3e3ea183afad8f578aa9db49750ec07fc77d46419606d91fc77b9defa0e0c4736d8962be2ddc75cd8bd2a66464f8c5561921ace49d7df58cbde24c24aa3bd5c83c07a4ddc83d42e5949f56eacdcc96b17716ac9fadc83be66c5a1a89cb9325bcbcc49b0f700baadf5c5dfa7e6aefcb9bb090312bd85ceab866f977dadd7ef91fa0e55f82dc4b07e29f133aece04e926c1820dd7fbd9dd4dec5e4f7d5ca20dc897e5af12c4ec5883ced09d0a6496f3b79771ae3aeb922377def1dc5ee9f7bebed6f05e0df41ce87b6044cc89f13f8a17f960850854b139b9125f5eaf6070f8a1133f13f8a17f960850854b139bbd5ec3be9a0a9e27e853d7b5815636311622e23f90c90d16685b89d13ef3b582f750abb6c0bb1b11933f1af8e97f83c874900b356dc4f93b7d0dc7bd8abb6c0bb119fc868874b07b713efa1745fa687a17fcee0d0f479b21ab03bf920120966d5b83efab17e8764194ea0522b77a9abad1fd48120ca743697e4824845909bbd4837daa0dfa0a422446a4156b972cdb5aed6f0bca12aea234db0906a7ce38a5f74c38ec9bc453e207d3ec9d6d3b7bfa09e9569df278e65c4834f4a062886a5f53aaefaa9519bc4aac8b86acdb61e65c4a47f56cbc7612bb0bcac66659dc77d4b17f14fa81db05fe65c4ae2f7008be4a04a6599775dbc705db96712bae5e)) (branch 10 0xf2ebeea262f6481d938d38c34f4a062886a5f53f552a33784abd6e2fda1ab36d8791fd5b2f1d84aec2f2b199895c77d4b17f14fa81db05fee2f7008be4a04a65baede382edccb895d72f7975f19a969bdbdfa75f7e76f5065c8044e7648e38fdc66ec9ddfa53c9ea6cf4e066f507a87abaa3ccad577ea5fc5d9784a44a658bb05dbbde25233f534a82647d55aac3295f2e5f575ac6dc1c4aa75c64acd582ad64f236d59d8a805c5ee3929d899faa2551323eacd57194af972fac2d401b9192b1d7192bb564ab5b9c006d591d593df62f1bca952baabccff0712a92b1646ddc72bdbedfe5255372f3de65b577ccf1c1c2aafad34756da55fc358bae964724edc004a3615beae960965ab455ac75c8c8e5cdb5a805e4eefba7d7b5ad57cfe256a6d2afff92c12c965cdb801793f757c5372f1fbedbdbedbb3856face1556005334ede229d7dbdbbabfad36c62fc1dfb66f03bb5ede292c58c1cd9fc5b18bedf6d4adf5d4a2f16c62fc1cf7996faea59b0af4e157b458aac5f801dbd97b2a653f3fd50efc7e7a98f4b0336d3f77e12aab4abb591e79d966da76b1bdda77c9796b7b67b7a08fc14fb9ccf96a001adcb987973965f5b25cad919801323f5dfaf17f973ba84164970978b2e77b282cb7002646fb4ba85617957f4b5d96c7186b8974c5e0d7fec0f553059b88985d6e6d2d0d86db61e5afec3cb89d84c4617156d66659 (branch 11 0x5ef7f5fcda629f5d3aea5fef74b8b66d09749805b8b37b5cba372caea17b8afb419c5a6df6336072bec795bc57571ecbb6d3b8b3d978d03cda7d7497ccc5082cfd81f6097fbdc52ea4be4c12df692eadc5082cdee97b89dd57485d4bd938765cef95b8945019efad33aa7d19db7b8ede3a99d0cd4b4dedefd3ad7b2771cbd973bf4ae91dcbb9a801ebdeaeafcbdce2c033ea57f2c1e65df335b8bf97497525f260965d25d5bbdc497f215e67ec04c11323ec26b0c652be5cbec45adadb97b2611d71930dac52ad76d2d6dab375a8b6f74bdefb6a57b8c667ec0fb04bfcba9304984597b6ef74bdd5ed4aeb027f2609308b2f6ddeebdd838af6fb66e5e7bccab7d670af6fb6aee5ee71cbaaf660e53f77fe585cc87b8b2ef99172ece0561cf66276a75bbafec597b4c6263b5904c95adeeaa65ee5a9b5add6a2daeda5d60b6f2d305d624bdc96bede65ee41665eff52b5844c3f5b6aab5bdb6bda18b0bb6da7716560b32d6bd987da9d7d98b94fcfd62faa066da7eefea003ababcac676f6638ebe044322f73f2b32eeda70f45d993d3a7f6aaa664b96a973fb27eca2ff2e73249944cb2c9714c946e5aa5ceeab7c9a8e0be967b3183b43fd8e4c83325fd93f6517fba99924c826516f6a992dc97755ba9178b7db15bcdb278648b9b61db36db366d8765bedb36c3b5f6c2fd797d98d8efcadc9698df63a641325aca2ad7262ab 0x6b5b55d4f6d4bf931c99058a5bbda86717b7b76f114cd3b7b53addd6bcb76af6f6ebe67b71d63ff9f6a7f4ffbce142c8b383d90af2b25dbe995b63cb0a71623307d96c599cb099b35843b3a6a3bd75d97bd76a37f2522bc1a6b2659338b15664c57834d6dc57bca7964faf2b2b8b2f8b30cfd9df6797f92914499e4d02cc992915e016efaeea299467ecb4cc1323e16d670ca57cb97d9eb5d6dc9041675c64ce6b40ab50335b6acabd546f29790f7029a2f1fe4164cb2c946ef207f4a2fe4164cb2c946ef2142cf18417ebcacbf4ccd7b6b2abd99d6d3b78b3ce16dc5a67ed061afed19acbfc579ae28c9e4cc267964a4d7145b9aee06eae3b2cd17b6db8b7f2621330b15dbb8b5e6262d86675675bfc579ac99c4cf2c578a2ddf5bba97cea534ccfe2b933099c59adbbab85e90535fc9984ce2cd6ddd5d55955ef93783f52661bc0b62daf2ddb62b555e3f5d8ae2b255e5f666076c52219d5d835aa876f7ddc86a97bbb8c5bc89ae6c3715e6baa9f299ebcba551a573ff2661334b066e6c450baba54ecb814fcfd9899a4ce6b3cab5519adb5aabdc60b8b4b31c5791dfc99a4ce2cd6dc57a75dc64ccfb3533899ed68156a0628b6b51afacfe05f7b57695542faf2e29759b68f9feea60c4cd26716f226b6ee3557c791629fc94099a5bc8833775f58a7ea099a4ce6b3caacc8aa8de44d6dad57ee30fccce1fcfe77e2f2ff1c)))) (branch 18 (branch 15 (branch 13 0x1fd79714baa13923620d9bfdd4c1899a4ce2de445f9adbb8d4f15d508709fe2f9281334b066eebf5164ffa50eccd114abacea847f2679340b79100b7069aeea34f17f2669338b35b771ab13c87e2fe4cd267166b6ee362bdc3245a70b3274fb88891dbde523b6f6f4e1664d33047af59ceb9fe56c81cff33e7d5ef79977d5f7946d79633314accd7b7b3bafb729fbdb7cfb3bf7a71d783cabdc1d590a0e80114c55fee0b7974c58df55d9787c02e0590a0e801ff69569955bb800497eb2141d148b9a76dc596ee38f6062c85074006ee3932e00362f1642839badd13025eee2c9ff590a0e8a5b4bd2137e78b14b7507acd1648ebc517eb2141d002298abfb771cb2ce59416feabda1505c85074008a667db8acae33b477e17a1bbe57b0381fc005389b67b7b0eb2afaf4ecb53c972eda6f54f2a8ccf755ec6e2b20605cd35daac56d79575c611c73e0ec46b7b1d848bce7e6cdf1e97b9b1458d8639a8f7aea36c881e979c6481ef6f594db0b8064dbbe0e7307a3300f47b5db71cda4db4550d9ac155338c6786d0fb4582ad547d54d2640934eb3fadcd7686d48aadb61e6da2acc87da8c368c36d805d84d561b461b66006b903336936d758fda19af14fb38e9c2ff36936d156f3eebd3593389a259b49b6ba8df2127b7156e35c0df5f6aa6bc574c648b78b34f8fb3bd5e2cf0ff687a86d903c7144367a6818d10da5f69b01a (branch 14 0xb3fd54cd66709a9558f5b806d0daadb61e2f7dab938ec26b309caaf19bebbe43ecec038a7da070c5feeab758df4100932499a5bcfbaf419bbed2ea37d7755e75dfbdc1e7c7f1ec5dfe54ce73c578c3134ba6324366fd9deaa67b231343adcda5a1b45b6c3c9ff68e0cec269301ab3ccdc0fd9b9b4c53eba72897fbebbce4da12e9338b755bcf9adbbd5c6bed0ff65fc84c974b368dde9ef4f2fe4264ba59b46ef4a289de7dcf73d129f07e1a17f294ab5a94dad6a50a27ea1ae966d1bcdbe39dd7754dca47efaa6e52556facd9566d3baefa9be4a3781ef5f1bc0af7af965362f547b29ef26dafeab369cc4d5b0ba3defefd2c99b1b135e2cd319c2de2cf3e3ed0f578b443fda5ea1b66738e6d22ac9e1b45348c6986d4fb55828d563eaa67b39026b557badc9cb436bb6d879a3f6bb0da6641d84d861b46190ae8999b48ab7037d07da19398a7da472897f9b48ab7d775eba69384ce267966d2eb1be8c516ee35e7dc0df58abbeae337931d9d48b069adbc978e3980faefddf2ddfabfb93656fbfd4dcc9b4fc5eab9e4e6d1ba717577d79b18649720f65c4d38a7fc72586cd4ce319e1b43ed1f553499024d3eb735da1b51b6c3c97321f6a601761355801ae40cc92bac7ed0cd78a7d9c74e17f92ef3eebd35931899c5ba8df2135b724ae35c0de5bc9b8bcd8c39f8a719b2660df677d9e5fe4b8a24cf26816016efaeea2e7a 0x117b33bfb7a38ccd7f677d9e5fe28933c9a05805bbebba8f3675eb0df873d9f8ae6e35fe4d0268964f6ee06b24f49ce68a67ed0fb44bfc9e4d1269164e3770379f7d6a338a7ce1eb24a28d322f3f1524b9ef582b3cd179f8ae7bd67a9a2f3f15cf7acaa8b93ceff3e45edae491fe861778ee6cfe285f00e47690f9c6670954b437b48e4390f71e68aa2b4a4769a3265562e34c0bc7334d34d4178ef8875ab6b9be4d562666422f7dadf6b97f93916332117a68934c9a85939320dc5ebe82eb1e6d2f51da6f6fd86a76d667ed5fb58bfc58cc84d0134c9a859906eebd7588bc52b63b4f15c6a073267ed5fb58bfcd013589ae59a2ddd7afa071abd11e9ac71dfea3dedf35ff97cf8a6b4f996dc6b9c0bce7e22b387b615577c41365d6d5bda5571b79ebbebaee7edcfe2c25c09b84dd2cd9e2c2086ef70e6d9f5b133f6e7dba5fe0826e9378b255bbdc2e232e22ed345fc97c9b859706ef71567bdf4be67edcfb74bfc104dd26f164ab77b85c4736e62d899fb77ede2ff2549bc4df2c876ee22f2ae377179e1e9afa267edefb7cbfc8726f9380b2fdbbcade1eb70be8bcdcc575bd6ff2549bc4df2c876ef2bcdbd52fe4df270165fb778771bf52d3ee1f76fc9c04e12c161bbdfd6547d575e51dbcf2f9ed7bccfe51fccfe4e037829de29edbcb1fedaf2c7aeede397e2b8151ef5ea70d8717671f86e4739758165a459b7165db)) (branch 16 0xea3b6971c471f938c9c858b36e2c25a5d659b727645fc9b44e22cb46eeb03f0cf8bf93689c45968ddd61df8b4fc7df24f915baa63fe9b54b89fc9c64e42c59b72d2eb2738b4dedaff271138cb164dded3bb8bd7966f01fe65ef32adab6bfaf2c7b623d5968e7a197b6b7271cfc40f5c9c75e73dae4e3bb895e6e3163626f9cf7f893e2697e6fbf9bebb95ece4f5b1eba87b50327c4cde43124a899b178b62dd61b9fd562697ede2b91fc5899b494dd566f7d79c49eda664bf6faf25f9ed0f5b0e4e7f37c93e266ee9b9f15bebceda85fa8bf5b189a5ffeddd353c5e72ab63cd15b54e51ed54643c58cb87eab61a6b2726ce64642cd193e26968e348e159d02bbc71ad3dbeec73f6e739762983e58e739a6e67dcf3f61ebb1dfa332ec73f63714d19919fa6f6f8f4dc3b06e1696b8e739eba84361795b2f5e7e6cdf3d4e1c6e0bedb2c86ceb9c95a0726f07a9b3cde79cd9cc07f79fac95b36dfc736079b3cb8487fb7c9cd58733257ee7fba0bfcd9e5c2f3326c9cc4e82cd9e5c2f0f26db92b79abccf66cabe5bc1dcf3f67267186df4e631ce1ba3ee9f553a999b275f5b933686ec6db0f02feecc9b7613b584dd42ccc95b857dd19338a7dcc70497fb845c324c93989d25bcd5c2e0437256f0f79bbccf3fe64485eabab5256e6479df3f7787f1e9f0bc3f173f9729b1f3feeb5eaf57261b6f41eb4ab2be7aad9f8ab6be63f5 (branch 17 0x5991e6b4ab16f3d5eaecb0e37c539e392b21c37327398e80dd3f753087f553ad90827675b935686ed6db0f256067ddb810ec2773008a8619b85fdd39358a7dce70517f92b21ee1370d9344e7275164ac87bcddc3204b7799b845e69cfe49885ea122b7e77843dbdebc5bee7aa7f90e4df273164cb7787cc9a0739798e7752d579957d5f5e4eb92adf59b2bdbeaacbceea5eaf592a6d9507ad2ae4a6536ad9fd573c9c956d7f557aabd46664acbcf3578c3524de31be1b9bee7f553a1999274f5b92b686ea6db0f027eeac997613ad84cd424cdc23ee6c95c53ede3a6cbfde6ae152549bc4e72de1ee13269bbde5e66f2af297ab917d0736f7633257edffb98bfc99273139cb269b92b787bccb9e596fa0ecdffcd07b46643fdbff7317f9324e6273964d37787bcce680723dbfeae39876fb9b883cfdc59d9fc9ce4e82c99936dde6b9f572cb3633f737dce5fe4d139c9d05936dde66f35da5e5fc9cc4e72c9a6ef335bc7bb7bc554e6be825e487cd00e57d07973fab8e81dbc6d2e9f76702ce03c9bfba09d466047dd7f7617fb84c0b27513b0b79b816dc08b855c25de2f37476167193709a1fee9275199374ebfbafeec2ff7098164ea27616e1102db9374ebb855c279ba2f789d3751ecea27675fe288dc6604c0afbabeeb2ff0289d64ec2c0b6ee1370aba89eeac54eb371f93b09da5818ddc2f9c8b9adcc67ecefbb0bfc0 0xb27613b4b031bbebb85bbe845e7edf93389d85816ddf5b9bc22677e4ec27696063770b5178bd5d9cc39e60adc0ba849f239345ed27e4ec27696063770be72a2fe4ec27696063770b5571d90d61d7719bafaa1605b9beb77dc885576702ce204b9beb1fedda75cf7ac7794bb379f8a73399c2539e63b49dfc539e29d8ed27691d81671ebc539e63b49cfc539973cc3b1cfc57af01cfc53b1cfc539e60648bcfc539e60f76aaf3b9f5df2efe2397eb8e4e38bc18ccb7ebaecbde73da73f78ff03e6009e24f22c0d81f302ddf01cdddeb965799fbc3ef12ff3004f127916605bb87df0182e4ae29fabd54cfde1f7897f98027893c8b302ddc3ef80e7c533f787de25fe6009e24f22cc0b770fbe039c8b9683719fbc3ef12ff3004f127916605bb87df01db7944f0fc9e24f22cc0b77c05435e7762f578f7ff27913ccb304ddf02e6a5c5ef6bf26a93c8b302ddd795e6abcbe7b5e79733f949e6b55eae05b519578e609357abca57cf88e731df1aad79f57a542bd42d7021ea189e5d79db5f79c53f6bda8b5fdef3089f04f96be8ab5c25713309310dad70745aeb86982985be1fbb0d571e618dd8ae0a064c27ed9beb92f2af679fab1c0c736b79024861b4f4e797ab1d704f3cde79819308db8f6f57acc2375c19ff563818de64ca675e28bf5379819309fb7db8b031b57994f5ec0dfd553b98ef68f582eb0325ad29b9e03cf05f))) (branch 21 (branch 19 0x4379e3cf4545961c9a53130330305e9bdbe7f39fb3938cd047c9b8edfc9a8f9acd1fca6f98aecfea71dbee4ca6f3f672676fb9edea71d7d8f53ca6b9ed5d9f0747c8b38efcedf34f254f5e57c767c80101b175f42f70edbcb0b83130d06f0797d8773db7967703936c95eb14fb5c49998898998afb798623efc9882b0c47f3113153164fc618827ecc41661e622626631b98898abcadf17cdbca887c79963ccb0efbc9452fb733ee7341dc87987fbf09fa6662befefbfcbfdf1931c4fd27f9661ef8b98e6e62af8dbe31cfe5cc8559f500f8b13e86fb2cc53730f9b140e42eafe4a84f82cc3b77d8c5dc73ba8ea9b948fdf55cc55beb365558bb4fa19699c00bb71428bcf751f53ed365cff6aa7ad2adcebb18af40e42eab62f55cf272e6e6193dbeb8ad35555cf267d58bab4ce0ffe0e4f04a2af6540021feb2c36097186c199b1f6630d8fbe26c1586c7f362ea130e4b8c3609f1360b362f739876e6c5d5eea07aa7abb1ea71f92c92e1628377b9e08377cb2d37f25925c2c506ef73737b6cd74af1cea95b54b37c1e60c7615725cd2fca5e7e4f30c02214fd2cdad3592ad5422836a3707425550cc1a7b307b34505be0e6c660c76be0c241f5753860c3676dc4d1699897d3beb85fe2812e1330b15dbba5750f29d8a2ae662842899fae7d985fe2b933099a58337750babb8b97bc4cced276f99fb37ece2ff3593389ba582 (branch 20 0x1bb8d7d7cf72f14cfd9bf6717f9ac99c4dd2c10ddc6bebb858bc5f2cd1da42b7067245ed2769d7e4cd267166b6ee3739a266fe4ce26e96086efad55c6777818ebb801d5bbd0cb35b9b89ddf78e5f30abb32e33ba83b494f5df314f5df31ea70ef9877cc73f15e61dc8bc823b49cfc573f14ef98aa4ef98f302d53ef3e004eb1ed013743b33b7e9bd725893712821c4ef5f3b7f26e9398b265bb88e7cc5e94c77eb4de7e23f26e9398b265bb88738bf93749cc5932ddc43922d379f88fc9ba4e62c996ee239cd306985aa4a7a73d73d78b54bafb266d52ea9d8b4f60c99b4fddf01de714f7b7d5374fa9ccbb386da4297bbdbe7daed5cf67663b30fb5daf9cac4bb7f9fb73e667dce683b973c205f766051e7fe53a545e7a9c566457360ce779c53463e33d4e29aebecc17999f73067250f393ed342872679cd36a9714e5981eccd1dfc5737e0ed9c529acb2182a379640e79ef36be27d6009f43ce7d4dbacdbbe0aa93379598b8a6627efd60330c5fdfd0698b2b019862ff834c5c5331331a4fe60330c593fe0d3165834c5cc7370698b989be32f8ded5403e85b61fbcdfc2b8cbe9e7ece4e4cfdfbf7f97f98dc14314c713fc8802cc6cc7b73137c65f1cefd6604cde57efafbf4bfcc613f49fc598d6ef89be33bf57fe78ad87d19be977d2e67efdfbf8bfcc4e0a454c692293e8b312ddf19715e7d94cfd17efa2ff3124fa27 0xe96631bb8abe27ba2faf38be9e7ec6f01bc1cf4979c37e7aadf5c55579c0b6fa60af28aacc0f67d0cd2a1e6860d6b8971fb26a74c574ded0cde566998cfb7bee56ff9a7008e52609cac3124fd9892cc4cc63731334de56f30137b57b394737e8acc5ed0cfdfdf7fb7fe014d4c713fd84c1101260b26263db9313197c6df1c3b979e5e7067efdfbf8bfcc693f89fe598e6ef8cbe36f6813f62bcdfc30057067efff9005fe63700a6a63c8802204b180ddf1d7c78f2f2f3833f7ffc802ff31e440110258c06ef8ebe3ef69cdff7967322fd6612f6856e9eaded3fc029a26813d4b308ddc0f7c579fb8664eb8c1fe0728f7eaffdfeb3022de717b4fe9686aded1b731edd56ea045ed38ab63d5ecd01eb0601e50cfdeac00bb7e404036256005d8fe01c030d931e4403002ed220601b12c038061a2301b80700c305f097c7baf5f5ec40033f207e4137fc609104c31e441cc79663e309b98fbb02ec1f38af620019f903f209bfe304882618f220e63cb31f184dcc7dd81760f9203a597b47690cfc81f9045fe304882220cb184ddd81760aa206f399323c7c824419108d214ab562461b6a3715465d58398a50661f68bb096f3998a1e2f383a47af67c001f4414fc8333183f209861fe424c395861ff9878c28c3220d861c8849872cc3c61b730f760dd84ebe317b10429c99f907f210bfc61910844296311b8c1bb0aec3f3eeaf62)) (branch 22 0x819f907f210bfc61910844296311b8c1bb0aec3f32e2f6833f20be4197f8c2220c8842c61b7760dd8416f78bda0cfc82f9065fe3088832210b186ddd8376105c5ec41033f20d8307e42460958307f8c18c3221183048858c12c60c62371837615d86e4888233f20fe4217f8c322108852c62377615d86ecb888333f213e4297f8c422148862c62b7761dd88e9097bc442df5e6b1dbf22188872c6337762b9b978bf910c44396319bbb15cf756faf358ec56efafd10d94f7cf98eb38e7e29cf507721d5ed02d3793537dffb7d7cc7ede5e89cfab6ad9b1e02defb79fb759c39280b7b7e9a2deb380c88589a25cc891db371b2d49ecb21719498b1ef7b117a71eafee7c2610e79732e66ea7121816ac8adaab7bfb34ec8c647f7c8c644b54bdc19336ac8ada888a3b091912d45ba51912d52f7192ddd28c896ab8ddaac4b2f63cdd699fb37e4497f8c8222488a2ac64b774ae35d91cff971105d4be67ecdf9125fe3208892228b192ddc6bb215d66fac4dce0cfc89f9145fef918c9222888b2c65377645d93dfaae61fb5ed6adf9fac4d75a67e44fc8a2ff7c8c64911444596329bbb22ec9a8cef72dd08c775a99f887d9a5fe0c4cd2224b190ddeddc653043ecd384fc8969143295f2e5f22d6ac96e3208893ae32229a46156acb8c96d6b6eacab8d7647710d5bad36cd297af035195b7b5ab7d762bbef262b2dbc21eef39d5e (branch 23 0x77cf39e2bd59b4aeb7f222488a2c64b776439ec889fc88a222cb194ddd9217b2dd6fe445111658ca6eec9f32f64599155e7033375bceac4d48fcd6dc1b03879a4426fa0653048c29c99ba6917ecdfbbcbfdf2316c8b0389de445165b916325b8b6e35c3bc887ac4ce0fc99ba68b7e8df6697fbe460c4cd277962d81cdde2dc6776299f8ffd18bfc8a48c4cd2c19bbadbc5efd5770fda17d62633f1ffa317fbe4645246266960cddd6de2d6df99497f21021f2c5addeda10f8fa46266b5de55a87419b5aadbc5efd5fdcd6ad8cfac4d12a72175626895d2ef562574b17139e47d589a25cd18769c859e3652713e428be90a2b14cc5cfa1b08bf66c8a5fef919160c4cd27796458b9039bba522df4dc6090f5625cd1832919fa7fd9a5fe458313349de581cddd2916eb97187c70d08c58973080ca46237d3ce13f66b5de3295f2e5f2296a6a1cdc3062669d7193bda45956aca81cdab2954d62d59374a1bae5c61c239e5e71f923127962e3778af50bf8ac487225c51b9c3297aa627fd9a709fbbda450ca57cb97c156ac96e0713bceb8c88a691655ab2a325b5652ac5aae56e574a45b8d70e7817a4923734f14c9f93349de581cddc6799be162ae67f277911458c96ee1c3fb6323dfed2f277fe444911458c96eec8be3879797f222488a2c64b77643d5625ce02f26e642808895626895822af89a8c339cffdb57181d82e2cdc 0x15af7aa3f4ec2f179e08ed8ec9bdaccdd34c17d94c06fb760cdff7c8c64c1a60a0825ac959da26e9d842dd283410ddd28c9835f26f911d6b5625e994f38ed9ebcf4dd7af2f6b33f79fdecdff30a4f6c95a0c24fa3b085ba5312ddd2993045f057c2bccae795c8fc9ba4f32cc1377103b762ae3cc5ed7f93d89f459896ef85edecbf93d89f459896ef85adb57a5e5723f21027b16615bbdb7aac4b9880ed9b163b81652c4b1333f6830b7f7b4b6d7d036ff96e6153dab6eb8927d1d8496d8cb74a5bc4b139896ee94b7896277037c2ba21eb12bde8cfda1f7b17f98527b13e8b312ddd2b81be17cf713a53334f28b1263a7ded039f80cd150f915f5890487a67ed0fbd9bfe6149ed92b41849f47610b74a625bba534dc0df0a162b12e6d01db2ca467ef6fbe9bfe6249f592b41849bc7610b74a4ab774a01be16f89c56b82f4b2f596ff21c26816016eeaddb7965fc8709a05805bbab2c4af7a7873d665d86831f380b3d5bd34e1ccff8064aa6f54093d8ec24025be1e019856ef9700de55de2ccbfc9a04de2c956ef97703e5a1dd5997f93789ec59856ef977950a5cc40093cab23cc99a940f2b911e45f3c59966826ba7f882432492cd46ef97117d217bab32f9848ed9fc90c924b351bbe5c45f4e632170297179c7e41248659a5bba07def179c7e41248659a5bba07e2ccbe6122c7f486492761220b7c3c44d46ef97117d2))))) (branch 36 (branch 30 (branch 27 (branch 25 0xe04916ec5fc90c924b351bbe977ddcd0d2bcc032434e188bb7ac9d1a22ccbfc90c924b351bbe5df4f9971665fe48649259a8ddf2efa6ab6ec5ee86ac4b9c1bcb291bcb906fbd9260e782ba86fbdb053b5d979ecfacbb39ec93ebd73f9d8fba4dbbc5a77c96f2071cc542e62deaf4d9edb62d85c58958b790d8e65d4aba9125a70e71cfc3b6adf5e2c4b9c32931ab2b9cf52b1dee5125a70b241db73a5624b63763556faaca515178ee0134d9c156594c0c4a31c40b5c5b7c41a187a71581763b64318bc05f6d7bd96f5715764454902ddf0374aec78a9d83159818966cfdcfe43043e58b5bbe07afef03cff8bc433aaeca1e463d625f90f92196696eeb5dee6de846771bd537293b87ed3f5ab7d762acdbae6cfdcfe86c87da8655ae98b5b0b3581f3a47f2fb73c63dde73a17e607ce396602633cf39d1ffce858bdccda508ce7565944a31c31bbaad23ed60733ee7fbd95d8f36e4304865bd4dbcd2ddd28b6f02e7f16043f50c44bf21b21f2c5addf6e86fe3e90c911a9255aea4b36d6ab6fa46756254dba512f3f596518e18fff7b22432442dea2d966ddf49fcefd5fcfd6ada1f9641a1b99773f44bd94d290c925a945566ab0d7a9a8dad6cefa47facb29813d0c7e4884925bd4d46e69bd9d5685dc8e84666de830f7fac4a9bfac49b3fab126f2e81c0531e6acb2981891e3e0299f92192216f57152cdbbe062dbe90bf8b (branch 26 0xe5cfa87ff2432442cb36efa521cc0c4be88924929a9655a83219b567035b3be06fa87fc2af73bfd659399fcfeab7dbcfb99a7787e731cc8556594c0c4a31dd4491e2e332c7fef65763cb32442492deae2aec89a8ddf0374af66e7d659463fe4884925bd4d46ef66ee2bf922124966a377b33fab303f922124966a377c0decddc5224c0fd2525125b53cab55c80b6ace06ba97c0de196590e93ab303128c7fc92892cb764405bbe06e95e1b9e2bf9251259602dde19ec7355423166062518ff0a494496d4f2ab2c8aae5d91016d59c0b2957557c0dd2bc30ffcca2415303128c7fa3a4a24b6a7956ab9016d59c0b29572af81ba57863ffdfeb2cbfc16681cf3eabbe4db51d1d5965303128c7eb5d8752bdcd41a5dd65fdecaec78092592796f57644868b8ddf0374aec7b82e7d659764a33f24b24f2dea4345c6ee0bb8afe426494590cddeb2cf94efd5981ff25281cbdd598189463f5bf9099221659b77c0dd2bb1ef4789ab303128c7cc0e1ffa4424a3851cc82dc55d91219bbe06e95d8f981c3ef67e513d660625f9251259602ddf0374af0dcfab12a52b93fc92c93cb171b90d705c9b288fe494496580b7786198acc0b932f819810bb9ab94ccd4e5334dc33ab302e4c573c008b93044d79f8d110903d66062518ff921924966a377c0dd2bb1efa79f5625f921924966a377d2e4d97f2432492cd46efa547c566062518ff 0x921924966a377c0dd2bb1efa735572cc0c4bb852b303128c7eb59cafeec76f31b27d9829423f69beabb2af9957ccaaf6d7655e7f58c7eb7f3b197c637e78b30318eeed6f24e5302e7d6607adf3b5e956e21b892bb022df5e2cc44c5cb545457352dd8eb303128c756529aa7a7016e2076d7e75f9c330660fb873c02bbb88016e200fe03afe9fe4e43e568f8edf7b34dccfb97b34da6e4e773cfd9dcf9994dbe74dedfefcac03c153d6d369b58020c58265944d303128c7972fefb6bdc2ea5a27990c4b3018b7a83755ccbb97a62b3655a1f3ce639319b2ad2c13128c79726ee95d8fceac132ca31e5c8dda72ddd8fe44fd6099652e54e5b73fd787e217d609fdbad0bd5825bf33a3fea84e098c79726c5fac132e4dd682eac134e5b3f58fd58269cb7e44d582659449ccfecd95e7b7749e16f58265944c6eb617faf3b62b049bad9e87eb04cb289af3dbe7d58265936926096eaa9d79db10bea2fd609965302ddf035d285a09981fdbebf7b815f5360a9fc03a7858ac58b99bcfbe04543ecb16379ebebd962edf035d37c72cb4bcf9810aac132ca268c7150c5c31bba6bb1dcfac13134c0c4a31ff6cf4af58265944d302ddd376eacb26d25c12dac132c9b17eb04cb2899bac30f8ac5940db865d2f5ecb166b2d7127aac132ca60624ddf03749cfac133032e4d9fd5825b77eb04cc0c4a5c9bedd56fcfcfef3c0b0579fac131)) (branch 28 0x28c79726f152e58c8ebfedc59723eac132ca2689463b774aec777eb04c49bedd56f01a0c82f79e0f3fad2c131344a31db0beb04cb28c79726f9f5609964de6a50645995d7fdb82d597e2d58265944d30318f2e5fdc586ee9aec773eb04cc0cb93d96c2eac132e4dac1318edac132ca5c9bebf59b493536b32e2b2b32d90a59b4935792f3c59b4b849f22cda052e2cda4d2b36ab36b32e2b3dc59b4996aa84e5c72ca2698189463c8042de77e87b70edd1cebc0b0d302f8dd56cbd776ca8b216ceb658a38e5c5e3f787cc3632e62f73be5d96bcf9e7a5a9a216e0b74f341dc8be1f307d874f15224b2f51f3817dcbb2d3d9ed7be545411d3c54a2f232324772f21c42e73e1fbde3989fbde4907ef782cb5d33fc666d479c99ee7a6df3e41d82fdce5de3216f9cf6e2f398fa96cfde1f315dcf7c9f97664bd7598f4ffb597a774b9f31523e7b5731702e27cff348f3daf3e76bcf98a945e6b239f0f9fcc1bdbf3f4f153b9cd5773983c673418ce678ce5ebb897aea146398f3e74dd969e987cb6ecb5e7cf74f21633cf8f4c77c63be33cfa8ba614ffd4fde9997a8a83e5acd18f9e9f3e398e678cbd07e974f15224b3543cf6a7e977c9fa59aa1e64e70079719a04e5af485748580160133355247c2be165fe4820b21e2cbd3676a8e914c28c0a0666abe15f0b2ff2410590f165e9b3b54748a76a80800a33f0bf8f17f97a21e24 (branch 29 0x12cdab73547483af414a8bfa95b20a3769fb6abd39aaa42ac115181603fc78904cc91f0bfa117f3b6b2112092114ebd484d9d20edab1aba17cf07f8f12099fa17d0cbf81db59a490490ca075ea696c0e84076d4f1e0bf92092116426cedaa41fd21121b514ab51534b746cc7421614add6f47eef2c2ead3a0cfc7be845fe422422432cd2d9d7a3a153e005c54add301757cf8333f1efa117f90890890cb34b675e8e842e2a56d7962d5e9d34ad85e603a1efd21121b514ab51534b746cc74277abf92112196696ce854e8a605aaee256c2f301ddeafe48448659a5b3a13b2ef9f075d553b45aa0109ca56e4277abf92112196696ce84eef13e7c18b54286e9be640a1df3dcb7710a38a172d7a7d2860201145477d5a52381ae5199a7e8ff496ff9a66a121b0cb2499965997351b9967651da69851e4b086c667e8ff486ff996490c34924cd259a66a37349d94765d3b5407d5b086c667e8ff482ff32c920924b351b9a4eca3b2fcca6a020267e87f472ff32891c920b32db3b49d95dfd26a02e7b911a585bea77f49921ad384374dda7ead850adafeaa3c9d39a6b718f73081e54317aa56fcef08bf9239241665b67655302f54adf9de117f2472482ccb6cecaa75afe91c921a9255aea4cb6e8d98eca1fbcb533f47fa417f99649049259a8d9d94765d30a67e8ff482ff32c920924b351b3b28ecba7aa011ff2482492cd46e6 0x51d96b4f80e5f2c2c71831f8eee472fe48e4905996d9d954c058e30a8be3bb91cbf9239241665b67655357ce93b28868fcb50091d3c84baa52781f3a2c58a508ff32d259264862ccb90d2edb9a9218e069480b61258d8c458a508fe92c9324316434bb6e6a48638163571247e494496580b7350e8677757f24924a2c866ced45ee921694abcbfac25619eddeb3169df3566a53b57ad71247e49449659a9016ce86f329a8084937057f24a24b2c05b3a182f49e07d23d5712831d3e98fca4966ed3f6e432f4d5c8ae5c06b0a9d9c521642b09467e97f4c2ff2ec930934b249b3a14863813aedd4ab8ee03e7dee71eb89c1a7af7796b48af27f925926165db7138e06985b02ac7f925926165db7138e058d7f21524b2c05b3939ddd5fc85492cb016ce4ea7ab215815632b713969c796e7b2fe42a496580b67270f8e6863f2ce2bcb5e9e5c6ba90a653a34299044d4b342d9d08eca9a1a615dfc85329d1a059a16ce847654d0a1a90a65155ba3663b28457a7329e4b4adc06ba1f31926c457b8905e9d3bcbaac9359b5e9cca5553e4ae5522560634a032e390a657e4964985976d9d08e078d5cbf925926165db60702c6bf925926165db60702142ccafc92c930b2edb3817a322e261a379f04a03217e4964985976d9c0f7f41285ee4455002eee3bd628f796b214ca75187e49649859165db67423b28e0698590a653a8c3f24b2))) (branch 33 (branch 31 0x4c2c8b2edb3a11d947035933daf96b214ca763f2122462c8ad9d08eca3a4d4c2c85329d8fc848918b22b67423b28e931f735611ff4cfb96efabb96e4fa9ef2c2eac8532bf2122402cd5b67423b28e930fb10948532bf2402462c8ad9d08eca3b574c05dc9350571f62c8532bf2122402cd5b67423b28e9353ea21e62fe42448059ab6ce935224f5ae51f49d40a7d748042f363c9e645e9f4fbc83f81f5e06a9dd3f33bef274fccefbc9d3010bc7f99d8c81f0e77cb010a5ae08d04f425b1af4a658f2a6d8f1cbb9241a7a503144353faad57793cd2b322e4af51dd6e2fda1ac36d87927fac3092c177612d3092602f593999247007d4f17f14fa801d1f233fab4923871d918bf4664a0592472e9d278bedcbb3970e1791bc98a9a4d174ccc92fa7fd43919fd464945fa3324d2c926ce5c8baef9835b363e2a67e9bf4fe467f508b946649e58b8d9d2517fbf54d7f3d355e29ff508b94664a258b9175b8bf5bb7bb971626f62bf4fa332502c5f6e2e0f365ffbc8d8a9eaf650fe58ea242c5d6e2fd648fee40e1fdfabcbfd5bef565dc928b86f8f7565db7d713fab2ee493674975c45eac928b8d9d24c678c2bc533e9ab5bbdce5dd19927b540ab5bbaafcbb8b8dd1b34927b15fa6519926b53cab55c924dd1b34bb57bd41ff791b15315b11d34855ac94926e8d98fee6df0fefd5fe9f2fda6ddeac81977f9fd5902df5c45eac8 (branch 32 0x1976db1180ebd3ec37d31f4c9b7a3324d2cdbc926e5da1b33f4ce4c4fd35a9efa33e467f505aae6e724a8cc935a9e55aae4926e8d98ebb8bef6eafd328cc934b249b976ecc57a50fdbef57f7ba1d5b629967af2c74df2c926eb02bf4da3324f6a8156abf171ba3669247c62debd7f6deb67a95bef0bfbbe60d6cf632ad88f640cbb3750fb67c2d8c816faee8b0b632065db6f52a8bf56ca7d5edbfd7118e8af4a676ff2a69ca9e4581997724a2a7d37e9fc8cfea11522e51990b162a372ece928bf5cf960eea2fff2f6f4c7e5777270838ddedf6d47d9e605b371fd1a3ece8f9abca1c666ff0ef8b7233fa6454a332162c546cede5df7eaf2c59b79a5517e3f7a2a67e1df16e467f4c8a946642c58a8d9dbcbbae7cb06f979614ba162ef8011a7c072fa3dea8b7f56f974db1f3430ee8afabca2270aa45b81ed85ee5ccf49adf7145fa64be82a8cc844b054be6e2a4bbae7cb06c31ad222d229d2ff169628cc914b2c414dcbe8a8eeeafc468cc850b2c372fbb8885a6d3bcb9bd37709d662d3be6af2e5f108af19b147d7eb6169c236142b6bfaaad3e07b6125f3db9b34e8ed7974df369b581f37a2bca2348a5fc0ccb1f16fa2f233fa64be82a8cc844b2c4be6ce54976b4ef3fdb48cfc479313f1468b3e8cf919fd156aa9b9cb1466428d162ad552586e8d98ebe8297d5e223eafe10a033f16e4c4fc19a8afa33e467f4c5ad 0xf5456e72fa09a33206688956b62b7d2c412dd1b31ca92ec81969dfc3b08f4c7afd6f908b7d7757b6f40b04e6617ae5b0bdd551c1aca6d8d810e8f2c0e9df8a51990b3464ab59d8a8dd1b34132dcb14f80e89abbe03960a78f8e223f3a2ac74f93ffbc36c6af4fff6d7bd5fc2eab76706e8ae40afa6ee848ed2089a8e200397972db676f115cf9608f635e5099b8e200b2db71076e824aadd1b33bbab488256e5b542148a5e5cad8c85a6d3a078962b6fbeee573f4e15db476aed5e510a6ba281eb4eff818b156aa9151ba36696e58b36bd6bb01d569c391bb1d742f2ec69b4daefe6f457206ff8851990a17972c372d88af5bf10a3321468b156aa92c3746cd2dd9b5a6d3a3b5e5d342c69e85dc8937bd1efd5fcfd6ad9f72cc34f7960c1ef566fd6fe76e837a2ec08b6ad907f455f798380afa40cde09fce8163580cde09fcf858269dfe5458580ac81827f3557de60e0390c81374585c07219bcdc3abef3066f04ffe6166f4fa5dedd0a166f04ffd157de60e037fe6eb6adf9a6aafbcc16d69de7fb6937e6ac04dd6de10d5809bad9fd580b75b7d17aabef30701c8640b67debda71ed8bd43f9856fa27d5c0721903376cedc2eae0390c12d8b7af7b62c67d580cddbebd3e8b07d580cddb16f45701c866f04b676ec6b019bc12d88ac12dac066f04b7d10bab80e4304b7c0425940588a1aaf48b748bf48cf2f331f4c1d8a9)) (branch 34 0x445fa27233fa2cb3a332442cb36e2a44f93b07c15ceaf48b522e87f8c90e9889445fa2f233fa59c3e0aa3321d29d3b07b715227cb380d73145b56917859842c4f6fbeb5ffbf569b15059b0bad62a374cf97b0b40e8b977b6877d2660cd117e3bc8cfe8907d1990e960f6e2a44f93b2cc655e9f4fa74d577d26ee95379cbb4ec7617b0b40e0bd98a900b89f00a1fe3243a6225117e8bc8cfe9670f82a8cc874a74ec1edc5489fdb0df3db0a96701745ad355e917306688bf1de467f4483e8cc874b07b713e4ecb31957a74d7371e5cf46e663eb117e35ec33074cd0ef4f228fb6113a34a2f03db0bdca625c9de5cb3a22fd33919fd360f9672ee8cc930b2ce5db72760f82a0324ab63b55e7e0b9e2686733810ccf1de72e983b445fa27233fa2c9d9674664885966dc9d83e0ae7b15cf469833445f8ef233fa241f46643a583db93b2cfbd5b1164edd56ddde269bdb4740cf1af48e9a44348a625cb382a88bf44e467f4583e59d199221659b707c060aef545938fbc2f4dc9e8baf8fbd516416ba3b6f1445e945a66e625d117e99c8cfe9b2ee8cc930b2edb82a0324b3362b9e8de32ad8d3e07fed0adaf45bed4abce5d17fce39ec2a8feddb473976b9922b14b57de608398317a26ed33b375699df2d41ccdd3755d9dbb1d13f77a2a0e60c5a7f274dd16141cc18a933f0ea0e7fb537d4564aa9f5bb776abef3041cfa34cde99 (branch 35 0x4cf94d41cd8d41cc18adf1ab6b4c86ec05b7ab1abef30418bd16fa2a0c5a7f275b0eafbcc137627b6eed57de60f469eb9ad8d5b77ac7d7aafbcc1073563e587a7d0d4e3cb77d941cd5f79820e692d7a7dacb00e7d930a34de7bbcf75cfd8d8b9fa69acb113e0a50363159b1d29aea7947b56373633146431f6bcf17367387363da7cf1ae6ea81458fb5e78b9b322b63828c4c214f8d7a557b5168aacf4f331f4c5783a88bf58e467f5a927a332582c93b70748e004c8f655579ab705cf1c8f71e72e98af445fac7233fad493d1992c1649db91f3976004c8f3d6ae786cb7a498ad445fabf233fac400a332572c006e4724f4cf97b2b41cfc17a90c5791d117eb1c8cfeb524f4664b059276e470026472dc2e5472ffde1bf3a54deda05b5b6c60de53b3cc2f652839f821555cbc807c1d00e62acbced86f9e7868da22fd5b919fd5e474664ac591b72f28b70740077770223b7b782c9b99cf2a56f1afa55fe9f2cc56a22fd5f919fd620051992b9600370748e49fd5ef3f7653c988fcccc7d10aa1d5f76c106de451f58ab7ab4cefeafcb91d1992c172de3b239276e00545fb557ddb041b799e3a62b5117eafc8cfeb10028cc95cb001b91c93e5b0f3d8afbb60e6a50ddfa4d1992b1646dcd47252c0e911ee92a809b56cf52563edd56d58db5fd55f76c19a81a4f4541b6c55b8abe45c77d5fac48e0051992b172de3b236e49e 0xb9839f78506dffe742b7d0addea9b57cf5254017f5591b1830e1fbab2af2b9f9be7a92a01dbae6eab7d7157a7eab23f2ad687506df2e99bfd5e8cc960b24edc00ccd8eeca7863f03abeed83f95bed4aafbb60f9f4c738c8b4c315be7b0abe7d3041022afbcc1073062809ba6ead33badbe5abef3041ccdd3757ccefa3e605dde8a83983169fcd4374dd53e15c903a839ff517f3b55f79820e6034cde994c594d41cc47b550736faf556b6f9d115073062b75b6ada839885756eb6c5ea839b7500117a9f445418a02df45418b4fe6a36a6ec1cdf9daa0222adf9e88f5eabef3041cd446b6c58e8d3e86ed3f5f3888af4541cd524af6577a6ee86363e781dd1c7cf03ba18e0b839f65828b9bac6aefc5c58f8e9bce74efc5c60bc1d0a5a0366bdb696dabbd311cb7a379fbb84e70e6ce2bc2cefb5ed5cd9c67ffd79b1918ac1ccd936577d2bfdaf3c0ee8ed5dd0c6e62c7cb7741f1c705e64782d4c0cb8e5834081d5f76c106d82bbf14a33260165d1b963b0a2afbb60836cc605117ec1e467f614bad199304b2eadcba4bdf3d6a0db3181445fb07919fd852eb4664c12cbab72e92f796e7b32d872dc27f3aafbb60836c15d3181445fb07919fd852eb4664c12cbab72e92f733f354c605117ec1e467f614bad199304b2eadcba4bd85ae99f2beed83f605199304b2eadcba62ec2e56c2d3b9b5f96b60850df15b5962aba220ec)))) (branch 42 (branch 39 (branch 37 0x4b74ec0a15f76c1f54c14a22fd53919fd813628cc950b361b9625d25bf3bb8af1e3dbc16284ce5ed8429687506d82bbf54a3325c2c506e6c73aa0db05769d1f54a3325c2c506e6c79be653cc98fcccc7d34a967af65c79e20dbeb6c300b93b8ecba37142b71f6ab8bae8e6b85d73d1bf605199304b2eadbe2ec50974c5d0f9abd971ecc0a3ec1a33261165edb8a12e92ea23dd715b137c37c5e7d5b16dceab6bfae4549c50a229f7ada6f7d30a7de77c2edda6f6d1ce5d73d1bce51f38609e85cb3d7a580e6c777c206d86c1c8b8e972771d9756e5d3b8caa6f87cfc2de59cef5c55564ed115cf46bbb9fa14bb4d767e0c5b3fbc2870b42b6220dcecf723cd5f8cd1992c965cdb93ab445eb7be2a7da69a192abef3041cc18b63fb66ea8bc4b20c56f9d50736d5bf355f79820e6dd3d175a839b75b98bd56c5aa0c5b1fdbf3d56c2eafeb55de8955f79820e60c58a02ac80a45adcfcd57de60839b62d5062c50a77f06c2eab6bfaccc582ac500966d2abef3041cec79d50733ecb69731771d073c5d1f65c7275f177a581d982f3c7cfac71759ceeceba414a2321be8858f9d80745e74294579c3920c819136314391cd8e4572eaa19b114324ee8c8ad8e0c28948520627c17e22eb8bba74c8e2ea87e31466484d4e2ad52909ba3667cb74459035c8b1d9ea56f9d5f81a332182c816e6cd5cfbf569c2cc20f0168b3d4ad8f06a (branch 38 0xb022e83a69d83c2e2ef238baa1f81a332182c816df2dd1166cd175d03757e314664845909b903e7dccbf18a332422c84dc81bc50b771891eb99d05dede0b18733999d21c1e3366877baee663ea038bba74c8e2f8faf96f2c943c06231e654de0e971e492878024b944e8266c44f205b3d5f79832dcbdc810723fd3e47a2afbcc196e40ffe6165bfdc83f765ed034b7f8f0afbcc196ffa896357de60cb72f7fd30bf9f12f622b2dcbdc8135376b6dc8596ffac53e0d565b97b9020e47f3a06abae42cb60e47fb3fcd57de60cbdb6f75640b616c5a3220e47cd3557246dc8f357f6deeafed8391ac597bb3c2aafbcc196e5ee40b745edceacb7205b5e88555f7983205b50a8f167abef3041c8876fa2f557de60b7e7aadf006901224150c9d972cd5a87802ca80cd48a1366e0059566756cc93364cdd1f5b27d649f5d5be908e90c41cfc3c05eb9de5d103bf7e88bd5ce67797ab9de4bbcfa2f7a3d1cf837713ccf08c3395acf08dc6e5cf06563473bf44713c0c54eef7465305dcb9e0c87ee7a1642d0b9dee77f8f73c191dda32e0e39e0c87e05b1df1fd767af30ea16799d8ca1698feba767de67c2e98bc0b63a878f4ec65f3a79e0c8f9f7ae1fa79f231942d31fd74f6c167c2e9f99f67c8c2a3eccf9ef59778a29fef42d9e0c8547ccf42cba2e4efd72b959e8591a4773fd119c3e8ce0f6aac3de8e7cfc5495ed9ead752a 0xad9e0cbd24e67a165d795d4cf42c8671eaf5e8bbcac2e89fb3ccba2d3f677977af1cd82df3ccf065d1725daab05ccf0659950b99e0c8673d5779eaf440ffae90b99e0c8742c7363b2ee7832cf06427b310021c880c4b78847f297b4715394a7e77b336a8e7796f3e419364abe9714c00356181b7aa59de43188f9d4efac13173c2f99f5da8ecef2b0abe7bea2bb19e1bcddaed8d316b9477098daa668fbf3f6be98e4a38ac8705f9477b80c6a1f23aa633621712a5625b10cb0899129683e777fea8bb1d648ef32c32bcf44fe4f9bb92e12bd700d6065b325cee560ac9e6d66040dfc5975db1dd330ce5ae1c9de5a2ec8bb395deae6dba0cb5f40986de6db5a676dbf3bc8c6685715e0c73f1a3dcf0feb5896c46c0c7357a28eec3393bdeb974831aa9eec0d3bad8d1f8f7b393f675461ee44e43224b867e3deb5d8cf0f6c8cf5c89c664496caec67e2cefe99fab5896c4646de1499e5b73f4eced991c9a0223c678f7a396dd6ceb676cce55868d1dad216e787313f8b4eb38f9db1f227b5a82df5436ad562f9fcf00d5ac065037d986d6bfdb0157ce3da8b73c7b8bc65784f6b5594ccac44fb0d391018927dbcd3470738826c6e01eda8fe9b2a6d31ad670db4916418dc53773c2fb16f05d36df4db81a88e2ddcc9715679dc770ee6bee16b95fd1f7e7edfab889474e3ae40cf98c9c85c09a5d7ddda8aa727f9de4c5ca1744)) (branch 40 0xfe4f8199cc06fe470dcf51077eee8706e813a6b12d89823a0c59f2832a72574159b31ac3dc17f49ea9d4f5c584189f3c563deccc7db4c326ba01ee0bf219f8f7ae787b7ae44e33224b662af195d9cfc094eba3bf3f167d4c9ae8b3a03ed564774caac4b6231d1d911bd99526bb01d5583d70220c73f167dcf0ee7dcfc39dd2ad625b12abc6b4762d5a3b7c5cac16027b5d21d844c894981ecb330d72fdd63d7a89ed76321427b175c5eb7f16ae0b70ac95730ec4dcd1ee28e21bc3f53b6a11c5d334cbfa387aca86e093359513cac270383132245003a0aaf7ecaf269566046690fc5cb34c873efecdfb32bbd37ea17c7349f18223c28e7dcf0ef6cc3330c8432bc21c134d1c3b09c7b2d7289e21cd7032fede1b432e17e4aba9e6e6e43f6831bce5d30a7b52605749acd3163473396beab167d76f4c3acc078b116b204d34e44b2887289c3a8ffbe7359101897d77d18b1b798aac22644ea332179df8b38ed38aabee4ffd92c22644e9326efa8e3bf167c896510ec981547fb298697ced83132240ab393c7220312e35d617878a36f31958a18564ae2c1ae604afbecd6113227499b185300a61aeb9277f4a9b96a84acb484e5ae9c1793ea8532a04878af853099a8c770d4e44b28902a4cb6085360c4c8902a1e440625f4179cbdae0bfd4f12c2b367bf141d849d8a70ac595ec142a2e66440625e52f357ba5d56fa6dff433 (branch 41 0xa59c2c40a3b628ffc880c4bedae22e1971d71ae94d36f20f3813931c2d3ae05be55e7dd7ae06f937179137f80f56ca74021e4ea3ade211fca5ed1d270b4da9b9fe2dfe9514aa06ab806dea967e9c63015f2c3c33ebb54b3f376189e7bea2a2f9e1bcddadacd30cee131754cd1f7e7ed7d3189474c711a3bac8182f0b9bd29de1191779c7cfea8bb1d421de65864f9e89fc9f37736d095eb806bb30206fe2ca3ba6599c50872778ca9672bbd4cccb5f418a1d025ccb5eb4cdaf7e7e7cc66857252dcfc68f73c3fadf50d5e8a3bb0caaef7ae0eb7ba4e9dd78f7b2abf551ebdb8a07fbd3067e3deb9e1ed919ea7ee280bef4c0b9f8b3bfa676adc53236f0a41e58cfd3b36b645a48af33dc57b573f16a22774cc11a3d86851dad116e787313f8b4ab3df38f90b075c0d698b7d50da959c7cfe7806ad5037d986d6b7dae157ce3dcf1ee2f19c809ed6a33a2cce09f61a58ac8e806de69a182d7104d7dc15db51fd3614d9635acf36d145906369509b98c5ba174dd376b70e2dcc55715409dc76f6e0eee17fa3efcfdbf56f928e9c155899f2d3193e170268f5f7770aa9c5fe7e7d8b8c2e89fc9f033b92cc186e5adc0efddcce0dd0273dd5b2e1d065a72832a71557ab3263547b8a7d27aa743d7367b4f9e2b1ef6565f6cb055aaf0f714f219f8f7ae787b7a9fef64c2fb9f7bb2171954c7e04855d06fcfc59f5322ba06578fb5bf 0x3ba64dd598e8ecdc37b2209acc05b5d9deb9356e7e2cfb9e1dcfb9f873ba625d5ab9035a3b11ca3b7c5a8c36713dae70ef61e1decb3906fed41ebd44f6ba59c809ec5a915adfc4732e985608730ec0dcd07714710dd1fa9d559a0dcee4eeaac2786eb8b3a8813cac2787fc15eaab7ecab7da393bbf30593d7163c61f4fa2cf3d34f5cdee938d90a64427254238e693e32e11e1473ee7877b67b33d99a6558439ce57a387613decb598278874dc549ab7868b8b0bf043a9e6d6e2cfb418dd73530a7b52496544d66993947338a1d565a75dbd2e555c3c9c16b228d333277063b59c2da3fef9cd72751d71d7d0457b798ab93bbf60b179df8b10ed38a57dc9ffb232777ec99bea38efc59993b831cab32147fb258697ced96aaacaaf1e4ea3ae35f67bace2bdbcc64e6c615823160d5326d7df6664eefd82f8530c83016d554efe94f725c25643c272d74e4293eae419d8242c94c29804555cee1a1e4ee0c72c604378b2c49b287c9d475d7af3eea134fd0f12c2b135f9b0ec24ecb561597f7b0d8ae93393a8ebe4de62fa97537856ffa11db63a56640e17a3ff93a8ebdaef70b84dc75d5ee94856f2423813b44eba1cb02df2ae06ead715755be990b78e39eae210b78043f7e4ccc8427dbfe8b47fe4282ade48534966990b7858ae77e99b7fd0a8ffc856f2422c85bc59b29778bd50113cbbddc57fb79211642df9dfa27bc85e))) (branch 45 (branch 43 0xae21877458d1ede2e0cfd5676e99b7fd168ffcd3055bc90fdfbc8217de1d4269df556ce63a1c55c450036f336ffa3d1ff82a655bc914b056fcf709e7a2fafab21676eb147b7ff6f24999459953537d616737b1572269ceddfede48659a77e7b8543f5b7c5690a0a751e908dbf3d062cfd696656fa8a1fa91e2b485053a93483ff6f24b2cd480ef49315bfb7925b538ab54a03bdef658ad21414ee97f6f24b2c077e7313edf612d78270545e2fa530e68eea94d6a970bf8bee67f00aafe1509710a9af8604fbf27e1873efc9fbf266b075bcc623048efc58a70ee4ffd8cc12a8b4efc58f47fb2180e7cedb2a78e253620e96ab798c760383647d92c0730db56d4774c5a8e654932980eaaa9dc365b6d87894d8929f65b01d8a5d84cc6039829aca198941d7977c9b7fd8d071db6a3ff1283ae2dbaadd5e4bb7927166c41d7b55e5225bd2738a83a358815efc0a8ba02beb478559010988854042a03dd8a6c218d6f4c70d90064c903343978b28ace4a6519032819bbd32c3945bfb2a4d321acc16e7e0c4fa3fed668b5f39aad55ccd1ffe47fe8fbe29b798c84cc6c0c70326701b5de77e2cf36d073f2fc9ffb4534aa336cebdf55277e2cd6b38569b92f84cfc1fab9e1bfd5cfbf89f47fb51ad516be76b59958b390e2d35aec5475759992e8fff23ff07403dd9c28ed964bdf3620e835bcc66a6807dec2586d436d746615f6c2 (branch 44 0x6cd762a3aabc1e4b3325ef6039828d463ba67cd6ce4099c9ab5d8a8eae8194cc25d531dc36b35b40cbf4dc7adeadd7136f925b5bcc886b759b8075acbaac3f9a252c4d7949a0fb2d35ab2eb2a06d35ecc9f990761369372a23fb7459d16190aca195aec547565b338caf6f9b1075f26f3efaedff65359c0ac44f39468ffad762a39957676766e15d7be6c41d75374d7584c9b792ad1124b2ad65b2059d05475ed571af29076f7157d7831ba18fe191ef4e0d6de6328efc597c9ffb30efc59b47fb39f3b6cebe392e0d6f319a1b3becf6129518ee996ceb2685544ee1b45b6c3c5327fda39add84d261aeb3ccc97757b81b7fd9874a51ff92ef93751bce457b79318b14dc6bcf92f7bcc6c5f6c84d328ccc9b7fd9547fe64dbc99458a664efef22fe3b22e1775bdf8beec97faef7a4592f78ec655fb2ba3e1973efd47e198f3a219a664a41adff66d1ff835bc99a59932522bc1b7f8e2806538cc19930c38afe087fb3499c6664b9ea8b7fd9547fefae64dbc99458afef5dc6993bc2e2806578665666dff66d1ff835bc99a599315e0dbfab2bd7c67c7f7a666ff7afc6be7ac2ff8ff3fbccd57a19dc3e19e8544343c3449de70e78834d23335c03272dff6751ff93935dbc99c58a300cd7bcd5cd7ce50f1c4cef6cf7db43ccdbfed2a3ff272de4d22c518064e6fe17240ad65e7618ecfc510d03300dbfed0a3ff00dbc9a05807 0x7f3d4a2266dff6851ff806de4d02c03bf3dc9a01517a3e47697326447debf1af9ebdfdda7ebd111b7c9cfc7f77ad511df5039cfdffc7f9ffc7dce1ed2578352bb01354786b4d720e35ed35f5d09b1351dfcc84d189ade4aa58bd341076f735f1dff7bc7df573de73bda8d9d7fd557d5ffc678ccef4d47f0b3c7bd77fad4bbd7860effbe6dfbfaaaaa32063567c6560d270fc99a8dbfc7135d60ce6dde3c89b1efd47bc7faf8cc19c9577f8e280c1b7ac1b7f8913660dbdeffae2ef7bebe33270fceff122b9e1f7fae1f345f19de9b5bcffa6e3ff8cf8b06f1fdfcf8bc3bd628ef19c5667f7abd1e192e0d2720effdd4cfe1aec745cf683b7f8e268c9c173bc76e9177c9c5df51cf7d7a325c185cef4dedfe244dfdfc39f8bebccf3067fd7a306939bd77d40e7e1f3abfdb41f0d279d1dc18f384e39dc16251b9b85cbf946f15c8721e9c3901562e257ee31e05bd1f54cb95fb91cbc3d175cb801cceb9ffc75ee78cd6687be3359ae6e7158963c7eb9eb361d01d3a4dece38b293326ade63a982cc375fdd95093ba76d66990a2773059d42cee1bbdb6bc03c59c0efbbd84cb09ac0a76275d43ffb43990e331651672664d5c36dff7749a38328ffc5949993570bb8540db7938cb1672664d5c26e1d165bea0d9779c6af0723ff3730ac41ef375269d7cf863b0cc59c998156ffb928ffc998151676f2721604c59eff1ccd7e08fc)) (branch 47 (branch 46 0x5b1336ffb3a8ffcd76f267166bdfcf5299b7fd9d47fe6bb79338b35efefefaf8f711907ab3bd6c7dfc7f33bd77a8f77fad4bbfdebeff5f74d79f26bfc7f77adf5aebaf39fbf9ee455fc78f0ea9f4ebdf12f7ddbc5ddcf86e71fc0c81b6f2769606c0cdebd0ed7707b775a6606dbfeef6bc04fa3feb50fdf03ade4efa22156a1b50e81b03b7d5659d7ef3bb14d3bff81d6f27796076fe7a97fb793bcb03b7e7bbbea51f0d169dfe3202bc7cf863c37a9bdaff50cf191ef778c9ad8dbfdee23c0fffbe5ddb3016fde2bc157f7279d0f100f2f76df61e66f9eebaf4b78ee14e6f93d78e6f93cf83bae7de1e88b30130530702b7af43c5dc1c1e7eefbfff6f27a5110ab5c15707305307beab3cebbeff5f19f747cfeef147cef7752f8cef4f3df9cbdbd3f9fdcd7d5eaabfaf37b0ac4f7b89beec59c0f3f266ab2f785a7dde9efd11e386c4667dd81fef6fbfeff0f8c4f91ed8fbb16703fdff7bdf57fb18b333bfc7177f3e2c59efac4f5c3e68b307bc5f4a2ef3fe9e9c363eec0ff7fdee717dd81feffbfdfbd8e8b345f7fdebd1581bbfdffbd57fe1e6ee116516703e613fb85dc2bc3af13b2c47b16703e6137aeff522efae11efaf0d8c597fbf3f17d799e60e07af38b1b7c59459c0fde2fd38dfec62ce07efa874c26757fb723e2b9f1ef7d669ea9f4ff9683cf43edca03c1f8e4b47de8d714fdfbe7e2e9571601fcfdfeefdd2 0x3fd903b5c778e9f6ac0f0ff96240d40b9f1110d0bdad6b8c37c763de1d68ccc5cc64c6c036ffb0e8ffcc5c604b5dbc98731a4fc98c98d8c08065af7a61f434027e81741f5c206e01050e6e01050fc82e8b96a040106179ff19f190bcf9f7c1088bc77db9d73e190bf218e048874447f8abf7995a81ab0b7c031856ffb25a4189f47fd5963d585beec68ab6f264d1108835ab06ac3ab12aab183187762c55deeb2557e42f0f821a447dfa8f189ae87f90e444198c48c5f7fb7fc89a3ff763c645bc8888c52c62462f8fdd8d18fbfdffce2885f6433ec87ea93318b6ff90d47fe316de4431631a3177f521bd7ce3e33ef78733bf3218e2eff78720e738eed4f5f19f16317fab17adf382b2b9e173def0fcf2137bd10e2e7a08817ac489f0457e74d998c7b7fc88a3ff18f6f2220b19119318fbdc22317c112e322124cdbfe4551ff8c9b7911458c8f7ae3277bb2e2224cdbfe4551ff8c9b7911458c9dfdc8a228bbc98bc445bff45c23078237cb197199bc5a88ce046f44fa208e1992c66466ef77e88d01f77dfffb7911c58cddfeffe3fcffd48e55fc640cc88df401478bbd35b3003cf0fbf51889f428f59dee7d78447c5f1fde9e2147acef19c379f647bcef8aefddfd587e08479920e5fc9c73aefb3fdf7e2e057e48e5a0f229243d47a938126e474407d72ad17e4a0c8ab4bc12b2effbcd864cf7e4ead2e64b0ac4c084d6) (branch 48 0x5a0c156a0ae97dfaefc77df7bf7c6e6d3a4bfb9e8a73d1468987fbcd792646760998d08d48d58d68d7b7fc91a3ff1a51a91af1a16f2246354b1a71ab0223437a244524d1c940e12f43b8505a029442947d130f59787268384dd015f5cc01a1de31b7889ce8f7c55f93b5697827a45abbf3ae945bea6008fe7fc13f3ce2addab4bc1413e60d6ad21ca10656adeab7f7c6f46fdbfe5134a313e8ffad5a556ed5bf570b7c6946ec6fc706de4505110ab56e55bd5702adf8dc8de8e046fefae11d27557e5065a0f3d050f028aad2ab81e0a3916d5c1f2520e79331bf1c2b7fca0a3ff1c18e1470e37ede4501637f7f9eaf82827dfa8ccc6fdbfe5051ff8dfb7914058dfdebe0a090b0d0a6befd46656adfdf1bf6ff940d2884fa3feb57077c6fdbc8a0a22156adf8dfdfdf15f19fc2f1dd7b9cc7283fce2beca2d336ff94747fe3856f228cb1c18e16fcf88f7f65fc2dfdbadeff5161ffa3e33ff99bfebbfc944abf28dca00a4ab7f1c3e531c2d84cc70f1c3870b7fca0a3ff1bf6f2280b1c2f1f8dfdf5962b1bd7879c7bdc0ef650258dfdfe3a8a0fede45196385bfbf5787ff786f1eff451f8c8b7ddfc2c1d6a29378bdf7b81de349ccd971ca5f5f59cf99bff414c00a7f0544e74bd5c61053998e3c71adff29e8ffc71638d6f2298b1c5dee7142a114cf8f4719b7fca7a3ff1c58e35bc8a62c7177e7bbbc8bfe7af529957ff05 0x3cf38ac4ab8de28cc8fb4cb92abb2abb2a852aef4546060f3efd462d199f7b77f8e6623c1ab8ee7d7c51f6f8fefcc04a4fbc39c789c738f3f57f5df507038bd717c66c77f3d4bbfc7d79ffbd516ae7fdb85ff9c08dbfcc67609ac717f1f5febc3bfd687357ebbdcfaf088c7177fbc39c55bcaa226a2d8e2efab8b9d5fe1da85973fee078f77ce6eb3ce97eb3850ddeafde3e6bd5ce7a8f565ff37c8ac4bb5326d3d9682e337ee3a0312a6b396f37cf79ab91984162b88f2d21506e1197e2e7aaef4de0e2e97fbdd028ada7f30176e4c449c8116f26049b2defe4dc08974de981e9d0bce909e23e878a90e15540f65ff82ae79c5dbb9586566fc09c851c759b336ffba1a4f09f47fd6ae556aadddf1ca9526ede4e8a22156b559b9526f7d6fdd1355fba3d13c3d5e8cbff455aacb8be6022b0198e55bfe559cdca3ff26eedc8e5c72ade4e82defe39726f7fbf8ceacbfdfd1f3739bdfce5df9e6d563d7eb2ffd5f7bc39aeff18e6cf4105eeacbff7bc3f39c6fc580715f1cf78720e738f7bc3f3cf9aafd99e9a63d597fcdb22b13c6fc3c5b4e3a24cc579b3c585bfe55d1ff8af76e4d9e3956f266162c22befa8d9cd7d331988723d5733557df65de667abff473bcba31c4e71588699bceff76e41ade4cd2c1b7b9c57f1eff6f266960dbf3dd9ebdf8aff1c4eb91f7c9fdc917cef93bf149f5642b2ffd5e71eab91c779433cf9)))))) (branch 73 (branch 61 (branch 55 (branch 52 (branch 50 0xe78ece37f8e668f82148bef0cf3bd32c7dbeaef0beae40ceefada5653d716352621c8dfcf52efef57d5e7177197cc1ac53fdf6735fded6e6a1e50f7e8073d60ed7b58f2878e605f82132c8bbfdd5f78738f57ae6290b6ffbc2fafabce37d6d339fbc39c554e757d9d9aaffe6e7c1b03879e17f7f98497f038435eab3be3ade6fc0172d2f09b22b69c75675e7064db038581da43de5c98ee43f5b9d29efd765baaddc19a3367939bd36566125f86daf19e7ea33dc817fb793b28885565c1aac2a1777062c205efa8779aafdb5c33092ff8bb2de1be4dbff3dde77f8b0bdfc0bb79368b755bb83311161bf39f56d7af0c6acd1e3f777f8ea7cc6f73bbd77fbc378f7257d65ff1fbbff8c721e820d5607f565fefcf0b9edb5703876faafc96e8f0cc24bf81d984c5f1abb3ff7bfb875bc8962dd54fb1abbfdff9f71bf298f77328baa3faf0cc6cd1e7bc3eff1d4d7e7bc3f3c3906fe7d5df19ce757862c3de1a3bdfbc50eff338e3f1e5bce7dee077bf3f65fbd5e197f03bad110f79937df1cc9fe08522ef5e1de6da23c5199f76ab30bc3561f3a3fbf3dde77cb68a1eee064a4f8bcef7e3d9f77ddfb7d78391c80a0787340c8e17f7ff38f9c5fe5a4c24bf81d06195de9f15bff3d5aacf7fbf5df89b6fde9c89cde9fc06537d0b40fa07d103a0d2d20741bc64cdc5bbdd622bc3599170a7f96903a0c66ee58cbeeeff7f7bab03b (branch 51 0x79fd5836f1c96fcc197ae419e7a7af0d6665a79cefab57d71779ff5e1accf465a40ee777d706f4a4bc3bc7c3a92eff5ff347e79af73ce2bc302fc5df5513d9fd978635378becbc3eeefaa8cc279aa32f47860c66f37e2f3bbde67fe5c0977a6e0cbbcffaf0cc241b7d545e94977cbf1eaf0d667a2ef25a4bf3375eb86bda55c5eff7fe7dcc44a64b44cf97fbdcfaf0cbf81c677acbfde9ab2fee15bd656f7afafaef779e770b8fc1ebeef20cf55e1e8d6665a4c240e337c2ef73ebeb903bc4ff7aefc5ee52a2df3f5969060b3bfd7cfb82a2b0fc57866064fde2cbcb02779f57a04dfe5a4c24bf83656bfbfdff9f7346533cfd09cb4836fcb85d2fc5c531204fbbbfd7d4df64ac7122bef536d5d58e26f0b8a6fbbea1e3f0593dcd07e29beef76458afbd77bdcc891f8b2577fbbe2f3a17941942de0bd473a3efcc32bdfab0b9df32878a3ebf14f98f79fe75cf935d5ff061e70387980cb498497f03a0d21ffbcd5db179cac3bb55fe0303a439bb9fe7dfe7ab7f0181dfef1715bf80ef5bf80c0e3777e7379a5eaff019682c6fce5d799c8ffabfc065a40edf5bface672ebff347e67a1183f0ffbdcf345fe7a1199cbcd57f80cb483487fef8edf51d9cdefe2c8baf12ac06610ddde9a4ff65bc065a487de2fd5fe032d26137d67339269406613fdf308f557f80cb498497e2c543b7b9f57f98497f06f13fdf9cd6032fef87df 0xe7eb0181d06df5c9c9cbb39f5fe72831f55fe032d25fc0edf57155fecb780c0e836f0beb0196906df5d62f56032d2076ff38ac065a40edeb0196903b7e7316e4408b56032d26120741b7d54f9fa0e80c0e83487df9cf075c17d322032d20d21f7b9d4ca83487df2d07c533a032d37c87b2fc1a4ffd109bd63b7bb8e5db8cf81175ceb614b9058e8e2c993935b4f4725593935b49edeabce3507a2e50bf5bf0bfea7fd1e8b94599d663ff442fbf709f45d47d02e3b8cb9eb55467f0a5ce8bff442968f73ff45fdcafee5adfbd2e747d57fc955b397cba3c2f29d0eaeb7a27fd3adcaef1ffa2ef1fdfdde1fe27a31870324fe0d106274e2b62a19dfa43e42c54f272f0cefd22d0565e793960cefd23934e58f24ef9ab1aba45203e10b6c54f43e485cbe4c8045f7f35a39897c9fe2a4fbe077eece4ff176f23fddc069db64378e69c9954c150328e63b43777de0c2f2a19c9f4a4c8693caa1fc9f0de8db61e60fef4c0d7613d5806d7066726553051c1676068ff7601d79c8ff52c9954c147027079d8481747d9e59a4e0c3b072f37b90af9326b47310f93fc515f7c0efd2f93fc54b91feec034edb217c78bca997947314836afdd8c0556f393fe917195e276d42f93e1bbbf6c3c0dfbbb179d84f060bd50d33932a938138328ff4b0385723fd1726552769382ce0f80d1f6794ebc38360adfc50d5f264d2299c9954c1547fa5f)) (branch 53 0x23fd4a0a80d1f67965e6f1f754cd1fe8bc8ff4b82a8fb3cb01dfde15f267f1d17a3fad0d2d7a14b8b57eec8bd47d9e597902f7b9a6f76ba792fde17f7bd1fd6955f26669809bae69f5ebdade857c999a77b933febba7c2be4ccd301de7a1d762beffebd03f4ba3ecf2c077b90bf4ba3ecf2c077957de116c466b51e006693f62fbf868762bdf4084bf0a44f7407c69716abffabf734065e45ea3ecf2cbc8bd2677a4b00a423eff98f66fdaab5bcdf2f28fb3cb44045edee42e74c7d4bc6e39d1f6797c6e39cbcdfdf757c7a61ed35f7fcd15280f8d27309eef8d1bd78cbe309fd1c2f6fe8fbf872714be39c762e43992f0bedaf610b62e678a926af439807dfccf23fdd8d76befd850367fbb96b3350cdf26605f23ecf2f220206eff73eb0e64ec013347fbb5aee7d1f91fef05a86ef81947d9e5a20207effbb57d533bde85dfeb7577a7740cf0f08473de7bbfa3ef7bb62be34bef2a3ecf2cc0ef5fbca8fb3cb4404c0ef7217ef2a3ecf2cc0ef2af8c22ef731b1ef8d8a8fb87161e5d6af0fbff199dfe31c4d2a21755e9fefac2f58aefead85787d533bfd63c3938a5b15f1a46b303ff78a3ef7215e9fffbfbd589bf737577e73b3b62c56cd793f807a7bbc5ea76950dec5981983984985dea01e423efe03ee4e73d2d101bdc857f1de80b307bdedd52ef355e1112ef0b754bbfac2ef51137f5de7ecb1f1c0fc2bf7a723ecf (branch 54 0x2cc1efb797dcf8662befe1bd17dffef5e47d9e5e4404c26fb7d74dff7b62a6e4fdc85fdedd5fcd5787feb7c6382254734c562effb76c57c49eff34c4c7c19de6abeffc2677c4ca03e3c099c8754ef59a43efe1c9c52d8a7ae4cecd34c4dbcd577aefb13ee5079f45d8bbcfb970c3f872714ab34efb026556f84dc00e089059a626823f39378e7ea069b1bf8ed9e1fd7ea20faaffeff34ef175afbfcd3bd40669df9c379e2dc521ae9bf720aaff34c4df9f55fe69df79e2dcd7158f6e957f352af0fbfc11ff8e7f98682ff5fa8816e64c565fcd24c857f7c8789a08fea23c6ceb0af90f136f737577fa98bbefc3957a334ffe39faefe3a88bf733c65f1aedf553c97f1b3ac2f0eff5e7d7785e0bac2ef2f8e399ff8cfaa6e269df9f87e4bf4b225a484c5946aafd9dc3c1b9d1e88c7107ff6e6f7747890ccb84b493347fbdb91fef8970985a3ecf2cd72d24ccc3ef76f7eafba2cdbde3d6aef16abf9f4bbdddee7de8e7a3ad5e17ff7ff177abb35e777b9d5f77de8dfe341fa3dde74fbe21dd0ecbb2c1ad9ebc3c25de7e9af8bf6751f67966bdfe3473d167f5abc3eeef3f47bbe2fe6abc3c3c3bc5abc3c3eeeff77c5f77c68e75cff0e4e2958b3acf5b35b9d63db8bec39ba3e34bdeff39610a3bd87b90b2e12d24ccc2eff1c0fc25f73e0e3314dc77fe2401f0e220f1f7351f67968809692677f7abc3d10e6f99602ecbbeeb 0x9a07a7c56c33ecf4e2eb1f7351f6796880933bfbd5eb7feb4b67af45dc22fe3deb7deee4a492e58a16a7c59ebbf872714bf65b1abe583e77efeff359f067def87beb6258e2e657ff17c781de1d5f2c4d7bd66bdf599f7315f2c789437bbee5aeff14d58d39b35ed135ef5de9ed35ef76b1cb1c6bbc3acd7bd3e26bdec6f7577aef1eb1cd7ebaaf9637b1aeff77c5765d62f9f179d774317e15785fc1b1d19ae4a7fce9dafc73fb17be1fd7dcd63eaaca3b5eeaef5de2dcdc2bbe4a5fb3f8cabc3d1929fd652fe6b41d253c781fbfcbefc9d1f03e982ef2ac94ffc73fb3ebbbb577945b83b0b929c97e01cee23232c363a22f8f7fe8b155190e5e8b97a2e563e8f791fbc3a2ed6376e2c27c7a2ed6372f46b3d702997324d32ba5b531327c53e1d7aae3ea2f81000803331398054cc7d1fef1e47fbea6028fb3cb313bfdec5013347fbc791fefa980a3ecf2cc4ef19e0973d041df9e18466b5e1e1f7fdee783e103f3c3abfbf78f07d747c1004f76b89fbea6028fb3cb31f313bf87c7067f785ca853b55fbafc3c70cc0aa3fdd7c8ff7d40aa3ecf2cc04c4eff1b3cdebd5e1dfe6a99a3fdd7c8ff78c0aa3ecf2cc06febd5dea63af7ac0af1bcb7f4777736bfdff75abfe29c9415232fbf221fc7911977ef4f1054f890f8deed5f3b0153eeeff5df3577aef0a6de6abffbbbf9f4feaeff7bd878f754477fbbe2bb2ef8ae682abf))) (branch 58 (branch 56 0xf45fc1b16302bff1cfec577d4295fdf03b7a85fdf7fc3ea77d1190fee57f5e975cb5875e1e87d08fbfe2833442e7c805df47d9e5a202284c7efcf777abfbbd5de55113700d8ffeb8b14efb15debbcfbe7a880dfc3d10a3a715629f0c9db10589de145d7620b17c10747ebc3bf2c5014f729f8f2f620e40152caab2c27fe1e8d8f9d8162132474b5231a4ff1d57c720ce392a9a3fc83e47f90918547d9e58c3dfef6299a3fc83e47f90918547d9e58c3df9e547cf8057f7c57fcbbfa718fe3ae6ee3222b1cddc64c748bbbd2cc8ca93d77d9fd241c65c9f14a87defeee2e9083a4858cc93caa149df1eb7ddf1a3a719b14fe1d787dfec94ef76afbb64a77f9abbd77d0a7f44302a77b91e6aefe7a5429190dbf8ba7c087c9c157c5e922199eca9e75cb50a3be291f447cffc57777a6cb3ba48997f789327c07ef12297a2f8d3f645f8080fb232981f691a234cc65c6651fe46723fc8ec6b2a632a33232e8fb3cb19bbeb9362af8dbf645f9a99a3fc8ce47f91b802a98ca8cba3ecf2c666f07f785fd9e3c2be367dfccd1fedbe47f9178da54c01a3ecf2c656f73755f1b2668ff6df23fc8bc6d2a600d1f679632b7e78acce655e1f7a7ff5e8fa6e7b99c85debc3bf8fceb5e86dbe64fbfe050cc688b3319547f917c8ff23200c6551f679632f7d57bbec57cc9f7fe7ef557e75955cf61f4faf78d117c33f411823ec8dfcdb3372 (branch 57 0xc0cc668ff62b48e7d1f91fe47ad59996066ab377c667bd1cf44db51f67968808cedf50a4c5e7ef55617b7fbfdece246a82c9b13347f91dc8ff23e3368fb3cb19dbd9e3c282c93347f91dc8ff23e3368fb3cb19dbf3e38f992f993c48eb3d5f91effc2fe0e4d8243dc9efc89633a33f7f0bf81a01ac4f355f91efc90f92719f47d9e58ce8d2dfcfb9c3d7abc3963d9de17a0977d192bfd1f78fa63dcd49ecef573270bfc7d2f692b9a3c5765db391ebc38cb50a83926a5a2037e7bbcd4487c93a3ecf2d1011a5bfaf577f7abffbbceb9a264b1832eb63df86f1e9667f0e4e294ee4c6e35766dc2fe0d8054839367d621bab67e00a841b00a9fec56cf06c319bbe742836058506c0b00f667f9c2282a7f6305c207259e3c283939d10e6ea83939d11e39ff1d8b33d8c7cb930d78ec7d7f8d40d360189bd8c170ff4dbb3cdc453bd41b00a9dfe6af0cefef97e0a9dfcfb8a794ce107245b8a61cf8381ff8fa3993c2745ca0593665efc930bd4bde47fe303bd997e64e79d24ac0ebaa4d332644f02da1d5f00c6402c8f6874c0fb03eefc6464b34d1f67966981dbeac8b157c03191eefd0e8fb3cb34ef07b3de857c031900b23e8747d9e59a77b9baaf807e8747d9e59a77e78acce6557c020b23dd7b08e7b3b0a16137e0a94cf3ac3435e8f0c6402c8108bf6851f67960a8077d590cf7a17a20b23e8b47d9e582b7957a20b21ec2 0x57079ee50e917312a158c8cb0337da147d9e5a20201df5677bd81d63201647c328fb3cb2037b3de858c80591f0ca3ecf2c80df9f1c0eb191c7564588cd6b191eef4067085e8af33b72ab5a0feed0b436e57eef7687659159fc214b43d7f7f7f72bb8bfe018097f72bb8f4b420d75689a6b8cd8a9671cfd5f2c3ff0cc9059032c6a7bf23bddaaf96386648caf8a77e290f9d8af9637a82c8734c4778f57866482c87c53bf9f6649fa6f557cb1bfcf5779f5f14c6a31feaf961fe64f8bbcfeabe58e1992f8a778f578785f14ef7aaf0ef7c520b20d41caf7e1bc788f15b57c6460e7a81fb0311c70f45ff31120214b4ca9c52dcc69632fee57fe88f8f0bde27a38a77c7f72bb8bff45dc787a23c9e76629df1ffa3e7674aac878224a4c98ade0737f5731766cecd9f362298d4804cefb156df362298d4de0a9799615f36229de0cf6549f0bd17cd88a77d650d57cf1f36229dfce177fa8e357cd88a6353de9eff30bbd99e1c11683615f3623537bdafea8ae62f806298d4f7a7bec563537fa857c031a9bdcdd5df550fff3f5af45f1a914c03bea0216c5df627eb5e1df76a07e95c9a32a62e64c9715b809f47d78972bb88beb17f72e0e4d60150631d2981f8cb6ff937ab2d997bfe04ee2ee3e7637d696c873b8f99af0623eb38fad3eb94fac03eb7efae4bebb83ab7d227cac64cb00cd1d9cfae9b6bf77af6c36296d87edda80)) (branch 59 0xf4e9f423d6bafab3b7bf6baec33856da174db7f3d5a8085d1fa3f4db83304688fe6a1cdb75b1c2f11f8ff63c76385e3e7dd0bddffd72c783a2f3a34f4f88cf975000f0e9807cd87e110368dd3b4b33ace21e1919fb3eef94888b46e9da599db46e919b4b212ce23a6c87b2c0658f51991ac608936088b7da78b7585fe5ff69693b8ee0dc9bee16b37fd1f7e7edfaba89937309474f0acdd07cbe464dc3d61e482f5f77205c9be807d5937150888ff3bc9891c74d85d13f93e067d9830c8f610f90fd85441dfbb7dc9be8112759bc11d0631f941970079cc018194dbacdd61cc22186bcd7d40f726f9038e1f2ce2319ce1793ddc9b8a4decb37e4b304d89ba4ab1c7b937c867e3deb9370f99e1edeb9a3c664df199a32d9693f064dcb426bd66f7e7e2ce29b159b658e713ba25eb36c7476446fd244c55aaf5c9be331a50639f8b5acd9f726f88cfc39dd12759b35a3b12668f4169341d84dbd9125b1c9b70c7bbd5ea27b49d65b427b126e4dc6c5bed21932c26f19ae6b49dd13f59bab674f7269c9be8318fd061797ca06136c19af5c9be33311c61c4e3e9f3b937d461e9d96c69447566eadce39367c6088f0a39f73c3bdadf65becb634882768f416944278828e0c08d1b96fb4a276a35a336366c0c73326f007aede4db61379aef60da38a6755c1345149b39a547fd84dbe73593776bc706de6126c066137837518c0bcef (branch 60 0xc4813a6f132fb93ff6c301984de0dd2643df5691df8b7e4d9cd68daa3fc976136f9db066d96b7125e0d26c11aed5bb3643dbed3f6fb01984de0dd263671260c0b49dfd103b937d4604c272d66f3464faadad24d76136c1c2ac39dc37549b3b1076ba0b60cd878349b046bb1eedfb80c09b4933984de07dec1ad69330693608d7675db974d7d1b7fdaf26cebf39bc73028ff6c41a4d8235c45db17695e1efae68dbf4e9df3d2cd55fb38eeec7187eed7735b56c36e6bcd7c35bed3c5ba774dfa38fcfe8fbd38283e5d030c0f85ebeeeea53c3fcfcfb17c8440e89fc9f03581943220efdc8e511f823a0c0fe50654f0ab34c24c7a71c3e59c577b388f92c3dcfc7bd73c3dbd735f19ef01f81131bf3f167144cb2d2389dd134c88dfa489b7ae33adcfc5a9f73f0e774479ad1d893b47a0b49f0ef6449f940c180dbe16902cb7c4f625046e5bed2193b988735a4ee8a2ab7b4f727dc69741879ff948c310f5c9be30e271f4e8dc3d3b2dcd29f356071968e7dcf0ef6b86cb86cb734882068f41694a278829a302df69440b606399c0febb7a7855c40f00683a4d14a733a8ffbe735bb6a3896f308f61afdf7026f3bf17563617dc9ff932c35fbee336fab38efc48e39b31bf47f934f9db65b3c49a9af35f1976adf1119b6fb4fdf2c35fbecd1c6f624c026d277f4d7dc01ea171af27d56fe926db0716b883b86ea3a6e38b416c3cd 0x79af88bb4aee1dc3e04da49d197f7b06cda4ccd79af80bb1eec0bb62e036ffb6ce8739c13b468ffcd79af7cb88bb72ecebe22f37006dfa74efcf5f2cef575ae386c36fdd1ef8f27c5bb34600dbed3f6fb0d1b49dd383493a2b0e770dd5416c3cd18136927530016022d26600de6edff6e9d7f47fe68c01bc3dc2608b7e9d3bde6bea9a6d8be9033006dff6ed1ff803045bf4e9de3cd94cdbfedba3ff006dfa74efef8a9afe7b6f578b77f822dfa74efae8e727a6cbfdbf4e9df9e81e2ffdfc9ef15bbabc3e3c98fe4f4ef0eeef17ef7eba80e72ef8afebbfbf578668c01820dca4eef17fdcaef7b159a3bfacd8fc53778668c01df84b093cd7f4db75be1d700023c361d1e7effe5d548ccbf937026dff7451ff90f2fe04c9bb7e9d3bf098f8a6f99b7fdc147fe5fdbf4e9deeb83a6fc7a6e7eee8d5e135fc7755e2ff7715de7bc3d5d83bfabc1f3eb04d1cfd77c81a3e770f1223f9888c08c7b7e9d3beba3e7a9f2f68e040f1220ee111d48cc66dbfe4751ff8c08c78cdb7e9d3bf396737b15f1e4ffb7e9d3bfdcdb3eeb9b5a6e39eeefd5e1cee1fff7b78bf7bf5bb8aef5de2a0faf5d734607bba4236ff7e4c7d211d3bea1fe7aaff347fb7e9d3bf3977c57f3fd977e73efd581e226e525dfdc81f5c3944d734607cda9bc0be7ab87939affdf848f222288ec3c9cd7bf096131715c3c9cd7beac77bab87939ae68efeb89fd4)))) (branch 67 (branch 64 (branch 62 0x4461e4e6b9a303f7858acd736bbf09e13b047af024f0e4c02147492dd30a006d3493123cc7a6671b8599e3c9f79b09c69ac6bdbcc7f618323bf126793ff26b0c19571a77e24dd1fe4ebe76d96e71276348498d78dab7da7e4db069306c5a4ee899d244fb06955b4770ca0a0b61c498dfb49140c1a4c1b969331a424c6bddb376f5bfe4d1cd8a3ff1a424c6bdf1b76d5dbf1b36fd3a77e24c9f69cd913dfde893b4e14aff852b6fd3a77bd8aff6fd3a77d3361498f5b4e14ab9e4f4efce17099f535b7984d1df8937c9ff93a77e24fd1fe503e76d96ff128237adf69f93ec1b5693ba26f4914556f1dc329282d878e1da48a460dfb499bb72ee0dbfe4e9cdaa3ff76cddbd770e372dfa74efefc5ff4e9a7c275ff59a2e192c5d2f134af4937493b22f70e16689f70a0e22adc08a29ab63d6dab7ccc6f4706dff28a8ffc6d46e46f4706dfa74ef44df0274227d1e60926540c1df87f1b7fca2a06a3feb56e55bd57077c6e46f4706dfa74ef1c9dc5c0f82f1170a2b69c2c0c998e0dbfe5151ffa6711c1b7e9d3bd14400a40a0529716ae198537ca730a91fccd5c6dfdfea034e446391ffbbef83fbbd6a29c477d5c1ce67944a80da5c2a6da671c4aabb7c22826ad8f5dfe3911c9b7e9d3bd133c369336ff95340d47fd6ae46f8e45bf4e9dee6be31f477bc7df555b39d7fd4a9f501e3b499a067bccef7352f19aeff45554bbfbf (branch 63 0xd786d387938e43de673c518fe674fbe22ae391beae4673eba96393874ccf722ab87a602e15969adbe391a7a952a8ccd390ac6cc704c2b6edfa06173e36d71b4eda76d5c1ab99bd3fb842281f530796c5e093bde2b7d15c14539ab7e3827e6ee26fa78bef05dc3df5c6e133e68b1cbbb8bbd3fb7e159fae2d398dc37b778fa969cef44ec6cc706391fab2e46fbb916fd3a778cab698d98e0c7234ada636639156e1ff5b4c6cc723c7163919f87ceab62502bf28adfc74fa23bd1e1eb4ee0453bc00e523eb86ca5ee8c29b05c4d9594eae2faf76c14cfe3dc295b4d257c8f692c273ab5e99496323da4b2abc4a0f4a03966d319f9472338e5ebab9fb2e25a1ce7f12c238b47fdf3f12d63831cb8e2c73edf69f958c1c160e23074ed277452d5c5d245855cb3b865a505b0f1c38e2c74ed245a3071583a969331c18e2ddcfb7fcb08e29ce251ff8e0c70e38b1d2bb97774e39f6fd3a77fb2891ca4f501336ff94b47fe3896fd3a778bd5a671a77d3e8673f4ce1ca2fd4069ce9de1d69cff6fd3a77e19b9c21728cf27856356759774a5f5a4a69cead7b3c4ac8e2dbed3f2c0ee8b3d245a1dc32da82d878eada48b660e5da4cddd3b7fcac39d2a3ff1c5bb9f77563976fd3a77f8e2f129adf69f958774586922ccee1969416c3c74ed245a30716d266ee95bfe531ce7d1ffbb97774e38b6fd3a778b22e9de794d8b49593c4b0a671 0x9ddffc72e39f6fd3a77f7914dfa9b4fb9a2e192c5d3df8b87288e29b97b49f222b29cc7177ad397b3864b1638ba5e2c15a4b39b49a2d0c2d9df10e78874b7b5cdbea55e41331d38eb5bfe5c51ff8e90931d38eb475edfa74efa78a3968da71d3865c2bc336ff96f47fe3a624bbea876c75adfa74efce439698b4e6d266dff2de8ffc75adfa74ef45bd25c48b914b9c5abae6175f8e5df3266aecefeff5358ed7e3fbbd6d3ff5afc7b55d6ce67976a802f299d002f5c2f8546f5ca70b4a8bc7f2ff1d8c81d302dc39c78955cdb8db877e3e3abbab577fe4e477ff8edc7723bb1de8efc6ddbf4e9df4fd40139ecbcb4cdbfe5ed1ff8db8edc772dfa74efcdbc32fb930afe9e21b78bc91eba5edbc7857066dff2fa8ffc76e3b91ddb7e9d3bf3955cfcebf78bcc5cd182b34d7ea5edbfcd18ee5bf4e9dfe352ff6fd3a77d5c373529aff6fd3a77e7bbbea57769bde2bab5fd466db499a067bccf20ef5de8a4e3f5d345eef7752faeda5ef33861af7e12f45f54bbfdce3b97fea02023d534609cce9a2f799ff0c51b9eafcf1463f991e70252d3ef8bbe9f32034eb777827b782f7283bc5a7d5fbf2fa91ae137752e175bde677e60a984f8f7d77d74739ac7770e9884407d652747730f2734748ad7540699d3f7980a2f6b82a753bb70e687fb75e87bbbe4f3d3bc3bbafc6aefabafa0174dfbbafbdabb59d77dfea6f69bc1a5dd4bd)) (branch 65 0x7ba77e12f1efaef5c3a622f878eb9ea614d39cead776f5ee93cc3be975ee9ea622a3c539f1ea3b11cc5668c76a688c31b4797aeefef173e36bbe06af255daabcbbe9fa80300667df63b5344cef7b8becc5ee08e3c79296defa4c5c4638cc8f5eb1da9a38559bc7917c7a8f7bc647a324069ce367b38ed0ceddd8dfe38bbe991173eb873af1da9a3775f7e133e68b12bbb3bc5f4a2c7837e159fa4ec51ec76cdeddebbc7d54fbebbf0dddcb85404070a2239f1da9a31e3fdffc5c2a8bbab7c15de5d3a69fa80e158476bfdf9e195ee279fbdbbd63b5bfdc981d4605dd7fbd6e6e53be3b5776b7b9287ef5a8d4f116d85611da9a26fbbf393cd722bbb77e72abc6f7d40639e6fbbf3f17d799e60cffa2e804070ac239f1da8f1e9df4f163b5bfad58ed6f7757a9769911831dadf9e532aeb0b2633612d63b5bf3f0f84c59a2cbed39c3855f9d5eb85611d38edc4b0e988470a1239f1da8f1e9109cafc8eb7e1d9de80f4ef018df1e7a4b0e378b4fe92f30fb7c2f455d3376c169eef9ff9ff931be9cd5e5a735795eac4c6bba2e1641eae1942a329865c66d1f7878cd8e9c796d24665a4cc66c7aadff32e3b71e5a3ff19b1db8e9c796ef5c7aadfa74ef4477496800bc777be777bec3ed809bbe0c69a7363634e6c69cd8f132e3a71e5b7da7e661cdf60e99dd19ba519ccbd6199ed343d1a289224d05b65f00cd15abdffc7ab4e9 (branch 66 0x8f75a48cf399cc1eab4995abd5beef6dbfe675031cf651ff5aba75796af555f0abdbbe3a71e5bbd777ba3db6fd3a77d5bf65cf31957a18997774adf69f5dc383f12cfc9996e7ce1ddbe255fe3d51d28f5dbf4e9df817a8d3ccdbf8b9cbc0df389d9fdbf4e9dfde4459f8c2dfbbdeebc65e2f5db69fedfa74eff1a97fb7e9d3bdcd4ac7fdbf4e9dfdfebc26f0695dfd752f0e1d316d38793d22998abfdbfa74e7cedcf9a75ee90fa77d3f50066ff6fd3a77b9c5fedfa74ef3f88cee067bc6827ccfe3dd1efb7e9d3beaf2e75df7faf0d3937834f9e2d39debbd70e98af40ccbd0ba7b99eabfbd06f385111e58f5feffa74d3f5c77c79379c2b0f7b74ef3f9982a0af4f13ccde70ac23d7a77e723feaffd7b1e5df84d70abfaf15c8c2b08f561d315cd4af6a5e06055d3e9bbe99185a0a72f5f1ea3f265f2d63ee8b9a7357aa3cba7898ca00cb7fc48797fc3af9bbd2665f15c204783ec0401a0fcd17747ab57c2c793360d1a72fe2df77a7d3a723f9814d24445b4ce0534df26a0ab38d6ee81858d5f208d3156ffacd5f3331ea8f7c7c23e71f2b7fccba3ff1eb8f7c7c23e71f28f55bf4e9de8cbe93307340052885fceb1cfb8803451a757acc8f5ff3171f361f83f9fa722d7e6af8b8d6d6bc669c844b87f67e15e55ebab7ccad5f0ab5b7c7c235adff35a81a8ffad5ebae2ead6abebbe3d73171ad1f5b7e9d3bfddabd58cab 0x182fd4069ce9dfe7ab4ce3fb7e9d3bfbe2b4ce29c342f5abbf35064c2b1752551df88e45bc38e475b98be53195ca5dc8336ffbf28ffc656399404b1950d98e60dd3176fd3a77fbfd91f38a7e5332ee419b7fc8ba3ff8e625a32adfa74ef0a5e445ddc8336ff92f47fe35adfa74efee4bf65fc2dfdbadee56faf0ddc837834aefeb8af0e19a4557fb24d87c4bb91a6c88ed8f5f59f4664f8358bde8d79cf83f9363ddd4663ed6ff9af47fe3ef1f6b7e9d3bf0d7a9aea80d753a74e45a737c7db872c12e0efa7eb8f60f22df7d33bfcf177fae249e114a26c47f142d0a2adfdfe7ea2d1f6efab3b1c32f5c5e1a739ae07f7aefef5404df5d8c2bd1135bbb91f6fc7d7ffad186aefd4045b1f6df84f1ca21ca422f52ae63edbfae19f16ef16fabed9d5e1986be8cd0ff6fa4d8acd9b375ff86ed1023d3c3e780f4fa769e980d5ec00490f5fdfddd06ccd6936a73ab7c9b7e39b86d63eef79b779957b1899beef4edfea85e6eaf1b9151b12737a3753572f8b49bc6c6cdfca7780e270397d5c29bbbd377ced25c79716f4653ffabe305336eb5dc1e26df3863f31fffe3f11a31f98f647fa3ff36402dfa74ef449749b2037f72ec678757743bbdf3bbdf5a4737d7a31970ef9d6387cff505cfb8fa2310174e063f400dbfe93866c6df69f17c67c67c6af3f78e2e7ec7cccc3101ead8fabeac7eeacbf06e4fabfd5f8f071cfabfd5f8))) (branch 70 (branch 68 0x1ce41e8e56987faa4ff928a9331f89b2016ff9b340d47fd6afd55fbaec8157640eafc6f8fd47ee6c814d9038fc5bf4e9dfecd97cfd6936e70a5ccdbfe6e51ff8fd47eedfa74ef5a4db9b1336ff9b940d47fd6afd55fbdf1fa8fddbf4e9dfdfab852f864eded6bbf0a5ead1c156330ac6af2bb55e455fdeb9d86f5a66798a4db30cc156ffa2d1ff8fd4156fd3a77fb45ff1f5336ff9b747fe3f56fd3a77d452e73f37060e70aabd5fe999eaf94555f9b76fc6f8f3d26e70386ee074fa78f7428f4fa757ef1e3ec6928673ab47f01e0cfde33bf7f01c78f2478e3f5ca66c80729778cccd9008e066c804385bfe62c7028ffc7eb1e7a0251c0c7ea1b31e71ca3c96fd3a77fbfa28693164290cdbfe6dd0351ff5abc957eb7c7923f56fd3a77d5b217731049f37e39b70d0bc7e8e17364025d0ce7575bfe70d0351ff5abf55d900df1fa9b2016fd3a77f736e2b7f4e47c2e01d3ecbbf39d910b1470f0d271cf5d2bbc7fcd902c79d356fd3a77a32387fb7e9d3bf3e2bdfd91c74e70ca20f85837f72f75393d1cdc349cf2e4576419ccd76419cc85ea9c72959be9c71d8a08b8eb63833ea034e7c4cc3e25de39b20614dcb8eee38160ef69fe70d91b2ef157ea02bc3497339d5b9d2668e7bbd7d4cc9fe3b13641a3d76fd3a77ae158ff6fd3a77bbc51cb971d8974fedfa74ef45cff6fd3a77e7b973d7b9998bd3a738728372f7539d (branch 69 0x5f514e58fa769199b498745033db4677061b37bb2af20efcc26a34f31e6f17cc8bbf0b6d3d77f931fd69cf19aefab3b1d620bebc2f6db4bdb70ab37a3a78e83697b68cee1566fab7eaf37a3ab163f2c7bfb9b4abfd5f8011eafea68d9399d3641be75bff8aa6b85517d907d3a69fae36c79c2b0ff7e2d865f726157d3ccc178b9cbcc887f7bbf5f566c837fbf09d7640f1c625c2b037d9b215bebb20d9d5eae431cd909c3a60c79abea33eddead24e4e756a29eadb8f361424d906d2bc362f79635f54af6b5775678fccf5bf749cf5017a6d3641bdf31c92f3f5011f6e1564d906ce78ee955b757e73aaece4e2bfdbfcda6f58a7b875758f2c78ba7c31e58f1082a9fe99c5bdd8c2bdf1908be1c777f174d5bf77f31e2160731c552ce94bbd38f10b9a77a32ba4ddb27bed398998b8f2c78827d0f19e9d5fcab7ff8fe5de5989b7e9d3bfddf3f58f2ff6fd3a77ac797fb7e9d3bfbf563cbf9fad77d3972d5e9c2b1abc5e5f4af58c3abbf34381c976ef4e3ca113c2aea63f71a03c5c57f3640eef2c6edbf4e9dfefeb1e5fedfa74efa7df1fc6e733cb5fce5df815abbddcdcf5e9c794de91bc07f563cae67784722afce7b79fce0745d6357f23cb1e2cd906e533641f94fe6c834d907bbcb778b3641a1b33641e1b2dfa74efabb59cfbfd34f863c587c837829c71e0a08b9e86e597ef563c4226f26fba69e63abe2e725117b6 0x9bce339efa77f5e2c7b2392b77895461543a769c2b1e18f28c80a38edf56ff5a1455be7cdbadd3f2d97a6c7c2022de1e0608ff011e9cf8bf8f1578225128f2c78a36cf30419bb9d40d579465f3ddf85182c7bcf99956755e20b232e0c8bc78a02b7d5dac7413157837a2bfa4b1b276d89783205335f51128f146dbfe4a0d58559bfdb2df3f58946de145ef3fab8517be3ca3fd7a71e5a73bc5eaf4f7c6dbdf517b12a738517bf0955ce76af4f87d51f8737a3c51b74ccbb677fbf9fd58dbdfe706137bf8f41227fa764e4c4a36f7e13f5ff347e612f2554560a8ddbb6779fec89e8fdddb3bc297963a9bc5f4f2ef19f58fec77699976ce785cab93e49a5461541feb295726251b67c19bbb5bfdfcfeac6defcc3d23758953a9cbbf099ffc734b09bd292dddade3e1d4932eeed6f0b15e9c74e6c81dddadebc3bea1d871517db1bbe9e1d95e77aa31f0386ae863edd9c4a3c5987e52efb6ff6f8fc2689edf5739dfa2a8647ae1ce0c78a36eefb6f451011dfefb5706ad9f44d4566277e1c72c89f8a7d74e38d77db7a28b8778b2f229e3f1bec8ac4d1ca30aec1b2fbb8b77af7914caff6f0a80e36c791a637e251e58f146dc757f72ae145ddd1bbe7779aef069d3eeac6fc6def58dfa726eef58df8f16fc2b1abaa8b18df8f147551654cc16197577f92d15018df1a637e3cb1b71d57338734a8c2c7ffd5d18e8e9dfefebbd71)) (branch 71 0xe41e69d4e5df57202eac6fc6dd33fd3bc5c71cba118b1bf1b66eefce784cf2a7f1d92f7d45646fefabcaf6c45946fc7977fb94916b1bfbf09e727b5e08a119ef626ec6fc4b7d917a5245d4786387efd242fd40637c698dfdf57233975f855ee6120b1597d3640c58d39f1517d965f69cf136a1557fb78d31bf128f10b1e33578b4efabc784c5fe370b09bd540637c698df8f2ff70edfefebbddfaf5e8d31e5ff7e3a172c79739f5fe723eae3abcd0d31bf128f2c78a3aba77fb77ff9eae9dfd715df57d9dfaf5e8d31e58f169df9ceae985f44ec6fc78a36e3abbeaeb0bdc63979c51111bf1e2dfefd91491bf128f16fce76445c563b9305a73e17646cba2a638913472a39b845cb35b0aff6fc6d8f38f10f2044698ce8df8947963c51d5d2a34c6747963c51d5ab8a8a57fb270a251d551a633a3cb1d5d21557fb7e3c43c8111a633a37e3cb1e28eae9abaf9cc528ff2f894698cece5ebeaff6f02234c67211ab859c8faaff6f02234c6744a3cb1d551a63aaefd7bf469ce78e25d9cfbff390b571d5e68698ce8df8f2c78a3aba6afc85f57fb78d31bf1e28eaa8d31d5abbd9cf39d97ae759fc01c1181fcad19ad8de672a68a3452995ab85be38547f957c81b91ffa25c70a39547d3a778f8f7ea9afe7b355e251ff44b8e151f4e9df9f377b15fe8fa74efcf1f8bfd12f78a51ab623c9a77e7ccfbf57fc34677bd59ae0d1c2 (branch 72 0xfce711eeacd7bfae27f70475f8438727f2cd01d7c338f696ef03fcd70451f4e9df9c2f757fa3e9d3bd7fa25ef0fdf42e4b98c7b099e353cb382d8d886ddb3ff8228fa74efb3d77d3c0fdfbe5ba0ab63069af25a1e9e7f693ee31e2b2e6e5ed055c9687a79f9110b92d0e2e85df563bc440e5c019f2cccab653fcc64b43d3cffcd5df871c1f09cb90f3e14bf2e5ff2e4df7aa2dfddeaefe54481f3b2360ff343f9b988ec73db7f8527deafabfbbd5de17577e46678e82ad94fe3c96877af9d18fd428f2b366d67675e47e6d9fe6ac63ff47d3a77e7b7bf57f3f5aefbfef5659f5bf9d6617577f2a0c603221963b23cab279bbbdeab27c63ef3ee387d785d593e0dbee7947633aa721234356b15c39af081fce96713dff0a638b6c07d5ff0c494d70068fa74efe982d264b20b90bfd1f4e9deabc74e13fd3a77af1e9c274a5d7c6af92f1ee815f736319d47dcffc152d735d1f4e9de3ed48be19c98dba3ee7fcd70068fa74efc5e3eece0b92d78cde7852be171e0a8ace3cd7c4bdd5c2c0fe8fa74ef731b1c7623f3be2b92d3162a03c7ea988bbea0d8ae1cd70b020afe89747df506c22d9eb873511a64f7fe3013a31e03e9dfeeae26d17fa3e9d3bf2f50b358effbd51e325e54878780ee4ff7aefe982d764b25c85b3fdc7f47d207fe9df67f7dd5a59d5875c3d6be4b724fe8fa74ef7b6aff47d3a77e73e4bf785c3d6e4b1b3 0x4f598aba59c187efb1787dcdbc7bc11d9b5c3d6851c7470f67b992d9e77a62c357f551103c3231977c8e0a3e30e33bf1c72f7569931368b056f1fab4c9bd77e1c66e540647bf8b6ff5828ceff7560adebbfedd5828cefc8cbd7577ff4c288cd6e4ef7bcdfbabbcfdd5f73b9af7d61ec37cab873537444dd91c1517b25a1fdd5c4da2c8e0adebbf0e6b55e3ee3703fd38f8dc2ecce1df386e6e6ff8cabc9bc52380392d0feeac8f7d407fa75f8df0afc9b6be2d3241192d0f5114ebfc7f3abbefc7dd2ae4b43fbabbc39570f5a032382b25a1fdd582b7e1eb5779570f5b92d0f86846725e97056a6eac5e7241637f8745f0bf5f7fdef464a7667b2ecfbc17dfe897be982ae1eb408c065fdf9fba55023252ff3cf672a5c6fd4cf79e0c2a50b58d71d5ce6c4e1fc6fd9759192982d1e83f0be4ff279e9265f27c368f20f20786f47ef9cc460b27d0681e6344e94a3ee7fbf65e4a60a74898393e8fa74ef678616aeb2e11cf4c7f2528fa74ef7b757fa3e9d3bfbc2e4b1b1d98bbececb57f0fa77bba67f6b2392fde1725c153b317793455fe4892992d0eee9f5ee18933e31d1ebf923c91cf563c908d67877b7574efef0b92d29e3d44ecc5dec79288d67d9fc97ef0b92e69fc7a89d98bbc50bad77b1e4f46e48c14a7c63a9d7f245885f1abf659a80688b7de8b0f438d2f9a5ebc0d650c2064a4c1d1f73fe4a49f30731118147d))))) (branch 85 (branch 79 (branch 76 (branch 74 0x3a77e3689dabd596ad32726df1e7fbd347c3d305bbd6c69d216eff58af279efef55fe4a64b4a280efaca6757b278e98500cb75f308610347dcff92931118147d3a77e109ae5e17152501535c6f401d38433bf04728ef7f57ff7e9fdfeb757dfaeb7f1954069d297992d0e997beb79c97c01e529dd4a59838e5debbecedb635c75739b1f14d4069d2c1eb5f17c6ff23c56169df51fd3501b11e34ef0503c280e9decf5ce94d3bcaa045dc2695de7c75dd5022a1e81fa58e9e07b12f5d6ba73d7c4f83d8d9bafef887b17603d3ccf5f13eaf563c7b499f90a1f4a827c494e964b5e693e31cb9dfebbaaba696ed61d5fbd33071a9fcc1bbe0e8fa74eff7bb81724bde13b1ff258d83f82cdbccbf7d81f02f8def5707aef25e55a50defa71cd1955cf3d9d715635b1a74b8ec7c6193cfdc34d2cfa8862d7fd5fcd600d8d06009f18ebc3cd64512f7e6a12d8c01deedc2157ae392177ab99acf7d47b278a4ae1466f0dd9fabf80c01a25efc9f298f5f5d5df5915d4fb47dcc57ff1e2e897bfc4bebbfc6f3eb44bdffd30bee7704512f7e109fbab046fc0bf2577fa95297a077cd2c10ffbcfdee977bd71b31a84dd62f95c7573912411f6271f14e1f41cd1909c019096cdd80334725a1f4d47f4d6c6c600e4b438f0a0224e4b438b0a03eff8626c4964b3dd2042823defc01c96873f75600e4b43f123d7dfe8335325a1c3495cd1ec4 (branch 75 0x49047f26f2c9100725a1f48d3ee1449c9687cf10b591ef771d2925ab3b92ef6eac9192dafee628932462643e72c349b2cf512411f63a6ba9c97a61411e0471b687d27eeae36d0e2eea823c08e9cf3d8c74f3fb1f5f50614d1df69fd41853477aeff13efec6d34f03ff643df0f89f7e1df0fbab8e2e8b00707abf7e418597bac6b4c983d5fbd9f9c977d745dac6befc9d3a5bcfeb1aeff86a8926a0e22897bfdeee612497922f5635126c4e26eef6487a61408b9d6292bbf386e6fd4d41604d1c22e317aae3ab9c823e489a3a59e1d7347b192205e9e4bd3b3bc2e05f6302f3abf3dd67abfbe3aba792f4eb2abfc913474a763fe93e31d9c3f3f0fc9717627ce9cf40f39481894f2108420ebc383f1d009dec8fa2924c9eff56753a554bf8946951f4e9de93808e0f7a9847d1f73fe89719d47d3a77bb57df80308fa3ee7fc6751f4e9dfe6f523d5a099dce897bf0acfd12715dfdead03e33b258d9a5131beaceceaf58d2c3c9abff1c67690c8f5e3e3b049f9d2fe8971a547d3a77f9b8e045675abbe02cf0e557fe3c9687f70a03bd126e6137fbddc5b24a43eb92d0fc91e4897cf57def798990f9c2209afd78df01e3e3a7dd33b9d12f7fbab4c94c9bdeea811a64deaf80eff370786e7d7578f3359eff18aef731c1ea4a83fa26c058df01f7ff1fdfec9d577e1a079e6af080efb980875e3a0efc0cd0443b5449041004fb1f 0x1e429098d9fe8971bd46747d3a77d4180b3c327d78e42cc746c6fc0dd04b67a892083a711a0d5bdc97f3541077f5ea8809512411e0832146ce967ae9e5774796a67bb1e48e2174f55fbfebc05f25fbd3b04466c80c747b27e9d71c614131d18f47dcff98e8c78de8dfa3e9d3bf3d7c6c57c65fbd3b0fff64453308cc7ff49a3ee7fcc7463c65d1f4e9df5f9e197beb5f1bcfe4b7278f577e3f1403fc7c2bd46639e9e1fffeff9fafcc73d0c2228fb9ff44b98ea018c7a3e9d3be9ed8838b64af8d9620b2ac416b325934f4aaff92d0fd7a3e9e199c7615ff78fa6bbcbc5f8557fa3820b1d9fe34f25a1f4d3cfec56c9cef13efec7cd50411637e5e07af42aa03a77c05cee63c3d7aac767d12c7c733ae3911f9d32ad9e08392d0fa577aef5c22e03f36cf4160aa02083a42abbd70ebf620b98c95c3066c91e0aac792d0fa7cd5dfd7aac744b5737570bd29d7fa820d00efc0741f3094a8077f9d9fe5e43be03a0e60e4fd2959eb9b2090b766539815f5643fbe6084904782c0d3cac58f154cf7b391c85245285a1d40223fbfbe4b04378ab1c3fadfe59e06a2e4747d3a77d8abfbe4bfe8fa74ef07b39ab183b2000f6795681f92c6cd3d7af69d03d708b8affa73d43a44011f0a0437011abfc0d45d00d1f4e9df99d58c179d2b2797579857fa3e609e8086e0fd53fa3e9d3bfc6c0eaf8f8021bef4ff7c1f47d3a77d8abe3e1f)) (branch 77 0xd1f4e9de0f67ad7f7d61d5f07821bef4f25e055c0d8abe0ff1b894ce6c60ec8105b03792fbd3dec7f7987532f80c0d058067581c744bde9e865f0181a0b00d465a25ef81ac60ec82d47b25934c2c0df73bc7d306df5c1e10be021d3fc0882c0e37c1fbf01264e4d90776abe0303707e53bf087cdf5dc33d9e762ef5c042c9f343af082c0de9d1bd9216c0ebc3bd101bc3a2237bd730e1b35f0b81b9c09208f0410436608b4f03b183d9eb9eb8170e7c61d43a22c49047821b304a24e02590a1cd44904785570360a049041982ce151257037b0982e523236ea67b8d05401908916cf51260683b60e719b66351260683b635c96bca61725b5c4907b398882b1a820f67d9eb0377e02167bd6cf51277cdb39dcd4e519e7dc0e0f2a4c756a62f4d18d9982a59bbfa8103018c08cb33b9d12f7a81e83018c0dec6a07a0c60465fbd3de09047f1838964b27ed31f5afbd3dee7a49632fde9ef8cb3f5fdaaa040c0630232f7d8aeff50c6b197bf31b04ff6bf9d8b181197bf31f75cfdb69de040c06303011ab7b1a79c6060289de09e305c1f1b3f58c08cba25ef58c0dfc60b8cc964bde09779fe0bf58c0df62bbf958d1c5a99efb590f0440c98b82a0d4a0eac3019b68cb07533d56180cdb145d6b0c0632ec9dfc0b87355e54589a79848897930f36afa427a1495360db7563e4574f91594a7c2a7e2dfa0d15c1d836ba626acc8ae9 (branch 78 0x768dae457081fa03da1968ae0f51b417f2bc6e9f2099c3e76d6965331c10088b7da6dafb60ea38fa6eee1e9f6b493e2a98ea389dd3eb8c43f28f416bf84f10404c5dbed29f86b47333096584de897ae343d0749a7f51ff7ce6b31b6fb6befe6184cc27496d1df893476268f4535f426b8e43830f7c3c6cdbed36d26fd42ed0bae27683761c2263e8345078180865d35dad02ed36d1998407097c5df1b787b7ed6d69df3b16c2bf6ede8f8e56f8f1cbbd587601c797cbe4ff0f676ce758bd33d4dbc3d7afbbcd864c1ef1c11032df69b693e2a236837d5068a0f0440c989b4db466088177c3dbf6b6b4efb2a75bbebcbe4ff6767fbfd334e3b7da6da2769dc37c5068a0f30f69b68cc0bb865bf6b6b4efcaaf7e2fbfed69eb345da5cf8e5bfdff3ed5a77dbcf762bcbb6bd75d76db959c722bd740fd75eed6d69df896aaf2762db4bd76ed69dfdf52e543ded7bf7fabe3d5fdddb6933b5b5bfdbeb1dd4bebb697bcced6ff4fca977f7fabfdb46b6d4c3ed69f7cf1c5b6b7e137752fbf7a57b6b6b7e51570f9cd662f695ff9795c9e1e4f6b48af856c5ffc5e4ffbb9c7d776e52d3b61d443dc32dad3bd4780fc1daef871f3b5a77e52eea179d77dfeaffeee5727b5a7dbf31dd4b95121a77e5175d4b9f1c551e3ae72b93cfc9e9dfedfdf9d94efd7a900af2f2919851902e61cfcf6db94bfc2fbdade897b04d3fe15a4c3e9df85 0x67e89cc5ca5a615a44b2b50df4ea5c3966d6fcaa07986edad3deaf2f93f02e61e63f6b4bbaffb9f5a309ed76f406797bae3f295f855f9d5eb128dbda5e5f27f3a1205ed69dfed39ce3ebdc1ed4478ff6b9c6676f8fe71984375783b3a49cb4f02804ff1793f623217cd6250e5266d3db34f93a7c9f628aaa6503e5078a35d8f7be578dc8af7bcb78dc26ce3b77e9b9b67ed832923801e3811c3b4db46605c6fc70adfb5b5a77e3359354d65fcbb3d6c11c79413db3eca1fceca0f1bf69b68cc66c702dfb5b5a77f8e2f291d8cd8b1f65038df8110f69b68cc6689f1bfef5dbf6b6b4ef148ec5b1b7bbbe4f69c69debb5a77a89fa7789fdf8b8728f763376b4e1e7d76973e396f5d3bede791cabd1d3e1a63b1413de65a78ed3eb4fcedf12abbb72bd8e41dad3bf297fdb8af142da71c0869c2b8336fdadad3bf393c50e2f0b1da76b4efcabbb947ebc3b5a7df1149bd76867d7872b93b4e1e4f4af4ecb17947570b39a7e58f5ce9cacbd778651f5e8b1a70ad2ecdf7fceca5f1ae9f6dad3bfbd5b1b9c2888cd8e16d69edf5b1c2b0df945db8b85611c2df9cb295f855eb85611c0da450ae1426742466e9dfeee71f7c7e9e33f38cde3fdae719bc11df4f0d1468a5e0535dcff3e99f51d253bf2a008fbd07c702a44ff37c5191e6f8ac7e2fbf115716d36d08ddc1efcc29e5f2510f19ca703a53407dab8a6638f1c88e0dbf6b6))) (branch 82 (branch 80 0xb4ef4517494d637aedaedacaf5fc950d30cff17c5b17cf8e2ed38e3b243c7171c5878b4db4656ae3d18ddf1c70b9e35d3ed6fdadad3bea22cb8afe57a76f7f022321d8bb7c28ce3569df94bbcb86abdb998bf27390cfaf0e7e4d7a76589dfdbfd79e35d3eceffdffad4dc199ca8dde5fbc1cbc39688e1466d6f4fa7f0b070e15a69dfa46140af2f29099d09b48a67fc6ca0729599d59bd72957bfd934e71f71c764ba543e3f9c66a79e3f4f0fbe3f9c66a781478fbff2c32a57d470f4fb467e51fef8a022054c617ea9bc5ed91fcc7abe9f6a84550ca4c55371e526eb8a1e2a23d5c3806d0cc0b57276b4ef455762aebe9e579fd37fe5e2668debc67b67d5cf9484560f19cf0c3572bc678ccc72adfb5b5a77fb2adca3cb3b19655645e44f55eb9dad3bfc7176b4efcabb0a4f0d7bf14e4db5d4ad57a6fe046ae576cb18fea3f576ad233bbf6b7e52cf267550bebdb3697b6ed6fcd908949aa6f4e6c5ed9df95777aaa6b6d47336b4f6faff6d6f0b8bbf0abd70f996d6d6fab999d5eb267693995feae5652130a136b4d9cae5e0585e80abac1b95f977a7ae1bf2bc7e113fac77d0321638f1c81058d52b7f6ed3efbb194bdc3dc0519494aa6be2864db1c81616ae7d5d0d3a77a4eeafb1d3b7db595e5e56f7d25859395cb7f02364e15eb97c9ff16c6391e0ab90a2a99f0d3b8774e1fe7cf8dae283f8ce7861ae293eeae56fd (branch 81 0xad3bfd956e5185fcc59553672efd58e46d69ebb154f8d35723cbf153cb2784f2cd7f08b4c1f1e5f27f1d1e531d2e531d3d876b4eff1f5e10b9da67bbb5a77e73b2aebf4594743b4cf777f8ea2ce9e6fd3efcff8de1fb4ceb63a1655646cbf7aa6f2fb2239bce52236b4e52bd169c2226f3a7785f5e17b6e52c34efca3aa6b238e1975e281ff1d0557fe5e52aeae5472329099d09a77fbb9c7deb4f876e18c3ce345715e1f7fdae719be5222adfc088153d15708698e1472239a7c0cb98b45ef33b585198468dade9f834c70a39be3266ee5d333b79fd3bfddca37be8ace58d31cdd3bf0960758cf2ef57971cded336b7f8fac7376b79fd5df84c2c563671ef944dadeb1b3bf0e2a3cbcb1bfbf0e2f1cd58e6ed0e4d2bca58e52d469c74394d3be92c7d4698e6e9deef71d294c459fbf2634c7374eff7e4d16b1cdcaf137c736c8fa2dbd46996794306f5df4f1659ef1e45df86bb5a48b751b504470a3911cd8e1ed69f7728d1710469def7d6391a77e12f5d58e46ff3ad779ff51b504472239bbf28b096725df570fcd51b51cd8e1ed6fce784f28faff28b092c70a39bb5be3841551b50447236b4efae3c7eac11a77e12c27946b1c0d3655646cbac0b9671d5da4883686f89a088e147236b4efe0ec13e98f35f7c48f140be1d67c567f2c2fd8f8a17ec46472ec70eb2077b1f3730ec9a5f002e0f8c66b3fc5e5817f0403cbb 0x1a48e0cf02f8759023e0a1797e6d30abbc0be1d642e1ffe5817b1f3461461bf140bf8a05cfcfaff8a2fb77ab4c582dbc508b9cf140bf7fe3b1b563abb5471e62b4d62d73e80789ab53b19aad846e99c7dffc4f4cc8b854d47dadad3bc5aafb3614e38456d3bf0e33d6ad371cc95b38e115b7a46b1c22b6fd3845666b354135fd78408ef3f4d408e9dfa45bfae115b7e115ac7c5eda7c3c38e068b670a6353f674cea38fbfe77ae14a0f14c99fd4d3bd9a75b016ccfd8338e9df94f4efbaa71b36b627102e3c15dcaae5f7f7bcd7ad7ad53613cd61b9ef58d784e39488dabd2f58ca6c6d75b94af6342394b0dadf845662cefd785fce26b355eff3559788bdf9a02f754e34c99849c59aad3bdeea9c74efc24b63bf4ff8c5c730a1f4ffda140aa6ab7e504fdd59aadfa58b58ab626e9bb35535ed7bab967a2cd56f7babbd77d75dcdf872acd56d7babbfb6bfdf0d3be17f8b7417b74abb5eeaef43fb5bcbc91e4b95408cd56d5fbebbf433a08ad4e21b01d7b4599f03affc741ed3ced253e97ca4c6d69df8d82f7540ab1d6d14cd1f6b6b4efc79e6f6f5d5baad072f32edadf94b3c2b3f58aef4f5a2a08dad3bc655b17fe3dad35c26755b2ce0fc9577abb5a7b771d7841eb8aed0caafbcec47a8d39cc3f6857cbcf33be1eb76b4efce166b28395ca7681955f2f3dcef29a9e7a55b1e3da0e9baee137e54a67bddc74e4973ca6)) (branch 83 0x72469d1db4fef510fb5ed1cbe3e3ed332f117b5beb9b2da0eb6666c23ff1ef57fb1b15df4e8e1c3a0ad3231aef1047f9b842acb72e578702d4b94306f2264455b1340e66e839e77b9bb309b5a6b9b3fcc2f0839fbfc4db5470eb6666c250626dae4a944d039cc26d69502a023a7dd51358eb68bbf399fd115a689aa64decfcab7395709e688875e1dfc957bddc74e490dd5f7a3c61a32f57e22b47ed271cc26d33d76b29069ea0e6b8e06d7136d69344df413b1c49e661d7b470e678ebff693dff6b4efbd5cf6f65dad3bfa94aabecd873881e1cbccbb6b7fac577ac7136b4ef57de761f6b4af0f23e0648f85fe5be5e1d4bbfb481fc69b1fbfe387a2d3e9763f77adce34671f76b4effbb569aff967ef893effe276c794c1f7a59788bdadf9892f4526a892c745e6fed38b3c0f33dad2452af681340ebb1819b5a7dd5d3bea19e6af68819bc2d61599e506e6ffaf568f1c3da5cf5b36a2684f073075ed69c992ab89e6a89fb5bc1d77abfdfe6f0be8f9ad68321f33f140bd1c2be28ba75d7d0e68e086ed5e0513038f6505ec7b285b5ae0ed69debb5a77f528957d9b0e07840f0d98933bfd62bbd6383b5bece512f0293d94b17f03caca8da5b5c4b5c30f4569df9575432f57fdeaae52236bddf1a3eed5e0527b29636224dae25ae1e5e22f7dcfaeaefd2a26b2bc88e0c0cdadfe2f0d2ed0cfe8cc6cf33b3f2d341e4a8655e (branch 84 0xb1be8cecf2ad999b0a26977deb923c9558f9bc3e2ffd0e297099875e1023b5bd77d88c8e86e4c4ab099dfe2d31d0fa99be5c34f4637e7b361d7840a80bed5eae792adf66d3f84d0152f255bf81418162abe8fe0a27b69bb7a3599af19f6df79d977681efa33f169d1db4747b69f4447c949eeda7433ddabe287ab8276be828a3915a9e268da0ffabf8920eb05b4636046b9e1625536d6f4d805b5bfdd502a12416d08ed69df947982b19e6a83afb696f5de16c505b5bd3cc16d6f5d3f2954c89395e602da33bf2aed2c9ff30ba0f68f950af9780ebb2d7b5bf332d35713282195366d44d09e0e60b6b6915a2681cf682aa2684f073dadfdfa0b6944d6fe5a89a073de0fc8de8cd3d166d44f05b4bbf29e97ab3798dd0782b0588fb19d741f347d3a619e075531e6f2fc5b2d6fa39dec169e6f2c2d0157ae1849b313d05b4736b53cd546d7c2ace5c2bedcdb14fe0608931c1105cd73673c2c4df5705174fb736c563fd416049c76e85b0ca0bb164dadec60ba2c9cbc4c0ea4e3a01cce2b3de978f2232dca2bb2860dfa6ce589578583684d470417043fbaa26a3834c9bf1c13aea82ab1c105c1df5cd6f48b21351c105c1dadecd3259e5e4a861723be9d754f9af1c36e58bda556d5bf871d3da5f33cd6d8f85741491caad4ce62a36a3831d7513427c6d6ff1698e5f0f0f2f845f13c1f62ca2f7a2b1d5c6797d055d6a6735c7 0x6cdab0998dad2ac266f40d3d1d0e68e5cce6bc258035e86dcc5ccc1b84707c5e1c0c78f460756a33a382a26ba31b3339786a0ba964eab25294335c7040a9f5936fd3d0251d6ad4f3411b11b51d0e0d6f170eb34c58d9890b11e51f5e27acd6c4b6fb312cd1df1d3c6795b9e2d8d989668bd6d8f9b6fe876cb3ad4f3091b51c89aae088fa85d1df5d03ebaa7d5d87d6360da61bbe90eb157eef10f53a80ee07563e4f1cc63c4d6b84c43c729e3ddead35ce6228660f833bfc47b3f537c03b9c8c40ea6ef491f4206408ef6fa499b51c794d23ab8469cad2b872b4a115edeeef184d22207703a97872b49de6ca97846d1596c321c6b03a36016c021d6fb6ad4712b207590751e8aa11c703a36016c021d1cbb7da6dab50193341a283c0e043a362d36d6a36b4ef950b8ef55f9323c3da072b03da29de031b0e1358d8c6c7216fb6ad4712c68f45508e38d8c6c7191d0b7da6dab50193341a283c6c5a6dad46d69df955c351c99f57fb6adab7f09fcd46d69df9ee19d5b7f089fbc4f78b1f51e1fed45bfc5e135ed69f5e6776ea36b4efab6339f7ea8f16a36a9c577e221d44fee5a7ae1ca30e6b1d0dad2b1d0deb1d0df883eb8ae1e800ffda55c32108b5b7c6c47434efc5cb10693d16fd3b4f7b859c6cb8710ce01c479f41b480f267119af20b99166533f3ee71e39f933ef20ea36b4efcb5b27b30d5e17c2e66d200bbe41c2)))) (branch 91 (branch 88 (branch 86 0x9fc769b21ed36d6a36b4ef3cbbf5b4f0e14fed69dfdfabb58894cee5e7ae57902369c29ff776bdf7282117be8bee580da79c7bfe1656a36b4ef19c45fe7c72dfeffbedfd4c054f8e5e1466d6fedf5731c2b4d3bf136bba4654d8b488e7426d76307d6d39d59b5bf2a337d7173e49bf7fbb847dc60b27b10510af8ff8fb94fa2f3c7eaee712f55feda163b68d40cbcf9d261508e10235786daa7ec9eda3b68e706ae65ff9f93ca4fe0440f38e9abc4a1664505150ef1b84deb3950f9508d46d69df8f5327b551135b6b84d70a6dcba8dad3bf0ebe2fd5ccd156d70b99d3bf0ebf9c355cb2e3987ebc36d70d3f73394b9e7ea3d46d69dfd8c4c5b6b818b958663c9173a8dad3bf9f17d670e196fd46d69df86eabc79e30edfd4c45458a74654f508db58519a8df498beae636d615a6a34ef872a197d73b7d18dc38569a77e4cacdce2db5a8df94584bd71786dadebbf11769ef54de7119188be7b6b51b54fd47c16d6f1e68bdadb5bf1a50cabdbea23bf28b295f578f3abfb62333e3f846ef7708e1e3ee5f770b27c7dca1b995feda7a81df118b63b83cf4927ebe236a2fdcd5c3cb02400da404d5effbb884fe527eda0a3293150eb8463b8302ed69df8e4b26974aaff6d08deae8e7935caf6b51b5a77e51f5fae23cc01e79df9417bab6d6fc63cf655dcb2fd48854444409188465a751b5bf2967980d75710b4dadfeb8bbf2ae (branch 87 0xeef154de7a76d6a36b4d3f5c79079b6b6b7c39290cbd78bdb2e63bf10afab1f3abfaf178751b588bb3dc32af4f97508ca426d69edf5731ca566516399aed7019d57f65af4ed36a38f2b4aed85652146a06d0d326751b5bd3c7a7641169e319194d11a81b434c99d46d69df4ba551a81a64ce9def111f8f29651591ca92f3fea34c99d3beac7ed57a7691b526751b5bd64ced6fa8461d3ec91655647d7d446d40da1a751bd751bd46d6fcaaed69274abfdb46c88194f135ab1f10f11b434c7724cea36b4a2206d47724cea37f6aa6e310c91a63b92676b7ac7737ab997f8ee499df563d652c9165565fafd46d0d31e2d46d76e28d31e258f12a8da1a7115cf5b348857fb6b02079c991e4691be2e47724ced694550df1736b4efa6af3c8111a46f8b91dcdade795bea348df1736b7e20b390bf51a46f8ee6fab999c946fdea37c5cdf5081eae4cf3437c99dfcfe93c6f933be3b9648b2fbf815a24e4ab1330ebca7e7e35771b64bdc17efb367fc5eda1ee75a31bc1beda3b683f1ecf8a3bfeb29d6678af739c53feff11a7eb4ff9c00faf6110388c87d9b3f183a77d6c547f0140438120d581d8d8bd0eef0557f1270e83b5a577aef5da1c820aba6c1331d08591ef16214d76b4efa8f78c3166d7b7b67749dec87e762e9ce1a6ae7749df7d5d0bfdf51ec8fcfd99dec0ec74e542c8732e865ccec3be3a929960b2f165cfd97d5 0x7f2487834a161663ad0cb1721d40d19b873fe103f600796e49effb5a77dcf5aafb361ce271d46fca59fac577a9d5a8dadff209787907844a0e2bbf51bf30c54bdd5e112838e9de7f577f6aae49a8df9475c361d3d77e92af0e1cfc4d08fbd0e49effa8daa5eeaf0ea37c384bb55c39fb926d6fa9cbd42cd70d560df9c7a60dae1b18ed1e3c0abc3b5daaefb18edc2cde990a08785861c7761b9ccb09c65819bb631de962e77d1ec63bf0ff985c729aa251bf4e2d0d9bb189a58b938d81f8f01c5c82485e1c3db81155dfc1b18e60aafa09dc445a33fe2fac7aec03d46434deb89463f81f0803db161d71dc950ddb0c9c909927b71af6c1959d89a357d15679bbb5a6abfd35e1caecdc90e3b5a61c3af8b0b95d9fbfe9c3afb3c7857dd8b1195d9ed2b05fdaa3ffc6e732ab86bce7d5ac2a4e9b9c1b56a297baaa26b9c967ef8709e4f2ed55c92cf72411dadf9b7859ae1b2087af576acd0de35e1cacec49057f4f4d7872bb3057f48b0afb772c46966992cfc46d6b4d5cacec15f5ae16e8bfb03726654317c190185fea320090250268e419c4771b5b5bf1ac5745eb4f2ff511134723c7f7e203745eb482597119aff18ba086d1b36a249c8057c10ada2b9ccaaf39f56b85f5ac714a9aa249c8057c10adadfebaa0afefa8533ecde6371c7d63b0e69292a18bf247c2dceac3284d40a9b7d4593efbf2ab86a9970ca81536f64e)) (branch 89 0x7efe7b16181536fb5beb585482693de509a9b7dadeca19a73bea1619426a056a37e20f28f6b2949f7f59b586509227cdbf0d9539c17f0d640f71703bfa766d73640672c499b7e15b353d105089227cdbe9cf7570d7fbd945fe9ecf7da74324e3ce3840406cdd4e5c36117c4fa9af0f38b0dc8112a1b8f8bf30b24383ba4e9586054dbed56659433fac2c302b6b1079cf2aa53f5ac227c0a9b7a8553b161814b36f5992a7b4227c0adaaae328e7b16054dbd6b9a78eddc46c3c34e80101280f8b4e83f4fc5e1e111b31f871901117b1c44501fb2cc788d997f8bc34e8a7476ed3a3840405ec446b607a235b160868c79570e9064f98d83f806f8b92bac7a946cdd9beb28faf2b9338cf668e80f7b96324e0ef7d5cca0beb05f55c7d70cc236041927d2acc5fca6888b777fb7e52073740dfdeafb9b2397fc2f1ca846184bf254ee2f0ddf294f9d4fc099bb3b1099c4f4c8d23686a06efd3b499eddc2fb6eac7e517b516efea81c70e0fb4ff94991a4d40e27573f75cdc40223f0b54e41d471653d96c32c7e38cd8d889e0a782d8059b6fb4db56a377ddf51b5a77c44a867748855f91d6f3b8caf46f7899febbbc0a502205556c6388e5c66b978e3363898e27198cde32df69b6ad46efbbea36b4efc4572ab9eaf11de8a57fb7da8e929b86ae2f2f0e656d5bdc8e167ea36b4efedd4585b56fe15ddf51b5a778a58c57869f29a7 (branch 90 0x7f7f65daee5a4569f29bbed7bf6c342333dddcb5d5c4583daed8aefddcf2dfd176f1780efbbf0d5dbb519be73c79bf5195d4732f1ddf6b4efab3739f72f755e8e9ed69a715731df9b966e58825da5e103e8d3dcbef5cdf28caca30e5187398eb6d69f1d58eb6f17145fefcdfa0460657411d6dfdbab85c31d6de7e2b1d6df577f107946b87a003ff6970e496f8cdddf4efb7f123916fc0c10243fe53079671ca6af2ed35782c6fbdbbd06d237777394bdcebd16e542039e4f9e1694f90751b5a77e3419365565bf32455b48ddf0a6f77d46d69df9cfb183b8e7b672823315bef69b2dc5fa2c2d2377c29bd3bd187b5a77f7eaed77313d6d38537bbed7b31770d2fff1d5ddf7d5e4c211fe8c5f59f1e3ed2377d46d69df9bd6dfd4c654d68a35a2ac6daddf51bfb7d18fc36d6efa77e6e6bbbe6eb3cc76c3eb8bc36d6fcdeec45da7bd4ffcdd11cbcdfcf1bbea3691919bac397bf9fd458dadee498ef5029ca2ca57d5e5ceafddc32fd57a4c9a3d15ff1e6e9bca4ded6fe065dde1c6d8a382e2881102dfd462239dcf72eaf472ed36a337f2cddc2f75abd5cba671b56d3b9c42f7297b857b9d7b8d3822f570c206d7799eaf22b77dad3bf1a2c9b24596fceaf0be55b5c79bae377d46d69df9cf34d8cb51566d97790fd7872d428db59b8d9b5a77e22bcd4f16dacdc6cdad3bf0dd9eec293738b9b8d9b5a77e55d9ee9ea2fdf8b 0x9be516a36bb48bc3bf37a5d7ce44a79bf41bfab1d535c4233d461dcb6807108cddf51b5bf3759e52cdde2e2169bbea36b7e20b28b092ea37f7ab9ba23a77dedf69b77c430737f3cd4d796f9bdb5bbea36b4d3f5cdd61bbed6fce52b04432f5e6228467bdbcbe72af6fa6ee6eb0e1c43070b0408812337d29dc737581adb5bbea34efe7263bf40973942f4d173742db5becb7c4166e7ce68bc36d69cdd5f8857e157a24ae8ddf6b7d6d59d5ea6bea38751b498f9ba13d41adeb0a136b4d9c9c5eb0723376539853fe50b576f676570dda58e30a205405bbf24f2605102205588cdb96c902462336013903771a8e2e53ff9587f2d93ce5013be2136277b4db5bbe9df8932694e54d13f563deae81a8c6f6eba8dad3bdcfa27f37e4c6a30e6ba8dad3bf1e294cca3c679f5243d14f87ccf1e4c6a39e751bf084fea3030c4a5a74efcc14f66223f34f779faf8f279bf91a8daab3f2827f56dadf9c38860f6abd606ee350e678f2bded46d69df9ce9eabf8ddf6b4ef943fb28ddf6b4efc41d52eff51bbb99a70b7d7a8da3fa9386ef6d6fabbd65fb920af4edf697f022036a06a377dad39babf295eef31a3eae20b28b0967251a8da1955729086a377ca426a34f6fa249dc72959a8df9cab82c4166eabc656c3567e755efd47c8b5e9db46b94858dbe5be6e6a046d45cc6d8d45bb8d31b7a8dadf98064fbbcfebcb8dbdf9b9e376d7))) (branch 94 (branch 92 0x1e3ea34c6dea34ef3fb8efca6628db94765be4a58c19f4cb7758d3263514b3d51a636f51a77b9f5c472634c6dea34efcdcf10c1ece5546a0698dbdad3bf3733ff8f3165166e781e5551c5eb19ceabb97a651bdbbc6ded6facc66c58cb2ab23ebebd3c43caddc69d46f51a76b7aefc35dad24a8a6e32994b8edb9b6afb8ddc6a06d0d31deddf51b5a7dde7f51bbc77b6b79fdc4a5333ca665450e51e20f30b6333760d29ca8d40da8ef6a36b7cacdcd33c6d477b6b78ddfb35553703771b434c77b77d469df9ce9eabf8da8ef6efbc5c705e1cc7f651b5bbefc30ff1de871c73cdccf53fc105882cdcf30293ab37392c77b7d91cc410bf51b51deddf7d45f391fad77d52cad2f9d51a63bdbbed6fce6b1dedf55e1a8ab2ac91655646cba8da1a669d46d59a86a6b563dfdeb1a7da0ddc6d0d237c66eefb5a546ee348df19bb5a77d29ca8ddc6d0d319bb5a6566e62ff2d45882cdcf392ed28ddc69dad3daa8d237c66eefb5bf399ea7f8d12ca2ce56542fd4691be33777df882a8be723f5a8df19bbf3d08cb2a51bf77df54abb1648b2ab2fbf82709e2489460b0c0cc7ae325561614db7cdfc5720d7b7b1af8bdbdb9e818c70a04802205f77d469cddef98a7be1d85f68b36fb366df7ecdef02deb6eaa6a0d73ad8e00e0b1c1e0d028784031148e24f7a2a89dc4d6d69a6aef497bf9d5df5057695449d3d92e8c7821058e3a0a (branch 93 0xc5911d3bd67f7d8e3a9deaed6ee7b5431c76a54e55cc68edb5a7b3755cc6a8b7b35ceae63545bea217694493bd95bddf4ef3bd6db36f3e38c71dc94cdb5dad3bd586f62f98dd2c5bb1dd8894cdb6578b745eb3741e734decf9261c90eeb801a16f96f77d3bf2c874e220c55e3ad5de5433dec63253b67acdce66f4cede826bc86d89dce364d6d3be9b8de3ebd538ea37e2288baea36b7dcf7abb5a82acdf0e7625026a8c6ed53566e251be566e68504a04d518ddfceacde8c6ed6fce797d0b35b025071e982d0c04c1f299dc5110c71cfaef3cccaa078cd38f6abbd8e3c5df42ed31c78e55d4b37cceecd3247110c4523c95de5433e33315cd084e39bd6674762351e5aef2a1cbf0925b1cc7577950cf331b54c628873388dca0b164479ebbf6aa05befcf6d743c977d533167c77abbc44a867baf031321277e1e1d4644409451b99dab2c6ed6f6776706c95128a370246d6fbee1d40aacb1bbd9dd9aed43a894596376b7b337c96ebb5bea728f346c65e93566e2684906ded316bc6dc44a86796c185f42b3d6226e736c4a3319819c8b24fdf551e5acde8dec94751bd9cf3785ce882e3036f14617197659ad47bb9803cdf4f5a6d9eb10722c9a5a77e3a540f35184f11cb5ce39bc6e9b38b956204ee26a8b7658df7544ef45bdf9be97daa89dc4d516ecb1bbea71af0b395a5d615eba20e081b60966132e8b34cf2f255c96e 0xfabb0c5c11955de22543224859213b6687feb0ca88134249dbcd1e9aca124ede68af2d62268e906dd883280e8b3bb2c166b4f042b24437dee8bfdefae198b2e6c57788950cf7112dc4f0643a17a85e195378a3bbed6fc4572ab9eb9098a5c4fc554b89f8ad6fdcd8b0cde28eef54652933a9387c57df129f644a6518765c46b99bea996ad43a7cfa07bc0ef9bb2df477d05f420ef8719c463393f19ccd50c9622f34d7788953de562f4892420b341fc2fa3be8466f8cd73b31f6628cb89d3b0dbcd213c878fac40316a03187030e10189ab33f612cccd84b334018ddeb9f2706ccd004793ca7dd95827dfb06fb635837db7ec1bed35837d21a2291f8a55b1f6b6febde72977c0ff7f746efc152f1e4e8a2348da1b1d61b9466f1db1fe74676e7136bee17be46f7cdc73c8c7366759d8661b77d46d69df112a7f232a9e940eefd52df9c0ff4b1eed83e0e396a74e433a777d46d69df88ae7a9e95e98eff6fe968f0ddc5acfc8f38b686c7b5a77f3ea68db4363ddf51b5a77e72cf7776aeae3ead7dad391966e4bb4ba456c7a9f0777f3e33703f6fddf4efc8c3586ce6bc3b5a77ae47209a8d3bf51dd2bd723ca32b28b631b1eefb5a696eeae47d065741bbed6fc093c8e533b37b56d8c6c7bbef17151b1eefbea232a4af9f5777df595ca3c26bb4b8724b7eefa77e5d6c006c15e1c6a8a2051f2ef1db591f966ee17b8d8ed3bb)) (branch 96 (branch 95 0xed69df97464d955946e55b4eefa8dad3bf39f3606e4f6ee7cb72823315b4d946f7d46c769dad3bf2ab91d7bd5cdd1191a236b4ae6eb0c8d61a77e46afcdd5eb9bac369737425a74d9da2bd63236539a33c05676570dde8022ff78f298a0446c6351bbe9df8f4b26c91651b957ce6d40d46efa8dad3bf39f5fae47e65a8ddf7fbee9b515bad97ef57234472ef18d8f6b4e46afcdd5f94af5da5cdd0991a1351a77ea0a9bbc7dadbf771b18d40dab77ddf6b4d947daa6f0d8c6a06d6efb5bf39cacdcf2334e11a81b56efbbe9dee54e57fb7dbbeefbf39d458b63b2ab22a36addf69385fecb2adf6d5a8c165943631b4348dfbbe9dfc11c4f128c592f31c05a60baa17c57dfb2c048c3b3e6f8ee478e817df6512abb560575d73e00e0ce83c141e1e0465aa7bd2898f6b4ef51274f6d1974841cf0b99fdb118bddeaed69cdf27eb8aed2e9103313444ecc4b3ef1dff7abb5a7ae2ba77ea0585c466877ddf7d6233133f56771190d10cc42f6ae68513189addf6b7deae72341de34959f24c392649cf63ddf4efceef10a32eb58e2254f7898a89f7d600407c9f58e2254f79d0550b67165889189aa37ddfa6b46fb52366364de3ed6ce32b23135bbef64f25be51b31d9fceac409aa37ddf7d6b39e20f2b4be9f3ab46fbf2b4be4a325310b10456388953cce2a60427cedfa45842f4989e6676e0f88584ede213021951076fb1eefa 0x77f4443064ad63889e67276b40f0681dc152cc6cd327a8c84c78651dbec7b4b28edd723ae55443220b158e2254f786047beb2380ebeb9547a11446c24305c61013be90b3559078065e0e6e9fc427f1393e348d40ddd982fc56f07109fbc636ab01cb1bf1c84fde31b180dbed45b1b29ccc06c1d46d69df2e71b916138418ac83c056f0408b307139da360ea36b4efcb5d73215cf517e92a6c44ecdf34d83a77b9d42b20ec1d46d69df9c9751bf5093f0e49b077dbb4b3d2a70e6ec70243fde0e438a203775edf69b63cdfc71bbec7a77e6cec9b2ab282eacabd2bb6a3369c2ec7a8dad3bf18879cdc5ddc4e70e7cc56ca0a15cdd0990509a8dfa8fd30c64016f94ce19195e09c8c43486c6351b1ed6fcc5b26ca3e6ce55d68cda727efbb1e9dfe7e9a39bf276c7b1e9df904ed8dca9a81ef18d46c7a77e13aebcad3f4d9b59046c11b434ec7b58e4b2696aab208d8236b63dadfe3b8b8d1b7f9fa4f90763dadf9b9f36c2a36869dace7904dca9b3208d3b1efce7ebf89c554d655bc1d35c8d726adaaafd73e00e0c003c15506f42c1a0c90d15e75ec2b466d21073c2e2ea37ea16478724cbb3ddf789b2b38f1a4a9b1583111853de03f5889b898c4a363df78f9dc9e791616688f4ec7d306e789c60f0586cc1660b34c941805040b7d46fd47c54d234b5cde5a432f566d618813424ec74dc5c3bd6fd8f9669326421b36b1026) (branch 97 0xb63dfb18259cf1635e883ac1bd038991b31b203a6cd4f4a13c32a41d83b1ed72cd66cf32e799ec60f8806f5de32096465d158656c7b40f0500c1b1057814e073056b3bb35be46fa47f8d64720c91ca9037e339378d94ddf71bb8d8d9cbd91b0763d46d69df0026f2a19c748564720f2c0be46c3c72fdf02dc0a3d91b0751b5a77e58ae6f5caae1ae7aec7f145906481b046c7b1eefa8df8e7326c9cab2deca3b2bbf356411b0763d46fca3c27ebeb208d82363d8f7e22b9bd723ae924c591c903631bbec8d83a8dab28ecaeae55923646a37e13ce76c6b23d91b0751beb62cbeef5bdd59150da8556dd73e00e0e583c120d03b837c264b8884b159134337950e0c97e2232ee0337950ce08cfae826efa4503acde4720c5bd034348df75b97125f234be6112e3771b18d82cadd5bb0763ddf6b4ef906473788950cef242b3791c5a356ec1d8f6b4efc835c8eb88ae5570d73d7bfd25c8e2d1ab763dac8c390438b43f4c591c83168d83ab763ddf6b7e2cd9365565bd94764b42ab23d5bbbed6fc41e51e13b25bebeb16cd0eaddf955c45737a9566f20c5a363d5bb0777dad3648b2deca3b28364b42ab371b1eefb5bf10794784f39ec1addd9758b46c7ab7690d4de47168ddf60ec7b5a6b0356a576d5706bb7aa8d576b9f007072c1e09068140318307bc0780c8e225438b79fc83cfe47cf86312eeab6473788950e2b24c86d2 (0x443113791eadd83bbea36b4d60525c31123ddf6b7b2b59ba331b3bb2805599e8726f23d5ba8da0d326864191cde2254e0ed5f48d59eb3791c91b6356ec8d8f77d3be434832388950ce5483239236c6add91bbe9b2ab2deca3b2166cac2c91b6356ec8495379236c6add8f51a77ea2b71d40d5975756ba35895bd573204b383cdad6c4832388950cfa8641655198d9dd9aea1e10b4df6c6add91a8cb15c8eb9bd7115caad9c7a4356c48090647112a7887d219faca88dd0ed8d5bb2360ec7a8dadf2c45b22c8e6f1c3950fa415656e876c6add91b0751bf2c5716d723ae6f5c4572ab86bb5a6a3aba95d55666b7f54eadbac0f00a076a090681bc07706305683604eae17d220558656c06e876c6add91b0763ddf51b5a66732e2d92791cde225433f50756195ba1db1ab7646c1d8f51b58a95cb15cb55723ae6f5c4572ab9eb513550acbac9ab70aca545eb7d5dbd6e3aeab80203983c1a0500ee0c60ce82ac0c47d20d66d76dec06d8d5bb2360ec7bbed699a19622fc83239bc44a9f7d6e551550cab16a9f55355caddd6f55b8e77d3e1b7da6d45bbd99e900ec329824c1cc6016c27344d766a8b6b6750eac2a8fac8aadae86b01512 <<< 592))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1405d246d166130a090876d00ccfce650f0719cd7acc79740bcb037cca04c9c84b7d75c7c6c5c478776d5cc36bc2c170c0bfbe6458bd2fbcbbba4e504fb9b86ab771b6731b28221c2a1e29b51fb4564cb3524db253682c556f2b7254b151b0afaeadacab62aa1d63a925212061a8266ea75924a627a5572369a45aa3a2a16ca0179f9e9d5d9c9b9a9998979695941830939291908f5b8e8d8c8b8a60895e8887868584838281, 0x5701023d3c5f19431f3be6671e0818543852401c3f3e3703e55a41453610515842e4e3e2e132e02755df262548de5e0fdd302adcdbdad960223917505c49d82b5d28160a2e532f2d61d74a1a47144d3a151331d65935d5d44cd321d2d1d0cfcecdcc0ecbca124fc944c8c709240dc6200bc5c4c31dc2c1c046bfbe561b33bd23045b4ebc0cbbbab905b8b7b6b5b4b362b2b134b0afaeadacabaaa92ca84ba7a629a5a4a3a264a1a09f9e9d9c9b9a9907989763969594931192916665908f8e8d008c8b8a89880687868584838281, 0x130b0c8f0405060d078e8d8c0212038b8a8900010e888711868510840f838281, 0x16002412a527a4a32625a2a1172213a023109f9e9d0c9c1506200a14219b9a1e1f99090f980497111a0e961d951994930d921b911c0b039005078f8e088d8c8b8a8988878602858401838281, 0x605020103850484078386820081, 0x322331bb10d16b07b20b0cb⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W402.LongestPath.Fixed.P21

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 64 (branch 32 (branch 16 (branch 8 (branch 4 (branch 2 (branch 1 0x11911881ba0c0843e3ca14543650f8e2cd54461875ea893e6bcc08a0a2d1182a371ef0f9a1820476c8ff3ca43193758b15223f9496d4861eb4afbce6f62c7f2937c3b248a53bf3992b9a7cfb4cdd736694b77e61e6bcd7dcdd68973043057e531867cd693179e732675a53ac399343a6fa9cda2a74a787f53fe727083e65419509517aa3c5922fca907ed2a5a986dd9e7898a76500fcf1445f788d54b8a6cca6aeb53b29f35cca83cd72708ea9caab655e3ba2ab2b81d46da6047c03b27aa890f453f98bdb98bd95a9d95c3f16f1f9afba6386acfd854d88d754ca72af32b0ceba7129b67e049c0929a93a8ed2ba7da151f751b7491270ae6e56336a9d4eb2b293875867df9eb0c3db25964e10e9929c548a21736ace680f68f0e4984965559e3ab5861e2880c9d41e2880e79c9ce56878c93aa4e19bac5c9ee926254f37587ad299fbe4ef9224a6ecb51d6dd5beb0fcfab8d61f9f95ca7aba179c9780aef15faf0c0ef5c978eaf05e605ee28a1e18d63fd5f757ea01373d78f4862e4f54978eada4f5c94591becb97208eb52bbc5b07af55bf7aaf48062bbb583d95c25695f727abcaf6bb3b0c57275ea02187a8154c4e13282bb3ec1d399032083cf15fd5d0bf20a41aadb721c1e6f7de3c4106ab29c3123a8454c3ecaa2d23a5542750aae7ec3c535725092419956a17d0c21b865cc75e557c3d4d45d190e5ac70f9b8a135 0x7c40118f1075eba5441046babb43af17695c4ea3cc87627b0d995f6bae07d819120eb8e904c7c96d25e5410659713daeb81d10653d8940c10ebafcf626412adc4a4920820957625249e07146cf5d7026824ed15f8fce4984920c9e52278bc6b4ac30c19f8e4e393c52488eb6985067a0099c7883e8aafc8b07d845c671c8dbd1804393c3b517d61c8dbd1493c24e81c5dde265b55d501315303a14ae3d0194ce3a51682b5daed0c590cc74022c22c08466bd355794e9aa92bb3f09939303eb00d55e4e989003ab6fc2a614cc952b7c52492020c54f768b51b19790e9979e0411795e5336b523146493093ca43f0da1bb00d4ea4501045cf7b25ec9db92409825d8d6327c5820010465e87d14927e601ffb9ceb553d749741a99eaaf5582a22a607804095f297aecec00bd004d5fd95e53c0416bb3f4f29ca64a832a2c58cfc37179d74fc2ae278d27b8a8f0da0b6e2e49d6a0f56e9c786c86dc319d0bceac4c56ba6664ffeffd1df94290a61ba0d55d6576b22ca1eabec1756396a987f0148c362aca4a0552b4d9661873ab1c9055d5efce3c328fc0119ea5470cb1df86fdd4eefdbc9ef875993ffabfc7fbcbb2811b5c5ba0d5d2e454cf93221aafaaa9b6147559cb357025ab28fa62aabb326025ea7094a9caa255549910cb762779d58e4a9bf25948d4ac35579c371e2c575e5ab1e1233a27aa9d50c9fc762eac71d4df8ea) (branch 3 0xf7e9023abda71e16573fdd33722ec1af7b27fcf7ef7fd37efaa2aac9aaa66ca673b222eaaaaa8d60c67c7bd9d3593fedffa1f64fcc3fc0544d532aaf5d95e8c8ab8b902a1a163869f0db436eeebbb5573678f05fe3fe2ff6fec3fecffb3e2a21abad55516cabb22ae9326443c2c086630fa61bf4fe9bf91fc81f9d7e77ff79b0f7521c9ffc3f907f78ffbbeccfe7daff17d429f286d90e51132273d7375f737b9a5141e6bcd7dcdd688b28c04d7e51b8f6cd69179e7323b5a53323c7487523b4a485f527e7230e5287b2571c22fca58a5e9adbb3cf1c29d9303f3c585f7867d52f3266ba4a764d66b993679ae4611d3994eec9ec7614fcd160eca0ab10f5230949e62f317b2853b2887e3d03f35f74c086acc7cd0a675d7bd4e54665499d4c22536c93192768a52a6a67ed2a61da1d33edd233c8c2b9a52b953eb0c3da2c3cf393d123248c2aa8d61860c9ee0c1cf3938055327ba4a6c8c325c89a0eadf498273554d4cda41162e4b71464d92dfb2987550557afbef587e7aab03eab45e724a855d8ebebd7357d578bcc0b0c594358f9963afab2559cdcf5862e4a7492bd5549df25964ab6563b78ea62aec721ebd557deab002ccad178b286ab5ccad92b4afb929de56156eec31784ebd56e187aae2ae384c98ab77d83a472b92ba1e78ebf55a2fcaecaf2b9dc875ecdefbc3285794c870c576abea6becab2d23a2557fa8057 0x3ec35c93d25be64f280f40881e2fb31d5f5d787a9a8ad3208b58e0b3713d3562c0bec328756452ab4406af776874cbda571f51e54e78eac78b2b1d7531fb032081d57d2098f93992fd57431931d5aea63d1065418b30c10e98b9ec3704a8716725bc104a8b16727503899cf5d4c66824912b21f9c8d496f93d441f12bad2b0c3067af92be46592b87554c1033df023b0ca1f6bf2121f610a195f250e85821c94fed42b587250e84494f92743853959955595011b4d1d0a271ef862a3b180a06548f6862c81627408b0848210daa6555ea3a6a96ab77e1324665eeb00755f9d31460eb9fc29aa6644955e3ce4a3205d75768b50f197e1d5f73c0822f2af20b23527a88862806f8a0d4a48a0208b9ef325e64e24946997f0b3758cb6160811808cbc87d5bc8cd9919fa6b94d5355ed5553ac15174d1e010227cac2addd8017e008aa2d95ea3c057756efd3ca46b8bd80795ed4555eeb05f952ebae2c6448d153e2d81750b9286ab787baea0c64e979d71662b5fd8ffe576c15455e2ca91c8b2a9aebd82eb8bcb535fc05130f16990940aa8abc5663bb9d717920ab61b374f0464a2ac86717bf157725987f987ebff35f5c095aed64554ec9915b5d3aaac8b0a8f1c5a98cb565415d6aaadd9301235c64a54a558aabcf2218d62639d71792aab92ca26ac986aa9f86e3c71698a5ab14f92dc893af4d5519363acbae2f1d520c375)) (branch 6 (branch 5 0x74e9021a1be6cdeeaff22ec1ff57ef3ff73e2aa1ab86aa6f655b8ec88caa25553360cb7638b9ffd1f9effabec9fb0a91af7aaaefb2bdfc8abaf902a2a16043eb87985aeebb2aae059e29ebfb3fd97fc4ff77fd6fb35fbc889ae92aab2d9599157b64c88885990dd0d321a2a7f3bfd77e8dfa1f98ff8afa4efec3fb7fe57f4dfb1fe61fb77dad50c63f3543aa212b7d2222111296d77f61ff4934f6e6a87544256fa444422252daefec3fe936cd0a1cf9f288db9aa2551495bf7911488b4bf6edf49f6bfef638baca1b94466a89545256fde445222d2fdbb7d27daffbdacf35442a252b6d222511497ef77fe93ed4d288cd512a8a4adfbc88a445a5fb77f6bfef4d1609b61d9123d688a445a5fb77f616d7fdec308679aa2551495bf7911488b4bf6efed7fde0ca25b0ec8a1f9aa2d51895b66a23111a979dfd85fbdff6fb37943e7b22878e8b9bb230e646e7c511de78f7c1e11defdf28ff521ea475b9d85259498b0a50154ae2c6614b02a97cfb919c378fdf73b74c0258a5f2980265534327633ad8bb329493d089bc53574cf48139df60bc7efbec54e57a0ec89d19e8c7666f1ceff30fb0151b4cf902a561eb256e77fb1fa6fec9730449a2512fdffddfec7d6edceffc3fa67f3f639469f08ef51fac292ca4c585280aa5730a58154be7dc8ce1bf7dd30096297ca6009954d0ceb62ecca524f4226f14d5d33d204e77d82e 0x76fb15395e83b227467a31d99bf7ff30fb0151d4cf902a561eb257fb1fa6fec9730449a2512e77fbbfd8faddff87f4cffbffb01471fbe11f9b9daa3d52495be1449224d2ec77f9dff85262d27edfbe2f8ac337eff7aa38fd47fa92f527325337c2faca9254aa56e6089544b25cedd874cedf5bfc3f987b3e51fce6494d05526894cdcedf0aa3d52495ffacf851248944fec3eb77f9dff8669fbf51f9aa4952695bb089344a25cedf5bbff0fec2cfdfbefdf1f734a3f9494c93d5282a573f7c434f30f94b6b0c3f52fcf8e678b18a676ec3a62a60a6714ced535d4df9a2723642b3c5330c0edd31d351345378a663b1139d4ea4f1c38b1867c592f85d86cefb3b3c5324f448c074cfddfa681247c794bf7326318b6ceee44ba2652fd1dbbbecfcc3d61a7894be6a98299ed535d4df9a2723642b3c303b74d44d14de3b1139d4ea4f164becece4f448c0fddfa6e27614c1f299cdfa1534a9b4adfa1b0113289b4b6077fa6ffd0a9930f29aedd3799f67d9bf42d2899effe854c9fbf7ccdd87c3e794d77feb7ee74d29af53734df0f67ecf9bb1deb3e7deb3f6ec73effd6cc33f6f841eff77b3ef304fb04fdfb763df66ec77feb79fbe293e2fdf74c7c2fd0b3e3cfb37c3de3d019f17efba60beff4c04a4dfbee98f87bfd3160e66e98f87bfd33fc2b2947efba63e17e8eff4cf525cc3ea5b9863a60f64cfbe539b7df09dc48764) (branch 7 0xf021bec764813e5419508144aa3c316654923222971d35d4c69029bbec17e876f5530ceca643b229c6760c64c5bf37d8ec9fc2a8aa63902a821f4a56fb1d93fe9ffdce628a0451a5fa1f67d8bf6f7d3edd93fa27d93f31c33764c94e7a9fd7ac2a0ca84585440aa8f30a901552e7dc901ba23f4814854b953014eaa818c98b7e654527b91538635d45205577d82e5555432895ee3b22ac651067bb12b9ba27fa7feeaa8ea320552c2c895ba27d8bec7fe5c22851449744fdbff2ad93bfcc7fe9ff4fec41501faa1e145aa8f36c4fa6aa1551a56d91f4d1468a44bf4f6d93ec5fe9a4c5a284fdeb731585447edcc7b0a80cf651ebf549aa978e6fa6e154caa74adf4dc3f7228d14e97e97eeedc7edffe9fb3e547ca933552aa992b76f453229d2fa6fd2fdddfe3f6fd67b73551aa912b7e945222952e3bff4ffe9e279aa8d54895bf4a29114a971dffa7ff4aa8cfdeaa4edfa4fb3ccfbf7ccdf4d6945277ff4fbe654854baa982a75546ca90430f9860f3043cdf755545578eef6aacefcd15b1b2102b96edefba94acf1576ea49e3ae9ed678abb7524f1d74f789886b6c6ea4a5694a4f165765ecf1dd939c595f77f2aecaaaa3e3aaafdb8cab3fddedf3f875155f1ecfd9f371cfb0cf652bb783db8ffbb304fb04fdfbf7d9f7ef9a4f8f17317dd72ab3e2e57bf67b5f77bc4a867b5cc45f609ed7317ddecfb5839827c5cc5f77 0xbff771d316547c5cc5f77b5952f17317dd72bdfbe60eaa63e14e2fd54e3ddcaabd8f9959fb766fdcea548aab52b72afae8ad45725f75cabb2f6fdceafdbbfd7da7ea47d5382aa945666aad557257fa9d951588ae4bb73f77fbaecbdffaffa879fbf5239aa9d55295beea2a5158976e7577ff77fbab3f7dfbe3eea9828992263fd4b71cd54eaa94adf751528ac4ba63abbffbbfdde67ea5bd53e6aa9556256ea45622b52e98fdcfafdffbbfab69e6a96553a56fdc8a7454a5f77bfd33fee2963f62fb3994fef6548ff63c2ac3155b95771e79faafc75fd5863afb2c7f2bee6cdfcaebd555fb27374e7d4e55564ab34add39cabef459a2d12ef9f53b23b7d774e72bfb3ff7e2dfb2a8fd568eafe39bebaac956695bebbbe7de8b345a25d91dbebbbefd9ffbc79faadcdf5d55eab24add9a2c916697dfdbebfefbf667eab66e678ebf6faeaaf2b2c75fb559f569e68b58d90acf16476fbd166569890516bd5b24f178720f678ebc9672590faffbeff78f3f55b9bebaabd56495bebbb345922cd2fbfb7d7fdf7ecf58f3cd55aaaf4addf22bd1649767dffaffbe9a55b9aabd56495bb345922cd2fbfbfdf7eccd69ec79faaff565eacf3766ab455aa56e4145aa2d92ef9f7bbc76ecff647e41c7bfeca3b5579591f3e567b2d2a61e066fbdd90a9555a256fbdd908b445aa5c83dbeffcc3f64733a62f0b3a6491254aaa852b6c48a14))) (branch 12 (branch 10 (branch 9 0x5125b277f987d89262cfbd52a7c6650e6d89542aa24adb2228916697dfdfd8bec9ccfde6aa1551256d911448b34befefec5f64da79aa8554495b6445122cd2fbfbfb17d9127b66950e6aa2559a56fbd1668b44bb23bfb27fbca8bdf98b3d5679cde6bf67d9e3bdf795a70b5179f317345befc5f3ef1566b4e261db905f7fbd5663e6ffdc2f98f029cf37570b5c486b8028da3f54f71ff505626bfcab905f01f5227916c9fd4ef1dfea720beaff03156c9e3e2ead5623e65b66fa95635544a2ade1954aff2aef0ed916c8b74fea76ddfeaff57ef03cac785b3ab355b879aae2aaba14ab986552bfcabb66dd16e8b94fea6dfbfd5faefdb063f5acdd5c75f619f63cdd415beb0ae3376ceb9572aba4aff2aed9d7a2e91769745eff53b675df6ffafc4ee69ba82b7cd570ab94aff2aed9b745ca2e92ebfbfd4edbf5df6eb3e7dfb3ec2b72b8e2eae173890f98ebac3373a6388ecdd7aaa2aa96655dc32a95fe55b775ee8a8aa45d27f53afeff536ff63fcaaaa0dd59550795cf1edcab6fecdd59f67b47f6799ba73907bfc83c4fb3eaab8fb6c6b4fb72a8a8efec6aa83f3e67b7df37c2ee76f753f779ede3f6665211f64f7ff47efbf6cd99b240fcf8f1773f70125c7cfbffa1f0eb3f6ee76ff7dffd199493b8787d9c944ffa013e13eee773f777ff4638731fac7863cf8fbec0923ec59f1ef1c2ede3a48fcf89f7c42aa3f6edee 0xaf7d95876609bb7f7895756aaa3e16aee773a81c55dffd1fbee26eafb03b3e66ea7eeeff7d99be077b43cc33773b7bf779f7ff47edb99bf7778660f37777ff4667d827c5dcedeead7dffd1c5dc3cddddffd154ea1d599f6edce61dfef8fb3730ee69f523d8bd67dfb0739bc76e66936cd773b7ba9fb9b1aff64e18f69b66bf736354ad4c7c6edcc079b66bf77bec59b66f66d9afdddf63ca55b35dc2fb0a64db35dc2fbd75d3ba26b1f9826d9aeeef1563d0194cb66bbbb36cd29b6cd773b7aa747cdeff73b24336cd773b7ba85f7fab99bb7babdf7b4a75b35d5d82540d9aee76f753f777fa960e609b66bb9d4fdddfeefd5ff7619079b66bf777ff7627734db37b166d9aee753f777fbbf52ca8db35dcedeea7ee6c7dfeefd5ccddbdb1f619b66b63efd4c063ebdfc7337dfc23a6f0b0da3f9ede567af6cda61c9e25c9c0ba1e2f9ed0aef9ed162af0af79cd5f63d3eafb98f486d979839cdd978ebc75f9000f5ea03deb205dac1ed00c8262bcf15ebf20b8994ebd61060f50798207092159f737cc85d4fee43864defa1b8f308763cba87d7ae91c417a889ae4bcc929309289f4508ae638b7730ba0c6b232b58e35371799ab803c036327b1c40ea46951c41d23d8afae2769520751e753dd8119c70723e327b5864803aa7d209211f24fc9db501c49d619220c10eabf9ec53c124724a020924924838e973aafe4b5d79268) (branch 11 0x246d24b8af1f3649b24a49da410c4f874c1a41045822d6a3d5c74c93a2098afd7230471e989804f8e207d285f9290fb0950c9f92d3d2b046578727e7b52ad61c969e9349f993f0395360cc3c4b316aefb24f8b58b428a6ded0c5914c7e01161290425b5da3a6a1953afc260998bb592fc7e8256e8c0838fe82ef38fecc1a919e00f8aff1271fc5c9fc50f195e33b61d7473c0822f22d55fde045e4a349fd21b8b4869041173de64bcc9fa93f930d7498057ac678ba0c08cbcf727ea63073cfb7a8d0cafabfb082e2d2026f26353aec00124cb1e206bcfc607c5e5241b13dadb2879d481e349db40baa5b067f4591993f5a90baf878c319f85e7add7fe6ba50820cafa99b29b722c818cafaa4b05d5a7f80885569281514195f5c1b313398461d7c3687f90464e94273a6598aefc57c93a0dd7b9efcffe8ce9000232bead79153864c8135e3b086d7925ab23033fe01ca962528e8caf19f919371499d32f25910aa3c371d564b563f3278d04c67ff1c15d32f1d546a40bc75f0f44320775e19177e2bc175ee7bf27f79ff9b6555e553ecaf19d902aba5b0678f0cb9baf73dfbdff8bedbfa3aafaa46cab564553ac8140a16c7f9866f7539678fcadd7ff89fff7e67fc1fd3dc8a0157aecafde4557f9320043421ed3ffa7fe5fff3ee3fa4fb2bf5f6ebff29f60ffb7fe3fcffe7bf2302e8f95e6cbe2bf98033d7375f737b9a4043 0xcd79afb9bad00881826bf209891cd69179e7302eb4a66061c1fa11b4848be8579c93d90b3d83313a17e4348757af6ecf3c4e93b078fcf14f5f78e26a1d30854a53b08e6b9848f35c93c389e453615c51c8b4d160ec2f54f87a927885662f317b0c276191f89a3f35f75390d598f9a110d753f4e468c8de75da894db27849e241c23b5c4ed2bb5da1d7136e938924f2e690cc8f6b0c3da2c3cf3926c920493ca3fac30c191821839e7274a482460c8d924f49794110eb834982735476a6690458b9281039b270761d1c84245afbef587e7a9187d24179c94a125c56ebd7357d26179809f1680d63e628d7d2952a9b9eb0c5c96a9297a4327e64b44959b11be08e3a4971e40f5ea45dea4e02a256bc5a0352ccc96a5695f725abc93d50ec31fc4ebd4b830f52fabc9c260faa1f60e119302623cf15bd2417e4c899d793721cd26f7de1c82675201c31fed4d6bd7f655a291c014db537ae97ec35c8e92706615538e9c93ac5a731c9aab61ea6a12193b5ac73c9b8749ab16035c39075faa54ad0f6983da1d397694f5d4791e3c5af0f9928d75e1f6064ec3a70a4131f279247b531192062d7aebc3a20c8be3f01821d5273d8ff824631f893820824671f892d60e1e73d75e134123c1291f9c9eb938323993ec52eb4ac30c19dc247091ca4ff0e4331f8cbf002e1c83ed7e5800fb0b0231c247eeb040872683b560758723f74fe4d)) (branch 14 (branch 13 0x48fe3b02e96621ae3a80095eb3a100c5f86282e38c1460e9e3b43164e70fe08b0b0008584aa3554e674d436a87e13044c69ac0c2d3d9d31a30ebc9f857ae99800916343268d182ab5f68b561863d87569e781045e4989e49eb91ccb0f87e0db2834eb2280822e7d2c9a59349268e636866758cfe8b0400608cd287d2e9266603fb6375d446a46aab55828157acf008003c93d50ec006c03fa71b29ccf0132aa1fa7908a65ec03c9a578eaa60d82fc8e6ba658c893d647b1fd05d60b91fb52e8659d60631fd79d32cc56bfc9fbebfe847ebf9653c645920aadb05d32f2d5ebfe02010b2d4804a054669f2cc4b674cbc904921fc3d00231d54a4632f7e2b3b93f01ffb5f70fe99d68032b459155ab26424aedd55fab08d6196bc25ab22f5e75550c980114f44a50baa7d55a1c8867af1e19d32f25559c964029b61aa9de1b8f0cb5492d58d0494102aaf6aaf1e4d8f35d32f1d5fb86eaedd205e4369733dd3de45d83fb5ff4bf60b6555e54eaaaffd9540ec8075d1553cd832861973fcdfba7dcff207e9ea1153f557e6cabfc8aab720501867217687c90fafbaa3d55d2d9e340bff13ee5fd27e5bfe7f9973e801529555a2cae3c8aa472645fc3e586f30d1a1714ffc5fff7f47f7eff87d95ca77f9eff07f4bf6cfc9ff6bf43febd57857d5dd2466aa955fa56e5117e80097ebeffddfca4ca92bfabb62cd4014052b73e802804 0x9723dffd7f9fe63ebda1dc28b201c80feee40b6e6e7d40d4112b73ef8d0050112f8fb723f99fcfe197595e72039a81281a56e6500d0112f8fb73ff91fcceb3cd4054092b7228048069733dfe7ff23c80cd1fb66cd2059a81a82256f8d0110152effbfccff8ebde87704a2b9037edb020f5b994034054bbfeffecf8ff338f60c81bf6d8107e6a0aa0c95bf1203203a5f97bffb3e3fdfffc4413350520dda83f423cd31b215093c50edf9501e1ee2047429278a7ba1d9c9e2c4ebf7fff2d30c0b6c87380166f20dc83cd0cf5088027d0a802c5eb7e57e610cc868b08702a1f8a366110054473ee46c0ddfbf13f2bf3734020447224013514197e338989ccc874947415c36ae9b2900b77d82fc4fa145aa8e764171947c7466efdf89f95f9fef3fe9541a9b32050f878895bbf7e5fd1bedbff077940540d4fe73fd0e8ddbf2bf3ff6bf37fe2fdff20a7ac20d9071610b05433308682a1d9f72710374600690ec878041444679e2f3990b926a0961b175c4a4027df60ba3a89d4d3b20a0c9b8a3e7fed7e71432b899028743e695ffcbf6cfb6be2203a05a7f79fd1df9f7ff17e8dfed7fca80c62e0f705706a435a429662cdf8820c70038a173790cc796607c5fe78ed66fb4fcaa1aa1c95bed3e2207207a5f9bbcf6fb4fcbfa37f8841fd0be799e3cfb7e6a164344d7a87743fcd31b215103c5e7b7c440e87b881fd1149e1b1de7b) (branch 15 0x3928d89bff3ff1085c19bcf90dccfb50e21e26bd443a23e698d90a891e1b3b7350421ee208f44d278a3b6cecf14692f389c746ff13f3750d3833790ecdf1143d4412b7350410452db3b7c4fde7f34870a1e7910511c896bc3676789c738938335ce2f5ace6f78e22c88b9cec0247079138330a62fffda0f35ba3b6d40c4134ba3f6db7fda219c89cdcd4508a89af516e8bf9a63642a3078f0edf420b43dc417e8ca4f1203f0ece4e97149f6dff4730f5869c788228457916cd45d4612b7d0e910590612e93bff87fa1458c3d79170c231dbf0749ccc3d7de45cfb4183e7adf40467bd79e240232fa3bc742cdf476b37e0799c1e7c8bebc36be8748a347060bf139c00de78f10a39071398bdefedaef5f8c8e7380766b9ce7d986705ce03fbcf7f6d827de609bf0fcdec137e2fd27790f382e8dd10edcdd67da081f39afc4e71f6d7fbdefb3e6b0f3d6b3ee0e3b619f37e2efb048a737e2739dac1cc13e45df89ce3edffa3b7e1f9cc7105d302fe8ac87737e2738fb7dacdd19de4cdd1b337463f33f7ce6bf139c7db73799fb7e27db38389a09fbe6fc4fb62c86f37e2490fe6fc4fb63881f225ef916043d7b0bc031efdeddbfa7f215a8dba40f17b8a40dce3e8748e9e01e23f920010a910ce8c4b6648e4a5424c79175269012f7d82e71d23b42895529d9094652e2733749fad521a939028fc35895be8749ff27ed0e4a0fa1 0x125f47e5bf38fc9dba474ffb07f4bf93861d828896a2c2c8f0611fc902f12dac241921161220548f309202a4b9f725a03725d6807c92649404ca4e33c98b46648a4b4a1462d4baada4053df60bfc294d5a4ec85432d38fc67facfdad48eab72052487c895be8fd2fed5ffcbad4214224be8fda3ff87e4eff2df93facfd2a0f9c1e901e258cc5acdc9d87cf9208087d86e59d2808891e49004aa4d992792d0850baaca4053df60bfc294d5a0ec85432d18fc67fb5a92d56640a470da92b72dfb4fff2eb108108d3fadffe1d676e97fe4fda3f2dccc040707921808b9add2a10a11a5d677fa54213e91e78ac5999ba5421382e5ba4678ac04dcb766b3372ce9424670127be49715ba936de7b13f3c5a3376976a5285294add6bb4bfc214a1525fe7b76876976afdafff824b075d30d5cf33ed4989389af528e94f9a63642a5478fc76ed68510f710a7a5693c7e9fe3b3a61f0a4b563f34c3e17ed3fb5c13d49b527d8a3629cd4a94ad2b76976b7fa4264284bb5f6ed4ff1ffcfed3a931ede49f35285294adfe10a50a92ff3dbb57ed7ffc2941ede7929edfe0948a559ebecf25662fb376b14b138b4f6ff64b325a64bb52f0d75f9cbb2544c3b098a991338d6101a6de7cc30d793526d9bfca9b938c3889af532e9cf9a63642a7478ff61cf0f1dbff3736e285f0f710cba7293c3c371ecf1f991df0f2ff3f76fff897c065e7b7de)))) (branch 24 (branch 20 (branch 18 (branch 17 0xdd7a9bf3c38bfee4e0fbffe54aba730fe852b5f3fdafee9879c7e7b3abc4d1c9fdc3be3f4ddbffd6eeff48b63f7c95629fcdd63ffb775f3fbc77d9ed587cd6192ee67cdd673ef1fe0cdd677d826eb1b876b07304fb758dcdbbfdd3bfb9e2d62ebd17f455324a39bac6e4ddfb5303e6ed2ddcf5866ed399f37693f24c7c98e29fb5d63757fa77837598bc02705d63fd0b382eb124ce0bac7fa98acf6341f07fe107917fd20ffde9e46d7d3505b9bf0536438c3ae6ef546d4e52b6e6fc3eeede10e10e52dcfeeade3b7e0dd3f7bf77c4d1c6c9a406befd86dd006c4e327203a53bcc9e48f287aba77a407ddf60b746faa7d4f27643f18f387dcfef8a754ef9029c42f695b74fbd7df9bba1c21da5ba7de3efadebbfbafde7eee035380db984e20e6b6eaddd0d90e12ddfbfbaa1b1f4e33c3bacccdbaa1b1c1e6dd3a719e1dc070705ba766b336e8dd406a7c9cfeb43092679ad6de1d6a1221ca5bc77fad2499a9c93a135ea77d3cf34c6c854f4f0f7db7a43b87b8879d3e49e1f5bdf6723ce1f3ef1f7a8261d4db33cd4e54e92b6f287487696f5dfde3ef28727d3acf0f2b3336f08727d86dd3a759e1e4f9b74ee09eddbd827cdba76b3e67ccce03af31fef68f0dba37809d9c079cf93df79f27d066c3499d7eb32d8fc5eac07e90718c30ccc0e26e78a4cdbe37d6fef40a7a31f55826fa95b7b6fadfde85182460d2df5bf3d17 0x6dedbeb7f7a0fbe7f43b1e1ea7ba9f43c18300efbff6f36faa7eac0256df1bebe0b7f46011814bd076df1bebe0fdfbefe4760ffb799f6a7a4f84d7a9ff580f34c6c855813c3ff6df90fe1ee2301d609278d0b7fece47dc683ef9f7ed4f473e3d701fffb79ab00ac0a56f408c0a30497a1edbf7dfffa09a7affdbcd4fd5804adbfa3008c0a5e83bfbf7dfd2707fdb58f58e7e7cb0187cd4f61fffef19b7f6f8a60ac0a56f408c0a30496fef43db7f6f95e87ebffffe8269f3fde3353056012b6fe8c0230297a0eebd024ffffeffaa64e0cdc982f37ff56015814ade8118146092f43dbfffdfffa0e693dbb4e0fe9735215304adffd0c11804b7feff4bfff8f3af210335215224adf910890c12fffdfe97fe4243e48a08b98c058fcf1345e580d58135f3c7ffb3c681e8127ef9c1c3dcd7a0178f46b5960b9f3e7ded3eea404c52ac8cf6f41d8181381833d7cf3e7edbd40c27bd69ce0617deac353fe5c1603fe1fa49b89b9cd5fdede8de95bfa0c230c9fbd3d1bd2f6f44f46dfff4987ad860c2c041f6deb38186f79ab0eac4257f7b7a57a746191884fde9e9fb6fffd37f4a58082de8f35618b0e26bd588eb13e698d90ab14723de351dfdede9d18887b88c4f58b49c8f58d57de9ea3b3934d8d4ff4bfd38f381866f5030f5a5b9279ab0cac4257f7b7a67a746211894fde9e99ea3bfe97fa72c337a8187cd79e6ac416244d7) (branch 19 0xab15d62fcd31b215630f1a6c6abb7a67a9461e1ee2315d62d278d53d4f6726a31abfe9ffa60c7eb38398f3cb0f05bd40c47bf61eac4873315f7ce7f76cde9dea54dc669d58b7a74afef6f4ef548c5a31897a77abede99e9dea7eedfd563c534dbd406f07ee39a992b0e95b767a6461d1884bd3f6ddbee3fd31b7a80cb5e4de9da68335372c389af55d7588f34c6c8558a3c38e34fdb7175e8ba87b88c4758b49e354f4fd9e1c64d36352dc7eedfaf9b5d513e1acf9f3ee69b7a8163ec2bafbc66fa9d7a9929ba56fa9bb21ba1ca7ef4de3b7d4ebfee3f76f679aac557495baf45d21925b8f7feafd7e2b02b12ba82dea032f79a9be6a7231c55876e295fdedb8b767a643743c4fde9b8b7bedb8fde3eedecf35325374adbb21ba1ca5bc77f71fbb63bbb2a4dbd53af8d9a9929b2574ef22cdd50d90dd2ddbbfb8fdd6b4b421918e6d9e1d5663cdb8a991f9879e4d8309bf6dd5bb13683b6986afbef6704f3dbd8f3efd9f63cf687afbc30d7e13337a3ec94b7ac9bf6dc50e3b6e2bc38ad67d939c3ba4fb6efe4e0e0e6dea08e79861d6dc5bc1d51f27f7b75e67076b713d61b71c7e127060b71513380e79bfd737faf6e6bfd37a7a001f61e87c8f42b09e78d061f7bfd3ff7bfea6faf47b3087030dedcd7a08187f7ff177fa7bd36ac39b9aff5dfe9ffbd0ce0621cd7fa1fdfe9ffbdc69b31fac7863b0e6dc1ea3fe2ec13ee6 0x9bfcf62cfbf337a483ff141c6987063f3f6ff5ffe77fbdafe3f412a37faeff7a4b7b304e0317faeff7b8fccd382de7bfde9f62ce0f619f9f3735fe9e80055ffff7fa7fef7fd44e9cd8337fe4ece460fe9fb4e01e735e83bff563c599f7982705bdffffd826e6bfd37afbb77fa7fef4dc97e802c73fcb079f7fa7bea40a336c2e6bfd37a7a07475fe87fc3efbdd5ab22ecf9c19baf147210d85cd7a07475f707fa3aacf1bb1c5cf9b61735bd0a360feb3bfcd77b8edcd3737f59dfe68b3737b3737bfcd9a469b0b9aff42f9feb3bfcd00d9b61735fe9bd77f9b87a0eac5d0f167edb0b9bde2f41a6dba16b9a1949bb4feb26143e6e6bfd3d07dd3bfcdffebfa0c7f859b9aff5dfe6846cfdb61735bd0bffe7be7b4dbd77542836fc09b61735bd3d076b07304db0b9aff4de9e81d1fee3dfe6ff418a5da6de9e83ee3d8f240e6bd0762ea63122b2a06c2e6bfd37a7a0747eff37ffae67b4dbd3a3f619b9ae8fdd50a079b7c59bbf725fa1f5192177e489dfb92fab59bbf0cddfbf41e6562efdc97e8f336c2e6bfd37a7a074774fc53cdfe9d1ca65b0b7a74774f9a6d85cd6f4f40e9f8bc6b2b66c2e6ba7e66d845d51ae83826d85fe9bd3a39ba39b61166d85fe9bd2486b61735fe9bd3a399b61d840e21f0e623e7371599c1e7c91ae0e7c134df717cc1864b9208b9b1509e02af3c49d6e4bb484ac65a72602c2640a9ae3ff984)) (branch 22 (branch 21 0xddda4153ccfb91ec3725da5bb00dc9e64f407ca7e3248c71c3e664ca47d46170fcba7ba40c3f7d82ed2f4cac3d3e9d918918fb8d366e4bb4fdd3fa4535a7bc814f21714adc9ffffefdfd437b4304324fdf3fa66e3db92ed3ffd7ddbee9fffc04c7115f39bf6398c353226a037f27803d01f04ffcb0a587ce47146245ab15ab161af3d6f54162f2c60ba76fe026e0ab1b8d5e61638118f8a7b9f723e06ff54cc799eb407b4f79313ccb1d5a4c980c2ab1e33f431db1adcc9bc9a4464067ff1ae5d3dd20308753df60d70bcdfd43ffa985690ec8c48cd263ff9bfd54abcdfd37f59fd7ab0b4f79029e42eddadfebfabfebbfa86f686f4e99321ac2fc9fbeff5bfffb74efee3fd57df3fa4fbb45e7ae6d330201ebae1080831f3af69ca89167f63d614964c0584c81535cc26e0a9e67dc8f61d33020dd809026f93c01ea9f0c71c3de64ca47c43fc3eae9da9030bdf60bd22b0b4f876461c63e63499d4a843ee9f7e55553b640a6b0b8a57ffffdf7fa66e88608649fbdff48dc7bff0fd99f95fffc2903cd524aaa4adcaa2a90c12fffdff87f2bacf35492aa92b72a8aa4304bfff7fe1fca826b44922a92e57bff0e199c430cf35482a492b7c289245525caf7f667f840903fb1c599258f65be145521825fffb7c3f95af4e54a9230f2aaedca9cd0fb3ccfb37c21492d2b4a7b7c2a9238ad9805567db953ecc13ecaabb49fd8db31 0xf0af1c26d99dacaa1b31f0f67dc53fd3d521cd1253056a604c806be4dc07803d09f793f2c2e727fd18716ac4eac506bcf5bd4858acb162e9d3f809a82ac663559858d0463da9e67dc8f61d783d4d98f58017a76c989be4f29fb2601fab1a31d30f7993591f918e194fc6b174ed4802a1d477d834daf53667f4ce9ea90a7e3b2050c7ec3333abd7abfa4feaffad514a76c8146e174ed7fd57f59fa7bbd40aa71c9906e17d4be1fbe7defecc77bdfffffd4ffc3edbfa781207ef8ad124814974feffc355b95710f9f359fbef89f6b36ccecfb3e5207124aa75d27a121c5ef5be108564505845c151bcc2480a9867dc9ff0df0bad0120c9d130c9900d54dc67861c7322f23a21e61d975ffa407ae75df60b9d37c53da743b21f0c74c3e66f87f7bf7b51baffe40a610f876bfb6fddbefaffe828327482ee74973afb8fdf1f876f85cebf4ffd6fef7edbaa48e209802b814f45f8e6e74a36a4895bad4244304bf07ffedce9d3db6fef7f5bc4e00af700a41839a8ba8da56ef506d0912eb7b74f6dbff0fdefb83e67efdc58b9c4150788450e217830751b8893830c7866fc1dea8ba8da56ef506d0c92dc7b7ffff87ef71c3ae29fbf79a8ba8da56ef506d0c12fffdffc3f7a754f7f3f4f498b827dc5f341738bc436dabefb336dbdfdb78ac236715b6f7f6d59c5f667e67178be16dafc31e1c4db69eb6da9261062be16da7160f188) (branch 23 0x520f1e3a991f26b11bf07987688f78cc7c7cf93fe387bcdba37b6fadf94d55854ade91185461d2df1e9bb6f6df1beb7efba7f4911a9cc780fa7b0793e9bc9f8185e587160ab128c566dedbeb7e53e562d2bfea5ea918a462d3fd43d576dedbe37e7a6fbeff5209f3e705687887a96f9dfdee63c314f783ec3e447bc3139ab14ac5a56f548c5a31897a87abedbeb7cfea7faaf338317dc5e311ef1c3f29f9c58a2fb8a7efdf7178f9624e6c19b35bf453f7edbf7be3362e1d2235e38d37a7fef8f19a161cc562bac5f96322ccc6c548be58ee18f8b8d4ccc56199ef3c6b737aa7ac7ad7a9562d5904adeb5ebd19046452f56f58f61dbd6bd4ff55fd7c53998ac36eb8749eb0bcb17cb198d4f2c6e6f52f54ac52b1695bd523168c725e91eb1eb7b7abfea7faaab42413f7cf352556152b7a4461518a4bd4f7fb47f49871d494b0b55797e62f2c566f52ac52b1695bd523168c625eafbfea7faa898a3f58bf7cb182b1bcb1d8d57dfbde6f56ac5ab1895bd5a3188c825ebfb7adfeabfabe18b38270319f74839ab1cac8256f5e8c8232297b0edeae9d04dfd6ff5f8d49f3fba53a3f9f74d58a3e3066633963b37ab7ad56315904adebd19046452f61dbd6ff57fd7c4c61e7ef3839ab1cac8256f5e8c8232297b0effadfebf89c1cfd63a0e6ac82b2295bd823228c925ec7b7adfebffb0c6ae69d3e3fdf7c8bd9632663962f0cce 0x62e2f9eac81e78d6c5f3ecf1af7af2c8f19b371687af5a5190effaf8990f3f79fbe20648cfac9985945f59535bd93d9a3268ca25ecfb7b4feca09e6ac9ab2895bd9a3288caa5ed3bfecbfb3af4a733cd59356512b7b346511954bda77fd97f6619e6ac9ab2895bd9a3288caa5ed3bfecbfb33ecf1a60b26594e595839bda2b2cacba56f68f6c8caa32e97b6effb5fed389fbcffafcd59556592b7b546591974bdb77fda7f6bfd7ab2061e7965430b2ddbda3daf330e2f704fbe661eacaf704fbccfbe27d9e59637af0b2ebfebd29d6b4f15a52b46633c6dbb7b63e59737b40f37af7b75654e26639f0cccdc6de2fb7a67b1f2cd038d8759bf3e7ac18bd673b7b77b8fda3fb27ba7bb81993cb37e6f63e7dbdd7f654c881511fb7b1f7dff659eb3ec13f7efbc3244a23cb3735e99ec79f6f75fd953aa066f4dcfb3ecf1b8d4d8f2cce7c5e9b9f6f71fb416662f37a683cfb3ccf98219c4cdf37b107fadedeebfb28a7d839c110d6e609bdb7f5bdc53ec1337a6fed75f7ecf8bd371ee69f79638f864e2bd4f596edecbf687b5899337a9ec33ef89f78d94d33ee264f9f965b587cb2e8cd9f2ce07133bc7bc6f1b8bd33d8bda2ffb9eb3526dbb3c6e4e065f9bd33d8f6f6dfd36368165ce266b9f6dc5e9bbedee7fa606bb712becfb3ed60e67ecc13e469e99ec5ed3fafedf6ffa6fec4fbc6ac5d302244fbf67dc13ed53646a263))) (branch 28 (branch 26 (branch 25 0x39f1c6adb8bd33d8bda77fd37f6aac81c4cb71c6d5bdbd4bd69c9b2898e337a933d6715bd9875e4bfb399f16f6f5267fd9799f24403ce18acdb8bd33d8bda3dd6375ace2bd8c5e27edec7d867edec5e9813e5926e2f4cf686f682eaf1122692b6e593e2dc5e99ed26b718996e22e09fb9bef8c4cd71f59e9b8664df7e7df9f3f7ef8f382bce0cdf3f7370ccd7066afbeb3fc7dfbe63b4070343143a6fd46b3f330e2f661831345535f0e7af5f3dbcb47076f7c349134baf6fe4d4d7d0f6ab4d07084f3cf081d5a58bc438314569fcb51042d4f5aac21fcc3680681683689035031105a9c2032d50c4081ab56b06207089ccb5b840488a46b8620708b5d2038ea445206bda1bad3f60b41b4234716bf0865a34e31003102311584766d00d02d07f46ab563101488c815a9680851895b40340b41fd17f43344234e8d4a5a01a07e89fa39a23b680683684fa1fe8afa1a0684f8697ffadbac257969c6210585a8055a91884cc2d502ad5e7dc88a0da11a240d516af2d601ad56b8621f08bccb5122311afc235748aa40d877d82d08d1ead85230ec8d88c46611f9b427d11f472b5348ac815ab850e95b427d0df46fd20d148d2a34e9fa2fe8f686efffafa27e88fa122d4e2026b41242b4bfd77f9c8bb7987ac10f8d48677f6a891ea579697b7fa684da7c7b0cfb3ed27db9c5e27164af5b9cec891f7134a7b34fcf9f1e7cb51ef6 0xed0e9bf19fa3eb6860b5396a8585ab850c0ab59985ad055aecfb911a1b43343d68dea68c03085adc21b2d701af56c0622b08dccb57843488e46c708f5d21b8ea465206cbbec1af13d4d22a0c310d48e3b2364310c311d8f166d0cd0ff45fd20ad40c4352332056b1a1a145256d0df44fd1ff48b45a3548d5a5a1be8dff89a2bb686fa23fa3fa1fe89e35d8809ad13880c97e2effd9b429c3f41b56138e6fc4f46a0cad3a56d0c8d3a3509687ede8ffe2fa1ab8371bebcb95106d41f3ed66fca937e55e3c4b20cfcbd907e0776f2c26bcb4ebe3d9e3838433e0b4324cdf673fd1df63432c899f78f2f15867b7dbece3d8352d7f5564778bec686ec903ecefdecd39c0d45744369c5e8b07487ea3585a9cb542c2d582ad66616b4156bb3ee44685ae687a43c4d34601ad2d7e5b00362ad90c45611f996ae4482363848ae91d481b3eb69d6d416922d9e126ada16db0945ce9391279b43d21e23be8bfa415aca47640ad7c28a4ada1e90f115f44fd23f4ab4723548d5a5a1e90f10df47fd24d15dfd11f467d17f44ead41c4d4f0d56111fdcc4d5e6ad62b5a95b46235a8d7a5a3bb689adc881a2be8bfa3386acffb981acadcfe15b97dab73b966ad6ab5e95b47235e8d825a3fbadc881a2eb733d1f467d1de67c7fb9f75b97d8eb73b956e5f60b587135bc35f8467f730361ab63c36517368c69056c55b34ada39a491b346d12d2) (branch 27 0x7db47347b48fd21f49453a9ba27f7befdd6f5f6cd59e56bd2b68e46bd1b04b47f7537ecfef7e8e8279ab3cad7a56d1c8d7a360968feffbdfa3b087d674877f3e87498b8a7dd6e5f64678b5f0626c38e11fc5a2fbeccb63dc4d91ebec13ef0900b625b38315a2fbfa2cb6907b59f1f667c4f8f96d4b6d17fb968768b7bd368bc6f75b45a4ffb968768badcbedfdcecdb9c4dc73043e1b98b070970374186d2ed3006ecb7996f40df2b7f9970244ea382ba4dd2070bbec16986a1570a93a76470c62770a1cda5fea056fa937902b790a7d2b697fa7bea269b46f11bf4fd39f50b4f76d30d33f4d7d3bf4df2dc985ba069330d2181bb2de65bd037cadfe65c0913a8e0ae937481c2efb05a855c2a4e9d91c3189dc2873fa815bea4de40ade429f4afe9efa89a6d1bc46fd3f4e7d42d3ddb4c9fd35f4efd3713745bbfb6fade7adec1a6d7c8156f91bfcd5c057052bfa79a811bf47053f4eb50774da1c69b69ca6ddbbe9ffa78fedb062d36be5f6d0b787137bec56fbde62c56fe2fbcda715c057052b69c6a047051c24b50f6d3ad3df4ffd4114ea9e70f7ef9fbcd5bf57012b69f47011c14b507754fdbbe9efa7f99fadfc1f79e6ae02b8295b5023828e125a87b69efa7fea0e25bf83ee0e6ae02b8295b5023828e125a87bfa7fea0f70526b8a7de5c0ec0e09e7ef970b870f35b50a3848e225a8fbfa8709b0f89fbcd5c257112b 0x6a347111c54b5277f50fd4714f357095c44ada8d1c447152d49dfd43f51fd3e6b34f5c247133c287b36a34708c30fdfb6a0efb3f66d41d8b3ecda83bfa80304f9b5077f501acfcce29b4f9b4db503509b4de1426609c569b175e8ba6292e0c58ad3713882f8f1e20f10e2717d718383cc1078e131e6d47c373079f3e3045fbf3e3ec2e21eae3ed83ab91c7eedc7537822b939ece579e1db572f6d6d1f2179ece673e785466d4ed54d56ae48c532b9ad4c95b53353b5535623908e6a5a99aa5ab3b6a66ecd54d57f547d4f11b9eae3d4dabd7239727086f7ab959b533542b8eae4a56d508e4a39696a76a96aaeea6f85f537d515e6893f62e0af89ea1707671c5ece441cf357255ca4ada99aa51c747292d53dbf36a7faa3ea68a7a85eae3d79de51a534d8e6a16ae3a56d4c8e3a39096a7effe7f53453fbf6bf7a85d6b2532b74f941cd4fd58d4adf9bd6205a31a97aceeb750d5f7eff9c1217ef353f56352b7ac46351c74b5377f7efeb30eda9f99e58d5e79ab8eae4256d4e8e4239296a8edeb3ea6fa9f89d3e7e1073839a9eab8e95b53238e8e425a9fbf7f7cfa9b35a9e98ae3ede7ef2e476d4cd4f14fdfbef3e27efdf65c71797235f6799eb17dc53ef99f7cf59eae4f6df11ca5b542fb6a9d5c9179fb8314572b303967ab987df5cddb9c1d5cee39d29f2e3c2b02e4735f5cdcd6d5ad4e8e4239c96ab6adedaadab3ea)) (branch 30 (branch 29 0x78275f9f3f352a57212b6a747211cc4b55f7ffcfd4f8eca674e26679e6a9754e256fb113885497f9efecffec8a52fb7354e295256ff28548e425a9fbff67ff385185384ab2e445f3ab7f8f973397344a13357395cf4adaadab91cc473d2d4ed5ddfd5bf55f0e61fbd9cecf6fd539ab9eae8256d5ad5e8e723a096afefeaefab62973b6e6ae7aba095b57a3a08e8a5ac3bfabbeafe5cf3cf3faa7357415d14adac11d147492d63dfd5ff58713f5d0a57dfa5cd5d057452b6b047451d24b58f7f57fd618456157f54ab56797283d7973030ba1db54b55b57c53ef6987d9f665ca0f3d7d99e5ccedaacb99aba079f7071d99747b68a0ba4bfa2929e6b4e10fad2b474fb3edabdac4f5740f5748f1d8d14d64ae99eaea0be1d507975b0b4f6d54075e0e78518aec7aecebc2ce0e171855616ddb5a35affb1ad9ade09fbf7dd531013f7efb296eccba9b5aab9ebfbb7be7d9c8acff671336aaef0b30cf3e0ddaabcfef9db76ff657965db3107c04dac7ef9d827e7efeb0f7dc13ef26e707df5cdedab3d9c58bdeb3ef89f7aea56f8970aae7eb9bcd1d13e78436ce96cea7f6fc786622f60b51b553592f9fd6dd75a45676785ac0eb1f7b3aed54d65db5b63cb5642026d55d9f66d55dc53d81f587afaebf3c2d9a8daab9f6fcbf554120faf5b51b55767d9f75f8404da8daab9f7f55074abad1fe7de16b85904a4d7ded6a3efb2e635 0x18b5f60d508953ed60e7ecc0107df5d6e2d46d54d65f4576d6bf551f787c17530891f67dc13ee29eded52a4f78d38f6ed46d54d65dfb3efeac56acf8ebe6df9bb1c92a67c758754b7f64f9eb6fcddbf2be484e237e62f9edfef38e1d93c759b56351b55359358407e67c5a8dac859b5199f1db858027170fc6d46d646662ebd1122d469299e3fd59b51b59199a1ffbe619c92a7c759f0aae61facec5e3b60feed61f1e7b79ebc2583078f3e7debe7c7972f8c1dbb608badcf9f0787379c5a51f9e0c5e62f5d2b247f096a4b79fccfb2e6b544ceb1c0ec45069bf51d83b7b4c4ec834df62ebb40c4ed834dcc9c7df1c2e7876be81adfbd9b345f42c51fdf2ee710c7fd07ec1835bf7c30b93c2efaeec1d9dee61f5df05addae5aedaf15dd18ba18b9478062e862e70bccdae9ae5af55de18b75785add2b6b76ba6b96bbfafdfc011e047852d6ed74d73f5e3f8076d6ed76d7df5efd7f13b063bb7b43dbcf9eddbc3bbb3bc1b5d35e01df4780bc397880f1abc99e5e53c2ea4f8123ccbaf80520787bec16ba7f005786be0476479c67c0b1f00cdaf3ff05578c62ea97f902bc0d750fc112b6ba6bcffc0fff066bf47751e04b5d7fe03ff8035ff6d75f5f7fe05f5e71a73401a1f0edfbe1ddcbbe185e0e3c79adae9af1afd1dd47812d74d7fdb5f7d794ff71bc79fbcd580576d2b6ba476d1dd4b5e77f7ffaeabb595286187c72c) (branch 31 0x6176fb6fed75c4fbcb007da3b67c5f682eeaf6e785e63b4b37daed66dfcf3f33f6fb4d7585d24df695803e1dde2077f315e0c39f1c2fbb6bc6be6bfadc5c6f1e7d827c333f5d76f719664faedf6d75b4fb476cf8f3e7ef8b736febfafbbece95771bf0fe09f7c5b9b7fff6bb17564dfd1594ef16e6dffba49dfba3e23dee166430f8f36e6dfdae873438180ec1a7fea036ff4ff1340664b99976c0eeabbf9978245e23c2ba55d2078bbec16ff4ff12cfe02af152f0ec8f18c5e63e039ffe00aeed2af20573215fa55e06ff4ff115f5f7fe04d568e623be96ff4ff10df5d7fe02d7ddff71f5e7d561600f88822056679ff79c35317357315db4adae91db47752d79dbdc3447d57f5d56a9799ff79eb1706b79fa66ad4ab9895b55a3988eda5aebb7aafa23eabe349ebe25c4e9d3f0fef3dad0d518b4bd577f7449af89f75bc7e806a7031785bf0d4882333585ade39f35bd534434623528d6a5ea9a33bfa2389d6ff48f7ef3562d5a94ada211a946b52d19dff55f4445a56dfbac3f875c77edfefe8c59c1eb539e11114fbe27d9accdea918b383c43f7c5ba77d9c4d49f36e9d8b3ef89f7844075397edc0247078b74efee952d7ee8d67e480b53c4411ffde37f6e8f5471436e98d516b5bfa4ffbc6ffecb61fde56f1faade3f5fde0edf9c0e670e77d2e06e20c516076fcc582d5ad2eaeea3bf9abc2af1256d56d5bf5f3f80 0xa39c8efa5aafebc6beeda5daebff00fab766e0c0e60ba55c3682ae723b79abbaaefa57f5d35f23b68efa7ead6beedaac1faf3ebae1cc2e77d4903b703bbee948fb66aefabc295bf8023c28f125fc07b6ba6bcfafbff008a7f520aedd2eab718d291f6cd5db57752b6bc47751df4b5f77f5d7d79e65dbfa93d9d291f6fa900ee9c0eff0f0fd3996f73dab6be7f0047851e24b5f3f80f7ff80713a4f9d3dedcd5df57852b7f0047851e24bf80f7f5f7fe0114bbf49f3a66ae02bc295bf8023c28f125fc07bfa7fff004700e0f5e1cf1f008a7df13ecd666d3e8e01c1e3efbef6c0f09f714fd78bb7f01c7c001359f99827ee0b5e34fc13e2d7984f9a4fdfbf671629702e58117c3c3ee0ede784b83062f9c4dc7b07cda7fdf2e072f1022fdc103c6617922e7ebcb173e5e6cc2f3edcf35adfc11fc15fc191e6479d2fe06fe08fe0ddbf81ffe0bc3c87ef3adfd99e6af2abcc95bf82a3cc8f3a5fc1bbffc13ff058b4cf2edccc30cf354babca95bf8223ca8f325fc17bfb3ffe09c4f297a67bcab9aa5d5e54adfc111e547992fe0bdfd9fff04e27f54079d2c1f6cd52eae4a56d508e4a3ca97f04efecff5445a5f4d8e3e0689730fdf5c9cf0a83f7ee2f67078f7ccfdf7b4fb3821accfd86d9d12e7dc5e1c9043f7cc37f02efb389df3f7cbc8fe05dbf81c13e6fe05d8b3ecfbad0a0b37f02ef89ed7f02dbdc52c16d7f02ec59f6))))) (branch 48 (branch 40 (branch 36 (branch 34 (branch 33 0x7d8b37f02ef0be03be7ed7dbf81775479763e63d67e44cf8793eb10c774bfb7e7c71f033c7c0dfc09b39a4e26607fd6d0437f02c3398294975cc1f6618663ccbc96fdebcb17af37b81e7076f3c39f9bf81d7bfe7d6e7cfa5679fc39a08bc51fcbd1ee083c79f2f4edadcf9f060f1d5ea338bb3d7cf347b0781ed8b13ddf5c7bc7c28f976477afeb9f78f85663f399dafc9faef307decf5f3f704f1f0acbdebebe19b5cbf872bdeaf8a56fe1ad70fe208f8a3e497f0b7f0d6b87f11edfc31ae5fc3fff0effc420768ffeed9ece314157b51eeceb80f32a795ef4afff0d7f0e47b91ef4bf85ffe18fe1ddd5b3ccfe17fe07fe1bccc09e1712de27b0176caf6a3dd9abdeaf8257ff86bf87a3dc8f825db3f85ffe18fe1fdbe07fe1dff86ace2f712dcf9f2f666af6abdc95bf86a3dc8f7a5fc2dfc3bbffc33ff0dda7c787b387b7357b95ef4adfc391ef47c12fe16fe18fe1fdffe1bff872bd862c0f681eec5b76fe18fe1a7141ecf69c5ef33efce2f149ffdd15fc2d78f85ed38bdacadffee8afe17dd778a36539c0f65703278b9c49ef5edc2e71c0e13d33dd361d6ff75331c23fb405fc31f015ef47c33adb3ecaf8abe495bf867fe1efe228f823e497f0b7f0c7adffc39fc47b7f0b7c0a603edff887fe1e3cffba160aa7918eceb6c2057b15ed4affad7f0c46391ed4ff80fe19dd30041ff85ff5b3278fde6ac72bd895bf85a 0x3d88f6a5fc33bfeb7ff0bf33feea98167f75131d98ef61d6b88917d63f3adb0815ed57bd2b7f0e47bd1f04bd73f87f74c0107fe19ff874d3cd58f57b52b7f0c47b51ef4bf8777fd77fe19e67fdd5302cfeebcce0fbf7062c0c7c504e6ff750568f6a3de97f0eee98020ffc33d9e6a9b57b52b7f0c47b51ef4bf8777f607fe18b3ef1f0b9a3fce9b44020dab3ed67026e2c5f7db607b38b17be31789fbe3d983ecfbadcca4c5e3ea6e28f83c788b99ed381efe5f0af877500bf8752e7f757c51f2cd5f357d12bffc45fc4d1f247d12fe1d5eefdfff107f13efff12ffc479539d253c2feeb67bc157c51f2ceb6c46565d5f34afff117f1247c91f34ffe20fe25dff6dff88ed3160ab2e8f8e6af92be695ffe20fe248f8a3e69fed9fc4bbffc47ff10d9973839abe2af9256fe228f923e697f12efff10ffc469291286b4f606d4f3cf35a3e28f925fc47bffc43d9e6af8abe495bf88a3e48f9a5fc4bbffc43ff11e275683a56a3c6f79ab12af8a56fe208f8a3e497f11effa8ffc431b6a5729ecc4ad3cd69465f3c6a3b37b63820acd3da313d9f6597039fe7ff82b4a3d457c1dfeffc166624c57c522be51457cf3cf2fa2c57d7cfbcdfc4d5f457d92b7f1547d91f74bf883f8a3f8b76fe25ff89ffe2bcce07c628bff80ef9e3e1debdf9d5ebe4afa2bea95bf8a23ea8fb25fc41fc49fc39fc57bffc4fff14da62fde6af7abe295) (branch 35 0xbf8823e28f9a5fc4bbffc3bff10da755a44ceaf438a36a4895bad42447bd2fe1ddfef7f5a3cf351b5244add6a1223de97f0eeff7bfadff80b1e628bd78438e6a2ea3695bbd41b4244badeffe1fbde245f9fbcd46d4912b75a8488f7a5fc3bbfdefeb7991b17ef352457bd2b7f0e47bd1f14bf8877fadffc3b9242f7e79fbcd5f157cd2b7f1247cd1f44bf89f7ff887fe25c4fd7c6be215b8d7357c55f34adfc491f347d12fe27dffe21ff89713a6dd23dad1f147cd2fe25dffe205f1ffc02be00fd7fe01e5e131f98bf6716299e6797cfbc7c005c116b4f7ef9abc27e7062ed17e707b827b76f75ca7b0789823c7f67cfcfb317347f9559f2fa7d503cf1f139a6fe0104f9f17f00e3ecf9f339a08b3f677b599c9ee0fee162c5c5e798fdb9c5f75b991ff5e1e7c478f823e0f31e3c58fe20f3adcf9f078ffe0bd7d3dc1060f1ebebee08b11fb28aaef30bec6d6afe1313ef0690420aac1254d792b7ef04c47f5c2d22f6ecd1c1d5d9ffabe83ffc2875eed5ccf58ff7073f3ce9dee37e3d59fd6efe2ceb1ae1fc295f819f1657e5fc59233e2cb7f166b87f1847e467c591fa7f164ffe12fe2ceb1fc67bfad5fc59ae1fc2bff17ffc62023389d9e691deb8baff552e7cfcdfc295f857e52b6b87f0a7f1847ad1f949bf8c76d7157cf37fe2fff8545ad220f2c2b5ae7f5babb2af5a56fe148f5a3f097f17efeb8ffc291d9358f3e 0xf97acdad5fc26973e7e7f5babf0afca56fe308fca3f498afe33dfd6bff8bffe30b3a5cc8ff7acfbda6d6b13f1c73fadd5f957e92b7f177f1947e11fa4bf8cf7f5affe31ff8be3e15cea77731b99b5ae7f5babd6afc256fe2e8fc23f297f18efff0affc5cdad72f59c8b7efeb757e216eafcf5faf34c6c855fb3c7c67b7f1847e61ee23f5d7f1278f8dbf8cf678f8563e35ff8bffe307cbd79f678f853f8517e1fc2857ad3dbf856af5f38a99b176885514dab3f566ae6abf295bf8c23f28fd25fc67babe087d59ff8c712affd59ab9aafca56fe308fca3f497f19efeacffc6079e6ae6abf295bf8c23f28fd25fc67bfab3ff18db5d79bd35a7b49feaa5cc8facfb3a5cddbfeea9c2689586d6bcab53effa0f5618f85577f9f9fd6efaf548f528c2b9a95b56239a8ed25d39ae7bfad5f5ff49f566cad36b57f09e561c0c7bcfeb774e5582b9a95b56239a8ed27ff09748d73dfd6bfa77d59ccdad73fadd560a3095ba441847352d59dfe9dfa459fbec79b5abf84e7f5baac14612b7488308e6a7ff096acefeb5fd3bf498ebed3cd55aab04add391608309749dffaffa7156e560a310b75737aed79a63642af59e173db56239b0f711daebf293c7c61ae7b3c53b1f0afd27d587d9a2c0ffa0e7df663cfdf6be3379ed598bf2306d6bfd07174ec538cdad76581b5abf84eac0c58b0b270a29b537989b8d070e68fc683fb4cfeb77)) (branch 38 (branch 37 0xa06c94eafb2a895da4ade81ab1ae51da47ad3ff84bf8577f5abd03567d93eb91d446d6b139b062ff699fd6ed594ea2057695eb4adfc291eb47e52fe31db567d73ff854dae2dcc6feb4dad62430ac756b66832c71c8b7c717bfaddf155cd85babb5d7afcd31b2157e4f1f0aedae51da87b88f5f5fa49e3e32fe15d9e38b8d6e3e30f8bf567d733218e263bfb4cd5cd57692b6b947691eb4bf8576f5bf567d73ac4369ee08fab342b2898ed62ffb4cb9a7dabb50b757afafcf9a63642afd1e3e31dbf8523d70f711f9ebf693c7c69fc63b3c6b70acc7c65eb7eb9ffc2b5638b9b13b59abd6afca56fe308fca3f497f19edae7ff0affc63fb4fb0354d886d077acf57e62f0fd63e31fda66fe314ea2057e55fb4adfc691fb47f12fe37dbf8cffe31ff8d4cfcd5f7ef04abf357e95fb4adfc691fb47f12fe37dffe33ff8d799ff5d5ae7fbfae9a717fb4ce9d6c536563d2b7ae463d1fa4bf8cf7f75febb5886d33f70526d6bfda2fd9f67d8f58e6c6d6afe13cb1f8606acad51fca8515f587227ef3faddeb9ed15ab57ebb5bf8ca3f4335c8fdbd727ff097ae7477f1aefeb57ae7b4a983f5f457fe333099c4c7c1fac3de6ad5abf5dadfc651fa19ae47edeb92f5cfe35dbd754c049f457fe33ab56717357e95fb4adfc691fb47f12fe37dffe33ff8d7d61ebf51669c4fdc1fac3de6fe34afdabf895bf8da3f88fea5fc73ba98093f 0xf1affc6e09f3f79aa555fb4adfc691fb47f12fe37dfe61ff8d63ae93e7ace2e6a95556a56fae8ad47ed2fe35dfe61febfd619afd4ae7160c5d55a6d6b13f7079d744e1e70ad722df5bbf8d52dff557f067c695fd7f1a48cf8d2dfc69fc711fd19f1a47f9fc692fe34fe3bdbf8d7fe37ff8e72fe1b5ad6f7c2cfeb7a484892b3cad8a56d208d8a3b096b7effbdfa436d32cbb53275062a8969dab45e67864ecdad5b2eca23897906a5bc6fac3de75f825294ab3ddaea8129ef5020632a33cd952d95ef7b6cbffc7e80f388220fbcd4a559eed6f7a8cf0ca08d8ba09741a43b743ff8fef6ace81e712ca0fbcd4214a52b7f842946792f7bdbb3fd0ffe209d4b5c12cd4214a52b7f842946792f7bdfe87ff152d1306b4f67ff8a5595fcffc53508369e9883ff11c94af372cff0a40acf256f7a8cf23629690edfe3f2dfdef3369ecf35205294adfe10a519e4bdef7f96ffe36203cd4a559e4adef519e46c52d21dfff1fde8fae92b4d961d76d315c72c51e6a4d7ecfbda6d3c7f50e6a88550a56d8914285297f8effd27d8879fd439aa2154295b62450a14a5fe3bff49f62af85c3d0f3a5110335442a852b6c48a14294bfc77fe93ec534f35442a852b6c48a14294bfc77fe93ec5f50e734f35442a852b6c48a14294bfc77fe93ec5c220f3550a94a56ff08528cf25ef7bfb17ff1cea46f8954b4a49f2a13cd4094812b72c84085) (branch 39 0x297f8eff23f96da79a81290256e590810a52ff1dfe47f2d8a71ffe255f127fbff122059ad480dad5fc262299b362e59ee78a74dedfe1ef60293e59efabfcf86c79f9f6f7ad21ccdfc27baa665554d47f098a75bfa878fecfb3aff263f07acfb31e6d6a2fcfb8a6d6bdede26d6bdd2a53336b5892d37b74c8a7d99f7373317cc794b3f84f29a4c15ed4e29c917345b96c75dcb2d3df374d429194dedd37ff8ca6bb838a4fdc3e2fbd67062fbf78abf70bef69567b835dfe7c8b539bce6ac0b337bf6b57f15e0622d204494851455a84d535e4adfbc14b5773527fa087c1094fe8bf5dffd537be278a45fd09fa73a476a7f845dd51e05865222f61647489ffc55d23f577fdfffe2ae91fe3f45826fe2b56a7feab3cffdbf355daaf52be297ea45ea11a78bacefff15fd17fea8b5f94495dbf8aaf65e9bdfcc471735275294afe84758ff084685297f8eff6afd673af4dcc62a4c91f6b0dd624defdd62f1e959bacec79bdfe7fb7e6aa45274afe8476a4274294bfc77ff4fed58f56dafddcc65521c5caf7b7eaccfb49bdfbf4af1e959bf4f61f38a3cf6d5fd6a06db166c51fae999731842df5ef88a2471bdfbf8af0a4a5e890fef59ff7efd2aa655ea57f423f522f50152effbfeffff157e9fdbffeae35b349a548f7f9ff7eaa655ea57f423f522f50152effbfdbffea2a67bfcaf541616ea4fd29f34c6c854a8e44263f1dfd08 0xed484f0f710a7a5893c7edfe3b3c7ab1f9fdffed48bd3f7d05cf17eb3f7b4dfab69bdfb5ae7fdfa82a93a57f423b5213a14a5fe3bfefff7ffb506b37bfec33ec82bdfb5ad68c49927fefd4a616ea55d2cf34c6c854bce44263f7dfd08ff28550f710b3ac224f1a37fbece4dfe2d58ff7f7fffc7ff334defdad78fdeb35275294afe847f842942a4bfcf7fdffed5ffc62fc7d74b731aadf7265454defdad5fc578f04fdffe2a7ef8f667d867f7a7d2ed37bf6b57f15c8a8f393e2aa539fd6afa5515af8ac4a295434e4afe84fd39fe1fe50a50a93ff8abfcf7fdfffe2bfe97ff81c56abd2295d3dfe6a52a5495fd08ff285485897fbefff8ffe494bdfbf8af0559e4b14be16ea77d613cd31b215650e44263f38d1f7f423fcb7a42a87b8877d611278d1b7aece4f8ae3f78d9ffe2bfff7ff218fd7f602951bdfbf8af11e3fbfefc33e3c7b36b5e3371d2bfc8e2a6f7ed6afe2a12aaa76ddaeb5d2cdc62f18b54e8e8d4b03097ff694cfe57d659ff7eff2ff6ffca5833f2a76ff295fd09fa73fcb7a43b46112ff2f47dff7fff8abfcbff7ff7f7ae26f7ed6b01666ff6a58a7695fd08de90ed1844bd1f7fdffff7f7ae679a9629da56de90ed1844bd1f7ffdfde833cd4b14ed2b6f48768c225e8fbffefef5cc9664ed58485bab1fd653cd31b215678f1b3edeb918f87b88ca75a249e102f67d9e1eb1bdfe8ffae35a7b98ecdefdf))) (branch 44 (branch 42 (branch 41 0xc542c2553bece3f5967fdfab1eaca257f423d1bd9a3288cf25ef7bffc55e8ffaefece29bdfe6ac22b1e95fd08f5c8c7a32897b3effa3febb5d35731bff1937bf7f15e113175e584ad1cd06584fefd58f85bab29d67bcd31b215688e44261ac6f7bfa11b4f668ca43dc467bad1a4f0827bdece4f8ae1ac68f081ffc55b5fd77f6736ab90a25fc542b8e3143facb2c22b1f0b75653acf79a63642ad11e37bdbd9a3290f7119eeb4693c209ef7b393e2b8aec68f081ffc55d77f5dfd9fe6014a882c966f7ed6bcf9f7fdfd3cdc6f3ee2cd37bf6b57f15d97189804eab9f3becf9ff7ff5abae6f2aab5613b5fd08eb9e8d184aa3dc0e463e1644ffe2af5ddff7fff8abae6f3fe7fa3e26f7ed6b06055e6f9555aae12bfa11d722e11844bd1f7fdfff9fd77337bfcd556ab84afe8475c8b846112f47dff9fd757efa859bf8af75fcb8dfff8abf8aeaab37f15cae17f67cd4b14b7b5bfe216d51ee4ca3090b227ff157a3efff1575dffdfff9ef8eb55c04b0defdfc56be2b8fc3bfcffbfa407e24b575d7b933b5584869d0f4a9aa3de06ae6f052b1ff427e9dfe96909f8bd1a2c2a8f703ab9b8248ab8593b4ffe2b5f15c7df3dffe2b5f15c7fffcfd3b6559bdfbf8ad6abc6cffbf558296a57f4254e48b3fe209216a5ff3bffc57f4efce4537bfcd560a2495fd08e710490b52ff9dfe9df9ce279aac14492b73882485a97fceff4efc 0xe22c0e612cf138b39a6e9c3ea665da9eba8afc508b037bfe81e7899827d98f59ba70eb037f15980e99659a95de57d9f354baaf3b5d2f89cd95179547b9328250b227ff15739dffe2ae67ecff658a79aa5d57895b6545e201a5ccf7f67fb2f13cd52eabc4adb2a2f100d2e67bfb3fd95273669bf8af0978b9aaf140fb5b99403aa3dc9941285913ff8ab9cefff156cff65fccd3541cd5f7fa6aa24defdad5fc5784bed8be79e579b7c81c5089411fcfbffc55b3b6573914defc297db536acaf21f857fe15db676cb5f18dbb69f75e343ffc2b89b5aec97edb39bf8affe2afe2a3a5cf6f9ebecfb3e27dd29932bc37f16749dffe2dfa4f66fdfef99f7c091ec27dba3a099b5abf8af7c629b697fd07ff3f99e81d59dc0ecfdf1f789936b57f15e3daaca0e2d5dffe2aece29b5ae40dfeeb7f5368239afff15edccbf1c1af2cbb1c0079f6e66bfa904dd9ffe2bc4e96b636b6f716b432ed14fb1e7dc53dbff8aed7f153e335b5de1a5591bf8d3fdb6bbffc6bffb8a40db5f6077c4a6db5df33ecdfc54f37efe2cdce36559c8b9feb4ac9fc576e6fdf7fbcdd26bcf8b67c7edb4e8e51cf7ed6afe12fe2afbc097ce9e2013f37fbfff7f9ed8ab8db445ceb4b0effdff6b1d799d69e1de6e6b8730ca1f1dbc234d7efb9b9d3843bc9bfd9799fe6aeadd0ef056b0f31f14748afcc3e3ae0aeab2e7c45ce9830eeb93e2b547148a0fe71) (branch 43 0x66f1db26f0783c66ae3ed11fd9c7cfdfd9b075c1ef5aea890ee0c9bfe7e705722d47462ea41877fe9bf2d0578678a0fbadcf9f3788b0768326ff8cddbcfcfce0fbf7cfb59d29f2d3dbac799c88d917e72234f1e5af87c928fe214e19838ec93ae7221a4e893f67221a473935c0999c886fa1bee7ff867fafffdb677e544e1b6ee6bdfb5abf84bf8abef6cebfc9fa0febbfb3f74fb656b322ece444d3ed8726e2b59914dd653edbbdfbf8abefab4f9fdffe2bfef8a6dbb9ad6afbdb3fd87bfb7ff7f1aa6214b36fde66dbf78a60eb536ddcd6b56cfdfdbed36dfbdb5645cc658b36dfbfb706bc57d997c439a6dbb5ab67fb0f7f6f89047d481731855a1b6fdfdb9b6fde66dbf7f6f8b20c79b776ce615a1b6efbfec3dfdbed36dfbfb71e6dbf6be39826dbb9afbfec3dfdbffbf1646d36ddcd6cbf61efedc7d3656a060c7eb1e6dbbb777f6f36a775a8183ad85cc636ddf7f650edbbefef69b6ee6bf84bef6cfd478ab4fb3afecff71efff0973b1d1e6dbb9af7efbc5fdc7b8a6dbbefec59b6ee6fdc7b36ddcd7bf6b57dfdf734ad5eedbb37920c3e9f1088b6ef7ed6bdf6449ebdbf044cdb7735efdf78bef5d45cc6827daf3af6becc09b6ee6bdffdc7bc51c3ab5dcc6827d945b6ef7ed9fee3dacdb773431e2c7839d332e63188388f37e47fee323dfdc7eb5e33437b59a6f64dcf8fdc7eb5166f63f7106ac4ddcd37bb730f 0xb8eb37abfb89fdc5ad47499b6ee6bdfbf8a8a95e60c1fa8fbfb7feffff157302a56ddefdad5fc27ea3effbfffc266d76d089b6ed6afe13df6459fc100306dbb9af7ed6afe2bdfdbff7f04deffb36dfb0ebad731a09f714db7ec59b6ee6bdff7f6f8a406b89731a09f714fb8a6dbf6b9a18828cdee9d2bf867d47ff84bf84cd36ddefdad5f7ffe05dfdbff7ff5affbf89b6ef7ed6afe2afbfbfad79d5b4bb026dbb5abf8af704dad7bd66dbb5abf84f7f5af136ddad7be61c1e66dbbf84bf8af7ff8ae66dbf662cdb77bf6b5efedffbf8a6dbf7c4db7ef59bd1359b58ffe2b14deddf5fff150cdad1fc54336ddcd7bf7f097f155fd9fbfb7ffc27ff15e66dbbf84bf8a8befedfff09db564cbb62018bb478ba4b5f66da6dbbf84bf8abefefedfff1536dfb1f5fa976af6a166dd5f4b9d59de6a06a628516dbf7c4db7ed704dfc562d3d5fcb073e3cf8e609b6ee6bdfb5abf8abef6cff6bbfb7feffff15ff7f136ddad5e77ccdb7ef5cd36ddad7b59b6fdc13ef6469b6efe2afbfed77f6fff8a9b6fd8fae0cbb0f36ddcd7deedddfdbffbe09f716afeb45b4536ddad7bfb7e35f17ad16d3698e5d85d74d229b6fdf136dfb73799b6fdbdfacdb7735efdad5fc25fc55f7b67effbffad7ff09ffc579944b6efe12d9fee3ff2f6194a36ee6b65fb8f78ca9df51b4a35fc35d91ff2e2c6c8f36ddfc55b3fd47ff2f614e9b6ef7eeddf)) (branch 46 (branch 45 0x51f609b6ff51f78b26a3a8a6ca079bda3987fca2c7948b6efbfff02ff97b8a6dbffe05d8252adbffe05dd51e89a53ade7fe559b6634b34f3d43a0d9ce49d489d91392339b6634b367ff09b6634b34f367fa6cda59a79ea3ebcd66d98f5061d755c7233ccdb31a59a79ea1d032906cff67da524d9fecf8b1f67f29337dc6ddcd7bf6b57f097f157defcafb0df71cd7f157defcbb25cdb76b57f097e57d91479bdfb5abec8317d8fa5b22cdefdad5fc2609ebccdad4a81b76cdccdb77bf6b58a2cdf67b166f7efb20bf2a4dfc257496b98c3c5bec7bf1e6fb8e6bf84bf8abf2bec9a727c4a69bee39afb0cdcdd74a0b98c6fb86fb8e6bf84cdaf421bee39afe122cdf71cd7d80d395cc64cde6b7366860cd58b7f096b59a6fb8dbb9af7efe2afbdf66b5c923acdf71cd7bf391b789bee39af7fcc3affdcc637dc37dc735efdfc575d5e10a31f71efdfc57337dc6ddcd317579b98c6fb89d7b56f7efe13aa64df71b7735efdad5f787c789b6ef7ed6a6d6a19bee3dfb5aaf99bee3dfb5abf8abefdb8677df5f1307026fb8dbb9ad6afe12fe2afcbc4db76b57e5e66d6a7b4df71b77f097f151f5da976a98d02ea8c866fb86fb8937dc735efdad5fc25fc55f94a5dcd7e583eea9b76fca81f71cd7bf7e539148546fb8e6bdfb5abf28b83162c5e334df71efc599b5ad33687f090aa2056fbaf82f9f4aaf3f5d53647f8a57ef9a7dd 0x2a3cfe3371e89baf5fa99aebc8fd4adc70a5579f54d91fffc535fbaebc8fd7c1a47e955e7d53647e2e7c7df1f706655055b4a8c9f858eb8befdd6a3cfabb271e08bade64fcdef35d537cf06be0fe7f0b26a8e23def075a03dd5d93ba6835d77ff55b0be7cc7f2b71fb5ef07af9af68b8baaf03a5464e0d7c17cfe00882bd4ba6841ebd1f8d597cf74d0c1f60d753fefe000d75dffaf81c3a7099e7dc5d75b9f2ebcaffeb06aba1de995ffaa6f9c18357effd2a3cfd79d6fbcf06ad9ff0628fcf682b0dd42e2ede7ee2bf898fd69abc3ff5e87fd21f149f1e7edddc75834caffd7a1ff0e0c5dbafdd6f247f687b7dd7c22b7a36d0fdc50c1f7522ff83566ffba6eb0fd860fb374d6c6fe0bba61f7264cc13f535b2a3d860b6355622b71566d8d550aae4ae1ebbb2a2b515c986a765edd3616387afecc74d6ca80c16c6aac456e2acdb1aaa155c95c3d7765456a2b930d4ecbdba6c2c70f5fd9f29a055508accd55aaae4ae1a9d951588ae4c2c6ecbdba6c3d786a354d1fb0f2a8edb1ed3f7efb04fbcc7827d9f63cf686e9ab4a26bb869a3fd4d0f30c0a82accab40ae558e6565259516cbaaa902dfbec176cab7ab29d917032cb8b6ce1bc2abaaac81558216695c3d50d73a91588b14c3d786d9f5770b1c36586ada618150559956815cab1ccaca4b2a2d96605bf7d82ed956f5653b22e0659716d9885e155d55640aac136695) (branch 47 0x887508573a91588b148875c42d9f57620c6216510a82a83cd558aad4adf5d15a8ae4bb2f70d50f5cab33556889baabbab1f3488f485678eaedd9515c22ee22c7ab249e2cdf577a4bc3d786ca09ad15a8ae4bb2f70f5f0c61c11e7efd5402aad45766ab15592570d95d9a2b9164987aeecfb6c70f54365f609ad1508ad4bebf70b1fbf63cf6eca80555a8aecd562ab24ae1b2bb345722c930f5dd9f6d8e1ea86ca09ad1508ad4bebf70b1f2a81691e6b04fdac0ad3f55db2c47e6b3ed16422ee22dbab749e2cb8b6765778ef49786cc78707dc0ae3cd564226eab6eadfcd223d2159e2dbb77845b08bb88b7eae1278ae76dde92f0d9c378f7ce09e6ab255b256ef08b645ba5db770d9c378f679aac956c95bbc22d916e976ddc3670de3d9e6ab255b256ef08b645ba5db770d9c3783f3349beb99fbe7b7d56ede63f55941317eadb8fab7e171cf85e730017b1f9bb6722a04a0a95bbf4054074bf2f6ef0ed9b2c3230dffb31d6d3475bf3cf376cab755e256d951788049723dbbc436d0b2fb3e3c2db9e6ab755e256d951788049723dbbc436d0b2ed3cd56cab74addb22dd17896cbdc37886d967df99f19b32db8f355b9fb3caf3b6ca7de92e3cfdfbecfbf7c4c1eddb2d28b7ee1b61fef8e3d136bdcc814e09fb5a2dd17896cbdc36db4f355baaf12b6ca8bc4024b91ee1b68597d827cd68b745e25b2f70db6d3cd56eabc4ad 0xb2a2f10092e47b86da165f679aadc44dd579d02f3488f48567891edb2a21445dc45e7409278916cbde92f0db432187d10669fbcf3542aadd2b76c8b745e25b2f70c861b6f63ebc248b99e6a8555ba56ed916e8bc4b65ee190c36defdcd3da2f3542aadd2b76c8b745e25b2f70c861b61f57b770b99e6a8555ba56ed916e8bc4b65ee190c36dca1765bfb9a7b7355e281256e450090152effb85961919a935ed3efdf1e707ccfdfbf7eccfdfbf33dbb4f68f33f70765e663c7f31f345e609f11fb47c1e2102827ef88bf4178f3141f808e79fa138f2cc19ef377efb4a18a1bdaddfba32068c9d20739d25ce9f13b77efcae750f6a1a37b31e2f905db303f3cdf9541d427b5b9d2048cbf40c77e977efb5dbbf87cb0ceb505da62f35075094adce90250312fb5dc3e58675ccf8e6a0ea1295b9d204a0625f6bb87cb0ce9262cfd07cfbd25df94df945074f6fcbecf8e7c83ed9827373a50950c4adf690310352e8ddbf2c33a87b5b4f8f1e39a83a84a56e7481281897daee1f2c33a1f5e77a2f507e3b4f809142f1e5f789d7a0f9cdf7c7bd25df94e68b7e57e55a76a03f70f966fbe38b3f7a839f3e39a84a86256fb481881a9746ee19d43dae3cf50939b34f8f3d4329919ee1b3d704fdfaa2e39b64551286a56e8c81a81c97c4ee164868decc7e6aa250d4add190350392f89dc2c90d1b69e6aa250d4add190350392f89dc2c)))) (branch 56 (branch 52 (branch 50 (branch 49 0x90d1b99e6aa250d4add190350392f89dc2c90d1bd9ad14481a9746ee1649a7ed7dfb83c4f3551286a56e8c81a81c97c4ee164868d3698a48bdf3db9ac581430288fd0de3e87559909c8f01fef6111f98f5be210e4157794ba33bcbe97bce1917798789ecf9b91d8347ebcf31eb21c81ee8c9746779ee1917468789cf69acfb40d1177103ba1e93c5e5f13bd25e1a318fcd67da0688bb8884e8724f1c47dcef497868c6b3efdaf123ea1021a63dc8e6a1ca1e95bbca07a0aa5f4bdc3230f121bceb3e79a87287a56ef281e82a97d2f621c410bced3e39a87287a56ef281e82a97d2f621c410bc8f3e39a87287a56ef281e82a97d2f70f121bceba56647cf6843b69f01f9a8aa8ba56fc105d0612e93b77987a587c167df99a78f3c7138f3c7136cde63e6cd827e87391e03f35155174adf820ba0c25f11d2770c8bbcc3d2c3e1ecdc8ec1d9a87a8aa56fa54154174bf0ee1917c486f30f4b8ee7be3ae09b911148e6a8450e4adf1103903d2ef3dc3235da8c587b90f13d9b911148e6a8450e4adf1103903d2ef3dc3235da8c587b90f103aa7326c1e3ef9fb823cdc8f084cd560a1895bed20620725f13b8645f721a743da9a508e4785866a18a1c95be2207207a5de7b8645d3a1ed43c4f63ebb9724669b91ca1179aac14312b7da40c40e4be2770c8bee434e87b5ee69e6a84558256e9c8b040c4bed770f721a743227ef6e6d 0x93ca10c7cd7e8e7b7dcde145cdfa1d9b916c46e4669ebf7c5c8a4d2ecf5c13e6fd0d8b9fb3e6fd0d8b999fb4fbe6e44137e8766e47dc13e7b7d8fe3ee6fbda0fb823e6fab080339e62c3c59e73758608b1e0d32c9b766e4795e0fe3c4790ee43e6eddafd0fb8115985f9bf473cc1e79edda3c7cd80636ac7cd9baf6191fc66f035ce0ed806f9ebe4738edda3f5cdd7c76cdd6477b83cf9ed7dc51e4f1e7b8fb6f1106d380879fbf48b3d6123c9288ae09302a4f8b466128054a447aeee4fc06e95f91dac0504a725402b52c1969c7e445712693f485b8fdaebf1480bbbec174affaa5d5fa3b2178cfd63fb9bf2436a87f8a4f5f8c814a442d23572933f2436887f70ff9fe34b90892e961fcc3fd7e4ee1ac86d70da9da75213808a023cd4954986ae527769d2e4264bf23ac769ee1b43b5739a99a701166a46a4a3572933b4697212a5f91da3b86b1da56707b83042447ce02398960e6ed0a4ca4e3572943b5697213a5d63b43b5770da5daf14ba90d69323d679a91a928d5ca4ced1a5c84a9768ee1ac7699ab3f707b827de92f060808cf525526768d2e4254bb476ed38f20496bd38f9f7a4bace09bf23acee1a586d1acdf93b869730cdd6770da3304e0c17e483dc1f7ce0f39bef9ed0a90e621ccfb5221137523e92c76b86ae5263c5a2ee759a5c847d2549e29716874aeb3bd25e1f23b4eb3cd48444dd48ba471dae1ab9) (branch 51 0x494f159773f2697211748d278ac7e4ef4978695da0fbd25c0427e91415233c792ee7e4d2e422e92a4f1687e4ef497758122ab7e3e7de92eb37e974bde92f0f903374bde92f0f93304dfa7bd25f652067ea9b35215221ab948df934b90892edefc9dc34aeb0a9b33ed48444dd48ba471dae1ab9494f159773f2697211748d278ac7e4ef4978695da359e6a42a44357291bf269721125f93b8695d6733ef497586737b3ef497d619f7a4bec4209fbf7011291bf269721125f93b7598f49fbf70735221137523e92c76b86ae5263c5a2ee759a5c847d2549e2d0eb3bd25e1f23b4848aabfc73ef497d609aaeb4b908d2eb3b75eb3ef9cd0769ba5ef49787c9acfbd25d619bf4f7aa9229c0ba1bbbd82390e25b35225231ab9495d2bacd2e4234baf74aeb3b87c8ed18ba0f89e302eb35c1cd57c2f15fde92eebdcf1f31eebd485389e170d7e970b4a2ebb3edd29f31ee79d7c5da702ebd5f02a428459a91a928d5ca4d0f91da34b90892ebdcf434afc9dc358ed2b3f7dc183b567dcd8a7eaea0edcd57ca423572913a5d2e4214baf74bdc33cfc98ba0f89445d18abecf13db4fb598b375fcc7fb831567ce0f67de92f04f68bf7066c18b0cb057514e05f0dddcafe02186bbdecb89b9b9474aeb948948c6ae525728eb34b917e973ceb9ca76e961f23b462e8171e3d70ddb4e05f72bfcdcf39455f2afc6ae500729a5c8bf4b94ee1 0x9e7ebe679aaf957e357280394d2e45fa5ca770cf3f5aaf8e6fabfedca667d9b9e157c9f6bd2eedcf2af8fdf3db02ffd8a01894edca3f59fbef4971e7de67ce05ff6e5359b9e157ebd2e4c15c33d24f200779f6e50fde2ba68b73cfd78f4ecb88a7eafa05fe6e514014846ae52273ce974b917c973ddb9487d6fc8702fa6c0bf9b99e27b129db9e728abe113755ff4023b5c3572909e3d777394d2e45ff401278f5b94ef4978679d29fb817daaff500179e6bccf1ebedfad48444dd48ba471dae1ab9494f159773f2697211748d278ac7e4ef49773cfd70d2bb42af8f5c001dbf59f7a4be67afb49b9e1789e5d7b483d5ccd5175f1b66b3cd57c226ea01d218ed70d5ca4478a5bb9faf4b9003a4293c52bf5f7a4bc33cfc9ee2cde707c4fcdae9248a29c18307bd25cfbd25cfbd25c5edd7ef383140888a7cafaabc8c7e8041a6ce0f50151173d079b9fd2e45f25cf766fd6db31741f1ef4371fa8adaabe3c7bd773f7b4b9115d0049e3d6fdeef49773c6ebf5aa28e4aebba1aed2e45f7401278f5b9eef4977ef2228f9baf1fd5f73cf13c7cd7d9f66ebd6666fdec57ed8a61d57d41e6a8a55f0d5ca0104373da5c8be4b9eee0c3ef3f58f3f7945410f375f9aaf844dd573d008ed70d5ca02725763d777435cdbe9722e3ab949e1bbaeef4977ef433ce7d1147edd7c0b8cf15cb375f043375e7edfbdec7d7767ae29f7a4b8515)) (branch 54 (branch 53 0x5cb3dc1f1c6b375f954f7a4bbee9f7a4b9f7a4bc4a9598b83edfa5d7be93b87da1f78e0fb7e983de92facfdbafee1f60f3f70433f6fd2fa4ee1f7879f60e7041382fd2ebe0f63cfb75f079edf73769be93bd25e1f79619bafee09f609f7a4bacdfa5f49de92e7de92e3c13ed734dfa5d7f70fb027d9ed9a7d86b3f7edd7be93b87de3ef497d7ee0ed59fbef59f7ac7acfdf7acfb9ab3ef4970cdf49de92f0fbc09bafef4978915ef9ed72db608f83076cd831d5db47f3d7063abb9edf3db071755c58f7b4383576adb43cfdf3f707745b9ae5b655cd38171eae6aee1bd5f02eb94010071ebc8269254406ae511867dcdd2e40175c975d0fadcff6eb9b773cf8db6453f618170229395c817ca0022b880c93c8082292010efb05cd510a9e3b2088c9ec4dcafa1e3d24a82084f8d5ca030fae16c7c7a5c800985bc335fafb86b9cf39fc5c09aae34b917296dfb75cb3ecfbd25fd9c0b8817302fa00005d7280a026443492a2235729043c6db34b901130cfbe3edd736ee79fadcd72c8b83eae4f0dc359accf9f3f7cdd773e7eae399c0b9a6f03a1817c2293900000a8208ae22124fa0888a48083bec16de0b96520a9f3b2108c9fc4b640616cd24a88884d1ab94421e38695b6697202261f5c32cf8fb6de0c33ce7dcde57334fd82abe400c80e9254106ae51087d6f8f4b900130cf3f5f6e7dcd45f18a019e3d662d66e7a6f99f 0xbab8067ee2e2b8e98203d971acf85f4001efd01f4120e441cfe9254446ae5206d9a5c82297eb6d9db9e7eb73ef8dcd72d8e609c4be88001501404c8869254446ae520878db66972022619f7c7db9e7eb735cb453cafb492a00357280bf5e9720025fafb73ce7d57c7045f704fdfbee083e67ef9b9e4cd04f9f383c62eb3f57d52407900d24a808d5ca08e7f4b90052e7bdb9fedfadf1acfdf7c78eb59fbef5aaf8c5f9f7a4b83e660b9e060fb8bcafb5003f7901d24a820d5ca20f8f4b90112f8fb73ee6d5c4df33f7c78eb59fba9203ee09f67de92f34fbd25d679d4901a80ed38e496d60f89330271c71f910b92288f1d7cf9e26f757016a4815f1b9adb20043f12621086ec88c5eea4815b645e6188ebb9c538e496d7dc327b04fbd444e3925b5e3178f67de92e19f893c7241dd4902b96c5761b399cc23e9076db1cb7b0cfbcf69c0231789e1b3bd25f5c13e3de71769c724b6bef8fbecfbd25cfbd25f68671c92daf7b4fbd25f5ed3f126211e79fbedb6453864f619e4462f3f3f3ef4976d9ccf223db6cf7c769f7cf6edccfdc5efa23db6cf7cf59f619f7a5d04fb0cfbf7cf3d2e07df3831761142038e5cdaf8ba2b9fe90b9fab80bd9e29713e7d9f8bb9f6bab73219f59c72e6d7c5d1245cf9e2dd24ffbe679d70c911f3867e048a4fc5d15cfaea5a09f13fcd67daea6119c0a4e2f29249c72e6d62baeefb33ecfdc5) (branch 55 0xef5fb82b38e5cdac53f7ef54a9c542016bec242938a291678f2453ed662eaef271300a54fc5ce7c5224f3f7dbf273d698b353178a75cd4223f172e29f7ae97191808d27e2ee92e78b42fde2dcb3f177bc4c03af563f5773aa95f671cb9b58aebb95ef70d73f562dc19f3efd5ee2ddee0a57547c3e19ff7cd79c33fc89a4e2b987b9abab263e219f35a2776253e66eb9cfb6ce7ee0f337cbe1374a6eb3da4df2e7db61aeba30f6d87e669a66e167ee0fb83ca33dc18be7b62ed8b078d5c5e8125c76c58b173db375fb83157b62e3877167bf1c8759c047efd26835770c027175700f9e4a3492a523572953fc697214a5da5fe3b758ed2ed505dadfe60233889a227ab4f0711402a5285592bd24a960d5ca5b0fe5fef4b90a92ed4ed70fe1fe7b76976a8aed6ff4ff914ebdb590549909f251a495291ab94aa1b53fc697213a61b4bb577a7b3b5bfcfb3809a2c04f160288b014c5c9569254ac6ae52c7fad2e42b4bb5bfc3fd76ed2ed4ff2ff75ed0f58acd88d498e08bee09f7c4fdfbef6f99822c1e75ec257690527a7b6c4d079fb838f6dbe10fef69c04f160288b56a821ab5c1082a5285592bd24a960d5ca5b0fe5fef4b90a930fe1fe7b76a76b3d3d9fe9ff39d26a4460d26672b627d6707d28c94e9254a86ae52b7f9d2e42a4bb5bfcf6ff0ff5e662f4f6e7ee0f3ae04917b83e669ab807ee0f1e75c1018e9e0ce0288b0 0x14fbd4aa0fb8352407e95c11792c8317492a5a3572973fcbfe697216a5fe1ff3b76b7f982ff4ff6ffb8a582754b2ee2f528aba0aaaecac5e4a7492a54357295bfce9721525fe7baf602bb5e9ecff0ff55ecc8a7c7253a4952a1ab94adfe74b90a92ff3dbfc3fd71abe93755798b83929edfe20293ee29fbf7dd49ba378fc18bcfbda6ef8557a7b77dcc5c1da157c53f4a762a115da95d4a40a657eff2ff5a4952c1ab94b5fe1fef4b90b12ff7dbfc3fcbfd3947fcc5de2e3ef497897eb3c94f6ff07dc549b94178945d5330ff176df08b0d52c62f2bfef4977290789f7998befdc149ba60b3ed74c3db8bf707643867aa5a0fabf83929d24a950d5ca56ff3a5c85497f9edd31ca3fc3fd55c51e7ee0f3ae2c9106b3f50d5240752407afb7c53a9203ef497827d94377a4bf13f7de38bae09f7a4bc559f7524063a19671c92dac1f127ca5bdf0bfda1e299e7e52d727c94f7777757016a4815ca3a63fc413892dc714ccfbce2f38a7c7b8a7c78fbf7d9f7a4b9f7a4b867e24e7b25bd830f03b74c3ef497db99c1e3df52ddba61edd2eef6867c7bd2e8bee0e3da04b2cfc49e205ff929eeeeeea4815ca3fc1817f9f6e522ed05712fd67e24fb864e4a6bda09fba92057f80cfc49f7d9f61acfb0d671c92dafbe3cfb8a7efdf7ee2e295619f053b418781de92eff1ef6e7a5c7e7b14ace3925b5d7a9577edfe629fbf7d827deb0c))) (branch 60 (branch 58 (branch 57 0xf9f7cfd8262fbf7050a879c72e6d7c5de24f8f6ee0be2f4adf143ab80bd9e3f58f680acfc5dadd33a58e9957014f1fbf1276d5de2c53f177893e3d9df3945f8bb6f8476d38e5cdaf8bbc7b06f81df67ec2bf3f1edc5609f8bb8fa599e3f789404fc5de24be02f1c0e27ec3aa2e3fb4e39736be2ef1edaf89fba93245cea4192287db1c51f04fc5ddf716a66e0f0b3ec13f127b3dbe123b4fb3efd5aace39736af81dc3c0e271cb9b57c0ee0ed05671cb9b5f125f03be27df159f7e24863cfc49f1eddf7dc53f127c7b3bef7df8bb6f8491f8f6edf03bef69f8f63e75e29b9e63cfc49ef6f849d4962ea76ce63a3ce39736be2eaf6cae1e2f70f15671cb9b5f1770bbdb0fb3e298be3cf9f3da3fd838a2d486494fc5c71cb9b5f170fda7e2e3da7e2e1e71cb9b5f173e2c3c5c7b41ce9997708fdedce1e2f9428f383b7c5cf80f8aff38f6826e98ff3e24edf0953374aff3b78c583cf1f937c04481ba57c07f935d4e61faccdf0135d361c1f7b520c58bc76d5665f5ec31dbee2f3e7025bdd36c3a458b8bb8ede7b6ae2f475edb7dc5e7cf9fbf2a3e23eaed6775db5abf43e664c8671ce86d4555fbf1d15700fdc5db95fe92540c6ae506733a5c80697cb99ec4774574014dca3f140ab38e7436b12ff8f8e8880f8e41b492a2435728a39cd2e4124b94732e73b11dd15d0057e26db14fc745746b395fe92540c6ae506733a5c8 0x69733dd74015ca3f157b5c1eaf6657b4378f8a71ce86d78f8e8e17fcf207a495061ab9449f8b4b90192fc5d88ee8ae802b94732e71ddb4eae01e57fa495031ab9419cce97201a5ccf6e51f887fabf38e7436b9edc81e9254186ae5127e2d2e4064bf17623ba1ccb9cae887ac723ceae01c18b955ae0c5ef4977c9ed16f915569c4a76f9db9c1e79e3a07f87f7ed0f47b1e71ce86d4555c0bf8b5cc0fe557a495031ab9419cce97201a5ccf623ba1ca3e5f89fb6da56c8ac1834ab9caffb41abfe947558671ce86d7dc0bf8b903d24a828d5ca0ceff4b90152effb728e65f8a29c73a1b5f795fe92540c6ae505733a5c8069733db9477fb76f3cf6d22a48bdc131be8d3a2bc603997e09c73d9b5f1ede3a3dc5e00f1273cfda82d5f656e674b90192e65f8bbae802bbfc7a209c73d9b5f1ed57657903d24a828d5ca0ceff4b90152effb732fc55d0ca64caf69e545a495031ab9415cce97201a5ccf6d91df9aa88fc746dcf207e610583db9977f14fbe27de67df13ecfbe39f6d9140d38bf385934b93d05406cf17fdb993da1b647e2894409f8f6f1d0103a9395a73505abecadcce9722bd2efbbae802b9977eaaf3f1d1e79e40fcc20a3fb732eff8e40cfb4053cddf04187edcf1e2c5f2ea8987acdcc9e66ef9dff8920acfc74763cfb1fe1d01e3b4f29fd24aabc6ae50377da5c8af4bbeedd11cc9853eb34f7ec7ad3957e2) (branch 59 0x89d9bbea9203993eb383c4382157f30fd03c82d74657df906ec1bbbb77cefdf8a0579f9d7ea10abcf5cecfbd25e29f1ee29fbecfbd25f69c1af6cae0f7ec13ef17c09f1af6cafb04e0ed8653df7b4fb1f99c10c3eabfb77dccfde977619f62f69f7b4fde977619f7a5d176e3a2257acf88014506c3262ffb77efc5b4ebda09fb04e164ec79f67905efb77eee0567d8e0cb30c217dbf38a7efb0dfb7b83305a4e39736be2ef127c7476e89d12744a9a6eab80bd9c6fb6273144827e3a2b8e0fbb8b4c0b83d5297a94e29f8bbdba276ee3f17767ded38e5cdaf8bbc49af6cafb04fc49f1d1dba24329de3d1b4e194eeae62e9a61f753b889868863a261e874459e1a9288da86898e8891293f177893e3a1b23beeddf55c05ecf17c09f893e3a1b23be8593baba33975d68ce377eb37778923fc6a9fb0e8f49f8e807beccfb8a7d9f30566fd8149f8e8e7ed209f8e8edca76b3317cc74a24e39736be2ef1d0627a0fc5dee2875263e17591f0fdb6d449143d1e51b34f68f1fe2ef127c7b3947447e78e88a7e3d9b23be6d78923fc221fb0f33f1778f67e873b7edb697522a18b0415e3ccfc5ce51113ecfc497e8835efce50334fc49f1ece8914fc7b3bef1247f8461f8f6a92c4d4c59ce6479fbf63fc23f6d6daf5f0b8314efd8efdbdd740c629dfb45e271dcfc04e3b94bdddb26fdc18be7146ee834a5870e3063ae88a3eb0ed5 0x717a0fba4c4e045acd663ae88bceba0b03fd838f44ddd40fe12ecdfa5d73a5d54409c73d9b5745f1d1e28b9aa934b914a9ae1dfdc775d0057e9814871cf66d5d172a5d24aabc6ae5593bed2e457a5df76e1d9c53745ca97492aaf1ab9564efb4b915e977ddb87675d1707aba195d10d7e28b14e39ecdaba2f8e8ca97492aaf1ab9564efb4b915e9ae1dfddf775d00570ecf173babd99b4e39ecdae54ba495578d5cab277da5c8af4d70efeefbb70ecfdf159f67de92fb4f2a5d24aabc6ae5593bed2e457a5df76e1d9d4960ff78f4acfb1e7cf2a4d24aa946ae557b8d2e452a5c76fd2ef9fb713ca93492aa51ab955ee34b914a971dbf4bbee67952692554a3572abdc69722952e3b7e977d34d669ea9114b9e3d3d9ba28fcdc628bb4138e7b36aaa4d2e452a7db8edfa629c73d9b5ca93492aa51ab955ee34b914a9f6e3b7e977d8b967dcd1e09c73d9b555269722952e3b7e99b37c251f478f74345f734e39ecdae7952692554a3572a9dc69722952e3b7e97ee7d1ca90f2a5d24aa9c6ae557bf7697229d2fdddb877db4f2a5d24aa9c6ae557bf7697229d2fdddb877df923ebe1d233575c93d3a20d56ce555d79aa6d7a6267fd1e3a0c6fdb4f6aed80ca93c5166eb17b44d1414c34559a6add07c2c5e1907e3da6c6d16a8b95a7b15238641f8f69a9ece368b8b71eb83166c9d1364e88de8ae8cafbd523e67545d7bc5de2)) (branch 62 (branch 61 0x4f8e87e9c7a4cea8bd2c6f42699d87545e9637a2a7710b1bd18a2c1f33aa2f4b5d0037e9c7a534cf19d1bd114dfa637a229d517a57e98de89be36cfa3c7b4d3aa2f4be3a1fa637a1f47babb541f5f10919c7b79e9ed5d003a600a7747bf8ab9175ef80fd052f5d1af398f8a2d7b00e37daa9829dd32fbdb13e91ca3645440275edaf3f6f145d7de93b3af6e95fb77a4bed37eddfb3ef4970dcc4dfb78a2f7a4be93b9a75edd2f8a2f7a4ef1d1c4fdf79827e28bc76f7a4be93bdb34fb3f145ef4970479d7b74be28b5c229ef49df13af6e96b8453dcd3ecfbd25c137ede28bafbd25e29f7a4bd708a699a29dd05fbefbae7df15d11f48a863a93af398b9dbf446ddb4ea4f4b5700e36e3cc79d49e96ae01c6dc66e7754803af7853ba21f636c7f97e6fd354e14ee8e761f71da1c85e3b73677c5f50902179e50d19a28b8cf40b8cf40324ef6f9860c93b7efeb16716ada22f7bf7e2efa4fc84d31c45ef925478389dc67db7c92bd9b98b9dbf7f1efef9254e31e2b56e6273639d0d16bdee76fdf3d7177ef0df445d61ef925dcc77c92bbe49539bbf5f2869bac5e7bf68f373b17c62eddf24aeb1efa37c92b24c47c5dfbe495d7cf8eddbc768bdf24ecdfbfc73db249e3cc38b37b0c5f30e3bfdb7c92a718f16b087be4f0924c93b93d12749af8f3de79ac1cf9ef924ee86925649327b49e8df24ac9ed274e49777473dfafa21 0x2e213b10988851443a043d842e1188df5225252a4ce2cd0d2083b62cde61d1894d848a206be3442773d0848a200314400f9a73e394bf1e7362ae24e08f9327a828e53e2d143c4481516aa35e79f548052e19368fd7e7411c2a7e7b75f62aa3103e6d04302a768f0e899ecaab0c7b478f9bad3c681f8aafec1c74f8595109dae6af12b98ab31f341cadf1df3758b17881f3415e2db5e2881e78eed198c963959bb1e2c4e4cb71d71a02ae8afc7f40683f580f9902c82105882f15f41fbc880fda446887dcf3c48d07ed8487e789fa2237bc366a238b6849850f3d0b28f3722fa028c54a751b6aba3e01d97f53f0f440738d36e62f6214ec463c48223a494db0d59ef8a125c364212acebce2536cf2924a496c8564b31627b14d9da579f687dd366dd2365941fb21736bf309b4747ae889d3ec468d61e86d92b2c0eafe13714880b087b7403b24ac52dc79eba3a10f13f444cc9e61e27e8e761325d563bcab136878b13d893cec9b44cdd1ddc8d924e217e3f81d7ee134e8e74e6c22961e2c4f60e8edf630d0e988a6544488902678708d3bd624e9a0bcfa6a0361e3e2c8e5238f4c94de6c69af136891b1723a893a6d23b48e424d8cdffe73530a9c384c255fef3b4326e63cf0e1d3117e4e09cd10fa39d4defbc3c04e6ab0e18ffc26a775fcf30f16cbd0b28f2d4f3409ee1cf31cd29c21ea63143e335d07e1cfe6890444d1a0) (branch 63 0xb018740dd6e82c04987e48cfcc8f127fc9a8f0c1cc30f31d81a7087a92b647eb149065661d35d4a74547421d11321d52f3d87604aff0e3651ce824870e326801c3e421231fa123c5923c931c3aeb4893403a22667ad92b647893fe3996876136195a24eb0408723af6a6dac312758391d44839b3719c09954daa9e4e9a88538799a1d3a9984d7340c2d3f1d30e308586c686471460ab41da2d58118fc1d39f3c0822c9a672692c91e49fe3441bef069e2453401a22567d049a09349238ccc1bb037621fde8035a3dd83efc58ab105e249aec78b1fff3d14e00b29deca793c04be9fbc8f27157f5079051962ac7795faa863942792bd75df1916230631c863c8ba9186a502ad2771a9d3b037621feb72d05c69add8f163ffcfb83799cc96d3ed90812e87bea949422148463963f9081317606ec4358dd74148c677c69df8b15620be4ac0dd8f163fe7fadfbf3709cc85d71d54ef930012172523a9faab43910cfee3ce132035e10d54f70dc78efa9496ac3ac9c68b3afcd55fac9b1590805fbb037621738647bf0ebd82ec78b1f74fe83fa2728abfaafaa9dacae33b22eaa92aa7cb0671e253204ec78b1fb47dfff7ffa5ff7ce2a4e16d85ea1d2c33fa0bfb67de3fa4fff3f59faf762711270d743390cd87fc9fdb7ffff71ffeffe7f94762c9526637d9caceacc293932dc75c680aba2bf1fd01a3fab01f3209905217b0862be 0x8eefc888fda6389679e38e8ebf6141f9e27e888def139a8962da126173cf42ca3cdc8c680a43529d46d041d97f53f0f440738d36e62f6234ec483c48223baf086acf78f9a125c4e4212acea6c4a6d9e5249492d90ac967ecea73b4a9bda1f7539b74939651d9e4426d7e69a3a3d7444e9f62346b0f436c95b6075e74e29502e10f6e8076495aa5b89bae8e843c4fd113324d0f13f473b0992e3b0ff6724db26eba3bb927246d42fc7f03afdd27473a73610967ece6e86cb2d0e980ba224448131c7fe34ef5893a642f3019f78708d07ee69375f4d54da6c69af0d9448d8b91c849d3391d6470126c62ece735595369c2614aff79da193626e3cf1ffe980bf270731c8e7537bef0f0139aad3862ce1353bafe79878b65e8594796a79a04f70e398e655ff87a9a86064f97476639fcd12088e22c0c053172187884450d4ded0e9e3b4a7dea3c9f710cf0e7862c9a57a790d7529f6065481d3b5209371f648fcac08cadc39eba94e8a8e843a22643aace7b0ea095fe1d2ca39d0491e1d2473070f9084907e848f1648f24d70e5ad224d00e88999f41268247892cc733d0ec2c10cd0093ac1821c9a1ed582d61893ac249a1120ec13729c099d36554f274d4469d3ccd098eb8ebe206169f8e9872842c3634523923074e7da2d58718fc1d38f3c0822f265c799c9a427f26924792c463461bef069e2453401a22567d349a69349239)))))) (branch 96 (branch 80 (branch 72 (branch 68 (branch 66 (branch 65 0x4cc255f6250fef40119a60fbe2249b52a14fff9e8e700aaa77b29e4f0157d69fc8f2595e750790baa27215faaa9f6c84f29fd75df1916215d3b5831e45d71c352825693b8d4bebbb8943fd6e1a0b8d35d31853ffcfba3ff4e65515ffb2102a987beab09422148e98acc31c205435eec4a1ad7a1d05538cef8d3b4c6927b83a80a7e6ff41fd3b629cca86afeaafde4c052d7a494aa4a9faab45910ceee18a132a7aa486aa7b86e3c77d4a4b563432422a6bf35551326c7a61009fae9e250b8c3c7dd3f645d834c814fb9ff4dffd3a22a7eabeaa75b2a0ec8a2aa5aa9f2c1918a2675c00a7ed1f7fff9feb3fdd9c54f43e10bd43a587dda0bfce7de3fa4fb1ffd3f647c09c44f435d0b6c2d90df27f6dfb3fb97e57ec5fa23e0593278e7364ff10c1744550a28b0c59ba24e2a7f417f647449c44fa7ec4e8960f39ca3090553e8a1ce71545a0bfb13649c450a7f446c56026b9c44fa5d12c9c027cc7ae7114296c56733ce71543a0b6c5388a14b62b0fcce7048e8853e24b0ec126aa13e145cea5a3001ce73951ef1d49bf3cdb23f4ce2a8b416fa6d927114496c96638142cd39ca309ce71545a0b6c9388a24b64b28a273ccc19cde242a21258760902a331744276739b292833cca5df9b89c552e82dfa5c4e22977a5fa77b8b30c542eb3cf8ce6738aa4d05bf4ce22912fd365144e0900a43e398ea5e6fa7c29f6ce663d7388a 0x87ee4b87ee6c7663a734a97953be9f1ce71551a0b6c7388a84bf7363b0a9f39c554755224d059e3bb63639c454755293c775b1d9acdf4e7339c554682db1ce22a12d8eca14f8e7c76f99544e3e03627d37e99952738fa761a5b16aaa39c7c07e9b0df01f4c0af37c06c4fa6676576abd72b23dd67147c5c58956f162e18b1df12e07ebec3168ba1fd5f87300bae9c0020cb6082f90baaeec03c860cef195d09e4435d8444117271ea24fbddb682e34d6fbddb39c9cc894204504428be27210230edb4148234ee4960df7bb675ce927323032babcf26005a900c6dc52426450f16d279a108caea9b93625a10020e7fbec176df6c735406bccec82033cf13f9bef75dfed7fc3f4b38ab376d0b6e82ddb7e73f2df9afbe711670dfa5db3aeff1fe93f3efbec2b3956e72ae2b85ea8a3f8011c127020a42e50c5a6510d04d9a88d3169ba13097453cf35ebe8bf9806090072d61c97f084864bf423249292ac9504ad60e6b929249cb089069122c14e802b8d2889593f5252497f315f4b025b5e1cf66a2f5f9e39224d0e9749e00aebf311433f3d1793f82498b4f1fb0163b673edb45d5272cbcdd70453bd042f76ce7dfe43c7efcea7386b1fea7095bff63fa02e94bc14bfc84c3c7e5327ff2604c75e84bb0657421326db61147fbc7802916b93fba8bf4b05d1ca893417d2e171a6b3c7ef3d058d0bd0b1f84e645c96762344a676) (branch 67 0x4204d3a6b47562214d89be3fbdc8e5663c21025dd33f1c629c57f396a395ce888dce8e4448f8f414e7a742e34e9dc8ef23c0678b6c57627f1c7872cdff3416342e1ad6e89d04bfe25ff2c76ceb9cffe71ff67322449316d89fc7182f8ec19fc01774ceb8facf35352718b6c4fe38f0f3d82f8f37fcb2ab32218e789c84c91934c719e38e4fea1c93ac5761ea474a71c9b0e908032e9df8e3f1fcc9e2d74e9c73e37fc5f4f7c718c74e9f48f609e2db13f8e3c7f30f4b6e494b7476ce7fff9fb6b715142558b6c4fe38f1fcc3e4a65c6bfa764332778b6c4fe38f0fab9dc647119fdc36e678ae91c247691e6c75dffffdd7ef138ab8e9778e3a73c80490d2c359a0b3c5b627e49693f723bc8f58fed8ed9cffe93fe1f74fb93ae9c45c696216c7fc4043c5b627e4f3c7f24ad93f38ae76ce7ff7fffd7e73edaebace16e7bae25ee0b2e2cd9c0058447c89645210ec41716a31a90682e34d6e5a7324108121110a47896840923bfd052a8d3a5727e4375cefdd6ce6492a73260092950ca5c56c26484f17f24e12cc7ea4fc80ae1a4efb05dfffc1fe945ea70ec83032731e19fdb7f59ffdce2893bf8697416efff2dffcfe91ce4e20942d8975cefffe7fadff839cb359ce6eb8ce71417416efe7101522475cefec59892c9b9d18c8916739bec3b359d8249c99707282ca17c0887982b8a0b6c512414c4e6738a2eeff416efdf9fd 0xb5f84e205a5dfb6cfce3f3b2598739905005a88c211293cd0521002fdf60bf0517af33b20c0cf3c7867f6d9c50b8673417f6cfd23f39c40b4fefffe0fcec1e72e5050542d04739c512d05bbffb639c9c4054ffcddfd9399053e21cb0d361c50d36799cbb25c5f33df2e8e9ddf9efde42e8ffcf7d9288c5dfa891ca2910bef946228e41bcc1979bf09c521749a0b748e59d2ce21025b6ba472d64de3177cb229b8c6e400a90a11e738a48e91cb682dd2396fd63ad9c4234ba472dfa575961e2ba827cd394625ca439ce291e82dd2bac9c4234ba474aeb2c8a7b8c6e439ce291e82dd64e211a5d23a575965144e6460e5832d29b0e5214ba5b389a6c2429b389ef9bbd361234d82cf7cbb37ce799ef0659d92e6d366f0a227e72dd20bdf64dcf798fb314942efc71f99cb963e8e9dd236c397474f67131e72db66672f7d1d3d86db2c971712c3c2407b9244543f16c2e52b8a3964e4be0b62cc5d2e5a7375aff2ff938a49a0b7fa7fb75b3884897f97fa7fb7fd75b671d7f17bf7eb5c55e272825e67c65d84922cddfbd367139bbf7a6caacbec714ec167c65d92e29f1988c5cbde2149bcf7e38ec97177f11f92a38b8b0997295c572c1cd42c3c7eb1fb4cdb2592bdfc772c4d93496f14d9be62e38b14261fbf4bffd92cd361a6c9669b358b3b042ff59f9b9607ed92e2a6c96415360b0ce5d8766f0981314cb72d2d36453dfbd)) (branch 70 (branch 69 0x360b3df2fce5d8760f9a72f7d92cec9cf334cb72c9a3a7265ad3474f6133a3ff3df17582764b8bbf1fb8bc47a961ef9672e2b9c72cff22e5cb97671ce6ebd7bcec269bf7efb0ec964d5cb598fc93688dc7b96fd25819cb96e73f592ece39cb073c5251cebfcd03b97e7c7718c71f99ef974029d739c72cff2ff72821b967fb39a7be81a3967f9b259b960491efa332b13ac5b9cd67be81a3ae7fbb0c59ee714664eba9de636c372d9938df40d1d7396b259d199586eb9fedfeec94e623adfbc7d0fb627f8f1debc4ff1dfc78eb066c5df100acdd26fd860f73b9b14f27929eefe7bf8ebe3bf0f5c1f6e7f370fd9a459860e79cd48bd73993f840b00221581c3f4205826f9a0ac1c69dc9a20dbd37c6faf433996080c1ab0831f063fe343099600f0f92689185c68e100c337c58cd1f60b7a6f8df5e95586ad11d918719a2c69736f4df7fa0fe92714edbe42ffa0b6f9f7efe8ffa66f53887696f8df7fa1fe95bd598b31b353b394f77f1dcfa583c9ff1cdbf4e29fb7dd05b7d6fd3887e96f8df5bf592e9b7d79a7be514df9ce29ee82db6b7c9c43d4b6d6f96453dc5373dce714fb416df6710f92db5be37db16764e6450f9f19694d84f6683bd3613e9b35360b3df2ec9cf33de0ef3b37cb8aa7e7e7be5b6d17bec9b98bdf86da177cbe3e67bf7d1d3b6d6fc6df8e8ffdbf667bf7d1d3d86dfacdf2f8cbe21600e5607860843 0xc37179b8f017377178b3307be58ac22666177a30d9bd0bd13d24e2b0fa0b7a07e0f4d388c0a5e85f83d13d23d0587b8b9eec0eec16678d0634363d03d0ce2b03d60849a0b3c78634363f07a09c46074b093c681e82cc3d504bd67bf760739c560b416f43388c125e81e86c8a79ce2b03a0b7a09c46052f4165142ce72c124e658139b365d9cce6efde9b0b049b0b07366cd4d9ccd361a6c167365d9c4f7efb37cb8a72b0b8f0de628bf9efdfbcf7cbe366ec3f18bc66cbcc0c41ef9989cfce662a70f562f9eac645cd6f55388c5a5ea1ea5eadeaac3dfbb13178e6f5138ac4f58a12682cf1a9b1ea271189d2c24f1a87a8b30ff411cd5893b3cb147366f37a839714b17378eb2c64de7adea32c49ef3e3378bd3cd975a50f183c7fa33483616137efde6f4fbf78b4d92cb0dbe66377a5eb2cd672c0c6fdfa5a5eb2c9669b229a6cc581619cbb013b3784fcb1b52de3f17a7e29b389bd3cd4d8609ef9760b3df365d8761d9375963b7ce719764b3b25963f7efb033b273cce6ef7a7068e9cde9f583474f616426829a3ff3b376462f15648f7f197e7be69bd837f7a77a8f2c8efd7bec967bdea37d8760b3dfbecc6a3564cf8b7ffb6d947421e744d98836d1133e67f6d0cfcf8bd3ffc3cec3fe92cc36827be8ddb7d87beca39dcdea002e585174ffe18b6ffbe5d98d01efa077bb03e72f8cb0fccf7d00a6f4dfde9dea1ec4b29) (branch 71 0x40d1bd3d8d9acf7d0347a77b1b229b7f7a7317559122dfc13dede9bfbd41cdcc91d0346fef4f64b3a332b0dec4dec6cdd95e19697362cb8b2f8c69c79cbe31a6b8bce6eb99972cc4acc871335d66f76722f18a2f1b9959ae38ddc4ced4a082acdf03483c2ff7edcf3ec3c6f3667b16618bcd19f05ee1ef559919bc19285a05cfb893719bddbde3947bd9c5671ca682dee5ef1ca7f7ef77388cd25ef1ca3deff70f73616665668e56738ede3b6567b6985a07bb9ccb430d201a2eb47e6ad216971bbcec842d34881469cb518ddc883840353d6ab2d5ad5aca41f1ddc88beb5922280d59e112b7bb6824a5eeda0da215a386cc66ee9027646a4b55845ae74157fa01c66ec6207082ccf1bb910f63ddfd0d38a5fd68bc6fc490a1741678dce3778dec8849113840d8f72f76f7bf41fd10ffd3885fa5849e3778dfe1158ff3ddfd01f413ff59c979cacd56e76d0e732cf01a0568610b4526fd1a3840349df60b41ab495bf3b234a337f841e7f414e2b410a07416f723fe80fa11efe7119a4ff7bf41bdcd9bf6966b7efdd9e055a0468739c5689ef7416f7bf40340ce234297bdfefda02ccb3c61ef4ed4d955b950b3de1efb092592eb5d5a6df15b39e67bf6d17488cecdf176a921cbdef7a2f6efb31bdcf6e1d6887adfe4d8e8f6b7bdebada71cab32654456586eb5d6d9bb1f1478ed0168629c4d17395a3a04bbc1569062051a51 0x881cda06715a6d05b40b417d08d0b388d1a5a07e83682b38688e568e9052c32b47482865055a4469739c569b416d05bfe846859c468d3f41b4159ccb460ab488d2e738ad3682fe846859c46953f41b4258ad21efdf66fde096965c4d36ed3ada15a1a711a64b42d9380698b4f2b51b35216a876af8f35b43b444e2350968a687b3996a37e738ad4e82da22711a94b4459bcf2d49878dfc546ae26b36a527cd3b65a47f1b0b5bbf7c50d3670d71cbdbb76a6c2d7ed0c34d9e67ce8e9ec97b62efdf179f96c0e26c65e121b70f14029a15a20b63b4e81a59cce2d034b29c937827bf8b444b36883cccda1629b42d9299f2d37de13bf7c5a04bb79fe7f7c403c756c8e581b3e3145f1ddb48b8b1cb6bc36d162e73709295b71f8a4c24cf8edc3c6c731fbce2acea51b81db9c6d37f3e75a63a66061e5e12b2fce5e6d26de1e9a714e5a59a63416d2cf78d30de2710e52d2cd2ed30de2c398e6288063e2f19587c3c4aced70bd43c195b4dbce813181b656de1b346e0b74baed403e67878c6f2c6f0f7938a19d677c69bc24c48f4cd27a0b3c69b09391338de58f4cd27f4bbed4e2066961278d3612784ae3b4f4cd27f4b3ed598db7339430761f7fff72964d0559d46d33a767ca714df416fb4ff7f49b769c4374bed3d33fdff78ddacda62050f302a188599ce29be82fffb6ed388589dfbffda7fbb0c018a590d9a1b961d753601))) (branch 76 (branch 74 (branch 73 0xf33b271443ace8934167269b1bcb3eece6ce2086961278ed626fff6e6d8b3a343b07e7414282850b3769ee19b886738a59a0b7da7fb9c40c4b9afb56518eacf7efb07e7bf7acf78f9766dcf6e72c7e72f78f9bb864597b4117b081ca5916bf7b882a6e8c3e738acebfdefd05bfdeffe99ef2711874bfd8ffbb3d3598ae02e0f8ee58b7fb9c42c4bfdd92c96570f759ce29be82dbb4e21ba5bb58a6e7bc7d9e6748dcc9bb1a9b961f898bc57583f33b3783bf896768f6b7bae6ed66fe32e2f11e364c6e72e83f44d708f9c776d22881846e7c36c7e5b7979e6d2738ada682da55a59a4e711b44b4ab4b349d9c4e56d376da5e738adbe82da4da55a5a711b74b49b4ab4b59450b3b28b6732da19f0db6dda0cb97b36fbcf0954cbdb616db7ef8bcd364bad2faf84af0c31d6dac4829b291d2e67b41d9af3e1b8960cb4b4bd98b3ad120b3972ec8a764e799ede32c1e3474fcce8e9ecc4d3b258fe38472881cbdbf4579cbf3077b498b97e72ec9b99d82f7f1ccece272da4e5d867bf8b498ff3b3093a07677a0f3303032f1a03def4a3f1b4a014d26e69604782bc6d281a592cf860c761ab4524f5a5927c680da4f69ef9b40d1cdb31675af4cce59ef1f8da5034b25d6f25d8f79b9b64bd9839bce87f3fb4dfc57983bf761aac14e2f3a0439af09686937f1db1788590395abe62b5fcc47cef76de2e2c081368ecb3e38474adc6b 0xdf84b44dbe2c5578a2b6cee1ccbadf3456ea5a37722466ccde6d97bc56f76ccdf6f8b2c59e6d14d2cd36d3b38ad5e82da5da65a2a711ab6964b4bb4b34d34db4eb45585ab89b7d73668fc5810386e26d051e73656eb09695bb8bcf096975c2f54ade45a1e6ccf09ab1a6a715bbeb7c24d059e13b634d4e2377a5849e13384de134d32d36d3566123cce56ea26ec5c5163b79bfff9cda66bfaf94e297682dff6710b92d375ff7c9ff6cde85c7ffc8bed662cdff685d7426d5d7fc3986c10fc9a089a6c25dffcb6cd844e530d5ba8499bc962ffb195bedf9b4cb4dd6c9f69c564f416ffed3af65388c9a5ffda6ebc1f669d7b2b313942e45ce5effec6c9669b25d5fdc778a69b31629f32adfc65055e3c06cd45ce5d50d777ae508c9879e738a7ba0b6f93887a9741ffdbe59c4e5efc25f39c508d05ba1388109742ca28a2d59cbce72c3b0493990838b8b1365d92ebf5eb8f34d9b159cb969b31674fa83cf9a6cc5263f42ce2e2c4d976453b258b3962d7be81df92b1f8da0e61afc9e8b8bbf79ef9a72c5efdf64a7c2b25e71578a03fce664f5ff4bbe80e8b58186396736137f310338af5fb37538761f7b379fafadf09ab6cf256bddc1d758a43b280f772f2cfcb8bc37dae5f9ed5fdb1d7ce22e9a652d32d36f7cebec2bacc2cfeb7af95bce39f195bf1fc53175cbae17ab369b69e9c5703ae0893415c2391b309ec282cfb6) (branch 75 0x34f34fce2381a5849e13784fb4db4fd98d7ece01cae0c58bbdebf2e1ff519b507f5ed4538ae0e82fed8d41388e0a69f9f66a0b285c9f9ef69de3fd4592cb7cd375c2314d87619bd7ab783f1b0b3cce5ff50df9a6eb559566734debeb5f92e7fd7d6bf259c53fd05b7e9c43f4b7eb373f8b5fb976d75099529b4ced8b64b2589b229effebf7a6cf33febf7f13ad4f8db536799d1748acdf850f9624debf6d1ed3838bb4debf3b37cb8b84f0d8ac51bd7ed9c391b2c974e9eb8f3b0debecf33dfcce6ed37a9223acdea4e6e7b4e6eb7a937a9ad5a658a3dd8b8bce26338cbd7b78e354f6cd22f5ef4a78d549b691229e206477fe53e9c3912278d54891934b615fcb37b6691958b07fbb975c2f502934fd22f556733dd8b8b8b0f5e78d5058bfcb4b8a97aab37eb34d819a6c998bad626d16212c7bf5634e5bdb3d7cb4d98d50b9a75da7dacdf14ecff68338af6df964d98d66b3fcb5934ecda2e6eb109616212c2f69ef6e5e7becc39866dcb7d8763bf3dff96dfb029ef8b8b0f4a1fdca5f140cd7fd3c5c584ff4afb566a194e0860a6c240d220ff4e9b03396d23c77a6cc76b59d9bce6f1fe9f7cd38af6cd22818effe884ff6df48bed59be2d2765d8cd3671369194152efec36914d86d229b0ecd62cece7b5a44411018be66d23ace58f7b66917af002fe6cb1e9fa45dfd86f6d2828f4bbfb369bdb7e6a6c7af161d74e3383 0x368b97602766f0ce505def6cd22f5ef4b57fb9a7fb6fe96cdc162d7ee5db60c37b67a5fcd4d952d41bd7fe6d8f5e09ef7ff9760b397dbdfb767e1e72fcece27be726f9d838856b6e390334e5efb313413b399ce5819d86f7f64d37bf6ec1f1b399d8442cd756248b59ee40f7edd9f854b4b7ca2f5e10e76722e761d8dd8336ed64e799cb36917af7a507e89a0146f5f2eb8fd7e67be81a595e6860a681a58764b0826d1ffda0ffbe8bd7be2f3e3376eb50b3dfe7e72e2c5dbc417b66917af7a57a9178d2f11f8a4d7bc7e34fc75f9cbe3be5f766353ccf7f9ef7a5fce1d9b4c40102879ac04c40b0c40b285d672ded9e977d94267421effce59b739b45cc6d745cc6a10427286079cda2e0f67ac17b6da7b894d3c4e3d4fdfcecc7e685d75a441f9883f912fbfd84825ef7b66917a93b013def6df7fb312d421fdfecf336987b0fbfef33fbfd8d23acf7bdb3d7fd276713def6cf5f650a761bd7d942e7420824cdedbe930ce5c57b66917a5fbe4b8b6612672da45ea4ec1e6f6cf53ffd5986d04e5bdb348cbb369d8d226f6cd23650a0d5863d482628a772ded9a45ebe9b76fb314360837af7a9b285a9ca1a4471237b67a9b389bdb58734dedac7af228f6dbc6c2412fcf7f9ee55c79f9dfe6448c9aff25472eb4affd6bdff8f1d9ba47b66917af7a57a97e64ae3c748d22f5ef4afcec38f1d23d7bd4bf3b369cbad2bfeecde)) (branch 78 (branch 77 0xd9e95ea5f992c766f4afcc1396ecded9f9f1396b37664c0dd9bdb3f32632c6f85f9cd3971e3b3748f5ef5366f06ab10a4a3c74966d376648dd9e672dd9ba43266ecd26e905d5b5cc6691d672e3c748f6cf4afcecdf99c7961d695ff2b7963722f5ef4afcf69c796538502e9dd0e3cb389027b67e66f5e09cba4fbfeecdd23db348bd7bd4ef3e272ded9a45ea4c7d7f65daadba8da72e93effbb37af7a93766e92bff44d37674e546671e3b3748f6cf5ef4b66eb78b4db2edb48a478f5ef4b66ba719767afafdd06ecded9f9bf3b252e88c040a96cbeb8f2fad8e5f5a2cbe90b97d6d32fa79cbf6040f09105ec879b96c3d0f4ef0ce2881bdbd3da4441cf8311f378efdf870e27bcc401cc40642e82684cc11fb9a4da216bbdcdf9eb2711440e36798a74093ba96df1cfee0311ed7fca78e98801cde7cf6f19b176300f884fb98fa35ea0a88c077c71c79ab07bf1e7bf88f0f38c9bb0be2c7a937c0a6eb37cce831c2591d307d4f362a6fefd5a97cf5509cba0c7098b1258b23ae0fab97d3ab57bf5caf9951d06384b23af1fa38fd35cfbe70957a0f8ebb7e549edb1c96246293a7278e13dbeec9e384f6e5613dbbeb2a9cf77a937672a8799c4a39ba005408b49e5539550883b11562d55faac868588f1add9e865642202351c2bea8de2cc4404746851e11e3a4f230437d37c1d0c8ed7772602a5478676f1c111046a4ee9623 0x16a918202710beefb061e5da95575dd3b22bc67771ce70cac37b0e9f4155221db1a1554fa70d9c2c186f9f7742f4897d3858e1e0c3cb95b389cdd0028c45a4f2a8caa4441d88aa16aabd55e342c478d6efb432af110159470afaa358be11011b1a1474478e8f49c10ddee8646e98f2602a1474659e2f44415948c649f0c1938201e10e7bec18655b055554c6764558c63c4ae70f761edc36ad055408598d0aa986fa1e0c3cb63d0bd2261e9c37b0cabeed9aa8cf75467a0aa91a1554fbba17a44b6372b64d3dd519e82aa4685553eee85e912d8dcad8b3df64dcf7ef0aa0f754f0aa8b9b95d05550d0aab72ba17a44beebe6ce3af1d38c059efb35e7bf79ef6c7becde151f33d5519b63d05540d0aa96c7a17a44beed9c4f3d05540d0aa96c7a17a44beed8b3b39a4c5eb5f349c57d35866fa760547ccf78ea889523e55566fbba0aab1a155ed8df3a17a44b637dd72aefac2a8895399d9a0aaaeaae3b0342abcf1cd8e5742f489d2dcfbaeface27baa655567a0aab1a155ef9d0bd225f75cabbeb0ec389532aab34beed871478f9662aa7cecf33df165b957dd3d79d48f772f5f3e3c57bcd7cf8eaa92aaccec1a1557d57c706963b9156478beb1f2345e912356e76766fe655672abe2e678beb1df682abfab28ec0d0a0478b3b1df685e913a5b9c8d855e9b0acacd7ccf3d05021a1469c8e85e912fb761e7a0a05d1a8ec0d0) (branch 79 0xa3678edd8e4742f489d2dcef6ce279e82810d0a34e4742f4897dbb0ece3cd7ccece799ef8b2ec975fc97b1e7bd36618859cbb3331760b3e6676713b0ec001733dc6a5c58b9ca37a8ea8f3edbe0e85e912ef5b06c235bf7d250afc0da8e9d9a17a44e96e77af8367138c468e80f28dcbd0bd225ded9acd46f42f48977b6684d3dc6d475dee85e912f8360f351bd0bd225ded999efb03df2cf8ca37e7c65d9e67be3266ef6cdf4e62d97179cb0f7c71e1a4311e78cc6851b8ee451d77a345e912f8364e2f7a4d611b3df98d0a3bd1e8e0d2c7722939e18363e08d17a448d5b9daac9cc74fe2cf7e79d92e9d25eeba719c766477999a5c8a43061e9d930f1c5df2ec3d67bdf4ec9bc62e183bce5d82ce28bb0e2c64b37d4f8b7991e8b2e2a6c9a69b0338a9b093d92e2f10ebb4c8bcc13b059efa9f16be987e761d9aebc248b986762867338afa6e45f06ce26fa6e46cd6764d3defa6f836799b91b1c8917df4fe2d722f836067177be9d9c75ce63c2301f077d3f8b659d98e09c5df4fe2d723603538cc74e512ccf7be9be0d82cdf06c1f99d9f3d17748d8b6189a7b96cb94d0388d42c4018b7fc6e7a58434d3499b74d05635ff0685639ff21737acd0bd225ff1ba3d53d6d9ccec0169ee6957e71c9ad58874562f42f4896e6dd1eaac3c9a1c50cec38b162a6ce261a6c338aff8dcdd898b4139729a29ae85e912dcdba5819e7a 0xa683429ab73d0bd225ba586034ccec336e79349a714ec04eafce3619cd3971bab7fc6e66dccf60504f72d972e2349b31aefce5efcb172eac05558c7fcd0bd225b9b747aa7abb2587bd635637ef0d24b65c5975a918e7a0a69d358ec0d0ac59e1d2c6e7a17a44e96e7aab14d0f7f10fcecab0cf338bc75b7336e6714f1624012699e4d7417d62e5c760685630e56371aab1ba685e913a5b9eaec5353dfcecf33cf36e99a9a827ce5cbb0ec9a799d81827603e67175b7436e8734f26bb4d3166ef462f5838d524ecc58763562cf7a6c0ce2cb9b616322d98d56f38b6733976799c649a09d70c07d92f9ed292397c6562c14bd55819a6c3b0b1694d9cf6bb1acd360669b0b1c9b37d3b0b76eb38a9b368669b359d8ec4ddbb459821f9d9b4ecf3334cb8bad26a6fb4fc58e3bddfb74f397379d921acf78bb0cfc580f8ef36e961f8b0effce5cdb37d4f8b65edcf9eb0c5f19b142c8e7cf33b33071b0c3a6de7acec3b376462f33b399d80d50644114336648eca9c89539a7c77fcd84bccf7f19715dfb746ec6efdbb733304dba1ef77eec6b3dedd1bb558ea0c1f33748efdbb4d3230dd8fcce5c6ea5ba37633f304cdba6755989cc47eb26f6ef48fc25654f8c6efb8eecbf10331a58467066db37b6d05680685699eda1ddbdfe85e912f6cf6ed0b66f38a065f4b08cc67a0ace0d0ad043b77bbd0bd225ed9efec465cfbd2dc62d)))) (branch 88 (branch 84 (branch 82 (branch 81 0x6745c777b6b2887f465cf7efef4b718b59efdef6d671e7bf7c50cc7cacbefe32b3113391341b34d8b02f37b67bf685d0565c6856a9eddedb42f4897b77bb7bf685689b37cb4af6cbf3a248ac3b07e369ccf7c4cae7a0acb8d0acc3db685e912f68f6f64bdb99c5b369eecacacbe7a0acc0d0ace3da3db3dbe85e912f68f6cf776667beccce9f8d356c699766d3dfbd360b3d34964b8a72eac0874b166d9740772b738df0dbe3c13cd3c682507c65a6c27f2e5c5960cbad28c4d36733f1e09b05ed3b0ec3da71be1c77a6c8a19a6c3167bf8e9a4b389d6902ba692c3b0eb4815d349668799efe3b65d00aab0cda72e81a58764be3bf78f5654f8f1de1bb676c2c7efb25e7ccecc5b72cb9eddf64b3df66745c1eda7bddb578667bec8a09d9f25f1c6d83cfccc5cb1278b1e3c1db3da15b893c783da59ccf7892cccf7892cce9b595e111af6967197bf7ed8ee9b77cb97b7d147b80b2a7bf7c4cbe676682b31d6723b0342b4078ddd8f6fa17a44e96e7b67bfb28a16676733b15973dfc77d396aa2fcecc9996637d9ccece67b6cab55f5f0f6927b3ccf7bda3db7acabff3f094bf9f8dcacece7e37b2b2e7bc5d99668ebc2e45ef97cfc56f8f093fd26db7cbe7e1d64dcf8f097b6b445bdfbf9886b8724f4bda01e9259f101b6961183cf4158f1a15978744f5da17a44b757b6b37980db4b08c1e7a0ac78d0acbc3a27aed0bd225 0xbabdb5867becda72e5c5b38c5ab1b0fb68197c690519dc690721bbe583e9b3423d21cb9716c975d5b4680163eb06d0cf48fc158f3972e5d92f3da7bebc333b2287b4ecdf2e5f3f33de24f1e0f5dccf7d92f8e369cb1feb2ed0ef48b3b37cb3f59a6887e196703397be2a6ce672ecda761d87996793671da71be01a6c33b37cb8bc7ccd292d04b0f9fad0b47bd23f0f33defa9eecf3afdf77e67e3c0f8ef7d493f1e07e67e3c33afde2766eb1afebb309cf6c586c73e3b7d2c691ff01d64a9ed59c3dec8d4b72d16749718e82b46342b48d02d05a17a44b41d98ace67be268b768f6e7a0ad20d0ad2b40b41e85e912d04d096781676484d3df1a96ce92e31d0568868568da0742f489682b389e7a0ad10d0ad1b40e85e912d0565119d4298df86fd3c2cdf09b75688f7e7a0ad18d0ad2341685e912d0762cf78df859373d3c37d71eab8eeeb59d9acb47bf7c4d26676682b4bd69a3b0342b4e7841e10b6341b42685e913a5b9a1acc3696906fc34f0b37d71eabbb4bab4c7e3779e82b4e342b50d0da17a44b43d92134f3d0569c6856a1a1b42f489687b28caab8f55f33a2e3bd9443ff99ef33b37f1dbce2c77940e798f8d4208fe93569413dda7972e2c6d678accd5a8686d0bd225a1ecdf2fcec9bc79e38071b599e82b4fd6a23b0342b527843d8d0da17a44e96e688b26d7bae0f6f96aa738e783532ec3f1599f9bf7014e7) (branch 83 0xbe269e68888ef236b3c56558da15a83b342f489d2dcd0f65146d3cf415a8eb531d81a15aa3c222c687d0bd2274b7344d999d8ad41c73c1a9f33b3ccda1dd66df15d8b05700c81ef56a359c6d806bc333c703c58f159ce326ff3f39761c6d83f163ccece672fc588b0d8b369c77961c77967824d26d3b36f8d318bf3909a71b622f8acb389d9a12cfc566fb333b379f8ac1fac1b369c6d8cf8efcec8b5b1ea2866bf33a24aacf3df2c1aa112be7dcb8bbe5ea11e672e5893c783439893c78343d9ccf7892c167bd2734ebc19662b3ccf7891fb9a1c1b1d66df1bc92ba443f995c59bb0f2e29b43d91de55672d5638ae3379c66873d0e63f9ed8a3c1f3e35c42fcba7dc4a3ba4baffecd11871065f7178e6b179cba7cd9bd3d7affb77d3758f812a8c2b93dcfa35e1fee26431a4cdebf415901a15926faf5fa17a44c3fb7b1b31fbe671af19e829f0d0ac837dd0bd225ebecf0486b3df1af19e829f0d0ac837dd0bd225ebece271af19e829c8d0a7cde342f4896fb65119d42acf7ef1bb161d9a58df09b433dce636b1feebf6f567a0a7c342b20de1bee85e9130fedebecc7ee4359c6d667a0a723429f378d0bd225bed8b3df662f68a126b1eb3b03273b9f5218531b58ff79e82b21d64a3b0342b3a787dc6c6c6faf5fa17a44e96e7bcb31eedf5c7aaef0cdfefc37cf41522342a9ddbb42f4897eeb24359e7a0a911a154eedda 0x17a44bf7594655559b7c6d61ad3646d679489ef657ef4a1278b1e2b033de24b31fbda19d7ee11bc58c7ecc3d7bcfc561d7ee2b6ac31feecdd4f2f95c8f09f0b11c45e314ec93491de466b2ba52fca2b4f5b345a900bfce5d3cecd147cba77c4a2f31f1dd2ab34af465e97fe3722efda11f4c00599c6f84b758df26cb874e767338df096eb25a6caf066d3df66d38df097c02cb4bbfb22d586799ef9a6eb1364533d672d32d366d34d81f99bda55662756313a0147b4e81a5964b0f8b7cd817338df0758df38d819c6f83ac6f90be26c9a755905e9b359a6cf337b439be20a94e5ef8bc4039e66246f9e3c3c5678fd9f8f036f9e2b269893c785914fc7eecc3e799891be78f09a624b2cf336f9e2b1df99cdf1a8f1e12479ed9a7e3c3c7ece552d4b0f941734efa7dcbeba5c9f7c50c7f1e326923bce3cebfe7daffc15fa2af52f82dd1d63919408df83fdef1faf7d37c06cd799bf07fbdf67337e161d9872ccf7d71eab67ab97e6fb4dd9d6343b9150b3de32b2ac674df1c80fa57d2ed3df563b17d2f8f0f304eac7627563b16f866df3d0c7f9ffa5ce3ac741db9f8df9ca91ae31f55fe5fc76cd8ee349ba923afec756e8ea23af7475a68eab3c53846296004211285cf9cc7f1e22020967c4c7f110cd47078bc78c7edd708b045edf7c4039c67c1004339d109db713998befde44b6f3da202eb3134f23bc76881c73a30be95)) (branch 86 (branch 85 0x1de199f3f4c38edd4ce34e3d351264df8f4e38ee75fecd939c7dfbf72766a774796fc73b97b91eb81c102774f7278f81cd73bb7b93b24f1ceef8ffc9e7ca71f9b79f1e7393e6a393e424c6679e859479b935d026fb6b3a69ba1b1c5674d613bc3ce631e634db98bd8f93b30c3c48223ba79fe69ca1ab2c3ef963e6858819e75e7e463c70996269e7bc2c563ce7f38eb59b688c12c848ee93c3cd78fb4ad65f5b2c6e3ce7f3eebc7b749e3b283f659219e75e7de4dad4c26d1d1eba2274f0f3d88d1ac3d0db2696c87213ceb0fdb69e630ab0fc62359616283b24d2ab2b8d8eaced3cf4547421e1ea889993621d3cf3d87aa39d84cb4b4f3de1e3cf0f33f9c9b1b26d13374777278ef11a8c6d0b538799379278ef21c842cee1e66e86cd568699d6b02d86b0c63c8b0c63cc6998900d90c79c22e341fbb692e6ebeb6aadbcd8d358d65123759237224449d6ca44b488f126cd83796899c9f02d50c79ad29c27c84d5b7ada7987845af42ca3cb56e340b73845e983b5959d34cdd237866ba0fdd6f456f876fe6d61f80e00c79c22610b838790de99233512227ce9e7b02c3e12785065b418f3ae9dfec872b3e1870c46b2c9138ae10c7919a5c24f5d3bf4547421d11321d3cf3d4fbcf4f80938c252ca39d8709f6129224e1c842c361e47e84889b2f11b519d9850874a084da39d068895068e6610b87879c2475e80ed968699d7 0x10118f2189ced5c58dc0c49d71a4520907715f9f8f36919c9f0b6585181c4f0f235824038ede5a746b0489189907c3cd27b721ac4de2b7431e462703a45f3d0e43996b2bcfbca79ef2bce6d2b3bb914d785bdc79cfe7852870ea53e3b3401a225674cc8999147793314de61de68699d677c3c89266f9bcfd0ef53393e162b0f322235bec68fd0cdf98df9d6b3c2ad378d6161f0f38de02d1fa65e6ac6bf36f237e70a12151682e34d6fcdbcf8f3fed3e947ac9ccb1a31e6937642059587b29f4942214f863cd282cc6b2102cebf36f237e70e95a934158619d91a26b5f02c313b8d2c681619f9b79f1e7fd8fd43f4e3de4e4f8ac80c79a7aa8629066d27c84c9dd3a435525e1b8f1d94ef2d58525e2270679d79f695a8a862771af8401abf36f237e70a2da774cefc3c80e1f9b79f1e7f49fd33fd33749f10d69daaa4c58334b3e66fcdbcf8f3fe9fe9ffea7efbfec9c54e42e50a59a9217ad05b79ff8fe89fa47facfebfee8fb272f2f2c67a9c3942c239082999e4d6bccbfc9bbf3af3e62727cd4ea1263b3cf42ca3cdc9f68161e6e86cc45641ed8589ce34cc5ecc5276634789044774f50d59ef0b2108592d324d3de24b2b4f3da56c6250b3b4f3b748f3651d9e5a59b5b1a68e8f5d113a7ac3d0db26b2c87210c3b24d62b51ae8e843a226644207473b0996a4f1e7be44259375d1ddc8f3788d505acada527473b0e4216) (branch 87 0x566e86cd86869816cb4c8d35cd5f5b417981b5c246341fbb6fd6e15b99b1a6ba246eb246e44a093adac898912224d9b268f9c9f02d856b0e13e426adcd21fcc35e8594796add6816f3093d3076d2b20e66a37a65be5d1d98edfcd1208816070308f844706909da1d23fb4a4ef51e65bec25b0a0cb6faeb4ff643959f0c38623596489e570866b3096d75a7e8a8e843a22643ad4f3d3e02588c25eca39d870b1584bc89687210b1a3f42447d9785b8c2535a449a01d11333a86450c88fbc1db5d0d33ae182189ced5c48dc0c49d7164518907711a52727c036b49e3a4f9085c6c28af11c3a4b76959d9ab8e313c1d24f9e8721c2da672252cbc2dfe1481b760691f229a00d112b3a9a4534894bc99c58769a1a67595124ce47d12d49393e16aa445e7e12224ceb79e15277c6b0b3b8da02d23a65e6acabf3df0a21a474171a6b7e75e7d17d0ff4bbda4e6595a4e590816a2176ad4928442b154a0b31b4840b52fcf76b3c78e1d6351e828e0c768d3bf1e7222e4f18471f9d79f3df427d43f4f3444e4f8ac6d6a2aa51644310f3e426589a7d86aa4cc371e1dab4f2d5851de21bd6c6a18a7c6b21007cfcf7f874c3942936a7d33b05f9d79f35f4b7d4dfde37d9f10ceb4d5526ec19e39f337e75e7c97f5ff4ffd13fd4fdda7142e17a85310a961d4682fef3f47fd29fda7f59f727e73979796516ec16728e73dcce735b729cc9a 0xc204dc4429d61d210276dcb414fa34ee47d09f3f1b721237a9c9f14ec63b4f9084def1187c3d420188d33b05b9091e9e7c462063ecf99bf1b72fbcff4d38a390bb682fee9f7afe9df8e72f2f2cd470e70499ce299e82db94e5e5e5934e8e9b39c533d05b729cbcbcb167461b65e518684ccc4931acf99b749c535d05b749cbcbcb31e3a1359e738a39a0b7e39cbcbcb28b8e47461b79651868070e5ea6ab6e9397979607cf7e1ca843b1672e7048dc9f8ece79ff0ecd672db9599866fc765625625e09351c26729af39c1cdf1e79b749c535d05b766e93979796562cd26b461b9ce29be82dbb4e5e5e59c9bcb629d1cb125931de7ccecbc1204f8e5ce6ec38864e4ac4634db3133737a67a77a89c561f416f4d397979663c7b30e5889589cdea271589d05bd44e5e5e594250bace5e738ac4e82dea272f2f2cdf470f555fcfa2833125e582402b0e5ce66df6835eac4cb5ff4cf51397979661f769cbdedf739c5627417fd33d44e5e5e59422cdbed819d942acdbed06bb0ec561ce5f3dfe738fc6df5d566d397be72f2cac42c4d809cbdf66350fc7ace5ef6fb66619bf1baac1e76562d62de4e723872b121f110c9f3d62b8cd1ac998d9c9f0b21af4337a8b0b240e9979ab2a22cd05c69ac4e3da4e6595840b3a2215a5c6d2102d4682b531a7722202d4bd409c7a96879c9f15a819bc9f210b3b788d50cd40cd6610f0806b1e))) (branch 92 (branch 90 (branch 89 0xb34cec17a87a9fec5a2e7c463462227ccdea04e7f5ff427d1338ac4c3bcd05bd4ff69f43ff58f51397979657794f7598de06589e18ace7158dd05bd4bd64e5e5e59acf39c562b416f5339797967b04b15ef8ae72f2f2ca19c31a72b201e592dd95f7333b393e16973b11a88715a9d5aad05c69ada26732d54205ac110ad861130816cb415b48d3b912616d1ebded1a46727c56c8622e7c842d65e236a3379848c2019d8511a6760bd7bda7d0ef793e233a31273e66f5ff427d1ff4a4e2b210a2f416f69f44fd23fde3d7ce5e5e58ac81efce5d9ef3ccec49cbdef5eba3c5c6bfdaf3a3a8ce8ecf5640fdfaca8ecef199a5cda12715a5d05bda3de3424e5e5e58595dd9ddda5067c46a0b5227bead177df33b271567a76682cf1bcc21244463bec7bc684fa1df7ce5e5e5932ccc7ca4b9ce2b3ba0b7687bc9cbcbcb324a7ef88361677dcd177966f1bcc6f389ef9bbef2c1677967196759d3bb45e5937d85a53e3eb51bc76a78ce70d50ed663599b44b45ce2b1ba0b6876887ac9cbcbcb0b1b2c6e866764e2b51a76682cf087b1a1e72f2f2ce3ae6af5af1afa09799cbe3eece27377efbcb059f1bcb3df13e3afceb3a7d5a8ce7288c7bcb0b53c47b438b4d9ef8e5a83e33e716849a0cbfa26c2d54b1ba13e6f684df7966b2d871684e37967b3bcb3089ac50ce5d876560fc59cf936f2c9a759b25e59c65cddf2fdab6472eb02 0x4f5ed08d0f9fd17671cf58b9b99d9ec1cf087d672da101b3d9b425947439d136619d60f1ebc1bcb3168a39d687a0766fbecbc49fb7af6846915959c671a46cc244337af6841764b3b28e7681bf1973778fac7dbdef9bbe5251da5f5a8f5ac97bf66d0f76d7df1e337df195b710c8ce71e3c37119cc7670dcc67386eb09495bc90ac33fb9a0f1f5bda06bce5cbdf84b6b69669c9ccb7d0816fc442b8184ec205c1696d0570a34ee45085c269469669b69c6a09c9f15c11894189b189c189e9f210b7f788e1e1410807134cec169669b6a39f11c418a19f3369469669cfa7fea29c56de14f682da51a6da73e9dfa83ea36969cbcbcb37ccda9833e236f3e6738ade682fe9669b9cbcbcb00db9e6b9cbcbcb0cda580db9fade66b69b9cbcbcb033f79ce2b79a0b69b9cbcbcb2b279eb19e67ecda51a5b1e31b396f0eb4d07fbb7d41535ce65bf840b802215c1840b85a0ae1c69dc8a20b872da86727c5708627e7c842e05e2389850c201c5d33b05a75a927c46f8628a7cce5fd41f51ce2b830a7f417f4f7d43f4eb504e5e5e592cf5ce65be840b7e2215c0840b83a0ae1469dc8a10b84d41393e2b82313d3e4216fef11c3c282100e2699d82d473e238831433e67f4ffd4538ae0429ed05fd3bf507d46d3f3979796026b9cbcbcb02df1cbe3bf86ff369e9c56ff416d3d397979616ff2e02ec49cb69f1784f508adf9cbdf9d819) (branch 91 0xf1b0ec3369d69e5a439cb356f8e5f15de4cdff3f5c0a00733839b4f3504e2b7fa0b69f69e9cbcbcb3d9f2dfeee0527a20e93fed833e23839b4f739c56ff416d3fbfea069e9cbcbcb2849a7cf86ff7e738ae0682da79a7e72f2f2c2dfcd0381be5fbbcb1672e6d674ed3f64d3b309ea16f267038ef0b827bb85ee570fd7138716b237e671b7fb9f11c7cc5722b204f97265eae50bcda95aa6715c6d05b50b51351b52354b52ce5e5e59ecf7e738ae1682da8672f2f2cab7c419d612fd95372e16fe7377e738ae1e82da85a8a72f2f2ca1309da097ab847ee670f36a29c570f416d4539797964b3ce715c3d05b514e5e5e5984a7139b9ce2b6ba0b6949cbcbcb28a16736c2dacdd7be5fbbcb0b87bd67efccfcf5d674eae267344947517961eff7c38b37df39c6a316b9cc286cd6bbcfa7e5fb03807bfdf1e3093673570bdcbfaa2671309b5b50b51ce5e5e581f396ae1666d42b9cb3e735e141411d5c23e21e736c3cec3b0f7fb1b524deda85699cb32e11fbddc5978524b69f9b585107ea7b3d714c369f0ef2cd67bb8d4a5b92b7967b2e36fded3faf7de5934eb09f7966b2e46f972ef2c9677967b2e4efdf7965628672ec04ecac1f8b3961de592ceb364bcb30963b26fb3b2b2895b7f7bf0a42e2f972b7fb3f3f740d79fbd73681ad6049a81a7da87ccb85854c8a6b2f2c49cb69d6a069f6a15fd4672f8d98520672da75a8 0x5d9473aba26bcb7cd40d3f65037ddc2a0075b5f3ab047ef8d6157dcbe3408fd9b4b50231d96395b79c0fd8baf1bff2b882181f1e3e5c78e639fcb952e9c499e994be1cbc764bd9cccc2e6b4b351b54b554e4f8ae74f9085cfc2a6f11d01896c2b6100e8e99d82d46d4cd613e2388315231593e66d2cd52d55f57ce2b6ed530abb416d52d55f56fd46d2d397979616de57138ebe21cae3f1a43bf1c76eb9ccb505ca95cdb2102e775cfa3ab110ae8174645659081737ae90ae9d1cae74446e7472224d0575235371a75bc916522cc2e99e14785361639e82c685b57239fa179796351b533564e4f8ae2429318ad9f210b9ad5d788e7173f0a6c26e451e1470806f3ae965d41382734cee45981d43c2c56d657978d373e23790f8c62ca7ccba4785348b0915d63537d5ff56ce2b9da7642acd059e14d22a70b2c2cf0adb1a9be87fa8fe9b6ad9cbcbcb30931b02d41eade71dbaeb08db38939b7571e5f1cda6da8da9a715bcd05b51b5334dce5e5e595cec3eeadfedd092a98aaf7e738ade682da6e72f2f2c59cbb35eb3f7bf6e738ade682da6e72f2f2c965bcce715c4d05b51ce5e5e59c4f39c5713416d4739797962b887eeb3a7cec3d7666765e24e5eb6a359d876614742efa0a8071cf8f0e563b357378ece751a37396b6a96ac6ad9cbcbcb3d9f0e56fd9cda3c4ce715ced05b54b56356ce5e5e59c4f39c572b416d5339)) (branch 94 (branch 93 0x79796065ca3e1cdd79ce2b9da76682cf0acc2b6c6ac6ad9cbcbcb3087a08e61e79736c36ac5a65ce58ae69cb9cdbc75d6049a9bcecb3d9edac1e3536fc2c6f2c0e9497247d9d60f1a9af2ca1033dad4d9d958a09edb2b0767c75d9788e71cbd72f5f1e2d0ed4cd58b2e7cae80dd097bf0afe3b5a1ecf67b5a985d942615819f7b5a1c5d9473aba26bc12e6f16876a6b30a3a399a06feb51bc3db2e801eae21cae3ce566e7c7df0e87bfeeab3ed3e19b8ce0864bf5d1126fc2987e375c38e7b4774a574f0a1e5d499d5fa7336af7ba6b49c566dac7416d60d4cd62f753979796166e571f883c79fae873db85370e3cbdb33a2074a7c47561f1e6764e2bada76682cf0afc29b0b0c2c70b5b1abda99ac3eb46b59cbcbcb37e3754826b80d19fbf6b9cbcbcb369e738ae3e82da9a72f2f2c3b3ccfd9fbf735a0b968cfd71fd74294dd452bf6d067c474736a6a534474e2b8fa0b6af9bf583534e5e5e59bc6f36971f774377477e6d5f38ae8682dac1abe72f2f2c1e5d0df9ce2ba3a0b6b09cbcbcb15d13df60fcd5d23df59f17bcecdb98b1f99d9785d5ded62b4ce5948b140de4cd61f197c7875858f97c3afbe8df25e738aec682dad5ad9ade72f2f2cacb72eb1f1c20b8fbde91f67b3df7966d3df7960b2ebf1077efbcb369eff737dde598f1d251059de587679cddeb3f3b3dff36d6049ad6c9b98bacb4f7d6750d6b6616b40 0xeef266d78d6764b9f05fbac7a82eb1caec4e4f83f5d66df5b57febc6fffaec8bf5dafa497bb679f195db10c8ce73e22199ede2200b15dce38496ceee3c63fcf9faef5035c2e8577f9d63f4733c1bf087fb8fd673e6c65412758b15d4ac146cf0d049f3d5e29721f4e7d54bcdaddae9af5afdfc06715bdd05b5cb5e35eb5f3f80b4e4e5e5e585bdd5d8f740e68e0e8eda576b8e3b04010ce745c0de5db169e5ddd010c8ce71e7c47eaf04de3cf358bceb383c2dfd78b8f3c2e6578fdf39cc2f243d9f2ee8f9f388f1de4d7392f8eaf2d608b33c2e71f03b1ae5fc0e715dad3b3416785be3e038f8161798f81e3e0985cd8d6efe02fe04d78fe06fe08d7339797966eed6d3e1ddcdaf2715ddd05b5e4e5e5e58799d938aeee9d9a0b3c2f2c6bc9cbcbcb0ecc2729e1ae3f76560e70a3e67ae827fa72bddbdd7ae827cdf7b4777736bc9c578b416de1af1fc0672f2f2cdce659eceee6d7938af1682daf1fc0672f2f2cc3c24c5d0bb6bb1943127bfdf72cec3b2911956c727bb534ad86df63b9dc7d77681acbdf488ea295bb8e6d7938af1682da21ab5af29111152dfc0672f2f2cde5a9ccec9c573b4ecd059e15b6356ce5e5e598d78fad3a162266435e678d7d8f5f38ac869d9a0b3c6bec7af9cbcbcb0b21650a3783cb9def39c5777416d79397979617777e738af169d9a0b3c7c06c7f019cbcbcb28c84bc56667ef7d9ee951) (branch 95 0x71ee93d956fac2617277acecdf584c1bc1b3578ce5ce7bfa3683f4ad708667c3c95989ccf2e6d1afe0938ad7682da3672f2f2c966374339c56bb416d1b39797963386ba93771cb99e738ade682da6e72f2f2cc234f99eed7523668339c56bb416d1b397979616bb39c56f34ecd059e137634dce5e5e59450935ed5d16ace5ef9736ccb7872e5797de3e0937df1b2983b0fba52fb7b4ef2cac34cb31bd2d83cecd878fdcb9779663c749e41e7efdfbbcb0ef2cc24f0c1167ee6de592fdf1df59730c8f79fb3f33f72cfdd03535d60efcceb02596197ef66fe68939cd9cbcb0ce5e1732fbe3bf0b99a6d3d66f9c7a55a66ce58bf3db1b92f8d63e92f9fed1b64309bbc030c72e727cdff4771f672ef1ad786beb03d8eca558a2b6af04cde610ff5f4e6adfeff6767fe01338d8dad01e5fde1a39a79a9672f2f2c2dffae60dade90d37740e72ec1cd974942db5af0efcb90c2af1d933c32e403cdaafeb57f009c57974ecd059e17d8f8063e09635f3f803f824e5e5e59bf69fbf7ebbf9ce2bc3a0b6be7f009cbcbcb0fde738aefe9d9a0b3c2fac6be9cbcbcb15df3ac963b033b3ccfdfb6bec278f8edf736cac1ce16bb4e5ce6eeffd35ef8f16b5d5bb9c99e1cdafbeb569a9c56ee178d05fde1fc01a6a72f2f2cde6d6b9ce2b77a76682cf09ab1a6a72f2f2c3e34287422c7e144b3972dad78eb9cb033a505c13b076ecf770f0a 0xb6b5a5ae434a2ea336a2fad43a514474e2b87a0bfbc71c763514e5e5e5985050ab27359f14db0ecbcdf2fd8d8ae09f9b5ae7b43979f19b67ba527b7421b5aed1fafcecccdaf5a3ac3b269edb0b5fc387ded1fd9cdefdb502d3db514e599704e5f1a5abff2f88f1698ce4dde2da8dad5e966efaccaeb02c0eee1fb978517d676170e5d6d4b7c47cbefdfb16d46d6b2e6d6100397efcd277966ee66d36a3bcb033bcb0e69b51bd2fbbcb013f7796799b51fbd67efdde59589851733972ba9e6f4bef0b33bcb378677966dac5d74a7437a5fa0af2cac5fa085ed9b589b39072fdefb032ea6fb0ec49b4defa21eb0a7da72e5f14c6726ef077cbc2aef2cde19b51de595adbd127c47b51de59c47d628748f4ac53b079cb96d2872ec2c74b694df661495990834b3fb6b375d5b03f2daef6a36b5a4a6ef7966edad629fb3bcb30a22de7b6a33bcb06f0b90760de0b397c5a2dfc0bcef2c9663741fc0ab1e8bcb399d83b98764d3ac7a2f2cc2aeb2e391cb1b77ac7a2f2c9a6d1758f45e59596d65b37cc9c7bdfee5d63d558f6611e5b0ddccdbe7c78827ef8f9fb1b4fcae0524c0e21919cf32ea59ac7e127c76eb070b9e3476de74b2857df373cfceb307c2ae3f1ed5a8dad5e95a83ccb994b3e12471532f61e13f1a174f6e3be8ef2cb2f2c4599cb9ca503ff4b57fe3f1a4ded5a8dad5e95aad7f557d4a71f8f6ad6af4b2fb3b308))))) (branch 112 (branch 104 (branch 100 (branch 98 (branch 97 0xfe66d6af4adc573964b36937b56b57a55d942866d26d6a2eca10b8cd26d6bdd86dc6ad012da72e72940ffc7e349bd2b597747ff661223cfe47e349bd2aecc24e84167f23f1a4de96ca2e631fc8fc6937a5eeca1424b4ac4a117420272e723f1a4ded6cc2d7168a1163f5d1731b5826d27420f397391f8d26f6abfa6acc29285012d2750ded6ca1059f71f8d26f6b61aecc5a2846a30ce5ce47e349bdab51b5aaec96637405d8b3b0f99f71f8d46d6abb285a52d142ae8404da4ded5ad5e96cc30484349bd2d9428d930f79fb126fce321b43b77db8f1b508b5c731cf8e639f8da8866a4a0fbdb85a83b7df3f7bf79fbdfe4c87f1c24d7ef7cb9618bc5a378bd7af3e32c1e71cc742b06084a0efdf2f88ff6248c9be5f18ce61278bb1a4dd31e3b3c101c3f3dbacf33b34142c6bb0685e9c6fcf42f2f2c9ab39b65e4d0859ccc2e9999e34963d2682b0a35d8342f4e37a4d0bcbcb28d2759e7a0ac28d760d0bd38de9342f2f2ca2488e6de592fd8185395a8f6bd38da1f42f2f2ca3453b0df9bd25e59401360b0ce561737a4d05614685bd2685e5e5943359e7a0ac28d0b7a4d0bcbcb0ec0d6736cd7447c6cc29d067f5a807433d056c86bb0685e9c6d0ed23a1797961d8ad46d3f72de92cd5b2397605bb396fcecc2441397661352e98218f6764be7b768748f8cefe0748fbaddfcd5b282dc995eb559c273b3de7b4ecbc84ac 0xcaa6c16e8cac10c16ed05bc9de59b45f9f3974c17761778001beb24f3a9ef8c3d97d5a7f168a7e56074f9de5940129854216b39709b6cd779b6b5f0db09019ba992692987e30769e50f3b0bf5e7a0a871aec1a17a71c33cd8742f2f2ca2959bf5d819d9f166fd79d83cec84810ef4d221e448c9e6b3f29c9fb1a46cd67e5393f63f5d81d23fc71e767f2f2bde7ca04e3f1e3298826156733dd7ccacd0e50bac116472b22c9f9e85dcb73cfc7a1797967bf1a8932463e272aa37e57cd8f42ee5b9ed0bcbcb1275c707c63fd546761ef6c62d3bd76562faa8d67bafaa7a0672bed0bb96e7b42f2f2c9a57d90bd0bb96fcf42f2f2ca9555551d92776554eba9e8ced752bcdeb31f955685dcbd38dcae85e5e59c79d236489676733df5849bcb30c7ccf8d986302ab99fbacd0eb03daaf96e7b42f2f2cf7e3532649dbe26bd0bcbcb167bec3f6bb03df4e22ddfccf2bed0bb96e7b42f2f2ce2795f685dcb73da17979624eb8c1b4c1d56acb0ef59a1e2af55c19cbcafb42ee5b9ed0bcbcb359e57da1772dcf685e5e5942c602af8f7ebb333b126e7ab8c8989ea164bd0d67becf9ccf7d98b2efa608b795f66759a1cb72b305d6058f1e7652550dcade59fc3acd0e68bb350bccdd566f3bcb059baaca9b770b2207341b2aa416764bf79fb38ce363b35541d819c672cc31f14f7caa167bf8cb7539573d66f3e2eab0ec3c4f1ef72b6) (branch 99 0x7f3e6b3df611a736c9ab37e766f3b1672f8b9eb37867c6c8c033b085cbdfc47d9ed67becf8764036d278c67ddfc317aa1da749fd1f7eb9472bc788e864704404ca3857d5351101371a14e0478ee4770e538a77c45bb68698a6e31c74c11022baf10cb0ec22007035835d803a6efa669d993894fa9f71185d2171d0bb970f8e1766f2ddf42f2f2c9008e1efdf932d0bb96dc742f2f2cd67bf265a1772db8e85e5e587600c8f7f26ab6e9a179796730f1e38c03b14d4f7cb6e3673ceb22dc3a47f8f186461945bb6bc613900f59af4e3d0bcbcb0ecdb4e2139006300ec00e2ce5d81eda7409d78f1158748ff1e30cd87359d27f47f4cbd35c9bb71d0bb96dd1bb685e5e595b44e693df5c72752cecc991cb06c26bcf9de584df9de582cef2ce6b3a4fe8feeb024dc6c271583cb30e340eef25cdac7ab9c99afd9efc99685dcb6e3a1797965630ebba9aaa4f7d7195fdcdbcb2a6f51cf33df60b3b359fb9b6576fa8f6441f76cccdf76cacad2bc054ed3f3a4fe8fae61ac312df6f42f2f2cc767b3d6bd0bcbcb3c134d7a17979648733dfed7a1797964b35e85e5e59460093ae3f0288c539b61cdf7cd7a71e859b7d87cd46b34e3b620516cb0f9a702c3e7cc3f745b2f07b4eda54a4853144d91acec43237dbae306e3b7181e8d067b9d53cc0ee4eb42ee5b79d0bcbcb37d7329ab2abb26d5be71561d73cfaa98cf3cf3b0e6879d 0x9ee9492ff45c1eccecda734376f0d7a0bd38f42c90c76f65366749fd1e5cdde0efb296c9bcfdfbaec0ade5932acebb327bcb359fbaec0ade598e6b437d9a91712fceb1893dfae936ce62ce93fa3877964b3ac7a2f2ce759245cf7cdc76499aaacf9beede581e67bdf76ca74976d62cef2cd78f1e39ccfdd999fb8ce3edd9eaaf99de5819d9ae9371f12f9824d4ddbce6f983b7d89cf33e7a16799f387b1f75dbcd7e7b7dedb2f2cd8e92749fd1f9d3a497beeb74ae306fb5f30c31b2728b691c987406a833dae867c900cdf8dba0b5e863b764601d809bf1af4e3d0b2303d083dfcdf8ec3b25fb8ce739b862acc9f7efacd97ded9b56f88be3ce339ef68300d3dab1b10ea13971aa094fb8c779cf2c11e1f6c6fba1772f4e37a1d0bcbcb02c11cbcb0a76685dcbd38de9342f2f2cdb4888cecce5d8ef640338ce6bbcb0b0b64618b3b37d3045a3b0f99f1dbeb112f5e34f66f3f7eef2cd67796733df7966f3bcb2af59b6bb19fc167b43b259d9c6bb0598bdccb11c756265f10d366ec51de595971cb69642f2cfe3bd0b2b99eddf66d3bcb3f87655f6a3be5efa608b47579ed38dbddf48f16d180bd31f9f76598bd77b201ace31c69636f77f3b379d30755b31b4da767cab3d44f3b39efa608b63b03ac9272c4e78bde2efab8c1bed7b46ef68b4b2b2c4e4be3662fb99d81989cf17bc7dd92cf8d9ccc4e59433e48026d897a7)) (branch 102 (branch 101 0x1e8594e3a8c604064d478c67d22fc7a8e7b3dd96e72b5182378f76a72d6343b44685dcb7b568bd0bcbcb28b659f38d5be596d0bb96f6ba17979660f33a2e3dd94441ab2c71b7b2eaf737d38ec97988ebdbcf33e3c77bdaf138e76dafb36f3acc34f765ab6b8065963e36685dcbd38ded742f2f2cf596e7e14d2624eb8e2165f3f0afe7e16126499ed671bc7becce6d64e51d8bd5a859ef8dbd139ce6838f1d9ef3e6760da8a5e7cf69ef8dbdb2a6b331e7be36f44e5e58ef78d5a9999c6def3db64dabada47c915e7a20b3dfbc1b0f7d83cf7de59c4ecbcf0520f000567bc4e583cc4e5e5999d97959b9f3f0b1933d273b17264cd22ce36f79d012b369d87671f5a959efb2b300f677966d3b2b996bd5567c7b07c76e6b43af4e3d0b3da4f7b9b5c60de6760f3b3e4daecb89009cd5e85892212e374be3b75c60d596b2cda762b5c7673f0b4f17b26d64b578edcd3f1db6835e9c7a1671a447f8a4e7e3b764600ecb73d5a4f3de2082db3e6bdbac6fb34cd9a3e3be5eff70352d6b8c67fd6ea6c4fc7ea8433db2ab3046f1ee01372d7ba9faf42ee5b47685e5e59cce5c6f1e559a1772dd5a1797967824b927beb8e2169c6e85edf0adf0482ab0e378f9e7667afcf33df6713b0dd4bd38f42ca2d0cab0f201a1772f4e37ebd0bcbcb2aeb76f85e2001d7183799d85afddb2395b4a434ebe8524f00a48e01969f42ee5e9c6d0da 0x1797964b0cf7c6aff7e5a7a5feb3a1772da1b42f2f2ce671abfcb4fa1772da1b42f2f2cf0481d5c0eb3046b8ac33971b7b1ae36611dcce5c6ded925db7c7c0479d9791ae3969ce5c6ad637b7be58facca45e99e6760672e37b757b87c6b8de5957a926576207cce37b74e26ef71ae3796563368bacb83db35e7624e35c708eabd6499b433977961de59261d9ae928c8d7146bccfb139e1c4c7c64ae306afd87b7c121af9d16d5ec4aeb0f6f8540672c4e6babd1bd9ccb652c4e4bf757a37b24baaf5298a254e5c6ad6c3139e1c6c3b15b4f3e63f6cbac2a8f9a9cd357bb08bc21a37b7e72f38eee5615606d5e9718cfb93957dd6c4054acfce36f44e78440f8c961c6ded9acf8c6ded9c6af7a80ef1a2167beb8caf1b7b60748f8ce58ff0f18bdf0784455eb2f2426556d5c6f6f8de49d81efacc9fcf8ef8ebb67bfdcb848011a8318e79dbde99a1b2a63de311033b71b7ad29e60c888b3d9ef694b033b0ec8dbdda671b7b678cf1d9afc29e4c93205f347e319f616c6dd1df343beebb7fa8738cdebedb446fcf400a8ceca2d3043dfe18ec3b25fbdfc799af7c672b3653de1cf9cf6d3077d688f3ee0543ef6379766f968e6c3b2a5557371db8c78ebfc731a0d7ccc137d9ac1df18e5788e634a1e1c7583bf1c718f6eb24191838c9092e927b8cd8e7634b1cbd696398d04738da0f699bcc337c79e60efd3244446288ac80a6) (branch 103 0x31bdac9dc191c644471dfa1798ecd63d78e38c7b7592683798bd8ea79f6e31cae7be3a60e991d22065ee7af7e86991d2223a71618f8c72bfbedcde3be5c63c75ff7c7568d3058736398d04731a597067cf38c79ac918f6564e79cdd60866183c7ce31e6b20fdfa11d4f46395e639c6d00f0d6ef4462ae2579594ab39c1f595730e6a79d643573f73733092a47fb071688733c92cd871337d33fffe78e6298546839e3fe1c26f11f883bc42014ef8f8ce8c2e47293bf6306e5e1ca727c9e006a33bebbfc49e2110e49d61ca772a8879a83f79d77f615df06e586c3c658719df5dfde4310e188d65970ad3e34dae8e86188621c842d461ca7721fa17165e235f843074f309b473b0c431084eb0e53b96bd01db0d0d3348ed5b68dc0c49d6ee44a8907beff1ded1f393e4f0ad80c72a72ee067fe18870b6d36e2cbc46f067ff08f8621c842df61341ccdde8699d700493382fbfc77b4d4e4f85bbc77cfdfadfff4337de37df5a5f1ac2c363be7efc27c17ffd32f35701b90db942f3a0b8d35b72f0e5f4734fce4f0a7431ca9cbb8a78b2788409cb721b72850f0a77434848c506911a06fbdb97872f1dff437d36de2727c9e10e4677d77f6831413c4201a76e436e50a55a834cd2017dedcbc3978effe9be8ffe95a1a7c9e32c33ef6e5e1cbc77fdd3e9afbcfde272e2e2f2c66cb3380ce5f38625879cf901ad0390e87d93adb937 0x49c9e14e6788409d68691d8980db909c6e8de6727c9e10ea7884030fa6690089c7a69f278cdb909c6e9f78fbcce5c5c5e58371c999eb9c9e14d610273a1a47626036f1393e4f08733c4200eb4cd2016f33e4f19fdd3ef1397171796545aa6a79dc5c5999d44ac586dd2e2f2c3b8bc09a9cf02e8c5eb317e4e6a34a1a898eb0e598b1759e461e336f0de672e2e2f2ca825ea7473c4de587cde9a72e2e2f2c59cf136a2276cdf99cf1367cb37f33bcb059cf136c2c3f3f39e3569f39c1a8b1273c4dace9da1ae0e6d950a5a79b59d3dc598d350a061ce0cd8336713cea346a8204dc397de03cf3f75989dc5e584ce5cc73091b13431399ce5c5c5e595047c3a504756a0c39f33a888db8b8b37f330f5dc5950996bcec9a7510b9623607cea3a79e1a1ee2f0b6d652465a4b6551d3b43de59843d0ab3a88b068eb83a28f3397073a8e9ee2f0cb5136e0e6d474f71847d0b96bce0cf905e991b0acc2f5d413f08f4eba30bb0e7c7a6e7aef2cac1f9cb83343b3cce0bd35474e6ad81f3a80954049ba3d334779d460f65c59cf3fe1d90689abc23aa077583ba07799cba81e379a8d82cf67519d379b209d4674de6ca8a28a09d3747a668fb8bcb0b613e3747a668eb8bc1cd4e56eff1519c41067881bca073eb7d2e58384ed0fb72df6bac7e9a6f5d0fd41f7aeb1fac26c369a130d36d3b393e4f08df4f10807034cd20169a130d36d))) (branch 108 (branch 106 (branch 105 0x3f3e4f19b4d34dfd3b3971717965258a78ef1b366dcf96ec2df021b4d34ece4f93c237d0807034cd20169f9f278cda6be9d9cb8b8bcb25987393e4f08ddc201bed334805a767c9e33fa6a72e2e2f2c0376751bd7383ee83cdc5e58adf1f39f33b8b8b37cb3b32e01d8939e1a76e2f309da1166d3f7145c723b8bc56f8e5837165676e5c0a8958b1272eb33669a69db8bca3cdc276a3b3a3b3369fb8369ab8bc0b7673c40df50399f357005e7b3832f98d666d3ed413971717965412e09eae04f949f887ac2267397171796509ab807b67cce72e2e2f2ca8a0b833c65c2d635161b50dc580708e5c19e35ed9e367125f3a8fbab0819c1b8bcb2097176cf19ce5c5c5e595847825c697b678dbb65d610339cb8b8bcb284c26a823ab8e7e73e67717166f1b82e4079dc599724ec4728e5cf0d4d717872e0d985350ab36a8b8a28f339706a3a7b8bc2e3cb83854d0aae49eb8340e6a024d439fd4771716413db5127d503c6a1b8b2a12097125eb6a1db6509503bac1d972aa360b11cb39e2b01cd34d42d517179b57bff1cd7f8c2a03369ab8b399dc59473b50b5037a06eb3ac1c34fb54dc7b3accd9a7f5d171ca8a3cce5c1ac0534d350dc5e1c661a68da870aa04e5d60d1a6ae0e09cba399a06733765c095c29c0f9eee5069a32ce5ccf61d67319fbf61ece6cb9e129e5cefa6e9d1f00e5ece84ba837541783ac7f85a7b05aada 0xb1ab67c9e336a16a96ab6af9cb8b8bcb0b85cb955ff7c7e52a77b098354d2a626a727c9e0b99700737ae7098139a669009e15b7178d593e4f199e3ff67d5739717179661d06c0181f3cf9733e9d9f33e7719d6627717965411ebf9b2c1a52fbf4224e0d474f717877962cee0e58dd9de64b4b7dcfdfb382693079a6c2e36ff618b0ef2c39637668e69f397df3a80756039ffee2f0b9dbfdd60e1ffef2c81d02e8d60e2f2ca12a06e7bf0a9a81c5c172b9748ef0ea014ffeff978174ce5ce0f9b51b7f3dfb4c7f2ea4bdf2fd756320847399d648aebcaec7bac7e85c1a1feac7fb576be9b163b798ef1733bdef0e99c1168efcb1784de6d66d68d72d7b397171796175207565f3f72f98860840f9751b7caed559be424ccf0b4c2e6c6b46b99cb8b8bcb37756a16aa6b86e06f35561f3df03b43e6e5dea313cdae5af672e2e2f2c9679ce5c5c5e5951456076b2d59fb8336174b32ed1a7df39b3e59503fae1d94ef2c16736ca8a15247be3312f9f9cf19f3b20977b5cf1aec1e76560ec79cb9e33b2a171df4a74f339785cd03b39e2c498bef98b9b0f7be1b82e46f8cc1d60e2ca81bed3ac1c5c592cbb55838b292298e1a06e0491cb9cf7f5c4e547cb2b65f494663dc64108e75a8db4e062681ceb1f51359dd12f351de4cd9cba824edfada713b7381d7a3f4a1fcb89b9cbf743f171874a03df4dd2c9e4ce5d1a740de6ceccb) (branch 107 0xac7d2e2f2c3f5e083dce547cb2e0786a3e1fc1cbf6bbc95e283ee8cde578eacdf212799e6d7efe033971717966ef05428fa52263be845714f3b333b11e53f6d49718526d5d1731aa07b8596ce2985e60bcf412e57a3e9cc2fe91de2d7c17a8af837515f07ea3e8ecdfc16be0b11d3971717964b2de85e68307e8ece72e2e2f2ca146e32f397a1a6e0c1fa3ac965bc7f01fa3ab4a31bcb3cce95f997997403a8f6be8e7f063a88aca43e55590f4370378362b507e7e751b507f55cf99fba81a5c5c59503b834a3f7e842e26db333f7679fb2e65460f651950f3da1ebb8b2a171de3794a04cb826f5164d383510b9623127eea01d3c343dc5e56d365834b0f7e84cb2a766d3a81c343de592e9732ec3714864c21e81b9d40e1a82e3cb4e70738340e7de67500ab8bc2e0cba7803e17e1ed973e540d0e69d40d2e31a8a0679392c4cb4cce89fbe7bfd76b98864d06b3ba6b27c333c0997ec3a5f07a964ee6aefefa8caf0b00678ac0b617e785cc9c36585d19696b295da0e7c9bee9d1f249c8b7acc2e5d59be57966fa85d65d86b2bcb2b12a363d9e234eff7ebcf2df0c1c7c1a0ff4d7964b3af829f5f0ff4d796066f86f2c9e2b14bcdbe08fb126d24d7ffd3510f58f82ccc39cad9d21a3db769ebf9e6d24ba8a43751ffe5e59e969ef7c3b79de59ce9372ec5a7a8ceef2cf33e68d99cbf6d70d7f51ef4b2de35cde59069e6e3f 0xf33a88b0b0ce58dd9de0de1fa74735d418ba8cc9bcd87e66f86a014a747065c6639c252462263e1a69ac9f0b7838cc48b2b8b2e2cdf50a3e97a98efa10138361d9ace08365621d879f9dc59878da7063e1f0b7883444b0371650b58b50b9d4256216c9f0dc59e66d6cd7d4a419dc510f5848827703ce5c18f869a6f1716611d34fe5958958b50b34e5b54bd3585afb2a3251b81bc1b0b64eaa8792c4714e3e23f1ba34d3593e16f371785ca8f869a7c2de6f2cc3ced38f87c2de6e2ca16a14baf1f0dd2c38f8b837c37071f11f8dd1a69acae2f2c9a71f11f8dd1a69f0b79bcb30a8a850ce3e23f1ba3595c5e59eb925d97c3796339d26e5d96766d2de47c359594b6a0daca851b81b81b1671f0d2cea691b8338f869669138f875348d16f9561cb9ca787fe964ffc7c3ef6e8d34d64f85bc5c5e16ca3e1f7b593e16f1718526d337f0269a7c2de2e285ac52db9cb9c69a6f077071f0fbdacae2f269cb9c8f87dedd1ac9f0b78bcf66d64f84f0aaa16b173a47a1d085b036b204e9e3ae8f87ded34d64de2e3d72ce5b4d5c50a7b4bb498f86f142977a58de95f7d25a82c34b1bb369a6f171428de0d98938ba24c3efc4336594d3acd1f959f23e0e99a4675916cfbdc9d0b8b8bcb00b33acd1ae2f2c3c8f9d668f487989a541a43d2fac2d473bcb0ce969ed3ef72648aa6b264d66759e2e97d606779618399d86759e2ba68135)) (branch 110 (branch 109 0xb4eb347df9599dc5607b3ac7d2e2f2c92399e77179654600b3d761c662e2f2c3acf175e77958b56567f0ee2cf33e7a65402ae36957540d369dc6c3f99d668fbf9c3090748d2faca4626f3f75015bcb359de5954b7d98f9862ec3a805675bdcaab0227505ece09efe76543033b3ccea0bdb10acf9f9efa30174d726e2cde7eeaad56e2cd6761d9893fcf81acc5e9166f3d22c839c6e7bceb49a8eb59f3d22cde7640c2e67bdc9b2b6eb1867bcb307bec8c3033b171864602ce3317167cd99ef33acd1c4c3a6b93714d880d6959052260ff9241ba6826261d9ba6c7c19595c798348fc6ce30c8845ba621838f867cf9f3cf42e2e2f2cad626f3a8fd33d0b8b8bcb29793d7f83e7796135df57c57cb0da5f685893e6f4b71874a06f268438c209aefdbaec49b74b8a1438279e85c5c5e5943248a8654751052771b5619c6635dc5951d46f3b369d819dc59512edbe94729b44bb46181f99fb8cc5c19e4d47608ea34bf7af7d40581df662e934e19e9961d9e67bf59ef1d863f779649afd63b107eef2cc5d51b18ec6edac624e4d4ff0f9eb175040b0b15cf407ed5efa520b68c06330dd0eefacb073549f8bb76428c076f3c6bdea6e2a171a90e936ce7433e480293dee4dc6352b8344917cdf5f04f4f126302064167b5ea6ca45aefa55ca6d171228a121d2db1fa39d8c08271988ce50c99ac89ad69f63b82d81d3c69f2b6fcb79 0xcb802f98fdb5049cda59a6da7f42e2e2f2cfc7f209d4cf875338fe7a1717179666623b0476582cec2070c16deefacb1274f1a7fbafe18695461696b8a81bed3b313340dc00672f0679cbdf4603b60d1a35c5e594e49bce3319e85c5c5e5950b847eda4e33f0a667074cabecf2e2ca81de5b73b11bc3d21b95c5e6d36e5661ca81bacda5ae289223831b7d71799333a78d3fdf3e619d7c074fd2faca52a1d9e67b6a01465b7831b7d077d180cbf7bf69eda82487b7cdb901bdcea02ba1715764f847d26cfb716236062604e78bbc36731e3da72e2f294e984b6d31317161fe3e1898f0d8d3971e674f1a7f8bbc363996e571794a04c23c79834b9650cfe7cc36456a10819fa673b967a5f3721b72d0b8b8bcb0f3d0b8b8bcb33311d823b2c16761e91600ccc2db88e80b793a6e74b6677958fa5c5e595146267f1f167716799dc65b73f5bc9d37ef9829dfa4697d67f0598761d4028f96f07889e4444e9b696b8b3ccdccb72696b80697b377fc90880dffd8ee018539ea318424ea0c57178b3b83bc0567bf3b8b079efb1ddf88c3230807ccfc3607715659768c232ae8ad3aee0ce588935a5f583cf4beb1dde67e2e0c79f8ba2336a5394d29ce9a73f3ef2c38aee33f757c5f8ad58c48672fdc672e2f3f1fc8c20ee124d1ffef2cdf5b494c8c237d23e23c984591632e35e39e84661ccbb2de4406d65886392d1611fccfdc6a2) (branch 111 0xfc22f99c6a2f4beb09cc6a2e5f38dbaf2cde71a8bf08b8d6cbcb2a16a3633bcb0e3517e1179654b611a8bf08b17a5f59514799c6a2fc22e4cceb55a8c1ccfdf3d2facadba1e36950c0b2a93139e2ef08b1e2e6dc5e1663c5de1172e6d83cc4e78bb9de58b39a62736d8db2a187e2ed77104fc5d7179678f257af009235a4c7dc5e0f3e77962cc7dc73a8c02ad4c4d39ea24025c6f0e84d0cc4c786cf08b726f221f7c38863a6b45e52404d1d4c8a4e3516e666d4cbe536a67114d98992452e356bbfdc6a2dccd366c166df1f07933ccf7cc4f5fc655d19c7fc25b0961b99a80501b759cbc0261ccf845e7719dc59bce330e66e2ca995c708f3f08be7662e9a767e15bb3cc4c399f08bb8b2a28c709f845d9f8f92449920b8c23cb7809d4ce8c263c22fc4cdc413a99f10c4c3e1b8dbe15fe093240c4c78997c37066261f0ff329289bd7a8c43b9e85a2dccba6a4c4c09c68b733e24e97c6262c1e62604e345d8ee0e970ca45c677e3f104da2f4be33733e267c4983126b10ee7a57326e66cf11ae257b5bbb9e9eb12a3638ad60eef0e4e67cc99b99f13315fc0710f58e676a4c4c09cf83cc4c5915e99dced537c248fc4cde49849e5608e0e911d272686e64317e750fbd4664f436160846d16d16e4c6622619bce218e95ea5a2da5890b8130e65f0f8e188e9a9310c6e8d16f68f862357531ef5a2dfada6df0ba5118ace400e 0x5219f0c3d0d32f2c9a1d727d0f58b461c7c3c8fa30b4c3cc38bae613a5622bf21b8f88fe608fd6706a0bfdd63f41a64d3c94b3153a5f14b393e4fc96241d32f35629d28dd2e869ceb74be295ea672789f90b15a1a469c86e95e9fc69fc52bd4ce4f93c4fc8085fe74cd2017a7f1a7fea1d2cf93c5f3717963879c109ca55060ccc44e4f93f2589074cbcd58ad0d39d6f53393c4fc858ad0d234e437f97a99c9f2789f90314f4fa66900bfcff50f533e4f17cdc5e59516d65b3151cac44e4ac4c105e9dea27c9e2f9b8bcb28a1272e5dc5e1dc1ce6f125e5824d58839c97244da0ef7cdc5e598fcd0ab3125c59ecc4979657312779e67bc4971609158939ca8d0ef9b8b259ce5468771796067397961d876572b99ce547d77cd8761d971788c51d739b56686f4f7cdc5e1d66877966351368871a14c47cbe6e3cb1a751994e3fcbd3dc5e63533609ce508f4e751d3bfcd0b64e4cca96783ac2a57254f5b38b3e418a2738f0dbd610628b97146b016926969f278be6e2f2cadc14e0664f86ce924630e727c9e27e40d9e99a402d253e4f17cdc5e5816ccf8df3717961d863ec1e5b7960cf9077d61522833e4f17cdc5e588de16fab9cdb7dc5e1dc79700ea332a32a9cdf79479784dd1d7d93996f0c7fb9f9a80b265df36413973f35040977179653c6dbe663fddc59709273177dc5e1d87705c19f208fdf402af9bcb208f9758f)))) (branch 120 (branch 116 (branch 114 (branch 113 0x96f97401878713843e82d6f8dc1fbeb0a9ab8872e932eac1a82fcf1062f1131c3755041adf41c45823503f14b04f099be6e2f2cadd14e098fe337d833e4f17cdc5e594816b813e3c6e2f2cacdce866368364ccd9cf1065f18b077df37179640cf9eed1520636e568a9030677cdc5e5914fdd663939bf7df37179656518df511d3e67465539bcec9ccb3e72e78a80b1df361de5904b453c54102e2f2cabe1ff12afa8204dbe6e2f2ca84ac41675040bcb0ecae68be7cce5d4102a3a7b82e2cb82765c2ce0cfcd6049efae2c3ac1e5e5904e7e6b078f7d71796542540ef1bea07779e672e0c197580aa0157cdc7b3a06963ce272ccee2b067640cfcbac7ca48e3ef79de4b8b59b9d63e5ef8d021df4a1b9861708e5cf9ac4048fa30bada3ff06781f2c78f8cc7b8bfe67e60f9f9cda813cf82c7d7222c52fd332e6c0dd45c266b0c507b177cdc5e594b329fb39f9a810df371796542e5ba38b6543359d445f5e595177870a31b32e318f1751c20b97367ca80b59503fa7edb78d5f7cf509589512b62cc7cdbcb2a28b85579cba8f0a2c31e71cc70eb9094f15812be6cf67c6b91e5f363ca8883ce09cf1583cbcb3099a84ae477852d03b39e2cbc498ff9065c59f99f9be6e209cb9f9b2a12b6fb6e2fa81bc15f1c296f388bf63e3f9a80ee55e699b29fd2edd58cc4679829ace27dc7f31f01cd4cba823418b50ef0294d52856a1 0xf4be6c3968cc546c750458a9a8f763f98f80d33e5f3717967add1c5e31fcc7c45a888bbe6e2f2cd5c6a40a56f2e618de544adcb8a198f8f8b8bcb30a5827c78c7c71b8bcb0ef2cc266b3631be46e06f059677ce3e2a9741bcb209cb8f8be6e2f2c3b2a10e2876545be671f0f797cde597cf99c19e23f98f8a8055c55b6da71fcd40d0ee2cb2e156e707cea249e9fa2263e23f1a85df5f37161c7e5c5e586d437cd98be1be46e06c38f88fcbe6e2cbc4674fbae4a671fcc7e351b50df371785a28fc6a1be6e2f2cf671f8d437960671fcc7e5e59495b987421b50d86d43662da69c7f37cd914b6d1fcb51b50df366b3b0da846f91b1671f8f757cdc1bdd5f345be59b31ff3f91f11e3da351b50df371785ba8f88f1a86f9b8bcb209c78d46d43716572a0718e3c6a3b0c59c78d46d4365292e61e14b5898de4d3973e47c478d437cd9038a6d46d42714e3c6a1b30a4a16b1527175d6235197163e23c7b46a1b8b06f06cb206565c672480b8dbeb0a7bf8c672a0df192289cf7bcb916561578c5dfec2e4832b9713982707d41cc40e3586f172471d61f11e206ee6eee809c1315853e23c408ce174a955be6ee989c1315853a829d6fa08e5c5cea05f58558ce70cf87bc4c7b0777531631d9ba4fc52f8cf11ca71fe7f13109c25f37964c549396279acd46f9b8f6759a8d98a5f909cbaaf4ef24ecd5883be6e2cc766aeb1cdbe6e) (branch 115 0x2f2cc7649d94797abafe672e8398df6504db8bcc2d694919df24eca3cbe538f50e1e494b269ebc4bc90bd4b893f322d6bc5f7d0bc833d648b692961299aff4c55cb10f7af1d8fe06759a7cbd398707f1be6e2f2cfe66623b2b1dab2a07e2cc4765e597070c43958ed5e5958ed65893acd3e5c6604f30e26bd615be6cad1a7ac21de5819de5904eb34f872b08171796542e34759b18b3acd3e1cbcb209c397cdc5e59516df3e67061ca8055c19d970b3f726418738ef7a8b8b3d9ef872f2c795887becc6a3e5e799d669f0e5f3715a048270e5c598cfe594ff817ac078dc3ce6d2419d863ec91b4714e58169679fcaf2b3cceb3cd872992e63594cbb83b08a2e6d3aec7f21c3b8e578d3eec7f2a7513ba1c83b4dbcceb55957b30ef2cf334d9715a46279096f0ec7f0c9cd9c567bec82760b59d8771cb08d40f1d8fe07e670e46438ee967f30dbe755d95461964392fdc99bea351df1db2120c5e23e4b13e4731d7c3fd46d83f88ba8d46398ebefada0b795c351b879f5a4995e30f96033de359147c303ef9bcb1185d67eea34d13ceec4d46032c7c9631a8be6e3d9ef13cefbe6e013df7124d9324389ef13cc672f91e77cebe2bdf39516c55ef9cc47be2bdf392237d9ef8a3ec0759c5b0ecc3fd6bd9f23adaf220d42e1e3fcf8f1e47033ae7498a2791f2ef9b209d73e3cbbe6cf1ab911f2457ac4d5caff9fc79989e47c777 0xeb7fb6858949fbae74913c89cf1f91f7178be3516c5c46f8ea295a9ecf789cf1f9bcb059d86272e315d209a73ca8269e67c631cafd5ce92263c7e7c575f3786ebaf93f15d8d46b3d3f356233bf9f209d73e3df3e224e64890313037f9e58a77ce1e3fcbf1e55fc4dc411ee68dbf5f36545b5969b8736c3736f9b04c11c712c46fd6261cdb8b24e648e26e2f9b2a058262e32009370f913c89c736f9de371c4197c717d3692ace26e1cdbe759b8f69370279139bf59d8927ef913c89c736f9af5444e3c7f0e4e6a41624dc09e4ad5c3e44c5c5e7238ed9c3cff63fcb7f77dc27156e6f04f2eb9cdbe6e2cc6a64e6433378ebaf9b2b95a16e2a2d59bc75d66352b378eb9cdb2bd5113273156627975d7cdc598d4c8666ebaf9b2e310abdf3378e04c091cdbe77f10789e3b269b813024be6cd67650cfd8d74a4654d8ce7f9ab119dfcb31a931258f53214d32f20cbe113af7eb11d919c8b1db388fc6431cb00f78e3f4af48f50fd6fb3800421375ce6df3718f19b9b6482cdd75f3715f9caa850d262475d8f1c845a28051853736f9a9b6e269b9b7114dcdb8832f8626909d687ee3ba491c77f7df0c5cba546edcb18f74f3fe27f96e6e417ea7eb956bbe3b65464f160fbab19946720c4bdac2ae338c1f39ca564637a0d177e911d6ae3ad4474d0c418cc66234ce51322964892ba4f56f8e965a60c864abd8c72be491077c74b)) (branch 118 (branch 117 0x1e7229e30cdf1d2ae3ad5c75aa932390de73915526aa4d5c58c7d559f11a640bde722be48df1d2cf582b5ef8e95fce4594992588e209a28b18b559f4cdf1d6fb488c7d559c46224af6534db264872c4d1806ba1a70f562eb969e6637f9fabcff503c6349bfe5355152aa298b4c0c8718de6349996f38de79d54f745c6a3e7f3fcc6d558fe466a9c9f27e67ab6666b6affcfcc9921091b00e746f81e796593345a439b464d1a466a033734439f3f7076d6bdffa31bae71b076c9875ba7feb6affc3506baa8fa8c84d3be440f3b3b839c249b09a1d6150c3e621cd185edad63ff2656bdffaa893eb21b6726c66ad0db5aa7fe686bf39b6419b1a6ec5d721fa80fc7e47c47f3ee6fe3fced0e789a09cd8bf3fcfac8ce27ded9ce63427bb8c6be2643dc911fcc7d40c7d59658b37b66c7f37caf1baa8d22b348fd53f33d5ec19ea863310aa48aa8c80e7eb37b6b9f96b0931f547f20d6d4815185fbdb557c30d51f547f2215491506389969b4e628d59df7434f5cb4e16786a3434e7e7e3fc9e1ceb7a13d99e9f9c6f2ad6fe6b1acd0d234e6b7a138f23ea9a128ae0bbd3c56689cffccf93c6ba7d13f3fc08dd5f8ff279ef83cffccf13f3873b8e637aafc7f99f94f7b61e798deabf0bef6cb83476fc0ecdad78a2b54289cf9fcff3fabc9f56bfb0ad57611f9faab919d60ce819d9af434e69f42f1f91e7ea8fa833c6ab1afc6d63 0x23dadf379656a8455af1145a22636c9b8f39b3e7ca1feac7fab97faea066ce7f9adae37160cbdb3c41db3c50ff572ff4d01f555a44f0baa8151f57f3f503e7faaaafc13376fcad5617160c1db1f061edbe687f93dd54ff546f3557812e0ef8f8acd21737dce4f5636b3333e67716540beb0e71c86fe398dfc706fecaa8ee7873c706eabcb04010c10810a8b3bbc482704c546e15b0f3f0e7569fbeeab359e1cf1aac6d71c1be6e2c6e6f54f6af83393c4fc849bbf0e7e383e370279130246e6f82f71a1a469ced0db9bd53d7bdabe0bb4ce4f93c4fcdd52732449921cb3c1b737b57699c9f2789f9baab922d4116822be0d07ba0f78e0bdc4c3a2f7d55e3d2eb7baabc88b46a1ee2c1e6167db9bdacf13943f158fc5f35822ae4455508b1bd769aa9f815a0ad510e87e2f915a3ad790eb1f8c5a666901af806f7c6a223f1beae425500ec6f5da6b7ef24dceb6fbda6a363e35111f553d1715816ae42d4820f5209dc6837c1c6e2eabe6e2f2cc7b63c317b8bb163745f8f5783c478e7549ec987ea67e0c46f212f9bcb0ef9b8b212017af542eed7ea05277046eca3f7d875fa9677165e79ed7ea61dc7e2aa877b396636c7d3e80255e3a8f7065ce056db5fa9c31662370262a351be6e2c3b0ecccc46e2f9b259d842b5df371796799d55a50dd8d2d3717943314ff98b1258a32ad829fa9c4960f48be6f2c49ebeef9b8835eab8) (branch 119 0xff8a7d09756c14fd4f97125892f0bff3f8aa81b795f853199599b1c72aaf163bc5f3717966c937ea7cb24bc575bf3f3fd5f2c84aa63f9aa536267eac54e1e33f756ec4609d669bbeb6bd0d41e74e66e74142e2f2cf75ea5ccecae6ead9d9fc59dc59e670f35c82ae0cee1660fb1a37d77bfe2621c9b7167b3170e5e58e2aa533b0e6898b2f3cceb34d13543971490438a759a6c397160270e59654fe05ea63c7aabc17c0e24a80b3dafd58a98fd9671cde3536413b36bf52cecdafd4e3f7b277c95491264cb3d805fab153878ca42e435466799d679626a872a897318ecae26d9555afdbcca7ddd5199685d5ef64c3f5595b776b60d7eac54e1e579b360b7eac54e1e33fc15fbaf57b6765e790e3d2aacf2e1c8ce464be6e230abdec2efd4c04e3259b0dbf54956d78fda30cb261d959ce31da39c590ce3bc8eee73db82383bb1cc776390eed46d1beb60578e657d11bf611ba847f6f551e630dbecc8bf562a7cb878cfde3c7029884614f66751a48b8621817a39d94894df5ea58a75b5e7618a8fcae2f2cfd55ad9e9827be18b8bcb3194ed0ef51b1fe2e24aa4893338c2ab8cce18d22cfd47606937554693e3ada39dc2cde38b33e71d73beaaad5f34ae4f66eaf1d6d1cec715082cdd5657b29baae2c49babc75ae17ef9d16f80fc75ac92242a83127647493d96cfd4f970f18fade18b2a104dd5eeb7471d2a9bec6f55755 0x98d81d46de37b0b22f8f578eb56c21ea4f24906ea3bcb3d826ead2aae7eebcb290d71c8eb1413fe57f39f3aa8140085989e74d878d86b879b8b37989e6ca474f2989e6cc317e0fc6c2e2c913524482e3088c2a011799ba84f237aab84f3ae6da2d59bcae54ee22f8f578a493990f38c393d861fab153e5c3c7c06c557c2344f65426e1f22604e3bc0debef9f66e04e3bc0ba8b89104dc0981bd878eb73f1eaf17892a91fa48e66e1f3255bc6f9aaa65dc7eaff353065556f94ae66e1f22706f5fecdc09cbcf1cc53703778f19255265c554a6f9bcc703f57cd93cfd58a9f2e1e33f4f7d6743c5f157bc70261ec1de2e2c508f3378e1f2ea13824778baaf937821ecf606e0dc4537024b2b953c5f7eaff3fcb31486e229b81259cfccdc5e1c9549cc99214cc65e799ef8ec476c8ed15564f5d65921ec2e2f043d847408ec8efaac4486c14fd58a9f2e18fd9ec1b11bc123d83bc5c062fdc76348cf9c5df1de030638395bf1c083b5fa9f2c7ecf6125e25cd8ef89a0f83c478bc1bd83bc59b5fa9f2c7ec7be5ae2eca17ea70fd9ec38af9d615711e2af1b0397beb327778b36bf562a678fc3d849ec624778b8b25efacc9e4cf705df49cc9120aafd8a5fab153e58fd8de3d85c08f86f1c3d81bc7d67495cdb45bb16bf562a7cbc67ec3eb3f23983a0d992a4fdc7637d5593d7b665beaa823df5193e08e0e5546e87be6c7793254))) (branch 124 (branch 122 (branch 121 0xaf438e999bf4c8e998332390d149d6079c9b08c72bc46315e41dfa1c7dc6234b18c5798c62bc31d4f77755c5e598f6114831ca63471c1a48e63491c869239534822e088c081c74f5229da83381cb4d037f9fcfd56d6e695a828572238fc8f88fe63daeff518931e480de72ad75f0f0e7165dc5e4b8fcc39928c39cee76d48ed239c9e4b6aeabe6e2f2c7cb866c44613484a1a3babd379c06a0b8b108a7639d399cedabaaf9b8bcb2b9b68b42684df7c58c959a24f1394d6977cdc5e59149fef9e2729ad2edabaaf9b8bcb284a285624ea1a3b6aeabe6ca692aa43b6acbc2c5d3525d7cdc5975018e30e12eadfee9ad1a7e6aad2edabaae2f2ca699873a154d0edabaaf9b8b29a4aa92a1333b2b9b8e48c81efbaaf9b8bca692aa4c39d0877cdc799d352554d78971794d2635f4229a187efceb9cea72f9b8b3d640e72f2ca7a5a6a5da03b3e33979602596b31afa89578a7eef9b30f550b58b9987ee72f9b29a92296739716535736629d9717887674d66d519b5341facd2edabe6e2f0edab0edab30e75cad42d0a74d76951da5f371e5903accca72dabaae2f3d9db5755c50877561eab95a16c9c0b3072e7e45c197504d833c45acd2172cf6fdad327c8faadabe6e2f2ca4514c6e06dae272e7c8faadabaaf9b8bcb285899ba7e33d19dd431277036d4f1ace5cfcf3fec670ec9f23eabe6e2f2ca8b69ab6da59cbe7396d5d5 0x7cd904edabaaf2c8b5b5b8b342534b554abd343baa87672f5db565e1d340e8bae5d3437be6e2cba807e7be33872e930eac6720cf11ed4f16d5d5717965278a637c8db5c4f7fb9e2dabaaf9b8bcb285cce9af9adabaacde7e675cfb5755f34d455d6331b71b15923cee2dabaaf9b8b29a1dd543ba81d9df3624e9a074b8de6eabe6e2f20965a9a1c5d5716508e29a1bd5437c6c681b9cbd77cdc164aaa055340a8f6ae2f159c2ceebfd5ae339b7f91fccf547e5f37160db471f9796167b567cc46ea8d88fcb8bcb3896836efdb7cd942e37a59eae7daa8f686e06f333d70676a3f2f9b29ab4e3f2e2c3b2e2f11a333d1ab6a3da8fe63e276adabe6e2f06da81a4338f6a3f98f8b6af9b285714d29eb176d5914fb8f89dab6ae2f2ca141adaa54250873b5661078dd8df2370362ce3da8f89dabe6e0e3da9dab8338f8a2df2cb1cb9c9f99da8cb51ed47c47e4796d5d5717859c8f6a3e23f23cb6ae2f2cdfc4eeabc3a6971bba689b04e3e23f2dabaae285175b14a535cc3a10e3f2dabab89c7b51e5d564538f6a3cbaacaa9459c7b51f11e594d247c610437c8d966ec94738ad2898ac2454113b38cd519cc6ee36a8dcf3d759bce3c820566eb1c1bbb232d63a31dbc3663db74378f2783c721458f6eccfc2ce9ad2a5d35a5425f36413b088d9c4ef9b30d999d35a54bb29ab4ecbc312d5f37164241add42ed10f547ea3dea167) (branch 123 0x6d5f365559ce676d59783dea9893be6e29acd68cd6ea1c45eb5f2c93d81fb5f1676d5d57cdc599a4eeabe6e2f2aacd68cd5677cdc5124477178016498ca84b5a3551a8dc5e7da3b0ec3b8c7b49ed478601a3b6aeabca3c31c89b9be64f65c1e2767e3f94d036f3ed0e68de9f2c93da4e893c89ff3f8f94d026851c59ebdf2c93b7239f9ff9f96425301f81c69edf0d3e5c33fed5d313f9459b684b42621cbaa09898ba8c3312d098baaacd96475ee1d4edfb0d3e5c33ed9e3a60acdb42798606f8367da8270c5e594ef0ef14db50c0df06f2cc450b5cad46bf79ed66279b0ec391a930ec8ea555463aa9ef30d3e5c31f15fbaad84fe66f1c3e44c09c86a85ade62728571c4df30d56554a2cc4c435594d4bb098fd5fe6c86af5643addefd8f8be662621aa16ac86af03e4c7c9beb07bdebe488bcd6706b8260ae7609324e2cf0fdd7179611d790d579648d49126666f21e2eb1e2604e49c5be6c3b0de5c594d5b516c75d78eba8756b4161a7cb867dcfc767da85a1d38f6b869f2cff43f67d391adfafdcba6b7f07ce4e2c7791d884ae2ac08be32f046315f2316abe2f78ccce398d2c62579dfa3431a8f88c33488c4ace3e4d8e1a93dd2764ab1e7b6318acf1c1be90d73d41c731a3c118b55f23e230ccd23e4231caf1398ea1698b1895f6737c75b1d08c4af13e45c446257d1f26c64398f93b24238d3b51895f228b558885 0x5bf43468664638d346257911fb2065518e349188d32631eaae33918e5799563cf6c706fa433f7a182312be72b4db18c5678e0df48463645718c7aab8c91bac63ad8e869033b06543337c75b1d0d1a18d0c867bed38e0c63d55c6312bc63b230c9cd08c4afa21546111ca9ac118b19a72ad2727c9f99e8045a7a10d50f30e550395547dae4fb75038e8ce16bbe8b09371dfd0a6713c7e47c47b58e8812ffa1393e4f54f4135ce16211541f7eeb303aa9f7a69f7945847e8466233cc6687a451e55a04ffa11fcc7b58e893c9233c9c192c8baaf9b8bcb1e9da31ec983a5cc0b484a2bfee3bfa1579fc63318b2200f9f27a12eaf277ae09deac83bdd57cdc5e595a0b6bfd6d1682569be5c95466aaa1a3535a34f1742e2f2ce243e78ba1755f3717965093f283a74d49757c0cc3742e2f2a8253495521dc1d3525578844754336a6b36ae736a8cdae2f25925bcb0ec3ae7b4b2a14ea876971e4bceaaccaa332accca72eabc8275576159d85d5425352ed8f2572b42d9380934cc3975c9463343dc64ae4a3fa1196a3e847b53e5d57179655794c6e06e872ba39f2eabe6e2f2cadb2d0bc1bd5e4d7467e93fd0b896760dd09e103ce9a075500747d0b8bc2714d0e2caa037a686f550dce9a1c5c1d540aa68157993b343fa68a9bb034f6eac66232d61fa5d5451fd08cc63409ace26b93047b51f54fcdd0be6ca5814c6da88f0f93fa)) (branch 126 (branch 125 0x7ee3ee85c5e59b49fc7b5742e2f2caa0a771c4f7cfcdf3796562e1eea363f33aa00a0f7c7b5714d0ceaa19d970878581ee99dde8fa11ed47f31f13d5717948129fac41cf55e592ead05bab2633b694ec7b5796554b11296279c7b51f179650b541789cf55e59428ba774c5a06e0e3e847c5c7925397393e4fccf54f429edffa7a7fe33423e847d51fcc7c47e5d0baaf9bc1b686e87b38b1f423f98f8ba17cd9b4e7e6f9a696bc1629f38faa3e23f2eaa14e7cbaa9a53bab998f8fe6e85958bc4ee859394d2cf430f637c8de0d965d0c517159845e3f38e2ee86f0cfe0f15be1b40979976ec86eac49b684d012d5c1d8765d081694ed0bb443d550f126147c161dc5e5870f37935f91b2324674fe2a8026a8eb325dff9b2b2a8ffaf9ff9f965d012c0026e651373c507cbd133f45ccdd4da7404b426ad39ba16d59f6a2d3f2d21e1dfccee0ee2ca70eabccdd4da13c898ba15b34f66da13cdd0b369b6aaf54c4c5952d817bf15f5642f83c6ba4a157ef649424893265a3bce283e59f6d2ba8cb519aaf265db7a7e57657b96c0cab926e1f2ea6d09e44c6955b5eeac95fc5736c149be44c5736d46c7e53b99b87cb684c09c826f913979e32a3633712352397dafd0c597e22ba65e3d062839d3e58f8ae8b54a25ba104de5d0b6af2cf03e7c300ef22cc0af518a0c7c5ad2647e0f1cf8a1cfc69fc517c717c3c49549041dc3a174 0x2e2609768c507a37ff68067d9db01d93e3d71d587404624f59ba0faa54bffaaa704bf6a3e24ea893b5ac247fa27c9e29f6bc4fd5ec43aaaa12d546492c9919efaae85f3717963b4ba9c3c64c973741f54a9dff57da8cc49d55649ee3faafaaf9b8bcb2a7edaaada8b6b2da2df329da6b32a8cca3faae87b20151d85d0b2843a6bb0b2e86404df54a1f497757ed49d478bcdf31ed5d0b6af9b2944531ba68dd436d0df56d37d51ed5b57cdc5e5950b58a2ceba9e8b6af2cae6daaada6adbe7cce9a055500547b56d5c55019d3433aa866765c2a68df579d47af505cb23faa3eaba16d5c5836d0dd0e27b67ca03f6d5e5958b429d47b471fd53d5716627c6cbcf21e6e83ea8f6a3f98f8beab6af9b8a4c94c6da1bea826faa3f98f8b6af9b8b285f44abd65fa333abb33aa946fa8e3dabeabe769ba0faa3f9b6ae2cac5e66e85c0de59e3d5898e3f7871c5763ad8e2ee86f0cfe0f19e23c55e3bfca535bb25d11d4cb68e9aec2eadb5390db443d582699aa59cfe3a9d19d4e1e55bc43aa5dd35f9ba9c3c678b7aa63ccde38753ea1317d5f6bfd5c4de3aafaab16a829beafe799ba9f51989891a92354d3bce3a9f11d4f19feb3ba3a905b42312819b69d07d4ec458fc8f2ad621a68435a610c7b51f423faaec5f55d0b6af9b8bcb1d06d3a9f2e1e3354c1b69d07d5762faae85f371796550b69ab6b9b6a2dacb68b5653ada741f) (branch 127 0x55f55d0b6aca69954195619796d653e6da7d4ec47f55f55b57559528531b81ba86da1bb03cdf547f55d571796572b50b58a376059b6a3faafaaf2ca8b6b9b6aab6e15406e83ea7623e85d8ba16d5d57cd837c8dd436d0dd01bb03cdd07d56d5f36572b50b58b42f99ba0fa8f1441b0df547d0b6acbc4531b69f53b11ed5f55b57cdc52a4a636c437406eff9509b69f53b11ed5f55f36542d0bb4db4ec5b5716572b50b42e18b1311b2eac4ef0f984462671371b0c76f1c5dd0de2ef078cf11e39f0d78a0b0dd92da7cb879563b7aa1dbd35dbde09668518e898b0da753e5c3ca910eaa3ca61e387cba9d0bb17d5742eabe6cc334a75c3e6faae85f36496246c91a92a939f123206e1d0beab2f029f76f741b4ea7cb8678617508c43826ea6d3a0fa9f5afad7d5742dabaae2f2c6c8e8369f2e1e316540e83ea7d6beb5b5755c583703750db4376c37d637d6beb58542e83ea7d6beb5b5755c5e59e5446ea6d3ea7d6beb5f55d0b8bca4894c6da1ba037d4376369ba9f55f5ae85c572b58b429baae30c43663d18903094c49c5e31eec3031c55430132e638eb3a0da7cb878cf3370f9742fad7d5743ed7fabf60efad7424b264b391a92a920dd0beb5f360136d8b1d67643a0da7cb86013ad91d7ba0da7cbc63e288c50666f97536ad86fad762faadabaaf9b1f59d87d4da7534e3878542eab61beb5d8b6af9b8b3ca88df2dab (0x61beb5d8beabaae2bf4531ba86da1ba037d43760ed86e2cb2e31d2e38f1c38d4e293145c5330cddd19e18bc6788f16af15786bc58f1d6ca49b1369d4f9b813ef6514d91d87d4da753d0bcff0c756e7023122b370f9b98db0df5aec5f55d0baaf9b8b1fa1dcec3956d3a9f2e1e30dc5b0df5aec5f55f37165e625f0df13d8d2e3c78e063a7867c4ef1c5c334a089a738beb5d8beaba17154e30d8f04621926f1c5dbad86fad762faae85b57cdc5e3617d66cae83a7ba9f2e18a8c378e2d86fad762faae85f3714c36d755b542dafc5b555b5cdb45b8e930c7879c3fe1998ebe2cb8a26181897dd07c337c1e39f1578bef143c797c3088c44799df16edd731b61beb5d8beaba16d5d57cdc5e398b61761f53a0da753e5e33c4871efe3b5874c6af1fcc7662758a6e2c9c7bd897608cef8ee2433e4f13d518faab3cf4066c466e066d0630467f6fa4c7731e9c7771e2c4c31ed8eac58c75b131c5bb1d20 <<< 1312))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x656776b47ab3757c7978b27db174b002af6b196daeadac2f73abaa776fa971a86a64a7701469a6a5a46872a305a20908030a0d63620c0461a1076e060ba0109f6c9e159d9c9b11179a99989796950e0f949392911830908f12138e8d8c8b8a8960881687868584838281, 0xc0853061b323357e6253e3b221745605a442702584a2b1221e5044c5b1c4d34240f2ce4482e1814514b391d0d471e1303e30a0e5c19e209e1e049dfde5531dddc1adb2fda5442d910d8432d59d7d63530d53836d4d35f56d2d13f3cd05041cf015e283d40ce524f15cd3a20261f05cccbcac9c8c7c6c5c4c3c2c1c0bf62be11bd61bcbbba46b9b84eb7b6b55db437b3b2b1b0af6367aeadacab29aaa916a8a7a62aa5a4a3a2a1a09f079e9d9c9b9a999897969594939291908f650b8e8d8c23648b8a8988878666858483008281, 0x130b0c8f03048e050607128d8c8b0d028a890e880001871186851084830f8281, 0x0, 0x201038604850584078382060081, 0x1d124f11911d08117d2250d5⟩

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
