import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.BitIndices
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

namespace W9061608.PackedNumerals

def value (s : String) : Nat :=
  s.toList.foldl (fun acc c =>
    let k := c.toNat
    acc * 91 + (if k < 92 then k - 35 else k - 36)) 0

end W9061608.PackedNumerals

namespace W402.SparseRows

/-- Locate the high bit, remove it, and list all set positions in increasing order. -/
def labels : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, word =>
    if word = 0 then [] else labels fuel (word % 2^word.log2) ++ [word.log2]

private theorem lower_bit {word i : Nat} (h : i ∈ (word % 2^word.log2).bitIndices) :
    i < word.log2 := by
  have bit := Nat.mem_bitIndices.mp h
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true_iff] at bit
  exact of_decide_eq_true bit.1

private theorem split_high (word : Nat) (nz : word ≠ 0) :
    (word % 2^word.log2).bitIndices ++ [word.log2] = word.bitIndices := by
  refine List.SortedLT.eq_of_mem_iff ?_ Nat.bitIndices_sorted ?_
  · apply List.Pairwise.sortedLT
    apply List.pairwise_append.mpr
    refine ⟨Nat.bitIndices_sorted.pairwise, by simp, ?_⟩
    intro i hi j hj
    obtain rfl := List.mem_singleton.mp hj
    exact lower_bit hi
  · intro i
    simp only [List.mem_append, List.mem_singleton, Nat.mem_bitIndices,
      Nat.testBit_mod_two_pow, Bool.and_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro (⟨_, h⟩ | rfl)
      · exact h
      · exact Nat.testBit_log2 nz
    · intro bit
      by_cases lt : i < word.log2
      · exact Or.inl ⟨lt,bit⟩
      · right
        have lower := Nat.ge_two_pow_of_testBit bit
        have upper := ((Nat.log2_eq_iff nz).mp (rfl : word.log2 = word.log2)).2
        by_contra ne
        have impossible : 2^(word.log2+1) ≤ 2^i :=
          Nat.pow_le_pow_right (by decide) (show word.log2+1 ≤ i by omega)
        omega

theorem labels_eq (fuel word : Nat) (cap : word < 2^fuel) : labels fuel word = word.bitIndices := by
  induction fuel generalizing word with
  | zero =>
    have empty : word = 0 := by simpa using cap
    simp [empty,labels]
  | succ fuel ih =>
    by_cases empty : word = 0
    · simp [empty,labels]
    · have high : word.log2 ≤ fuel := Nat.le_of_lt_succ ((Nat.log2_lt empty).mpr cap)
      have rest : word % 2^word.log2 < 2^fuel :=
        (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) high)
      rw [labels, if_neg empty, ih _ rest, split_high word empty]

end W402.SparseRows

namespace W402.ByteDegree

private def ones : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, x => x%2 + ones w (x/2)

private theorem ones_zero (w : Nat) : ones w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [ones] using ih

/-- Cardinality of the vertices selected by the low bits of an incidence row. -/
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
  ((W9061608.PackedNumerals.value "%V:V-}KyOnOaf=k<4n}y{D+3X~5}},$Wyd2uDr)&%z+Q[l=IrD{%6YN1Os<+;LFM-iL6]vkj,s6^PCk_}<w~X&QK]U_sYbRr-g.qQxyj3:o_PD/bA#d|8O'(:[.wuXEiG>K>>tQqS@[yOG`oC7b]_8J7>EHJE'") >>> (4*(word%256))) % 16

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

/-- Population count for a bounded incidence row, with a general-width fallback. -/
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

/-- Tabulate a map on the finite source of an embedding. -/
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

private def PackedBoard.setNeighbors (b : PackedBoard) : Nat → List Nat :=
  lookupRow (collectRows (fun i => W402.SparseRows.labels b.size (b.rowBits i)) 0 b.size)

private theorem PackedBoard.setNeighbors_eq (b : PackedBoard) : b.setNeighbors = b.diagram.cachedNeighbors := by
  rw [Diagram.cachedNeighbors_eq]
  funext i
  unfold PackedBoard.setNeighbors
  rw [lookup_collect]
  by_cases inside : i < b.size
  · rw [if_pos inside, Nat.zero_add, W402.SparseRows.labels_eq]
    · refine List.SortedLT.eq_of_mem_iff Nat.bitIndices_sorted ?_ ?_
      · rw [Diagram.neighbors, if_pos inside]
        exact (List.Pairwise.filter _ List.pairwise_lt_range).sortedLT
      · intro j
        exact Nat.mem_bitIndices.trans (b.rowBits_mem i j)
    · rw [PackedBoard.rowBits, if_pos inside]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · simp [inside, Diagram.neighbors, PackedBoard.diagram]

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
  W402.EndpointMasks.sweepRowsAll b.setNeighbors b.rowBits b.size u
    (b.diagram.namedMask (b.diagram.guardedPre b.quickReject order u flag))

theorem PackedBoard.bitSurvivors_eq (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) :
    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := by

  let F (test : Nat → Bool) := W402.EndpointMasks.sweepRowsAll b.diagram.cachedNeighbors b.rowBits b.size u (b.diagram.namedMask test)
  have rows (v t : Nat) : (b.rowBits v).testBit t = true ↔ t ∈ b.diagram.cachedNeighbors v := by
    rw [b.diagram.cachedNeighbors_eq]
    exact b.rowBits_mem v t
  unfold PackedBoard.bitSurvivors
  rw [b.setNeighbors_eq]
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
  if (p.page (offset / 8192)).testBit (8191 - offset % 8192) then 1 else 0

/-- Read a big-endian field. A decoded width is less than 128, so at most two
    successive 8192-bit pages contribute to the result. -/
def Packet.window (p : Packet) (offset width : Nat) : Nat :=
  let pageIndex := offset / 8192
  let remaining := 8192 - offset % 8192
  if width ≤ remaining then
    (p.page pageIndex >>> (remaining - width)) % 2^width
  else
    let tailWidth := width - remaining
    ((p.page pageIndex % 2^remaining) <<< tailWidth) +
      (p.page (pageIndex + 1) >>> (8192 - tailWidth))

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

private def Packet.opcode (p : Packet) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, _ => (0,offset)
  | fuel+1, offset, node =>
    let branch := digit 9 p.opTree (2*node+p.bit offset)
    if branch < 256 then (branch,offset+1) else p.opcode fuel (offset+1) (branch-256)

def Packet.destination (p : Packet) (_position offset : Nat) : Option Nat :=
  let (tag,j) := p.opcode 32 offset 0
  if 128 ≤ tag then none else if copyInstruction tag then none else some (p.natural p.keepTree j).1

def Packet.step (p : Packet) (_position offset : Nat) : Step × Nat :=
  let (tag,j) := p.opcode 32 offset 0
  let op := tag%128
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
    let k := if 128 ≤ tag then j else (p.natural p.keepTree j).2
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
  row : Nat → Nat

private def walkOptions (g : SmallGraph) (order prev seen : Nat) (up : Bool) : List Nat :=
  let row := g.row prev % 2^order
  let available := row ^^^ (row &&& seen)
  let first := if up then prev+1 else prev-1
  let second := if up then prev-1 else prev+1
  let leading := (if available.testBit first then [first] else []) ++
    (if available.testBit second then [second] else [])
  let preferred := 2^first ||| 2^second
  let others := available ^^^ (available &&& preferred)
  leading ++ W402.SparseRows.labels order others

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
  ⟨fun i => if i < d.size then (d.edges >>> (22*i)) % 4194304 else 0⟩

/-- Reading one row agrees with extracting it from the full list of decoded rows. -/
theorem fromBoard_row (d : PackedBoard) (i : Nat) : (fromBoard d).row i =
    ((List.range d.size).map fun j => (d.edges >>> (22*j)) % 4194304)[i]?.getD 0 := by
  by_cases inside : i < d.size <;> simp [fromBoard, inside]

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
  (0xc0 <<< 8184)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x196cc, 0x0, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 3).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P03

namespace W402.LongestPath.Fixed.P04

private def page (_i : Nat) : Nat :=
  (0x40 <<< 8184)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x19ccb, 0x0, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 4).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P04

namespace W402.LongestPath.Fixed.P05

private def page (_i : Nat) : Nat :=
  (0xd0 <<< 8184)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x196cc, 0x0, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 5).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P05

namespace W402.LongestPath.Fixed.P06

private def page (_i : Nat) : Nat :=
  (0xa59694dc6e1b77461f78 <<< 8112)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2ed067988c2602713214cc65c261107258620d058240e0501, 0x28101, 0x0, 0x0, 0x100, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P06

namespace W402.LongestPath.Fixed.P07

private def page (_i : Nat) : Nat :=
  (0xb4b362f7a874d99e3e827e7ac4085f36ae60fe3aabd2f10400 <<< 7992)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "'wODbpsy#e4[MB8<5Xo0T4w{D[p@*@LN#D9wf`s>+bs#2TEk46c^1"), 0x4830282018103, 0x0, 0x101, 0x1008102, 0x62⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  ((W9061608.PackedNumerals.value "0}>EIF6-kX'i=MGXW#z{FEH$/7v.jP)QJv>.lJy<Ja~") <<< 7912)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "&($UYl[]^cy-C~l:75%J:cl2*/k~#l4vN%)?[n;QN7xd|<_%VApz_|3m_y2`&@jm"), 0x5030484010083028281, 0x0, 0x101, 0x2000181, 0x33⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  ((W9061608.PackedNumerals.value "/EF,Unv|lfOH(vQnLhqI&o5Q2rL1avzft?s|kAPft") <<< 7928)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "*;f06qX66n^W*{='88*'VZTqFPK}M=A*9P{O%&QA3otI{h4$aN"), 0x40301840502838281, 0x0, 0x101, 0x1008102, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  ((W9061608.PackedNumerals.value "$:0x(Ub*[=/n3=YHKUi;Cl'GagRA0Zt0W_wcZI[^GcUt5uBY4~kF`_)x7ds,hGbJ(zH:>&J?3K|n1QEF~{K*5d8&L@XaK+#M]l?:dZbX-g7Kne)yc$yqucV[$w/3Je%U{<") <<< 7352)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "Ol7Eg>rQ>]k^[fYKzYah)ju{n7Owjp,&AHI{_(P_-Ps0lx-f<a>O`E7XCn6/094N+..79nr/k9PShH;dwJXH0WE/HbMVK]"), 0xb0a09050c8f0807068e0f0d8d8c8b0103100e8a890288048786858400838281, 0x100, 0x70382080181, 0x400018302828103, 0x76057⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  ((W9061608.PackedNumerals.value "$[LYPH=4{J8^qo=<]-hrypQgz~`q3v%?02z,{@R_*Nq@ZpbNCmvd,U_94SAdh1IF=YzO8]DA~uY%]K4Zh@`5JhS3Dsryw~{N(B_XGPh0~zNZ&La&C|1KB:{PZjGAIf/<@+6^]kOa,m:NqkA.-U>V1)w'^SGQSbQ5*Q9_a4zp1vnR=^ypNyK;iI=7r]ZVQAnf1e.rD}Vkv(|6c[-QL7YhofMEI3g}B@") <<< 6752)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "&?c]xx[B=B70EDV2rw*j87r#fn+_4`=Ji,|N*w@uiq6:3FD-t(n_x_m4Rhf{*{$31<6%<?AsClaV@mc9j-G=WLKK#roFwRF<8O#2#PF^{K9;.IG**(K?(9a#ia}(W"), 0x10907060402880803878685840583008281, 0x201830004038281, 0x70d8402830882038101, 0x10003820281, 0xf20ac050042057⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (_i : Nat) : Nat :=
  ((W9061608.PackedNumerals.value "?a~jLbKq8M7jY$tFy4UZ;DVly5<v}d5yj^Pp~ux$1lH7hC#I{TP/I-si81{ye0_nq*49$Qq2x#<mKEUIS[/W}`Wi?A&YsjG2ZB'upbz}LS--'4iio~S?k{Pbe8b)[]t+vAKr=K^KOR&Qt%GSi*1PR9nSoQV8MHcYgQ#EFN?,.3YUx&$^blw(ee]oF#,m'?iB%B(D.'8J6HPqRzC.j3r>.~HJI%~KQ0ov6;eH9}z<En>fT>aMHhMik4eqJ0MPXso'c8o@Jpo03b1u9)v:@FyZj>AQ@1}_+xJV.RQ+RYrx#Zd4O]7~iEf`a6zNLe_~`rso5OWwpsa(ThfB`yPyov>Y:Axw{+~Z'xnu-l:`C:W,,O{i9u$I#5yBJO_^F;a~zHeG9*[nyK^*.YQ,<4=}#8K{/}3N~ggB^dJUL2Eohq#44l$/5bY7II2o:az3LKnOB,znL[Ma=Xi2^a7~-Jx16&4),px]=:<IYOk},.os3%XH?;^}A?E}2DAV@?r3EUQ%Kk%0~pTBEB2Wa:uWsSwRSe@1CDhSc9q;$SYl.|>q=L>hS~u['n>W|yoy3/v(u,PUXY4o<SKqkTef]pzqsTHS,t*+QG<SdH{$`") <<< 4256)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "Ak*3[9c6@kXtS`hx8[sL:p=_5:10=JT:>u[N})r4a7E@P/xv(^9}3'6ldd?mLrf]pHGr;HWGO_;X6S@C/TV-vmEJo'9t<$WnQAW@yz&Yq<g5[mx3{/lT4ht*R=5j_&Q5IFx,K$|+ZqNJ3D4AAEF4&_L<^F=B8H&d.GQ>tm"), (W9061608.PackedNumerals.value "$$m00j[Hi72^Osnr0wzM^VFuLw{8hLa2{6e%:7*/H/7MF{X2~$]T)=b0h"), 0x60504038988020110070f8786858400830e8281, 0xb0a88110587860819078502840383828101, 0x100048382028103, 0x5a04703b0220170a805d04b⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402.LongestPath.Fixed.P13

private def page (_i : Nat) : Nat :=
  ((W9061608.PackedNumerals.value "C/vm,[y1iUL<B2j)ihI@h1?n`'h7SzjmN1h5y2JK(Z7=F3v3t:;F|n|Io2;D4BQY3/`,b8;7J8@TX8`-k5AmD9Apf@6b^^2P,Q45Z:Np+JN5,<}AP</FSqEYcvxw{6p=el9OX-x-+^+`>u|_QM+dgbte}y%]ZJRrslXQ#U(ug4ZXkCuc5F7Pd^w&)%H}+Trjph`9@pL^cCTVK-IS>A6N=#iRljZGTx?(gnB4s,I?hFKnmFfus8oK@.MGs^_PEVFi*_F}ec2C9iOUA^u{3X8A%b&hnHe@T={MGA<hOYjUX^V>'4I#P#,aePu:LD3Ur&w2(A~i([Hv=4PbSs85P%Hz%^}br%aE[Og)7&|<Yf?nu`<A8G-'=Zn@,cgfj+UaMitl+THQC4+0`r|?ZZphhZsjKE<>Xv~f21Ie}|+LksLFxpdrj+2l}?3Q(/I+r]VMAr8*R=cZA=&8iwUEx`i4zasFg>`{1T6}0o_gt[L,&#6n1&h&KHg@j^volPFzc_wLNTFgl*0K[GXML_?<+^yQJ$/(kLXY:hF>z*2,b_]Q.*TV:OYWQ=][BWNXdAHW]15Vs`kyQDxmL{KKaA+6,<{O7;K^5PZ0e#cO=C3-T/6~/'B%-g,oT)L%O,r7^:a9R;dvgr>]P2?>LN0#_mW%W6l_F&nD(]kOn)4(u{Xei|lbKf(@<$n,9U#[y&Vj+>2`85oZIk4+v1X$@%`he=RAt/|dy{hMo;H;d#=G)<VXo@ly;QCviI7f@d>f{i[#MV492x1i.U5+aQHRKe@Ja2-AcTAZi5T_`mwi2I+yG3A1=_#Y5@<nb/7uS4nnSV%JRX&y$-7rH*lm'Ltv@').MKNL]%SgrMU-0HySghVV'%->abP<%LgE=,jgGtNHYQ4f_uTBgPWyX15Be`w0W7I.qh+6Fhqddfp?uWJ%Od;M5+RT~jJThQP*q?}V.mb:ZC$~H2xjj=<O=c02Ro7-IKO@;SVUKt~2l)h;S.0pvv2'soWs$D@Nngx:%P)5+&Z{59AP,(pS#h.x~Z?WYsSr{FUxO8t$i?U9#Rz0=kV`5-/L5^%A>7pKbyA;IRyV,6Q{6T;}?r6%^MA_4=Ha~;NfdF_WUqWfC8$/fM_Y6sd%Cw.SK{_{2=epp") <<< 872)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "%v>6oh~J]ICtRF-Ri}n%o3.rHB7'r7^*HZf}w6Ce8_NJ/{F`(A+PvofoK%=Vi#ZSosauR_42/iZKlV_~ckqLn->u:.S]hwH;F$GCN2'Nnf:wim$lGoe#9+V{}2_]iST}9Witn*9/v#d>4[kgLu.%>>E=S@XN[}(~*Q7)1'5Ah@KlYPR,U-`Pb>~"), (W9061608.PackedNumerals.value "&MEq?o74>dlauxnAS;b'*j($DN<19D4zwO<N8*r%3aQ(0j<=te$wg5tyIfYCQ%D0qDZ_c3@$pq"), 0x70605118b020c8a04030f0e891088870100868584838281, (W9061608.PackedNumerals.value "9Lq`-{kY}8{)1K%%-3XYzTyj`^QR(nBH0/0NrbYJLzwxFmA[4"), 0x100028382038104, 0xbe0190171550680820b6051⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 (W9061608.PackedNumerals.value "*rtk@THy)7QdfF0g7Cfrdfnes7?G#*YNHwy9=~aRni)ok)`NpUk3&q~o^6~c}NQ()^wjl$uezn7^vQFG_37I|ln[)yu@3&m9a;b|Fm48RI`67NK<|%./8$|cc*{VbNz`$zjPnGu{{S%Z^XbL5;3+09a}n;cHo=SWCq|RPqJ+fS9tGD/Ge<Par1?M/guFu0Csa}KoUb|46V?Tq8CLE6]RCPCmRcm1Ohyr,SBw}pkd]6rXkvIieVYh0{8Xg)~9$P5>ILZSzDi]WGe^N#,%A%>>&8?$k4h-8Q,4t8lGpPYG=28~z;RMvd}g}mgoZ8.:j*M=QMu-Vk_wX<wC7/SNB?>6Ab8#*k*Q)2,/ZDG@p1/{*]d;GJZ0px3I%d0<N9;U'Q1F@86sHf`EjhI2FpqPieF*/$<$ooNU{6&xr]ws%#^-t:t0I@2qMdTR@sp7usi=Lk*Fy3rF*|itHOLv^>Vv|Lil>8'2U'~eF+eJ%-q8*d[=1nP/Ld7pIgDpUXlo5ct~P=j}zu{BH(|?],2BcCP7&.CkU7VlBRBM}?q-nHonZn._2v</l2s'H`4Jqm)?CftwD<2L8%1[adTcYANFrTfhz}#cA$8mS,7^TeN5d^XEv]xyvR$8yTQy-1%c|Fb}nLqu8o%~Zjxy)?]C<Cx*.6Z@5P/)N688u1<orXF<C#/ZjQaGrlcwH8:QC_t70>;m]v'HyGn$>gzFb6:Of=&iI(D5nd1lMmv,QHp:0NP7{-hh)BEw;c(`n{TS#['zTvP:MPtw{7pgb/XsT&N*<7=SsKBOdoP}hkrod=dDF:wz6C#bAB;`K~<$i?QbI,[}O49;w[]qj{Mi>co+]:iYi/ZQ)1<uzTv?SjRo#F_Kw}VN8,543oB:.CiGT9Z[S4k=LC98)c-9bstu/va>Bop+,-`&TaQUQ/vgFKN'gz;>WNj]ru3dr]@dP}Jf&7{+W3bi0hdrx5-nn[<L&&5?U9]Mt:YAMW1WL[o/[#xTbV$Y0WV'a1{V3E`?PF;dwab%S-#U58~tV}[Brr>onb-'DysiKz/'k(lUEC5]4Q/gVn|jPz9HG|RQA~wl&FX<a[t/Bt[aMxIp8,Ux]}Sf6.P'QCSuNhe0H#/ZS#yuZDf?kX[C^kc>@r^<;pwe.`mNk/VTRW%0]^z~YA1;hdXn8LyfkO_3Geqaw8@Q'd_;WQ:*]_`Sli`zCBBPErAh)%s}EPEkmin]6w?Rg72v5piSto#R<6r&:H^v)H$,*)>Sq{7$$g*Tp24Rr=jJjL]XA~j") ((W9061608.PackedNumerals.value "'&K2B$p&g^BCn;%&f^A_S'^#[#V(7hPU3q#^CZ7i_j}$tswH9wLWX;zj`N28P?jL9:Bm(2b1>T4UT1'sEy]FUK=){Ind:;c$*(e7QfG>nA}G'YMN)(MN+07aT;hA-'1U:p-=&?EXSh7$()r5Hi*7hlm|(=UCqj6m^M,qK?rS5quJ1=#*7DN']`Y_c1llben3RhwD3P*;riZEB#A'koVB{A'M|O%(f<<TW3fSI5<GPtl1[Okj}4ahty]K{|^TAUCZ],%O9x31{?t6b9areo'>,p>$s&-a~#lX&ZPh8De@rucRu>Qs)bjh#)l-GbvqDxgzTgQT[^L|4RUy?ea}sVf/^?ZGTvQB2PJ2%t=-cQW8ny-R=pRI0*C#CGRo5&,`PwrMLtB,,mOw,`6-V/mNt@@]3#Z7F$jKTAX1dAAQD_Q-*0WE#-Pe=Qb{nCaKRol)DV~QEFLDEY7T6%,YicwL{=AIl0EA@J'cQZ,`7mK=jD=r*y~dSqLs}J(Tyb527%'0K`Z{|Y$C[[d;)T:9(U[3/T|@Hvk4j>Yn'tDJYTZ>J}Z_e8z{BUxq#QCx]j5=JaNy_Sj,KD|J,xpe2iGQ*$Mf5LM`5K[sdvl1FE[oq1|z-_zKj/Dv9Q&D$rC-q:ZE4LNi]m6p^Un(A>jZ`?::&,gN@mGBXBOx#9*Bfz5)$jjwPo(Y`t8{QkVKvg;aN'{5ND$nffH}~ILT2p*E(N6S5X`_b/`c,();XID71e[M3c.QYb@H?{ai~Q?5V]TP(T5/mP;2i@JQ-)`Azd#TPD5S)7E0eg+e.@pG2Fyl+@Y0q{~+m0,`|2i&Ks%O#'&iqr]S6=$y$y`NoNnUJhZ<G.Zdt~Yy2hBUb~'jd(<l)7el@avyOv(,nF09s~,e<M}^sQ<QncihG18c+|Rj:[`b'VhWkgc+s{q)4:nS|Rht=Gw[a$YQaPs1&3C-z@lc=ve6ET'{T>0VFqU#S-(c=dM/4Sa`NQ1Qg_9S(Ra_j*/{stR,ZW'WXov=Jm4Rwnx;^1%|EmRAJWn>K}9/qVb:%<~3o#7eE#m62YlCh(k=&PfwN1/umy[KhAhus;.=ncDJ") <<< 1216))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "$7PRHz%kqJ`A(B(6E%4rCgG#x(k_(4&ePFvRvIAUBjC^wLzYsqUKzMxJ-{a;dBe4iEnH@iFvcdvfRh{t@{8{h$f]lpL?[p~h#S$.M*Rv@I5nsl].iW/abNp'KXI(_(16|G-yK}'UN.ow~yF%a5W2.}ls6ZZF_}|Q2m0yC3+*V*FDeG2/y%@EV-akOPdWFigPbe:,]"), (W9061608.PackedNumerals.value "R1)w>?C0uOSgs5POWpOm-;gTN$?z[+||0#.rc86u}`ld%-S;ODvg]y=-Q;ym@Tt*AZmE5.jqY)U]K|yjj,;rQOcTIYB+.~-XhW"), 0x110c0d8c040302070605008b8a8901880e87868584830f108281, (W9061608.PackedNumerals.value "*}isR1CUPZTv`l:~RC3+;i@=,DPN[UUDe&h,]{BMvdFQ2=|$Z*?ES8"), 0x1000284830582038104, 0xcf08005808f08c05f0c4057⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 2 (branch 1 (W9061608.PackedNumerals.value "C9i*{ojdM`2'Y~}IDs}iME@ntc;b}iF9@@JP3%.b8LWT#xz.9g%x*)3XDI|.921o79>`}cDTU?xebt]PhDEg8|Ir]MBRfxC=4DLv;)w`p0j{1<T6|(DtH5N)dmDy5KdIzujj9O0Y{jaK5l'X{;nuK^']{pq8rnV-Rn9+v0cF,hG:CJ0[GpB|{jQ|a<>bkn|Ku;1d|tpqs6^oK#QV:[:q|T:e#l|-M5..39xFQgStRXj>h5_0{;m}'Mu-.?#]P9++CV&{(?<Fpk~<kSne+@4(bvUy@uz83NmwPXJ';hX{CGr~}^Bu=(W#]2n~flldidwY,rUH9E+>PoY29fWE}WJf'L*tf6TI-{f%bm37(2l4}5Bk=&UW4REgUnp+HEU(*:_s@A=RWBE/'|Ty0boA[bV0)@1~J{8?vo;~iB)zoBC4[@yzi}fiAHR>su0B}v0XJ@2wwg|D|VqB${*.Q%6^{`RNawM_nDDY_qQI'1VN+2|LQ_<PrYlNT:-R%f[{[Ez$Y]6S+p?6SAjL+l'q%>l*/wS]uC&Ot9Xq$kcgEu.qC+^F73BvP?^M6<CfL=qqKoa6ut2ok)}[3(ciG4vf)m|Q;b&C=F<E*e4h:ZU(n=+i&g(JRgt3:II3TG</jI3uq%<sc}j3zQ[oXiL[.dw.8V>UBhJ0epIJ'6zkaX&}-{T$Thc*XCuB`|'aV=D$A6;.ok?7//vs4B/OE/,)Cj=89|O}oyW%zCVw*mstP{~;i{L~)F]43=#T)/2SLQUAF?${=<jv4nyd)K5kB=*YOhJ>:ddu$3}vo0~op6f925U5nS~y+]cRX~7wAN0UyAU2-2)FQ+]n~yTz%V3Mw|o+G,+;dnazTc/-zSBmUxB88;R(98Ou>P7So%Y3J]2s$.$VLG/Y@-HiF}Bp0_0{CSFk0Q7S1-@t}z?I4DY^wiP&1gegU7v?/XD;5B(-%%G`YZjvtMT4^3Vybeia&A.7isx3.$-Xim+9M~Aa$U-KN-_mvl6)n<N:-/k&(JuO<Qjw_*L/yEXLfRwbON6C.Rs,PtnQ+n$_o)?IK6CacsC^RWcQU_7J[Ci/`.ZC%H'278_Nk-P}LeuI=1p-3'{&]y'7_qKzoD|,p3;y@w,O9Z='$TPWZ><DjhJHGbd@ywljE3T1|h,4,;7V(7*GA.3U.]-}BxzG(tIICH&H;y_s*t/%u&NBnsJ,7QW-+rBRNZh3DGJLNWa3>cig}X$`<7O+0[AiZjK:Reh2{z9IHCIA0L$PpjOt-sL?bQ0q+}7]?u_") (W9061608.PackedNumerals.value "&(t7Wn;[Ccj2n9xzNZ]28+x^Biz%]:`~P'GZD4NHP0h:9BS]EJGe*+*vf-)j?N}/W,hl#@[,#<^G$-~IFrVQWd,$7X.AQZq<Uj<JkNp#TmF][)V>5_{oN0^3=QPA~wH.^U]&>,(WR(s<~*00,>E#)K~&y?u-#Pd/Imk`YgCE:C$xJ_d'k<luRyL8(2OmCW9b%gme(%yB48mdK;%C+<QI'vD7kA#nP/Mb_f+2:ff~cafWWwn%50Z>=;aTgu%|j<Nh`cCJw8hCkx5K-0sm_xgF^s.=co@J}6.^J,HxD==kTLKy)v<v=Hrql/fHlXV5I<m81@kEoczb;|~y^VJ`y{sKn(/RB?6,h7h[?_HK#S@f3Y[J5$%=]A&*KYg=m`f~I*q3)J)Ml}Z@jgzS?tvPC;Hf]`2tn-y:Dr1STeuD/W081jR8`U=]kNaba^GVy*i-ny4TXlOi'=i04J&oNaR{jBz.^E1}2_zk*'8RfdM<{9K,=f^95uE,FK@T)UcHDp3twha`Esa1@(==w=:2N[9Obfn#4$AtB$v))hsMy[S4lYOsGe,S}O1w>DfMC5RgZPH1G#xTQh.o]KGIC&v0CJX>]f,AIFkB=i2yD+7+(TyW6g.61@Y9Fgvv>-4ES~C?Ur{-#G>c3AOU'>UJu?{B,#8i@-(+/%M-SpGOE9(Tvbx3oR4u/Ec<d)mwHxa{a}n^)yQnS,G8PIs%}$p'5F4dkMthY<VUe>CG4@R@K'pQ2KV?TN0JBK?j[0,=}@IKK4khnIrKX?f~;JCPD1jrEJ_)w;kw7&GYkIjNLC7xTuWemw0q(%dSKGlva~*:G(z=tbO]Db#7l:a}cFoA~sY~yn=jjKCvb'@LmIAF@fJb*)9^W%5}UHC65EAXTvMboAL}tfpEF_fYn3@[3DS7,<5;n.ux-vDaV*?m0:|5}^S.#y?S,c)qii+f_y{3GU@Ai+W9qG}bA[{c%$RG(a4FHIlF{Fx5&M{CS]roiO<w%)Gw9/~ms|yVNL>ic]%<e.4_jq9DdoZLXU}ivG*0G=,:y_M:?'DEeLG@UTt(tQ^?bOTop>:sOK[>?d7/q^o)wVWNZIwKbBS^7lF,v{qO<`7W4zizo)^8]O^cxrj7O:g9tf:]?tnQTTRX`4ljNRGs/+SR`gANl4]Ov.4kw8:Rj>mIR)oI7oeos|h?=P01R;5QpKHqk~8v%O^kY&]kbu)wXHiND}VgLD_)-8':qBm@O+US6}(zS[8+E%bg]`=Y(zA2`V>9=b2h'cIw@Yp0<X}")) (branch 3 (W9061608.PackedNumerals.value "-WUU]@*>1-=)9#U;E4gJHDgyj(Z<?GSmqduA_dr#h|@/0`b/?nrQB5Qs&3e,G&mO%bJ0LM|)S{`AUlS3_Ds)`Oitg5&9.*i|xsm+CdT<-mu):h%{b/)JzbA^M|_{H,glQn:J%#>^IuSdl7amTK3BO;}zmx*G^(fQy_&35;.)fYw%%{1)u&1u5LMzwUIwbnPlCI+E]&4~oDf)I:%^VborAd3wi2CqMjz67WrQZ?+D*{fKLH|@W9UDohsx[O&m'E}v>o`*hbV}2q1$.pyYlJ;?[cF5TFG8|^l;YHzpe0qfLG:(%ys/+^~6qR'}^GFihCV):wF6..1h=WOS2+)>Nb&18RgM&?7{=BB#JB_(M)[.O]/$Z4~q589,Ot..AAR[{d-y`)~~%v=2Arp?ITseq%}GU2vb]nGQQl)5+U[bcO:x4&+Yi6J1u=~[A7A}81Ybv{T77}mD4?'m=4r$T|qi$3iN.*>-ENz{2~<]19Hc%X@q@_?fAEqf?71>sNqR>$<famriyKg?46c/f1Rg?4,XF7mW&et,=vGjeDOauOuPSd]jusop*4o?#5)rjafs+--k</=31Xn3-IKn2?%*?@m/%+gF>+D|HYi[6[Pa6u7d&Kd`zrw2uhsdSb#%/H#e}DL9c`PPij%2D^dD5;IF.twzVJDMswj@=::w|U&_Bs:ZTg(^{#uPJ,uP|divWw^;<P#^d+;HsN#NFf*70ttZZB.{XkXxe%%t]8pZ1W0WJ<{7qkf^]wt0/0YZfc5V0]':YF(p7K~5G63%TN+}nPQmm,<-Q@`zL]7<|&7YEN4{oR#Q.lzeo?^OISAFc6j4/|?yqCNa}Uxx@d<&2)C5u$D2i2HmGuZa/lt{-I|g6'$X6Jh<`]m1J|Zd<@C<j]KQ{5cnSx-mpjTq[Kk+jd1iT<e59ax$CtK@90%tu.7Sbgps|Rhp7}7i{b=+MaQoXaC/SkckQaz],T<G%'vqnuhFx(L|opto0HF2]n0C/m5iF;li_$),7H$B{e:aC$Zape{v|}#rkDh$uF^r<F]_osX&p-#P5.s9[K+&<J_ByYm{:%|t.FbeR2}UI~DS(|lU2e5'/ZoX[k$:tvGphf<mFmKfP,)|`aD|64d7Gm,|J.@bbNUh_}y%VB[Ix*jb(s=@'cI(hX%xium`xr3]QtTTrb{U,2m_Ms]sD/k0q*~L:$ALFUs|}4wX)]l9/s<WZB7Ho*e6Ng^>(InQRC(<7yU:Dc:p>7L3Z8<;`$'_lEPpsVB(7$A,f(_;EQS#:78") (branch 4 (W9061608.PackedNumerals.value "B?#|pwY2m-|IR>FY,vnPJTo,-rw/M}$c<El,+J{^G$ONtj^/^20_QUYZ~Axe]ipd;mPg&h{eSS=?tT<o3mePcr.vhXiMXw]y/2+f#la62~7>ENxTEvf6>.MWn;2R=e|&yQ>.^JDfvVD5>S*@BlslBZIN^Uh%4?X%'367Bynw/)]<10vWdz;'DvWK5W/v7xLQHfXML&B[4Aem'cfgAN@`2xV~oB,]j%#sr]lbhX+X[ge2HPPp15_KKt][Gy|^ipi]FPCLv8-3Rg}~'_$Z$/{[kqFWIv#]f.25z5FuHng8cJL8*|)?oefk9gq#I(Z{#GKZI@#U9do6r1<*KJ8fH%kQ?-I-WOG~B{)4zD[:uq|1`rGkwr(/ci$L`@73NBu(%2S0;&Jmr#1;||6v>XY9iPBZ1h={)VV%LRxq0'Bo~'<G*Gyn@9:>_<rXQCe'M>Q$nx*c0}vV)FVrUxj]'G,T`%B-7[2EM_'F~EUbL=;oQF&l~vA#kp2a'J'#HGP6fBU>g}e|4HPYNO0)G1zrbXG)0[^z`iZ5H&$vYLhlt6amCBdqktp-N;PQzG0F~#VphP4xG$3)<uh`'lu5~&b[ecIcCZ[:3M'w~{xirqOET5?RB{Eot#;$OTuma_$Iz_iTD`e3f5@u5J8C;hDXBHpU0vI('2dKsIX7hW+)&:I8UIeRrPQOIeW'`YpD0'/4puDdGT^=xeb<h`x9n3+8&O.-$4,,/V/f@/&X)wE};Y#A[qI~qwr9C/|?E?1[%*Qy8o$P*x{g:-9?rUc<pe$I&86=;|6+W8TU?Jc@C~l^HA3(G_W<{xKQnQZif%w@nW=,tr'+uqM^hkJFNmyKB7qc2HuZ{f20~J0HQ6K.ILvJ7a2u7hht`w9,>_Q,lT|dI0.pA~,QhExntx^>$7=k[83G/En/hS|a(AocS~c0F0[ZD6DSqFq6W=Pc(eln5p0=G0I6ey4>fu14q9'S=L)^1Aa:aJ'BZbRK5>x/DeURXg]btA7DJ'FLk|`fM)o%XZBjk'sU`/k43^s_?r#{.G,OT*BLD4)Dz+Re3{&A7MGKt3$8?<KB{0lmqD]~PNEi^xjJ160GF$s/Y*TY~S2QKdZy]|=LEcYGmbZ?W@o_EX^t9eC'3:#x8NV3/pz$;2:&f]D%M',f.bev7;.d`zEi|y]m<)KF0O@uTC;ze,w&{0Q'E,.FG,O'$B2.|5|gJ=tgpN:TWL-YN@5_%n4^CNt0abuym1mN#qV`ES(XGhteVQBD(de$h@5l#AAw.(%k1yZ") ((W9061608.PackedNumerals.value "ct,kT|}[Vcl[Y^f~4}KX>D-iFzS<yAKa=YXG(1?#^.r{pd~5SDDhKrbO[?`'5]GHJ0`}PM|H'/(dPP^dl8q8ao2TB;s4I=(er9[avL_cS'*#P_]1H<Ur7-RaimTncy,lI^o(*_,i:</]|-;8l:%}a|lbIX2JNMKN<kc8NvcN'.Y4dB:,BA=&/_%IsCEVaBL>3Jf|'8|/=x>MCP&2gqyF3N.=~HN4(oGgJzZj`8n'RGj`aCFX<QPy,Zcx,T$>c+:Zoa*DGd:(01HkRh&)&'OrOxU{usoUfND=+5NL{3d$") <<< 6264))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "?X$=>A`)Yur+m}e#I<.x~X+ue}~Q+KVUa.ixAWlz3,xbBgq4?NxQ4M%=Hq5~dpUfAMHtVClQC0v|OyIwwd[*I<*VtqKP9;Yk=N-,dk]34`#v[{=npm^i=[pgVpaDVCL?.21x/fgPt0U,%w+Yv$Ve0/&Z8.WV75]]HGICg6q$`=jRD+nj|[Cu+&`~ZJw.<qIc{c}'?W.F;9#<Wy&,&)0AD]+JH>I..`M4'+Q)EK#H~rp"), (W9061608.PackedNumerals.value "mU4ZII_c7&HO,X*Oa@3V/9H{OYIJ#{2.6O|B-lMA-HU`QB;a&8~Y:}kT8p<9D_6_bxcQtEur};UF*sp^nttve9nteIYn7iCbLG)dM,)LY?FVhUe1GoV)=j/?vPSwa^%$3["), 0xc0b128e03028d05040d06078c8b8a008901880e1087861185840f838281, (W9061608.PackedNumerals.value "BZY9y;iyPKz_n9:E+(CYPL~_}ilc(ZsabZN|+?|TvZyV0P1LkSwN=hlI^vv281Nqr{#RiL/"), 0x1000284038305828104, 0x1890960d202809905d05a14a⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 3 (branch 1 (W9061608.PackedNumerals.value "Acff=|P_GDb{4JWhPD`kEE&]/cgLuw=5/9:'b$6/Sc(NI(z+%tc%$@+KS/A(0]JvEB|>rPqt$0tD@NB>Py+q@izox|yo6uN{I;6QhBk3I$p:vQn.;|PHhMQ~MbMS)l/s=Y;zVRKb}-.QW@mwy~((GHScv#=fm78LW}iM4_QKNuPpPG,pi5Ro>q'3fy?C#h}'(hqbsC?a;jbRvk4HMlX6oWQ<_`q1}<xaeRlT$p,jD+_XIV([o_Ro`e}1Jpoz(aiTnN9N?{g/pfx^uN)U'IH'dr%krP[Ghw>0r]]EM)7vIBWeI6F5/:++YuLC$N@HDbUYM,iYz&=5Xh}Ab9mBFy~Wq4PR}x5Qd4R)dd]y,qr0]C~D/~9]?W5Cc3|ZxA|d=rTmMj%BL68{(GF2b{1*:OO^+1OWn|<H]rmD?YnpGcS%|p07odrd(Vrs}<[p@K^8Yk-7~#7~K)trCjB^R*no5w0_jv)[yE9DX59cPh|C]UR|G/DS[cDr#JDUshn6jti#5fsu:u{Kwpn(LJ)3HbG7iyG|7zX*lt;h/[PW('YWW$l3H7JBQG58KP#=8C3I0bLcY5QODc4mCX$G6llwm|'SEx&5^.I:I3G&:):+$p@MSIUfd$d9r3Updho+/9:(;,;T:LHz`1,rqn/HZj*$;3cmz0.-M:&H&i?<^D|[l('B)YM-G($Z.R4|MA|Nrc/1|zo%20dX6_K%?6yiT@vf#$PduQ3LAGt:rtvcagH0]4k+C)wtM`(rH'{_`5KkrML]:JOpT8J$>s1C:dTmvZ<GNBfZPu7_HD+IPxzM=WDK+pUsEwnW<5w}mLP3}1,)'Y1FqjM-wWgv&nR%dUyk|J|c?ON=)D/4Vp=_fKn^k`.kKKQuAA-s+XM1DE-|;Z8,CIM8w/doJc+K[x/C?MO7;Y.<m[+AZ2h^@TS3y(uNrb:*L5`MoaXBb9`MC6,,5GO(jW$wP$(,x<{>^&v[4HR(NcaBKDbEa+LPjVv6T)ip%4$mFjeA6gBrz5J8,:Ut9`M^M`%fN&gQEK%piFq{X3GBA|$cR&nXBRLX~S8FFsw-ABq.-5Pq#^r6X0TK1&I)^S@Osx#rOd(;Or`y((9m,gv;-KC6?x^A&TCz@_%PCl'`Bvr8(lHSo3>l-8<;Hb_LpSBIV7V6JY]*M(EzhSQMHJ0-5c3Hqy-}(w{92MU?[6-iVAvELW[<ihJ&Oo);N$+a)F`_LNXJf2EDFF[89OW0XL9LD_?dYm0pN|rAG^=4NxYggDZh6OVqHSgar=9") (branch 2 (W9061608.PackedNumerals.value "Pwk2jC6Ep4bWFPQ^y+?u'{&*;rx:~TiGGq<jLA~8aF_%0uq58-)*11VXdiUw3N}]w9Dys75FNA'k-df(@/uZ&7v=8e-1[q670RX0$'Mv3p+Rm)8ESm2SFps;*=%]WW4~Oaf`a@s;V|;4N`'UZQ8|tn_p@>0PO2Tye4r0g93a~+*)G#z'9L50096BurT9.V}4`w}cX6FKP5v5>$j<L_ln]xj?I]mM>h0C~Pxd?=kr/(B[B{xxbRfSXK7f(H~*%ubg>Tj=r|Z7ftO:>Mfda15KH[l)>YO%SSJmhhKAc6bb=fY~*Z,A2k4Auk/1g8&_fTmN8XwbhQo)S1XCzYEue2=,cXBNsf+$IrD5`FC'Klwt;LBp^Otg>7lj'%;vJQbuz@1>$xU/sYky3f/^rQAPx64T@ZRKgX?9?=Jyr~]9@%ava)hc{E;bMeLmtl;WYi2K#Wr$GJk({@]t0v46GN.do^QDE}CH5NEvt`6xy|77BLY;osZWUGtTy.|`PbV~'doB.Qd'EgS5_lMe*x3sC,bIU<5`FW&S0j8Xn3dbvHc8e_Z-Xu-DClJA5Aw}@]lz$.6_82t(J}YW6HT5g>b+`fzYsC.PeS'b5wR}b(NYZ3qqhW?cz:~&Vh/]g`@U&'<}([mAhu0^%}I4jH7BD)IWw~aRl;sUgN$^mtULsOif8D*I;*fX|?xRe=Gh/zwVVL0A*8+t.V{3+8U,i<eKeii}NdKpvkI>'kyETbnn6:a%+a@7`6fd+K:$aDuBvk:UJvNo`Q^Y``ao9;x8PWl].^=V}=`%Jm>P$G1s,+u+Bjb+<N@P9zJ=q'1Lg0=gh2H$]ziav3EImO:*uOBodp8Tgcf7JNc<=6eD$[u^S5)A6Ah1>1P^S{yMe65eJP#USNFG'N?1Z8(U@^BJ~HA0&&}T|RIlVX3eH4xih4@0Hy'-,/>}f.CF|{Ze@RE^]0Wg5d+)u7lBf:|4nOqN{0#LYwf3`)%<a1`=6#o|~*aE4q@u5:Nsyo(APK{}X,d8/7R30:PEofH-xlFs3;z4m-*5o6Gs|WgT{1)mJU^DQR.i>LmY@Ad^uF5{>{PLNG|iKhs1<^C0(KQ(|TD]_qwP8H1pr9QppmfyR]U^M?HQ~`u+6gv=[j15d=`W8;t4.qLOwQy5F]Vo/dT}/<t|$L@#_YvuM>v2T1Y-od54q}9{Y~zape?;IAr9,dV$c;y):@o.r(dFvNqxN|a:|lIN~_zu6I.m7Z&_|;s4fOm|@7#pp7eU3LDH.TI-oZh}Sds8:d") (W9061608.PackedNumerals.value "CKk>0C9H<ME|m*}@L0:%Z.uD9}JC)FrFBAmf/0g2>(fsQ|N#&V.B2CJO{NGL>u#iDm4&V2PnFa^SP3L`W<Hkk@k'4@nP*th/.?Cd`r7p%gLVj:~~UP#w0'spT'*Tn2@@(e7-1tuQe3UrwFrUac7aE{M4%/%$bUgs~dK]nuGw@T#b|`+zmq(,;v_V?,x_ucO+i+EwSY&n`yQZlnR=a^O`c/#M6&*+p{.uD#fx]7r,S?f:5'c&&3yz(PfQ&VVI8HF0{n$$PtQ>J`oS]LDj,-^WJf]~V7vuZn$hRooCW[U8{GbSa(Ny0xk9Wl}.-v3IHwY$d<_ndVjxE1Qz:Wtd>0b0MQ[0nVc}*pd^rpBy}x/cJr7Z{['.5BFJ2*7(c4F`6?+wUQpYrWu1Co-hNOYX2,p2MBlAb=fPt/=JkT&y*z&dCV<+hMAX5&dH9Yo^5{bi^0@v0$6Li>yl/V$NRba[AOMJ'hCZ&v.BNoCGin/oS?*_#]czD$~qYjBbsHN@.J+|7;:am';Z+TUf.h]vqV}i/BGx{BvNbuSFgN;)#ER4%9aea+(u[cQRVZEr$V9(Kvr7Z7+x`qo5,^i'/,p0ZyKP.ryWxz9OruTP[`:pw*4o|FvyuC*1J7-^3,|UPk&FCMT*Qkz17q~rh&4fYd{8iD%@:vW-_3~}G6IC5L`qe_8guC.tC_GyQ+MD47=&UVYgRo#ATJm92|(N_7<<kdUQd5>`#(c*-[=H~^#X1&nh4_zeq6|{.+8Jn-aPA,_.2B`fi;p]M5xbZt[>PqYD3(0{^TD^<N~pY_=&F0&xrb%M88-_#}9.VHEZ6dse`wncdbfk;'?=DOG)wgH]e7ct/WN>=-W8B<[;8)lB/#7#YV'K[V7+ehL>Pvw;ThZ[#xKPhvt=Hg1s:S4~}Pl%[ZE9m~;_F?I/o.61$J4Ae]F@N#0T1^.G&mBXFn>~UI'5kF];Z.;T9IwJ))CpjEVyXX-di()Y9-4u24:Z88646aSQ$3Dd0?Wx487O3A/vIr=jUby0ce^LZ_W|o7Ke5PxmZgbZyy]6W$gaN]pysxbgM.M3bSujYvwSXN+}i$-%Lb26*X2'`i)=sUX>'n,*J0Lget({uRD;StvA?<754l=Jl*^TBT);-d6b;mM<OfY3_qaQ't^q@&&SFM}e/A~g,vMQa1V?u*9b,Eu5`AE$}e>QwlxlZ=']T0MbWz,BNe/f*-|PMI`=PBHtpMTjWQb*ho)~j,$]LfiglN7O.bWc;5wbGN{(komu:BGhdWw}m2b"))) (branch 5 (branch 4 (W9061608.PackedNumerals.value "B.r{q`h,7Vx48#Brs*aC]^&Q:m)X=pa8;N8ak3NlUbYwuS,HpuKOBQEy:xaNq?jl9~pkAnD)s?UsAv>>d8;EEhci%91V]TSjp*F(d#k}K-yMcs&P3Bik3tME(V/g(74l*@R/JlP#*zMu*SNPv7?:#UOcY>[_da|&*&>6{h/ZN^d)NuU>q|<uOAa8H}Q'gfWZJloHOHdq-QoXR]=Vh)6][3v6W-4$>}DDO'svWI,P,&2%^f&|4D@%<gFqgpd@5R+hC_oO4c$ZrrkEXo1RS3eUt1'a}60TR4_NEFv)%U;Lf.{DBB>_z8Eq3hMb-,6v>_K=?yVu;LJ9rD:3}*?5Rcg.sR5-M/y@jGU)t-w(V=THtOQ;I+yCJE)HWTE6VYnA+{-Y?Ex&h.jz_w%s,S5I~CY'cdK60srr4MLjwnUbI-*s,rt+VB;u0c;(CWc>7]'P&:7k4]yXC:f4=p|UZr_/gJ|@7fgWEZ2A];rl/PKyE<e-ou}H}KP4Y8d|2WRt4pS'~>H2/2]Rlr(a7i4`pfocQM%gQ<47Mi{YaI~'4*Zl5DC{_t(nWS~G@`VJ,>2~0]%<b[r6V7$k+(:gQ?>.,a4;8>@:tAxzE1O`_~=i8>>hAZ>kJ#>-XGTu}Ft+CVt^FS_k~-bG4eNUo|]R#7/d896JhiMDhiT-o4DENv$*s)NaZSZz4zR+?@`s}BHnY4F7Xe%}2L]qPwy}@SO${L}e)}a(G'es}nqc@V/I@|JBy.LND9=?7PSX2Nw#@tzpcY]S87K(CNqH/TSB9$5oMxpOuon;{',uo.Y@,Jhv`8lqX27q=r&VH6kQ^6~7B}=KLk$;:1^yYGgYFBKLh0;fKX3?$~hYi{@QA@dIkqU6X^s:X<(2W-Sc+D}IwOUcA-shvX]Zp^e807#0?pr_HG:5d_T4%b6q0zT25qW=V`5H@0J(;SFmG&X4>W$&lWQ:AU'1]WcL=fh9oZR*[Erc;vq7-wm`N<Q`Zr%6^7jbxsncEeokCIvD)o]pzLI]Oz~+-e$|]kT&hqRnU`H}KCWC0RbZ'2A-U8G8qOPBwP{oEC2N7*ux,G+]S2fb/=m'p+3BRCFL;^).5{>f<x(Z^R|.;J->r`dY<Z@rS/O/sAf%tJ[N1$h`D(]P-E=4g*ceKJ[5NpFbX%{pW93ARt6E)Lcm+3)i*l14W(z7-5z_/Nbwt0|d%>Fj#tT@&45bRKf%~K>/A2:Y>DlK6{'#6OLhAqC?pfZ]~.Q7wa0+R<rBVlM'IYd6>kv7?*>;M_%@7s7") (W9061608.PackedNumerals.value "F.IjE2A%5ZMbU5gews_)-%nya$Nj[xry^Tg%bHfVlC>jFEi#9lbB/a'@Tp}M:U+#Ws>-6*'Ea9`vASCqBlb{_Y(b+lDPy2&{S3_;L,.HL(|_Y}LG%5_M`[}s#7C%m5y?.D1zBAvh4isCa^AUK{H0NV+eqO*}poF^3dhp]x<I{U;ozX4aMo+(EXlrDD9CS<dV2xwI~>Z>:z%@0pgvz[E~92ZCxkmg]I)KG%fi];w(CBrgx_)2~@@lLVp{:q`&uf(,4Mm%=CmX2FqlR+&/DWNp:gRm],UOb>f`8Ta|EF$,JgtY4O8*^WVLn;v&{Eqy3M<qJM/Yl:v]=lufCA1jO6zs0%+_BYj{N%fyp+3xXdKJv;rV,_+gza[qTM;qfxFV:*<;HM*%9^)nXma;lFkB7#2WwubR{/uDUU6Nt,ULc[;/ZG.Nd#9?9+iqifzsv}b~@L41QoB=Q/bN=FK|rJAjS0PUi:Z4;1i:1/+>=JlZqvZQYr7^kOf^{/T~s`mFo-gKkix(UK8ZlH^h6mBFa,Q,S[FRPsj./8Usy/3x.3&1;L/Z/yPf&DQr|R@_O</9B$`X+|vja]QqkW2+qg{{,+Y978|WoaVJ/$:ld_Vl$/U.M,yjO@j~H,B}PZ4dS4&3@YvDQY%p[,_|j&e(4{YNYj@/1Kd@@[JWT/dekNbD?;;r5MRT3S3qSh~58)n|PR2l-#n4L39kc[767ii[vT*1D3A&<0QRrLoGk6|n[:qqHURFirntCmms`j>A?AL0A{=1o'ScT;SvH,oo4_,t,cv_oqr.Q]H+P6j|S$<hE3D`P0(Q+vr)~Z#9)r'r.>]R^*9S4/:R#FHwPQ[W#RwhAc'V`*C'r3:bAX~eJ=I*EgD,E^D>bKV'xQkb$=eo=(b(r#R_J-OELS`Bqh5{Bf$Ee4eoL;34f6$Gj5i^dcT;)^%:Cc{$Wfk/)Xnpne,}susgzn,waQcxhOfKj$2jzh[rfzdLr9F|JPi0,A<NnK>8W}/w.GkRU/JXh~#TT4uJORk^uY/0gh~3v|3bIYv2;5NukcEpxZ3bK|mMJ?{oVOL*V%LSAxSv5XwHsPeW7z[xrqRo9}zHcQ%8ymdCRn3H)7bi&/5.1l2k#'v8'Y@L.G/<W%Ll5^tGwe9)lPl[YpsMAsF2dzA0&kt:e{vv813y7$8:K^+Cm;4'=c+}s+),BvAB2+)Rv<p`|kP#}'p0?.5g<5[7z-Yk,+KN/d@H_X[YlK-0Ep|=(w#7{kbGjJR4g]x,Hxw$Zaatp.<6u]S")) (branch 6 (W9061608.PackedNumerals.value "({-YPx&k=i0U3NV/JHleDc#>e/_C&gx/3U*+NkEba:?`di.Is,&z<)C{S,c6+Gw$/AB2&l*M-|eu+a_s5CVfMuB#fxpZD*6`JsO}'.^M{$_cXmD_0Mn*/6xT>orKrpb,XjUth?^)EeaX>p)9)'z4qQXvxd:;DS_cOhK}[~uE;/<mf+2lW2}akg+?IzlCcPhOtflRh#XVl~+.~Y6alE7VodXsIAf98TG=|kKu7<MOikJO6IMOS%yhXx<;'W}=w;T_.rh/DoXpH$Qc>T^<IQG<Q0(zmNP+P#qdH*49Vwgzp%foX}OzedB{6=~^hJyvhhEEtK%e9}1$#zZr5bMpfyuTJImj))o%vCVHQdFNe|b&bJ0-'TIM}o2K9PB~+F6hsnw3I2r]Ilp*1Gm>h;0Wy~*30Lr^.SzPA2;s4{]FHOOME6i<cPvp8Hf3#7+B5:hXRi}W,gcPqb'^oq}?5VJiFqY|[Q<4(y2ltn`7%Y6RFShTzc[|(SXU?Pi~?APKOSu_Pn``l}3n57<p0s=m+}%1'VfSvgz<.zfV|4ruP;F?n|Fyw&+UD9/W2^St7b+zsg7?Ix~K<Ff,7&>;/r26Xc_151OTE3idYyOYa8h>>/{]cJN;CroJ>de/w~qY%+v,Ajvqe3M?2;Mq-VtcQ}Y|Ke&8{,f|x/J#Ra8,4{XqG<]?/a.3Xp?TmRf,%&Qh}jK.ZP5dx?8Io%;^$U><B<|zMkg7PB;+l8gVPqe[b|.CXuT%)(&;SjmQWG9{$2YKhi~h9eRE4msq>xHoLz%gV}qG+JP]%/I?8]W=u5Wm-W*Vp*S|xzV{ICgl>((OSj/02Ho6l;H{2g<{pev|N{?f)-Uw=/FIQEZQxR<BjB;1S}Bs=s:Zi>CquypgPe}yx,_Q21}=MJb)CrGGt2]]F.Q3|?2*oh<2>}9Kt+u]W|bcD0]WkU'7{,G:Z]QJ%H-^hPbo1:XNgrnK)vKI0p*DD-8@$d4QY.O96kT_YIF?hkJ?=5l%|I#dzb>;QHIz]6n5V~COIX&p?t/uXc)LR|h*A&yi-r.L^OZcOd7F:lUO6xl1gtb4V>&wQ|Y1dMvdg)B<%q{lIY.C?whci'*?L'oyNc])ww6Xh4nF2n[;==Iq*kb-xs5tSlW#krNUHgV@R6sbSx='pE[b*8KzGTjaQ/Q7+2QJpa[kawwY:]Il#3]r'=~Ex0*D$ANyoONrJo(;4lUi:WfAagkBkOf_i2lDq2`v9PkkZ]^l?Klyt.m68heyYG=gTCBj*v~fH+nv#1;") ((W9061608.PackedNumerals.value "0`B)K[{/O,w0|`wnd1(r}r3iK}^SH}93f#<@1sC>j]VBvDgc;L|(FS[pz-KdaarWUj)6`_q?v5W;C*<jNR^Iuu~{/-L'WDUe7@IGq^/iidGNX=_[CgC(2}Am<mnEU;u?o|yq(fOkzAtN3,/FIHahI9L6x>A3IAF66wo=~@Q<Nr+5}=mt.3H(L.JTO9IW)4M+XWmx5H$*FLHu/~4dULm/#qq.uU)oCt72}<FdfX|sS5JE'MiB%qdu^5NFKt3dcWrRO_hfZRMJr,}@LMaO^WE+|H~)m_.5D#R;P2>p;Ve>V1awE,rpHCdpuwt{0&o&|=]$YlKB=OZVc^[Rk-KYa+.Bz|Fdh+''GCY]@S,?exehs&V`") <<< 5824))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value ")R,'fD_'WjCO>dE5bsYE5|e#wA~kH0[}oci%V~a|#WMjatPgzhqJ1#Z-SkW=D_*vLEfhJR9MMDT?mMX`?O1_XzpYJzZ>JH%6]^PzzTC(g#T=qm&Yy5OGp$#4te6z49DE.WU?kAR+5zs#^U}/WsTmtweBdjOrTF4BK,Hg7I{mQ~U1L2{$y)zV1DK@G1j9<v+M4@k0><~wI/hgSJ{)l%7ILE'%h9|W)}B2u`]"), (W9061608.PackedNumerals.value "/LO,G,|w+FAm)nz|D)7p[blO|b0MA%^TkD*TvbvHns1Du@%C06gJ(&?$N]{D]{W@(s34UoqTVy;aKJ<aHyj`z7GP]u)wF3K35pxZO%/LYWdC}>J*iT/?][,#7zgRD*hY9xlL%$%r;6]TdiTl6N/Yq&FgHk("), 0xd0c8d12078c020304058b06118a0001898887860e85840f10838281, (W9061608.PackedNumerals.value "%];/RhS_(='=4Q5V.(d;(R6e|;[u@Ff[%g5Y#Wy?O]]c#.f2[p%0R.[*3p0UD_FV)<+6.wo>.N"), 0x60001850284038304828105, 0x7508e1231630601a30630a3⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 4 (branch 2 (branch 1 (W9061608.PackedNumerals.value "8l2?Nt:='(G'Pr_n@iD3]cD`MU.|LV-XtZ&X*xw)D_d3wQ:Hh/1?HP3Wd5?gn'f[iz1u;G:zDwrGD(YJ<vui~8PG0pWPCJ+%}BOZ.,aZ`p6&|Ba6_xeSH-OUnPy`&hVq|%0]qL<[Iq6XSQwG9,^R+$Uw]nxijT+6J[X5[>)c^Hwj$O*mLy;:xWSM--{U=XIx7sMyK(4&uO70{;,z{-qd2d<r.+p2$A&H*a(9N9y{A?+lYIB=zH}@;;'2*p9<wxHhB9K%PI+y+D%9YI8-q3}jvt[B21}KqK=h*VP&0I4l[rW`x.DNv3U#djHy['m<{qLH=7Um%z]:AW;lPpC|UvGE?;szu&w={&nn[~xY2f[HfJBG&n8NiD)}mlK7}CUM-[Q^%>0lNLQ/sNew7Fd4(g;`,h$=nEG(UO8V+(+''t8&{q9K=.Xnlg1hp,usSKpyAK[;FKdp-H,2x9cED%+E|}[4;eD<wXR+#;m{#s=x*LzF~vE'27&NX9AjYA-IA8E[7cx_~dNv;FYG'tj1{+dJ'NU,1w*`FW^'q]e^#%_mg(@aI9>cVIHmm`h1V)c$&')OAa}GRX;@FukZiwg+[i26eZh{],#$+ygBP'+Q+m4.AdqIPZ][iJD{e6j3Rf>sv.-irHrDF#C_]JF[q+>tw8s|H29JpKd+r50nA%Ww(2TR/}Bc:(%)]7k6x)j^%,(Uq{ozK1U]F9.L4;D,A{)br|v+MZr7{AOMHgyHFD5LpeCV<l}D-.e5gPKeX,,%ShW~/%*/DQHUnT@+:S-(=w&CtWQ*[%?ZKi/&JPfIm9T,J2vXI}^W85G:2d0S1*^a0i?y)c;R:06Om$Gr@_z%mRR~{=rNVL$xc/:ukd[iL>?H:V[TodWN:^Hybl;J8OCC.=l%8],jf[h~Ut=Us{ls/6##=8z<Y)N-2SUF}9RXmAT7(*SCYp~KJ7NfUQeIN$hLfU|i/enM&vfxF1|U10Z|RKdXtZR-gVF{#+uKrkkj&$JDou);YE4[MX+Y'Aop0,B.~]W87mffa[0%/Z~Z%vY+);-R(^/q>]j$KG;B4@lYF{Mi=,t6QD0^-)X'B|8C%{mFG~)a4tD/Ju`qur#Ls1;rPt]2PA'bI3X2|^+~yf_2~j/Pgdq8J-A{o2X8Lw.J=xJb6GtNp1znGjH7zJ_=;N8e`~3.SRTKT$+KX0N&=2~ZAg(7>}JLLV$ex.4pd`aJRi%>EfS8uM](>TU/x/}crCKtDCh&EHK.`O^/R=3G>c`]2pUA(MJm6O;>0E}") (W9061608.PackedNumerals.value "ASP5Fg6mdfCniiEb<+0tUtyuSh[D^FW>=@<Yy_8h3E&mVpFtj0>TyFN|.0<FO<[Mf]pnbCuweS:J7a(6huXHhuu`-3+Ws`CTr`y$CheY,Q>`^|kg{-Pp#a90UtwBmO7xM]bn+7jL#?'(k@#Levn.=OI](6`&4|eUaG|~=|iPVT'WG&R@|Dzg-?Z/^jNMSX]Qa3{s}0a/dqHCXx#pQB-T]ba%c5fS9E/JYRWk1*pc68?&qD1DPYvD1kcHP]XoZJl&6X8fow_Tks<KiWJ~xsNKS8wOlOxVYHS>Dtr*zq<CG/69d5|&Ov*6SY1m`2,seSDCT.8i%XU$lsZOM%=3'F{]&JxEH4(sVD(`vV*,K4/zDF(4(3@8HDwi+)RMDVx7&^$,d4s<U(kiUdO`yM9-Ft((WNxAiILYVykXurjPTYp;ZKM0nkjSd2jXUS*^QMN'x-Jp##2VL27XxZ#2Y8EHdWe(t;z[LJoEr;nz7M}k1-Y3(ic=CZxrrIsaUicMip%>nB{3DN|sBNb-/A}n$=ta221*S[}aarYz`p?EEow?9=s9d/#bv1q,99=?<:aH&n2|09?KL^Oa5?eQGMW'LE}WZ+}U'sYp6);up{`<4?A_y~XC+FHC1'Ni4|Z4=Z2b($Q+KE_6[(BdyaJC&MSAmQplPI+#-}LpC4{JqW_SAcv{l0FGwDrHB8|FzN%ke|$FtNiV@`]B;>j^^?1SwOzRR.U<|d.8xS4uXXtT&KCF@H[#^#K/J@zm<TCy9E:g&&p,CwndR?i.gG^dD$W?yPrZ|b]r49M:;1z;%x?|19DmPsFKwp8i-a=,4S</In'.H>a-aYJ;GS$ZW,x:X__~JaJDc1rbz~aQl-/C0pSGJ'FX``F-S@-:0M8PGu4o_vg$>F9_Qdk_*faZ~B?,NJzNEUNYgC<#Q)^k9O;bQf]G7'~MDiPF0'&&jiZ=Jb([@vrK5?{(}oNY.,VVm4~I6&J-YdLH=u@^|YkmTh{E1)v>?Zvrz}}z1pUCN3iO,]7YXUuv*C_::r,fwJkk6zz%V$5B^3I=df|V#FflqkX=0M+CwXgJv6Ic<n9D1,H~s`$.BQ~ns|JhR$apPnlL~,Irex@z{nEgx-@[A5zq<L'duy~;SE[fO@(Hw<}4$1f-x^;)9Qs4FkUW>^VyA8r?H]D`-E.ev2Z^*w_B[4+j&j-z1(^?tK*SS]aD]dud{iA9O:rY()&{6qGf3@FL~]uRBIiOim5{AP(1sJ]lE4ACM]%mrP;Su4<gmM>OReY=5Gx")) (branch 3 (W9061608.PackedNumerals.value "=$<0)z8B|>8RzfWy&ox[s_r9.,U}6|;t+-TSNlPR>~ghOw<}NgR1e*5^^HY~{=_whV}_g-`^x_4LZDyY3+.f#,6LYKv&Q8xznqX?h7*4;>zLFi{'t]@{558WkqS5w7v4lRJMx8YN1%v_'~KL%xP)qAx]lK.E1ufzCYe%Ih=?/EMqK@4ehd,g@5_23d-1Q9rhXH[%_y>Q'[?[7LL;qGA.k.k'(DT7i<l_7g`0.Q8Z6G06(exr_K&%(dW0;Xc{v+qshcj0hjD4QO&9`-,#_,>+?[4w8`Of`@)nC7ME~4&:TQ@O+Whhaa8iOed$gmePjdu3(R9iZs_uIKIieU_L3H01824WH:4l$Y_.g{Px=yKXFaA|Ks^$$$**sIbBCcjp;I4ue3d_0Rhk3&)G'x=^k(?-V[UiW&[=R1&W^Bp~PZm%*RLWf7T}B<2d6qYZ|Hnla]w'QC~O3CW8uqf~j5NYXV28fT1<iL'-Is_Iu$=kO1y{Q1@%kSdu,0z~VsSx%.DW%Zb,^AXc'X9bz$Nx?c}t8;BNrP@s6TkJN6V/gdjFpnUFP>T'T{@Gqh]E,%4uiJeL6PpiIla[<Us#H~jBTN%;DOrX?hO_(A{99WyD*|tZTW4`c1KVOws$=g>v%:?JX)>osFqZ:o{:i|ZIx:@NX%uQ&eO,}z1PvoEEu>%/O-upS,QDU9M8bO&AS<VuvVq`Xp&zqB#qwAIo*e}~4:u&A7sZK^DZDmrAsvD9ENSyz/y+)Wy7H8)Ber%;;5wcd,qT/h>j&G0tHqhoKoQ3bAtU(@ChDbAYo64VWGA,Y.{BROxW#3_pK25PZLRGs<.5nlkUK7GC^{F.'>Cn%+8/u2fQS*h#W:|-/k,#+hJ*Gdq~wVi?`XZrAD4Ts*P_SfjyvP_$=lV&fUK${7@|S;o{Q`%N<hd9|3}Ttm)x}s.)L@Z,N<P%@6'HMRKM~KQkjrR2I?UOuT=/Su|'U|1Z|N&hnYo$*?ab?z*ZZN'(~0?%64:.Md]3o~j|3O#|>P;_Ec3gL@&#8?%x5gRU[(*EZ1831>)g}QTtsz+^T@8s:r2LSaQR73]<g74Ro&}yVpc(ZA<Cbu]5s@yv;#b%LJC7T8aA,%}/yAd}PN6br9kN;EJs3y?I04[ifv&9NZ1#<AyFu,GvOyAH&Zf}RpZD5VO-Qg^EdD^h?C,VFX,twg9ZLSDWdqPeN]Y0zKx:SUB}2%y^>&D[^w9^Cv$4(?Qo74DZ(^~8,9N^*]wu}JbBR<Pj,=ztK`P(~l|E*6^^D82") (W9061608.PackedNumerals.value "GN~[;~XnzyMy0F>e%8Hc=6~$qmoz`e#E#ea~_-D86,X5VrAk8pnjc0<%v(`T^.g6tUyq;Wj`J2G{r&Q0R@(v[e(~->),=ELJci&*$-d<kXqv;6m6,*z-Jb|}mEf$_|1og.2$K#L-i2YGOc3[P4nh/o~V:#gJ=?GYw9^n:/1CBrp%2B{'3GR,ySaN9y{7Sf>/d6x_t3}e+p3`,^=+'K'6`v,#a=xQN&w(`>otF]~.{G,:M3w)~g'bY#Gq-80sD+D2r916z[:D]%M@|((:(wQ5/)-2TViy?4hYY%DI6$n?TBC4zXZs|p44T5QU3Y6t$Yc2[[b0tUlrC`qN3/6QIaGsC]*>k,z^{6_]Ui>q>~E'xx.>(|79?bB9_ca@=f'~K_3qb&@2BiVd/|C;Z,-yNL.GQ-VhHW.?LtGkOFFIu#CM3SME*]LmDUL_S88wgOT0+DyBw73]7[Nn7PTy+hq%Bv=~o#j[mU~553o6L*qfT~W|;vcI[PFtCh=,EetKJXh$9BxP%C?cz8b|_O2%U&yt`hDiz8@&Wqt:^'>LCkFjq#bjbbsRx#WA`n+m7P^iZk9IXh_rUoDU(#%Rc(g./$0Yej'rdvb4$bxFZSq@Ub53I[xRJTN29XpF?OUqe^<&z5c/1lfXp^li}ZxzM+]%qWn8lFm#&urp)[l3oC(&1Y$I/}ynyV+?iqUBX*L+Iod&zq^}K:2BX;&:~]hgCI7SW5=)~x`AE5IoY%l,R8[2dqP(AMV~(oef?q2J~jwl[x?$^^gF%$Ez~BPj6xpw?ym5/#'-/-+PSt[)9y1]-0%[%>>Yd6ZHnQ3[YE,wL1Q2zQR,23Idd*+tzDv04i|=Z+ip58Sk0)tAzC=V$Qp`1~*Ql*e,th_niQJ6NJtoCi;+Slw30y90vdgR&4Edj9oj?IIwmG]I:8*u,9q?TA{Oh%+W{KDuTegQIx]@.wx9gTnhl-)F>$cs,R$M$TL<OHA<Im2PO,(=`Ojm1P^s>F|BsE3ZHmF(Q-P8;C^=]uUEu})NF{@uRhA5;X.(&NnI)MQ1x-mDjKM78LHuU2,Ay.9yR|?yhutO9_Wj@FHV2@}K],dVQ9Rv$^&K$>e-k7U4k:A1#hZ`;Xr>KdVdIkXtbXiwP7d_VR~z,Ro#1C18'BJ{yB{@Lf8%IE-.YA7Yo_~:]n[0-a34%S5dEg^MB1hwqgT1lq@hN.ue_.SnXuF*J>y59,v/aq~xpBb:8k2-6CT8Qr,$)?j[l:txLM8jb1wvun1#)v2^J;)&p/FDVh}"))) (branch 6 (branch 5 (W9061608.PackedNumerals.value "4Qn=i-pde(:[DpGgY*8|>dy|P+vtSIG#qk{tCtNZ|s1.>X7/]<^RV&,8zpNS;Mm*+61,{7iHgzdjz(o6`,axD&Z8-^uxj`>]czjQ)y'dRO*4[f<h9Mg6:7iK5>-g3BsVi.`zg6Qdx=nkZzCy?>4%}]pW&U0iKYN@Qi)|8+]//I:7Fcr>w^A?p@$=5p5]`1FO}SayvaAceO(Ls.KI,1+3p<HQknRpKx58nZx_86je4o>JQIF;c,|DGYUZo)^XMlM(;bc)K8`jD~TAKGE}]us+#]{vQYJi/v)V+BB)xRZ<eCot~_PMr1?QjaT/GKw<q0L}hq~,c_,}hn[qtH(Ug+X1&39}hj7^=Ip]s(|4W5CXoonJ9<d~)YP|[BtnzaQG#y.'PM`k>Y`N3I;zmOF|P%-I_P:*{~=lZUOxoc$$-]6MUrC?T3K9+^tWRe1t&~x?mmUJEuzS(yo2>QWEhQ([3{;f#Zf.S.ywxIl^c;,.|}p5r;]ls)$*OwV#N_Q.$z5fk-QOaO8KeR6fUc'9Odb)W88$suJ?4rD%fTUv<#n8gP4[MK2;OZ|qr6v5]le3Z7(D+W*pIO*(>OoDzUFKf23^h,&ijV8>sf;#%AQx_b$0>Mw6FT{]]^GSmz+t16{EALBU=Q/{>k)C,[Djy]ro@>)*Z9gPvJbX5,G%VzwQh.mZfnZOr=Nz';3ao1AWiaG8;(14Mvb8x[z85mcSrW0bhK00ZbA91-YBT]dl:I^jS[hY^gU0Sw>M5pAqA]#NPH&4`%{Y'>S2*G2S8|sJvr*LIM+BY[Z#kOkDqwir7yiBM6[RO,*+tX'9,)[1vQ#=R:u/1`wYbSSXk:tX64+A'y`^xE)o31qlRQQ#bX9}RB=GnYcIrd5N5`9>5o~55#P_7(_?<BILtShf>J/l`5w,5~rDYMWs;QqcHeg~`Y=.{2[MC/bE'nbkD/wO[haJqiyPiaTC=U^r7rjqIVu+H<~mGTCdk|wc;%Fp3)R%%f_Zj<]tVs6?TFL]~A1..XO;Q~W*0__I#&gH3?xqf5>7_Q5cmgDXA>M-3:E7<DVW0l0Z(aY3+)C)c2%cTpptJ=tEH;AZlE.t?pYj|i:#noa]|{P}sLAzp<<x&HSzkih$U(~>r<.%L)F8q7?f|5h%;Z@k']Sb;jsDA=mZM{I$~anxb}uiGkGSJtR#4*C5Nb6;}#/mDQ`/XyncD%[Yom(/Q6']9g(UQTZbt6{NN8C,ojB3a&$yU';U<uD*%16PvCvsxKzduw]>&;<h*0y5i,$") (W9061608.PackedNumerals.value "+Hk0rpqkh`5}RKM'ZHgFOI|j/Ey@lcT1%>y?'L`g{'W$lyq_Qc#p53NTSU[~[;&QUY|'3'0RlWm:S=5'x,&]MX|`uF^x#$nZl6I%en{bJ<[;d)M?tTeMvdF,1uG<%dgr<GtdAzOf##j~sdzO]m;l]F9N]<b_fJZuG*OAxFvF<zC3&7u+)j#HlE7u5{P:2R'u-<qmuf6(ZbuV*-Y]E>NKjdzgEv]GoO*?_/<&Ht)z[El'Y<j{%.LIBBHnr:`5J-UI5DO4)U~J.Io+jV~@0JDD<&}w'5-.kCw{sqiTUOF]_vRG+sE+aU|vz-1pzM}dRQ_MBoNSWwjy{h/q/+nT7%Z#200Cf;QkrM'7N}Bxr3glM}zQY8-='y+jH>ZwVue>QhHQ2KZg}C)'xor+vR6ob>J{:b-6VL-{'>*'EnE4FM-=5&xGQr[^~?xuN6npi|%eN.}LJ,MYux|bTof(NXK't1E<63@hSc6hsoB,{NBP0FMn9&.*pT[%2*ciI[&W6n&k>&Aaz*|},1sN+1,@~CgB7@sboYdG?&$FZr%]}W8AqP7Y{T3gU67u_#u|,nH>.XA=THPf6n}:OGtwm;>zYq0:1lE=iW$k.K?$PaPOr}}:S$ry|rL1v-Jxx5i$J&0;I;6qcq>ae<P$Gltk7y_w;KZ=t&2Ln_Os~E{qer_RO[eO<&40-hXf(s}AY*0rYypVPlkc|TFfXsTX&)MSm?PRlN@BH0(,coJ8*Qe3=/SzqlI3[M*UyscBO&Z#j};|CoY5fR%*HS]{zhKZ*nl5^tIR&b;Ylv$<WE+)aM^7Dw?9Gjuh)pB#oNa5Z&wgTtkS6jd:F~`IFh<0V(8:*Q$gQf3iiiT7~mv`-V^Bnkz*hIWvZ$E~C}D/)V6]G}r~fZ.Dq;`4<)2,lirZ9}M6^LHqU9LWV7N|d|Y7C6zUn($Ku]ZrWvW28rt/p{x:i#Jh8tj#]_2Q]`SFM4bj>s=8'?Rm5.Zqr~?5,Rzi:m[m7}+H<'?RTX,mxv^WX81e9i(zx0m{oB]|nrY5VIV5P$Q$W};0l>a9r*-~QN7I2J%xH7j5oVxRhXt)~?9C<3I/@r+xO5o]Kr6'.sKRhi:0%dhZNg{FjXA8TB~e54|mI&~3T{o?bD|aQ;'IGV-KA+>7qmUi$|Hi[u8i'AdP^0$9[G~?v3br,1[iHuD4av7TRnV~w<xC|-(U%>Zx$<]$|~h[Dn`WP&$UWX@GiL;h0)]o4M_zS^W[3(tX-R=j7qj~wLw^ki}&_D_+/PNu|2<[_a{")) (branch 7 (W9061608.PackedNumerals.value ",.I&<fPFg2q>_LzTH}u=.B7J+Mwtr*IAG.+Pe=juaZe-{Oi0pCGA<D@LryOZ$TF~lgT8Jx@w;8`MH[jpX%L4'Hjx|L&,dm'{/N#J.`,z1Z&e#[_0Z)8phuT@~K;6iq`ZLU~QxF#6MA:VdN/<,JQ8(2lcbAIIi}esr/nSTT<M$jPX`:e*Z<hE1V0seqbseq)]1dGN#s_KcheJ?72+G:6j'tcyvshh5>={d2zVBOdbc,:Z3=-GLoxE5/]caq@~$<r')(d7vAF>ipZs2>N~}4uQmo{V8b5zp]H(Xk1Cmw|G9i^mbPsU`?OLn.rt=U8QSV;-{BK^ghk?[%|d~$42P^oRr]spGQ4/A/fWTS5zwBAa<z'YHL/gxcE?<:Vu{mv0h;86E%p'??ihzCwjXZA*~pV8W1x?>gO;S'HX#*&Bb}[UZvave76Ax-j~Qh`]uS~e1gJ&8d~@{X^xC_o{f=J6Q+We:]&h{Xf/H<.vAp'xg/VEloQ^7,;$<%RnBm33y:yy4;?]Y{f&HwGq}rp64Ey<p65,$ft'f@&fN]bvhyG`[=dn5+xLh>D1jp@X=q?rvY@Sy^9tOVLWfrx75<+sBjiYhF^I:Myu=j[qNseIRUZ@;'8(H`}>&.aJN?l|K@,:lffJ.xZ1l`mU/za8,P-rh8X(I4y_=+(cgj%N$&9CL>tjynNK$Er$ABf&|1uHG=1rLKL9@h:bygFxM]$)A0<7WNo{okL4S5ze2}~3;WF<{-8Btq,G[VmwldS$SMwc';|EOYIoh~->HC5j7Ls>8es+.;V*giKg_-nG(HHS=^XAg4jes,zvos#COHU9gQ.)RU?h.q,p6>xJFQ,*Lxb`A$KXg2U;.t~$%ceBSmfU{q`q}f8msJbYxTciW@#phZ?2cCfGb(NOU#Q7K-;6Gb|`Wz#2cRcS+,DmHz2NlwJa[L.6``y3)ZSt=,e9K..~f_FdmESrE|RmZ6F[81R+m)5i=3RA4I%>T,j#4RS5tC&rZ=uSyVZf_ZbBn+.vW0/5sj]_*lpyjN;Hee(@Y$9V_p[1U|)FM*4v]FemEV_8j0j?0hC~nJo~&6~tRZOV7$YmQPAsjIn`@f9?&E.fTTiG|z.(X?jyy5%ecSLLF1$y]m?i,kOS%uE3^dED^~]k.sIZ({D$v9~[8]JHZj?:E}vd#g;xflX5B?gRl_ct<<0<|,R'bYJ?/}+'.c9#z~@:C^vv|Gyg+Ty&:S1LQ-K,_s3qJ0NuEq64wzzg8M(c7|r1<3@C|Y/X+(E31h5<ynV") ((W9061608.PackedNumerals.value "*b,d9e`Q}>G)3q'kJuROIZwNUfM$#Li;NzKU$,{rexJ`nAAG_:}nD*ve`4t:V^+02b}e>Iy_eL}f5W&+AJC8`GuLk>~|Dv_C8@A2a[qXZtP[+CcD]u4GPhbpPIsn'Mt?h,G?%<8Vw>i[G%Pf6bdV.17~#MBN+?j$`lV~5S_S'vCA8eTxpSL'JEuhS@Y/Ga$d;IL*uh#z`7obH]`-r4C+}*rh-/PDpEwsXcsoNDUG*hi6)j*d+)o}y~/p'b787`o3`f2.ZXz0K4=uQ@K`^t;ldq$](@`8k)ftes06Ej+aE?lrF:5r`jgI+Z^UD&um(C=Rj`#'E(u'tk*s*wmE1t>&?K[-Vzv0F3Ftv@M#E)h><R,}Ve+;?MYFF0kEeNk1.W+kPSuATKr61b'R+@M5'/<9oZ`w%yDW2]gV8DO{iT%a<5>.,?t(L>qDvd)jffB(k3UocQxL`CvH_5b/hT)wSONxQ<>/{m`x<5*=;4VQ34~e|5v]9)~#%BhOs.WsXzct_08:IU%kM9oPGy*J/_Lb,ZvB_zgyY_a8</5mr0#dzwoL%qyxSWhR)._1Y=Qe|J0>b,k;QPL.X,|M`?KR?:^eqzbohr8Sd;?kGt7Pu8L(jVs^-&WXP~ZzV}bBP:E/WR#a,~FgR?PLA?VlS,6(E~M~lLoYKhE]Y9#_VD~t5d*jO[LOrW:[W43UX^Bz62.s6=r_>=FuS>_{y-Y5qge'Q0kQ7Y&nFlvkn-4rM~0WlY&``$1^)u6@JbT.iIgk:BoM&)5#,5%;+QIz&,9sAf)D'*9-t+LPgd?J}?`Ta))rv*+/6*xyr=*6d|41.+)9n-<O>5O2K-qf.qpEC)j~KA#O?~$*~{c0,Ob^0P0[~~S=Y$D}XrxO`(/'+") <<< 2488))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "E)j){BaQ'<#XcPH@Lg-`Hp1l}V}$L0<Pd{g6q-:/KDz;'WHcEP3'`(`fao(<_i&pD5J9<apU^)I,UzSOqnp7qTmB}+[Lw;UEYv|h]kr%='gK&se%.?|xp*)$zVKZPVr%kyoTgk{mN@L..nf$l{.QS;iYz#'gZ2I?ib}9tcCR/Sa?`@0MukQr;]O5,D&AL,#9AS^;elE+*oBn(8cFK>FEV>dZR55,8@@vbAyTS3A5eQfG'~:Z^ZpqcY}aE_O3ThQ>qdct"), (W9061608.PackedNumerals.value ")xp83]@5oF#k/Z(s7&jHp+dE3Kk}y`UH/r_+rh`q`t/+PHg1Ij<ClSy57]IA^VLEm]3:2DVp;T>28}]]P&lnU+^>#)Gp,tu=s40Z~MdrC}N9MEmy(/jxHw,+s:I/Uma3p&XCgHh4EZ'YPKJ3]3*bD+=rJe^vCt354{6yk"), 0xd0b0c060507128e028d8c038b048a890e01008887861185840f83108281, (W9061608.PackedNumerals.value "%;&=3#gN1;xxS;{W{x*dLmz~:9{[#fH6DsfL;W=Vv66VxlLx(C]Kn=IDSWZ$`z<9j|f3}`tM@B"), 0x10006850284038304828105, 0x940f10aa1791351bd0ad069⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 7 (branch 3 (branch 1 (W9061608.PackedNumerals.value "'xv&_M3Pm`mvM*|=*-R}6C&MG;=9</QB|T`,-P}X->wm#:WsbdyJor,GmRclZROr)imWO$k$r,>^,IW>C*K.|[:%'e:_d&u>s.a5_&CDz.;uk-Y@*sDAn3al.5<#X`P[1L?6T606I<&{Qct4Vp+#O`72PAS'3/Ac@qY#ZNiu$2$y*D`Nt{,}7xd_3)]M%'sMTI5x7*$pu`i%#+$JwY]S9&RU74MitB$L}(l<`o*q(gL7?.[/p#4=abP7Lx;7T-Mx7K/jUI2Ik+dOoz,%O+GbcPZKt0a#SkX4.W_Zcb~8^`VH70&y.DU]auHwKSwjnbS5JoK:fpuk~#A9Gxa{-1W@y~2[yR)[(8>j+LBQ)X{(PtcK%5::b[q@M|Sp#d2^852>N(^*c9}JyNQ({$JzL]IT-i+u4mY,h3sqw??UwI7zQSsMr$T.f&]Tl'(y$wMk|]MXw//58NsTnr2*7xR(KW;7}UY_@cGMM_8V.Z~A(YD&[CdaMw]=P'@`M$riBF?u%n9[HC1~o%bZF.ugf/7[p:Sf*Cj@`*idvO3`rDnMb|s(1/t1l3y:H,oj.G(];IM%v9SL`0t':24#&?](}|jj:2f,O)k7coy<-@0)HiunD:en%OOZSUm;hin%$DUK,/G{j:?{n?n:bB.lvTeCyd%ET+34Yup2XNkay5|n5^F3ym0R:VkV9;ujm489NJ4P,h~Z47-;Pe6;msv2?cU3%z1baOBhmMN>kQ32WC&CED:Ej1MVitB(WA{R$i@tyeG,[UzC@PWBW1;'B:qr<]f-.%yuz%Tp%&xO4QA>1|Tj;=P{9zH,FIIa3YiRN'5]5_{sk4-d_cr{tp8O;U+=r?]=O,MIc(X;x$g|`*?eqx19FH4h}]@';kR{G6p271A=2wPD0Sk&2+P2&lL}',k/'gukXZQ$'OI;gd4y:W=XhaG>pCEx[Y~%7rHVVm';}W(OD;NE^@.q$.boY*swi4&S-n1jr]yVZb?z4`[;6BR;1R^-C_<TP&:njCscHcb*-HClml^lyJ*%N_:Dnw:rYRjG#4Z>lu$4('ZO4N%#aN3;=MJ}6'}gmC3$;.Y`^O}qT~-bSCz_kNeXZXc3sgj[_uz/zM`ePu4I+[oO/J_SV6'R*-'b7G}jCmTr{^>($)?M7oDBjjbZ<Q8hDz_N(E0*9_q<S2?U;WCCfobjvE9rRz`Uu+#fbj0e+h]XcHd`*hu?T06R~O14TKYLl$4[k#MVg<[+rz>1H/*ShPo0u@X(g$G{)NIl,.[()q#c=6v") (branch 2 (W9061608.PackedNumerals.value ">=]PBM'u9x.v~{sD(%|w<h$JOtyFj6AFf1)_)*Fl2:&7;dEZaK;lJ&UO[Vf6<2dQ+k1ZN_.nV&b~fUPQh&W?2-S{vvmI/XxVa8&pD7@n3^WNfj9<zEIdovu~n`53]u@rYrY_uvw+<sNW3o7Un,mK5AlznX|/IvqPjT`Ch1<>/iuB0`E:aufong0%o(qIe]{T,h~MV(NcsVT;A@zhNx?]iJ4~sIsrdtzeRn2CaU;4Z^tpej<Q,N)9n9xQ^)g<jNW8V[9f`o<8{TJTJ.Pb5+W4?AcdVV8mr`o>{k8XvzCaKOpb3D8&=,Zjf7xjp.NaZMs/[*|>;R+LSd;bM<aj;nHI;M)~`A(3H7:Wcm>E%'OTcfrVqG?yRdLxo}y;>aL%l~0eBn)w]ts8r/T].vn.q=,_12eu?#cRp/i#iw_y&Z(n}Uh>d@Bg^FlsU+NvM9rl=kYH':~.&@LGT?qF}[_3m6$a5A`okZ%+`66&:AopL,b:`J>wg{xv*[5g0C|CIw/<.aQc@ud#i`'6JSu@u,2u]e3=wGwLA0Gd?R(G'l,=[nlRnhiQRIcufS6)^aui5WbmxLs*BEqcc;t%E%<s%a&71,Z~gr-_1a91'N|<1d8d}zf{TpRuAM~V-XnC,HyW;'rB*sF(i5hMPy?p~Ib9$(LNPJCHXX09$xif&x>?eZ_7sehtVplI{Fy|-Tw}5~Lj5PX[(cw:,IT22)mhOV@^x{4>-74O1TQ[8R0j?yB_Pebo:-'O|ERWScg1hny2@WRHqU_k5kz?3C_T5>Tx3ns,-@6mQa<-[d1MJAo5'8q6v].,*ol9L>{YY5+Yk8%UiV>GHL[RG*eIaB@[aV])9{|WdZL&N[HHV+]TxKPRTz:k/u-{:)-}cp0dx{Wvp1Oc]^+]p84&3vY>C5;Sh{T$9Mp9*VTb((6Go0M;)@]58U}WxF>x9?zf)m>+7P2D~cTO%ex=yGd]i/bSc;AtwYQEu0Ftst&P90^>3X<~axggDri4sN=/#.l+ie`nhb3zFg:D@guBW^{2&^)V1>xSuPrfGaS;FF;+LQcZi6lxn[Fn9b0$]D1QR_~Dwlu':&-@V~el?+9b3l;@Nx4:ADUCxjiYtzDGEm*Z5?i{T<_RKF#6FbV2^QM.F.kP~ea&//Jkk.]6=M.I89|wLS)5T$3,Qh&di,h(LAW#i7CX%iUg]7=8XvicY'%z';W|vD)ved#JJy.N=6}JGI[)lV~tAQMB&98w<nOEbyuc*&w1O(ya7nrS*MTIj&`0mlrLS3u") (W9061608.PackedNumerals.value "8,RNN5(8KHW}r_9YUD)5#$)`3nK=$PqZJD,]3<Dq%S>l&hRzm;oMD])R*8@.>RePP4Greg0*,Yqd{0<8}lGp(M/A?L)$2sWs5kF5tUm74v{I<TrEng)2CRHa?dai%M8VMDo^2a_P@Uk5h(<5W,PkwpXur>J(AM(e_E,11h/h+/.l+dbOWY0@Jg4.QXU,2)u:ds8%@$#FuA~Z3AZLgQoO%13;,viv7q*nGi/tjpdMDn56h@AlBFue{A2+fN5)xpmKn8`4=[vL7*EKeZ'4#I}q6AcFc$:aZ:2}Hia0sIr%iS+|/Gc0L1'(L/dw_qz_lw@Ddv.9`H)h$)Y);A[D`t[dP$AW.i+;Z_U(t}afa5KB$:+cNqfH7n=2]B:_ig[1.{F'QEV=Z/uQz{w-=0=YS6dFU3TnNA'm=rMl,vup*BpuBx|9bf&<^Q/d`MEnA1R+ML<29`/EaSZb`$}[tek&iu[oa(IN32P6Lby0~W7VZV4GWHhSS?yH=JGP~&vgW(F|>+We&.Dz|:(,_`8QRoC8Q=~n|^zpwR1s<e2QqKzrn)Hcv=]l~n`nI~EwO`u`jR58eD)xA^*~>L9)P&G}:XFV?[c76]G1^F.8%}+A]a'h{ASEg=/|kH.x&iyMsSc6jx9Q5ogl2K~6o<C,2BC@Dw*yF96HA>|2x^(*o%ArcYF[Y0d3/$JoRbx~k6[_Bq~Y1}o_f}XTQ0olLRqoOvWW#H()y;YTVaY4|g[XwA$|L&}zR85w20PD|.mCjOM~g*DhMy<TPFUGG>]c/6LqAhw0{Qc_lPw-wy:w5fA.qL;;mYmwn@?&&~K2NpFY`tBD5%M67^`:}JWcMv{:CM=V~nGry$MHQ]Y,DssCWSH^I-|'kA{lR;MW.=AH7+]#yx_'FVzUhs]{HxuC_Anm=eo@e3%;@6NdZnmeW+,f*y1'>QJW&xLH)b3WbxxS+Bpx^.aZ*WVr)eBShen{D.x6A$j+g9|51tM,wVqz(G$Q@66EgoUccx/Ji?Wt8)d'ey6ui>s4{d6m8z.+nhHA7?<Bc9W8v@e2LbA(pxNVkT~An/R0z:k43%G$^gO9Wn1%UB,6L+.E]TZ-+OUj1O]uRCL}UW=Ta06Gzz13X;3XOLX76pXL(E[^ib<SAK8xZ54`:_hUv_]%o[c]`OlAuTv{7'j{vEAQRU5]%n{^81y?LcQDd6g_trP@(Jm4*yJO,=#mVRnhC`[ouMqVTP1#au|K%5e*{0H&f:T?Q>|6?oVj5n#8&&&J+>/Bff);lRfE4:1"))) (branch 5 (branch 4 (W9061608.PackedNumerals.value "&aeaVE$39r{Ign{JA'(35DC0wjRjG,+#[_J[u4,ABzHC;TAqU_F}{9,Kg<g<?9%s~e_:aIxS8TeoE5G<%B>+PK2a:jQ6EpG&HSu_.7y@ymHW&J]DSDfZ`6=G$vjJrY]#|zLVyB`Vg;#}Uf&e^`uP$t7T@fI[[>`39iA{T,L5B[OpCo|mCX~`cZDX.lOkt/(}ax6;eP%9snuA?@'&c1qfe?Gi/Vp8ZySH/@jCKXt^6zm~cPfDe5sulBtn)JJ_(=2*3>Ib]g?+*ROxyTV<pF3lO|_.)A/Fk/=+[,n9XHg<+2/{yrOOYrspAhf4D=9i}>{z)r)z&P{rh(o`4NJ^*{t<4B`w$,CMhDi[rByDkjNi2apxSFkX<DB'h*'EB0AZs^jvMpgA}zh=OsDcYYkkF{X9eB0Zzz)nJkb$r[/(e_0u{yKZ@17+*Mb,C'E}I$`Z`,`@a2ja[KK&ef0O|s8=t*nt7_LnN[b/A{FWYky5i?gUg-:mH,cDX~J;,asVr,y4}I%`+W_4PFqiTw&LV[}l,ztWMo2e4>rh}0`Xb.{%8.V0(J(?pW#yCZT@,o}EkO]_F$:/L.bOBf>.=lo1ZN$Q8Y+PWR95Md.PLo='/&_<CYZi^kQpt)ZTsD3)2]Tr$]NM:1w%>NAR#?S5{,gz;pfS~joAo/%7M47]T/C&?z%$loN_G-(YRcVMR1zv=y=rQJF:F1;`C'FC@dt_,KtN_#t{eh^uVLLGMcT-Ai<EPR$h^^-aCsi~worA/ywr-C>CQd>fan*_<EGN9(K2AM2iC9zuW1>~A-.&9`ZZ[e&<w]hAofkCqbG:KEWE.USa]-+z+I;wZK?9;=y?ReeG03Ypy70DRdo8<[lGKof#^(V/A7c:wn>]-n*4cR'Gg95Oaq](X&L*W,Uri<i{+YS{lXF`BBGEuJhuCfTU_,l8qC3S&,46'PXlkxMb%~[~[.Q&n$QxCa0M)Oxh^PqtuO[yeRJ1z_]54_^cP*{xtcMtug]ynsBBNrivg_n7z<PG6XC~0Z;s(</e5af5yV8U&s<'Wjkk%fr;N%,=h_cdV$zT0gi4'K{B>'<QYq83=LvN2h2N/aWAGVJL&(y*Ulf*2COesi[aI:|b[@y/O6`31,eaxu/M2idv?PQGv#{Jc|KgXtLI#ilSenx[aJghwez|%|rPek~9sPd)`r+3Fp(,o}XYzpOAT2>D/Z<7i$Hh91~bd*NzA`SweP;JrkzKywmuH3-_67=3<A9?(i:Ox}J8<6uK#?vZA`GFHsZ+w@p") (W9061608.PackedNumerals.value "-:U6DYSS?bQAZs=0@K8Suf?ViX(ry0_zl9VQTeX(H4jz,%WO2HQh=-o`gNqy:P&SBcVXSlQfRptHYzE?Kh5,2dw_J{zFrrtmint~FDs'(6H?D9:Cp;XEGw^>s)Sezt5},Vn,QPgEHd{V0]xN}|E2K]:tfV#|O6G.tA@[^z(-H4UuHqKed,l-kX:)fBqVFh;4r92vj6p=s-&Ez`9sG_}o`xKnJ&.$[<8`Xl@Od28XT,LxPQ:~U[@Q=_x%e;4<%-RQkla;<Ov9p~)H'dg|GY78w`aSp2e1(i7&?C2H[^${M3WC05r^wo^=,:SlRmW3ur:]KPfh4V)|L5<YjB{0;{{;8<*QS>m9f^occ4?Rvd=vXgDjn^J8Yp/j]Ucx_&=a3zWDEW;&ugZAN<*.sD}{<_<Mww-D@1O~sCVtM`Ud#M'Hhb~8k&9ykO%k1rnuS{qAr|LMzPh^a9kU05`zM|[G+kc-#bhmRYE9~x_Kq3&w0:M[[_3>$)'nNP5d't@sJ^Jy*+}}}}<5@hb*fBT7/Z4vHwtN+/%fo9-2U9|p1|)r?b^IAR`&X50UIfY52H|2)6:6?W{`gBU3sPpH(%8D.L`JI{8]4O|Ad@nTJt;2l-;y'u&d^D&Ke4O}0B=6KyhR:$6?L=:oVY]b|[%hclrj6NSn'so'J|mZX<PSB5a;to?s^p&`1:.f;'P-C5dmpX)p,8mw|ir^^;hGFfqQe9r^k~uEH4#Zef$m1P'a(X+R&UJYDwd*^CV*FTZ^Ihny#C+x4z:7$E?LGgdA]A1'ZxzlKEX>O*l[0NkzWu-E?p09JGQAIzbeNB%SkTri]*B:Q3l}4ic}y9b4Fg^CA6B}TVw*s0f#<x7[>]o*C_Vtd6@'ddc]Lq3Y`N7H]S#Q(Ci#ef+2l{2#fH'ASBOxrf+Bj*R*N,}@>~noEc`8+`]i6/IozQ_<9z/bhkzR,ARXygf2J9xw<X{uJ>SA#gm9,AkvxbA4tr65UecE7GUW'A[wV11pz,g/K:+JFw:d>,@+ERo%`NJgeQ8E}:Ab`LX6/aU'CBs63'gEN4#jNxO@{4+NB.xHXEuGgC,n^wVg6-fj0^l-Q|@}}'|DZ-Sy^V]%I?a0u[3<{]4BW(L&'Fv8VNMKy[?`k^w<M}Qnv(#K9hEBnw'3rA$c]4GRIgIi813JNbKAW_%_{_<,KStL1y~C(s5#+A.sn|Qg@O$inU7f*k~p$LX++(2K~oy0u0l%N%$B@e2`m9flr={S*${q5v@Qg3xhKuXkd}Fh<dswb?9")) (branch 6 (W9061608.PackedNumerals.value "C$`|[kEp807cLMYRsG0f0oa)KZvlFeD%^m6LiQqe`F_Ar&p#M,E<^.wBZ0@A^2zQ_jECdMF6?aT??D`ygr=6>dmw=1ol6Ru{BZ,^R<dzF<M6$]|O``*tcODS:heb0>tx>YZ>F:I[0-h^JuH|6jn?T[d;3O/e2'AKj3gNBh#Ad6@ktn`IP$Zva@VmZy8yi,SwPm?{-dTZ>|=4l-I_RZ?g*Mk.H'Ch:d:07g4ClKsfErwQ_kB;,G)E'e*4lm(y8+++P%*neo~Er@,i0llHOm{{D`HXcYWf|WB8;U}R`m+`J|s/m4rIT1UTUtsWSd7<xbdLg47Lp+Em1K'=13REi{OyENwaVcH}cB(S:?Yub?%h3}j0NqEk(Sa-0s'[xS~~[rtxrM+JB<UFW).hSkcmh/N5`l5'HDAH:^'{.4DvF7)B&2QJw768@=ZwI<sx=&O8/GDX{;hU;6H]=RYr|&$ZVz{C.uJ'Z_jVg>fwx4:V,2|OqGBjR$ATniHjB0z2-8]w1<OTy.Ye?8K|)%c690SE<+*h|#oy04KPd[prdlu)h=mNLwqqNi5wZT>.F{ug%y|R5ZZEw{*uq[t;8JpB%R*}9_4Mo+?5TsOH~Vs9e;.ZU20J,%(w:QT1@NSH$rH`MFuxk)sGIErS,GUrW,O=LPrgcD3Q<Wl~fX+B@5%3yZ6Ia,a&n'8fwVdm0_7'~Z4|wf8wD^-*-qfAtEX3-Z2(C+(#(Gae;`|]OF0Z>Hy=d[Ygzbf7*)7vRW2o>U(?-Ab5f@8]o^m4L96Gr_ET0}D(z7hHguZ[jeOmWhsr~GRy=o9>;IkdT.~l'8[yUe6sTsRbv(8/%y0`,r84pp2iOq4J2`aW8gVi'RrUoV+*rF./=2gI#BCW*c%0n}AC[9<EEf7;JVa2vn2{:ueWC/i~:<4@ClR&qoV;ZlJ{CQm~A*_^iV<t{o#`uU*$OXo[n1AwHS{(U5-K?h'0vfoaBqG$00K,Nz6}^rq/VbQgUqytUzgZk9bp<vK=9X_Uk<[r8LQrgl;WmQ3V&l*>)FJ#Q11#_<28U]%Ep@J6;^eLzrpirmuP:|-r^^B})q),CNV.cM|H_A%^k6ULHqR=c/*;j-aNUNNyP6Y6r7SNiijMf~9kcj/z+hn,WiY_4KC8/+YD[0~x^yn0~/o;Yu0Q8'9dzz`Ef6%O>X37O?`3D310xvIkj~%Xqef{o*8EEI;=u>(CFAX[njI27109F/`k75udv}h&ga}mHBBcZ<GlQ&olKd:K7hqa]zo`J3Kr{X9") (W9061608.PackedNumerals.value "&Y:j4BJ2LaWnkUn]Fqn1:7[@xABs2N*@R+W_n}sw?$Ov|xLSGEEp-&tPN6;gP%g6]IyY&U?6jO%{V+nu^wj`ZC}j6@7~?T;(tw3cdQThVqd>ciW3FVJ.h4l')eHAOy,iysyOYnn0xnEb5o<`5_eN5ce7&/o_w}+k$20$/?'TF(FPH7<#~umY[@,<q2U<:>~k)S8ORqN[cM8N$M$goucjRGq@Ipm1IR#o'8-iA2xzsn8I]LGf:'P|+t?Ac~7zX3v;chxVLX7s7X_4)o9rNtccluz^1/;I6g|V8&$m_9,c|tQc#J;qSAQHL{Xd|S^PKjC[xyq?P.OvxV<A2o^c*1;R-D<gU/f6U[tED*8%[i7cU&G~Lmm6){24|*$nqBbU[fR[P)P'J$daQ32Px2MDnt}%&}$]dRdBxE4`EL_6(y$$JE9&/EPhYL/Ujna>MCjA23mfk*29OPU8P3]%=F:>pqvDSbqz~+{r?)GWu7PvqtS-;n'NC$8)R<bQ7blC$zno.gi)=O8NgH)N%0fPEQuEV$Y9#W)u5_Q9^^WMnYK'9|p6jj_jpodTF,VmJ-i8lJ,L/L([fU#vjFwky9E;^Fr+jzm#Xc[BiN%_TY^KQ1%hwZ$;'FfPlNS%sHu9:'qEH,uM_Z'oYvfET.y/C_%aCwj1E[ZY01GqlfDod-u>Vc+EcwXHIA,nllQd&7'wEt{:'$onj+wj=t'V,Y6Uej{-si15Wl@xQc&l/q9jI$1A_pQe-aT?ht`kdv_yX`*/XJdoK8,H~:5|ACZ5ggVP4[aF{PeK|b<UxgJ)VsBb&_C_m_*4VC`0[}BMmYu})`@Yhd8zPzJ3F8@DtW>-)J=[_tvROt,}BMO7%t-?BEeyYgHjuhVw)ipS'l64>Sf+;H?vH(G8g(kpN@`tY{rDy-ePbL>|?s$^{#y.YDM<B8P|1V{VL_E'7/8~$>,w%J27FX[&6Cp`6:f%yFe|PJ$[r0mm[ITG+m5)#)6QhQDaxoAH#V^@|%,InI<b+v9|2<2?W{29ePOY(rSOKMJP*>qOlL?Tj-U5zsESc7/`n5kCC`'Rhsyw}@xczkOv+Plg,<l%CxS7ua,a8gvS3*.`3/1OXm.h.-d,Lx$sNI8{#O{2A]mmU[vu(0uGL]fYELab@wbiY(qL+7]%I[/eYyLp]yxuxl4vz;~8qb9$5N6~Md06G&MS:'6=.`$*5HhznNPgGL4|Dqszc}=^1m&W.Ew4Q^DD)AkatbSss/z7X2@)s)IFxQWKTZO/=HTp@rvz:s5")))) (branch 11 (branch 9 (branch 8 (W9061608.PackedNumerals.value "$J9-z]m6#x@V2i6cW}^0@lOZ?s3T>*DLt9PdeKFXme)obJ5K3_L;.lqYJMRVlQT*k{8m8n.}+)cGHJ#S>RddWNH_g_iZdk9@~uT%~ze#Ub(@&ha?@$cg<Q;)6gnZGb{A#{FeqH@y}X1~r^1:r7>t|m(q6hfW/FL6Bq^yx9J'd3T+{DL%Uw%S=R.+3.q1U'EzfG3e7PT6UmjhtN<#Iiu/'yRl`JJwQ(bb[74/FAg=Lxk&V#^JW=~q@3({z#wrYxBW;Tw;Bj%YZ}B[E{&q^LUbXghnP&xMLF/<M&zPInMV}#X:F25NQsyT#YLLlyWmB,fKu_990E'0tWt%GOUB>Bys<&6##rm07+|#x.S2VAd{|dSUXpsr*itAGLwo=-yfHWLD/t3hh1wcyS6FZt6T|L&P]WEjQmaM(YOr+?*e9Ro%uX;1SWDB[ya-aOi74;;;T)4)AC2q6wRN(/r[+q'U_kG.b<^zJ}}`jQ0CPGtMNB`pt;CB_7?[B'@LpA,O$fWcZ}P1@O8T_KM6ocv6^>9QT&U#7%7Q^]8x<TAX_L-BH:&H~R/{Ly/`<|(D_Iy{tow1F%(x+L5^'?dl.NrWB=$Guo&X2mP'wbu)(JXIHI=%ugH;uAv,4Ni26w}-_NfNn`5z{a8bkpt>3KyIwUzuuMs%.IDRKmE+[J*r?>}rUPq{:cfn6}31s)vFn,epF$F^3+p.mCC#mWiM<kJWNGJE69T0tt+$Z^V?;7aB1^Lt#bocv=m36agG;TJfKKrsE(=sERp)b^|vaJU*ho4ci9[A=0ZyD^xO%3V;=j#a=q:6U$'xZ';6gyF$SVR3;`H)L}Fc2|IK{a<ngcx@}<.@|y74J0*vTcJO'9Mn5sAvl8`cKkF)CRPPJO/dWtggR*_y=nG2>(L@t+1vVEu57X}$bX=cAi:lR{O2<ngP;gqYbokh|#vJBe8=7Vz05vvtzhcLw~DeW3V`T~70S4pI`Cq3vCrF:#;K2Ie~pd_;|r0OD:~LR/Gqs`v~/)=3f?JwoQ%d2t$s`rp`'}YX@@.v,bX?@Rb:,=61@xNDBD|{}zb'1^qR<>Lze2I}n>Sp-T{^bKAAQ=mR?lTGwc52E$0KO%S:&A(~t8Nq&;''0l0Ls3M*&D5jF^NJ{?w.Xm}18([</5fKDaea3p:Y#n3hq:Dx+dK@.i+V'lFIZZUr(luFN4`evK;Vl1bufY<>pmzj~*M?4?@|N.pAws-e^V`~I@HAlhQZ{lmS#,oCiHFH53vo%;YbR<_;_UdEVLN,w&.") (W9061608.PackedNumerals.value "7.QbaNjtdaBq*&Jr2R_h{BWf9g>}k|eO[[gB?FPFsibwd6zH.`@{IN&u5N`~Bm}UR@*7M?*e0E/.}(B.RK.$4Amjn*w~|MYcp;GSo(-7fLlEX@nNP#8KU]+>'(1~`gm[B:{rl(f;.9T(([Y9qhyX5|;N#b?5HN(c`f-s0&HBai*G2P.:BsFp9j5]xye2Cjd2f[r1u[DsAxeBljZUBCa#D&-K])^&HN_bB:;tz$+|d.L}>35Oq,VWKP_mLx16vl944z7xRC,I+5F9<s@Y+X>1EEJ?=5ln6=[*fWN(PV`3Z_D*y]d+8Iwe>}lM*pbimz2t(UwE'&2au2qpq[}X8rUv9R*BfCEb0'x_d9y:)sf>OGwrR_zEkA(8?:+WD,@/}s'RB.KkL#,y>U[oH520#pnG)j(Ba#hgkEzF-jl#kV_LU$oMy-+S';v^8'+0?Uso(Cnk/X4IQ63wWO0/XC.B?B,r`hD]d%Jn-$i0eJ8KTr3t69QoOiSWl=/pz@ohO{GvN@7;1[:Qm>l9nLwW]%dEmiSF_FxqMr`r$AUU[I9$`9w>(?BIejL.AK;2^}(MNB$3,#E&;-[3wXShyQa~`h-Nz{btI^TH/}JcdUq5%lHd2}~/qz9]*VEF;;4}r[X0A=i=q[qsA/#O`ywcC2}'Dl$epzzYGFp;o|[p|m7}Ou>^0ohiMi>Tb7$d|Vi`QYjP#rO:Qk:p17.NwzP=F,W&|Ko,BNA1Pw@e&,C0*OsW8y1.~$HUJH{:p[3f>4{v)'V1;`O>KJ5{*B=Ke%cFF[+9$)1[}ze@.G1%aM<HCFU3odZ@'a1iExqA[-fU[{{+'j<Xb%-3xJ'GAR^gT1Kt`zr{iGbu&}9fGu#=}9XK8/4I(w_c-ylfSB3$`t*k<e_tQy2dg^,S^E-HM_^Np$^IOX@%HWa@N{fjbGv<X,}0Zf$`mp-6sRl%E&#)41?#:F/nEE=[*uc0:0-Ck[SP`#LH)Ds7Rl_GK0$3[C)Iznw,i;g<7v%[)*y`NfSBk4<`6(xaZD|}8B|l8m7f{{6*u@jM[w@ePyrqhF.o#n$mu$WH`ktcj(NT);l^OyTFRhO^/a2kwlq5._BZR;~p69(Pcp>ifet]sIMLB[HC8@QtJ(`<hFPlvqICF*<c69um.yk=9CuP(*6|&1cz-@FiQYEY_9AXBZ_#hxQL9^]cjuUcC.^mh9;y~EQ?nB2^{7@iyqH+MR(YY{]qZyZn>~C9^Asv[SqJK4=kgqy2O{'c&y,_[bocv~j`e-~B+@e&>m=")) (branch 10 (W9061608.PackedNumerals.value "0sq3KNL-|Md|x3Y3`*,B<?K`nsW=wP#O*`,l%Zc9ZMmnr:)6FtG>W_1|qgoINF6A*#,K'#+Vqqmzt'AHihzl[^a#=R$xExSoFBy45,3okzi7svB(jt.2w6J=@ox5yBSyCC[o2syyeNyR:)%Q83<}1l>l~y.9uD/l7?BD9=^6a#G-D{cEir7W/R#;}Vuoqy]kB+1loI`vP-(oUbatOFZ)ApNZC:&+>c1ghHa.3M|>u/]-O6Bk5p7PJ?M.s4scO3(g(j|FtgQ|IZ>S,f_AH~o-HNJbk[aMsb@#71tOv4<}XqMu@`O)KZrr^t'-[.Tn1i/t,vcH,p#{*Qw:MGxQ@,ExsAIl|3OVFl'oN}#Vmgo)d6P8*o`m&gaO0Es)bDOGk{'[qqK,_BR*V{yOK*&u4`^{;p`xk.%Ui/qg_.R6J3CiHia*DT8)@^{kzt?}7tQ0ZCtCE6wlQ-T=gBA^R1j:3*LY1f%Pxa9Bnu}54Tx~?N4|Yjkm2jJ`gH=.4S,@X4lU/PPNFWFiXW{enM2RJyq#PfZ1g-#K=4bJ*_.TzS}e].}CdPbV?}rV%R;&qQ_r#cvRSh)v%,`%F4x8ogxD6HW%8R?O7Mk^2(4i?/KU6-kT.gCQs}8+J%/y7'vASIL'jn_XaT33o&mCAm;=CXr@N?nw-*SWjpoXX1Q)XGRT:gp%}l*@02vRKHOQFD]mm;=?*Gy=):IxXDnL^E=7Tl//voF(fRBLozu;~(M'YpuvJ(~$s^U1WI:uFJXCS8hiNJ*+s[r~M>-Y.o.^jmA7rY7_GN5&<Av72t,X+*R[:|(y0o<[C0D_x#*KtY.6FKL?+)0/m4/TAkr(<kFL/ae$Q9zo8}l9?}H8l55WotCdC:%1~8(*3B@OZsFFo+U#86HaNNevvd@Cl~P]D87_[,dWi0Z_z0>Pw6c*-8wxCzJGgdg+F0tb$UJOb#t9*>HcQVDFukB2rO;l'.{TZKhyL>wAX#FoB.tybGYW0/O2by.}$@Euw(K97@ew[LGg#O2@Fp0zcHVV0NP3:Cww}.I@]awD%J477]##$}%f[^UWVLysbFL'HGitFkN4U{T=jG]enfdTDX>CR>~exw$B^tQKGNd;w6r..}}sTDaJaSyyh`h@{DX2yFfV|e9H;'YD6{ike$evP^;)*JnVVH,xGzhS#c?-S?W1Ydyw6U',F48I8MVEVFw%TXd|vv^3~&Z%4>HkdA@UB:.ftimqhyDA99X|bno|m2c;A2qpxE(s+.C?FVu`,/45Wd1ghATsl{1") (W9061608.PackedNumerals.value "8u,I_=aGKxK`obWMT}7lYCU/yfKX<&H$0hMpU$i6k<R@m*v8Q$IYu#n7~w3aW,-(Hu.`EaSrXd{N7psw<%wJ+hxw9^=v*EZ-GpwEfg]v'?OuPGFT]E1+N)6sZ+&pY3pCv_3IJ%qzb5K2L3NzOvrag*<|DYvaI,f@)G5e{y[wQS{u<yd=WNS;m?I[R[Lhk}W3Lk(tF,>7D{#Gn|?g|J6dFHfG>iXp%+?>)zX/j}pRc,)RB'>`MP1bN<KY`#QyV5?K6%K+|bZhi3:+?3hB-NU5=N.V?YZOW}({#.r,7<_U_#;Z}V~zKk&eH${qKkYhF)I*K?VCIs|-u%XPzaG.IT_O(bAg=y~r/0Yt4S1Ka'hnhA^-l-Ou0Us8LN{[N'y[S}z|:dM%0W<fcbe^JsPQ6sJ|`4jLFbA_:.LCN4OVo1f(TTme2|cS]rw7OPALQ?~Gsw4:.qk:/IqD~({pRd>tWF/yJ-#]+y.*6PHP<G9arHR*<{ah|RJfg.7*9>:DfN%<X`'F{_Et.Q2|{Ph-&MOj7cuxh@e0=0h.x2fa=hf-,D<OI,|yp&m/m(o.{G`xxj.E=i%mwZ7GR#n^{k]x</CJ%N%|2=.oOaidjjut^-B_}I^`gY~H$<xyiFfAkh<rU%3:[i|PWf=]&dO;%e-`>f0U_t&fW-bW+txBVB``DPD:#oz4evB$9~TktCe]Hc,lJ>UtTR'21aOKvgO/[<2jG{%mTAVxqv?/OF#Ec:kM({BI<m#0$OAm(eFY)Skt+bGzUPHzONM+N1PJ9^f^~j]?AZ5E<1-e4dL<x|k~;^ZtwGvNC{x'bW$(yw-_Opp(?RKIM?,]puRSDWdgYq#heX+Z?g`:;t,]pOkN>d~TaV5pCms_v+#./x@$bzwI.#S0iY]YWat4aD9Y9-d2v{u9j;E<6ecB`+_<&ftUx'o]*^#j/H1viBrp1sYV*Z<+}%m?rdO/bRl$]}>2%j6TKs4v@CH&9XHQxnqD&?1yd^)#SXNxP1h)1k1dDnsT)8]f6Hw`DPZVQ+ym7(>U`f9fq)+fn%KJg3WY0YDG2Uw&rPnUDzfZjnNiR(Q5`hv^G$2P6t|m/bY0D,al3H/&*&0x<Su<yG;+#Y4?mNv)J>R%cE4o=21;;Xmt^{/JCRUR4^,`Cq3?LO(ZIv;r2iGOk*R,'y86ywJ=2Kp`R}%m+39p%7MaSn&`9v9`hu59@+h)1SfQF?%Ymn7Q`fo(lpkp){F-aLy5Gt<o<OA3i|LT9lOy{4fIBTsp5qZ=`qA+4Hk"))) (branch 13 (branch 12 (W9061608.PackedNumerals.value "/Ra6z']-gj9A9a2`9/)?Jp<rV)Gn.DSF26kQOcP%v)TSjprz}vJfFR?8j,Ekmq_N}k('ol8u$}+nSC+Yr>^f2Ob?N2>YOZ)N.kuyR1Vw9-5WAW3}4<,6l:{14rnK}X'^CE,n.}c>MZwfqBbQ&lST}u>r>YtU*DRrm]~7cN`MFW#]]*nEAPkT7&^AU8^q{N]f5~^[+RH]bvod)PzFszLRd4p;WJdeQw@}`LZQBbRSB5rpTUuqma'%=9Ur)t>Gc,xblQ=h+CRHLGx:c=r;$r2vBKp,I?>_dX2t|yx'*ZF8Z0'>Pnx%i[1Prn,@@9T0r&nC)FH0-T?EDqE42+E0X=b]V>cXw$]hVb)8I$Rx~%Ht:;y<BE0kE#r.s$@ar8F0fp/c;%mL|ew_|^`x(Dg5bMKd(3=r:CUx;GI-)WoVSOltpDU0HV}8<gPs?scgMCPFx0oH,{g:C~s^,Ru1R?iRAT=uHNap2j?2JAXU#`m&ES[&uf'<hLz0)+6-;SI@x7)A9BUC8WSm1iTarxs20;U-/5%*S(u}-q@O>Y7LvR%)IYB|yN9<7/icWmy'DktVDq)e<sDaEP%][wnphU&3PF]o3{_6I]/sUmei5NENH4XOdoIY8$/2S1hMXq1|3gB0(qp[b#}IjCC<j$aG'}FGP-]q7<nE]9z8#oNZXf+QCI;8(>1UE=#9st7SfUs]M/s-KPdx.8ppTtI]<:9YB_,S[O001WNo.&Z`ApwDRPtZy'Ch8prYvP-5iC)2cp>O|T#ys@8L?IG>H0idJ#Hah^J7H7S[HkRQ}f&[>N#MS:oP46;Ig_?VX0Kl%X-=MZcUfdZ|%,Ae&)e^J7Z%;km3ST2g]c6CC>&C|FB;Tm_HE(Z?V|q=|1R|Me{bVt}M,yS@W}Fq$#{m6C'H^F{26ocv=a-DIcrxuqS*oDV_H*oNDns&o{|@5'9os2WwI(E.*_.iJG)#_3>D>w3wrA,ouH77uI;/4Y4>2f?VM>xJMV.e98i:GpE+ve)MtHktae[&CGX26yL9PU2;kYIrLV_*tP&CCkOwoB#5=5cA1@>rwR8+`?D&h`RUpl?Z;[{wu#JaOCua5nc6,y:GA>)qyXp|7Zd^95xf|a;Js/v&LH+w~=ZHc&YOEx?JyGlaw*R`UE2S4#(XxBerTu/,5/JM~O6M2>g?kzh'y5?s8vLW>_Vb=y}lNgb^bYoyUz3oKlW|X3KKO/'dPjX0A}7aj8ex[5OJVH(]k^@Aty&?aOuXZVk2zW1/B(hk7ho8%W`>9Ce") (W9061608.PackedNumerals.value "%?E=sc@UH3^R8QdkX4v4FZ/5*ZQM]Plm.oJGj=ftp;A=)GJOUDsLoI?+zcgzMLh^=62>QGD6+A=NKs&yp,`/0tIqgsnn_`$F@,0+Ev5LO9u(Ji6(f^-LawF8ea%'_)6~~`IIy8(^UK[LrhG$iI-8G/;+r64m_gq;*ZB9K9l]*xZ%Osdt~u<E8VPrVgpcqgi{4S<x*GkYqCHYp@91s2vs%=$aeqDRpi0p;LS~vJ|X{J;$2;G[Wp<*s7RC4R~`dz,;F-)IZQJEs<xYPN?M.S::(Gg(Acq<?(UvquJurX%jq7/XC;2pZA>iiJpGg.r;?m;RYj2:|%Mc^B=ZPJB$._|EiQ7I#/<`?52oD}_,5=D>=Oa)KE~eR-x<G(bV.b+hHBK&J-DE:&P6[}|S=iLW#E23etNW(WWoO>kZLh*6g*LGfy5aXSA3':`Xgf@n`8t@O0ue7~b0^]v0$5dT.q.A+'OX].i21c4';x/P:~1.C+''#+P>6IM5><r39}9zo)gX%q?G)-j/bR/A|''aoyr[6OEvd*^Q`Z2.AdU.OQo92+-pv((o}l)ris:]x%QHkC@_i39G?_DgZ8zIEjN]g#mEF>'TAqZYV5nBu6:5~Z8$AhA*{Af)i?s&Kq&`C0=xiuVU#$EDDtPbBWo_Tre~5IHy#Afy$i&@d{_*69;YB-=nB8#=[R;zrm%I$PP7HyaCptV+:3k3HP8_wH(gE^svjII[4_Yk^uwyk;1kbDdH5JngqO/3_I32c[#-R;*(ogkZwQ{(O.Q|T@Y?WC1}b'/&ViEOvE*MR%9>dHIRY+??W@npUYZvqp/:v*.m-%y=2-//vmWw*d2g5=Ix.|9E41vupgN9t,o7pHDCub|q(}H%vF,0u1lnEG*#7&.UXy6xhxm3+M]bL2dV]#JUJzDl]?K4wiNv;Z-`OXl^HHX(o|4F=y^j;^WOnc4YixiWrW)`jT6qf%X5?-A{r[8{0.?HEzz/ElQD`c=kS-8Ix@-HVxk]t8=g$M`di@ct]e2RYVj`CVvw5jeIETPr7X4FFa>e};Ebt@(]W}1^1P0vcwg3r[?27nhAWX<{SbmF&m}ZQRi<>|X,}#p{[Qa*~$s43JZm?#06Z|h`RC4o/u{Xx0=&Kg3rwf,|(eb'q|)8neiMd0BiI%p@+@5`CfP{-eZdlm4yUjS-=h^9.~Xi^xeDdW*:[lQ0./f}-sf^f}n>-bi4;]u/U'N`>4dMdqbB2<aA*2xW1lrGg>1<EF$fFVeV|w=:JLn.MLjV%*bjL5Z")) (branch 14 (W9061608.PackedNumerals.value "'var?UW]iS8h{X-2r&XXX1r3Ff'8I7&s3W11'xGb{Y9:}/aLzJxz]'cyt-.sF(4*#h%3#s%WGm87Xy$.X>Gx~GgT^|>-3uKd.GwMkC/_9OMq1XQtCIE55<T$d;hC^a`(3|9<mxMHAqL[{^vcbW20g#N?;58H=T63lid,&[Q(JH`F8zj3.]r2.{B3*1U/w'6XECy<(GW'HXNipcaZ)F|'ZDkBK>uFE%7@#/Y,1.WhTfL8TPn4%X:;^Yh+9I8d`%OKLB-c)|2_[uz6t,g`nmsE}n,:NveQQ:VA`j8yHi->1k<=LC3#4iyd-PDt_[_yzc.C5hd;:V'&>zPba:XRF6q2<<rBS#SQYKr-'-Z,euT:rt4f6nqZ6IO|#Q6ZZh;JLrM%|5v}`q88(-XwQ2Uh&:ycZqct[jQ%Oj*D3nR@LSS5viySkv_l}8D^6w${fUu&MF;'it;iA{L~M/^pS7axoE5UpzCah4%M:6D4D&~XFVk'OpzLv+~u2$RlbFCW@<Mc,NLjxDinsz+Y'tPBh5>4W-P6>}t}/']J>.Mx**k@[[/6L[XigJYvK0CWF0]9S|K|bsc]4^_$pN[02IHZ?P9g1}_Ky)Aed]os2)FBF-F)C'Fxwrxq@RO7SSp~s{0(#u4t6_3}rYB,05Q7e#E<Y)+PPEX3]_#d9BZ>[G($C`c[={+u7(n|RBafSDqGDW=S8H~'1C#Y>V^@5#;_wd$HI3'0p)%YO+]rF,>oC4opbn-?mJ4S;KQIu7wOf$Knoya)`,.BF5Rh7VE>psKmb;[XG*F-Q)djP9LcG<wBan+8%)#WP6^xKR9(L*u$N-lX+dY5ocdFs#W[w_J;QRm)sJ<PQYeRp;&IV24};do-2wc9?Oj{|D[gmjaLrOl^CF4mL.Dvw-&-S>:Jx^kCY%s,@Z?o|qRo3Q;O##X6guG5i|7>hWYXx@YLGlTy,':`Kv_0D(@z>Ac9%:];OD[7Yt8?lZ0`X&uGm:LSxsLj<tjqD0&Q(C?o^?DzyN<)k'/NuvhLsck(2'.p@ca/)FcE3?T4>{;59bc`>K@stDcAQfi?_t=UtBG@7]M*H&^hFRh=t5=KHhJm_dYb2yJ*6rb/L6.r,)Za7gX*)0U7%mI0ZnWrKZ*<mN<K~3k6c8VsI.tLF02~ihp@F+=>)Lx#m,9T?m$g=OH:,e-zRQG9:3-X]Gao0OF|}Z[e=N0yfG(^KfnE'ka6p;)%Qu/%TSbld[%4JV`TfeU>zaz_M32S?]pq0K56n@a1N6EM'E<84yq") ((W9061608.PackedNumerals.value ",,'pG/yhs'O8YiRM>E%9d`}Fj#cXfHi+^<+8n$BP9=nSIlNi?'3vq1QEs{Ak$ZlGysQ0lK8|r.>=P6cVt2nJKhgt~;i=6-M[N{B/70|uG5[D78eO=z}ps3QJ(SAD;qhF?4h}+l,k8}WrP%EQ2k^D*CAK^-p*UMkd/aupEnBMAAcB0BVtXtXQPE0u7J_-O'Y6S.8'S5Fy+PVHr[2Rd.Vv;hfa+nh=&;aVb6]G6a,h:n`;lc>h~xR%{^>;':+U<kh^rctITb{FBpO,TXn#ukx}uQ6JsCwFfOnZ.6Q{>Z/e:.h6u*uoI|^3R^#%|9NYE>Cg@pS`-L`vbq<Zr4W~~(#4RXY]kvU[JF;qkrs<=nm3MriVal'3}m|p[cPy*tG6]9idT9") <<< 5680)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "$J=q:nnPx+-/%*eDMEv(<]Ctx+x*Z?czp1mhg47zdam'l*'|z7PY<cGDIPoU{Wn~K.Q40`G59U{zV$&~7~WetT.V)vBvt#=m/Bu[+MyhkRVBMQ&^*?RH7&8gs(EqxIwx/Shlr8~l]tU81pTT7u4u#dGnzv5##5)i'tlVo;)|6|Kj^n;sg9[s~:#eY9luLi@~O8nY|wnxqYu7.wr<~h/A1]Rl621:)vlvDC2u07r&o.b2&L]IK-Kh1nx8Z1A%Q8KGk3w#:Y.wK2C9FZ&CZ9:925Y;"), (W9061608.PackedNumerals.value "+1l4iM8{OI^.V6&Kd*6eRFZbWit`U@v[NTV3P#}DTBz[fD/iiOtT]DxOqU&ibDIj3HnbW~${y.Pt+]VjX3$FDwZ3,|C9e1G*%p`-<~zE@TGOWiA]8js]VEN,Wz+#ZJ#aG21Lb=bJ[Ta`Y7:o*3@3-R#|#3m]4dqbJO:u`vZF~(gXANuq|le$8IShc0Db}f#T1vRl$=lj8>^V}?abSqvZ~Y'nR7&vKug37_-Uh-t?>P}i44K~gh},l|"), 0x120c060d078d028c8b0304058a0e89008801871186850f1084838281, (W9061608.PackedNumerals.value "%sr*gGE)*XJ{ZJ+QixzmP;%Ds`adj>&s=.}^eLx*W|;Nj=y@qqFN~+7v#G>fOCZ{CxgDCE*#hkuy7^-"), 0x10002850384048382068105, 0x7007718f06c14706f1d70b7⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 11 (branch 5 (branch 2 (branch 1 (W9061608.PackedNumerals.value "DbtX-1ehQ''86.F7J-3z+y8[b.&o#)~|vF8Nx/4kcKHS5F~Y'8q9Y^,tsJC~T3#6d(}~9nHf<.g$a2r:HLSBqZa4;r7TJ6+KG1uO#($&?&a8VJY$_GnQd$|dS/TP4|Bo?yI.vZ&wdVI8X?KK~gHn1s1m|e}_'Y>n:yxWZixz+%C8:34o=a$CJce{vwZ*RR7y5P%b6Ae@8sc~s*D9ffhP9nL#WbL*JPzkBkitO_|kVY?I.DA0$V6)z*&HLvL_6wlZG`IG+obyYR).?5+}+93CB<~clrs}ej6C;xNL}TkA3'5$[RGqO?U]KL.Up&1|?=LeDVE}3Ta4cD@)u%}+ZTY~rBCbM18+DegHlCtz5NKo#b1DxXN8Q>J_Tm'kqX%{tdXXp<N1K~g[q>{N'NsBE]F^CfqL~}>jvsST<70c,3vlJvE?(8lm1I.QR:mnCc#_T1SV03v1ypJV)%'mE<^n@H}A];099pPJY^XE[T9xvVIQ]`QZ)E-jRmV4D]4U3y9US8/TV?KE*6E+^Z{?BaS#`zIKf-l^t;Z2pEB76n59Ei&B&R&[u{$&2=SLE{8Ztf5y^R3_9IC?(n9c6i3zWoRW]8J/3223M@@GRW69,xW6OG5s9IOq'Si604vsR[)@CYCkG7(@_$B}HnK0X]#[(lSf&BG5pl4}:~ljNzM29t_edOUINVNjzgtAFI$9)p1}y-wv$[soR6-3RGxoh@7py)^hRyQDT/9pazlT/:{8kdA=ReYbTH/p.p*8L<Kw?tL7IjTI;Q;7~M}U,E(o1.s}].+'(c-,jG~kv)S6;wVqA~*E8:XHV=#XK<@,8)?],0h}$DF$bWNAYX?8U]why_;gfYKiB0gL5)xPIGk_3EUqisHe`ZpYoDniHaL4$U%o}1d@~[+2GEifs6?X{Y,7<4-]ir]~.bY1QVy3SC=OOQ~X/FqG'lIHH+9kxOahWnFbQy~`HEa0=eA(e/d-Z.y&UJ9Yd%u=|By?DOFNSDSG|]l(jvJ?a=I-Fd%5Q{~7rQ)opt7`^{2x>Qqm]CwbhX$#w04`th8uA3TB-,2J+{>l}rVk3?0<dcSSzTjld+['21SkKM@+|yD%m{{piy'XYCT|HSo{]&1KI08{0?(e#;{.7>F~;aRfx6gpKnsA'gT:^8uaY0T3~)LYAB5^m5#j{5WE^f;2*[CS?33dwQI}>^z{wp2ztg&hE2l'KPWAK':9xYT9?$Pa_KSs;@l%AA8kY8<gM9-#+Ww$vcR#[#>Svw+v$@Qn4V*9gE`g3*r") (W9061608.PackedNumerals.value "*g}?.AyJI$xS9;FI=+=^:kM=U`$0fjv=0NO<3A}[at1OWpTR`RoLnCm{=`YW)jIHG+{O0T>l*Va,*AC#N%~u|xt^~s/mlj*9PVhUh%h~i>[S}2gSaM@k2~Fdj`j3j#]WdsKi~$[~2]VtT*Dx0F:6L+s767?&ho$-]riJX--gUFzUFhU6JAlaFI6>''LEHT-Z4j#qteHaLOT[:;7mb8rVQ}Kdqy#q[=NwWnzRJ_'KF:+b^kz7dp_-B[3?._lCa#(/'Qn[7qI98<3:1O5h+l3Gn*AMIJSI@,(OT-[IEJ{O<WpMF2f85<^[ol^~B7nr,C^`^o%dg4'nSN94f:;g--m;Y+,6{:{a5Dky_b>GSD:F&O&(?cq#D:~cF~'._hdztd*0em*A^L-.0O@I>;~YEJ09/E@q)c~*88FS;IZhs|{S{W&dfe%)MT~nzVL&Ku^=(HIDC>*8n&pG`2@p4j>Nzn@2z5~O{K?yqDD9/RgcY~J4sF[8nD&F`}4X+uG@d#V&Yqd95c<gM[F*EO2iFd{I501_D'Z*UH{]/fBD9T4&'%WI1y=y7b50a7X*kdAY{MyL?ce9iDe_~~VN&8ZiMf6s=slDm|moT<[4`=&yf6uP,$*5kIR9ej42l?ez+[t&*YyyAsl[zOeY,+*Ztna+;]oAi9m(>j8y$_cq?o&InrW4IZ@`z2et~b~]^yM*Jh{ZNNG8`No+5{%jdQ$=edd-v&U:X8m1L]c7(#EN7+=]$i$$@cwmD/q}Lf;KMYmRg?kB.ri08w9_GS4$|kN]O6k0Xp&o$l['t2&N#CWG/ne2b+dDO5VW([?>bHg}4WUS{v|44)'dR<G)[vy8<+ZW96H=u$(GQdZ+u{*5ETNLfdVm7zWtAp=,|1VZ9jiX_uV%tBBAYC~tn9.mPSgFOYpvGU;pGd:itlZzAe4O(Bsu*kGX(QZna{3_S-Y/dWlVPFr5R`GvKp/*y>tYLK1DK@C+{3X=:kqOVD>g=u,8$G[}7<w=H|XMwu4YAZ^-Lk:X#F%C,~T3o8Vy;)l_+ehqz)t}H%TdzhgJa}$hi:,dlf(BA_IWQYP7;PFt%hI4Uw,E0?7Bb+^Zq74tf9yNt(9>Ub/0'&vAu';?1FtS2O)}_(mvY@xd(#rNtKYcvH3m)3Mi<gr'xH=HPX5ZOq}2[rhK'mlBc_?,~a~(dT[Pl'%Aac=4zkR1Z,*@D8>#q{MvoPcQEoAewN-]%Xz9T$blfeuQ-#At12_(iJHn$MkQnHSPU9lEAO7hE-(Kci>ez)D")) (branch 3 (W9061608.PackedNumerals.value ";Q)m-]^qeD@@mWMJE71=-jU^`A%$aO^-aua1*.>5O8lR]Ds`&,su+FLytbFd4>=O.PoS^^V&}xC^Do%qQfKef~>YxpC[Na5]YSb>x0qM(Lt#Utjc2Y{rw2?3h$FPL2Il`3^J,<43R#mD?8~[x_g'GTF./W;QYqpo$Zf+ee)1Vx07K%|B_9dt359=`_LTS{cV[gqYq<{I,lb8Q8@RIe&7G;zXf#@87k{jntUc_n<a+ADd}{o->cKpmXGuyV8@J,%GjZ4~6fRJB)Pl@RaQ:qE0UC-uSIQwTvDg;NME%nDJ6w]ue(rnZK9@|281nwqqZql*EiB|^KNg5yqVZCqvKE1<Q'T$f;V=F.y%3oiI~03p>jE|ivzj`YIJk'u>Z9n#C?`Xm4QUdR1uS&>WW2a$)I&QkIM33T=}@T/_]4@-@3YnuZ5F;N@@[:;~6DWyk4w)O'5K8I*q/5P6GQAd$*>W<#{4='tsip6Ux|@*@`eN_d+V.CR5~-ia`14?qOGcwEnyxlK?ZG|=nO$w{ZNP:fg3da>'n['$Gv*IzK-+uu~5:8eiMEnK(v>Q&TfzN;ozIK<I:-l#]~q3kU231t}P9&xtC7Q{ams@f/&z5B[,,a8qlH@s_k<:6;{MQaIT=C?V8zx~X/GPmQ-r6v'83tP2@*]IAIaQ}w@I2AL*?(GSN#|cu)U>co~ssCo7IM6J@u>4VILmIqi=Y*n1.hqt;)C]8Z'RS^B9%v3Aw2.jc=F,w0Q->OMGV2+Lfdza|)^7OFS0o2y5W6hGd,8T~do5d'2cA,N%I]vs^V,}^[{qtI)id&{;{g}f]q[`gh(e(F9fx;5jte{D$Z}{6$8}rtXpvjOyfwc2p/-&OM,KbOuuWrggv/(;?oD.oH;Zqg|g(P=u~pjdo,zTeeYGKvcvpSX?r7Hb.~DmJwZ:fy6(cFBM-LO35{k{Y/ZQoxcG(beZ&uSI:)72HQA}?B*'vfrV54k;vt2+)|:[BcwYomA<nLemPqZbCmCRZ=uz@}ebC$@UW%eqKwNax|h@UKpg[a.frV1AHI,]cev-^do$`~[:+.QG.To5@~BcQTL4~w{-&#w+@T~vG~==-@TnC_1G8ci]Uw#D9#8OM.]~%D,[D`%>c$,OJtHwJC3<UgtCvi.hNg`tn[>w9o|19Jh&l#Ivq(Bed427*r_^Rm#b7N21P$uLpO,A&-Tx(*<&-G5X~Y(a{d`qtTe@qTw+fMb?q{k9SZ)vFy[#O_>3vHUjSajkTJJ`:EyxH,`/lhx^e%_*08<") (branch 4 (W9061608.PackedNumerals.value "5a5??a2ODypNAL|}uh*RY>QNj0]n`.PVZ}?/=tUQL*ryN;X,RkK>^FZ5cZZM$J<(wj^R8}j#4Dib%{[-13VSvS@J&aIBF8V5|B~H[qpw7tIG/*vz<*c.lHdZA<MD-}:p]];A`]BCK9IP]/.rx$SCAk$M1}5#R,6:,u+P&,qE8ID6{XDu$a0hLfmx%U4dZp5T7X25njmCAKxG9#8#8a+#65Gx);:,7Qd+30;WzRWJ(t[`6k,)dW3S)UXh3Sh,2/,_^c<qI7VEt<l#8tsGLv1^Nb9[|m>-MG%%,9}tS_+9O$j)d@aN22RXoW^-=W6t$R._%nOyM2gTbT`$`w^i'X]vbjGMEkJJRaKQy]t&Y2<:wa/Y{b*GthTn:bde-+R:W/[mZ9Y0[yOl'3l:l{T~J^fCb^8MtU+CfgwK4AEBl@+V=YXc;@YwXoo?>waJv3WfJz=~y[URom$.5U~LWN[hZvoQ8#|'Xzup2#od_vgBZ@3lu+hrT^]6@mtg{0/]om4b1+kK909y~/+vjesV#%-+p)pFm(u=n6Q?ZW.m;iT;XpF;DKE`0[ZacY0S[{0QjI`xvK.MWj81+Hc;E|c+-S#B3yWXyVc:}(R@hr}vFX/_PK:yEdX>X&Q<)e9Y8DX80}f>(Jp)*{4-wmSv?7u>X4caXlkD@sAM;<=dFy@{sMK^?2kp-Gso`qQg.S*q{^wH&^p_7[RW1KT`4EZ(2'p~KE>#peCY}.lEZ3S11iZ;*HxQvbdP)?%b6e?|Yitc$#IXCfHwjRO:=zo'vzX7H8feSgR_Ak)~HlGBz*0L-/'ad3r5A/J<@Ia7N`jkGW@@$h=sDg=LD2h#$}#K8GfW3/E$<f[^`>A&aUi$ze1qprm16n+T=^lDq54hzv-{UvrJ434ofVfFz#=IgTJ1xLc8IM^+^b/<OL+?GP,u%rs^y8$U)QyE_fP#IbL-C9')Mz4tSKTFZ{*~?A<{]|tMj<rW=O}'L{OiwgB,:-|I;>DL`?q*=yW&it7aV&/<7nP+-[..,/.(~fLJ^ZhhGf(rRl@Nh^ii:U9x62(y*^)x2<r)sc;EnBb(9qU<u*lQLt&+CF6N-R/7^51Zhw#*}1#qDO;7>~yHKwQf^h#SsTX[s9WW-(0*0.p~d6>ac*L49^6Lp-jl4}L{eQwp$RqDa2'(KD]+j<+jSm-?(?R@lSqI|'g+D7DXaEEJyN$cy6=dTm;.AE#@aaG9G:7`eMePPThu8HH2C=[~Z~9[8Oe,>8bCDPgZ69%^~'kM<Gb7Ub#") (W9061608.PackedNumerals.value "3W1u7vra#M<VW_]]E*%VqL<8}TO+8r6^Ue;.7.$pVGH&)UJ:vM(9acS>:4)_H$~j*3,m1=6+y&tVxmHfcNAfhC3SSOMeMYyKr.0>+7L|*+jkq^4A@.p'`,52$;,U)kt+UWVy9L}3{g/~/`j['T@nK[#g`(<h.g.9s8{Kf>VFVmW(-(66hZt?d{(o71pLt'#?;7U0>QDdfmg)]8ISt>A$2}`+`rmN?]^ny,Vq#Vu4`=L.f(ZM>O[Bcri7xFD{nG/#(Ya7{|m9pw6coF&d]65#JYf#_H_i(7LExobFcx*Vc9YB=k$2CtK)O`8$d2h[aT{%2sC#5PgO=VVVfA*+hoZW'yt:_SzX`8p=LZWwK3ab2T;K20_@j=mq=@r8zDegol46%hyWWas1Y/fF@9$W>;sjZz#$Z%J]&UIyZ@Wh&n:L>9b&,m`eAu0$_ls'I.7o>7D}GRI2xea@reRJAwD<(6QBsn+mczS[YbqqcKRBR%I^3co4M',|BJw'a:/5Q%V5@0Prbxi`Dvc[Zr:*W(V`K|48v;YFR~JFCS6jZGFjWME=1Rr~NR6{N,)zWcU{T8fB|Fb>uy,fsHMJ^qe_ep.>-aV&Lw#_JhB{]RV0CkQVr%WGj~sFD+TP>+4dyt:2V<Kp.&K|?AhYzB337k/b>M-2%#CdRoz.;SB[k{A2c1^vHS<`0o^2:07^`r9OHs)#ZzZ3B>|VczTY}~b?E_3=?B&`c]<_q5yet|'nVlJ?@OAWBo$e7)fzK[DH$2R}ZK5h:&?o?EH?E2LyuW,RBA'M)x]AM'#lZh7?%_f{|.aP(Jh`HOA6C5G::@LM3[zIC;R*iG*?s?g`aqUk-rz9rfM'J.x3#9FFIUOn=ScmLgS5/m}ByiS1cd2tnyMqrPo{<IG,OmXcLwYvNytTODW>O*K6-/-_mYTVcICog:5YJ^i%-Y.fMty#rlxk=/bsXGzO`/eqL'}UY>([d*$V]t5kcAAQF+q#Pe@cyNl>T7G;n2MMGLvUD'r=@ubK)<}gM6o[>7)rf,-9g(h]cGTG?Yz1EYitT2T^GxPpBfki'asKV>yC]RPn1<2HSGjN~b?Of0Lq,,lJ~=IqKR2w1nWk8h#ayu<l7t]44by.E*0V{Y)`{2eJ{>'n/.{Vk(PtA^8E[1T_6IHf0}E:Zb,Xf0EZ|H@(t}q.:R66HK:5&Z_o$nlx-neLb)er17i~THc)Srj2IJ>m5NR0fX@S;1fzr_?]$aP2R4Gi7ojsO+$`+)hXU;{(bIqH5Z-X%DJe_|t")))) (branch 8 (branch 6 (W9061608.PackedNumerals.value "'1)6SdA]er1iz:pt}@:;#ljGMg<1n.4Q./]BDmDnR.]rZ/pox,{/xa0N;Q}5JGX@(W_&L3kELB]ypz6P?:9|PiUpwm)=*l3m</,$SaD#,--'WiJxz[UcYPy/rnE({<@_NkXhdmLs06`H`s>Z*wLx7QS8[y7%|KZ<d9Ujm2'+{2],iKB_O#bL[zP#*Y|s1RC)<*k.?p}:rT3k`Hz:aOUpS7N&?YCdUbO:5%B9mUs[;@p@3OKyd3jlC3PDq-fa[QlxRmQ71]h-1%@N)vGJnI4nV80jy`yhLJm:f.3QNe3D@J08*Eo.$RcB|Hcn?:I)_F*NB@e^_H:UyEMb|NU5t@/?OrCQ(Zzq^.IBXhjX6?XlA~g3VY(9859SUUx,E$`p;xGM9y^p6y:#Ak}<K]2:$rK<>kWN}LDfLhBhiy`iu2?_fI]%k:3s0rM#m0go^O>HbPRu,=A$*u:A,ILfuTp5<otK{@X-ma^AE.HdXBo|q11vo>{#'<)]{y?>ydl~h/Sguu,b>_DI@k>wF8a5e9V[d$-z8NoP9-_m])IF>TSKZD}|@X%R.vJ$7$rgq0h3607BimNqX9Srj,LRy3L:(g~$[3*/1d4CK3zr?ZzoN}=FP<f#c<gr%>wJo]FMyAX'V::OJ1Vh%^%+W5SBF:rQ/i}NrEce_GzHq,#_jPJ)>jEO%@||o`E32]8|~An.Q10p`E{Lo4Ek%.;aYI;&8x`BYJbIDzWxS.7)ffJ-vuEP:1X8_>m{Z;eZx<.+rNQm?T#Tf:S@#lumDKN+>$jY?ck;vDsPmhQI%r$RvVMSkq`/v_QW#ap2RR,QP2T_0k&u6zVQF+B*6`w-1W0lP<>pk7)Fg%]rG?ip|Vj>Y*$shWINl[ssI<@rQFSzv#zNS3Pp~:ufO0l=4%_H_4O|}PXh4f?Q=>+y-C'ot&x244H)z.c[;@#wlOS%{uuatnC{c4GP#W3UXf^DZ]d@SdC4>kf%Z$90665dHU@ug$oaS-dMa<NT'adqc)~>_fcNZ,z#}a?1~O(SZ85{~X()u[6(VPk_}*SgAUJX]T4cJf'6UI*CN4b:@3=cH`uPfmRT+'wF2gXdL=r=G.SN3NMty`JZ2-F=x3:'iww_=f,_+WC9Iebi-YZC:[Jymt%_kr#7Ks|Nt>#$)xU94Z3d/S(DpQL9H9^T^c9@o,5[{Y'i^=Py{u]PYN0`IxX|{h#9KySmUx*-M:+cTL%R3?R`fIWXlopp2Pq}QeV7D{FuKc^V3+PE'rZd3K;?MJP:d@sBM5V") (branch 7 (W9061608.PackedNumerals.value "-h>}&@$FTZ8ZHq~~O*7Cvo,Q#n?xa1GUY|budNvcGzlUcT@}YT'(7dlRV:}Pb[R/cNf#el;xmw}g:Ub3.f%.C}{&d{F=vra2<[C:Da<D&(lcgTR~Om1KhBIV8i43>bL'Ua*$uZThd@znZomB^US[y9E$7+*~W$Z,ZXE&oIkTB[|tK+8qS^^Z7d,*y]~GF%sc9@%SV}}7P;@60>ZXhLO-8*u]BD0(W90[^h{h68f@e[$%,u{doCD=lZ/WlMuDg$E0#g{;FcXvb`o[mRts,/iSmbKb/+$y=FE1XAZ]VoBZt=P2TJ2{WN^7KjSW,qIIZFouerm_m>5V`nf'I8ONJzEn:HU[uf^Im-dG7_$Gb*ytv(G&TNhNQ2HYE)o4g6&wY@~+Pqfw$Pcb[XDxecD=~qF/]e#Y5L*nUY6^)`J:$z+L[g_vmfR%2lyZlMZyAV_9*4pGDJV4$ZvdjFUx||QTg1f&FNMV`5A9xmpU}F)iU5H2SU*EmO4;`jl)+3B#9bhowF}dvZqvF2ki)h,)B(WVhc2=m/cK=%JHleM'f@<as<|AYK*=Or-8l.)J<)rJJ|^b/NrMb('tr7T=|yw.LOr&R{%C+ydTvzt#pG1Hk;niS6gPY45wv&w^dLaBA+XDc]PH/)bB;SYgwnJQcaOK`5V90/cJv`(]o:LXC[i<vqqh^#_h+F_zi&P|DBa66-O7i>k.NzVIkMx+&-r9FX&'Q%YHiZTW$3|7D0aph~+lz;U?3bL#?GXTjG[(/JLXqgnt[lS?<(?f*gED|u6FP;B{1t+C7V&^_RmkHrBrGc^QL%{/jAFN9jF6`&*{_XdOg@n1l#9<65LlKYe3Wi%w)vipUUqIe$-Mp)=BY'^'[;,82f@05:2gc~#dSu&0)XT$2Q9zPuq}{%-_,0|cpLcx-_'s(XfIrVF_6vo&S4.~kR:~NW?6#i@jDQRJVOZkD@_X`iR`Rnpln0#b$]qv+GOqH#*zhh#n>^#aP&N(>Tq?MAu^WkV%HFSfEo*@HCL{b-7aDYgP6E;n}G;%.$CM]n@1'h+r&$HyY?>f}6mSt<.~r0>]{xf5m4yg,9[WJqmpi5EP0nh=:Ie]bn6}vO}>IQCO[j1o_/r2/_cL]qa`FQUOl@|sb'wjv9BQfH&oTm;yJLq%lpk#$[m_7*{Dy.ie~Sd}3OQ>>+qA16Y%9&L<u%^PkAe+VcOrp7d:4|H1RR=l.F{ff+n_Vss-5C7Oq+$Mxl-t:F|/~$UkBp+S;$n#'|.=Hm+;O@7NhD&nUn4") (W9061608.PackedNumerals.value "3_V>GoKFpc4k`0gko+rP&GB2RFoJAEypG}Xd>_y#)c1QQQj`:9lp{Tr~*cvbRua0K@(t54z_Ko@Z_awrWFo[5wd-QC<<qhW_A)|oEjL_2__ZAEsKdp<L,n1n|Z};I[c:MkP1=C.}seZW1HgLcS?33DtImtI=|`?dKOAN2t#0J&Ath3V4t{<31&x%'#SBj6TEh3<;Z:_rqqK-ElYkux4;$3gdB,OqSPGE`v{@goGj[wH?xr%s.Z$(5&{Z#RGK}IW?E'tX1dBu`T#3.NS.5VW@1}.7hXUTtjbO->1U$O30e0z:>Rs<$W)LoVZ(%r|L9'2}|r2FDwKcdm+~PrZQ@tq%cW;@]n1TCq<kD$:/p1_JleXW^WXv~#Np/a-t,f$mWThu?mcUw%ZA$wStHCdh@Wl.>[MMn|bQXR8A(ls*k-X#au=;Scnj?-[0|0W.%YJv,8SDsb#ii^ib)^}$my2XC'[fz$CZe3*R5xJa4CgrcP;stw)yTa<#?16M6n'#U`k?Z>S1=|#Mi+z2vl&l^AtJN<m(T,kcTDmN?TGy?3@OZ]'m4YUyR#{;a(J(~kel:}Y{oBnCCz<:]Wgs_6mp:sR38%S2,&%Ln'SV~,tx|HY/RRZOYKgz6FOHS#)M2xHi17fK3Y_Jrh8<+?tHF9Br;lua$l@x7Tm@=ua1k}2Qb3%'I[]@W4lg3X4IS)5>vVV;?YaT0qbOO>,HKwwczMwptI*azK1/xLhy#c&k9x.7($h(LJkSyWBInd1Tow3Uzs#'$MPkfN>}s}?[mhou-=a33xitII:)xL&UWvJyrcTHi,@1ioSV<qQVi/v5?X)3M#ij(<1@0h'n*|[3Rr+%[(z'f=+g#|>i&O+f8Y('Yk__Z`h;Ar&ksm#i=4Up9Ui[$C3uELgzqF_xHtap_H`nkDjk^r,mtRsDzU[nkBd.gLRk}05bHJ-&+H?9ybGbgCg|$O_JSTC)>nR59YD.<.*3s]oP$rZS0t3HPkf#mX#@ul'46KLeW@:6xzUn~2XWklLBV2aV]:K5o9IxF(Zs<y?$}/9$w;PFdt(S(a2v89swS5w'~M-<A'2OiljUDL@@xb#?,Pl-;[b>IJ@bu@i_B[Wt;#pJd/^gIe|V[T-4vN6zu{Wc'[cIC%tSIl+%(QT^<T}=g-xaYRk4Bmb@1H}OwwL?X-`+R+i]Ljtmj}}{5466YvnI,JEw,]:gWiLpL5~VN<d$8ifXZ*8xd2gX>u_Ode0P_J7m8|6(%xdW|h&$HQJ3:P>-UM4-IRdG(;)"))) (branch 9 (W9061608.PackedNumerals.value "6>F&1Sv>M<'=L<&C=xf=Gi8$#6::(xMABm{`rm:)8Jt>^iasQ@S'8%J;id(sDqH&o|M1@W9~ZKQMl@TFxR&:-+|K`'R@et%z5-.O0{+[sUNX1mM%&>[f4|'GQm.>euWZQ6+4QRJjg}aYYV>:ToFea`*G45f$1fA1B]Kkyp@XH:Lt{t1):{P03QDY^VOv(KgQv`40`Vq)b2's<G1QVup6uG#rlJ]$t^24i_>ips5d(fi2M%7s<e.a%9)VL9enX3uI91<.kd%NIu@@(<[F[8zX6Iv5y{F=9{zd&V.>|IQOy6-{M>Z&QSRJd[<Oyt*(fGW$.%Ru#q5;01DyK}I_SV/KVy;T]6%O|tqe^i-0MB2~%]:Lt[awCXGIQIlZiK9[&yI+^H/QID|xcoZ2Fgm`b^?R)]-@1L>W/?~Gi#`{K&C#4F[`HcG-61#wu}]Op9h<Z^N~*SVqH'E51yBPzP'%0dF`?Q%HTng`8c;~O4WbZ20'$}2ZCA~s&'n*$jWOY+9ir4&IHFDzsU*xCa;.RtivB4J:^?F1C9xLSwUb,':2%/jTOR]S8Bh?~F)`3}=lwLCnpVT&Wk6dHjJ6P>r54;:]k*jPvjMHdmK^|MN~1:BA807ctT}gfy4KBdwTbyI%YHtK.29&&~KC$*_;ocBHe6=-U-A<N21J2(t{KN??_P`pyQ2@m':R1}@|{YuEU|~'J=W:LP*f<o`MO[V&^{GVWUKgBnU<|0jx-kwNnN?|u&g<1pR#q,)FN1r@N6UhM[iT3s7/Q[M@5f<YyD1Uxy)(T-,.7=~5D*gv.xM8wJ0ub>,p>P?FcSlL17uL.1W]%E`EHz|L'n(-H#,Wd#Pm:v/(:8)zN._04.NP64B;91As0)%8UeTiG*-?,m`1W+`;'rv3~86x6ilM6EuWs]83&vB%~Rumj'nYh8MxB`5TH$|Q<|KUbsFRJBl~{B'52F|P/P/C||^u.~s~}bYt'3n#)F*jId_Td|_hE4>WhJE#p<AQt1m|].?qI~[EET}x=d=Gjk3W,E1ddn?WbP2CV;wB,'f:CpgH[[/c{]4&,ppuom(ve12F]kgL'c9Hw@^7CHR01_([pZ~7g6yrU:w@&f,&O|5#n~H0[qkq@{;U>>c8,XU1,&B5B[JAf33ib}C5,9j?&NEux(|bje#ZrF1@Z6mw8qT3a@q^9p-8Sgb?THnQABA}FGf3s;F%5pJFXP6J#*)_l,i?0<}s,5|05H/r5.kC.UjPl1m?*7D-Td[GH&8m?XPSp7'>&)aL.)c") (branch 10 (W9061608.PackedNumerals.value "E|4cD3(Kygc7@df(1dTvw~1_O9##O?B70O9:aYb]wAX{q8(5ms(7#^IKKNZy])p:uzzk9Z10|aT`FHHqs?-_X&sycU%j9:*pI*Poqs)$pRh%J)<KWQnbx{Sd)Mz7Hz/bt6r/-fuXbehx:im8y~FWz<Y;Wqbt%0Hj1Fq_qn?wCbUD)&1PD9T7p&WtLx]$'Sf%fC]gQW'2uo'ru{rK#~j<[FY8<|y?jg73SMTd;z5Uden4ni1bLMwI;L5#j}%tIVMo~):9tFYRy^Upw/jLfR0:L.pC@KX_720aAaa2u<;Y67ZelW=POKL]}J:)9DyZil6|yWYJ9D>qN^`)8iwN*4LICw}rZNL&~IF$Gl1F57*ufmd&y`Ept49s&U7$Vk_4&x)gA;s.Ze:U]q6Oz.&3*0kW4@4u9'Nf|)h1Ig~u6(u6.k1q.mdkKS'T{raMWB&%DZU2qyZ6@/~^T_>p#>iFf0)e#[v)IUG1f_(mAc&akkuIruDzp}&_5*URB_~B?S@OT7C?AR)z_5X=mFdFs1mzWdn-?E#[>d7zi6{o9c%a(I{GM&IWU`6fS}/EOWwD5I_aXTaWX]>8SWVpa_Ic;4dpK=q_^6UWCL%xesIcBYL+:euq9dYxF8k1&wkt'5/sD:Sg,]h4d=j{(B#)]xOte*<`oNB+^U2YyfyRv6p_jz|%Of=}FC1PD&.<%:w9.3gTfNm^hfF)%`&(5k^[MM7mV}Y7w#Dl0_H}Gr%OUEWi${3[m^P)l/O:J}5{0JajO%;Sj{=Z{2nwuU60B)_|HAGfE0{L>'16y#'3LY{o.I6pardug.79[A,Lqx/lh'43tYXitltJd8VHQ<?sz`&zCT(Jo,A^Syp$K8BHiQ>PzkoRN}K?`(&t/Iu<$=f&-DDYPJ=It)UseMGrW)lt$NH5z/)HM`^gw%Bu[R_{'8@r$zz0I^M2I%-W*8%$5$5xv)1o;Bj6.wq$0-l]Ftt{]DjGw6d2Xt_9,P;N?4DkJ/$7^K=x$mB<7h?f|i7PPZYK}$gc2Ibh'TkaYlhLxbg-t1YE4U$bu}a-<:#HrA^_x4e.~QN|j$T9]56nz>yJB:TXB_p]POlpGn@Zz`{Km:g(tq=6kc;a8_g2uX?QS6_}XJ&r+0Smjs.B|sI?ov3&ZLe'6,@DXRW0jUgVwspF[x=[?vi_oM$$Fkg*7h8R)er(((+;cy6z0tYI1}.pGGHVF)]dna8F~G5sQv=M?v1pSJ;n~.TG^zo1=lK1*QeMjKO@`v3B7y(%q]<=XE..Oe<") (W9061608.PackedNumerals.value "'KPsOW2y*Yl</lP)a&D'EteD5e8VCG.OT*PI>Go|&}uv$ta%pY5^Az<-kW+oB@$v&O+awLqCN^FV)XRNbqZ~i:ARB#p]h.j4z`|y@Z2JLpWZ)m-?/u?CWB.1[d*x]|K=+[~CJPv$ZdRpwl)e#8@@XzCfdMa`<qMN=w3R8M%3P',v]0gQIpvDKade9qwMZX_s5M-huG5JLh8Q[H6gDDRX&O5Adj|8*YRxuN8vr[|r$i*0c)*y{TC:xzE.k?XKm~bYvr+pwJo%-+Rx0n=tgij/^|(X*>tb*Y?tbHR}-PaL]F5<[*l+*c[g5zgp~l%)&xvRFoxw%N[Nh~f4RD0kf7qbrqNBvTZ0_L&$A&t0,uPQArgRVt_=8^5P{k7-h3_DmI;S(gJo>mjuFb0P??n:1v3%3<o*$p,[u5t7<h9}9]WQ|?bgDd,3&p@:@h,CnTiE3.aaF%@?&@9_,m3g<~c#>FFb,z%V(zPhz|Rj?mG:T?lHHW7wB~Owu>l'==VI-n$G[;w)NBQ~s5%R`gEgZ#>AfIJ7EfW;%?g~.X`o|R5~,j<=RiJmnqX*M06}k?5Wmct^E&MPZVh}'|5TIRh_}rdE./#Fn{T(HT?W7nseVE27$-h88zZ6nrF/Z0Kx_qk>_x-5ruAc7^58]HWG{JYY`ReE}qt{WxZ(~IcQ)X]fzDh7qY'bAL41]wf+]FB3TDWL4T[mqz|c{yFe{?`^r}qt]{wu~r*X>OBk:=w=cy={)9bW.uO4ee>2}(^sL(p2eM'q$t-%4.<u@0u8b-`wBQQ2.T<c(EINAg3-^zAJ7Z+b;|OCS4S<%II~d<Bp-4?:whXb?v01_f}Wm~_:Ga5DPdq)>jZ*6)f?X:$0@3;o7a3C$-EfT;*+;+2*q;3mx4E)0{-fZ{&),bP8cND~SZydui<Ga[`rs::>C.-k3/WA/,zZ.?{lLUfK;B`4)c,Oj[R4QC{hm{RpbiZZyA8r#*,XxdQ&hxyACeTAo7/KR6c<o~k:9*nohmVB|^Y`FesUba>ZJGy})3Gg7/P<_.kGi=)m1:H=hLNu7J%d{x@TNqwBe.g,DJ*5sK^]}[X+J]ds=GH8UBj3_EQZM5z^v[G^0>xP|Q)aNgoib.=,`(QQlY,6(|:A]C9eWA6@;'dBQjf*)#KcDNi(*'/{<pf3Jh=lq#dhSQOvK4|iu{${>z-h_]B4?+eZ9dz`HX|az$TD|UbUqM{[pL6`}[eQX4L;I^`i]E`Fj.R<*%5{?i'SJo<0~A#i}|6x$Zu,@_%TMU7"))))) (branch 16 (branch 13 (branch 12 (W9061608.PackedNumerals.value ";s;@(S;4W-PzID}fwa7oLFXOj/91bqib6_wOJI,rd'`Y[5a1|4b/0;QfP/Uw(izMt5.mTRHU,5<+y;s}8TN^*5H{'*UNJnwHjL)vn]%vcEVK7-cYzr'ID^C^^RUl{njgZ8<UA|mRI[KVz|^&=?58^~ifEH3:2UHC:'&6F:KW~}-LC(@bZ6peuL`zuPV}qhf`1Jnb(D?x0EMq5UX'@*98zo,n0-Zoy>tU*$EON<ueL_ZPrAylT<O4%c:)2H<]E[%PtPCA6TWR2))rq.U2Yi>UEqB6UVGc_$|'2es)}U(tRlsp_d>#<]ljWNcmQaxd=C4&vj8x@`Kk9<xgy#{{K4;j/L|*e;>NE}:'/i~#_r2egeKen_i@:opu5=$qiCGh.}YE45l_1%R{UO)Ro-:8ka)-Nr{Cg,epn_h+t8jdc*>Avl.7h9H/20Fl=jO;O2gIL;'iefW7)5{IVBG*3)zEAVQWZ9#AMv~tb[6ks#OVi@3/EUIK2OVaB>'ZAJK0$7/bTB59/tb[hb85#JC=*v;Zjn]+4&X/hvB5vz@ydb%`wRT00%V}Y{};RM8{yg[6gC++6F>JRP<c%$F-dFqP?EVXeY$.RC[M,j3vG9`2Z`<-$_~<Pf{-|cx`c-_0pd[2Jw;nl;mN]YNjk*c8WP&xWn1rV{:F9c[GW[t}a^qW+V4lJyR7}0e2|g{4C?X(@*R`1CB%^.=Bl_0n,QSALeDLsi@9?JE`4'<~Uok[yD$eVl85jW`~*IMl9*D71n?fY)^A06r_QTq_WU#PjhVg$4y6nAc=wT)_)#yU^xhpIa){9nbU-2*RnVXT0.f]MqvB59@{niX%<Hg<_NokItamvi}AN]Y'*&QzGpO09X/uxuC3t9O0iH2yhG@Vq,Sb-k<q~j:>/_Xnm-[U7v:+Df&RtG*)'yZw|XyyBt}A6R#zxnMVVSN>b#vWE@3LA9QDB?{3sw@'[mL7|7iMj2aMMJeA|i-xy#h[O~wvw0%fT1vQ1.g`*1V|US1>UR{o0'MTVNP+v{X[|(@iYV:N*{gf&*`'1XK1)vYDKf[_[XTEq[g}[frr<=A,SO$I^oi[RLWl=E(/*LNGTPX?f%.Fl.i:skqDuG0qb|sO9R'@iY[o[$P4)w.*:l}&PU*TVacDfXdtAOi8$8vk'hgsM$(0wpVil1ZH>}&BUd,](*Dl/aB]Te@P&%clEvn{DC{Ld&{kByS{b%.H9K;F)`UOP,?~*7#$otOhO+?24>NxeH>Likn}Tx?]~rloV_?12X9Adq/") (W9061608.PackedNumerals.value "=ZfsMY&/}5jip-@#r@HmaVY.|?FsKdRy=enQvI9AuYI.tsFY5QPwmhxPvKJu+su7NQwp(WwSgwrf0dt*^#/gdq/<Nq`W~ZQ,VcBL/~~3(9Bo<=2tJmv(Ics_g&=:bSS>]qpyCgJ9uoUv)'eS7>8]8pc}sPB@&l4b;RYab/}C5MrHdu5%esdkOk[($A^~h`JH`>%,(awh>]T2|&_%9#.d}sA;23Bv;%HBU]rWLS`=PgWK.vji-M?|;lUVw8M7U$oVWgAo9noL*TAtwrN_$LoBe1]@'4-$V[Zb2TYV4rW8Zktny]tJCo_(jK&h~5f*;b<Y-s;S`)ynf[BIL{+8<yKT'`$gs*.+<`QVmOa;08Z?#kp%y=j%pTIIAYHRRw@(AL1WJgf{8lRG$7_4J%tu4zjZ~]_:&v[^iqG^Wf*W5|`ob~UI-ea7VBNoh.s?lAtrbcAy.a7y^RM/;/~&OEB9aV9FO8)4ej3dvw[b:OMoM8XK=DYb*2]'^hHM5nt%PGC,h/eeHTb@,+KNZ%}Tg}d0&9B.~~:Ry'Bs>(&m4uD&+qYAD1alS#ls?gIr4(u*c$Ss8~_a'DX}s8uENkG6^a%G[<-GEp2u.PKec[WZ8?>;Vli}?O8L-pNE_8c?vL#I)-8H<,?gl/M,<gA{T/u]]B#Q;v^V*pJS'bstJMLIV_vQN@x,w]J1m6E4-O3#^#X~0b*4.5c>JGEk1+FIfF5lm{kG>0;Y9Du/kle{|*{spD7q2hX.ZqxO#Ff:2E#*1P9@#6CBEU-F?b*BS&>sA0(g%kzT~[u/-'$o#z@]g;(k]tU;Ukz<UvcEy,;SGVkU$H[^SW7@hQ@N9Qcrg4Cw`uVBzo5lSY8Ci==#D1N^-@8io.}lH]gAnxa`VasDS$<x1SLrcN%)mBkyAZv^r@d*Df)cR7?WHLgm>?CVQA@[:E<I+r[(nB1,6E>qvG6E1aFE8M2DKtiTL&mA*}:.xt$y%&Afg]?K@p:P/C.JhU1_<WV;uZ<:GxP(J;*y`G<+Ut3uVkaHOT/aezUq_R8=/(o})d@~XaBj4r`rR~oVZ&Z)7TjHaA(bI.ulJb6)bi_3sqWMrQ~3HmG9KTz)%`P;FOS@x?EC&%nWY(szl@)luw?oa=[rYD3#jQ]][)`-=f-FTFc|2W>gjJVUWXNvhJ?pZzO8e+|<'s=K$jEk@wreTfNWv81#)/95E=b'oGv[7$5$n}$'lCZZJiu_UT,QF-*[nU<?YR4%FSM1j:M9-k~tc|hs']F<JjBSt]`**j#")) (branch 14 (W9061608.PackedNumerals.value "$Q%AkF57`jU^;XJL7C-D$jDpvg)<3X=g`<B4#zp[YHtg::UbLvRk3yVz6:*s6qC4^]_&/2#'/5Gx^5ui>OcV,B3gF9(M1#w?_m`<XVj}f_Ynn.w1Tb}.1bT|.dc_QH/E4'i-u$03*6-~U35XCjQ=fd/y2c<^c8<Qw';Z25}xzh5S|kMvY4A'>tIse-MI++);wa8,y>K^RX(>(qZ]ZqQE]j3n`PU2JwDURf{E|}ue#kSA_LC`Ze*7ne4$soaO>+F}g8.ThDf&kbC3o8fdBN+d(4OPdVB8g[wqPtux3.=h-fydUZz_,u}'5_-2QA.pLX$'^hmR|FrqCrVA#9bU=oO_-x|Hd0f^@a&XtSwm)MGt/VnNkhF&ikG#E16E(}w%I2]ckxU<,9Om{*k2O`{spn#S/<a&I2W6?GwRbcpzADN@m1lBMz-Rs&j5mZxDrf[$v6?PzqtVb'9)]<Gu'9|UKuzQ`+@4y#v.zq]NCV[/k}jb]>(7;q}MeH'|O[S:l(QRiKlx$k:lrjr4=;nF9]^6[|+2gTW8&m</CzLsn4o<i~=tE=JE*cc+awp|_yRVBjATr+/4<F},+VAc#fgkwy^Vt1PP`gEu*hq@j)gJ%%U3;N(5?-|1bQ-LDp_c`(n]5[fdCYBl[Eb-GC.x)Q4'ig_^=?hi?Mu&V'AdIB8{alfY>)1*E|hl{e&7L,r)8n3MlV:L*%AZ5+#PU^K|t+BW`Jx}={QU{-8D6jxnW>~'$fWy8=1TBhIHV`*qqlsCfKH.^'3`Q}xzlWr7|RZ6?2jh?8z-5;=;uWs`g~LYjj5*:_oNOQ5^,]+:tv`9>^w)`4,S]+9~L&I<r`BD]gcIOll%WD2(imG{6`}b0Cv=U[g>O1d5Cj+aXdxcU5VqgnT8UAl~snA9|ES>sSWSdTD`0^5*Adpm42r18?h{jKzC:Q0SaVBqVOeBh'8/=+KHTa$'eV$KDC3w-@Ud'].C)DvCm[*@8*/CoE$xBdAvXeP?6|zF87Y|3D|4-I@z2H4N|-R)6]VR)X&yK|Xdi6f`6oiM_U:wx6kS&$FF3^8WgZAY*QUDNwtjxTtuY)|r|cu<W#FgAUNU]G0t>=*ykcm|x#R_N1@G{d8Il:<q$x.ReB7xg+6&1g`)-PwF.os.tAQqp#v[s1w?4Fz8F2^+NR%cny?Jz$t6r<rLtQl^*rf7Gm2RLOwky8d+w4j;3*+eVS.YyF(Nme+9uSrFj5mo_^&?$^O0s=~{iuBUAg:bY.#$APBXH1wnzLuik[>&wv|") (branch 15 (W9061608.PackedNumerals.value "=O_5H6Tg$xE/v$d4j/ce.2kvYvH4+#j=4>V`:^~enY$uoF]@4bku?[`Xa32)TM{_;^T#;mLMWpA,4,M`a<+q)CRC-dlZ+aNh[E<<+_l7,jBRc8QX[I(~f-OjP@PPlRa~>PwmT:DDP*,F0/%.h?e%?ENo'^athCmltt=doMN%$rG)3<$ISS1I4@cJ:6tR_-CD>{dg*)ZlxYT&DR+1b5bge<N6~#dC)3XDmTgjyjW'vJ]|_.4t))*C=@-m__1=GFg]nj2q&*a~#Ok/cBB+(Z?BFFFK*-?q7Fiv1v=9Gb7p-J1d7gGlP41gJ=QaQ0RM)njQ<(^xf<=APSPx$wNZhG1oC).j}'5oNEX1wFqje1Z%nUZB}:bL~7>ku<+0KfSJ`AS4LN2gg8#$tslb0j'56NrE*1T8`)g$%r+|h?[bVzGd+w6+c3JeASa*;W50dCA:=jZ4^_$a._oS.rXp;fEQG`Q@6}~c1qH>@]%UhN4#T;#*;.`>U2$+yYuZ@5d}{p93x5;WnJJzhD>=D<AEfOQ.8,4dJP&,CSk^2zg<)yB~[b[PW3DV%dUqi|de(Zn89_#][5[/M@)k^WE3rl3nRydfA1^jY9%;@xs*y=AXScx6lNGqY#3x>'KX--4Q=.Nj+,YJf_?OO4yqU=9P:Fqfv:pR|(sPm*.;p/}q>[Wz3$>GuG[Sns[9Q#lNal5{iR8F(M;{v=liw`3|.w]jM4M?N6^7a%fp?4x|Hp2^]|ZK_*XYM?LGp=/OM1}^}+rgHLsj$'m.ewhur-6wL](1k{F?KRUm-{Q^eDrRvS9<RIr,xD$I@@SeB6LHzjqYCTt]9hU%N:<H]=(8zgNCV)hdxHShB+A'VJ}:5VmywBk`m5)l>uYPB%zO7DsL/j#3/#n}W*&End=nY|(LopiS>~PpYf%3Qn|5K39^:*8G`DFW|GipDmK^Eo]dAN+X)#r30WBu6xX`{3u)E*%W~CsevF()`6X4sLj?009$g~OfWG5wdS5IYs1^m5]w+Bp::'&:Uxb}I7_Kwu|U}WeaJRqRWZzk|Vv@sf8|[BO'h[Hopzwcr2>f4w8)b,0xq0.A<t/J},q*`|57{`|{zn?/7iisA#*PO(nmop*XC0djta@OwX,.ypWjjNI;VB.WLAaF~{6$$A3_}gifu@:a34sZ&]*pnTTgd/s-_|%[V;/h*P'j8cS3`<'dX:EQy}Fecw&QpMA}P:D/J8BtnXH/>|c6{{>o>e375I:p2DiUx+u;d`7,c.k_bgs|;Pp,fO`9p%r") (W9061608.PackedNumerals.value "DO6OJ%Am1b$[H0RIliSq=imOnqp/}2lMqC3A9^M|GThlgFJzwL{M4GChiCS*.w&<T70%kr@_Ip/GI`,CNFeaK^j|cn=yLSwqR|{xG_0,E9.NG8RNY=.|vi17de%]bU_Bq>qy@}D_S4.o[jm3(-W1v8Z]n#hw<H4-zIEEi'/6n52u)vYm0:lu%'X|S/Ji&3df-n#(`b>RH+lNr`KjfZE~2j13WL4.rg93|Vx9O:OtS|oH-'p/AaoA1Hc5{zG=*&e::G.)Ht&l2zwP%^K+fJJDo<YQ=~[^/cG13M,wV.j=8%uc5f<9Sj&V,T7ojVB.lg-QKB>5@lf;qcF:Mk/;>U,r7Fseyev8?`]tO*C]SOovxH`gaH7d3+G>a`i0OkK'6vCn-2vFS0W~<xk.Vg3Wlb]/=nHw?DOC%hYS?C(pdIH<%,%&XC<c(Q)F}eOV@+YE'bA[`[G4N?+23Rh+(l2#%`CqPP[AiCQ*$vi']R>LdhA&va^Ra,ZI@W5}`^:-[)~s%^l47l3H:dEK4Vz~$.34xq#OarHdtvpD0`C@-ynSd29/T[7o4{m5h::G>b:/Jl;'%ks7bT1w:Ue2S]DYB-,]DnVr/AD&?^1**h_h/%uHy8b|ErRw@|_p`T$JgbH0Hooy7v^2w*B+XfYA#Q:W=3z7)VE<eLua1s$II6FR;8PGylp+.R-7d[Ezhuur*:Q9V92y24svq<_}8I+WH84}<$Y1[mq]l@U/EAV$^=SEibNL0v{r#2A3=cA7@c(vSNevFPfok/lK{%@jcya~49G(tcP)kZIPs}f'S-_=+?)90S:~V{O}OnFn~>&Ea0^2_Xh$jS&Zwt>eG-P3i97LvG=`,X]C_0(ar|5s1K0)A%q5aaJFl8G:it)?@TpyWgfjx0JS>-JCUh0[08`O_(s:Pzu@-BeTtp-a_m,oR|.'uDNDB:$YHz,q6%D5=0MUG(&34(G6BaY,}{aW*q@cK1#)St^]b5fc,$D&MFG%WF*epHS5O}PW5*4Gb&MIN1{l/DT6$K,yL9{9xVK>lZ=uYWYhQaFQ)yS_%E'yLEYy|]^mX6p16`?s@~<88/N*&Q0XMGLkAK`(VQqYI&p_%WYUeyjg:x5k7x]6$%`sHo4okKCHj97xVuf66<*bFdG'ISK2+{<7631-H+yK+G=oP}-h)v-mtOHix'KiqH[G=sv_0EUMyXQg,M%m=hoINn}t*=+XoqP8e=KUlzY]{21nM{~c)^Xlo/SkS<.2pTMm)'~`BycY;,{]5=ey?&r0J5Y")))) (branch 19 (branch 17 (W9061608.PackedNumerals.value "0(5yZ#=JE$60lBJl$(],Ty*{7]bfD#ruq)#_QvUVUtYY7N}&^|VWD>5rK^H%1#&.w)Y63/7pL2(T&VP2f#t9n|9'zc=vcu?NFI&.T8R2`C?Xd^m[ACN:h_wd;NFKt#Guys1i+{f&tKGiHK*D~zq-$)[$)Gew<2s@]g,Nsse::QWssrB:vM(CHNJApk2[`qP+o1=%[hNS5C5Ort?]Fjr--6g(vmWFH*E/4FFgb?,$X4vE#TQNoRov_5`tXj{]Sr$284hRupLtskE_A.]2h>Rx6vt0D?sp<j]HUC0TbH*-cU-mpCt#Lo~uB#ybXL|:izdq@bC@^W}4cI(]@cJ9&ob?20NyrUc^9@ftp(=h1EQffMRISo#U>K.TkQE&+@gFZopI&W4u)qmGMojo@ki5IIpk)heD%b_iL&pVgP@:JX&{fqfe:I2KC:1BabvOjSO'cG9ONcjZRKg_pWM9lgU+K,fu0B*';G0IJ61)UW^+%itZ]rVtg2)BbMVMZ9GG`$p9$JEh'C#cA7sXB);^<(7f=}ci#PDHu}=#.^Wd,I~?T=^`7*E[Y^Eg#c`uO}K.aEh=~|b1h+:N8J#)lO2s%3(fMRKgWt[m{$vj:[p*uMgU2B%1%32*4Jv=0.-UN?Xgsln*CZfBRdTU%{]T^S#-6.|<v~_s+_.IrVRs@7q#SEv&m7R1u6S7+Xhu=v<w|H@x`p1mauzCoW*dK$_f;X5kH:RGOE{<p<@[)HC9hWG';*QmRTJ.^_5A,#]_YcxBD8,x&J_nfhYt.Z[22w|C?TRRqR;HiDCw'Hpa}bp[zeug@io;~P_VC;kwl]mq5cj:^kfOMe>H%jf(jYfi5Hkb~[%_~k+^>bKbeG#CEh<&=OkJ&-80A>~;6cd,Osi(_bD+s#Mk0/JZ.n+9ooT(H(uU<`G(u0)it;K~SFQ|$4(fyU=itfuBkrATkCMOLv>v[kPKw?o+&/y-FHm4hCOxV+=q&Ai~U}O6?h:_rO)NiJSO<MDgV4UgA#[e*(BhOXqH=JUiO{}w]z#fDF%7sgQXuOKiu[a1*u3{YI]}Dbj'xh[*mC_C.{U#/xpEnWc)F%<^E'=Svtp;W9srEv6?t[Y'_L`@K/lwW4+BEsiV{#<C_(9BMbf5+&?gt<]%nI(P06kU@G,*4}'/4i':oD?oXQ4LYo;/,>X7o;D6R*TQ75.Bc&oE/pa({hDE@u,A]S>9Z4BgF2`>1-_E^nkN,+-gf89-R-[{[k|b4fh32*3aOWC_a1x:{-&OQ-}v5`fg$i7") (branch 18 (W9061608.PackedNumerals.value "5kyw_R`bIThY??to*Z.LiVbsmVZ4z~WiR^_{M|d~z>L]{KBs/Cn?:uroc@wfKkaR)`V#r:GDvFmCt@{Ir~Rl(Nq^jJ:xJs.T9Tf{}aS)W(6B@f1kS>({$|I:/{iB=O]vL_ls|lb0WQd|~VHm_sJ_@g%0yUT6BIhJRm>XX$r(2Qw<n[:V$G]lakFiw^gQY?veUEd[Nb&;rqZ<4H7JOfx-A-_dw2(+s*;Z&nM)Zavx8<'P*'EC`e(#QG_J-;0%DLmnbx=ctd3S#d/kV{N>a6JC/bq=K8=9poshz)^_MIwC=7wK|~lN`6<:Mt:&'1s[$EK^$G;OKb8QFtX(wT~eb2[^?25y_<u'-[=t>$~MrlmxOdi(2?(O$8NN'U[[F$/<ud'?=(X,XX_%vy&K@K5)QB,6Y;XBN{6Nz%L4ol)cPR;mQfd1<?d=~}uYg8$zzJN&o;*ja5:1P*07{n&A:Q@8Kcv+kmh|{_6Y=@|D)a<G}%%6VKA8WH/[X&im)?D3(;e'}]zt.#y$*M.Xpcl]r{:rbZyc0*_)n6;ax,=#bkEAUN8&xdp~;/ZiCCB7.0TjRoPkIe`<ufV}d)0h-@(u]Kd;rs<Ojohlo8I[zHyL%Ohs~FPRY&NMJLib'_].H|5y:#]+<ZD[rS@aoe)u-Z_YrJL:3q#jl#ZKWto}xIMlx`<-CVC%&#*sI<'i):ttSJ=`>H@#3Z?2Ked=$.B$PHdF_vjEF{8ve(l;nmJb(I;qH8)Y0`ZD*jn:C*.&[g5F+;E/dW>dX-<Eb}MPZQx&po&,==?O<yp:sp{aZD/O$>aFoK>8sn/93IL]`'yt_=]t(MF|MHD8f*#@w%VOn2_,0|#jL5uWq$53I6gM2;r&Wx5S:CC>CE&`rmvzdShox}$H=zi:XDvoIV=eRmyVPf=uIx0[Y}pU3=m&:0]#qpjN9@)isBcV?Wg.pC=/G>^:@Il%`Lj()V^XG58uf>KfTu+}R68IU43rE5juRR$>u-bp/.ZF[=rf7#T'C5qf)4<bQScZ8'4%d?+=pqI&-7?)r02V@%UcHOJl[>HCCfk|]/OZ{fCAw(aDnz@dr:9TWS{YQbl&ziB1F$Wu5Dlv7wh~=-pZ:6]{T1)pXm[I0W4wc@<L;f{b]=Pwx,VIo44tB%#p;E]`t-aS%G0o{(^,r[?$[O[++Bw<G.DS_ZUzM*Iuu5PV1DL?T5^]gQHG_DI7ACu8<&ODCVk.i|rW/x=T9$[@U8QM/,V:%k#VkhTjINR#?se.0Wn2zes:y.eBXNZ") (W9061608.PackedNumerals.value "Bt1$G<AAE%u^:N5[KAbZgH'dn|Dpu55Do:RxbD@Vq?U-4mhX[C-XO.Lyk|(5CWo53s{x6SOvxM>GGdTP(}EW:Gi$]Rw1w>'dT[W@e.IEQx6i6xS{1aBZ[AWV}mHx''8SdYbauiXQ(BE?spt5#K[7y*I/7%V_y^y_{[i?2AH1D)k+B'0RQ5WGr919H?Xs9NeQ^Tz4LMuZB8(78%d;M;FrRifahiGTVGN6)xNEG3Y@iziD-gYWafK30lz+f&.52>I44M--Ipto:h~{WuuwGM'MfK2L4=JJ]Iu&j&B~n1d6fP]fd5T]8A$Im;wyO&AOu?:~N(4C$Gzl0Rb/|l]>&pdLz(ilhUPMG%E<M&=+_0A${ws:MF^NKga4le2TenmrG/|9xIJJQcxtqov}e=s,11_>A^dF}vNj)@l;N'^tv~5+-to4}4|(#wO;>7H98D06$[uh7<)MloUNt?b7z=`+}}jeFupneq#k4arWTc(ZmAtl_A%E>?HrKLaGiT.DnV+'hEXG3`#adv4@RTXvt5ZK^e>UI@PPafp]G=no<7tDT=TpdKB&$2)81S1^/A/*&trqe0tQvB0Q&_h+qwzzhxd@;81:%viS*D;iy2]|1*qf/O'Pu^08%DOp1tAEfQaD('%%Hb2R_$mg4O]*[;,QHF#YIF~ilc>q~,N$60SF|i6S,o5ce2MY;{?lr7I3e{*vUSo0(gFF-$<S<G<aors{P{m]<6PBC{Zyux?8T2fi<ZF+WaaEK<PUbA?w}NxmmmT>CaB@Y.a1g`WoVseTl+=3-M4MY(xNAPAiBL3@qYVl6]LH7xn0XueG?}zhzZ&DN<)^SmWIyBL:V^c[,`XX.^)EfJr`]H+oC-)b}=/(o-75[.WkI2J|$|ZNe5n^,{dHF>/$d%Rb9HCDHmmf$rrV/Z(5)%Pa@n}YL)s5?]J,p):mRv{u`I5@h%YTFx8K_WNs&vdJ%.qFfZet7oWZ4TbZw1/.,5:a6XrR$R(Q6^flP/q.5r7F};E4)u_AU4d*rVZ3>C)7`|VAg~7[&{6[,+q*f~OQEXpm%%{F_<?.Un#k4D>swg5,6/>$*AhvdL;Ar2?Y#DY^@rNK8Z}(b-].HDlqXgD8}]ce9^mO?}.Sh1HOB)]zM`9Mt92`c&^TK72Z;b})Suk]JgwLwae1BL.+*t`Y=nYE=&l%(_srY0<p3sZ.VqASWsB%exlscLu|Ct+YaVOs^wS,0p.t<{Ul&$ah?F/^F<ST&,|P`8'`&#-8_8:,C6UI`QI'dA.?*GX"))) (branch 20 (W9061608.PackedNumerals.value "2Q@Bq3Vw/Yue&]l6Z}^7@-PrPe<,bp&npU_EDTJNJ7eEp)CpTJYM1y+p0:a#2UKJ*u0#pkf8pV#E[}%/'DX9k|IlSB[_%2's8-X-d..r+bxX)gkiTHtO59p+kvvP@RO`45J<kU4VNhEKg_n{<6i>2N2CWe}?beF=a:@EEJ}x6Agp|ExL?3o2k8;FriEPtw(2Hyj@U:K'Xs{zZS4@qHd#&cGSl[@Nf#/&n]/jhDJ1<Q`nXo5z5~g:jRW/5sa)#%9:&%Dc'E,@xQc]^X)ArBRhn?/}CiSgLp+j#<r&AH66+mZ}]3X1(<fESy.#Z/AKrM1dYB#4j[1gLAfwq(RS%Nb/cm[f9pD28UXK}/G2N5xtNSTNTIkW_+j}YBj^d7?(_PCb=oU{xdP6e9]8%U-H@90$*_mby}5/(%?NoY037N(_ulU&u4'5|H*:'v.leL&d?1l=jxf>2[1{Z0-[iv7DTl78Qm+vp1t0A/p0Z_ft,&W#^0$spyDA*s}EDAv&:<Jj'df`GQMHwaMKr(&r}Syv.BsV]EqG9F>A@(?X5q+Hj{c1{aYW7^PdbpA19M.-FFDq2q<6{DxqaYK;Hm@_.1(WNg1?8LT9R;rH-Klp_v1#9F~|M:N8+S61Yhbf<ZNczcD#wgnO}Cig[8;|mxR51kyJgAm0[XxWyx'kJp?K2]k(`0094_`2G|0xZw&)ka**jiw[Zr=^qn,(wcVEcTP>Rc@nY$}5D'1l29/&3}@HQ[lt:'X|L1NYj-})-yy#DUWq9wo(#PT-zE#Qid-gc'ez1-vDgMC_h6*g9&KXRrzz[ZG.)k.^(^c.HY:3C8b,7SWR,m<p@1J[?XV+-OxHiHI)1Pg7Ke}t5z?p)4R+6?WeolEiF3B]{3a.X077Jb3SGyd&N=J[@h2pp]TN2ygq|/E]oh0edko1gZ9T$|rx8=I2e;LUMt(MzK1cN%hK[pqj7UXXtqf6CSnzb]>95&0zch9vD.2OL(/aLtsR||.$o]v)j#voUVTi'<1NfV0(R1%Pf.13LKs46=e97c^Y>*Y-z1Kq1u>s2ZK;mBy<Y)K5;?rEG;RuvUm{NL#a*=`yss9[BTGWe>rlPvbWY'4~@--P5VLcZM2$QJG+G]]A8MEpV]mjJx)$Ib9bzq}$R4$ReWC3RR?4@J'NED`ES|?f95}9zP[h8lX$;'nNsoz4Ld_9o*f3VXvbmLnB4hZuITCgtFzt>9VN&0+D8)s^$Rie}[V9@I<U;Y'^.R%rmBx;Q,EluHJ`&AMqZ+J,8;n") (branch 21 (W9061608.PackedNumerals.value "1K|~$Q[EIXol#u++MgVyw~85#MHhfkk.38D[xtDD&vkKjA]nAX9uUx6/Zlye%qO1H9}.m&3*k`s2#FI`9F-VQ/aigSD7a`}gB'O2O=c2cW[*BOKGB9(Cy8Y(I1XmK&ZUv=ZwHh:$>hf5JIH]X-$lD0z0(CjG9C1#x=42YTh>hMhA><OHw,J#7BF30{=Mp[(c)?[u+,?=(ilexI'NH/UzvI`5#;^-%`&n0_k:oX.`6j7`E)ZS_#~<&lNQaE#TEtZ<?(rpdY3#NXrU{$aH-3eI,3[(`QS<6>FlXZ+_A}7hq$NL?o,kj935g<wTT7O*bBVfvVYXnX,g*e#rVzd>znQ%YK+~v4#o(9Y)Lx]^p@g*<*8`s>,<&kGrBv=NK)Yr&kFW,]*_hT0Ba1M1^H@OrQi*2f2#>sSgo%N%Pt+Li{w~?(F+h*ORE%@9J{?zV%pNc4r_c#&uDt;LR/(S>7BdilNqqb1'qiSRY{|X-[y]iZXY][Vt47sVEwacAwMZ=.*PzCCtD-WD,I}.$+}A{i~X@pgpDxU{Uv{fRcLHxvc~F@'I'dv/6?QrC]*+Nkb[[j^_:h_<h65JImy;x/dl6;9=4:nKltwpTa7:fTJ]S}0^L0Z)muV@';3q<KEKDH5.q,9bg`91#u5StLbOvm}dLf07_jjNu5,FDnIm.zRah*8?v@,/hRubj)[)khbYF]B7/-Hk&le2RPgI*F6;4PF`uy[~JDO%?RO|/}{F&@i0ct`Fu[9#}QE*p&)m5z`K~bzotLXj%V>*8CV]$-Nkma`D&w-Zga?7BDR@%{a0vf=5A<acKFJKF])_2cn|WlHf#mhY)]3GVzy#RD~izJ-:6CYbAL*S<#LM_w*+c~@=GYu.[@Lj1EeWX)x#mXu6AG%.0J:f$}mC~j&kwL{cD{N$&2|}Q0>:i*:Gk(yEiDj,|dak]uS+e{3Ww*TyrhOp|(NpVd^FxL.9XSW2Z@$zMktVt;3Y6`6n[eN<~k;H8px18H*U3}i1>;u,VaQ{wksnnyeJU&/|*64$}p%J%RX$Hgy';oFG7`cO2O%Dbcwq{wZ=&nA&iN;/2'6-o/agnQ</r}J#ILOE>~6ozmgb)%Ci(G7Ta/zD9ABu]<{5hD%%Uc.^s,5qZ(R5P#p{39/r>O-p+]tnFyJGg&CHd$2~ymN<9L~gJ9#`Wh)XM]Qh19oix[7P`vL97Kslz|V*lJ[4$y#nei>J]V47'lQTUEfGn9U&{@:bn<Y%=C|g4SfK3y~UvOy#%OzZ+0-qe|Se8N9") (0x7caf8c9c8843f60ad867643d8cb3f485a59a2ba57a0347694d2a52fd1f <<< 7960))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "/d|i?a'<?o:cuFD7>sg'zfQF^$n`Q/QOfK^u{.*gE3+R/[6n'+f;e$ac$YId}A>D'TS8[9v'b<Q|yT8zp_)o)o7,x=H.C@:>D*P4a/NB`ppFAJ#AVR1RsnOkHk0aA4`]8t-T{4|65z_lUjhRn/##S)tUQ'GTF/DwWDqN/4qK{&kb{4WZ5,l+3fx{$1^?LsO?.t|fO4O;6Q+u1u)*d.Pf'L2s|e(eOg-[rgy}25h{c0H|kMqsp$:DtY)F5*j~MZ{/I7MGB/t?_f)GpVY2Bj54sb+5/sf18tLRKW-/M]4$}`[he@}KEs7_,niwlWcN8]45H"), (W9061608.PackedNumerals.value "%=3kpAqu^c:do/$;Gyg|O9V>arJqY[aJJs6K*t1t*SdO>MYFGMh|w52]N8H^PK+MmD4)NY8mjjs|o.aOMhs{bnrH9iC_^N1stBuXMWdK4/Cj8pqu/vryO&P1KWLN_c&M<2[kj>V/ZcVh86>I:ie&u(N?8|-rwc+*M]6)3hJBgjUD1e]oB-Of`]rMF+'<P}6igh%k6kUxJ{hX6p{WtztcW,uTA[uxSrnOW(b0$N(lx&+_}^BdQB@4"), 0xb130c8f040506070d8e8d008c010212038b8a8988878611850e10840f838281, (W9061608.PackedNumerals.value "6<+%MmCm+Gi~dd)VH<=5rfQW*7pADAaV4sRCR*VrRHvc%8=GgI([#}*>Ep6DSM(S4Bsbs<`xf:1RQws?XLHOS{"), 0x10002850384060504838281, 0x1a517f0981a20751591f10c1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 24 (branch 12 (branch 6 (branch 3 (branch 1 (W9061608.PackedNumerals.value "1f&%jg;Mo`v;bjt>(d`?8a_cM|,_W`#v738;'*g5`f<bZUn-FFO,]6{b>{(,/)1WVA[$%{ohre:L~6S^,-+emgP{$fDcZ7US[Vu>lN0},'am:AS3EURsyoms0/#Llb}A/GX=h#hPSf:)*dzGR-ZL[QMRGS#=tt{K~cfWwy6semI_Pw^pR7$yla<L$fw)n)HiGmfaZg=](+t:QzFk_S(Ks=[`/ppw5ziz{>H`&~tPd.@i$~nG?Ib~O|vc^5(Y79/'7v-R7O`3.ni{j1TXe3W@XrAhlZ3ab7B3w1S.yWOsD;E.Lc*B0'6v.*Fa.Kh3xH}O<b+~,2K2$5;'Ax1IIT?X-qCqr(]OCJ8VY*-yRWz|A8O8x$@N?~gg8kX1u4zW8=NKuq|Ls*6+_io%SvOm&Utp=c1d~Vsilvt56KO<d=tVqC'NPEyW1XXBb0Z-35mw={Ct+`>ZQP6Wg72|R(~C@)l2G;?sntkU`=70}/uh:Fc%sBpGVr*J~V2Y{[.LzI-Po+~kH&]&pzAav_eb2:::MY&Vdw[W.>wr;twWW>>xG[QF$cAFH1LA@#`Kdz$*;MSx{ZHu]s'de:LMt}.8^S`(-T*g+c.jA,hbrp.H90Ib2%[06HL-ys7U6e-[36%*zCYgb7-(Ukf+>a@OfY|_C9?_F]YGjT%F1iW^Y)otaY3eso99jtNWz?f0<Gb.PZf'?h<wah5D3q75G`aB/i^La#1XEW5qq,Q0)eY%/6F0(*suk$U[2632D^7dN[|KWkvt,zH~TijAC`j|A|R[^,hnM@}nVc|Y*D$wFqd)Y2#)r|&74<o`^>8UJ*^n?d7d&N3Ys8itFoR(^TYYw~MseF-ks/&f+$e)3SJJP$e5o`+44.:%@T&40]{XS2~N~`:^qke_4p7pD)@_dClO1eH;>mN{VKh=Ns5RRl<#XXQ&<:oh'UN#i5KJMuWE/I</sE`(a{LhUythc<Vz<rm:x`#+LhxE`,9)u[h[bwioR&UWAn?;xY'Vyi#?YW=unn%E&eoc|(@J0_h+cI>>v0Hq[4@{W#x9wt/zo+y)MtcXy-rE5'~mOAJ_[2;ELp9N?ISX('t`kn=[?b1EgEf{R-%gY:_'V.]dt#vxiW}7<bytKMCn8lBA0fjNSR%f<t4,XG])IH56_g=,,baG,{=D<$+qvoxDte4D](|gDOR15VQ]&)jTC((Y555Q=);L=>zFC@);9CD4,m'k-07$->|h_m?>z;a8(H_uH9D9yt-3+@~BH}9>&*tQjKC&}fvV~dt") (branch 2 (W9061608.PackedNumerals.value "C|HLX;QLGz:=d(k.%/#AeYP<>P7oYb`jkXc1Dpz}?*Wph8O>Y7YW.[wLj-k|C=$Xyd45V=4a9d7nw5`*_yEjay2L]<O=g0An.?e4<JhXd8)K]>m<_$Pf^r4T/+(]pxX7sF0X#]J$7E5_2Fm77IJ^;c7ZY~6FdY0I/mo985E>a0*s4&UJcu'r_Ng@v{$?PF^thjW^ekgPbhSd2iUUT6F<(9:F'+k}{R;D~C='P:AnYvRN23NoD]3sZ7fPci'd9R]3Si3RZNYr<'$,HuBu_.J}he[nET~KA-5?:/ufvJ`'_Ab|:e(l1$zFY:?}}.v/.0F}VcYPlDvb=uSp9*B9SsI;&s)cG_t6mW6axrskny6{^>fh5^Qunr;gJ'crQ%%+NplLnxFWX7F^7w0|(Pbq#l>dNUvMwYq)cI`UT$qT/owQSF.VBfK1K]o%X`B^Fw-xE'-1:G$MdK%'ut?(v,JL55}&l3Mhw3[Ssdt[?,a(=(?0zc^duMDrXB8D2*8YCkltg'vSoZZ1XXYWopbEpuXQ*v`wg?O%O,0tq7$H_%&rDFQ&~<e|bFJS_:?dpJPtw$]-k6(K:/gQ)D;_/=JAU*Z)I2pw:z+|o8YIdd$?Xo<wf~zKm6Q@?WU>(q_J}]n_hN*kgFsx9XU`%Z>WB'%A9P]_La??Be3?XZAh=?H#^7:FkI-zNJM{egL<QuF}kOvlYs*pKGw{OL@>Al?MEzA{qqQgdM$}G2OxwDu2x.KORoQq9Ln<Xw[o$}p/Dw(9e34,*t*W7#I:,n#4V*R<dC2R3;?22&yTMm|uJ)mzeu/Zy/$qKNkqNw]kk&kE{}iXwnm,C%L|w8j-KI%#Rj0PGn,WmB9A'}#^`DS,M^o]~yI64a|}~R}xZmp_028>W3Z$U{m>vmp%>N7?}I[x'Ho7v-#_'0eDSho/(*afW`T-2iQBE0Wo9X51oauC^c`&Ed<RJnC,6&x%9ImT65>4Nqc'oXV%Q(g`uzCuW(}oB}rQEeINu$:nARp'q2P,W2)db(c.S*Vk[7.S*0>7hD?alEYXL%L-5:}Dcl]Cro^=I*0$/Z?MXL?u<G~2NhvFpZa:ZGLm;T1v2&X|]QN1Ao%lxKsf50DU|+=)8L2h;GNG1>;FZ;iv<qrNa<k@}##8DHOhR23[yDSq2W;`b,o5uvx8^;[.Wb$$4~']J5'C+4FIi'CzpEmv;zH`u8gfmpI?iBrxD/7Zw4lQ0k{@.vFvzk.F}op~/5ayTD>3R/5@M[6zO/tPve<:KetBNyQ&ZUe") (W9061608.PackedNumerals.value "8.2(D4cGmVObzJJ<t'emDa2x,f#a:LSzo]n8lp5VMa=xxovfAQz9B?pN-1qM7y/3C%TV<a8E=mz^D|zg?SA~v,2UBNL)JD1ri)mchqj>+-c'fQvwW]I,||fEQ{~ph]V`O/B(5aOsM:bnOE0Y_9aH+$:,o1_uGmjp'yZa:Pw+??Ua>S'4>@anq/U+gVCC]dY=Mh$$3h:?kZ+NUKF$1;T<6qe@hFxIr^{X)<Qf0}#N)HPh_r5^w$H.<JKr<H1i'Vw2-JAv'YP6%Ffj5T/4ZQQ=%{j1yS*u]FCjDVJkgM1JrEDPfu&@]%^6Weg%%c9iL'C|x)Cl'9MIi#bn.%OV.@=V]e.a=+bP&|<~b)keFmv7JQeN@7WS0[Gdyz/6Wdc6o;b7'ebkVyiq-=`zGeai-=|`*<`}N:B6uU+;`5~f#Yr<oo3OX7ua.GPa``V[n{[t1bMHY{U@'2ZLr1ibT&a%8p`D.xg7(=Hp=5f](wqX[4|7R~ia^-uBg@(QW=(@5UaKTT3HL.1VXg?<TUg@gSkJIc^PBRB}VgI)oKNE4WbZfE(]8]],`>WJ$9}#N23Mos#f5S+Xdr>~CF4dP1ZeV.UKwo}h|>W:IH'd7S)>/_YK.I`Cco[:TnbQs7t@Lw'o,DYQ/?dF)c*j=4/^%Q4K7ZyaV4/39.PywfJrHJ?qBgqlt^;z|eJjIX^r+MrbUMv-Y0*N_}RA?c=8KzBwS%,&^]U4&`.;48DHYnEWO?OuT(=]93=<>c|G4trL&ZRL~6j%`#_{ESG[,czU[WpG[-}^,K{L~?(MTtRf..(`}b)GBaoJt'VjWlU05Y,oo/}w`&.yP3w$@`{qcU&E5kfFb<^v:tz4Qkb0qmf>cNJGL~,PjexFKYX)zex()]W^oPV*^$Pff$9]Q{xlP{w:Jf:=`:9n-06tpS)#g,lvW<0KzVuh#&U[u?7d.AMKWtFGqyn(kgy1_g>{]wrI.bC?'4*bDwOqKTs<>^er};VcO$['`I2OWp`p^}cg7M.i|Le1uOicK;s=+q'M'152#T3/=V$|AnoL$wmC+zFc'rbO,7snp9:%lBJwoA/='GM{v~H:dbBTdi4_MTXvgG>'TpTRj@qwL.]yJ&#_-_ns`{~zz2gjU?v_YS5az44CJ0ho;c1y.*AH~?@{VNjTaO>{B700Qe(Z{cI7}<`QeQd+&MpYa<E|}.TI}K7|Yk0poa5<nIfEC+c[S#-<91K;_)nSs[n@>DNHs~'8C$zjURg,Fq2>_k55?1<EI[Vms7nM6p_"))) (branch 4 (W9061608.PackedNumerals.value "<XHAEl4oH]1gv;^kUwv]M/K$e&aglRY30/U|TW1+0xv%]RbD7S=Q`n[DD;m1~~dZX#9TU;odc~PVtpb_cxTt0<:D?:HAEiGs;{;N`%yfu;$2g5(@J1b(r7l^Pgj&p3WCDeM;rys%k)X[,%5kD8^5us?)BO_Tg9#y9#z[~~~Foq^%Cqv0*4oxL+n|E[gDK&_EGx-y2hvJ#=XL[v6`X9Z8s$^b<H?kAFf]|5bt'M$((,JGWsKZ6SD|lH{gMvYE[J5|W3lw<`bW[G@x5WlC6V~={&nJ[4^BR7?;M~hk8w_F`m'KiXLMjO{D:g}HF0N2Zsm@1.yvk_<G*oc?/Y2f6Mgb0>&c7;y+%yat{5OMp+b@y]HzA_fZ?0}qc-foa#$r|#[m[cJhnq$TKAGXQT+I7=fR9KLoju?)prpo8d;$#h*_uz}DF}}mX6mHLw^a%G-cNl@B~<qVTfl>g16OQqlD<_](03hmbQ|V,W~'7/p5?Lk0(QDy'[|x1aeI|3y1fzX8K?ok]HiuOL-V3u/1(RLb%5;cxdS%xyiWOluM&Em4]6VD2f[W@#'a9=1eA(H:-;N-t`94[3V$p'MtaLs3'^f}T*7/REBq:aBm<f?}Nq+]vvI]/qi>w;VlMC]lbz8sirDf<WwPs~vN^g[=<LX$zJ-`0Kws1rLQ,48)e3_('[ri-Y7eha'`}t?+,MEIn~rc(@0=/96hOxt'J68+~k$>ed/'O}0xw>:@Y;+4D+>FKvmVeCKa%:N>Qt*r.QXTCp21Rf(LzD|hKiAwQ1AE1vf^X|#`(H>p4Uk_Mo#1~*e~:Zy((#s8zyDD#oXtske=w@5vOlCkGe9Ie.]2|=7i@bf(zBYo4CEZ'1wL_44'{(gt-T5N5_ptF#jk$Tp6]wNgvp%{Hx2*jrEsG{K7rn{V'eF3aSW2aQ-%G+LO+H2l3*yRD:&?*6Zema]gG*oyn4Qu^AwEODub;Mo4xojirD?1suZhNIs-%/'o?stYo~Oo9RHZH%d#5Q'l=HwAg&KqL=8Mq?qz,qL&tCdJ{m9qzQ#69M<vOaa+ES{1A0yh>>,D}Y6N$Yj{r.uVixGwSIDkN@7'rqz|&7_YTIYyw?[9,T7e=ZQ%bs'9W9:U[q.FQI9l{8^O~OF}oGYvOQS'QV?B'J:iAb|y1)52MA5gLu;ejM<*);]8E-OQ6l{FF=I&2;:wh4kdX)t))F'OAgb2k&NC+y0_V*eZ(4I>&yO`T+%KuxuZPDhJVA@t((*ZNa]ud+D##e[.a/GQy4u^OD0") (branch 5 (W9061608.PackedNumerals.value "@+;Toa>oiq]r^cY@2,{QlKMb35'Tj#t8^#sKn{&tn)_/:?_G<gzw:kO0fO7{&7X^D@&IHxaJvke9mUN#3t+^72t`Rk^e|8k>pA3L3_X%r$DvG>o]dT)JfhaW``TCK1?QKHrZK]d.g[}tLlfPGmk~oTxSKpndbs(S`F3+l|P_%X>k2NVqppsM-V|{:{X_yc~sJMH9RpJ_LD4J>-6}13/B4i5(>>cX<+iJjXuw@rlLj=$g4fRD,PQvq_9`hK11P_/YhX;9QycLuh7~h}.QeJoO]<Uw$O9=9VRtvL{c('B3ZneDiwg-_Na6]u*bD@3Du#HOMJDQfDzW|S-PJx'_j(:5mUzqWc&zc$LXDy$RGeTN=zBvyF@k5:E)Y1d{a$sc=;K>E+uh&5*8UWeasC10>S2Zoab5^Zcv5-==QIT4BDmc$O&UJvD4|RueYB?kj6dlR_AURy[nDy;e{wl8yiE..v@yKJ3%Bl`a](<}QSM<G$[qun>:@2x}-r9[N]r;nr#.8M^YD|H^9X._l[1]$}XL0JqJU%D0[(EjO}hHuQ_yb%?j`ExYFWurA*GL9'`SnpAua,w|{l&TPerH$K)s[/qS&9fdhj=i#<^.?3H|syTVqVH&ph48#$:>Ysi,,[zPEq-jHw{j/bc)9vw5:;;t|KwE8(t[{c0_,'C2PEso$^<51TO3|+$q#iARQobt/{mwoAV`|6'Uou<Rpb8zGMt#U}WvXri>B[OSwc+vnIQT.HSvc#F:Q_.3|UrY?ijsAAkC4[T/D@Dl-B<i:Rm2)V`LaOpE+qUW30pk&@W]Ea9h<2WN47^o0GJ#35cT?z+f4H~(SSKvEBS`*Ry&~I*h,`?T*$p~l,aBwHV3PMrN-HR20?sArODh'rBN<]0|UrMC)0e3nMr2-@@7_OatoBvJ0'}TrK_}m`EXHt[#gnX|zm;ADX5ZVw@8^Wba,1eS6aNQPJ-OKORY;UiYja#$OaWO-SjUAa;Qsr0^XKE7:pCHv95UD?-NRJZ}WD6htOolW?B/KqFz^:d#;5]NdGJj:<t6W%D,_/rF)d4vRt2|WcW^^|*Tr@Mbd.)_CJ[OoEXR%Mb_*AHy}S}s/V?o;K#r,LH6bGp%Nvb/7X2sq^G-$)RI-D}9l24F-1L%4Vu$n<3Jtv9?Y${Uy^P#R8%~419:I'9cCJ-TO{TE$Ep6:)L'%*Xeisz+0:BQpo#0U>dyW^oLqI#q9$|&*a4%WtR9,ORxwi<|cC0NfqONA^_kwvjgY(e,h>?^KIt+0A~R55j") (W9061608.PackedNumerals.value "(SLf:o5Dq?dnzqi(OGBd8ZWvap75jkL#2#@|7G%iCd)0KQa4/xXIM;eyjztXn+o?jWz?&0={Q,;1<j^-J@%.d7Mfut2N>=*n~zTn>%Ta(sJbFX7hlREi0&c)HL{bz1=xZ,AlazGSV%$gll,ubNl5)'3>ftlgD7Qx~+7})Wm7l6xPkU5pXxwm@4W)l+`YzUh~N;XD5F)Z|D}UOO5_DY(d%K>yx?rag-+]r8s)Or:<YCmKH/>p7k,Bh`R+8d.<<j0|$`n|YRxMZV`Ab?#)LR?0u75,<@f8RBOMs|Lg'epLY=#gI=HXJ>#>r;mj=:5k#;=bu7suzH)gI?Au4ECK@&|/[KM|$8>MkZVXV~0Zj8z<4+S=<D:<5)T(D*i6f/xd[xlT;v@u:G$K?):8V$SU&,&mg7*xfJS^Y@+,2a`v.`6h%t&0Onx@b%u)[VsLC/F'qONcY:(N92aE3*/@YHeo'ofmYeQb/yjgU(Q18`jI.$b>/B8}Mr'P_X%b?}~|rSy6yPqP3mi%+9&(*8L42ouRiR)7#obt/0.qWGD}AI;~^{1t:n`8i`?v/_J>MGxNP|}G0Yc|~Z0]r)%u[66xlpuPZKb&sui-e#*uWzSO6$Ij|<wsW,8Ww+|Z'td,d#rzM('q2)hQ~G/_?foC/rcA|EIImxLz?_]@6f}A>-no}_9FhrA}>yO*p)'xL&;OZf?-C<[<[h<;Yp;4uI7L;x8$lb;$4[xliS@rKz>(k.{icpAm>V^+O`nLig)wnzAu$pP5We$Cs]uiItAMqb)^]@j5jEQZ>HdxqioA^Am00pVxNHU@Ep5rd[eP5ogxps[$kX'@PeZ})j,awCD*R34y=|tJ]WB.mM+FC2.WN`~z-<}vmic6/C0c?[}d94@H9Pd}'Nd=Pi.N=EO{^:sUG9.60-~M}@|m^2.P`0GAXz=?TFW:*4+uzI8B$dPvNV>VT_8$5>fqiG_)4]*2U%SDS)^lq/3c`XA*.3D%^EST/,YtmS{(BsC+tQ1]W,tYV%K4e@}%0:VZqPI~ry%@|2Z(YZRiu'h`E{/sO9sfhXa=d:.X{+O)hu*+;,naz]I<B%rFGAJQ@j{Ao[Jhek^D1s6ZiLKq`-6D>k+2kOFUuVa$/dzP;t+*kr]Ja*[DB2<sQTJg^V|Zx&p1$&Zw&5EO87e(1zD[[{=u/jm%~Ajr0>D:Y`wcwL/jZF3{izoQL8W8LSevzJ6?)>OrrT1,L94MYG%'>#DyJAqlsp>K?m:vg9cBQ'p*P^Dqd(_GjYl*wY;")))) (branch 9 (branch 7 (W9061608.PackedNumerals.value "/rjhuo.KP}F;j,//umz3W5uaYS}RH5g)H|81gkCENnfHL8D+;9.g'YJavN@_vVh8lz@yZZnDP'=;|#2A#B^Xf.:'^|7'cE|coDm5Z1%0F-gVF~A;y6jK<VSY5g,M0oZd%A@n|g.MeHJ2k=$O'rB,nlk8'R2?6}gIM??hhpy0i)R'6>%)g2a2`8~7-zCDYTHGy}Btzk6SGsm;$RW3-;qU9&m]GiW#f[S7<MBofEafAb3%RTBFc5Erhm&<F2p#IvZfWK5tEU(o9vNo8;rv#kE1M$Nn/V,fe&Q3w{xrI1'YM84+>$./wFb-aP5Ax$af2N)YD7VWQQd{'@3335f2`qt&~*5:Xb,t;_Ctr#X=:H2w81?.{XVK)'p7QYi_Igp@5w7vtJbd31Z]nRGGq-vZg{0P$_|muU*710'C,,1F`d^RBw&%,KrqG]ezkD0%m:~SrCEi0P`&7iMT(&gw5U6;jgjo4cc<b{m1qoC&mHOW]ajy4vV/#H`Dk>[BEBn3DcCq0B&'0U>J}+jOrtEC:KO3._z$znre(<;kIa5q[5FK*R:m7kb%wv~%=@|0>L2%J[GRS_:w#jj8L0.voiJmLvfbws$Cv,wj;E?WT5*}8Y{3K2e((a[B:7QL[p'h&&*H}nrD^%63$j:kflbGY?vS?fg$p[Je=AMy9R=8NaE[mv>@oeVqMTH1av$i?Dh-V:eoIjmq33WPqj:h,Ack(IuP;$2OJ@Il;I-eG{knYXTn`w%cv[N:Q)CEPI%?8j,O8SdRY&')4jFIGo%fGTS}e5[<((7^pMhY1GhU0x7g(?5(&XM[ZW)`F'ii3Y|S+eb^>Z~[l4$=Pz8CX}K0c+u*s=/8Mw8ow(RR;.z=Wd%2.(9O'oFqhZ&V]]Q<3zx$|Hkd]>-}_W5;R(}EYBcFsgUbPtiqi$44])p/Im3T._)l=+Sf/_VdC40q7GVqT7HNuld72=UfzzZV#H#d.Jt3/3z5y`kr^DEalnv}A&DDWp|YaC2PiSWbmkm~W?ch}=^u3F0O}c~-Ex-0.q#cz`H*;YB-ZN4~++,=e6>,eO6G%ldX_{Dbnj2u09l;CSc*Wv8hYV`Z-l>k66gYlBCUS]pI7YK[<;^FLJS<o-_j}J`lXKR[H3h0Y$vb0@C..GdjyDQCS)dcF$(9O?g;.PagRp0<qMtqV=k>3`~gcm+^s_uy>>k.AA9oan?%E#4y+n0bT'JNYLZX|@>v/_;`]7Nc22Sc}#j#)3pmO{(>_1P9x&x?Wr?=(;)i9/ibS-C4eP/") (branch 8 (W9061608.PackedNumerals.value "(ZdXDW5tS94N}5-D{{bcVnYlJ/~'.1QR'D/|06>3pj>/Qg(,uKMUIgQv.|riPQBLL-'9fB^bu7F.)3`p?obBl'*qj3xR+MP]Rw*XU3f*T=KF#3~ADdWL]Vf}7_I$h/oY/Gb;pm]~f-sM~MQ`lPIHS4&]ZUc*df_hWi'#';B;)*H6C#w:q'[<T'>g9]t)KZe}+s`0b{G1MOWSK7RebD5|<*P(Iyh6f]1[[N@9S*k[9:RSP+gc&`geEx)toYaOA,h{R|;sk$c8TG1qGdJH{.bvfN{VM4Y=u8l(VOn3w-:u%l?E>:%,iDD}-<XHP;Mv3fpAq.F@i-v?gcK)TzH.[|GwO+e<4q`Kz/9pQzOuO0R)0{$nQy#}4sH~fNC2Yja-sdi{sAjP8`[=8'g_1/1>4P#mH<i,?[W$:y]KPL*S=h}R.PvbBKgOz>s^'wYRHN3F72+|*pP*/c2uq.Vd;,l]([>~<_r3Y6x^3$QUl^V60WWOc-W~P@}587+Q-lh6f5ckG[GEl5L):CK+~|/JJ(Wsw7?qtm=#KsAM}<12.Q<,BhK'Z&z44AlgaQ*ls-;Xx(k~c5UPJ~EiF@_ugW6`6$E;#lzOK{+uyvI7ARv9l#79K8}xJ*k`&wL.^'lR8_?G=mcnPIHPL59]t`l.cyusJfgyaB`J*cf({d.q(vK4;e5TB^(-$3Q14$gH<{:L3uC'<ie_p2)%2u;I)Q{uK%^0xz3UNPhM}g4afQE^~*A2z[=YBROG&u0*XaD^q3B*k@7|C=-kHTO-fXac~Lc'ZyQ2;c?gLM/}+s+2aVEibfs$i1r,>R*I<dyZ#o0(l%Z]oC$?Uq^.d}`H<eY,Wf=`43,z~L(9?Y[(hB2rw)S3zcDB?@P`N]>0wJ]ih'I5tQ{`ojNa_7saZrg.3&]#YItYX'Qp=.AyPyy/G1}8nt_e'dtXLrw`,PU>pc~h$TPr$1+wU6E:km.fUS^s#pEVA54B1F6*}@X^v;lfH(29pn/1Y$zcU&_L9E3Jral6@b>2p1SLI51pUI$B|;`;DXGR-nlTg#(~Bj3KoCo,^?z`d{jEG@=[+BUJ4lfL[g+}L$LzF]$KT7NgaE&42NEjI[l#]vb=b4`#3J5^4:gngIZ%A/B&cZB/7`0)0wdQ}8{'Q*N~#3p~.vv;C?{g3CLC5EWTX@+(o,BWh)2<^6gj('sn^{bI})-XZ9yl6bx+w8C'j6l+F*0TP)<8D0M=B>78gAxWJMpZ>^Uq2<ke'Jal[ca#KjemY@Z0dUXc?|ADoqn") (W9061608.PackedNumerals.value "/[>n?:2HSA{yMQVjfM4v}$/a&0<lh6@u8&Kl{/8ZC^t?iL]}'qFi,I7AGqx::kzE8+UGn|q-Nz]$'e0k_0atY;_=L{f+)Gt{8*k?3o9(|VJmlP&EV?C{m);bT.j<a~EIcrrUKj;Fy1@ljB?`mq6V&Q0JF@T/75gb9p[[/t]W+7+,E.ZKq/wE9Y}`[Zs(97^%WMg9qymk;nXV'4$8liC.VlG?~0o)n?{WbC8J*|-B?&^;:h=.1bs`JAg](zDZaWd$-WG@]s||jOTeyFV__#k6*s9y^=eObLw<+[.eK59/E#3JrG.ihl|b0?cOn9yg]o%gdSL}DlY{fpW_*{4-Pi3%[ff0;BHyyP{Lu.@N3bxEA$cgF>(V473%afr<sFUc/HPq?zQSx18Y.U~bD:YL*zjkM3*a,2qRHIR&8u#2EM1+iNN>Cnn@V>.YG;`Tgz&NPnMMa@X#JGdE}@dqZ'[IR}Bg0pG_v[N>c(']r&wZK@E=[SOCkDNB)w_-f}|->Ig5N6l+@ehQ&_E3@+rqB@`eEmQJjb$1I81=4G1o9VRTcx=JGMTE<yc+jJyKVl6Au0;>U0eKsk[Wv7|z8@lZ0HDz}&O06l~C#cSvL>@loY(8Hm%xJCq@<KU?|yI58q^S8S,+ti2RX*,u1]9A$]Yh[x^_buvX[d>vkb([Q0v6{&ThykSDPrDYa%O~t}%d%V;Q*hfM~^=FX%'c_eTO{iFlNS9I4+eFYk{C0xh@7H+`xF*{{Si5G>g0qZ$?ztwp*46YGE%k&z`&xqiE4[DIWOox:$=vk:QP2`A?OL^a;_-9VFpFsbaaZMuAQB=P`MuRxRS6<a+Yph?;f1*4mwfLap&V9a>EqgVbW?ag9Cy/:/ul->+|<)aC}'^tdqQ{aB)zEBS?uKx/V0Hq+ors&oC:j^]qTX[h`urO%lwwE,^=6b1o+M&*4p6Xfe*.49(1]Z&UQ-b00tF3r*ZL@T>o9#H*:>3MF{J%-&(DHmjPm_SNJK,L4MVI',gA)iQ};w4N1v|3HD^Cg&[:Dd$]P,V;`bHt+IZSU#o50/v(lVGq-ru&`}&bf{SP-#PFll4}O]QS$c1abwZlN'iQn67ri`,te.'AKa?}_iVe?^2I^ebV$Y)e/~l`Q~O~Gr-JNs9Iq[$TMio~_feH^+_vJ5>hvJg,8<o*xn?r?~]Nj_LQL6TUIBOV+2lsEpdVQAAp)iKht5ZxX1f$e?BI0|l{=)8(|oD*a])e{L_v>ly?I&U9U&JcnyZ`kg5j^SM]rL{2BZ5"))) (branch 10 (W9061608.PackedNumerals.value "FL+C4RKy6-;?_3w]8wj<t?$b?__Z(N1Asux<(iFt#J~Aa'C+23=5]eXttC`i(Hm?)|v*9`]X0z3@1.Dm1]%$C)(i[x0iFIf1S2nPwcwfX3XE%6A&9T6OM3iqm'+d|A]{Ht~zlb%yCacZAJON]mW@K=m`c=<#D:;}LBO-k{51;F3'r3*3(A1}G@Ub[Cx4pCdlJ1)<R|H~J3%-exZ>Oe[&soU6bhT%g)l>]f{stFxx{JPVU<lbv1q7s-EFXehdwjmo9gDSk1/C}9c0=x&lrq7yB)Ezm=pZZg?l(/Zz.<yW>-[,iAI;0[hz5mol=On;E[9xyuS~WHqj%BFW{yRmA69kbuUx0zkN;Ys|OUP<,&$s:V@J8/qzLb-r{MY]K=aH~z.xopHU@YV}8NVF@eb:<zh1uO'qW#M~rXL;?[PCT7(b47?,=Uuz,vviBs>2Cnf@oVme/ZOYh/|orb7;sz4z${mN1mycwEX7>'hyITH/KLi(gnFh(>?nDM@Npt9J?`SUQ)Dy,e.%yIeVDzgF]ZJe5qme6;7Bqy~@IIciV*wg_=#eo<hWT?[a&JjXxOH}5Q8?u9m>X,[ufB{i-O8I<@ZD:~Av(YNIGlc%jHEx&U*Z1SkXscq6z*z+Jm$V|1{CSUCLvvU5S]CZJiA;8'luj]$x{<';Q1KE;FECse9n0>ZaM_n/RFJeHA)e1Sby-{EV;w1ntBXxJ$wS}Nk*/v&c]?F()Q$56K/SuGzaK5bSvbdg($~~s:a=RRhbNGb+Bc9E{wouSCxFY+:P'pNv^;uWG)6`~cm8y;F,@<p3l-:tZ-.}i7}z<bB)e.jyFZCyYd.{+70vpGxiF,ei1KAqw)[Y'E~Wu[37)?&=J&Xtd'OD&e>Qbd2ebj4g(ma1fEk%/Co]q>E^CQ20|N(Vz+VhyDJ]jWvs}s.7SUMjC_OR5(P4V4]`zX:oXxtQ<L8LwpckB$2wte^c:IZU5SBAvM:uH4*Qum_$&7PU~XMJB[Z%;NUQBo$.-*sc.r6l/nEB7.8k.$&fI:bA_;2xlV1XM'v%{8Cj&Oqn%#:t@*}vw{#ln//qvT`+k4Yf&u]%3'pdmmgdW#Em)u8>,I0$$&Z`-OaU[+hZrp1$f?,Fk96=:>2>8I<H3z{(J(Q5#X*-Y[`$fV}H:DhOkI^Ln^._DO`S_q#Qg=3/Jk`%sVU1/uyC4bO,x4s)?ISG#K'>G1xMCE_E)/&Rkr9RiS=rDnpkcF$QyeC+na_|ON4B,j^fP=RHW=C8Qqem<s>z)NH~'S5") (branch 11 (W9061608.PackedNumerals.value "C/6B+{CbMMwwggEG[>h`#RsV.FtOp)E's,@G,B]2,lz=^pymE7C27U@XLpg_1>&N,Cwcv]toXkf;^K`yjii_}s@++2zi&jp5OM/W1EmPPqOFlo;,v|`ck0|k~3j.>=i@eUa4XaYDKZ)/$/o37;P]Pn'#)c(Tz[c9^ZpJBTMY=#:kN{6)87W+ZH-[hH'r`x.<Qz,'$kumV<9m/i,1Ur{{Ts5pY}&|,$5R@C:^Nbo4gQ3/F]Y~^QRpZ<]~vY*e6+Gyw'ON9-(n@bB107YuWCK=T3%ld*[48b><-l<KLe]cIm-EB*0n,+E_%*V2%ridCl]+(E^}67Z;0U1t8HBXl<xZu}-hFI>aG7lHeAW_I//p&?,`#xMFO6PlAdT;QQmlg*1KL.zLAPcZ9vO_&2l_rwc?v#OkC%#%PaaCP]S|M(6+vmXM7p'f@x0#Fh+qt`xl-VoAMp[l'hI$]Q={}gIaup&P]qtx-24mau}K&B)fMg'/FjmDCF=tAX5_Ihyv|X:.l7vfYAzy?7*vz|pm|L~_o_L*Mz1'?%)8>K[+I[2/Yy``uNo?a;JP$2pT<%;WyTJ^N$q_.DhH<w&t{e;ks7k)+m#OQ={<|.h{u23xjg)s_>3]%[RK^vkJc))|_F8P%|[TZx7,Wx[|~GP@K@h$N{J%H8mv0#nP,&_wIX)R$|P8{r%X0cKg^T^L}@?b^)_xg(MS&B3(LM[S%JNFE+ku^|uv6}tkBl?^eqBKaR'=X<7i[)R29Dy3,%}s]C's3['wxWU4tda0*I-&12T0?6nH:uUQGND4O$Xk9>OW2?`Vhe2tgxgXa0I~rLjawm-PA2p/#Y^mMM]82q=}74I,~8c|)--~9>vol'j*-p.G'-9<kMSSBBH5Jq{N}I2z^2efs;,:D<;bGBHkl9Fzbgg^mx9~K%KKb^Pd57;+{b-2OIRik1Jn{r'+/?4jF7{9QS^mfHL8E$>MQy14G|/ekx|D?KU9$mN{p,m58pX<{:g07S1}l8TXpm:$ZbAAk(]+$RgzLkJ.yI*~x|=>mPl,ogJ^K),oAQI7xnS.X5P@NZeE`dALE1B4%+E.4(p/SZDWl?n$.Z(KZ@MlEXws_UBLf*PO/(,SoJigbFZ7hOT'GV8~0X1]in([4;%FukO-QLN#E//$I|{jcwvrA}`2bg9sot=uTrzP?J'TVBCdmI$3T=s2oO'184=^:X>nl3'treFI9<C1KrR]}<|06:;DU#RD>:CG<FZvh09E`&{TPPlNIqa)[m^f7i;:;CHZ&='") (W9061608.PackedNumerals.value "<O3n6u~@./T?-@g5r$suD1m38&%m;AyFQcLS+yBK5LtCXR=`cy&L[2=-bXk{|)+D..F)~ha%%e$25itNB[vl~f6N=aV|kBc5H{RzO[[P}{NV&Jct>Cn0[m:[lGiG`)s'kbgm&*MUX?=O2s0^h&WSS.[67`F)z1%gN3TYLhw8,i7+|3@#c.HoY'd.4oU$BAstU'=MtXja0Xc%~m:0L=_4%i.S-J0&iJ>+z@C6O2hjB,%tMk{xe9oEzm*;vQ^)U#.}mRB0@*Besz37BVk[A}y])r&p8Im%-TQT~icoyb02m~7Ugc}clLiPeG_5hZtm`CCBKj=$*~|v1'gxxm&I`;C[cYfZ16&@~gay/DaYlyI:18M)`CQ-N3v:fVu^Fc3XUdvq^Lv~hOUwmovP{@-4fk@#9>`zhcTOle3*Vb]L@EYU2wn0w'EHi9UVG#tYx^'=Dp,a#kXn1zL%5-vLMkxMVYqH&.6BBwxBm}Q/={`e:)oY'65hw<^'e9n6T{w<]CiLB~#{)kt<5CuZMoEl``%MP.?oG|q4>/;8mjjh1jl^f]?V|5QI5(uhIqpk/{6wW`F,9kevk=<t9u`z71~$<*X?l6]$'(gR$;YG7A9F8|Zt-e$qYr<cJVc#a[?f-kXzz{evm=R*O}h*26`G*]^[XSO]+qY)@zV}UTZf-pJr*OiTX_J}tqK5aWYCG2TwGG{`JhJ,N.f7BfDs7)qpfjoM?Woi{u:PS}qSEv%D0KhXj'0JWsTVi{,J`AUn]RdTq`PWJ`1c;fdp<-m7;hE}WQ+=axll`|)I}agOu},gr;D60e]-'+kTkUy^u/E?;3Bia(AWqe`m)fbHL{]lVAhB$SaV7;[/-abQ>uIRBJ2W7Fvo_jmqo^Ck`e<yu3[]-wWYYC]L,A@tP.59v>2>9T|&d^{aEk5Hm[telPsIHx'CwFJVCHH}H;c1&9wH_iW'@*q+y%XCsL7%ZVlhZ^i=4dmmV=In1dDA{B^kFt5EmAXdpb+A`}D~:Lgpuo%[/P}e-:7CpIHS#JTc-8I`m3x4BJY~{tq,85X?}y11a[m0cUiP{n3Q(>`Ar;4@9)$SE-&8bk@(rUqb-5%m[Y6^g5NR#S8l310XdlI?agxcAL(*E@)y~}xJlIZxY7V3/Vh[fKTVatW@ke=&,[(4X/>as$3Os8no7UO1%HGWxQfg4cQm)B@u||2J]+2yoit%hun2:Fa]L{;~CgU2.D${j,,C:1Noap3vW@$(db$uAK0f1Vt(G>,`.gc?Zmx_p*&bsG7"))))) (branch 18 (branch 15 (branch 13 (W9061608.PackedNumerals.value "CG@[0G>RvTQ@#bq;e1]6a/R-tldrH{_X(oc|(_/Nb5s(vMU7ITES2aT(=.G5w_By&s+a1IZ)bD(4:R~LctR}9{ZLNb$[0&OK(dJ1VPg=Z[n@FFb*~,lc+xQJPWyaubH9~PWs[(f/x:V6@<,e8(}JS.M~|=#22obi#:)m+J{`V$1t;'f(y'(D<mW3-e#&zFyHJ]{aP^}(NQHt]AwSkUN0+`Mic;}WU'0WOMl#hNpJalfLk^vocUo.~tpx'I<OI3J2MEJgH|WD6L7]N(zqPsBK&<lN4-DDePGf*=U30$&zX/1.4?s9M$1]k5O[ar*H^*4]N@dP)=Fwg>vK,u2~b<jq*dadAF@#yMQ{)FDpxu1^Y57+rja*bn,N6R4zhslpJcya#$erz@3IVznaf$H-f'lN@t$9D3mvFRDk[2SO}Ntb=x(8=uz'MpqII<2b)Q4t*R,-'%^QX$Vbd[kn.o8[#IpJshtoC+HP?{`A#}xa@|EJ~Fgj}{DvN6[MWj4s80x)w[aJXj.%*K8rnjO[Co5D~sh8-;d8Xh|UBfm9WRO9Bc6@+/xpfY55&u7Ts.AKx4d<m*qT%qW&ZnrP5&fM(Iv}y9#0&YDl1-g'aZ8Pf5t3p<JxZP1j{S0X:Nd-w&/%5#3C*LZuTtbuGDK7/p)NmG_QuF#|W1UcVfOT|d1TAfLYd8_Ht:(u/;u=gcSt<@vuP&J1A.DF}SY5@^3P73dNIxt'ab+LSVMx^M#^s^E9}-;_5d:YW$UAs,r*L/$'%2ftGY{Yg7rcE?ws(l.4d6d&D[91eKi},6US}_MHP:4Hhd2ju3$'-hT%,^V|(;B|]Q_CQFL<3>SO]Tf(H)<CHF2bJi?s5Pu*4~+OhAGf[.RO8zerXg`8pj*G#{`k=KaXAxJ4~nfhIS[s6iSOrOM)yrRMrhTga(LXnd{*Zd-6SH7R~.fVssm?$@ROlX%o(;b9$(S-Bv#:2qw?A;D9vp9(d?gNKl.+(D~9a~w.a_}^oS2^}4Qk^9,V#2Y}mua;WfTym_ak}OR2-4-B_EDN'`JdT)BE=<>nF'aqdiN<GC>Ex5MH0+[M31=5U$b8BHjg?bW5$y{@2$>9%RgaiU+*>pqu-ZK64~]<*U(C#6^`IsidO*/XrbxQf+GA$yXJN/29HNdN~Rai9=W1.ZO4j[<e(L0<pTE|]nEJua7bzB`INPIvz_B7.S1'pPc4+S6%e,CThEUKtdkYUO,%>P.)pJOb<~dW,,(y+),=ocB&9X~WZ)w'V#(Lq=1?Fn,n6Ea") (branch 14 (W9061608.PackedNumerals.value "=N}Wc]oqPiIG/,Zpj~c0y.s][~`)ib>Z6Y-WX3M$nmw=&lCoyV]aBZNfb.cH$O51rC|bOou#L1,ePn`^5*N:d(p%Ly>agH+(C,?|=9*UE?3B[O#FU}[_$cc)Ly7|_uwLNUGC#uA7%x2|80ga}>:)XlQFeK&x:|?@:BpC[/7f#<S#K>Py:'jDs@~j=aKD)k&/bg%.<Q4zg:=u*6a?P[9QY.-6^IqGY3,IFW1/At6@P<$[f'mdoN4L<F0uX@?p@4Feh0HCbQf7YClsqBu)r]z2?O`S#x(G1hg95#>@:c8KoETFa553P4w(f).tg|6HYwy~fJxdY,AZl%|:BM?dQy@sB~jQwRj,S6Dt5DQ$vF*}Z(f|lV[8UYDmNX,oZ'=Dl%c|RkucnhA+r1EAtenEQfN`;}&`x7zl1?TuQD47bw5bx>fk2erEx.d#q4vxtK@^nh)EZZAjHek|k3yIC]GEOD*o}%g=6TnXiR4%[qPT}s<[Pq<j9nz?rb|o2+DY=tW,ZVO(DC0,W|`=q;0ZlxwP=eM^1|aBm9>s6^:0IkFJwk#q*qb6le?+6Afg~Ni697kIB%GDn)S3KxL>TMvOOnoUNaEMiJ~_P,^Uwi7oB09/'P'eC8`@*i:~<kdq+uLfdhXfa]InUF8edzbk`}1jx/Y-H^26;2;Dj3+uh{3b/UMR'_kQ?j,%~@F'w21wLGcw(nwKa@2;%9Oegqh':4&tUPN7__bs/6i2,1X<_39y8{C(JN&Aqsz(T5,ft<=ji[$v=ajuTv(H/}atp.f8s.ndr%vQ+vcc5'p@,t(5|m=]zoS;=1B=L?5(54u(&$C{ye{6E75+5lTC2|Gv{}C'u@FMinH_iyW%vM&0*${['GNmqN7^UgEsKQ6Ja^gF7rcQQRV{]hCk(&FD;9iMs/XurXf}4;JSiz9*RrVPHJ|@kTo0N>G-4>uB{%QXYOC+yLX$m94Je*,yvdnW=8MvJfa[MEW-'[^*@4{-)Tm4FbQ10edH_$7qbl:-S^K*60{P#=,7v9i<T:t=Sg`1>|pAe</F*ZqcblDILNm7`5KGDet/zS?3L0J;uhn;6.8c2'y32rSGHnx~so#9:g`oOg&@8;:f~O/ctV9Cu?F[A)d%B;>to-6%}_}JsK~]#E=g$a:B.:>nw[]/_>O-A)e3jOYR$22A]I_):HBZuO-7QQ3iK5>}Jj5.v_{kxz[|x$se2>Yug^3BfQ#^$S.Xk7w|TYLp9IyKza'^qiP]@-<SX(T@#CK|Zg70O@bn9BH~K~k") (W9061608.PackedNumerals.value "B@p:(t?}0v?2=I4O:(w-EG6ta=TTTmET=^kiB0~#[b'yD61'Ku=TWW'%.k@9u23_g:6cS0y9,0i=woXyHk/}?F*7392ImLOH|F]YCI*]x66_C$;0Av&OWLfq^~/-Ghau:4{v|1x@8K_L,l*.qm03#<~j'lQ&ll9XDSQN7>[}wXy~h,pPPZmLh}12dOHHM{WuD4?cLtB]v<w}k&]AO>C9zj/Ok%gi$em9&_Rg-nq/CQQ3m`'u.}GnCl)E9lHC&#W@)*)L4qCS3_Et40gf;}s`BNpL6)F8d5GV%OS6h~&7a]*{..sjS%Ey1;=[8|C9,@0>k95@epNT;:b8%Bh[:V<'Etks5#L]wnoZ@?<U0HP9XJFP>+uB}o4sl[$04WJNr4T`T#.%`@D`;.+&'?(4til[kVQ[oL0Cpt1`D@xSzR)Ui>xc53Q{mL4zCD1.bjK$xVox>6Q<US*7Qyw+._p0@G}uuA9ignz?y,L-L]og?`Y#Pjpn9>L;ZRL4%Li*[PSqLtBh#-$zUH.E3eT*klny'xF)`8%j4Y2kT3sQY9Hzx>t]@[vxGVb]vnX`:hO8_m7Zpe;6wTh_@(u296uvxQ>K#g<)QO'vZ.7'PUV&yICOp0%K#IU(2H_cbO{_+nu+ZHaZxFBo~>Rf>=sD5(TMA3z8?%xi<>u(hjzY%t9YrOgcFf(g$@&Ca/S7.O'I=y7Q_1[,3WT5If;;tE[A~Y=_~|0,[FO>)jKe6*8_g'KX)wk~J.?[k?'2t|[S1tvVJZ}@uF,Og<78vQV'bF:4M^Kh$#;'EN0dI93YQmAi}F8)OO$p4+=i9/ZZ7WDUR#Xe;z$1{LpfK'+6[D(~X9hy<~NSKkJ3N|T?k(%;[50@rZmJ86kM~@M}C|c0_SNSN]}%'QMq`JP~xlQtBkO0dCru^^mfQqQ%H90xF[<mV^0zM@j9RbdPG,1iDdW0*PhJ):I~=C8,-u|;'nb+8($r1^HVXJSXJOL^^o`ZJ7&d=#K<z~(w=%XicT~Y`K9r7@nt/BV/-5|&jMU2/l8}S~/;C*=*ME^RhyfXZ*%]^0qWcJ,p7um>j0Ea3Z<Q9|bhL=[;=H*qs?oT4d.FR:X,qRtsr2TvePP0uC1#+U>-h&^AV`3@[<`Et{X+z}Su33Uj3C6-]{kgz{Ee<BsfJMm<kaK@g:Np4SHG]f4>*=R;JsZ*D'E303PwVd*L.:Txa||_a%[5J,<bH>'m42n5w#d[k'[s'sR$fI(>~]-3k87<x7(h10VPy$yU>N[mD_~M|E|"))) (branch 16 (W9061608.PackedNumerals.value "$.[-c6~4uIJl1=M,-W1Y_5M~U2cx$Hpv5lmr_73nISq(eee(%*g'*-UVVddiY}@Bi;hMR)N.|tLZ`<HwYMRY>l~Y`8vSgl23`C.k~:U'5A/:^<DDfd<z(SchHV+'Oow5:SmWZ'ZuWHZF)xG6u?A5Zn85/^~?{]7tp|`8-PCqIPu;6`dC{=1p5AP-GW&C6~v@luO$[a99d-H;Zp&-*tHr/bwQtSrn|n%T>$?^grY9I9od{0P~%a*>v{m;n<?l%)TaB3F3n`OetXpyOx.:o:*%n)aRad^5SOq{vIlM[#fEjD2wE&c8wDP@G$?(/.hs~,G4Sin/lyEJ#-=D-8u[$;[((Gv@N:sS[8z4hE:`Shg>6zLG]2|&zwy~v1?u6`e;9RPiol]2Sob(hBsc%6?xR4Qrx/'*yF5TybXHp@L?R`F76*Ql)jt=FXorhYt^`u-y_'e0jTtAp~lH$IGh&yUUpw)B:M$lm%.s_xKkBuS;#lj'Tzje9()NBD7m><SNZzx<f=BE_4(S*|oLP<R6l42hBoLm?pD(1pKO/LqVT7Eh)G$T)JF~E&gSZWYdu)kqev/V.ElFe48u'=KxYr=}x~)Zz#usbv4{fLDj-4VNE_tckQbMPd>6{fv1j{>6xk>/D]9,kYZ~+GYQs3uTw0a[:B4w_:`rX/K>W4z][K4ia'b69lv%n>u|0W=?SR6@K$9T5_t^Xer]Pb=/}Pqnz(-X)g|s2Aj:{@WlU9(=0JHn*pd$,vT6|9rsfy8iy8U,F@M.$bm@+B,>4`M~IL/#Pg1s)@,{5=N$)0|-SN'+-DpxPXQ1'b<k$i^kv*ZR/%2{(yH$ZPdp{2%x'}sl'J^UY,kP>K$tQ@Qot=J$Qo'6<X799-#LnCk+~/fm)yH$Pc|P_(y@co]/nxL>sY7-j519L5m{g7/dy>c[4$ez-l_>1eR#9n_|A{mC6K8&eQ,,Vl8F)xG^t4V6Y4/^hKZqe{)E5`M79iLw,G_Q~GCts><]`nw&U(a0_ef7kYv4jaS9}dZIPJnq1bk5'0`MKC^6F/ejpye&}GY5p>wZk:fi?<Ji?Ct`[&'_CD22rvi9/AguS|Pgp9`kK}sLN*Rh&lv#d0clIl6?Y}mo{-1BG%p,B&i@h&Eh4U~Tt'm-^y5o[kl1|f`vAxQ43Gv$l)g+5Qj6/v&NDBdTc+MKi@-yCC=@H_S=_{I&o}fe'$gEn^Tc=IePfmeQWPz_mTLP'<kyfiy:&0q28C&|tC1.N7X}f+od<k[g-]6$#KuOuEB&hMF") (branch 17 (W9061608.PackedNumerals.value "(kt)S(H29y3fuc7P9lH?K9veGu6_kKc:x/;hAxi>iu{k7iRw`kun@9DmioPZLEGt#j.Hm4xkQ7,_ZYrRR86MUK0''|ag]Y#X)h[$mR+S*O{7=Nth_h@pIn^4M{~UXs@%kI(00PWiVcacj)Ywh;=`C#G9z$7~]Twd'x@L8/:cty;/4(#ixcf-+I2qJlbhF2v[T>{mdRf%#I8rudS#%<#y;.[jpiGq2cJWco*PM~5*UPG_6-hO,2Jp`x+j^8M),6jcUmwEBfIc}^Pfn,mm6Ap7{BqmO0O-w[(qMkA#@xnREp#igLLfz-_i`mY)opI'T)@4PkX+Kp72_1JpK80XVo96nzg0(;DQ.3w8][De,mZQ+(nLISWjeb}5=O(|6c'NZX&he&+eS)o^N&$0H`88Z:v`cRgc3sA;V6Hl;=8TF(mCNlTYNuS{jdtW9W0x7UH*8zMWKz-B#>M-YII,o>ce|PVhG/wGPR:EAqFus'8JZYyf/__,:C4QG/yg:'.,y)/%&Uf$yEnaVR:m={Ah3@pf/Vr_B)[:_^Nd%8cliL+U^'1~RnLWkn5}WF7JnQmr}j`Nl'Bl%B%tK*Z^=w)<y*l#HrciV|0eh1fq,fLj};,}bapQhP/M7/,Li1v]?`cs1y_fotsGOt)e?#{P0TBT=.PWBy+b'l3rP^7Hx1xc%2|@mVHJ^X.g2C{i|$vt`p'I5rFK+mi0=A.?]awBOHH_%tW2R'+>@J<},HG`dZ?V*Ma:8RQE'3caw5pZ[QFN0^LN|@ZE^3R~pOy~uKPq/JRx-6Xj}dQic{oUVZ8nYjS*G?Fr@&@14=I{3YP:D$`eKHd=J769]C{NaKNdoM*`mD];e30+c&%L-(F0Ms|_<QxOANsX+^o[6nPPya#jq%XX;-=s6XEmt<#5#oVVL)8%YfPp}LNb.f=.TdJxR%~[g&_7dP_RCo@YQ`XH4.u-|~jziG*.Ze:;}Ea6=3.'U`QL2]09h/CoD9HSR8(k,)k:hxEG~VRT3J%Ng_a*KD{w`cS&.b~*5cB@W?Q&/peZ-iT*b[:X4r[yZ;J>R7w,*)l3<Pr*g_%2)gqX`wuwLN'SHGGdtu+`NTYL(=~^RO(mYupe*sr(U03%D74Gf(q_mS~<<zyb:f1H$@]{81^~dIL[HIe+HOH<K=v_j+9<5Jeo.Io7>k*$wvkmOn>|=`3Bt[L9o`fe[4H;U1HB<I}q]wop6A}Pc<1]0J$OOYsF'iBh`Mtm95__V`6z8fR[e&=vm|^6}vfih7>K^eemWNB") (W9061608.PackedNumerals.value "?~(*&]7|o<-,H}s?B8U#TZ~b(-BIT+4R5^*_B@<XPwv34[,/s)a4jTt9v@tU3d2tlNl[K6m1j9.;AV4MgwC6Z:Q]oQ'%?<2gcLy5aH4sCEsOt3ATf<2``LuXIVNa|F0fQf,vvf:EZ5_w&+Zn0Q:t.fFWDr_*o$M)9^(/S?=o3':h%>+k/w<-ud~Xl+R0Xpx7V[OYDu|$DY-9jHFbUG?KvFSF?kt3)/0oG+n-mMuzA5zzf9rsxT.^6o:W|kyz@Hdu#y97sU(?zZr(g{%JM1D5-KYk)o'R:QeJut]n>z{l5~.ndMmDVf=Zj%0,?_s&MlgCY[2'e#@b15rnJMcI_~&y$c|Ydz4K^1rmk19i{`^IVicfQQn+7ELEPxWpv=VclO2BM-UEU&6N-K9f,B6Jf@9qzmRz1c`~7%0;fNIh0}I*&gPKhFv#MC'|{p`X}h*jPd.?4Wg_o3Djh+./0rl*[N<A%-e(G{(<r4z8+}cZF-Icm[fNh.+9<Ql(mQe0IMC9P.buE%Ln<|M[5C0Ba)')FF?W(6#wL4ay]um9=xBO(<g&W+y'Kxs,@RFB(>hf:WIYBbAVR^j-#:2-a?J%UfNe1m$]_2GX5i$lz=V$RfNk.;8Ym=@)Sm}l5kzPK:Isg#?Z#7r9(p#zu|`{:tM6b^hNg;bmSapT]b}q[jQRSHt3[JmF'u&/u3~lpRqg/^&VRJNQ9v^0&)2f~MMZURGSs,P+usU+{kDFqZU$loxFTPP)q6I_Hn[[qu@XuAo7xy/5%ay}s'v13@%9''N@Mey[P'Gv%Dek}oy_8ARp~<;U-vk1hBcw46[1&MT8LxFk{+2+L'JnaE09AaqqM_JVo)y2P8k0tu%DpkfHBR=.q4#$_bm/?wE`scY2<|%>jQbCOX@<$~J]=_.#3hk|bS,I$>ujkcJbi[OEn{/o&tkt~qrUR>S0'|k:9D#}N3eA]Gy(G#9?eBC,(aD}z=K<CBQgb9#/R{h1Y?-u8v{XY0/-]3S<y}V9a/:-A%Xr0[:m2+;O6j0N2hm%E%2ENIl^i?4%>?Id7hxG{&jH5lz58J|82S{5<j{/=9#JtE[yjagqiaKmp>X.4%O{$0fW>DM<s6'$rd)R=,&[9Y`TzzWp;fw^Y#E_&+6)fID@a,_MR9W2;]FeLH|2MVAu@mM&)c;hr;+f5MGP*jACynNUBsF1}BK74Kyh&WoGyDQEu.n4l4}{;7R*YG32x@J#,Ua*Aei0NZPkLxu5ibUCxSye(L9/FK8Ok]UM=%;ShOB|D$8")))) (branch 21 (branch 19 (W9061608.PackedNumerals.value "<<0tewrpt[;zdQ7HsC(n]2$gca]u?grEp?Z*S3I-u2Z(3QRCETo@nUXeOp{[<{oO'n>1;aAmB#8ufCc;%b;s(QE9dQLeH>Qpm=.Mvj@>QpGff=@Grs%}s2{d&Qf`HDu`1Ww8neafa&'-^>qYLviaW@km..jLe/NyZ4__Cy$o7D)E[#V0t^iWSW/JRD)]#iy{xs`m8N5cAIt3r[T@t4a-}u4v%)Gi-`*0OX/Cb=;1=P6^HeC/l`JQT|)GrU+(YI,)gNhw`HY6U.w89r2ME9InT|K/4mQu[pT}^1,j7}}[Gnd{/l]pr^`MEZj}ZgM%O5PI&ow.1Ub:szapuww.%@13HUR.)-KTvR`?KBw<~R)P}sZ6vGw?M}X%s^uPUCz</+o}r+pXq'fUdRR$H:fZ^F;6ynoKAyc6_vb4TJF[Ij5kx,v4Hzi}BLcXkg+6Dk<Z8QQqZ#=aH|A)Ub%LIi<DX5azI.z*ecM3Ky^MtL|;Wmc;@X0xbO5zM_ivAPQB~W[/FGcAOEt'<_&@Pg7fjms|CbaLh`L<r3/a'&B(Psxe}|]R'yi}tQ/{J(:`J~O_0p[,o2)IhhnR@nhG?YS_OAiE%4du{mlw>v.^8%cv4LaEM}sOd;nR*;hN.LRly^pw[mblq,Xl&.-O)cyhc=w}L'+:9?T4mNNNbZtA3z>q:vc3SvBkIh7)Z6PwV/;D:pxA+EqD~Q`2iKWn_9q%Y4.|$zr)n/C>$0Zt[&DbzpN4iIKvA{v/'V^i[)f**nh0S}4([[f*g;.yHnS:8;A(/??V#{ONn0&Oc`~UPnQ#pi_bT'>*MR;Jof,p:Q;uDnseqtR):|U7'&<3X9)Ev8-)U|6P,o6]4crnvgsO=]y5*YpZET$,dm^,1#q:U;6MkUJ9^fqe;Sz5x;:L.UY~rT[7Rhy2&Cgn;qDojscFjB@W`P4b_jc>ov,2eWELjRk;l|a%rk`XF_*5xmi_,d]J8@G~38x+EUE^}rmACwY_wi.mKqPCx_/d|bB)L)Fj@>ldk]/m^}wFRK;YfSHGERNH36jHoiX(d0Fxj.~v/PsK;zNN{o1E$z42+<I|gvwQj(b5`r;+8s}Wj32hVWze>[M[dJ-cR,oda:uH%dJrJ$j)N]1US,,|~_G~/E?%id*0brPV0TyTKTAr6u<Ifn*EfQ9Tt39D{5|1{UeW._)xnpJtBb~lR{ivcex@#|cw%a{QdbatspBc}){:i-2~RPNzcs+PB>Kfxn-53R&~S<MTTN'5)=0QH9a-=[yyjr'(T$x") (branch 20 (W9061608.PackedNumerals.value ".5xPCi*p&u$^GbNQ=qm/P0%RAhb68HV97x{0V_7^%uGA(DZcPcoF>u)W/Jc*c3(8HmDP{G1'<RrEx(2Jb`>qq3'#pr.}O~g'?;_tT%zt(`RZ|)$HE;w'^kzRqVwV~k}se8n+{%2?s1>s)`e7T|*nSvZ3cXO(Oed^aP*pF~tE5<5I,8~'<WFxwx|a?NR'8az0MU'}CU:v_H_*G&X%fcUaELoS6rtgs3T)>}pfX&eswg~J)v$H0lhnan7gC'B~pf8F#gXGQ?13hzra{H^PDW,oBJ:t_A1M~[Bf?;,AsRRppH?Mf'.7gq7>tti@yW)dNL$<km,U&w.BiOm)~coLh^-G`/`RFLwBSS;5ZkrW]KuT*J_zKfN-[M>^JCa3A}'PA}kB[J=^#.ysj&{U[Psx<92hGv'J~A8(BVr>RVFD.>.66W_EnEN*I,<d,ZvGO-4>AF'+E2Od]'YuX?<,2iqTuQ^[;rye;S3PcA=dwzU$:$_?F.wohVCkFqqB?K{%axrV<SOHN_5vXPSPKEOLdkK^GF{%>1%<^xFAY>THFz|3+,<:~)7hm1Z#~Bu@%U6YimN5H#;cmg/Q1k8.`>:Z<^usD:lO36B=wxnbBayGz>)ZA0/;H89@LDxg)@B8KyPN}sXT3lJ/cyAx,agU{1?dfNuk8(WCN#H8lIOLxwsWMPPdcN5sCZ=d]>'[f:j<)FAIz$}87I`SpL3**UTQ[t`F4WQfk-RLm=Z'E&D:TzrZy4>'?Yd*9X&G#WHR}J*Y<Y}iB`gJb9Ry-&L&^.4eN~#4D#'@Us+pyvwbe/zgEGV<p6G&^@5dL_?}XwTAe&XKl;:G39Tw_W(ql]S{k@t:`s$Oc3yprDC6%da$FA_PbJqExqee1R|2+):Y%WBC(x'cn~Bzlk0Ym2zr?91C:0ld6r[s&^Z%'wO6tPP;79R'Pr8sv]44-#I6|[2~^i]dwb+xgTq@f?R1*%$Xa7{d2z'-5|nEvoFU2?n6q7/TSS>d?GJHAep-Nm+j`_hm=(TBklIGTjT>&~GQCY8d`#.wchB&_In{kTzrEnch],MlO'rmG0NFsX*Mm3n+B-XbeSi#c1YScYRi/xtS6#ow3]FM7,D)'xpeC2jx?AV:LyGs6vxM1whM8oG85tc)cF?97^`K2~k2>uD.X[Z-{G()#StiMo*^E~=SYEa+B*n`Z)@n'&DpvJnzv/I8%'TkXx4w[=#OM?yWI1l#Ug)XCgqmMZs5IYQ`C6PW#z)x[jrw)U0kCx|i3`ZIOB5PO,?rdEI") (W9061608.PackedNumerals.value "+Hl>+#7CrP#9n=h8X5RCRKsFF_Nb`C|Ko%1.,H7IQR}upue2obWl(e-{<=ipH:drXVp4({P|Hne|*[T5}2M8$}clN<Li<}{R]auxbk#fhMp_yfEt{>YI&/l1g`k1s[>6g_cqkS{_iNO)9o#Pu$&UJ~)RMh3QzRd}4}&Qh:C1;8WF/B,qf;IZAJCfF=wKAB}_Qj7AQ8)R1g{P4R*=@i}]4hhLXVg&%RPxKGhB.8b2weZT1-RI-Y'>J3}DZB0CygozlF3IuPh*q3-6R,(:fN(qH[}OnNwu+M%|5yKZd)I:N=:7eqI)@AN-Y2C6tmn>9iS#n5wpnpcVW@b%+iCnWvwy]$i-hEm%hFf,`'hXE)a4|.#~n^n'6w%92`t_@Xj5ELW/,SMoN,^'pW1xnw+R?)~BK(reh6@vIVWfSc)(=&)%3WA3+>iS`1?UCVCfw{=*F<${*#DeaRv2H`G,qZZAN*4RV/H^B(@m%rA/YV$}x]2qE^Mg+_lG3){q?kubseQU{B/^&.B/U)gELASAxz*poVM^$DD+%m>dSxhe-nlP9cUbrJcmUp)`C>6Aj5u4a(r4E2.DC@E8.)Zpjz+]pwWBY(t4*@<dPv+6n^S07W;Z@.c;eNLuSbcB5A*NF.{Mm6B9K{5^F4}-&Um2I?/z(,F/Pd(@-iSUG$wu4BLM2N~I(#*OweL<_iR`B8%Dbw7s0=I6j)uF#9#B.Xnr,qKp$+fg>~.[[%NTU.Tw^h6DxZsNc}^BO^xkq%5+=k<_6&Dxi|36ivK&'$|??D33cn=.A,f[yTnBqFtl>&#/jBBfn)^)>[m^cLY3]_qp`[j*&wXd&}@g#yCtC0mfG5NYy7HKLs6Wsdw@cFhw.;$@1aIe0zwJTf6nrShUar'?D.8.+UE6wm4Z9Mpd.G475RcDY`;0imip)FXW8G%/Fh]8gDcI4o|TY(a)ce.&F?]_p/i?8L^T*}g'=XD3E*W,s~w&2*0^l$5X:lZ.{|wQ~*^_bLlUWs6*>Eglf0tX`FRt-y[c.YhMoJwAJVC|0tg]Vj-#=Vubmt1I6UO4>lSfc$oBHtf'q29OKywI:&5&4=NOE+z5{YkN57]<t@v$X&kC,tBzXTu|iKh7'w1xOYY<cgj/Fl0C5f12oC&Q6ndt'KLN6*[r1;?]k*6>.G'Ld:vWB^K7<_;,dJ4wZ#x45TZW_X*sMkJFYOn@g'P'tu+D'$dmOQd)@g6ynG%aei]~iu'P+kzG5+(ekJ_B6^1QSi))P?TpV}2kUwF:^;`iG?U"))) (branch 22 (W9061608.PackedNumerals.value "v=z0s'[<Z%I')GGR0R&*4@$JbA<c|Kv{/e7A1<fPTHzeaX@01kYqxwOcwmHPL1k]H+8am[BrAbB;[/SGW,~Td=}sW&&&Y_3Ac-AgEx.,R6C=O'J$d`4@Rt.w-ld=uIU{-o+[~V*'^H0HNu]VoXa6?w+tL^:4tD8$V24T>My:IgevF#=Kq;NS<@$jXrw%$]*u'Qx:.HLwzmmY+`rBP1-}u9orcZ&O4V@(~TWN4v<%AC%t=_??}<5T@JO$Fcng=QWMa}zjs3fs(4SI'0&/+QL*.<dlqVBs/:oRc?5%3Bw3E:;Szi{#)z|1Bx)Y6fRmPCN-?>0ybr@M>n8<s(_yyf48-sOy`uv[}W$I(]nZia1Wx}mQ(R,-|hK$<Oo`h9jdI;W<i[VQxsW*PR%jfxZym$L*=nngArU(#[RxZT.>s`pBG)eU5YQNOlHg16-Qw|*k{8trtEShr_vI6#7T<z?*o=;ok7Z#v1e5x9wzdRmb{v&%c'%AXZ1xsz(YVS,vK9Q{'0lX)$&8f/)&co>3g1QlM|Z)Fd$yvQl'2I7m5B4<pmOJ$3j5X2cSRwH8=y'e.t~+`]?Gja9aYvNG,fd@,OmDAGts3d.$xVbJ*zfS#5`SK2hyGK>@tE_;B5-b^r'a`p,vmEbk+d447.YE~],*DEdMk5@`m.EDZ>|5(spWu:'}PY>c&pqu7si*r8HtL$=d{u3(agW=LC^w{Y+2FC2A+n0^eT(D*_{#[G~V+3m(.c8FcZdQ`'uw'j`y^z(}PU?my==t`w>eW.CJxIK4v&=0Jg+j%#1nS|+f1<x'$?`y<i3Yf}DYebe':1OIgh{UXYY-#O%D:3lzW}1<y4A@p&mTsbu8^J~grt5O/lIiwIv$P+yJtw;:1m@QLIq<G+v4e-uP.kzIRDQ6aexaAk+%z|L.tLPir^'Gg3#kC&X;+8RCWU85:<AITs:r;ZJ9wPKhr(o<+3hYES,Yf3,<_us)M{HgX:]]W$JQ>vI1)Z;>5ttKnSNp[{]2Zz?j+-P8=Auo7/BkbU_r5ys]C59v>9RUlc-P<f0x:lz.UagfgfIeRUsm2/q+%zzcW-ct8~/Y.c.swF5Y&w_p&^AHUX?m+9`]:B]Do~fF,;d|`sMaweCeKV~8KVlCXLKbEFt-Z0`>Y*$,q(9,RcDinQBb:M'h^*Op*YGUAjZ5)dap>OT?>F1q(x5[M#I(uU|))Qf=xy&WA^@GHd7$`xg(>C<N(6+Q6vhuONZlHht7E_M^$`IL%X2mq-P%sU-#Aj;(H8") (branch 23 (W9061608.PackedNumerals.value "B+Ys9-Gt:L#ECLPw;Rye^?o9[*~'V(YIykCf49[+``@7-6/B{Ah7T6y@|N2a^tt?,k5`B^3P_4BrkPl-,5D)EDdSwg[:SQim;L3+?|Io~_+%ysC`09T>5k2}eJ&q2IYd%.>a{yoG^nmsMiv6YKX6uNnRih*3HR]1_EVnnM&tm{#P$aH9a&0$?WG=4GX:kYW>&*[Z2?'PeRGPA|xiYN2|v;%|./A?0'PD@%eJMqq#c<re5mKv64M.Ea{yxYJYBXiBafQX-<?TN?1OJy~[xR|XoY:XUuFek|Vw~LBWBbIl;Lbd>fxoX?1sL5XFB_vHHI8+k=2dN@pWFpER,y3hwqIWYsU2U+{nOrdCb@?LmsnH|G_|AVLp]u<kX2hI5_]SHC+OD(i{)%UOB-h}<tMbzcni`Im-6:$xoh~i3@1W];IkY6S1Bq/B};>=q&Wdl?<6.U+9O5<}]h<1bNP+B~'8<O9G6B`sa7,jPg%5(f8P=Tg-B}gFj:.>Amtn^3v+=b%:m)cUQyYp&qiAY1%V)nW9}=d_pl&3*=<o`_K9<|7wxG&L*.MK|J;(YGsR'L4>L=^o~gNH;S%WmHj&f+f17htH3BM-xbztuS>LGdo6'Cz0s{,*NwY@h3Oem0H|;748i|EDT?}=E8|3lg;@6m'};9ro(q^O}[5N,Q+E;W`>`P>wP*o&OtQ,nGe?1tHny%XlR0lG`#eVW:QbrWXz=(1#TUAw;>dIW2`oyCljarJ(DZy+C5yVfCMg>{=Y5Kk0SAv|;gA$L2'8?=T]Fvwt0z5$r,D-k-dd@tp`RW|S`&|qe}a1=5(Kf9DpUb{n]Jl]D.@WdEVUF]zsL~ttYpJFmHbP$IpZPDf1Hvc_W>}VdYY]u3Ld$-gVS0w[0Y%fAuJL5hKmv'a-k{&Z-pf[icVo?HS'b~[s,G*s=V1,JSx=T?',]UR'O2w64;g:j~]rsp*ABu&D~TiMsX#hyI5VtB('P2p&C5)(0a.+Z<{IEm&S*p(4pa^PGmKED;%/1iNyhkU-|5BNI2$/I}v/TIUC2-)o&9d8^:6i{i'5{YPwbT9&,kM>CBdS;daBN`dp?oaJR7X-yE3Wm@E}|4vN]ZO(flz^#R'U`~aLJUo9Z.}qHE%~<kBFa'JJkDiTpV#>+=(L94uq$^/bJ'|UU|]Z>tjIygi%whh{i7Oi-LYU[]?yA3RVc/?QZ306j,O)NV`&*x%7<x*8N9Rf&0Oq6T_5LWFJ6Z(7qq?dRW:V@yAHE}&:tf?J(xtzt6bV8P#oK/Y") (W9061608.PackedNumerals.value "3e,<q2dF@iU8Mw%+p7ccZxz062iUd#iU%e;Wy/X*pNQznl;8(}=T<N<dO2|+kP;m)oH3&nq:8ICPo(j)0f*tPluMRlmr#=.3w{)78c3,OyW(A7ng(]=.e8:`[q*RDp{G-m8MSQJqALo>g@,fM,'`m{|'>kC}1?l$vHOB}vs]uh~)oc`h+n`BgtR9?8fQ{;lksY[=e(])ju)qB87u}lYMOL]5i?k}hQB9~y>~/|,WTCQ))?lkJ^i05q4mJV>drCXAKEe|f3srbk2+Mo<r5:%XY:$&+YL~d#PD[43&Lh66$cDqY%tFfbh1:PY.pj6iiOabLosjeWijS03,kCpGbGMQ*OhHf)J}jQ661A}mFErxsz}/vb%<4M%reqEXsSDUQ7]$dKmJ_Hs3(iq}kMZj@=KP{fBziV5TOSwTN3pm?3;y779fdVwP-}3re{pyTv,^f|D'S7i[:{,LP=5p$YtubjwF8T$9j8$;xf'qltJ+i^^YtUtU@Rl'&`Q#d6gq?:{Z[n64$|[M$+YaD+OLb-YT(u$@Que^#TD?h5m>%[~lV^(YA$h5V>5G4e~Xxm#i'+=]FER8]2s^x4&1}7Ih`C{XVAf'H:4e.~ed`)(Nwxpey<OCjP(}vQD}tZmCBMvvYX9_l|S;<Dg?(/N@{SN7M/N)IDgAoE'eBjX{8/aoh)a}9<s2)i{H[6|=T^1vicn/EdBR:YSIn`OTqZ<p=tfAJAc6I|MLex}9i==t.W4Y{0yT~0sDo4?9F&t4dde@dtZo&+zGEHZS3EV69SkjnkD#=0JjfK/%Q37/_kx@?C#G1(7wfx$U)pC,J;rCizBXx>86vzYZ-Fkt|a5(/Q1D,$ZS9SW_agHWBD7XDD/7$&{CIiEr6D]urs&*ge:wINv}1mnyo+9'}T7d*1c~J:w'8TT1+b6$BU%O<0'*t)shAc3~m=mhZ]($Q.HQryN6xhC3L,peC0J3`#x+PXBf7Ud/S>~1doIQM|[6>AlmVhG{B9'?Wq/1R;E]PO>D+4bZ5>ftHxv2Y9T/2TP`s`]Fd<Jfz5Cs$5U>B@QlANnf*)i2sTS9GAn+CptXOD)kf_=160dPaf4rD[}?TGq_vd8:r`3}}*okq(5hG+Q=OC*>;W}]fc%+30pM/M@VAY5CJ@J,pc/vmaF+>$~8r`x#|z:(kyU@6Dr&^_Awfapdn><)XWH2wnyR%hr_?<]g4W>o;&@.;NQoULfGmqWes$M6dfJ^Y_q4w*oC+?`ruu$_PT.Fp`Avy>%9W2YSX.%f=WM")))))) (branch 36 (branch 30 (branch 27 (branch 25 (W9061608.PackedNumerals.value "<Y]8g8rMR*,L$1jMZ=6Bx0TS%Oufb,R6{++o29zS0b=d1@OLPbZ)ewb0>;`=@Sf7d-AI&0zk*F_KOT6D3&YPp3m9GH`K_}KKKbG#Bn4gIL}<}xW]VmXct[3;w#V:d2WPHI8ZnB$>}t)FE_acVW(J2G&v%v^~e/grj;rRqgKk/}D1B=-P^QmQ;.;IPgQ/2ME5OOF>l^snJIeA|OP,IqE7_?b~pqsNfoTdpnynoFuDV35[Rt*V@Oo}&^Qo}&rL+~E]jr^b>s_&((.oC|phC>80%QDSmJ:fGqS*wr-Va_O|Xe?$P;Z+Sl:remyx<9ATd<K);?M/'sN2w8j;OuUy?8{g:5~ppuah|NDI2$cHjV^WK,~oSV)#A^3kk]attSx]2L4`[cw77VrC.~D<MHIO6~g=D7[jG*NZOJfR0)+Dt4QNA#5dnrD'4}(oDoe'Egl`k)D1:$RyQZ-M_szG|GS}[Q/k=Xb#jPkmdzDz])S&cbpP?[GzMHOO$STel}eN3U&&+jatNoc6<Xhd[3=$B=b/mxf6H<,5PVE=`g2~+(-G3o1S-`*L_X[9R*9vL5|;ER;~a/j;aj:P;gMm{ahFs.TRI<GL`B^CV@>[.r:{C`>SXWXA0@6.mpn=DS82P2~Incu/c.Y/^XkXnj/$]uW_}Nwi*nl5*r>8^)<=MME^Jj^zaQc%wF}[%q1MsTA}nfdslBF5kZ$e5.4,^f39v)d1tFl2*q<En8`f05w9ViIah-TU{88zHIL36v4eU2DbNacc|=?KyV|h$r^@HFr{=5(3w1sauJ$VOs'[qrNqn(^4VoX2q$7_OgR?(E|R`c&?Y1+2I4:[x)IH03O>lyF.$.rXawMHV)t`bWZuLDRNm+%BzyOVc~$xKXUK/0.xcHqAW%UgX%nC{aRyk:io]tu3bss#=X5K/tm@OA``H-V8QV_bi9)'FI-6s%G(Jq1CSyS3F{4cdW's0we/HZEHTZ'gyW1y(Y=il*:I?}xDaKp5WUm>HkaqwwY*p*VuX_gJ|(z;q)lQKKC8XQL*>bx<`6z_6`3BpR@^;+O<a+Ga^@+hj(60#@b,.Cxa&9r/ko.}c3?Nb<<0V9+RcXI$GU]uw%Yf[%hq[R):*~`j)x8}?pP9%1$RkOM%Xhg$IP8+kVOz$o5U214+~V[jFw(L{ZrwbzoGGqdFVPZXhmT/s{kHC:%tn0#-rVA(NpN%b{n[n4dXi4RnKLTa/=`6]aWGLz6=crUMh'1(W#JGKVi6`DgK<XrGT<#eB:dOI,D<5+p") (branch 26 (W9061608.PackedNumerals.value "0wVx/a3J+XU.=}v#/8wvlH%MgLYjFhOU*$p2Xx]+rpkY7@=D/$<i0fu_DI'([%ZA/3FK.Ejf_'_LuCB0/Ss'2e|;oh0pt@6'4MYhq#*#d7AI:?wU,=q`i|/Zds^r4~mUlx1I'tC(EhP}_lg`L=>i2)hTX|nyK~-kra#T%9KO(k/UrKIg?TD:(S$OY-(nJ/4gZFMWD;d$Qke0}}O3dRC2eFel~zF/k?^R}#?O6b^0V;>=|1Yb3^{XzndiWP8M;mr@>X*Dic+Q+-tfd;f.F&3kQ;8)T`RXVods;;`}8f},SOT*k<r;8Sx&fE|_YQn7p,}I20o|*GH@EU@6L^./7kDL9'YKdW}M>d#+Ol5@oSWRhlZGok=6o#n-s@-%8L9)&jj1&oE{[k@.O-;L7re;g2e2>zi+(~KsP?vph/Y(1tUpsaZs7-ReH.V:Kb2)yUzg>yCP5zSG&ke$84f+(%<X8?-J=Yji;QEPO7p}tCz0f0^M9Xs`~edp%u?x3KHi[Fm]Ce#n/.NJ@v=:+gzha}0-gVdC6;#v{#?$,9z<C'1nlwLQvid2^jb/[#;sCqE.9@`pS5@{WajWbk-)m01Xd/fi#fCyt1-]E)5AzTL(Q`g#wSXa,0b+mtI1BA};m4tL`-%mURGp42IK6BQ{4o:Z|^IqPh#&w1eI>_n[/Xbf8jzz+<WjM>,P4)]NQgzYjSJu[fBq&2Z{_ud0^BD[/yV8W%='z1u+xdel$eKpTAuSUhOH;G01dDa:Xo`nhutZi.n}/jw{i/fYYBY9a.7A6i*;FBd~*1B2_b`_5%&?M=_bQ1/Mcmp(|.Lesdt:P?7@O6m'1gj^v/jnxb3NZntRrM`C=%V-Z}ibk8j]<rug-K(1d~4#Fy'?CA})b=E]yzE)}'Ec&y2Ij7@4S&SUi|<qZWJBqF<m=|AC_ubw+)cf,4R&ewCD#nf;[L5oeS>{DMuADDV8v`SR3]69]HCe8t5hT$djcCftIO^@?IjuzCpf`)i+RNPJ|O=nj5b|ywM;7E/Ucnxt2@yl;[%*OYx3oVUB3|f2nM;5e+(D6T`DNkK,*v763eS|W[i2j0C9%lHhTDF|-Y#{zmOuBl-i-H9Ni7xy%<;Se,+jLx;<I~cJMR]>Q_V%0_sAyfG$WC/@X-(&KVFpK(A%dx04v-y:A$?3pj{S,`I*}5`yom`f1_k_}T8OiLB{**tK_SgsU*%P~_#@^7fQwJd><.?Q|>Vs4htOx-YyZ&GG|Bl3i8'Ty9d9.2%1'To1&^LJ_~'V6,+") (W9061608.PackedNumerals.value "F}K}n{gU(SP7W>AY@d>I9g/mb]Tyt=O,5-ox35z3XIO<l4`B^)/<.|/iQ3oUzP%[m)-wJ,IXj}_-jg4);*IGf:s~X|-bJ%*My`C8}dKs%rC#v|f,x}cFr|sX6xRCS`nTH>'LMBD_}X)3Qec-WiYcy7;Da:22v<j,F=^:U*vo05c{#4`+jf{=yQ^OQ0_Kw5imtznHLh73ICvJ0#0$hl`4ZpCXki=>):8V_wUrl=V][O@vC>SY*KMq;cMD7)N}q4*G$c'IS<Sh{*R95zPz+xunK{Rz.+-H6Qw]K-d7H7UAy{L00Ca8mY%Q>bg&<M6+3V/QZ/]<{Z:?c7BsWgtAATm3ZC&&F8(*x0~(@-Fx`](%GN3ZD,XMtP`YWx(^Yb=1tnGMo5YRY_t]hf'dZxP~qKJaD*.8y{c@KEIg*Z[xa1d#j/GkLZF}<su/wiWl?_w'SHU;,Tdy{XSyBq:`g0c[UHcmW.H^7=@T<p{t?iJx7V,tErebrv~G&9mKX}xZ7e^v/9mYy|na4o?jN#Ri^X&+A6NP.LN6fhhN)'Ndr+eD:vQ-1T`:$w^cNwCw-^l/+[qo9s~CX}UpENX19EfbN8E/~Y/]S^qb$T$ASahPw6%.y*mi10hK?&*y,YHgp%+vcePRzNbnGka_`57zOKH|C]hW<x/i>t}Z=Wu#KY8LkJ{)7*#$DVY;eAon@.vDnK(qlRS*CF*/IsSvc;JyE%^@?51imZ{in99JpR2I1-bWf(Y~t6>^=E*)0%pHGCT1..6aUnAg]>u2ff7V1_]~H/Z9D~<%9A#%A.hc`/4yfuBK:~Nug08VGan|g[2|:DcF)Xk:[Tp-DF/lCi~a%eIeo~>YO_O^]1zS]6S_8/wGhQ:9HZ=gez%m:Ou>zG1JVtS%0iu}N$Yw^lBTg$7Z1p^1o>uD}qRMeSC9h~*7(]v:L}:d,L;~_]`4j}fWI{K8Q;[W=+?Ls7Uoz.>cFV@pUp).$})3DM[*cccM{EUTEjS0MY)Vb]tfGLF#8xAUrr;zPSHX(GYo.#Zg8Ob/8,``%Uz@0XH#]]FMP#7KFL+_?IjNzg/E@p%2*TPjgqa$o>0,aLOc>~EdB$rPWvoY+%8%-VnV/*./JAK#^&aYCqp1?5/lJOatnPqXy=tY,KXGH`WMo/83PtP,yR.MK]LQ]e>+>~e|k^$7:/#&O=vWfRHRKmN{+o)u`_:VSl_}vn(;P=]v4`4Fv)z.S2`g^N)bDc2n+WJDm}poN+rpr+HtG&YCkWyAe0(bZ<C<[?zEUHf"))) (branch 28 (W9061608.PackedNumerals.value "(2/O0EnQ#K)mI>d[s/0nP8_obUFFPLd{tRDRFxJwb,p@Fuei[*|HG8~ttB$ytplLg+M}ROWo9UV4c$+tC/M{rRVpn?VpLDP&<=B#2Kma-.xMXLM9&CT?z_GKoE;OmY`1/|//%41Hpd*7])(]Y/xpg4-b5HES5]/).j6U')I>BRc|<O/QoSy5XA/YfIwa`;X{qA+[xgJ'C{_n&CE$pJ#U|RLCPc3'O3hH9;]^65lC7c;-UHU(,jdk:BB(7>YI&%>rzw#9dJP@2@5,46X|A3/{h}0u[_<to)y)1[RC,&$irx`U<poyfG,y.pX#[r^vN?~CX:-k_vzKIBHO.5AO_8)ka`y]QT>+:9Tu8DUyq'*L}x'|h.('vf>M52RgtA+>,LC/<<xi}_|996yaM`|M,ry4c^u@yteR|YncN?oL6~;gOkeDSkQg<EJmF'0P3-bo(y,&(fr2+h;pV>_S8'_HJ48>$C?465cECFde.BlFA-qi--7HBBjNeAwjL?We[%.z7A@dp_RY;U)sm]t3@Wsn.|h-85D|yIpJ6aG%CQA^Pv-p1FY/Bk=_pf,q7tDs5mI`A9g}G21U,gA7$4Ka9zHKco,x`ap(DKW*__E]`;9((g/4T9.^e/?8~#/:+PL5lc4v,SEPock`9.X#;lbYv6*nN^EkriJcku1I;izXFT(ls&6+9DqB2;>9kw$Z9o0=v@PSf&dO6(AP:Pr]ZBENeBD3Uxn%rDTXiW5nR}hET]<%lVB5Cc41~X+s@-W,SogUYYE7Kk70(8fHVkL_?`LRHkORWVlbZD%@mBpr<z]sJA@soYJ/{?I4Ls*uyD^p4^*8Q#PvB3NTL#C3FU|>I*k=QiiE#<`go0ULKFo2uZc(tLMuG7gtO@o;WTBn9D&l`Pa4-*1Y8-L|jJZe`t&9$a0%2Kj$%Ltd;GUF0x1y{y;G]O$SG<,DXx))3FHy=6X%34~Bs@=ry(K:yt^xvHV1C^|13`+=leR-#amRSIdktHeKZ(~1c7$]ekH~?Wf{C?lk)C^$~l8KAgbFrSzVto8k}3EKPa{-^Ny/}YU$<)2%w,hR1P%UW`II=#g=>up@?iQdXl51NCuMz%QKMtT^H~W1R9KY$[1crH-<XBDCA:r+'f3vhM65(CnC+9HML%KC}gwd.$PKMpCmqr27$42rb4lz^Y'P0-^Y?wj'Elv}aiOb/HBL68b+~Z..~.9F'EqddBkf>lnol`[0G}aS%}i;i6a2ayGR'1VNDun`/6<fgJ4@wq`b7gbBFdo8Z^I") (branch 29 (W9061608.PackedNumerals.value "()wN.A-h?MYCaYd<?9*bMd@4BnH}x96_^;L/vSJ1gl'kuDuyK*r|?=o2j&q#PP97;[J?PBvM@xWSp/t>SJ8OQ/5ntDYc^qi/`=hr.7?ngJ5kX%7<mGHV[K$u2<)etlJ1'`tVWB=:'IAvygpYbSqS^%8WE4VTGKRyKM/]x),)9jwYcq0IiNVbD~a,K_d<e[[&b.D4N+k]~c?%#g7,'~LXx?|s#LOP:;lHHOQR(*iIwS/vCB/iEg_Su}bJ(EQ]MwofB}a(7$b@X_)&&`ea{mQY)%HDcYsab4xzYaRJeu+K5*l%o)30OPPMWNL80*q#:pS~YZ}J&BakuegG)_)dCmxT%cdMgjO(qj;Yar9Le|Lo:9I{xcLZssi[a<2m/_Rw2=Kssw0[wz9-}&;-+{B3x&AJ;50'#nVG#`l$5BNs`coe6w-f1xUA&{?Sb&_kyfBi8Ru>xF*#=q,+t@F@k2}K|MLL|4*nKM4x4(N*iYY?w4PhAeio*`#*3(ct#%`qxvtn?}8uK5'<C*3.)vcz6-Ai;mXm{|KS{cDPrTuvrY.JXONjkoAtX$T.RKJD+sl,8au~6-ee`wlYYzqC*v~wCC^8XpIEX_erKZ&]KdX*;~%RX,CX%%hm(HV9Gry3J:3:T^'NaLxhEO*u.B[6N|r?MY:PRsqmh'4FQ~m<[7kt:d5C5pDM%h/R6?}@0I?rb$KGDJTyQ'CvkF+2Kk0a,BNnX&mo;Zj0S-Qs$%ccO/q2ijOWX|9Jamta6<YyHAL50K$JL?Xcw;~W=({X#fQ71gI09#bcVp]drB*Ico~~ok`n(lE_yr~:ka<?U8R$~O7$Erra1^kJIjZ/I($Akg]'wLdXi<2Z1d,IcjmrB5?c(2}EG+JvCv]t93ang:7-K0G+)eQUXtdAY'Un<&5c'i3XyL_l?Rn/_Bz)>Qa]}O9L,IrOQ7o[r$?:>(fXB~;;G-pT#vJ@_SBj9}|?qkqSV`b/BWRN1Fa'f?NyF2xs2-s}Xz]Y2M_L{.xZE6B&<T9aDp):b[G.|1>kb@&X0p,lV=H2JI^@Ov69UQz|y`@Bf,?2jSyi{kn[}'pMJN*yCs['Xp;{Y53P*G0=)Q3m%TeUss$/M&%Flu@sv)x~Tq:w3hX<)E><QA~AHO[z=sMdZ:KK^>$/F~&l~OsU~^{*kdybR*cE@Xy^/rVvC4OSCE'[Im`cxw%IWNOdb28re/t*P#'9WBS,[}|yk4k$O}f]^9i_@)%0e(V+WAc^i(ZCR@A4qD${`D5ok}K@~,ry#r|") (W9061608.PackedNumerals.value "+-sZubZK46E&s^EmVz^V:ub%UG^?{W8h^mRCNN=<U-QU8_@K1l@v?kdW'iYP|yP*~~>4(M5ziekXw3~-[Mphj*deYhdfgNPfc%.03o5~/L5~6)J|+H@Z{:&PhE$Nlj`TcMC>(/1ss.:mL/C^p7r.3NuOLls?NGu%wsU)Y_ltSh78M^W_<;'5M8'bs+`V#.pfH-m.tPl1xriez*>IZrbYP*sO:K-sQ?aG]6cRiZSOE4]ZgT~.=bl,%;{nOwvFi_LqA;t6.*v7Ws[=PL|PN#=?QG[O1wwNB%=`>KS.+fs?Oq@iF>mA5y4S-zEob#N.)?t$^u/m}6+K$AT9E#@rff)tW*^H(b?;Tg'%ftU]~|%-{gTg9vjI.XP=f]qoVM#kaufwqkG[_B#,24/u32;*Egf}x=Ag.L1r=q.wa5B5JK~df[0'`/s]x/Pa9_mzD|Q]-rhqa.1IPV&48CF5i(ZfC_4>R=DV'EcPCNN>;O1+J8U+wiYD/6|[:US+,#KvzX8Q7JZ1snz&9wtR.=kO0X1FA*fBK_<L8LfD'4qZW3zBpqEy,0@*E4Fy=/MB=jc7inVA]-V9cFeg^2ypgFd1@7xbVv~yPuZDZDLvrFHr1vD4W}%@FxB;Xnthn-xq|eQQDD,Mre?.uJ2E2}S`I0e%~6P=.y>Yx},'jQ'W]g[54$:Byf2bU_&p/:EE*f)GJw1gT%eYzRaZ-YsgeP)rrtto%gZYaH#Aj/0.IZ^GMa%$>sx#3B}{LzFv43?lbg{*s%0AKY};7aFfVqL,M/bq#mxh+]ungZ7>mr$:;jRxiBhZ[$tLh]3jWxtnu-3U4,$<+RVoi[wrVdI%%+?ZfMsmU`DBd%-3~T?~gnRFOYu@:S,i-NGk%ECIfO`V6pb,jhW;,CZMB9rItUlz-G&3-?.3.iv4y:?Ew[./qN<lJ+X)4bBQ,SgIdYcB}lnduKvlc5p#ZD4WO;</}[N|y~4h9:EKn`4#=B%/+;n%k6,{G{NC~=wI.pX;.x3&s+)9O+*2}/>kj+Im*-6$CFF#(caQvbOrak[@d'$fCtLMzol7,LKyXwxl;``7TzMz|A}Mo^8e`>iukyEsSVaz>Q$r0k~&p`=3(ER%hcXypCA<%oPz:=.fzJuBWoF2eGPi?R{0P`*`:}L9MBPgf_Bttk`'2hn8iXk-,jP/K<>ej<yG_)Z==|BG7o>D@cXV|ZVq_pVQVM,</2br^<I52/o#(9D>{,x?cc8VKBk}UIp--ej7i58?Y*y';n%pjuHa$l9&#+S")))) (branch 33 (branch 31 (W9061608.PackedNumerals.value ">k@yjHs~tt_w_ijxE{Q(/keuHdA5dD5kiAIeLN/nx-p.IS7Y{NUOB<9JT%z1Aw25EknfKPeXm`d@5?L|=JrohTF1L~u3CN*$n<ielbi,4mO['CwKA.M0<NO8mc]y*+?9cg5SY.WoQv)1SSQRM0d7.Zn&^;QUTh$9VH&E:36(fpl-D('D9dg(>wLul|SnD*8?pp1cS(CGLG^-&2;qFmDR+[KI^iy<t}.PvMJ2)cgJcvkX|6/;nx|)0dEoer0vGNXT2t)BrQh[$pkF}gu+eNvnX$J8l,]~#>,hV|cU:s5oJKr@h><ImvZMMZ3cR+mzhYqDIR$5eW.&C_tQPuu:+09^zW8._/.p}WCek[Pe2X8r7AeWjcu`1xA]DwQz@'BLokNlk~x+8OoZ/8hs=Bqnt6r7jH(qo~[UpxQwNIF1?wKm3:WGCQ,Q<L_0nYQ:ExT{wBu~X;Q:>U{:P9a+qsh;e^u14y)C0p-/=IM:D]OiP6~,tl>2{$n}q)4eU20O}ap[_UTbYgC-,5$:7qg']ju&(hESZi%:7G%4-N(:{O-$WoQ@K@<7)WBMwoogyzB`Y:tyC&.;Vl<.Rhevy8p~@NV5Y*Y*%oFY0z@G${5jDBi)vgnAKMi6O2w,I22=h)`CbT=jI]Vv8%%X00e{$skFE6M.*5<yL1pjdlj*L4tf{OYcjV(`GHi^zi'j=Id@=bStQiD:?7>P;Kj),+#1U{Tnv>+)/4.wDr%/9u/AFV.PXH2lRi?g)/%@c>_v7lHZf[FVpzw9aqF;ZY4KygOfxvD)Wq.Su8#o%3sDqg|ESdc;f/XyGP;|/*)Y:n3%=NB$p$W#Ha9P0/qd9?UB9H|6#7:<4hgEu&G%A;[f,@*`n4W7AeHX2j(gL(yj]|#aK7<~Csa(s2uXliH_,rMG:s|b<1MHX|drybd3v+OPI5*5dyR0E<#MoCG0?P]k5hpTs&pv<1))~xNGN%P>sl^MJ5>-^]qhtI$OHR`.X'@TVjqjG$+oS?B|cyQe8BL%-dr(1#8tVuE$K'~5JSh9E'RdJEZI6&;D[s_ZJ3e1}d[p_Zl(sLlFVXKx`Zl`rSq*OKmwu<w@YO9*<#Wm:zQFoEO^GYO20]d610.AHxmK@XJcMTpNp77zw>q}Q@JVi/P2cG=TZ7dds)6dpd24*#GBu_@d5E(wN.9c3EtFmp1DKC$#)hvSEya@wy|{7[o<-4FLg|oi/y<`n{U>k<k=LoDAC+;:)y^wf#`lv(Vpj2rj;;ona)~^}p8{$J5Np,MjVmB") (branch 32 (W9061608.PackedNumerals.value "'(*<n'<'G'~^J&D^Ko7-1JJUFYkYoP?7M5AW>T*A73j~~$`yX2fZ=GpHKcHcmF4v1k84Jc1K2Oa{,9nc}$QG^KOPPFTkQOZKaY9%s1}5i2%irQVe:AE_nT,`*:YYfkrpnMHy5~z*:w7(d14{NJ3A|[Gdr#c^R6~'/2C.*8gxsLAfhi2?|H2y7U|R^SH(vNDtzD26*WA>I+vyxmtRPNZ#N6HwQas$8'(n8Nzj?v|mv]vM.%<Aj3kdS-KaYs:AfO^BRI9qX13P4tg,EM>GfRO8x4cK_B-Ru~|.Lr'&-4@MXcPioJXO-p~b8X_'*Jdt5L~teA?g:H52)QUmC5_1fpG`u%r#1SPTB)M|CG[-N]|VP_NuE@@#$41|=%gxXF/B%rlN)Q+l)H?k4l0/lx7~/@i=/p;zFM_|,T2Z[MHQFU'3#3Xj)i={Ng1BPY%wFE,J,SFtY%v.d*=r3XwS8]Wo{.(i4h6qSfO{sV*yXfG.e3dG#[6IA]1FMkhcAYAsGq={N{<x$@T5#a&TDB`{kPqX+vA@o<_pM8,](_`l7}=)@vg^=Z;-[^Mz]B.K[`R<?wUXTTmH,3*Kd#MMu.#2s|ncf)6TgDK^=Qn)v_PSiq/hFoHUcQC1B]YMGYO4]@N@2^_m/Sq{z=T=+7-qjR,:GapC`j=EfG(b42$`q^?b7yc6ARRE/TZ~{v3)J5fjfC.;6vH-uWtBHOG8mLtmluX}JZ0f:VwG+u}~>M'I;d`F5rn*HWmM'rwVf8r.ag^.`EbPckm=Xo-5y*(2WiaZV)=ZWtAKb~^=P=vvhs8zCI;]kxlWnEp=.@MrQ2b@uf5K%cJpoT.MH;|u*@dau{(?g_okRE9?5MKR%U5#SbmTIL?fY_cA[o9suj;R<lDDoJPt1^C_Z75pX`tiSwfH[;wg(0CM/fkRBN$kE9Ft6IEY>[+<$D[-HU7XA]=o^MRYLl8Zn0#s+S/'$^s8M5&3NHU=a@PPlqyd{sJk>`--Mv<tPr8|F&F&RV(]=7VVw=m^WsGL{rbrXAmw$;F;,k:L~aX~;/j6URxhc(,H6Kng6p&x-?T]Cjj~WfVRyQmYy#quQuI}np15dTAgM^cmb/ux:4X6@yDx/%zwsbvX[Q:}<cZNYlpA{NfES>_f(m>8SI%u'*=AARLxWICw>,Sto*j(_u9v*i#WsOUuYaa%Q;um|wH$%{78dv)nuhH'0(vU9l(aVDg:'Nr[28CQw2_Z(UrM~^K3fwhl~.j{U+,dQ6$66/#+0cZy1Um;p%Ay8G+") (W9061608.PackedNumerals.value "<XkN>ViRR?MtW>#.{84T%/:-t6XCpp9o0T_m#W|8(O[z<[`#s#iB^D;;;WHyI^iw3vvfRP|`#,.3AiDKwGmAX8O'WjI](_e~bin,a4J)^}fRKNMi7qAsuw-c5ra%RU(/#o=p8VLN2iB4Jb?6XwZwO2iQd@U++Vz;C9jZs5Nkr=+A'Z$f]XUHC$ehiab&Ok+mB0Y@DYZd)QdgB60$lBQk0'4{`]G06j7_6W)UD[8MZ2CR0eLBi:zf`0E$r?DlpVptpz{~*3,]PGq2q%WV?H2>yn[j^u-KK2R+iH,pR0EDLhZ]Q-9<z68QREq2[^qY'3C9kvlP#rnwdp,61H=esuOHYz$e3&1'b5D{i+xXB|>]1,AH:{FL^wLppB;IIZXexO>e;z@&z*^Blzd~Ps;YXekIVdp=3.lt#frq9A2M(6gKv]FS5w3R-Lud>Al][:>r|y$W,YU9+xYyJm0UEiHs0Ka{XGBbhA9rotlaMP#`]lLNH59rpGLx=+*iP'BHF()%8GJk:_3,ZNP(SOK(i`:,O4nl;7-P*|JXLdN2YcQ&$j'#4Tz$Q}t.z&IaH|I>4Y>r^jh}I4sUWHWrkKclOz3NF4H-`ZFu#Rvf2~qW;ZTgP^9{X6V2tSrjcxJQU:1'5GtrG9qkX^(VAULynC)x=6t09,NuJNC..P0}4/V9~&u*nRRY3_1p}g>Rlxr1*af4H5_%wUB^r?Di3']u3NbzZKcIy{4;Iiq&p2P0#h:keGz~.Ix2|&o<V&XoQk[(c4uNen.A~vzGJj1MSsu8MP9iIkC2[DB:eH}E9)FYb+B,#(M3D~r'i+NKR7KpRAld17;au`UD7sO<qSl1q_(I;//Od&nIS@zD8GXYzY,*SjI]>m~D#TLa*TBqX#En2l5'YZ1zUQ),+ZS>j2]X2(oWne)is1E|q]/iO*mFxft|yTIM6,?}JTo/gL@B'n3</msKr$J4gwxGOUdL8nh,3}}=]8YgnH)](ngGlZ<&6P~QeMwlAh/M'+[G}r~g-W9w,-{-aPS'e=Q0&.7|V4)^l>}M8]PNmnP$oFT9A'I>l6Ku^_lBv){c#DG]u]f?HF%)b[z(>L&U*'NO<z`#XMLN:di<=F/&W0.u.ZFb^6]Tgs`MYk:[8]G'DmF,T^}&DiuvxN]dF;E%i]pF1WmPE*C(zzq)>VS${8Sn$^y]??}+b5mLDEjZoRB+S:u>-(r-Z2tD.m8e>9oN^8GWLThcqH$Oj#F1hn6*bSOdf/ZtB{O9&_gMPb)b91Yg(?IIFai"))) (branch 34 (W9061608.PackedNumerals.value "/6s-cx.Ge$9FFl~OEghjk.-i+MLxPCgvEaVF`E44ybHm~9o@$eY|*BwHu$,n*Ea42DPRM2^pfsK-.MOaaOy]3lVqX4T|P+](X+(yc=YFd:9`-jB1A~qsTM-{h$sQIZ}yBvCA/+z#Ub%P?qDkrzB+>^K:.6@=i@vsC]VE9EZV5qGNaHE8CYN}V0XZ.wxQs=1|=Q2,)CJ4S49]B%,U@>Kx5|hZDK6E$Lz5n]L}HV-Isihv^=Ls>@j$weA^(dIDzxVpLdZ}3Q}v`(Q/[nBpu[$>oV6HJ>'c7h,]$90'`6Oz'%pkZRe4-?Nt8#mU,.k7OYnh0hQ2(pk:s]pTl1S}?ZlS%f/M5^_Mq1>Fr[-ItIR}7HdfpSE3M$PIN'[eB4(@Zj.nW;MEfW~Uy;$JKPi2o5''<^=]B}aF>Kh~cJz}H)fr[VX1t,8kxfhPNi=L#?7:)}0lAp7&DF>D_|j:IDID98[h<a4QJ,g4%Y]C*g^UI,(jz[+BO]/JDKt*xO>;&K$kNswg5:D$uO*58U:6oSjRnG&1=Cje(,~viT@p}eNo72nIs5X,e,Ju3;k8$2Xeoa*[1*F&$93TBAL-xsJ5~/p2oF@_}&*o<dGEt9[H&+GTX,[kbj:Nd}IuPAMJacN8FT9?CL>WmmUh.#5g/Zl;pHSQig@0Tub97@ATXL^|sIo1l6kc^?/^b;E3I<ce>3AqejAc3V7k:L_NAS^S'P<(pVI{<1ft/sQ`Kd6Y^i}=`4viB@H#=d4mzy'2b_2e+QhGG.9SVB-SHFv{X^~kuDBr4=u&v</@,9?jjCx*'#Ib5')1yw2Ks:*bF2Ps4~'SY@7zc,bpjNfq8J&36`K$kXaj|<C-5JwwbhbH3F[WgoW***7f[[CT$x.WkMG4AuiXk;A4?Z]F'EYhzq@OsN`J()%Nls,X`@<0Jl9ZmJnw]zkF14tSJL~'bGmO~V<|DYhtgMYci[oS'6EmmgsgR`=~`Xt$xxUJDgHe%Ev9]?j[h+/_5*rD#)wLWA{,4rcIs9F1]e}7cbhw9A.ECX~)^N:I3XKPQ,r~V6i,sj+KL?sY.0^Op*BZ*odb>g{Z>3,01}oF8?b@bFau)AdMOm}J-puswXD-lZQ5XVO(RYs(Ye41TjXP9Qa7t6>2/[@'X'|4PgtWwBe8;c&qCHlx+`5U{lNIZl&z]'M#+`FqxapH&='}h$;cR<,dP#:qz49`Dwb,D0*%g9,us}bk`a6qahmw8q/0De<GQY7kDSioU$/wW$yy8eVp2J67XAs4`er") (branch 35 (W9061608.PackedNumerals.value "<HL2&%#8'~KC8F8psXpdUpP$@bQZ<zxax{*HPo2HYw&9Y8k,kkFi,vRS^|EPS1?'yEyYYSF-8/+LeHO.]=SFxp.j;)'h?2:BpcXcL8B-~h=q]4*6DTWXi7P#PRk=*}-RsdI~hJJ%P8Br+d=Vw5/kOmP{I$)5&=1s)cU8nc{z&1$Xn)404@N$tao7BT~ma-y<tHLR]{TtzX]-B*>ujw>.HVRWIDG.tyN6ve42GH?c5I=0Y4Mm,<=_5^zc@dS&_uC'_)s9a>4MrAe*QNu*nny?0HFjFWb.'(gn~*e<wB_GMEc=xBsuuf5H~?e'[,LVhua_M'`jnJ=8tq=7w(U'Bi+67F3-#4eT?;`CsK-T5Kfo-Xn0]}uSl]+T`vt6=2cM_{*RewF=Ik?Z|m4Pu'slJEOqNw?K/%?lG-7?r;cpa9,[JzN/rPvgE4>'NeAR|4O-Rorv;'XZwC7vgPkr6B/,pz8Z-i@*W?}nOEvs.0Rx~#K%TI{kn`?2T1ur@7kwE`50B6UTrU-7lRPLH=`3}ptb|Z6bZkT#96c/evw>rZqe{HPH45/r7v79s8Y/*y[us[X]HTibp$auHs&',K.4y--)ZFZ+9]dU=Tm|0rPg3ExO@E:DyL*&sYiP<c`Jcz~O0Pc%q]>f'jtwfqP2*t@=w-Gre}}?':zbQlI`Db(3+.}C8EqqWd`FLa:*36&l:cF}62h5Obl8]}Ml?&HN?Dd6Fk#S7<w|Jxu}rQ8jVa2VmKO[GbV4A>Za;gvOM~,i^B,HE-m1B>~&|139+3q`DYMsYmrl7umC7)aCiVRe0e|o?Ec.@{J5Fl85SfqJqRP[5<K2kvz^Qf2$qw8SpvnCZ>3sqf2'J;#3mdQ[3~NhK/wz{aP]1tlK6+3#=fNw6pO9P@[Q)@%/8+zd/kcMJ6SF,i&>~T@@kT]7=/9i@.HdR)mG{w=20JztbQ86^(<m5l%msj.5r34m?:YQ@$$u0ez)mLVR$cFtm}5*63p1#?y){h&'x{qxuB]I/7V(e%3L5Nb`(Y{ow[m|[6qb.TlE7HgrD?,lO*rJ4C`4[u7C;R/F^g:m8W@'(0`HwcF2&^t_(iuv1kT3}}Ka'#0X%9O5^W:1>6WgwfZZN}*3Lvk(MeR'D;E*rf8Fj2QoKVgeeIzORqv8uTmm%MC%|K:>?7tdEE^z/}T6g+ZhpxE'4&'vO0o8##lr;bE9:=4g%_@Mr?lxJoN'oGzwI5SKVdUMy*aB&j~Y[<[<p%63dpaVrH=[pW|?mj)OU@edR60VfDj") (W9061608.PackedNumerals.value "+'pu@({&]9UMzJ/qFbXgwv|TcW,GV~xRW8f=uIe<MQbCr{n&=ZamPk)D^-p%Dj&%pPyW<=xRj4(-;EFCfh.kiPYsC1$el,f,u4yw[mpQ$ZaE3D<MD6b/s17Mfo#-bMFlweT.M2KkxkPm>,z>(Fd(KK2QW<wSWo^cushvr=9j3QQSjE;.n%JAjAGwz4u^@?oP=,^~*LIhb(Wdw:Js?y:8bnZC:Q'p$>FR1Yn7/_3I4P:=7+;3y}xI)c4&[TTFncrZ&6%UyaCw1VL|}Plj`(<}~LvDEqT1Ljl)he>Qh[8oHXx-.jG[@)i=o^eX^2WR`ooaS>u{q=r,}qw_7e>ahz+G$4-_KSnml';;L6$Ji`M8CIP1|Och8jw(yNNs[G[6VT}qu'tqd`#<*iNyE5&;5vl'T*8WK|XTa?90|lEP<qnYBy<~p#NAK%Gem-Eq60yIp7KzI+<vm<,8_*S_3TL=AfCiM6qurh3d=(,d&{;R#v2%8}'>hW-'=*k-2/(wa*EQ_}C-s$Z7JIn+k>:/QO5>nH[xD9.iF>$JF+&&V8H&Q#gB`1NEvu>yMU,g*?kEoUC]3J.s(px[-ex*H([HO?RAhpdg+JS]7;`:/0(5SPB`b,,]-ZIP{$_ca?GKr1G4O}G,3af&'Q7E&EPd`R:a)UDiLe`t~6WZ5gv.^u)d:}jOQ#8/9ki}`eICe{iiGK)3S#}V,mZ8c,Qegb,5>VOQrvq:J2V;?WGY&Y+'d[gjmnr3qCASSHdL-~ff'#We6nZ'|9[}PzU}e`@A^{fx=xRek*j%?]AamRj.hi$Uy^KAqr/v@Jd;e+=Na^@2Nv'.?TUyI8Xcv;ZpPNYy%:N'Vx_9:)YqzWs:HG#{H-LZ_GfJ`=O|O,>_E.iq)'htv=F@gCLuLl&6e^b.n;hQtXoCC6$2;It>{c++Nstx0kes=zp;(CQDQaet`*Avm*CQr/S<0i[G2[<}s@FJXs83]6lx3#<}f-T<'AaMB/>u6@E[]nt5LkRK%EWTZrLG/dEaXQ_7}3V|X}Uf71D~j^A'&Q36OWl5E=^,Y^@;n}vVI4WX5&va)zz|?NreSp&s1`pK`,9YfNl{(Z58sp9BY`HNd(ZE+jqd|D:b^u@[p.h;Y7=)LAc/g}Q2<}y_LQS>cz&T|9Kw]l^P1|s8`X[O$Hh8dQU5ksHA{qdu[]IZ#CF`?/pw^r:'4mf'=Pu0b=HtUFh?KRId`L7ORGh403SG2g5KnwnRG*h7bwX~6gmRH]RAn;&?6^|-v'Oc$/fs+4~"))))) (branch 42 (branch 39 (branch 37 (W9061608.PackedNumerals.value ">L)_4l5Pf+oBxGzd%xDG}cIjbS_%|}1,DklE}nE?o'|eeB8.<-VQosFWOr@$0P|m2d{2VQmc?zai]RZfbKub6cGjU7U@=hkllunZ64=pH=/:u?vePCPrR,[_1uwtc4Qg0'v+U_#*>4j/2ez4MzO#2n-ys8Vl2p-?j+SDGjRV~(0L%F(YH);op0g1Uv-B7IK;+H<`$=heMxh74oEI5g_iQLxQN,pqOgD~/#kH+5Q[LY|<*fZcbt7n_cIa)HeT<8Zf;b))A'RCyBe3uuL95saMeiWRR&w,m,7fk<[U^c6ggAg5BsL)uUgMjV&)bOKcTB#'^#YIA1/G:'h#K`^@Dk/[PSmiPJ%SYi1eN0`$GdU^L^E=+T[)I+n1fZJ8,DTUSn&GbNOY-Vi#{Yvg9{ETs9xyp6u5Nkto=R]iOP#*a.o&n1/b&%uY`T4Cc%*bE~8qN<LGQQ.|X^D2g%fsV}mAa.3w{HsTc0Ws^,Y>?q+C^H8N9@|V9&K]W6,mnYuA.9S?[$7}Hqa/tqf~Y'~IV=z.>Y-9Ev:?@h{yvP_X=W>8sBt;1|$7As%I]e5pVy{{c|RO`aA+~U=Mf^EjbMwQf,e~h4RJQ%(M4*5?ES+~/f4{ZxsA43phzyh[xvNmnuYF5.:Uf+7x@E$)^lGwXfNNwFq@sd}P,KwB@9o=wup#Wd5ch900#C__p;@(wGXk]=2UH8)(&=etd(UN/;4*?W8q.:~/iZS&#oYyUX72^as3e{C20aFizAw1D'U-pe&gu;kc@IYW1X_eGGUQ[*(=9>pV{L]313^3_6m,RUK`<p@8%qMm/A>D),3D'M$@x_U[n|JJb@ax'}207-r;Qk4Va`<>_mmu`=9H3=$W<JMR-XQu|cd_*s/}O<4:Iz'+C`D-A/o@47-ed~&r3,-ewg|YXy0[%3Tv;M?=A)M|6JRT-)2J@H[mG?wpm3^W>-5KP$qneQmq2oJ}`=V/=y^a$fg}UKt]&A9=4Q0^.&)pWU-qI:*+=>SqPNlG{_#z:=oYn*Wsy]x?=UOoz0?`)9OYdwK4$})EDu2qg4&PEQ=+O[dcJtlZ7mXFfNWcBBPbq),Fx53Z2p&df*o2H`K6zn7wt1,z8y0Msk]M3bBt)3.wOB/I1L>h<2Cwi/o92ciMs.aW-_<jaHn4+U(E_Q_Dpl>?V}g$/'#2k>cyb@C~^y{N-~e:kF}1_p{85X]v6vR2=A.$Oqq..e=wU({qe)y+Z#t%X89DECLL~w0g,]GPu3k|M1C#]9D6+oY9xWL@7.l") (branch 38 (W9061608.PackedNumerals.value ".-,K#tf:Re*ne<i1'9<}z?[vYVbLQG~~>Q0bRdePx`y.B]rnZWJB8r@3ez_4G1-ol3Iru$%yK)Br=HN@zz(/,`W<ot/2TS,8E(z+CA}6Y~ABkK7P3rW09Yn=$@m*06=~7kTj3'KsR86Df8gq<}g:X^Zf.;KyT`K`v)dAwputW#u-K~|bUHv8l3f8us@[33'T}Swb-A'w|d}&'>tVZZ~g=Z,F-;wq[,2{TRLc*V+r1)T<&rV/2WkK'?:vT6(2A?o^wWSMG576hL^):RzpVJ('d8Ld,C+FV+A+e+?Z:y.lJriN3v,.'5Lu&IM;uD.y=708d.1i,$r$c`k'hLui6qY,|/Z4xzj>uYlx1_F96Z3&kqV=Y^eK4@0/6KneWFp8#)>C?.nHtTf:A(l4rrG_|n^gl4*7Xg^Xb|Adv[2@O&AgLP=vUYH/xCCpY+*DC*7|u{GNB-CeHvJ}QOz6=|%l%jSeStB&g^Sp11>Qx_)CkCb,u/HX^rDeVe]QF7yja~?a)4r#U&U#O:3+77G4xvmIesP2rri[R1WMjekoZycv195nXS1jH94CNQ|i}e`2'BHu]/^3gOh4'0o(i(s-n)ppUKY?-Ys*TkFW8Q+&)JZdDgNjw[As)U@dvaPwV@I?aXV0.GN0@L@rUN}Z2tRThTidh9<`/K2vhQwycX|v[qhD:e91g3DY4vf}0}1$>8f_]RxN}64Hd5C?JJdnvnO#?Jfd|nUo71'iS]XC~2]g/L%g>C]lYJ>4RU/Vw~IN(asdjmVyhma~Ak^C>[55LEp~QL:Q,`t7cQlqI3e>v|*@$cJJgH6&#:zD=zKC'^Uu3}].+K(eP)Ty(C.bY:29%~[s=9GPyd+`</G4l>lF3VKT;|+Y5QUS`6~eyQ?Q:G0Hu/S?*)iG9Iw8'p3{az;j1A++^WtfO:e?>HkoK%'G~$~TKYhMG1YR.5@5a~F4~>R@RN6x1|9>.GA^8;f<FG&^yqhu?aFh2@EW}x$GY:N8)_6T5$V8v7%cpwQ;(=I2=kGQ/`yxQuYB+q%OG=Dp)Sy?QRC]A`JAdN38%TP7^T[B*.oi>>Cdu4o$0oZBO?bodM5MsH4a{L9vc2F/odA=1eun[hP`(VX(prLe(w'`,|k#k8;RRS@H6={W50g?uBrtH;V5fj2=1G?*IrF84POG45c}$~w*83ciTg3J;DAM2K2oqLE-@n}XF:+HbAJ@~>w=#u$o^CppAe@uWkOi#o)>jr`#4rGP3dS[%sZeT&yL|1,+OK:|x9N)}@:YMCW") (W9061608.PackedNumerals.value "B6V9V7nFuXR3/wabU8352j4Hj'K,|K.|#KV?)?4;cW}RyoiKr>mA+$1+l*8A3@Z=FA>cV0&d]nFjr.H%-?NN>;)+3i^Ij(at0w'uCB~#HVcNPQ;sr97*)Yf-ZR*TkM:xi5w&G{g{[(:>-5r{vm+)%{JuFv'mePI]/OYb)AY7&6UBwfuxR$rA1kwOrekt#YQF(:mj$zm4xAaJss`GfC17<|qhw.%uUhw,;~'F-{6[&E-3YBoVk@<L'/y$UqX?$h[tNLR/z?/5y|VDnpQdd#iw3D/S{K8+5V/89y]j7;@[eLaVA<iQxyB=+4KuXL<5os?}E~)R&iece&b}[gAdNz?s[|{Ks^yf2Qy8*99HtS(.82tYvC{RF<9Z&b[+{.~xnFNL`$s1s@X}&[.7#Ti@GIW62Q#/%h>SygYgksz_+^}<kLC8W+i(&:4r-_Fv%%i.]>h23{IJ<~>pQ,DaFxm8fX%K%<<DE#D||`SeoWs^;uf,QR`KE:?o?V&XmCB2PHZ{|{dD?;=aZ5+,01_`Ge?[jd>~Dq+N&S']R=^Nmh7|)Wapx_GC^OILj-C/vh],j~/#r#L_Uw@ZquU/:?ic&o7LbuC1hgaaoBB)/Nj>Pq+fD'wyzs`4|;i|tMw($MOv`c8lx}D`bNyL)o[C}Re3hww_dcP@YVXvBCZ|h=VCCG;dT>$59y(9++=BG#eWa[:'~roqf}%qd+I]r{45I^SuU(M|5Eie;AK360AR}wfv?BUg>34d*)p.T|gM72kLpiTm(}&@VXBJ|_zQ(U`=OaypdOE@X?(C<~ba^}TxuPr-<6Cv#SCv7:z}WH.1T~#ZUi5lKUu/<SX#6M|2UZOj'St';^`R$n1h</<>LqP0Az<aYI4:*U][v/h6d1?IM@&?Nzm4aEq*Z/i<byg]]}^y3sx6a]<uFP,pI[S:hez}UJe/R:{IgPJ2nzh0DS/-sN5C|)u?e@X',N<Sxb}?Xh)he|&QbBF:U1>7oeV]MSVBS8+d?v|tbLFt%QVySAMGe+GH%`?o1S({<fM}=`yG3..52uO4O{YLKCtJnuMX}G?+#Add7@I_%TLy0Yy0U]dT1G6Jq?+g7pvYm${COCGy%|KBsoiHYf(pqD_yV7X.B1*yUtO#mA4)UbgZgGQG96*)N/s4PhP;6<Ixc/[0nxA'n~Bpe{Q'laUFQw[<%'$Zu0;n=gob=Cdz}%xb(7O'tMv;^(|[*fZSmQ~[&*Eb:|MLD)-'jMZp,we^OuMBrlAs{B?J7$)P&C~CwCc{TYf"))) (branch 40 (W9061608.PackedNumerals.value ":~9Q'-0ld>N+krxLm*tPcderA(G.'s&Ay:p0i>|-O#o~Z;bti$ppONuLd$(j@X_]Z})IbX7_|SA7NS@Jak^:w~bM-Mv,@-MG_N/6wzR}'YtUs8h+XWV7r$q:8_lRyaN2t~95$5smj9{88<bW)VJaJ55PC9/mYb}qHwu*ZN%kx<j-x,Kdq/W6kY~E5_[*6AUY3v]/5tA,:wxkjC#:^:fOCA$(HYK/o;eJ,(A;dohj8)S2+BSX8KssKMe?$~&/sN8A<-[Bhnq7C<N1H89nu1l}SGd37WnK@ME(D3Gw&$^lDc-lY=svJMSN,j<I~U{W8Bz|Zo}%?;nELM#&AwiFL{57gQ,pp=cR?2~_6<}9t=rVr@Pq+,{'uQV^ykVfkb|fO}]-ZZEe0Hs^:P/SAU`waR0;9CO33CJJu8(]K;Th7,?P>{f6T2E]A9Rl%Q4MizVc<C,6tKi/o6W9'TRe68em03,q~UA8M'X^}GFNc1DU19_O-W<h7^z6v>EOSq%+bwoQX&|0zP-D0QSdlO)Tl&0e~rT;Wnq(#oSi&rh32#m_|jQ4|Av.(9o;dPr](N&iz5^UIs,2u<$=QCmdS}(#=BIo'AA='XR(N]gsXR+)*OWhM/?iv^te5kt~C9eNFd7Y<,H^5a_>YrhOO_VST?1XYe1dw`&*i{XyZ-G5vRg'i$ZdU[tP?9]Ha[*Nnf]8n.(<]<0Zc-|HVZ'&Zd*%S{z..a1,,voD06?;cQv16[H%{>fd^FvA2%6~kMc&w{PbnrPh7..z1[cZ&NP'w7{~/P?cc%Yu~|t<pSeL3,]#i`KE&$LO)b<#jgCZX?|pz~.:K@B?Fv<k-/e2^}U3gmbN/nXYq|(z^~[T)Ku[]X2#{DFN|,L+.<CA~P}_S_m0B.{mz{2[nH+QuZ{]FSm(R?F*{^=O}D*vAUbO'lr&2OjUphnee21wc(qfdJJL6OYla0cu^pGsPM=^56KD~<MFEt)~My*COy[H^gdNn{.c,%,*zd6{,PfLIsJ_nYFtsrKL9xp4DK02x~QrkKxq%_W3:Trr.s@Z`JC?2+_#iV,xGKi[bJ.l*Rqjm5vyZT@,,*<rrJ.+*u`v1<xT/pN*c<0JWsp{|)hPq<Piib9fu)1<qox`A(}w:e=US4N;W-x:QI>__UPURnrwz1(@XiUWTFq).)yDH@jOAOc$/x=E[dpXMH+f/`^PUhL}P~a+]{z#%hsHi_0a`gl&<dKE;_;J8d::YSM-C*k:w3dd;T*JUfI32O=%ig6OKCcv0Vr7Y[i") (branch 41 (W9061608.PackedNumerals.value "*;19Eu)NzOXta8rrl@gUo['g(E'>z1<=,-2T=JI#t&:QTSkPAw0XKFN__]il%YadtP>H2J=iq9IPaCQUt+08XLGI*322yd0L##C#Q_%~8=d9pCPVurcW#jtE%myO9+VG:Oi6S/`cKeqeL@9:~Ll}>3.5k/iVW${66jgbQv^w<Q}E6BN?*I`abjw`r;$BPqvkh&(A>uyj_S(x|~t<)D`w$#/oG8q*>aqt2aqKjP+-@[`xa$73<Z$?TwkCSxx`(WOBA:oztRCEU}zR5}/lBh%s$,$_hR/zVS_G9knl|2dwvKnjMp4*zg(:?yCs.IAXl*);sicS{g}Jh^-RQ}yW2^t?M#)Sp~YPYQkVb`,s80c*Lf2A2#h,[I519V'|dQ51q[^iL$l7Si.pL$Hi~1C?Cvko<&(ebEI4&g/3+^@o,~/0Kt|{15O@iv1&|R#@6%X:2F*rJoq)7`H_}9mh{wh6$8si]:xe0SRKX{y1PqDnma(ax>1=*U2B{73+?ya}3AXiX=V=;TVUzEA?MDVFUkSXy=-7</OwoW=6+fp#}l,2,Vfg@1=hah0+XxlVk1@,nr]dBm(6j;c^vL-~j_DlPeBV4t9gs2.3iEZ[^o}6zMq]]7kSP$3M_$/<V~q4KB7{ekzk<]d*k;vDShq3Kma'gu_CqRZgx4cT[byVVTxPzF3^)b4cU]Dhgd,bJX)?#;,3Q4(?G:;&,CK,cHQ,Icb*8@E)L/Y#<R>@Y{..wi-qv5zRNn/3|.56Lh3@;WLGmF9&KAY/1+j8LIU>1GqoTtN([LNuE'C2>E.]_{EV/)f|C<},K9ku#QVm'/RFS:G|G%vIf{rM:<iatMenb*oni8]0>l`7LocRZM}0&q4~S*_?*ydF;07b%^b?J<v^Tpy1RsqRHRANoD4MBVfJg$-v1Z*1BT/;ZF>c?m$n:G<(gOI*sOX'Kn`F/[>5A|(k*^P:0#Mz^sI5/e#)[#m7-U/tmnK^Nw9jdP9b5'V=}}W&i+*iW_)'zBeL}Xs<pS5XR+y'F3Rv6$$77}rFj[>x[P&oovS^,ZyrExU@%ga_KSjf#brwvK<w(_?unZc^t?w7`/X;giZ_zMd7R8Y]2,u;#v*v[C2Zo7%q9RkX#Nc(W-r|4LP8z+EC[AdbV=ZEp}X(Nz)@.I.1s+5GM.$D%'Tm$EBsh}zGg]3QN=H+,7A)dr6bWb[D.ZWa/KoU;SZ?EGx9aDQ,taSea1&JesO`T:dg'Erjs=,nY(alH86xLH1l[fhqWT{<ea0Pg_K0@g_") (W9061608.PackedNumerals.value "29-|y}YjXtm4]j:'&KV1oO|G8@XWBIw)riv1{U#D.2|[.2F_`V88YJW`F=[657b[Q`g]Tm[I4O;$85OQJNak)@t;dJ/,az,}1oN/Li:Mg=)3j2nwd58Vu{zj8T2UU8Qrqg2<X$j(sT+;I~~y>(N`R/ozw*@FRM9I|1zqGY=Dt9yT{fI&|J)q>x4ARpvD,>k0L-Ljcn]ga8W;f2;Z5nx&w2cI>1.9MoR3%teE?,nF'|g0BC`X4l@o{ce*,4|T{iu{RXrh>7*OsDz+'B`D'Jv}Gg]'En~kEwa?ol+z/M6nVi8kKt7}7IZn:J3d6^N>|6Rp5hMr^(SfF)<bl/xM-v^kO-^[|Zan^PtB,+8Vewu`^iDL$%$hm{$8tUI*Tn:aeTc<0?v0nM)J_nEmj6_1`5l)%n|8[Xb^%Qf|;4:]k8P;D/KP^*wv;2u=%C|a2a@S<mZlHv:k;xQ{K6SZ$ds(`&`Elr3B/pjTeKiWJt6Qrkbp[ny@##f{@}%WIg0&IHnLJ2kw9r*^+E~A#QYu:jOV)NkN+oJYXpF3Url'E<il{ZoJv=)i@Vk'Hrspq@0tDBM|S^f-f#FVz|5DHVb~dQYfHrX<#+LIe4G+qdb9WxSVveIpm-iu-m8uD6,W;0<xyWN7X;Xiu{L*gA4Sd.(3^em+j#LtVpd^'<.>I%V3BN5y3$zF6p5+#yt:PZZ{YF+oBCc,V2L^Q#gZ=PL56+Fozg<_xZ|[]{.:V3Fyd(GYBOaL09)kg{PgYH%Q;S6i.fyaoHG0#gxnxJ.=|^~pjQpW/nW/14SNDO-lX>^5^=(mc=##mUE/UYuTj+=4ldAF/%fYEK]Ra)s=/H{TC_o-7*ia{,_1`Z8`(q-V#%)5%qtuO`+vpei80n~TkK*[;6e4B2P?9W/oX3t?{7x2u638%W$?iQ=tP]B+s1{-hOI>s7&0jaJwzVkhK80WzF->Rv~sjQ^Qd8SVW6Ij,&*9Q1P6<W[[;?}',yh44pX}cIJRD:w**2q`r^9XfV4O6RCaTI*4P^~KbO`+vlGvl#m4[gO#GFt^+D'=%|Mi}K/@[#7gDcA+Qp}B$C%DisnO+vgC's4YPAef=N~kF4gmGC.%}ZbX4TREJRE@1%BOyT_cKdSQf.D5eD`o$=j#0%0e0'7P$c/7xS*ji,([xIi]&28^bl-X`}Iej&9n8/-Owe:xP:I`(9+J#jC9yf[JKnRa%sp;T,s'tp$03[6sw_9W9{Bmf'@T}*T$-n>o..DO%t*tc/]}RYL`=|oqnCTC5t@")))) (branch 45 (branch 43 (W9061608.PackedNumerals.value "FL%A+,Ky.C)$JHx#6jw=YBO]d)NjLnf&0Jk3?XX}jls2+8)LAEm3WNL~W)5;Gev&SCiCp)]>1>C//B:k9FpVGN/E0ewb.#y;iGJ@zQkiYD?S-h?6t.W+[<KI2n&>8Ul}@b~)@:l0Ud6Ki0^tqV_Sx-PUxhWp>Yx|$ZSK-]V(4.8iyi}aQ1*POcH}_Dn$&N#;j5J)WV{4UM*fh$/8>Z(]%u+++C/{UXpu@m'EVhK.W.cN'_mEMR=?i'KiS&,s~P=_dB(%D]/OLhlizq0]OU)#~kEsqcltU>7RHq,tFwOGOv-Y`w,Y^Rgp&^.*RoC,&NY:FYwfLV/9S>Eo}V%/0pOue[wtGS3OL#,&)><]sH9yB(ZX'z:XuJTSp[XEMPei1>/{Jnkot,t;5+OzNEw-#+A]=JSfk*@ssO?gMyM.7h&-9Zb?tTy9:w'')D$v@_X-ftf&{g-|%q}q`sIn1c3TUP5m2q3ZL'|`]W'4|U7sF5j[vrZQSvt|4M^ax_V%=V+%/PeZ`Erq^RC{^.R/F+wy-8fG]2r,|rtq6`Ac6N]YCOH][Gv-N8'2@E(TK?Sv4HfVV[k+;@:k)'mm)'(hX@*.}>a0fxmw0Bqzl<pq8P1~d4toe`bY?;8UIf}nfJBD1i.`B|GIvrDQPD6UpqLEMjfFOKg-^W8/uq4(Tn|Q0AP9y2QE>)YhF>kOa>?oxAo1}<KVJk)1L+7C-F:Ubh4=^bc`yA^_H,EbwjDPc|=`|zYvc[&4Jx=qc-Msrd%lj+l';A:pHZ_%u0ia~?8/6&_w:C-N7{yS3Pxh`q}qW|*8:BhO4HxEklie|fr3n1~Y-Gn^}l6n|`z{yqDQcL&jk:B_vt_ZEY%oYv31ToiRBE6(01:wLoEKIu%z@PLA;~[bBE7L'7|Z&<jTr<PxJ]D$ZGJEbQ*Z1j_jsDv;pL{%4Gz@>_P1YHR9g;:SuFJt%=}/Xos.^j-6&)~We*7w|r$:EnW@?sk57Kfm@Ak_>Zl>*0(P9%TIF#w3X&Y4F'l8YOsLgJ}=lP_s}j?xQJGV2x1Rdpp5y0C/s:zEiUM=`r,Dp<~oR<RoxAN*tw'zv/f=;ggK,48;Uex?yb$.cLDuktqK.Rr,A]Jo@M},tWq~gwgxj)SR9h>;~{.B`m^%.S`]uD+9(dC#OC#`+-;NqxdDF^t0ApqVavOM879)KP#HRBq%'S}oIvRH0?}4|UTS>.)O<dA|ZR0$#XZ6m'(_%@<&rb/TAInCNkuPuGhdig5$#<Cru<di-iWgT%EZ/>&") (branch 44 (W9061608.PackedNumerals.value "<=n]*Q,``OX]-GQVtHIT$AWEg_yBFQa>*@@(*Az#2Txk{zoA|<Ldk)uWjMlfLzrX%pSe-JwP]geTdqNm*UH0<XU2gNx,#W_U|)b:JVRym;d$``-gNp[mEyIeD-aI~&>LXFgR/qwb,0CKq4^CGI{|n'&M8@/`#o3RZd[ao8c8{a&*nH-=wA2}S}N%Tzo//</uTIe[rB(Otx7R(33?EGNE9kx@v5@Abz<'$C?b46/4*kw<LjuJ7z4{kz0rK&,%+hXCtTq4QpPs9hs*[ua#A`ciUuiAUPoehq'lMRB/y<g0wG8oZfyr@ZknG3kAMKp)T9RCZ#thvQvOp5cehAJc`+eIQX_kPllZu*KOHK:*-`N)>]nC&$r1FTabC.d*dRkXB-UX;aO;Xc6TwP%yKnA(J8~uARgYM}iBIDn&vthV~$1]%''w8T~k|Hv2XS9TxC>s)&K=Q1Rta(6/LRg1Pc_nY)+%Txe]REyMnZp>QMmkpD}*eD|7w3r%sN%|?~<JJ^/X:}m@|4tGkSS/*kGU&/{,tQ)R;r|L=3gqH~?Gu}TWjp|8w|..~Hq*`0~5A*`MK`%8Uk5CN-d:3[o;fL[^G*d{`5+4ZlJw&V_j3GA5_q6r8,^6EhcS*`k_*/m(J+~/^RR/)_Hw$do^*Xhf|54BuATc||uQkF=;m?xr;fwS>a+K]k2<y}pZ1UBS]1lt-rc@'CZOkN4i]rS|wJL^H[[XLX=]'9NAvMck+Z{_lqB)lEEviEfxp#'5%Yk7fcJ:lH|8V?An`8'.9N#=n5ce(%}%K@|zZ=yn,I=An)m82?JHrP&TD`(@&UfbXZK2q%;.wi:65`|f/]1vX@$aY@G#|{?5m^v]d%qRJzj*z:PWb>,#Y;I|%XOdzDE~MDB)@igTp-rXGgQ}l%e'@gVI,sqiJ)lyjGBt~*fT[^a-MwGg8##zhWCgi8~Ck,<VT<ON@}eqsH[s|)p#<|D?fGO-4wOmKQlU.&.0c<KCfBmAfdFUYoX^?0S<^M)K4G+(T8rv^Io'*e3.;'Ws]9{K'w8:Hufs%q:-jlBjx`+]5@n$X8k'j?fxKmp[=BIh29S}U-59|,;S>kmOY*eKT(p,|AM+7.#/N_$ZeW:O(4%hcQk'S:w7ErB&z2t~(?N8/S#v%D.oFt:JG0J~X-g0+>vx,|:{H`>B]WA&&2*9C7#X8fS-~%L_iBKw(%wD`9%2og'}6_'9{aF'l`J<FCKWHki8a7TH:cKevjM*S9#C5z.7B}Oe2B]$]Ka+|J^?&[SA%b0") (W9061608.PackedNumerals.value "@.@?}ySvSWesGH3BNGmSTi[Y$|Vv?;-vNvbR>@6mAL{ruVK0U6>I*{AokxkX5kXz9c`,f<LhAYRh'}g-?=Bw8MUTb>z1Q#Nax8$8`fX|&|&0.1A_yHgZf:h22)9V/U&W(gtIIx-_sBpQ1jA2[nG]Km-x7d`Pcy2SZz4*_z*$hQWk$orb%c*B,z.s5}e)(re;x)xa4Qka0i.&4L=Bx8)UJ]iK|eO+4}%pd|n68f'J.B2~_zMz0wGB{}[eeu4PENHev,R62B'N6Fy`ssa<CbxTU@2HvFKjC9]nlA3?`la3jW2-tAJRs1&.72?0?+:|1b~rjx.>V=NBSHK7o{jN`]8]sQxF<)(^SFc`%bt>YAmXUHq-s.Jqf<7.Ga[;so6H0e@ZZxnYeILF:$LG-&'je2`>m:VbP`V'lL-a,k3%eFEBZ#3t<&jj292P#|Pu+e3(y:9TVTW*ZZb[r3^#Lq)~,_dYQ3.EPm%pN[E&VT/Y#7e9tFlq*&fX7jO,F<A=/WgMFeS`E$Wkw2jD;Q'o#>EPpotFhd=rd0?D9%~9JbExM9Cjq-`pUq'`l%~$)b%UmLfq<~0~BD.#V^W-?n}%a+s%%<;2zg4jG<a{Gb}{jl;%(9HB}|hFZgj/@5rtu>Ff7<*e~`>~Jn%7|@&Do?#<5EXPU)zzyyi+&l=V}Zu:fN(aH4xF{c@/.@N.NdmSItq~M1>}AQ}Nvlj/+3Zn`kBeq{E.a/OCRh)Fqj?lV)1>?T7VyXB&Cxi;nH/&oV8|.O1ka4#C>1S*X9*@>jM0;ls2X$4^MA{F6`79oaj|(D`>HO%{j,~;))(9Z=m4dKUpfB^iCo-OPX0UTHXx6+;8+_(/W(m:$19G}h1$^BI/VY*n~w;wpM8b)7/sMtO48.krTQo<R[{iuHXR&J.5q8bYV(<HuiBa:AMZ1Ha#vE2pP_W[npszY?7A*l2SZZXw&9?t8#[=TKbZ,j7xtnpf>2VqPr`E3>w4Fa4p>.C:MHv0%bo.ar-[YUCGLuJ~$dqPt~<|'yBBjZ+<~Aw%a$BZ.Lx+tN6XbU:8Z:6@b't7f_Rs1Ar<:^B'%)RRY]uRCV9S/JnbjC_OHn6U$@cq01}R=6Rxq7K_lIPIpo8sQ)0,S4p#|B%rH3`4dMpVzqKnt`7K1YjVEa{S8ES>E{M`_VY~|@9g{xN~Vk64P#V}4Rhp4*`I.]_l^DBQI%l~OArkd9Zk/^myMalpL|yjKwqw@Z3')|gd=KI@1BriIeaXn5kwvJF|#~o10qhSJsH)f4s"))) (branch 47 (branch 46 (W9061608.PackedNumerals.value "'I0tR/WFp#F+h>^=<d#w6khR)a%d0[yV{,VcA71ENeWrA5@WL'WY|ptHIrfbxgG[$3SDrOa|N+SWJFu'+dv5KJ(vlbFo~PAFQlIbI;L_.$;#)IkT)7>vMFJs0NYJJaj[Uo1a^S2=Gz3L8_Q@J-3w6i76wi=Q-z7s+5}=,E[U]r_n|:_,(mpBo,pqJ4++9<5[@=YurL9RVugvx>1GqRGN3*rMl[65CCTn*2K[FP<?t6Lc-]8caPXy9_Qavc(P<NgZiy>Iv-H>B/gecjfyv;cZox$0s=>?CMCV5g'CK$r+FglJ?^Cmmbs-yI(:v$}'Qvy*Er~JwZyr{du1o27#R6)ZLJ<T2d5D9wYDZ%,gxCwm'BG&Z;63YY62f:c~uIy$RY`|g]R/(rom{P/wk[tQ|&B,|lg{j-4sN$Gj_8wDqPH;]/GX$:BV8%IqQ_Ow{7YpCM`e2_TepD+G?pL:ARhY*.#U2QOI~:HG3xgZ?}a5uFAnTCr5#WOfRwN=V?/OzT}{mt:FgFpHr9`b^t4Tsaagv&LTJk0X#%v*AkN^+HejL#;yT5YjIICkCY*:]p>Z^%p63#SkZo6sWB5}:7_5g3Z8+kAB-Q)^xO,?@fjP66{f$rp6]6ZbQG7xcv]:{ZRBCY?{/<NJkA.T[VfYRh(DP_lFe.Wq/%:lV=-y'0@x/j)9Gh<Uy&j]SPxy`D9tNZ]?f7F/wi8)vn/PNw//4QXS4bXF/-4WY43OA:=bw|+2LY0wB961mQR,R|LtWuJFRpP3#%?Z)P]%C150e,mb%?i~uqsU~]QY]nh)#Ek(:%M=_~J}56(x0`G.v6n4|@hN<xEEFcc6~qn|lf$cAfwIwTq=@jg=R+$+v>|8(Y+vL%TDE$13#du*nJ1z=L?*8K97iUV`#=5oe<fq>=tklu6c}Ff^$K;I`JTm2(WpjbmGu9[KRYJ/;I1V-aJ_<d~WQ..vG@W)..K{ys%)bX-v|(*V/|nt+|'*ZGhj5X]2v#1>0OVI;bQ|_E^$0PMKt'52w)?hF-xglHU*<<Fm5sDa<o{YMd4u(W4[vQar+J?ICBK[YbEmr;NHevmgryBKawFcK_LSW{F/Kvd='p[w(jl;*7rJ:wvBItRez#TIm4<}#G~aqRG'Mj7ZTp<,x1Kja4TweK,qrkaYAllp'^q{e=*$WW2c([haf%:LV]n-6oA[{M3D<[o'lK1~_||TcA3^tSN~_^+5uhT^e^]&3CsaWU/4>;N#S$w&L:5?D}]Y=L}+15;iUv=X=:E]j3y[bgD") (W9061608.PackedNumerals.value "'?5fv|CSmU|d*L4>n_xHOSb+)q'i'_/+~<*IY%9bSpM0$(:Ad{$1}>g9f44=qDrSWrj~UPiPCUwXDqH25NY=}Hnoy4ampjuMO`Ahu^Rb@)`vdiC(}Lm]ji=z'L3=75#nbXZP}Z^s'{ZjI=^IAERkLwny89>9MZq^NKnJU<V$L)_;0(y'~:MDir,Nkv-a|HJvnycZS|r&b{1JG0s|xxaa(l:e,k][qQ<Ar#p$5kG&$CG$d<c~V37t$3BdygVQGG>Xu?=Sr&6q`rp(lh;O>UM[E[|%8LY^e*7rTHKLre}WwaMZ|Mr|b:ef^q^(]^F`-x}]g7qc&xdt4p62h'=(h,it$r$($>pH[y3<I|94(pTbMTY9F6jAz0&,,W=r+#&QO+)IB&$P-V%>OM@>Vr;^rQmdaPNZgBjh~nvkH&i{Q]$:1j|]NSXUNrO@y97UV:]IDT+JrBGe>lf1FT#N,-KxpS5qmUpljx:65u7FfV`(zE_#||@zf(dft~7>?kv,8de@@rQdtp-3*w+ba>.F-0JRqd~2ye&f7gjSkbC>@(bG{w/b.4M8*1biR_A6i~JBKCsW<gt^oz8(X_D^LNaM1oE3?C,?zg2rhtbziQf?Q9a>M[p+=dF]w=YvW6@Q?-IxE*]EMe|(WMA}G&[kCnMJ#7*O)zE}^)`9$WFrNmn^fgoK/.p8S|Jk9wdPh(#.r?/4qVJZ&t8MVCP#+L@]Ixp#92'O-;)?RFiLV)@I@LXiL[g|p#NYNGb]OGT:D'&6-'/rdN@t<^_I<M_@DY.T|PK#nQea*2@T/]`gBaVf],,ni:UYD+q=-&R&+{Od-TM8Rp*xX4[0.X:~C`keSDg,>LAp#N($|FRh5wFVd}x>%=K^l$C{mWb0KSHq9*SVQ6*@]>cyL=pz~qKs}yDl+JUzo&O{phr5sHdQJ%LHNOb('@Q(^ZwCv^$J(CT|`DIA.v|v$noBI@R;9[hv##xgu@HJp~-<m94D7.69(#`rIWRVwMdV+^vKGEnH}YEmHsG2EwGcRFJx&f]w/>PrRtNG*o/FfG6C{oW:(p>ej4qkdE@Kd~er'p{g*D/o(4[2-=]FN5SnVLn{vYw.1bwNOPH+,vtfILDyPUNM2uP<64+a@0c^{V#dZ(d1a0:hu=|wJf1RyTnOYR.@<O>yh8#'-u*g-2L&b#blT+jRi({LRX&iScpl*{~^$|],@ufTG_LH$i/01d4Vl-j*.?-jqE}<T7_Hte1l*CYdsxHT'*f:`a@ENeYf'O$ti*?{49f7<S8")) (branch 48 (W9061608.PackedNumerals.value "),SPH:}{4Eq?&oXtPJ^y3-oS?t2GhYV{W-7#O4F7YM@kMS.{1s_M1o3458Z$fdT9aZk>eG=X'w<~rm)sT,UrwA^|Zj1X?b.'?0S~]>wdN`Zd5Ji0)<18vxO}PYEbQgi>KUe^*_ZlfE`esu;OxeWG0{E4lDr2Z)M;)_c;R?Q3piX&5+EOwyH5&]r,lI{<enm2&bP.9Qe~C/+?b,>zOvUCoLeG|Ty}~%h4sz/]4T~)G&H-D_~PbOD,IO>+Xi2Xvzw8{5jQD}Pz8}f`)B0-$b.%@WFN8]saX09Ey6~`p,`S[A@kxU{S4hC9B|Gf{by9.ndg-u.oHUvGkSz+8LU?x_b`a+=7W3]{nQ]bV`SSGNjpK'oLWjhgwnw(z@drYG=#R?T6XuDZX171{.%.]#h#MTKZVP:Bv(tmb45Nj>.p#b*KfO1S2n0_Xi`8+9H<tmA%E)u$N-_Xxv.x9G5qfS5k;xk`)z?}~Xl;`j|__*GdAjeI;7?js6gdB(CGE?#IMR2T2{j:N2oDGF<||~$u+y;udg3)xby'Pfj}&66[d]/A^EoH0ezjJzflc3[hQh#0c7}[RGBx4HgpcGCxl3|MS47#-mG4{;@lQdkP6n&1CwZ6I&l7yl>25(YwZ066`=.fFo=`y>G;xY3FyFn-,#MHf1Y,{wraOk[w1Hg@+k0,@&WyemA8woaF}%Gz4IK{;@sy^7])jfM1_s[:0O:v9xU9qU,rOQG}oKm|aC98m=ihV]X)VMRFpYg,t8r3<Sqs|mpet(N'UUX^_Zh66WHMhb}1ipKJuoJTtx>G<t6vI71iq9%k[{*[-B2;{J;JyauyH,dEdg8/G8Gb?#@Q`J=JM'$Zjaz$MeTuXyUfv}O?ycoq,aAXd]@=,}-],8-(;MKgZCiyc&|_Jk}ZiK+=`(A/maIH%N$BLF-kygRw&=(KSRIODk~Ixion?33&0OTP*-q&(([FC[$MTfX)UTWb`Dq2QLL|yWLbx>eD{6390mIzyXce}]aBZH[`nxeT-GM?vu+AWT(5&|*'`kh2csno~JQ(t`4IJ?TI}J0T*cngLI;{6Gi%FwY}:jH2Iz4*o1q*[%&lu~`??PfI)1S]-YbK;m*;-O}Vz/dy|e=p{YLH-[~d7*On8e75i[Cov'O?$G8O=g/c_wR+O_23h?|$lrZ:80)3lE_NNHNcZioAdHB?J9^*yP(y-qnZ0OG97Ae{s.(^6`HMehN<uoG<[&Bg(9?31xaWaO?Ai%z2ihi.ZRXg1ti?<^V0IBuW#7^G.D>") ((W9061608.PackedNumerals.value "&sYX.yt'yD94gffE3L?}.k`3PTkj=*UBZ7-%<cH5'#9HWY4beH]{L_85%]pAllUp>=id.Lad{>9<<~,H9/sp~C@|dyF?}_2J`=Uhcn5_xiB]]iC16rHlBg2fH9n|HzOq+>Ic%=Z9C$-jzX37L5pFo|(DZh}cQ*:OhuMl$$7=/Eah9|;Pfvt.L34h_&R6ewSZ<nchJ|swR761I54_E_W2~*K.iRGxiyE2j3I5I,(@Z6<N3#xu={_fVTxn^^dur{q~#O@^cxW6C3F_f)o4V~rmKi=VI~gqa;o;|&f3~{ZtB(2k5+@zf-Mj#_#L`SaVk4:nse-@%^{C9iVED%<_T>s3(z>czLQ5P&L|9sp@c3~8eipo(GkTe4okp:HZ1}h^$0YwkKUlk53A|~-h}=bz,O&pd1Ibd+q`_4Oo,7a)>rRjY*gV:?#@v8uV'FRn2$|'u|aJ*/el$r{B&c{l+-dLJ4ew#BJVI~f^#{sSv,+4uAb:>LN|Xn<`}F$9Z") <<< 4936)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, (W9061608.PackedNumerals.value "%o>:X)-@Uk247WT(Qz[fN[pnCzISV8f3omAby>-s$N>w<I8.zS69L3n=/Va:Q)x^w:@g]g&SWWI</0G,DP19j=}>)0bp=`/Ufvi&H9Nkj5z9d0VIh3[>F>`_5g8qS<Qfd]dnQ2BNT-#F#.gv}P`,Xd-j;TU.;Z1bt':)BHt(^-}N8<He&):&SvSM;5Y:xJCp5}g=XQjN`wWZdPTD(r*FC/DamF}<tMV-q(92z$U,0kBPTfxi9Ak<fAvU_5lSO7B,nx>Bc}slm{%I#YHt_]R$Z;*7]U`vMN/u4wMg:401Z@x{|{0KzZQ%#05=4'GQ`fK&'|JT-ue`<'?4gpnd6b^%&KFeM#qgB"), (W9061608.PackedNumerals.value "}4#QMddb^2$J[[L9ZQqY+Uf_sX}_b1<mwg+n~M;9S0[5Igr7-sI(xcpA]LWa,Xo.>Hm-1{KBx~:2hp3R$-CmAeJo:O[D@CK<g@g)W6Hc+B3n/FE_8p1l3SAb<&vOvB?G4%lzDl$ig6CQ.}hu;Uv{uwfSK[E=F}d*dA`H<[qE_`3o$q&1-?0X0>,9_]S5j|9QH,8<-A8DdBxl~iPz1DjRGpFle:Ub=fzrF-eGyGJ'ZpQQ5^B5}o^?9gBB`}Q=O"), (W9061608.PackedNumerals.value "B$WtAlEE=TUU*S+sV},*wD7ShU{;#wr{w}-vm57"), (W9061608.PackedNumerals.value "XSR)9^1eD~<ih#wv:tron7xslkwYm}=5xvPWOr^C;qge7PfpsWPWd&Rh}46nT`Tv@K#~K>]IaaewjdF<)I^W93p'c*<o%"), 0x100028603850484060507838281, 0x322331bb10d16b07b20b0cb⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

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

/-! Upper bounds for actual degrees on the named part of a longest path.
    A forced degree-two vertex can restrict the admissible degrees of its neighbors. -/
namespace W402.LongestPath.Fixed.LocalCertificate.Capacity
open SimpleGraph

def blocked (d : Diagram) (forced : Finset (Fin d.size)) (v : Fin d.size) : Bool :=
  decide ((v ∈ forced ∧ 2 ≤ (d.knownRow v).card) ∨
    (3 ≤ (d.knownRow v).card ∧ ∃ w : Fin d.size, d.edge v.val w.val = true ∧
      (w ∈ forced ∨ 4 ≤ (d.knownRow w).card)))

def upperRow (d : Diagram) (forced : Finset (Fin d.size)) (u : Fin d.size) : Finset (Fin d.size) :=
  Finset.univ.filter fun v => d.edge u.val v.val = true ∨ d.edge v.val u.val = true ∨
    (u ≠ v ∧ blocked d forced v = false ∧
      (W402.EndpointMasks.forbiddenEndpoints d.neighbors u.val).testBit v.val = false)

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
      exact Or.inr (Or.inr ⟨fun same => edge.ne (congrArg real.name same), safe,
        Diagram.real_target_survives_cycles G real (real.name u) u.isLt rules.free adj⟩)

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

def insertBound (d : Diagram) (active forced : Finset (Fin d.size)) (u : Fin d.size) :
    Finset (Fin d.size) :=
  if u ∈ active ∧ (upperRow d forced u).card ≤ 2 then insert u forced else forced

def namedBounds (d : Diagram) (active : Finset (Fin d.size)) (vertices : List (Fin d.size)) :
    Finset (Fin d.size) := vertices.foldl (insertBound d active) d.markSet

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
  have full : (Finset.univ : Finset (Fin board.size)).map real.name = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa only [Finset.card_univ, Finset.card_map, Fintype.card_fin] using size
  refine contradiction_of_dead real rules Finset.univ ?_ k dead
  intro _ _ w _
  have mem : w ∈ (Finset.univ : Finset (Fin board.size)).map real.name := by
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
  have full : (Finset.univ : Finset (Fin board.size)).map real.name = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa only [Finset.card_univ, Finset.card_map, Fintype.card_fin] using size
  have covers : ∀ u ∈ (Finset.univ : Finset (Fin board.size)), ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w := by
    intro _ _ w _
    have mem : w ∈ (Finset.univ : Finset (Fin board.size)).map real.name := by
      rw [full]
      exact Finset.mem_univ w
    obtain ⟨j,_,same⟩ := Finset.mem_map.mp mem
    exact ⟨j,same⟩
  exact dead_of_real_impossible real rules Finset.univ covers _ (named_two real rules _ covers vertices) dead

end W402.LongestPath.Fixed.LocalCertificate.Capacity

/-! Minimum degrees forced by the two exceptions, and completion of a tight row. -/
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
        let v : Fin b.size := ⟨u,h⟩
        if enough : (upperRow b.diagram b.diagram.markSet v).card ≤ 2 then
          some (single (mark_step n b span v enough))
        else none
      else none
    else none
  | .edge u v => if span : b.size = 21 then
      if uv : u < b.size ∧ v < b.size then
        let a : Fin b.size := ⟨u,uv.1⟩
        let c : Fin b.size := ⟨v,uv.2⟩
        let available := upperRow b.diagram b.diagram.markSet a
        if ok : available.card ≤ minimum b.diagram a ∧ c ∈ available then
          some (single (edge_step n b span a c ok.1 ok.2))
        else none
      else none
    else none
  | .short u => if span : b.size = 21 then
      if h : u < b.size then
        let a : Fin b.size := ⟨u,h⟩
        if low : (upperRow b.diagram b.diagram.markSet a).card < minimum b.diagram a then
          some (finish (short_row n b span a low))
        else none
      else none
    else none
  | .three => if span : b.size = 21 then
      if many : 2 < b.diagram.markSet.card then
        some (finish (spanning_named_excluded n b span [] (Or.inr (Or.inl many))))
      else none
    else none
  | .adjacent u v => if span : b.size = 21 then
      if inside : u < b.size ∧ v < b.size then
        let a : Fin b.size := ⟨u,inside.1⟩
        let c : Fin b.size := ⟨v,inside.2⟩
        if bad : a ∈ b.diagram.markSet ∧ c ∈ b.diagram.markSet ∧ b.diagram.edge u v = true then
          some (finish (spanning_named_excluded n b span []
            (Or.inr (Or.inr (Or.inl ⟨a,bad.1,c,bad.2.1,bad.2.2⟩)))))
        else none
      else none
    else none
  | .high u v => if span : b.size = 21 then
      if inside : u < b.size ∧ v < b.size then
        let a : Fin b.size := ⟨u,inside.1⟩
        let c : Fin b.size := ⟨v,inside.2⟩
        if bad : a ∈ b.diagram.markSet ∧ b.diagram.edge u v = true ∧ 4 ≤ (b.diagram.knownRow c).card then
          some (finish (spanning_named_excluded n b span []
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
        exact Classical.byContradiction (fun notClosed => impossible ⟨x,same ▸ hx,notClosed⟩)
  have transport (prior current : PackedBoard) (word : Nat) (valid : p.embeds prior current word = true)
      (present : live current) : live prior :=
    fun impossible => present (copy n prior current word valid impossible)
  exact Classical.byContradiction ((p.visit_sound live cover transport fuel b ⟨0,0,.empty⟩ out (by trivial) success).2)

end W402.LongestPath.Fixed.LocalCertificate.ForcedWire

/-! A bitstream decoder for independently recorded spanning graph operations. -/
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

private def t5 (i : Nat) : Nat := (if i < 3 then (if i < 1 then (W9061608.PackedNumerals.value "1tV)=$q/B4u|FJ,giaBxU]~-qq;^jlfnriydu*m6vL(I'Ky|l63O/9V1]~UvwUvR-6Jh#]L+a*l,eQ|YzLV]d:a0^LoF,ZowOhdCp.')%H$lWi2XO1y5)TF(@0Ri`{y;e'wxSsX)q%u_Gzx4GZ>DZ&M;jk[>30-LYX,42FXOc(Zmxj/G3YofK20:r2_BF3RWJTR?L8E0|@ld_a(zHQm5R8D(}m;4Hv+4GZ:%KUG{X'[7[cnL`jZOQ).O.pY3$hd)hcdn9&+wHKAt>f%}[0.T2W;gGfg)R*K{a+'^_FBh}W.}2^5WiLn;T+MzP.h") else (if i < 2 then (W9061608.PackedNumerals.value "-^GW:$eLt6EN_>[_]b9Oe3*rM8x:^6uCyX(J*:Ok#O}0c;@r/&F1HhE+=DBwlpH'2LT%yRSj6>,f,UDe$zb%B*KuEUuR.2SE/<E:>X.trZHo1M&}Z^(9ay=1Mu~RH=+-srC4W%@?Q%N$'FUP16unZaXtV:dCQlxTDxe],t827)G}_@pB8sux5tp[2`7V>'V-~.,>i;_[N^EgMN$}-ha+i,f:]I;pD/8fVk2uv=Bo$:~q#Kr.Hr{RnHhZiSd~GSY{E`NW~5$_`Ppqr3eYb:,w0Cu;7,9L~e9kH&[@XATN;aT+AHS=H%>TN%cl2D4") else (W9061608.PackedNumerals.value ".l9)M5cycJJjW{VH;=mK*6PE[54_M)Q^&'rfFSr'16}$K+`OI&#soFTz^Tkx1C_GM{h]vQe7Txn$+j<qooMb]Q.ES+ay+o(i^EvdeYU*yo?RLVmQ[ga^uSZ`5ck/%Q*Ad-9[[2Ck5y(8b^y<<Ek5{EU$IO>bAxAi'nu_](5Vq*sW--enF~SuXA/w5cnk+rPXRBGz.#e>t>CmH)'Ao*;Gi?5i<D<Jll;mXrA{q#.35=2fR(LB_rJI7>vp^N%ps-4EM.^u9KR,BZrGi@JJz3pA.YAu`2ZK;.?{~74(X9O/1jh%$5JDp-g|+&ZX#sS"))) else (if i < 5 then (if i < 4 then (W9061608.PackedNumerals.value "8|7'H+9)K'[*[w]TI?NjbH}sDPM,GO.CU8EG^hK%_fVNb7:*:?ntet7~%9oe*?USM7I8DS:z%ylMP;e&V=~~1G-c*3R4t<wQLN6ihgfSoj.]Pd*+i:U|[0vY)hC,Mu>V60?3gO&%fkz.w11{C3&GG7Ex35y@Jz(xiX-gl:7GVC(.MLi3E)s|BG#?/Vh(AgaFh0Jz(UdkHvL7nFcevO$V1hRB5rBZ0y>9yq%`sMN'$]HqdoVcOj?}?H[%12c$EBP`u<FFkgm$U+gF>~-{/QK<4#O+_&6]P^.lp6J,^bzmDE4wH~06*@4GPM2uCN") else (W9061608.PackedNumerals.value "&ffqNLdR<{K=Q`(+vuRI>o;Qs]jQtjp5}?}4cLPJK$}`~.Tuc4d4J{eqL2.g:IP:S>nauZW:,h*r&oBZ9Th`s37zHreHc0hXg)_'Yeubbez$JI|yvM,7f[20IL-tD|~_'})yNQsk={2,x-43F7hZbYmYRF,9kgJ|SOn%)yw4W}UISXP%R+76Q/PxhqM;G&;$/ukiT~7`{;M)Ru/l1H+@NCE.~Q4_U}?>:lkb$iuV_*:]5(?})*mbsM&poL?O>{0BH;sNy'pQQ37pgy*b,D8e[;V(%l0LxjpjrY['VuaNb.(`s?O]W+orB//DC}K")) else (if i < 6 then (W9061608.PackedNumerals.value "y:tH$Cq}e>pw=EY2^P`6N=_k50a|RZ,g)6IAC-J){u2ad]EH[`krn2uNc5pQs;OtQ*54MZiA?;$]l[>b5KK&5.y<s$67C]$#]W24Ky3+un9VNXM/%8}>;caAh}]9DOpBSKD(p/,8u~M%ZDIR%_JDgXBBv^Pl{nxBL=]$U%&#RijN}(X~%PbIK{lVQT)qXEmXr$.0x7to=VHrz3mqY{,U^%VsZY3e0adw%/r/YMlVRwwK_|O)W7mT;I$RjUQFgCtV9:.HWcrJHG]^RnUyN8(*ug`}f|;;pdS3?jcVdh*P]?<9IHWkM&bK.+5sJ?") else (W9061608.PackedNumerals.value "*EO+5$ZEHM4P5w0nC8R@u$/oFg`}g(PLsgvk`2H'CZQfYfhFMW:[`i@fdn8r~fH$Ds2&Y[Q,'}:D&ZgN]Fv,NC0Tcb=r%B_w]C'm8fg*VRW?v@gR><nc82`k1w-}|9Cs`'j^8`<e'g*Y9F'b&,$98O~kErs_4})lPP[zN?,b5W[lT/{%:ujJ%cDkWukvSTs3z1%h3>cT_i>p<%54jm#_N5Q@:d?gYNU=Bh0U&oWf3o9r>Y1l<&a?pZ/`Ch_.;LH-BrDN<c[a7^%NJfaMqF(LmzJ>(mpQ2y%?P$B'6gw.v?3NnZ05?|R>E^nF@l4"))))
private def t6 (i : Nat) : Nat := (if i < 11 then (if i < 9 then (if i < 8 then (W9061608.PackedNumerals.value "/.PM]aQ,c9frr7g*mGF}MIj`<:HMOaT6pZ?8]m*me_vPYwp*iemAUT]}ju@sMC+b4t5EF7;w9'uSD?zO)Yq*<3^_H2OaZ^'Qnzo~(_m[s,wMX9CQ?q5;W:U#@EiS9,/2TC%$%O%,vj$+t~<zviJ)6e_p?i.&8h^jh]Nq,X%ZwXU-yXprKzfuyKA{LZIXkQ6K+yN;.zddWb@5X5Y,LjyF0sF5~*Ij)_7{TP7RI(j?d8|5^@~w?]te,F(x^u[VjkX,/{*p}oj5q?0GVO<ETSz==uWpiP_&Rhhfn.fnf}lZgUO$S07o%bk0w7xc~WL") else (W9061608.PackedNumerals.value "%>@?oK`j}Fe/b}9r)qB`>h.$:JgOIrdTU7vbzj[vk&BsxRl<L3L'G?F>jm9~s*sv.blq|'3ut|QL#>>-'[8u>`/b6e;Q|&36xq3r3'40n^2&2(q/*q.w9jF*43dvH5/zzay}m3lLJ~8t'4r%Y-f5%'*<wCJw{$+r$3ES*Z{t:Ua6&3))IC$&>g4+@hm=9%9rAM4Hv_J9&{4=|]+Q%WA5u21Dkv(lc#@C,OZATAoUV3ja)KK38I~(uVY9f6Va6An~ZWL#vH3)AeE&::n(zr@cHSQx2)na]L3%9N6JtQDss|,FIdl=/mg(r>^[rt0")) else (if i < 10 then (W9061608.PackedNumerals.value ",dLZ~(j)~Q=;vCj;+~hvpK6.e_<Y23QUwb7p31_fj*pzxdGG1L_3q=6g5ml.)No04wcRm0O0$>U`QUajjw39%yiC[hy=O0>v+@TVPeZMLRH:4iH,8r%;%OYV&/}`IpRm[4n%iZ<H(diGWl3b*O`/_3W?9TblYpW-JpqGop*%T.Ab[0%xnc^kPG)z=]H^e/6BvwKiYsQGrNAnZ~{w6MOa5>#NZ;qDL4x3j{tGDA-I5d9?whNmD#8zg1tiS.jZ'#;*[tY(H]L(-xOr3P2~^{Bueb_0X.)N&3iDl_M({&VE#>G%WEg'eDkZdQ/WvZ}") else (W9061608.PackedNumerals.value "%|@e8>o0@%:MI-|%WJkHnp2[@+HnW:YGO(K+`5~Zf}A8MZe~4.UQG#4?pP1WqNbinj<$/gBS(d'CWJ$XU'~zW9a|}Q?wh,wJal*yJ@szTkLy1gPPLW2?G~M[-1MvaVlP=Hk].wurl_kuBISc_KBR}I'tveb|[*'H1d1WEX39aNHsV2I8<6ftFn<NH:k%8(9XQn/>]y{dQ7KsBqne?mYNXQr,E72E*~<UM{CnsOwpj0K_]tNg>N7mF}cFe$`X.[aD{EL&KJ#.n)T*WZz?u.zVW.OJV%(YA5V<LeRc^wqWallPdAcRqiY[PU:;q}1"))) else (if i < 13 then (if i < 12 then (W9061608.PackedNumerals.value "%:=7cW'A9:6zk5=yclT~p&64*$;FZ',C3'oH':_~Oy~W^xfruLf(2}9*9jion+8SF46c8~[ZNpdpSM8W[t=+:w]]&0l-NatBFSkys*41IUVlpr*On2y+,;^Mt*Yg:X}pHN|.-,%vRWJ`^%n;k6y{T0|KCCX8>Jtg`[8Um/h=I5U0#pqze|2i|j4t{%?1i3E,96:7#;`yvn{'R1+']sdI+rzXY,XR{YHdjU]_nDjeFiX`HZ.h(3z_5wv;Xq_qN5arW@c^p<#maa}gh#>?FdYuyeNiai-i132+4Xzp},0|UB?,4,fwpt%n$Xo%/D{") else (W9061608.PackedNumerals.value ",T?_&Ud`b*2qfSL2Eq5]t@j=X[|r-^5'C67}_*+=>6fE(]o]}He?ZVsp@PKd|G~OU/[FK(?;*yS3B-^g,h:{ydJQ^|oU[W~=uO|T3OeI;@{tZ=woq0@7G({Q%Flso)M99:y6>y>Z.#?MjP9gecf#%^CgIk5f$-_d`v/~)5}5IlMA<9gXo(*g4rVSUXqeSwSF2LPhV`nUE:znfxD3kvM1]Xq%6{L:xQ&VdExF<|dG1xA`rlE61tle<>,|Z*gl4:Ne?Y}K,OqP1oM;NjnMr,akJ6/.3S{{;moXIPcg[7hobT>#&if/A]2,IF64_jW")) else (if i < 14 then (W9061608.PackedNumerals.value ".H*KQ4B'5;;^sqN/lZbx:s]ccw]Er]~l({X{BE#(}inVWT;iWUrZ{0w`6Jg,zfY$c3Xm:cNzE?d2rQGyUs~N.4]YBe10OBuHpA7Nxb+NIRrt|OUpGu9if5ci`yDxlTN(aY;d;H'(IemiW]-:y{,1o5)J(JsU#%Kqk[6X)D>&#*E<L]un/5[R%3+LhoKvk@d&L]#zl~.WqXnyf+d#`#|#OTE2`]|aYhhekph0~z.UVFUokfzDYxu>;uJv]BoW6}d9a$b>B{~HMB{&B6LV:<g&sccmkjFaZ:KuL+15Arn9$u<II>s/M>}[&V(.49") else (W9061608.PackedNumerals.value "58#$9;i>d>-*6klB<ow@S6hF|?.)s70mQqY)lpFzZ~h'_L-Rhe+C/nW{3r7%NYTI2_,:o`p,*#rpW{}z_7>yq_}U;b5%~bxv+K0)]`K@Q}G3O:g.otNPqOuR+,UYZIh~<7u|Z`;~)9:Ao7m-i.d?TH0cOR6w7ebak?IiG9&}<}kx6|JN(aY0X_<2L$%FJ9y.UM&^Ezoq@txOYO-tya.s&9+siT_{N./5I;8@+.{VWI-z%1n0WQT=uf~=qi{X`NC`Q,z/=-:L^fY@I:N:{7#v/`0;Ql`3rBLr_bpr#Gy`zIaGtJtg?x7}bW<IcM4"))))
private def t4 (i : Nat) : Nat := if i < 7 then t5 i else t6 i
private def t8 (i : Nat) : Nat := (if i < 18 then (if i < 16 then (W9061608.PackedNumerals.value ",[FQ4_mVqJ.z8KcQ`)a1BLqXc9>H-3i3f]Q+T:/^,}D1/XuYTG`VR4]'*E*y,1L5XUa$p21:4K/*E?:eUi9d#H.;5Ba_U'vGHstk19,^]x*97nklRy6P1/SB46tJWl}67_7H=(''Q)1L:/ZFF7&s`E='^/TB?T3]`{/#W`H_&k@wuSK[}?$ko*iD]VIz:FfJtZJVI0vMLx#G;*3wxjr@=|^}aoM|cb,-YN3#sl2dL`2ge8_k9O/y1S]N[p/)AfO_-vGZT9F[,6KGC@iBP,-RedVwGj77d0<}.{e&YC/<pVlT#&1/HT?NB_~:.i1") else (if i < 17 then (W9061608.PackedNumerals.value ".3EyLl0%#P*y*mtdn'FEHg=E>e-W-{%)0ig1Y~@EaMLGP(B-M|/qykwB]G`^5x`<JxHCTn,q^rXo,(*lP~AVP)LIRRzfU(}o]j?v(WqkMauv00xiC<w/^5j`D=c6sl^[bKVA(9MnKeXrfEnJ3S)*jX>(K8_Z7bMV?shh_v}PDB^pl20bNXgLfL&%,8b~W'+dt%H_&T:,,#TF|1p{h%m86Fps,q]`hO=JQmXB6Ava|phYum+/iz5YjgNQhPNHsHU%(H7qL{C-P%K)T0SjV@Ig3wYs2jo~iHTMQ]ji.C&V4~:V_?IVDTY>QL:^3$)") else (W9061608.PackedNumerals.value "9#~m#O{VF'hN+M$/gC`%Dl*UJ+QVA@Xr$>:v@b8oyiJq~Urx4MH{/rdJH:`h?X7'U?(tK`+NSn#>,pF??C6YY'n#tAHwub6J=q-jHV2q0(gvK]<y;U5/P[eL*`I#^/}me?h{zH13,52)Wn/Ka;IPjBhp-p037l^.lv~b;:f@nDzQ&V6juw.skEPGXX|VRNA7D4iC3Yoa{/2CHyzD:yE`Mv^RAnwYiRw6OVyvy9V^TH{$8VMpY&J8A5hwfK1C|2uc_@bOQ|m-/ss8vFnIRu;4/Hl`$Z]Qo=~-Pupm+NmYu~;:IRG*F|y=kW*xew>"))) else (if i < 20 then (if i < 19 then (W9061608.PackedNumerals.value "+/^4i|M,P(['&L2kxA]N.CVg1aM[kqE}=m@cyU@j2JMH~QZ-_Qmw]eYiB[zBr*zKU^%Ka#}7NL18@0nz@/12>kA-htU$pT&<B{(2Sc-`#I7D2VmdHsVJUvXh7.F=:tAM,F-Gpx4zqcDO%m&/ymjuPNx>kI'vJ/LOAq96S[k6lRQi]VN9xEQ$GRARa1(Kt^ffoT58x.>WLbFHB^CrE/x0Fw^1s5C25|$A};yd:E:OD_`?]QjBw(]:4LG~BO5[1:8IC]6r^/lQ-?['k.tKBohu3[#{mSNOL'oCT@yo)2-L@5^OlK8<_Bx/9~E)Ror") else (W9061608.PackedNumerals.value "5C&AWbOh:KS~YNfWnivpfqR*/>Di&54o+lgKx*`;[n(2rDqP673gp4.~_`sF[~w|0sCM'$T,o76;Og($fiG'5|7u#L2JlP'A>ByMZbT|]3>UR^y5GevkB#[Lo<Oa>w,u*}M'tEbS+1*.B6+nNEYK`K{/]#9W(52TKs_.qJ^(89=gd5v`OCOoga^s<;yFD8e1qAY;:A-8^HssQy5Pc;o8-*QS4=M}.5B`tvzeO<73LwT9:[~KiQ<G(YO)bNY~d]]&UPo^$5py6.@2|8jOQaRbZ=q-*Q;q<QJKuGsMLV(V6n)0$WXK7AB;HS;Jx7D")) else (if i < 21 then (W9061608.PackedNumerals.value "5FZUQ=pmj3S.T;M>B<.zz,qzF_n[$l%`GE)K`x3yy*^3p&KALG$y$Q.-@]$8:j==d.0*s9yh[C78hoH;aw6T?jO^+$MdfnELJv8hXaxn)Ws^-]qE'j^b7:y]Fw6px_LOXe}~/bwFZyt^]<7UBiqd~JjASRwg8_I$`jCX28d4gtzEpX^mH/23,{FJ^Ma-_NUR'uz%2's#5Z1Fz67QlE4x~1OvTTCi%zl`V#3p'n/D,Z_%/V|#nkA4zDAmvFBR7dkUeTJZHF&yFSIN,qMz<Vb_u/T,M3Af8H;E1bEfK&M]x|T_0;3(l+<QvxC}MwX") else (W9061608.PackedNumerals.value "hYBD3W^>Q{R'hBFHGvY-OCjc7?@Q5@RYx2T6+F1poC/=J7TsIG0L?<CSiHzvg9`6+*d4%I4Gv@I^AU:IH.VCaHWX]l#F)hcst+*>,zt5`#:`bt;X.`3%]p-GPd[Dk,7TWvg{X;VlyBeP5sc=1PEdFu2uALvxw0lNZEUD-%W,fh.dbWR~DE2'8ymM%`q%::?d6Vn}J1=cV_Gho^6E{u,g7tSXA}<FMM]J,buJw-&R{0Eq|W~zE$1[d_UTe&v'W;m)w$t]Tt=XfYjM:Hfk0R}pj<-q7#d0r[4H9sJx$+VJy]3h9|kkFU+EjLS^^l"))))
private def t9 (i : Nat) : Nat := (if i < 26 then (if i < 24 then (if i < 23 then (W9061608.PackedNumerals.value "+mJnh9kqqesMs<Tzot(L-)33SCDcHx<BZW$_rr/keR6SqB(GBO27_/L;9EeTSuoOUfprsN.)tE<=bZHN?SD8Uc=Ql++dWeI^K8x|84ep,ix0x.7u_Kv*,%]1&ZoDjji-tiCtDoIrdJ|He%zB%oWU/e+De9UMn}@#jSU*Qr4jm|Ayh$ssP>AN.20Ayk{YF~ex1lnO@gP=ws1^rn^L0MQKT(?xQ2Vq;qw5e4U)6SE0ycu)@%9I8o5X,AO7b@j5{wn8N@4e'RUev,YQy)^Pt>R$4c7Ka:^$)C/KBDOi>v9(n*HrO%cLL;RP=8UyogR") else (W9061608.PackedNumerals.value "6nKyJQe7:u]|yeIZ*QHri{mfOm+*.vhgxC@4dS~3)VCx'+n]9#/#{o|z.IJ~GeNQWmqK0o2^QQ<ON4N{c{1GWbDDlHGbAuKRn#-%T7.KGR3{Lh4*Qp_lV&EMuu9?.}u#31rh&Kx8v|rY;ck:U>:Eqr9kWcHOH0:[#=zj;-X2Pj4OPYip4}52;x*89ggb~n{NXt~K<2LFU)6[n/*Ahw'3is9{>{o@[0'Drro:(RZkP^mHxoSB3q>0GAys,VP#muv8{NyF_n0:>O'wY_}&XD%aXu:5e3&JI~Q)bm5iPf;H2Gzuz_mpLu#?;0tjpgr")) else (if i < 25 then (W9061608.PackedNumerals.value ",9}48.@q&)%PbevKy|_=9~Mi@t&CYjth.|_jer]V_@PAoY~bnxx$Y1Moqn|Zd`_nYT_wbW|OlZpA<mV(k&'hJFc1[p6$Y2C,X)xy;uM@lEnZ9'eub3I5$^vt81hu94q&=?(%~oG)k{|=q6Y.aw^G0k:$BlD$>PcxU=8V5CcT(L}#-i1s,)9VVlscLRoeG*zE%~t[H}xLU(kc=ifZ|g&s<QJMjFDp~j{dIw-F3evs5YDfUc&9`Y@=RZx]Y<&|z@TMg^4afpdADVKu=h[B~YB(.~yIZ{ukdeT6:KZSC-{%F_u_^_i9i1h|9*:PhIO") else (W9061608.PackedNumerals.value "/x=ef*T5)%VjsG,n@Lxy=RkFwTbQ[3VMn:Lo+hM@9wGX{=[(_lR8Zx[i{C{[xPq)<$_{GG}<bd'v7PkkF6L>V/rlE%aSUEU>c3[$`A=qqx,>OR_+lGBABEF~Q~SiiEuf#vE1fPfiU.)0uaN_SzAwqF';I)TB)kTfQGc[FRdVk[k%OE;X3]{2,M.~W_r_&ObO2l;m)X}7NESM_078h?%0a7m~S}7297+DaaB%CvdaHE7L.g$mJ{diZ3diE{zY,+%A|HEU~PtW|,deLUi3z9%u#1#ud2fpA>:JP0i7Rn'tk;5L~.ASj72nQ{s2ts<"))) else (if i < 28 then (if i < 27 then (W9061608.PackedNumerals.value ")TlPrg6EwCjDS3grey/<HWkL4*wu12MB:^d/eypz`ZIlM.+v{LR8tTPQ@DI}~DG*ar)gAEAv/J=g_a7SLu~]q*,]'YK*5XrAq$Ic9SqZ5-bUOu<kgHKE7'DOB{Qwh~z&4Z2sdX(c9w:ZfMmzhJ{|;/mvzI49F2>Rs#,:G]w9jU[9A7}Jch'jY(%DMs=Q)*<m,)aRgOye9n8P[6d98$f1nzDF?4/]LL$-~S9`XKt%[d[(x{a}VUehtx`9?F$TPgcBSZKCn=Wn;`e3I(>}>0wjKBV=K]%jl[E=&Xb_EjAsb9'~6}mM_$tiyW0w@H^") else (W9061608.PackedNumerals.value "/NT+)^[Nb6rd:38m>{I6HvsV8ZLb)fhcI<bU83e-W[{P&S'JIJneaF$+7|m$i@{9klEAsuxhtoEKU.6?K.~9C6ws%c$re:j9`QdyOUu<xdI4QVZ0gdR+_pH2D9T$@Rf&mdwj)Soy%7<{)j`}:N7*?FWs'VkA1@ZtCm9$ZWrJcX;/TPX?I']IhOG)@->,pCBEAlF9]FQ&[(Nl{ZPA^}:{]+>Y'e(@orq|XSK~`2E1{isR3x4nW+p{&#Kl]U}*<Glm(*B)m+nOsN[j$p&<5+X%KKDp~pX>}$aY'iKe3__tBx5BaT6z_vb@7K0{Q`Y")) else (if i < 29 then (W9061608.PackedNumerals.value "68:Afs{*O%EK+BjYS*)T9&oM8eAZy%C(g/&inh`'ew@lgpD@iK3NM(?K_L+eejC2:x-sd4cQ_??[H$j>E-LCz7yxW}zB0[)03kr0^u(3Qs*WJOy7oY#v:8&QAG*uvx'MRiz/pN5WvlR<M@?jHbu/7>67cZVoo'?pPu9wx_$T{)3kNR^Zoc,y8n_LzQ}Mp%7nC=.Nt<WmX-0^+Lbmx_z&3h./SnW:dpTA5^f#x#qti:JzdD&k/?w[&+^J#5|R=K03bvDPJw{@%W.jPp]:PXL)b}G6bY+_2BgwI(PE2LOW,~LnY@/:9m6-{]}U$eB") else (W9061608.PackedNumerals.value "3=3rml'BN**AnIeeh*8t6jM=y*Pg?RFWRKpYsIA#S`t9qFqJyx=>`u4.97U/VhY{R9LG,Il|23m##irw,-RD6tHo9//#|IP1UtIMOIcW]:?Rvi`bQN(Qj}H@^CDh/<mpEx4+m%nAvt16(ZcV~K-H8)2qJW?aO=T^iY0vi0#@z:+Tt7m)5U<-&9n[g09%Js`*/'?i6O?Z):/+@o7=Jj3Wi={lb_2{)DK2Ep/76@k;:JO`a0M0AsIh^Pcv}kC_ZMa4eir/YI.m=R3::U}9-eM]y4bbsr30bq;Ms3|kABW:B${{8=Sg#/mSZsIqra?"))))
private def t7 (i : Nat) : Nat := if i < 22 then t8 i else t9 i
private def t3 (i : Nat) : Nat := if i < 15 then t4 i else t7 i
private def t12 (i : Nat) : Nat := (if i < 33 then (if i < 31 then (W9061608.PackedNumerals.value "1]b0$/q[oPrEf=MWq$0HE_a.9w|?<*hNJ}QqQBo]H)q6Y_[wE&]ztaGR|po;df'?,Edpp[Dt~>J(AsUbXCV{@H2$H/MUv;Wy'ni8.@EC58LJV1T<]P7w`JH9s7A-V}r-j7*p<+][QK$cf#NS(eNl6_F|a=g{JE{o-)k-bDMr`Y%D4<Yk4r8~,WzSvjnm<P[~9DS{k^7p-+PZiCPQK)XNXqk8h-_vT|q*/7{rJfIP;GgMle><hAWo.c?N@rCK/zqiDLMCQD/_xI64'I&j|xk[7%,kG.G7]&buF{#I'mhqhxy8_h?=HmXZNSYs%J_") else (if i < 32 then (W9061608.PackedNumerals.value "4X'qjVB+isL3XOR&#{CHD|,@[E=ZqI&=eK;=92_QZ]vbJb10[oWi+qte4i,TkDFyI]jWxU~(#pN;d{L_)#IOM9uB,6NmCS1<bbdL'5D^xrYKCUYvfN*4A>PC[0tA%_.R+/$Q>QC[1:~GSo>l{4qOXhWK,K2qgh>Eej/H*vySUJ]A:FX)jx1X5FDkwn_LcU-xxi~|nhqFkfFbRPHM,mkZ@)3E(SCwp.t*go^:_i$AIlt]YQg,=ES5(Eem/#/8:{vHs)d.=CAK$Sg7#Z.'lvl;n1og)1pNbx[ftXx7''h%D,^Qx#dn8BU1Eq2]0{(") else (W9061608.PackedNumerals.value "0-ziXnG>EAs+agJ[|lIB1T>{lNqq{Z]A,+]WTXHf-Xi{=P*v>94+3kObx^.236$0^RdBRk]N&]|JN3N4VA=Hly4WkO]~#S-'Q^FeG1B<#rlYQvi5*6;U:b,#BMl?`j{{nWu?KdEh>O9@~B3_->36${9Kp;U{qK{]?4$2i9]NiQ`+*BotL78{5-<$MZ;(5dJ]`X4%uFC9y;[5L0)reQiY[R,~g.ghQPx$}yE@}ke~QZ@#vJW>{J&Q4R&e'%wr7H7R4?UUuWy#K$;ncV{=WY2x+(g|{-'g0Q9k>mqiXL`Q(BRI4q~V}'M'8<mujmK"))) else (if i < 35 then (if i < 34 then (W9061608.PackedNumerals.value "*z^|P,a09mS#wFobh=8Lx<)?|3{&jgF}8gVqJ;M&SYXtUo0fd#.s}/bz<=6N^Fhfi^eqNoqNTk9RI,1aqV|*MYSAnWX=k_v?vRSGhvCkWrIL+tI&jv>2MGI0SuDr=_uXk+Ubh`Plp14wY<+b^nV65#mkjwU0[O,Sw:Gs53:`x[7{Ge`seCbW=r?,<&-W8w]5#jw^@{n'o6t4&R+kITzj4hW]b|&b6Ihj=S0QdB}^<KE7Y9pn~[FVd~3TQrV]gzd+k'Qbbu%I`R3Eju`?v#q+Zy^k7t>M1a_JgWKBiZ>R%qv<3<?-'wBywL^>c4~") else (W9061608.PackedNumerals.value "(0nf4L]q61O_=/G/?^jmF~4CXO4B)|bS_E]uo?<9vF?.gYL-E?s>Q2Y1B.gn5}/J[A>XAkXZ'G[X0$dsmUbtsFKfhT>n?61tH{KxNAk4|UZ4z^5OQ%Y7Qt<F#7=uZ]Kg'}wf3*lYZSV-_*,LpxEsBE8|Q{6h/p'1iSpQ.lwx(FE6XJ.Dh7ZciCTS.6jtOWcm$ib<qz_vElW.Z_=ttTdo%5QOd_8^$Iq%idl2+7'WHm|y^49~}iJ#;:3ZAhKRYX|0;,,mYS/v~9TK'I>UQ-nsf{G&;p0<6,nx,HjPuL0%Oc%;i[wcXUfBUs_,sq")) else (if i < 36 then (W9061608.PackedNumerals.value ",%7IdLSW3hWzVV9#P($?p$1>E`e9_huP&0VeUl:/0]w14X:'pony0Y/O#LKrRQqrI;J.m-6b^a:J|:Tl${8B'2J'Sn&&{,x;1F^p:aG3]/&C$BEeZ8G.G?])krg^GvhNIYz?|[(}l`_74^zQ|?F75Sf3o;WdU%MRl__q?4|bugn?U'%lJP*5ud(Y2g5:aG+IR+:*8(3?RZP`WaIHgsGT5%M%N{8apfyNLz<=ng.<Q}|vL(Kef'+_`a+VZQuDF49|mmB`'&]y%4rUHKBi^~]W_b9ch'E$59ATubcd.um/OJf;Ec~5E;]#8/i$2'S") else (W9061608.PackedNumerals.value "8%u:(e<Z4'D6J{jlLE6rJ1uhsF8UD`tTk3,p%*mI/-g&}%WtH8vnW@sbC+,qOq(BFG#7}k~tXzjppQ.}?~wir`=@eEQWkw[yB)eMc;w=k2$ZQ:-yL8VU}-)Zf=Xg/IR[sjZ[4pAe3t~Dr#B_/T0VFN:q6Qt2QgGw(XgV11b%Tt|vkXw::ca7G,VEJ<0dyxnscp[gLz%D=UEF;QoeEQ-.-c$'rP*VN5_?kJ.;sIFP{EOTWY@-E9i~iCgtmx%mx<>zVIpwHtp6GeYj;RwFZ`*DKY?|X@<#,z&5oreNgxKW]84)aFR9*uZdI-cU1//"))))
private def t13 (i : Nat) : Nat := (if i < 41 then (if i < 39 then (if i < 38 then (W9061608.PackedNumerals.value "$w#;f@y}xE7MfnYd7o{$Xbwe7|'j,GGkh{|G]{u[Ajl(Z$+;Z~D,sGdCUktjCW.O,^7ys&6R{$gu>aJR#Qqu-v9>:YMQ)oi~3c1Cm<+^#/ZDVR_vf`k>Z9iIn1r,fAMCn4(-fezjD7?MRgGA{0^iH<8b58sVGZ'i'uT{zhpSc{*3Dw*EnJ4>^dJ{KDya1;GzY1ky|y?NwmtA:0=knNadWS~;$gkz?@OH7_^Z<=/X~zzP=S?o2Bo<bK&gXjtl<}%7J'Iz%YRe/I'@w<p@Hh=Az,QN-tgM)6#X3`quNV|J|-Xtmyu+O5M0bWF@ct'") else (W9061608.PackedNumerals.value "(/`4-WIo8/3W=#4#2sSDxQA#U}-?^jAhv6EHUW-ZaO5k5aySCDlKg?2k1[+.(2m:#)ySA(.yqua:OS7bxuc%aq+.'v9V,_)8-|S/]]|AAjCx<b-2Z4vOT_|.,PHS[Y7_fr$?MT]ok@@^XaavB*5C:S`t9bzyD9=Pt;9k6@lnlU%B$YKMg8gAlK/0,wcpbHMoTw~+VLG-lX}/J%}mP5-hYQC?j<A&9X5iY<>^53d6|g9jn(w_{]#G(|~zV/Q6{U,vBAZTiS-@C/>@p&-tn[$la8,)?^]Z_p[ZsASIdf32Ke5=Cx5)9<IPh3v~^$}")) else (if i < 40 then (W9061608.PackedNumerals.value "((ilf;QEoQK(b]z71hG<82*aO14r8e%N9q#3uTSTH6K%W@CJNQ1I~+Zubm?Q^BIGFpe2-QXjKg3|@dU?4_d_8jPU.(kPB9ZyFYlL>rA+.ey|*)6<,vki[qM?fM2`9=ecovSZ*q1Fz&l0Eop01r3TUc551@I7h#cf`JtdL)hOrgs*rnLy|y<N)C?]oHLjKKfVdnj$7'|/=r:Pl3)l*ia0F~<g,78V#4hb,8%TI(PRQ-)3MphwQ*xCGF~dme'KIXxvn*cI15aq<{tAjhzl+Qsv]Y'Ai/wDo>Qs+2tg]V<l$-x2I_Lu/{~;F:kVuj0") else (W9061608.PackedNumerals.value "-`?uk[Ot(LN>Z4RUvxlJA&XinN1rQ8AKhti{u[q4Qu$Q;hd:&~uwfw7J[Q>$O(O]FWRMa:VBI5zoO=(A)'7Zn;Y?$DwXo>0uIKetY@CU/SM$,_0~0WIwvU4,FxK79m:G%JRnH6E0X>7b1IIa}IH?@t=]}0;>%xNP[Lt0w}>~MNG<gD9ne'6t)=t?=e%p?Bnsl8|(6iVNVEY/7v<(RO?/bz:YK9Iomq)27?qYZA$hO3]D)(}+YTOX1Ni*4Xpf3Z,y{[SxckG=L}E&3V#JUO}>58uU;j1E34~':|v|QDOwO8/@%~&'&'}'ZBHU-lg"))) else (if i < 43 then (if i < 42 then (W9061608.PackedNumerals.value "1.v7NdwUk=+~MN-siB+2YTCZMYOL?KyinI<b@[E)hYvD{]$?7@J7DR;vZ2`tx{Ks}p{ull|,?veO-^0Xg{2]#ak1@tB;)Xyh/~BG/k]U+pE=GYFEknkZ{k:)KeJ)JE1h}f,U%++0O,&+~g1{sbugrT`w1U]^G|`^j-F}4cP]VsB*a@HT/~=(`on?2`{(3:A9^,g4'SIQ>LF'?ElISsP4=;oCUZQx+sFMP(W7x--jTIPp11;'VeTU:Yc#D&N0=WUOa>0V@'#X}|S@bX)Awz-pR94vA6g;)JzC}bDxF}cQ6^]sc%1R^Kb-S/34cZa") else (W9061608.PackedNumerals.value "']Ukz`??d}/zei@}b|41POU/0q[0T&V1_g=xjWs0Z_`-g0,(B.5w1V%5p+k8kCqKf'p2Kquc}TOwm3w22`cM,7M>9Xw49%&4&gi1zQ{K}-;#WfLdd/4S>Q-{Lw>>2|g^q$:1>rs7Z3G~BZ~9#gNztB57`E<7a^k3HD(L}1HqU*z3%YKE`j)?l(VEu}n`UX)t}f%LkC#f+`~h.43)X)&'mm,U[#_n`G^oc0mO@.&wL:z<>~{uE>ide4{njPbfYlZ1,ZySZ<e|#Yxfz,`AjxDZ&%e+{_sLcOYFhB]XF#M*c>pFm5sNnB:}vPkPGwB")) else (if i < 44 then (W9061608.PackedNumerals.value ")9(xB*@E-.T_e|`.$Af]{JBjZkDR|hz_46(;wz@+#P,JlYVs)yt<ko's^:5q0owE_xHZ>,#zUe/{L]W9J1*A4g<G@z(iP??]-TJJ687[&P%8SK2<gDw*p9HPJ]b3](^dQWYi:43O.]c0;zJKRm)0S_R)CU=-(GJX]y'Twx82Q*nOH07mu+LT('Ys|haL@yi<(}^')Z{:n+|?^8}AbYReH4VV1m&:ACaZC9g^{G:;3jKoY<c:8,[}PKRUUrN0Jz}CeAb}lqA1l97GW9v09jLqG^fz2=jmIvRAw3;~tytBxH*_3I83n#kq{';vRZt") else (W9061608.PackedNumerals.value "2OW1rE%+CWMJb4MfP7UYEJ>BD`4G8cW*4CKH6+m4M>o_^Tjm<RBX)&IqPJW</^8}Fc%Dxua=rOz/Y'R[CTC*d;?z>w$jD7GZ;j966(Mfy~oR8J8$;0vkpx?`%jUaH&Ie59ZW>fG+c[pXE|'eOSe+Vd}oW:sAIRRf>.EKo{c>MCw{]'kaq2@}hpC2:3IR>(<v6jns`Y+iX}Rg|Wum/R(*Md8m)Jaol<Z%wQ7uCP?2GrYFO8Y^TW48(T.Y7lbn0*k#%qQ'a&qv6pAE|F/#QCWoN`to=dp6Dh)mkvyz('(`dmkFbjq6FcyP)zR.Bzk"))))
private def t11 (i : Nat) : Nat := if i < 37 then t12 i else t13 i
private def t15 (i : Nat) : Nat := (if i < 48 then (if i < 46 then (W9061608.PackedNumerals.value "6mq2v`>FaBvdr$sfFE2mA%)w:gIrf<H'FTc`V[?(G+Pnp%n2ZsySk0n=aQxnG2kws'vPp.Kcy;+_JEJ*|v.OGh6EE]1ehod(@QBcUK{XXRD7?eKdbg[~ybfs[xs&v56IAFoRNNQ9&MZ/9J+`GjoR@1ZDqnugH[6ggO2{HO+#sPN%>uw{mn9D.6?vN:4ggp/VWY'mRrF8*(o19WR]kpnrg/.PTlbUCM?gg%LO,cuu+}C'g*sO{+xJ57rY{5<xQ1AcIe'Nk=4%ZE2p%ImPkM.$#Dx|J0twNOE`j_%Q4f<8^Et>qd,@2Y-l#Dk*S{[") else (if i < 47 then (W9061608.PackedNumerals.value "'RSW(F$#E=1Az]W`@Bh=3h'Ur?tD?F$`NZ-S=iIFuGa3fFntUFoS`O?<5;$N-kw?6v6[T/~OoB1WYkb=)5-.zr.avC>GTDSx]pgFf<|jE_QpAHJiU>6f~8&$HYGU0pW)Iwb/]Km1>Ty[gI`$ZgeBw%wSef-78j/S~hyT5vuy)2J-pao%/&x|hzQO.R&S_K`zE@aVuFUHQ(Bd0veL0aU0j2G>Q1NgM:l{1Np'Hd_Lm_*'J:pjMEid}4RGa8[&=r:wR+U7K9HE7kpv,[#,Mu`~|JcfJQ_taOO>L*M^#J0`FNx-^0wH(PAAnE3a&G,") else (W9061608.PackedNumerals.value ")O@4CF9o.I}3'PT:wGTId1:oeM6qprk>*r~%%WW1@w@U2yDq@h>SjqBh+X[o?yZ<^@S3Kq5nv#M#Rs8wX,utTA`}cJj48oaVtZ>Tl<CQ%Jz^v,glZU-tt<~)[}oFkLH~eI~PNf1scO;i$6WJ],JV*[6}{&T:2H=n|FQBQ^r+D`5)kuZp>hQlqnfe_T'3g?lMhJ8HY0v#b;C:.u-qSS-cJ0yS<zD`0,tmAN(['G*h*RF8)=yfE/GYGZ#=*`'OsBaPjM*8/eCi&dwUM%;k@OYP1*]EM(Xu~e1tF{VkqBm&F;6*A*Ht]_GlJd[F6Mm"))) else (if i < 50 then (if i < 49 then (W9061608.PackedNumerals.value "&*n8@q(F0e$N:]e)zX}/,D|9`272@~p~A;EkYeJP2)|0Sz0zNNvrfyMFh_ewOXlTGTk:>3RpAFW;l:ZTjR0;;L=87Zw-3/UIV}(xQ:#UjtQP.$Ay5dKoUgF@Dw{j?=GfMk%^+w@UsKj*P5Rtd0%[*I%kIFgKihLnSa~znsN:R^2g(GvAVu{$gwtXQ}V<$;-<P{jy?x_nEk]'7Cl7iZdjaxna,2j6UOu5{Q6hqIm2eFrHgDiC?T?4=(g:FC=mcG8B;D'ld?XJy8y1vq::[Jb07Tt//z;)#`T/y)aD(zP}?I8I(=)5h5*@i0$'vS~") else (W9061608.PackedNumerals.value "+}XHoJh9B1-JksI3WxjC5jPFfIm&v9C<CwD6=#}pF7)fZq^Lr}7k6J-:Y7)C]}eq62m4qJi^{>BBHRUczu)+]_u&^q6r@z-9DSjX<(uW{z|+w:s+%6_,h|@pAcqP&+1J4VvO6CN{wCr',ga9K3`JcV*7}*lZE-UmU7x(RVzd5Oa@;,,/HV1^56c|C2*+Y><CDWC76]6Sl*Mm-fqGv*iPV%6tP`AV-+)ylNQoc5}G'3%FZuKkHIL5Uc1:qw'g4Xp}#|xe0NxEcz(>o9R6?QA8|=$,atVe*T0NK*^<+<W=np<L_2SdRI0T3KULWuQ")) else (if i < 51 then (W9061608.PackedNumerals.value ".W;5g`VpUN[=wr?.fczDdn'7h#+r>|/5+On0Tr]Tat@6k%W@0/m=FFJu/e'.%j/FMgGcRYYhK+ZrL/`wmJYE'j-@l/)Hl]V^XuZcoK/]LY`:MK]m.G_]oO}FQD}$awsQZBP<exzCF>3U'1Sl[VhnzDBoK7V[0wgZdZ52y7/g}vUtD|7@M1Kjo(4X;9[A@7z-=|Drdi}p8U7Dk>2<J|R?0]lsr,kQMy=$B%MJE=AkI4|C3.sd[Pujux%ubgAzvda.Nn~Mxkgc|>R@bXX87/Ux/$1yl:,5hBdp8c0d50T/QGSV`u06_z1_^D'j'nw") else (W9061608.PackedNumerals.value "pN#Tb.EcdZ6z}_olTf)}X9j{r:Iw}cV~mq~75uzWY>/]V{VrdjDAjOulvDI19Z)tpML8Z88P_9+@FiKKMshR'/6t$aN$a#$pXo5-?'m=syjtd;1J$zM/D65{w.k'Ky2p/M4uq*Bg4IJZ]nvSqV(kW:4No0$#yj&XGVRxQZ(sQ/gNNd9&[<V?FFD.&#_a5#prwo3Ummx-WRXFKuEUSGs=]^ajsLZn'+?(Mi|o?hbe$4[Q*^sVc%rzCFN.WdP42$DGZJJN@e5S#Pr4f>&O+C@F8?`.pQY#MfU%0#`m2=x*&>gwc$c{VH*eC,.Qkq"))))
private def t16 (i : Nat) : Nat := (if i < 56 then (if i < 54 then (if i < 53 then (W9061608.PackedNumerals.value "+;9K&h^q]Zwr`*8GFzc+]ma?sRP)1;mi<9QMn]cXTA2~N,jRBn<*`LAlJhpY:B~C(_EXy6}}:=et%MRKngbgdKdu&Vw9pqS4pt.*Xs.x4##ickBx{5l2L|ts|Ky{a}Z=c?/5wyt'80`A<{4vg^pMOF'S,^=Bc=cgP,AC0cZ|wQowol,7POY1drFvxFGc=7SKa>ItT(<qgcs=GF'k?gC='C.l_:UZKrtxbl10'5sI$7A=_*s,Xe@4*SRyxfA7a$6@O^}^@oU0:Fp=c#y0ex2k?@(_R`7Fc*8ZQW8g3iQ(S3MJ-HH|l{Ktr1-+937") else (W9061608.PackedNumerals.value "31<Tvn6wvTWELQ*0<ie8L.w,oM/j?6Eq^,)trMQ{tFi9-/q}@rezxRYB>ITyt|_wz_M4._*bGl8f^/sOT't7*zz74Aos=>'aEL{BB8|@{g8>h+_bx>ig4wkntj,W87QDf8C2V_@/J6q|_X<zUsEXKl3yqo*y#_Nro3^N9U}3x+fb>V/PCO$2a.1)a^ItN'*B/8nO*W|>(zw}{si2HWe+DG0+JurYcYr<Dds#Zf.@YaEsiTNO%pN#zr^obX(.L3#m^I&9V=lI/~qS{Ic{Tg,77'pZ7<}c>z):k|4'PL9'iwW0`$jOJl(Jo`<aB4@")) else (if i < 55 then (W9061608.PackedNumerals.value "'t'Ch)pd8bY{{;EinePez3,:CILz&j7VGRbA=jXIEJxc<F6?^^G[jI4u?u[P3V7_]+n^;ei=wc?pf&F><xz/KfRDCXA'9`_rFKrEtH|iSYC/U.'YJSbOax6#3?gvHM%gQ/V@]w{<'*7A+~Gd@0~~x7q7-I-Hv6X[5R:khYSB)|H%-tX,98Z+%G<Kf(tT6arv:O0r,~/-Z@a>R'T@7eh9#Ae[+5a-L)1W0ZG>5>d77nk4YO:[2B#]D,&WEz865w|c[&E3sn{pG?&,b(E-zD[5>x%gojq`;L__)O'=_upW}q+_He9Y?:fLgdHHdXq") else (W9061608.PackedNumerals.value "&p<8nT_S?:u`7=ugukr=hVM[A})tR=vQg-y]A@:Q#-/7XX~4atmZgS[ghdf*gA4~ZF`C0oqc5@1O?%q-;`Fm4K3~03mMm'bf<S/:/%2H4xLi8+6(P1*w2K`Bw;0#vS'o|v`SRd'csT+y-2H/lcZ.C%Q,bQz*}Y`sq1cV4lH&r2Jca^z,~2(/Fx#WJWA4u_@)cn<Xve$=vnu-f#qifl=K:k:r0,ZLLxH:~=uy)LXMiu(W>wA'@R|{zy?C_%K>6SE^S6-k@UP:#NNb;AgWGxs^c%_:4m75,0>F@,tMeo,&_ubzY'&FihGC1e~k(2E"))) else (if i < 58 then (if i < 57 then (W9061608.PackedNumerals.value ")QD|Do{V]HH+jBX_ze%akcmlv=0#)Vh.TJ,Y]a:@>PDC+|y7QZNZ5.8#oAvd'7IA[*%,AC?R1I`ym_QG?#xYuBlR9ht$`.iiB{m38[1#p;679o4UuN6d@4(WRQXy8A32QB4T<.OPna4#*p6TyHR%&(9M%Nri%Vsn]-idbNpzD]G@-#DxXJR.$+PdZ}WjLu#xcG?dKN;fTAn'muaxUi/LBN#osQ6>NAD,{lL_5=C^%BTxFVDg*Kx6;kx`=lTD.<]xi1q3jY[tMut^'|'^um.P>ox%I.iVDJ,k;J4)I+E1s/x&(_cb5<bw[X^%3h_") else (W9061608.PackedNumerals.value "9lRo/|38'2;=up3vv]nlXid1v+2;OErk>5%=uA0`CjF5/t>DB/Hk**Hx-ylfRm[6;/UaP(:}%zF.|QY'32pQ,*k^*m5aV'+d&Q2Ck,,c#TVN#39qW$6u1V^Ku]T+NJ}Y/KR>]MVwIs/|=tdkHa7S1c-z8S0@Hn5,p+-^[WDM~+a3E>57xFZ-.kI6ANZO]h&~{_$=c9(r/}3l[6#BE2P2V.51?S%PNF%qAg,T4,asm.V~qO2Ju4(ei~T_z7o;@,Dc@mMdiby-Lmb?{cTK;hVG3,:<cUixSkbcXU,7R;w+kpSSH0;Mm((n@VN~MuU")) else (if i < 59 then (W9061608.PackedNumerals.value "&RHR@ySvWbk[#>}^_EC>:nW/-Tp91]k<S_[?SkI=iL9hxChN0wLb)PqF]/J~<*)TO8H[jXA0?68TlHctP?{]HR=-eV@%(@`Nfl`-p8_TPp:hY8TQ64IKU^e<rFDT$zKvv@ULKNVs@`-LL/CF#fhvV?zbfl'inv>6>g.yTnDMYA#IzyBIAs='MOkX[<O]f#Aeh*l^M/(8z1mi9bcG69#3(0;2oSB.E~+5FSOpiWZk@1KOf}6a;J/r3$`9}=9dFcGnb2gb`XqH4a+D2Rb~9+Ktf4gT^=n%>Wa]/.{c6$<fNm?aol&j_ch`fv*5yEy") else (W9061608.PackedNumerals.value ".g}f2]eiMdWqr<V]$<BD@$F(xm#i@mgnsTLW#V/z(=VHZMl/u8{X`|aqHDs{z{fV=&s(H;P8G>]Be@JUMQZ2{g%$?v?hc&~zZ;abTs'jXH1_z=ikNTi_9CK>'^U*HE'W%7eJsd`u[xc$^GuMljA+~f,=s>1sm(P3S7*(4||#uy3Sah@lCdWXQ'=cdV>prIargOn,l'{lV<QL,xKZOqP;@7oab*_2V*j&rIs@oui6U{u~'6^X,C`s>yikGj,,F.+gJkA:2.}3D.sBVEj9r,qm@B`k1P,Vd=XH_5x|9wsi7lwacR%):~B.$?o(5SQ"))))
private def t14 (i : Nat) : Nat := if i < 52 then t15 i else t16 i
private def t10 (i : Nat) : Nat := if i < 45 then t11 i else t14 i
private def t2 (i : Nat) : Nat := if i < 30 then t3 i else t10 i
private def t20 (i : Nat) : Nat := (if i < 63 then (if i < 61 then (W9061608.PackedNumerals.value "+~p8D^#.:X)vCEvFA$@k:=:xfhba]E`HK(gMnXPbs/~=Tru9,TYDs?b_8N9Q[+EWr:(N_BNp*vp9M|]atAPHO4ypDr{NVh7Yw077='I*8gcXYb{ofJm*oQ~90|wPlVj@}S1xGC/@:=YZAw3BsO47^e{bq2^VbWGyCc#C+7Vw@c,l*t=HY)W|^@<'@dx@_w?Ma~eOuK'`uPZ-4UH{o#(*WhTrS~P)=abF:]~0/|HRQc$0hj'G]:#`TY1QF~F'5=gbHm{36Fd:phM|9TM|%CH*XC+9UO>(-iJc4q*vW;q$lk0UEJ(WFR[knC5red9") else (if i < 62 then (W9061608.PackedNumerals.value "0krycebQeTvG)0)xjI:9N{[d#MD+?V)h/g:}Q|7,lUw&oGOqw-Ddb8Ao[^=ghEH&_bf2Hxa~(K4}6GZ.1+Q>V.*L~kn`cD3V42j)uDi9(Q:B$6WP#r%glJ$'xVk7eYK~I6Rg>PH:E*@k*8i&rJTTo/3@Edmhly8OTK8-Q2^6bE'I_A'POLoQej6^0^(5I?^b{l7VJWFy>,G-A#~kz#0zshYf*>:Fw^04*s*}*BKT;v#l/EYZ7<5[~q@OBA*{6~@1a}5#%m/p#|BZ(:5@2W.Tf_Fw}jphb?n<BDg@OMC8JWKj&s`/zj8Iaz{k92") else (W9061608.PackedNumerals.value "*d?v%$}n;}$2Re6P@xMa?cz:7A<hj1CGm5OPcreHx|XA@R(f4P~H*<CvVtC_wk^b'`|?aVQ7b(,XD%J;#P@zsNxr'Q4`w)J2-Z`y|AM^4P$;o*IBjP)GoZctKdrw@5;&L|GCj0kUXk+R'0|r*fF(VAC{0%_>M[MY:bGWCqR-{V6Xt&=[pB@f?z~UWue:3]<X,yHk3&fU@+e3M$B./O2++:UjpG_WOoCH)%iNziYfGre@ABxYA0y`Rs4$-4AAe0LJ#(b8/e?(|)tq[;P.|6vZ(04f_0bG1`6D=JVgf<2Wwm+l.`iH#46)]8<yGub"))) else (if i < 65 then (if i < 64 then (W9061608.PackedNumerals.value "/kvG6OC6dhB~p<.KQ`^iWd{'1Lwek.KOsV4=,LX&j5fdb*S-<-G(eUHy;^>9i#Rw*RMeHEwQ4xI*=y4Vx&H[[Q+t}}wnk^qsDd|6'1y=4)beef3s/<5Fd&-*pv~b$0?q+7l1'xy]bA{V0IeF`-nh9EY[K6[q#Cn|*_tmE&}/m{[dIADl_jI`~25tyU[e=93no?'~0ch|>rU?+R$t,Bs5X<(h+(2h,S2fZMe-KAfk3<:NJ?;*E9SA0,TTFspqO_+fw[d.`=Ro$=`Y]H,E5V{<P*}^(D{ncn<?ixmUOSJk/GeIY>^WHE%E}Hnq~Yb") else (W9061608.PackedNumerals.value "-Rj@#c/jac0S6a4|WRCwSs`JGaI&9aMmH#XR?nCw+v#1]l)Vj2iMSS6)0A/nva`==~wB9(e_bk$3pYi.*sN>A9@k[Mi6#ADcWDRvw{,t9tXEu?kN%Cjoa7|+'u`44cO8s]|u,WwLkZ#%&`A.5q0H5QY9}0mxMmDCG5KpnCv/oVMze:?5I+BkKvU+HPV~/zc'{g`]x8n3|*57#dSOTecIGw<s|f*PR~3cOr|mRif2T-SGchXSctkd}Ha7L#k]sg+?6V)[@O3T+?bZ~wJhQE+cLA|^XK;1xD`oq$D%xItnWPIBA86mVuGH/h<fiiS")) else (if i < 66 then (W9061608.PackedNumerals.value "'d;TQF4.|c1v3J^H1jQP|h{Zi<$;'QarI9lP3=iWeX.limi44s'x.^ci%pt4g)X|uO?5,TwSW<*Jty{q>wba/KTn'60(:)X;A%ESsSB3qO|=j]8v:-DDLjL.O:eMJA>k7LW,K4meH@;p,M[[xNMtjMBWJ`C[+Dy*l>kugxb-+T%|i*j9H:M0TBm#y-jgTdy=ilbyYxBc}o'qW{E?@<Y)^aC<TX{dIoyb@;+0(j7Ax#$wP_&Ll8fxKHu`#16p7k8-REUf.uX5i=]{Pa^47$Nj4byI`xj5Vn*axXd[F>$VlccRBDP8XFq&bbr5tE") else (W9061608.PackedNumerals.value ".{D#lO$6=;*.Fzr1.7fRqs;Upm1ZWr@;mP25tE'vl<qg2o9M#7BrdheCYrX#J$kdb+Wh0dKuWg*>#H^CX]7XJSp~pEKqS$L?VxWbrD'jQ~<v)s9SIdn}K+5?xs_>3jFXB>|'g-]{l4CGk0&=$P}^wQ%#7E;{Fg;did8Nq|_b_ejhJ'i;TUk3ve2kEXHc;MHb`I#HR4>N@SrJ@s(1R,f]>U5+1p0.dL'j{AAZNG?uk:sOO42hWAJkjvx0DJzrV7D-(#yBRVm^YmA&]xBi`xiu)HJw&S}1r(A'~,#(vVn=dMqDvgccFuRO0<OyzB^"))))
private def t21 (i : Nat) : Nat := (if i < 71 then (if i < 69 then (if i < 68 then (W9061608.PackedNumerals.value "11U5(r/J5Ayk[]mEkeW?)DJ;yBL]9#zl3qC`~BW0gum$~G0EcL{igjtnSUp?2gv#dY-)3;]ppg)_pW~XvDsJR,{'/{TdrFb3ITg3+ZuHzJTXs^#Nf00m^/EWxhZU5aq0IV_0arrS@]t<RC#<XGLkt+x.t~VHr2`c;7/_3XXCcJu=*lmYJK~p&{En]03ATq?-(E%9,KA;7<&;g6zr69jzAmm7i:oerRF+_}(x_|cC9$bRGFg-a'3`m2{97PLK+Ne2q>6}fM|yisg(XuK<Y4Et[4,,dku2{s(C</M9Iw;M[D<3FY2qeZfW;PBO~>M") else (W9061608.PackedNumerals.value "2AR;yrNZ|WMB4`e:v}%3z`M/8)X%x?x%xx5;k_Q$e}M(l9y^AR<q(-eufIFqmtzxo`H%YIsgb6i4_jdYpCR)4O#JoBTE=@P3dJNcy'rl`GPMvZA/8Xf**@DZJM@Y0As$Q('~tlmjn}zKNj2=ulS,5R=aNN1}?Od#KBQ|;LpQ,JrwxcEZ>{JFKFY(9.>]_~wu=]n$.b`kF-R^-2OH4U?D~HCZkR2X`Ex>zGA0;%?t]-j3'Oc:pU`;9)`d-J,xUzNus+i1@u^XW?RIEa(_h$>bq2QK19CDKe?*.,wh7lW,;T+ctY3()@jbYk=xReL")) else (if i < 70 then (W9061608.PackedNumerals.value ");Yv/@fG2L9=})vuySQ8X;FplO3$n`@h.PH`&@mPS[*cg8<z(Nii[W|,&bM`?bo=Bj4Ftry:,4._XX14I4$x3SaQ-]>5S}.thwGSGatArg0E08~1-7t%F|<[O[[m3nh<z33I<1<zP(xJ53Y)NQ1.yWZQ_L?e&Zy?VP'Ul[&oggpToP^VStow7'eg@kTC1F7y$itl+K)YB_%D^1nymzH*YG][h,BwvP=@N_cY2uMuv`zXuv$BGjUIDPelB]#yH2('g}DLGkz;),B{sV9NS}d+fIXmmO<Lo%odLeI(^0N>m,D$UHy-4zHBe~;v?ll") else (W9061608.PackedNumerals.value "$S:i^Tp):U[C~CL'dK]kme+_7T,QMlV_nh{Tx]B%m&XH[dU)%HH6=cT^7_?=Gira6O,^a+.<D5X&CQ:@#&Ue]e(o>GegST9bHfuz0AM5y)s;.8P&_S.*-Uv3DA2Z]AI5ZE*_A+A*l.i7f>m)m|b8M~b<r+;(rWBh:P^G$xyZB?|jBi9D&GYg%KCUx|v:,0Ti*d+h][uZedN0<]3p;P^_L2e;#xV[NY%ZT2f5{Koi6Epn*@'v2BQ,Q<V(%8Gi][rb1EF5^15.b{?j'[r^nQmQK&kc_jqR:mxQs*rDj.4`IfUlNi@=uJD<7>3D4<|"))) else (if i < 73 then (if i < 72 then (W9061608.PackedNumerals.value "0i{bz1:mQ'pnRDE/0F81j/aZ9/5=*ZXqyU0aq-H$IlvcUuQ8ukHB+qvu<tpo<2#o$6sLPr|$$bf#6t>Ksi<`_B/LYdT$fG;R|zwb=}.3:8hiF4H=<s^=vjZ?OZ.QEriN2'dD{Re5(,l*F+6Np^thj8vlbfq7exmjOacVc'9oo1}WfCfnP<Azj?}_nH-9fF`bhLN%2U1-JvlKgNqu-(g+.v7R))j`9B->}-UtR|yqT~EJS3ty?P<ycXlC0rS.g7s3Bv7`'D:}Dj+($3F/ARhZgGh/g?PQyJp}(Vd?>w`[34?o@Sk/rjds&n__2#N") else (W9061608.PackedNumerals.value ",f%=({3+q3&DL7d:3q;egyN}|R*`l+~T?S+0qBu$*hqD}&y.Z:_:D'Dx2n|8?k6-m&G0PL^QUGA]UD9Z,=#J#(z-WP90vPd5quSsQOs2.2GDZbc#.U-65j`N%K-=F:mCy}qDKikCxodAui.uV:E}HXbykt=3|DuksinaO?J';'5J9A4]ul9$8:A99U@2wFpZcF,~12#u8-^t(5,zgHnOQKeQIQjZsy2Rv(PN20mAGc^K0*e&JGexvkG*db[*UCfi+kb<;aa[]6^*Vo(^{PTpMs>,#+Q1O+y9%/+B2IDi',[7-bZiE`M#Waa./[)")) else (if i < 74 then (W9061608.PackedNumerals.value "$|t`bt`zOV[4QI#jK=r9UtTElt3GZG;Z0hhN#J7(~v>4Xif3e'4#?u:m=9D^cU`>Q~8koDO((<jYpi1$:Al*}mJS]d]V@#B?aM),FZ$FY|~Q)+f9QJ[X;`/.hI$-~v`cEI<a;W-dvwN^f4%*g~jQH6}viFzohnK`Q(I(s0}v3q/cO@}1@}TG%WXwp/`?Q8M+?$q'csE@(=-&D]o.>VSS43qA6%$TD>bPDnk1>aG#xL^~?8Y}Z*@'8p9jEgcT(dZMnL/xG@smkp3P}vbgpA*-I[/Y'-n?BN;$8Dk1lDi'Isb#ef6NuR6Q<+C.S/s") else (W9061608.PackedNumerals.value "&j`>vbo~'-WjXK%#EF}XX~*tB2'R&EuSG>p(k%bd@X8nUQJ8m;@MwNR@_n[{x]kxH4|p)c:bvB0(w%c:~eb&?;:^a)0QTZ.tPf<n5u^P.VUptQxmpai[d^'PRqq|q7+,{'hmEDI*Gy9XwDlbvIUXu.z{}@OiWliw6c'bYwI4c:m>NO-*y1i?3+0?1W=;BS[c]oDt>G<#EO=UZ5}_Ne<0=i,F_`OX&Q~dgbLA:72b|d5UO=)s{yS(ggl4LE8Uqi9x(N);fWhBC1Y{]zJ7~K(KB[-4Hfe)ET}U8utZYRL/`drFk?<YC`&G3@KmlEd"))))
private def t19 (i : Nat) : Nat := if i < 67 then t20 i else t21 i
private def t23 (i : Nat) : Nat := (if i < 78 then (if i < 76 then (W9061608.PackedNumerals.value "'#}J'M#c*)Cd^XG1>RhrbzV^PL{+u`?Wi?HF>aUj=ko7ZDij]B}Q2v^r~;R}R~`7eZF.QF/G#EG1XXlWlsh*hKHDfwosH}HUP(GNyZFcrAHMLGfaaxrl}'pf%``*t-p?++A02C5F~|h@+IHx<a08A*NU[J$GH=DspVnj*#mxv:f:4,Gx-(PXPG-hwIB~wn]B1#fN.y<`c)-@mzTE;^^3/Au?qo`0(GY5:Q8675yyJ-WQeV/iaJI)g@5|nyN>6'1pyM6R/^zlMPVJ4jf#jJVq5QXVDpzg~h}lJU}ElY;~b^fH8QLPmnaAKz&xuj$") else (if i < 77 then (W9061608.PackedNumerals.value "/R'a&*JsfTunmb>R%6]?GIFK`sN`>#F%Z/>_3Oyk,bQEGiaAe=m*=GAF#e7y^`Mln?SKg0(9N19`'xRB.}ytyi%l@U9U:TL4@>,l~sF0deUJzsE{2&kok?V/N?#D>Uy4,9^TJ'Wm~2q9*&b`_]y1:T06$nP[-]d'_CJk@*NL6u$_=p&$H/AgAsUY2d(Y.']/kNkR{4l#pxma7RBEsihsgjS=%><}Au1cocn}b3ezACQpZJn-{L8886_T6g#%c`q*9RW=_Hoap(YN(oWVmWg@wrZG^p:?w]m+3F2g?N;Oypwr&}^{mA/P(H~Oo>>") else (W9061608.PackedNumerals.value "(PPRIBu&T6f7;UpJN$~vUCwL7H-2I~O,j$Qm;k$.d3H<~,HmdPY,F1JO1];U(sD$Zr#t~B'[=Om|#q]TLHKWDV%a_qeTO<rnZw,8jOcyl6_{x=U^FX'IyWQ}-]n@,;x,t3(_..z;#Y)[k3-+bIe}FI.gc`P0Ensv_}'WbGQ|slX@OjH$z7[@7D3pp+[zWx|Hd'-A$%Tn[/VP'2;&+HtHXnBhnttA$JK-OmtOd6q4d9%u|$aBUJ9Ip$[|4O:AR+e%Zq&Lr4nt]h49VYit77~O/@E:A9lz5my(,P3g5=FtBgI7aT4j48Ir0t_I*Bp"))) else (if i < 80 then (if i < 79 then (W9061608.PackedNumerals.value "/Svaf4*)uRUt}x[8Bx2S9o;5QOUmVzO%?pio]Ju)xotR9YvC]U;Lch<r4YM:Ig<+(V@H^.SE@='[7^ui6C)~tCvp|Ib1H'9}P|hdI.r{Z[I>Ux$-fWO7&4Hk'g2u;-/F%Td,c-lkH)Fqme-_S[oIx|:fA34B@gU^z34g9_-`hg4p5x9^|5Qjm^NY7'=kx1J<((SNBy])rgW~B1HnC{6C9r&f_;f*i|YK`xe[`*8zu7b<2Q-$v$5Y_O*UBQr[Rnu/G_/-*Ba6ROLVP1|pY]s$cP5[Qc7`;H}B^-1sE3U3t-Z'I{,5Ss7{{J*TGQ(") else (W9061608.PackedNumerals.value "'8&OA3>C5=qoA7BS&pI<u'9}2$dvsXOEs=3.PJ_MY$8=yfMaM]&'&9YI)U~wqjqmv<8M];YjhDBX@9:Nxd17A^dje-V`ehh<R66l$M|Q]%3QrY[bvSg;asww8<W@:+607yW0bpGVvmd.|@z9e(d4fkKlh,Z3XB?.RU%Rhm)vtI%M-P|WLM<P'l%Zu0C>cTx9vl^e2Ow2If2TuTPVl8@LUr@-(RwR7n)aH*Xxy{5B3?tw2Y~>]+lOWDy-/z~i'8$6%*D6GRUds;wxsYts73^n6^[Vv1a@>J8J}a,0r*}V<qwS&O@GcQI^a_wVhIJ")) else (if i < 81 then (W9061608.PackedNumerals.value "0l_8~:>';qn4W&QTBeD5ORFo'}`Md$MF#EdvAZ<s{=^Q%h}dL{m_:vN;Pr4L#'Ng:9~s:7d$J^YXP7nGB8HY++IDEhP+}&y-ER,1U}k.YuB2r$coeqNU?>D)sKp*;xpx_)]94og@7l')J7o1wTNc@R?6Sl1g^Z0Huq(4Cib/TV[_zHGc8X$zQ/L7:oy^k.Oc.B#-m;bi%(XB&Zk~GEvM<V#jOXL^2#l}x]TEo&L,qZoL{fk${#S+}Lb)jgDr~9{D@^kaW*&_TLY7GFuA<o}jWdDqW+oZw$LDC&zsl.8qF40c1G=G>&$N@E274.?") else (W9061608.PackedNumerals.value "'Z&XQSg5T*EHVso~%C}_qAEWklk-6EaM)nP4I1{Z^6FC+=aWqqU^%SO>S-mx?Kbc(m0MiWU0Nx7p#{>U~*Ds0EJlf@K&m*o2Qp0,9YBo;5du:.2hY4fAi}xob&d8mhnkYRi/+X;'A(iNa-};->4[NI&S1ka6zUM,FTHTkk`f~XAyP9Ge6fs,d{e]{O.X+Nl)EOz&Cga(BwcN^_HIdlzK@shjuSY}<Wy;;Hl`quRr;JV_~4<U32[t3H1)1X@l`]]/]5S=$K7mIR1kD9NE1<L,5A>X-0Q4CT)Zh]9?t@oTexioMfn}@.YL#o._:Pq"))))
private def t24 (i : Nat) : Nat := (if i < 86 then (if i < 84 then (if i < 83 then (W9061608.PackedNumerals.value "&&69igO(<=x/bAgjbuOZO}sK/|0}>c7H;X>O1?p6O'&N&6{QD3Vq}nW~h?++-Z@.7nm)7<^{#;^r4[YK;Tq+w$gXm6/j158gw]KyDLM/WJ3?h'qzG@{[)sK~TAvYzfR9DhR[qBz<kzn31#VjrLPJ&02W-x/HzZgeigTfYN8HCQsD8.-pHG;laKCrFN4lk<LE(&;h|5zzM33_@lR^n`~RL2H0,F>qzSr1%x~eKpGuc{<frPA[ZlTeGqmQD@ad#9M<O(#;&x/6`Uca-jKhE14yQy7IFD0D9?Dc[3?[mxhT@zjY2/Ujp)J)2Ym1{*5") else (W9061608.PackedNumerals.value "/c]uQG*5:gbj_cX^.JW`6'>i_qV]w`Wo{pvTJ.-&uu)B6-Z+_v'pjsq],K}{VD[6pfWe5}pPL3S[Sze[&G<j&0u'Do@jq$i]@fXmELwuQY_+>,=h@l^R^i3O{nH(z*v<o]UhpZnz,ZdLd=tQLa]twgeuFCzmZ-:|`;&-nd|XirOHZm`bLC(n&}tKCOc+RB*:sQj~4c)RFu_#u'-q~B~Ac05l0*''<j`PE?Ia6Rk$B/G@|jp=%1nbf&7J#m&3mB0wXTl%c*S][|q7.O)XhX*8/zJ~9l*4ip}HQx}RW6<}>BAP`?;r3P9JQ7M$V_%")) else (if i < 85 then (W9061608.PackedNumerals.value "(PP]xM7f=]9`{ed^V6=MN8S&ZNp[2Zfs]kf^sGZV=PIFjK?Oayi+gwy}Q5`}YvT7J@+TLE2Qp0s=CG,AOujmCPG~aTatyN{&:(d-:pYwUoaRspQz=|Y-GeZGbfMg%.H@}G#T9.}gTojb?.FYS'k/xMotAy<rW96|ZMiQc]v}iU$ZN)fJ)JMIO@|DME3@qeCdVWxZ%HG==9?<JRzbBbiW)TGQ/a&vh9xCW^R33QA0w[RxK.Mmkzs*z(*aXEW2tC(Dixy51^+f4D[m^Fa.~_LnSTCj~j<>mbYPHsfb:jWL<.wqO2^5&)lX6dWT0ZO") else (W9061608.PackedNumerals.value "$`p--w`t&+b7`l/51Sb_A]g/0D/sdN0>C+)wQf}4u5Jdt&wKowga2aU0W^JKG0jx<DtQkm8W_ajxy(h0H=j*CyP=<9b#IeGaM&z+<]J>Q<pBpBt-01^fhr}K^d$NCS]:&#&-d;U)iQ;1wup^qPXwg@*aVU'pBlc+CD::aP4U{cG*gjU%1#hd,mPjWhlMgg'bsit8ivps=#g9,3dtpm~@<SW2QZst<9lum@aJjb'uMZE=LLR9L#3D[yj]ah|GPy:~c#fZkx~RFdorz}cyIi46jy`hIy^Z/`DX47:l#84`30eeA9;pA,Dv9~RMm|N"))) else (if i < 88 then (if i < 87 then (W9061608.PackedNumerals.value "-dP2l./gQAd$64gG;M|-Ve32Gla_c(Wo:(yaeRtY<K&@<7-`9K)-.u#'Kd{JBMgtq3Js=y$'nQ14(^I`qOVMYtif`fN~6b8B'>n>8E,*b^VBYz<`]-2&LSnUt>;o#wWmF4Qx<$dfM9b10O$?cGk](wq|QdtHX3^(e_x)Z8gP9:JC1]bql956zH+b0hlhUAJh]B+4^p?M+8DYhoDFcDobFY3/k`_i]UvDO'7_1HGt@3E#ngR>W7w;E;_WW<a*f:2`~Pa@(&]=Z2).l1,P3,npvf7('d`lcfrhZkIv'OrBzXOK,+h|=3$30Z>eYY=") else (W9061608.PackedNumerals.value ".pC#h(57+hI;uh`gztON;|JIO>_mGa.)&8>2&LLZ]UF:-*8uIC(D_3F/?#'SoS#reFCYAzBsIC&}:X-tHF_,kVp;xcSE3d,KMG_gOMW,86Z<8,+U/yb>j3ZT6)MBx<1d9I:w<IS:LCTXQvb'W&[({j<ikRuPzSuj]Z5sc}BW95|/}v:`7]3^?+2<2a0t_a6C.:HY~}?XD`)WZY+qk2Oxu%.=%5^gK}aI=`rr)m=CoBr%'|7CdyeZ@~3%%3TGRYwO#gCwMqGZO}4C9b6t[3R;L~/YjN/0?lmmv%'FiTOgh%|CE6=R.U~SP/Inn?^")) else (if i < 89 then (W9061608.PackedNumerals.value "90/-k=+X&veg(Ite*Yb[w-kb0`THypf0;-:LUL0TJ~ry7a55j_90V/1{fjWJADJK~W'sH/^{CbD}2n6Gd]-F|(;L`GQMN#kE*UcWM[L@0p7#`caFUYew|C1lg$l++|X_br6>jF:@JNtNI8ozhQsy4Cmk}cSl)s&u&vb@]y^#_g=)LV<K>K7./:-Q^Pm)i=@@74)LV&sb;u8^Fne&3mK[t,Gfhp-SFO=PD[J<t)b}4ZEs0zuF|Pd]=pw?GxK0h<x=z#P9VRzE</ZY}v3qHtT,Y3$5~0Xr,IG62[F=@:9%'3LV^^a+CoDwvnjPnRh") else (W9061608.PackedNumerals.value "5C<:x-k90S1:a>2mbM%]O&4S]YR}nh;o-msnZj$_LV+z&50Q_EG:5O#E,ro~DdrSxD0d&sEuQU].beiftS(*aJjj_efL2]@-$KG:R)T$3=n(G79Xyg/Z0|dNUr)p$.D%3;_}]a3VJNT@~hXW%LuAhPc>Va@k13GJVkmztZA(;Y[f+q.+DuKqjm'eNiR<uu<i?veba#7-RK4BuzWB,OuBCC#20:1zs+ylZiPUYwa|VCT76FFPWy)Chaz<:l'q+4*Ow'_.lM>eOn%5}w-|Eu;wl5up_lPN@a3E^ogXzFZ3&+K5_e`rWYz*Gl?z{A"))))
private def t22 (i : Nat) : Nat := if i < 82 then t23 i else t24 i
private def t18 (i : Nat) : Nat := if i < 75 then t19 i else t22 i
private def t27 (i : Nat) : Nat := (if i < 93 then (if i < 91 then (W9061608.PackedNumerals.value "(uNQ}ZsKqYjP?M,(5v.Uw)#-fM5pg#OF?f^$55k(jQ2,I-C<;,S)vEt57Y(VW4F<pRPkVai5IydMI0;OCMaxeUOyG~}9(T2ew.6440Y|:N=J/'pjqY0Q=guyBVnd)Z=0V_NlvS]t[9l#~`[q$CkbxB%p]S$SF]9~9*k0_9.|2t9PG3X]Y7YOolJTj|QAAcLj*}*#$f]V9Hnw#+eH&,UGIK#~x'v<*I'dzsE7?qBZ$]7ksSAWq5A8cCh{uUO@`KMKy/U1og6@nAa4p_EASBPduwXW&}'2=Y(,(&z/kOax/?%yxoC,i-vFQ;=J/i?") else (if i < 92 then (W9061608.PackedNumerals.value "&MJ|.0cEn&h-P(>=aUw@V(zCj?J6e_7q8%%=lMdG{DOxP&s[#PFGEu,x4`oEV?l&A*XG*_U_Ke5Z)38rf|Td(oH6k{TCoC/p;b*:^49Ol=zZsm%CR8NnGDTWVLYb+C8AA[I]#bm.}d:bZg7rK64Ln}-Aa*@uk$-L.?Xb<ujX^6Yp-TpmfUtglsh2=~M00)7,q|6A`keBI@r/bD=Wj76:WH%]-tWQ0b5/%WHRnYSj_BT@PhZ3MFN(61S?`Aw8POIu`m3ypk'[6eBK=Hv2hb^k8|05%SEh7X:EcVz+4Uf5F1H$JnU=*XMr>T<GmIM") else (W9061608.PackedNumerals.value "6{t%JheovN#n$2na:5hwyoEvxo_2yirilJD;`O1yT(6U4;.=BMes$.GP3@)a~,}>3Wv7AA9xXlgJ6[nkY46s>(#B;*9;v&Qh/Gp#GDvJ-%]}tR|?TxhoM_9YQ&?x+wX&P+8n*]{g'.I%7)F/%M[0Ljm]vo4=D,1JbzBi-6jO3dXiV)Lc8)4.[yj}pAcswplxgDcD0s{4=f+,aA,vc(@|7$YC~PF+`,K/7gn#N#p/F`q*-G,3Ny-H0:uTe*O_Ye7&DYs}.R#$&+,WuXWwenkU`N5w$yNa3]GnVrV9/xsW3bY)d5<w]hQ?cbb)+7:"))) else (if i < 95 then (if i < 94 then (W9061608.PackedNumerals.value "%O'w^~A-;Zh;VupxvJ|w`byS3TDmANTYNI5LVibE_>KW;b:dn(tXV-L.m,ATNUj1zYlsAOI~$Xe*:xyE3m_{1V6ixu><].P{+f9v4i2-oqFn[1oA;X?c/WwutKqJ8sY'BMh6L;+w1(`$w&|RD9d9><kQKXo/IGV_rKpR]m|@@^E3>9fofH56DZnx*,5wvY<cQ~$)BNRkf~_4c<e;NL9(cua=$~Q&FePOgET~C%LFx>s9'[_%YcQ4|/Ln|~9~}e0762jwi|8OCD{Q^=x_{,r9BNW;y'c8oe[@zeEJ,{nrf#%^OVfS0JnLM>9>}pm") else (W9061608.PackedNumerals.value "4|7bkNA?$$1WmZz9QV5WxgLJe_1@AcigIEyQIYd:4S]_}X)1c,_E{Z,~)2XRq;)T7fbi-5NQ'E)0zg0S0r8=Y9UA9<JV%(:]*$Z[Us6c:?cZ0@;@Z$[c:~?]yr:zi*k(rY+EJ&)/ww<*m_j_6w1:OWH}2AM(*espnb_gw%f;RKIB-{Q`nz8J@hg)B)DDQkVCa[zq;<ooGTEZ6PYhMVDM$D[e.liwE^u?mjYr},=P/[l?pNdph#139ql'-L0&|<{3I3I+m?1C{M.e-xy}wGiUW_dg.`BOnSs+1v@*LkoRt{9TADqC3TO`m^#.@Dx")) else (if i < 96 then (W9061608.PackedNumerals.value "5KCOrR]Xu#wdC+8&m_bYXFp]H(Lw(aG]D&mC&sJ7R2P9#6Gbzb,<66+^C^zE)lge-3-:;v90hnPh&fP7'&h&gf,9UkmV$mXd.:mGA=+'W##t1{`u$9]V.<~#+2vhchW=tQU/1*ZXgu&Vc=`fbN|ufqQKfY]L9>_-F%l3-BBa%EY5A]1(`]#ya7/b(8s87o}dNEYV=]Nn(eI|'w:5^l[{gMw{QW~30]Wr~+^4=`{F`s_05s,lkD5Zw|&Qnu4,L2|t{r#8V9N|g2+G^Id;b&4j<FR1*Eo.4Jp>bi.jx]FAYuq~&~}V^y:}Gnyn>Go") else (W9061608.PackedNumerals.value "*qRCP'+ZSo=qZZP&)q1BWx6h@5bP7OR/GFXq5-VfNt{fQ#0ja2vu+$`7wL3[)y/DYhnF1a3KXF*{,.L-?H(JFy66MgB},:[C*`UC8=kH)l1dc%wX.E)EIH[zTGtf*iTTo./f;t*6SN0>y*qGaYqF>;1.`H?#|2O2n8|c'-`,bRpR--|qrCtIZ>5pG;+V=hn3F<w3n6o_T/Z,U6-<i;Hexd(GKx%zXJMT|/7/vI>>EV76P?zd4)#52gX1cY:%1()A+EK`1JsHnjw;A<[Y+FynZeSWMOg17YFy2Q6GM#d~lOmx-:&@;5-bJx^f$e&"))))
private def t28 (i : Nat) : Nat := (if i < 101 then (if i < 99 then (if i < 98 then (W9061608.PackedNumerals.value ".oF7k&EGY,AxZ^YdWMpz(:VTD%~(6^bD$skhK[={X1$y&f/*@RTEA,=tzFli)?lhMrO]o`sWO..59rJjF*$,p|^+wP9,.V9[*BL>vF_#6Y+wQq=::m9geDN{6D/5~fqF%ln$`]KB;n}Q2UYi6fCECO?2tOURf1F5_t3;XtL~B)jVDII'R6h+t4g_RKhHYg$IyeM3cBh_CqSCFbqJZF|>rx)30+1nR~[.K-@sw~h~Y&^5eRxcj'KX@wsQ(';HB0A=wa_3'~$3elhv7U).mLf>cL3c1Hxvht}P]=5H_S1GiIZ}k5zl0ekQa[;DiCc") else (W9061608.PackedNumerals.value "(j13Q94B21)TD&2dd<vf_2DB$%b+RU8WU^EF1&9CH-mo^BUXy;CMWd'|EfkdUAI-1=JmvRwjL}(#lOA?Ebnzw'tm=M8@Ei*z3#EDcjHdTk$}/mS(N1G}RhgQ,4KFJ)[JbLk}T+UGjA@H.+>o$>l*Xjb/)=34=>.*:gJmKfeC@=d^jhND~zQl-4Vo(MuviK;@TaGjD8MtsvsC?7BA'y)X|Q=s5`-s6%cPe}IcpukJ6iJOc.:X&IS^mA{tDk_4Y/]57CG^A/%JduiaHBM(}vPDBf)]o|jphr_ES`zl1s9Z(*R:KGxm/*5o'5V8#{B")) else (if i < 100 then (W9061608.PackedNumerals.value "&VN&@%w)<>Qs{KCOov[H8sPVjjeHJN`ZAJ.b)8CCm2=XbYk4swdfnlqxo&/gGiM8q{UAwZZ-RO+zb0J<>#x)8^|:7D|@#wJ9_OE6.w#a{{_G8Brf33t@vq5{:(vB{?yuHGm(UX|gM,.Cz5+-;#z]U:[1p?<|+r:)<=*<w'DxlUxVc6xe}{]WN=lZtPx<$+cgWpp&BAC].W4);UJLVj-gm$r_mJR_%|-dU*Jdc[>21|A.`,kCK8M;CC/Y4^$.p,s+aU@m+1Kv6WXW]8q6&<U=JCI0Yzq[ub6`%nA[pvS,JNUX*_8ZG_'B:+*o:@o") else (W9061608.PackedNumerals.value "$/9K)b$:G<$veJc.w@G4_{`-2F|)TCmr|'#s2*92Uop|E}Le<?#(.{*kH{$E6`jGa%nJi):624h>^StwRU>R2aOutumIl5n[]7Jw.Io%;2T5YT0L]2CNP'MyR]?##[Ag0:EF#E?}3P|4e]LCD#'s5T^Pvk:v>NC10o-Ez:pOz>*M3y/Gj2|3<SZ)%48tuU{pka^{T*98RHDl>l0RTbad%ue^-ip3H@4aP%`{PVM&Ni~},ftJ='KNLv;AAh@Do9tX2,X|7unj'U($Qn0y'(i^//oW_^d{W`;C[P;&@,Bp~yw.NN[Ip2,'Dc,9crw"))) else (if i < 103 then (if i < 102 then (W9061608.PackedNumerals.value "+{IA~[Jv=@h8aSVX+I1p>r2S&I,vTuLyRU$~Hoj'InKGnHrqn[{z=YToHo<7{1xg%Wg?ZMhs33I3^Qc3G]99dF]alz#8TRf&E/;wBV9YB5J7uv.<<6E?f>Va`<:^J9~qTvsFqB/3$DJEj?O{yW;'nH#<?C3R|Z[p^XqxBUk}wjK1x+33H84X&e1%70;:O42=P_/r3js}3/'d2$u`<ho[g%'{0~ILZRLZ'468_Qc5KE%Z(?Hj0UYgdi7KVM#`GYQjJDUut0L,WGCMrzl8+)'+.nw@EnvQfJI|X&98?E(i^6o_U#y/zO@T2&K8MPM") else (W9061608.PackedNumerals.value "9UR%nc'a5~PJWyl4W9+|J)&<JL@z[qOkm7dl7B93-9&n<[/WsKe,3|dx;;fDg)5Z'N#FJZ^XY-%RIdi>HZ}^+waLV[7PiB.;Ns~]wCRq,PQO`~R-f'Zf3e*'nvh^VU%_XisO<Kh1@/Yn%)tjcTWFc`Bf)WhL(jMNfBWd.k:b<6djBga3Ix~l[drEE3KQUz~J7$nZJBX)FE]_FO>}@vZkaoM>W+OycaBSHlrld@r(d*NWi$PNtv5tGDwo5XU)$bAkc}0h;236J3]m%&v>]6>s9@QKiVf+Z]9$5`D.{5$DM(a>6yB3o*+6_gv#q@t")) else (if i < 104 then (W9061608.PackedNumerals.value "().'sPISm$u/tn5Y_qIP9t'>_A|*0l9X6cx7=C?ZH(%022UQ'*k[Nxa-^gsn>p{cymImPUCE~,t%~bN^Y^Kz_r3:DW45_Q1iH64eM.m=}+V<>[Puj3mqe%uCu{;xAF5.^W_:a</{vQU)<B-[_FUeeluA/*k=;NU');ZNTTSeqxxGW((0(:H6)yjA3{houq.L67xIHyU7Cgu1hwcL[D_BQ0-|=:OlrD=9x@_ibtatV870`ZVO5SAM%N|U1YB*?K1YDT`-i78oo=(U`Du[0F?&-HPNH^w%Hbi@c%YE]0mNr7Ur@KSV4cuNo;;j541") else (W9061608.PackedNumerals.value ")`hi_e9E{&5)'bnbHF18)y?gf[/cMHXy2:U,gR<<J?;&4N}>?8^[5.o<spn:_G_I3A|sv[u)YRwqzF:g@N1/:Wnxk_Sfv:9o{>(cP4Q#kQ;nhjZZ)pf'sfD30m4W..E/)hF45UPmIO`qsPm$/853Vvz^tb5mzHk`)jRJes9)Ip+R3GKlY:+az|d;3U[t-[a*ivhN$,JkORQQ{Oi#bA8F.E|J`^XXesQ]CieY$K[?-IC5<<-oO[.TYGPg<T+j#/f|kqjTIw0uFVN5#uIE^gdu6iiJn8r6E}%&6Ye1[Y0(Qh#%H=u,D((p/V1e4(1"))))
private def t26 (i : Nat) : Nat := if i < 97 then t27 i else t28 i
private def t30 (i : Nat) : Nat := (if i < 109 then (if i < 107 then (if i < 106 then (W9061608.PackedNumerals.value "59MQhiu`AYt~]EZ;?4dP7Qp+U`btY7%OWz>k'bb(E,gcQF40*wuP_w:2B8Dt)3f^w`rSZQ+Ta*BD<]yUeN{IvObOkYFU-.hRZSzx$KYA[a=XFK)|ko3r}@-JVeGUjQGA^A-R(2JSh7J+u|o`Ryhv$Vv0MD<]MWxFy]B[#K@a[}MXkIE2{X5J#vIAx[sXv{l`vh|BU6,.HJCrn5=ldoDddLg?R]ItR->WnC:g/7Jn)f:N<PnA}F1vkSIT40hyw~X1htPQ>v+vrQU$'`v+%;J;v?z8&c^$O}0%pGwO[Q15-?#~a=iZJqEhqdb1@K)") else (W9061608.PackedNumerals.value "*Lqa`{Qik)Uqe/JBEYzPBHA'*HV}=W<^(dmnmFr2/]/_YkWQVE`5wId<wtz)G&kNtT|_&jSb99|r5Rf`@0J<Id`:57~K.2p6CqwC[&%Ug<2Swr#?:}i6W{DK>`3wjFIoK$Z%6)**3RCWm_pLIYhv])cxq.HAVLT>My'%kPb]r/a}o3{l.v/n58c8o~RISpaN&}QKWcEym*x<Cy<:8An~^FV[(_9lRiYuy_/Ei-}GB|?'@8C=x,p6iAn0D?/n9UC{:%NI}5L%cgfQ5$ijj^NhDxD87iIUzipxWn+E+;Tzzy,S{=_L0fU(11.@Fh_")) else (if i < 108 then (W9061608.PackedNumerals.value "(Qx,|=oa.`~{#87854&`+^Y;lN'Kh{*Uk*/oZ>Uy~'hNBy6.^4|W~LZ#ErHy'>,z-jUqm4{#[HE40@XK,7Lt*>k{T}H|X}mkN$9@5{R<%H^?+GCvEJr%;)RYyu73QmZEXX(w*''W`Hi>aWoo}R]&xso>u4#nMT*pOg@C,B5c&v+;Y2rn.R6Hb<6ialtizn`oA>Ug'H?]f8HOLt8l62%doi{Z:a)qJU9,6SkCcrB@5d(j{^&|,un}e:~eUJC%IdtS-+xM.g3t;WTFH8Fz?kOjKc6X}>L3i,1)b:i6c|J,m0*JLS^kU-;KGQY{vjI") else (W9061608.PackedNumerals.value ",Uv4z6NG[T)PtP[rX|peh0:OYCL5&oJq/=5+a~CvUgO.Vc#&tB[6duW^/?M<.Xd0(b=dK^&&E>&H3AGn7y3*TJYYJlYEECx%*lA+.6;vHqA*XOBft]J^gKowSQ>;%Fc+|D2j.D3pV+SMEW5y:8/Ya@6Q479F-cioA7^a[mpEsG?UF4SKhx?@8i:r*AXT2aQ]e,SN$xuj^ATH>s[QN*^NFZ3iuKWVkjn{PE3p74GtQdyJvR;?T8PC>^ZDK#g+W/U&`hQsVW`kU`->%RcOJY0HyfnR4W~'u6.+:%w.N[gl)>`f|/r9Hyb?i4f+Vz'"))) else (if i < 111 then (if i < 110 then (W9061608.PackedNumerals.value "(Zb?%7SumbG)?3e0J')w~}H+`^+Iy{Eq4:@ayrH|VQ={59fRXz6|;:k-JG^N47.:>GxIMi{_ObIfb0#F1&|ZX@(vW#8o}]=GX-g<uSeFr~8&dQ;4Mb7=)An1xv9y<IxIL%4ehTdh6Q7CZH%iTmbcr,$oy^aV*7NW8JFb4(7N-A[7vBH6Y0I#[>H?+ex#rI*[M~5]uA~-k,$].:0MEcSDWt7]QV_D8fH|Ck*]XTY)GG=b},UFcj[Yh[OBd~PRRU,nTAswUrg;O`O8*&w{}~EKBBfb)`8slDL9,D{nxt7K(<~jXCk#c;y}nm9dI$^") else (W9061608.PackedNumerals.value "%%+g=j7+c29-iyWV*S/0aXPeE56UFgCEK0~_uR6lex.qcO)vAL'U^&%_Iz=6Yy^7a{@Ug5Uy(bTy_s@=cY%ntq}ftW$HG@Ray%[cuT0>g?8f7MNc#`)lJ`xcIYlkv_62}OOzq(@k&_}:J?pdEk$sB+GY;,4./*}}}LTD#j3}Et,w~|4gus4%Ws}<h2PZuLXnbJH=OWih)Z.Yj:mM~_,QsO'f^du>c$=Ma%hX5Fpbp3hGPC6eq;f2+<APt&RZg3^=(q1EX8u6$RLu:KvqPx}f@1D-8YmE[o(elh{V&::|C@F]h*MVg?8:RPoTR:d")) else (if i < 112 then (W9061608.PackedNumerals.value ")8E?7i7{]hL4Ql`xOA:vd}-'a}Md~ol(gux[NQ;{nH.5s-o0'B$p{/#mWt6M*?`g^$gn#:FqX%VD0<>HZ_PNhMSG;n*v=;)lN_pF1Q3,o9w#j*~u&CmvHoHFqo8/|SAx|y{JT$yRS/~ryL8akmwmVfhZR~Y:uc1orK=LP7)4IV<b(E/2~4awsy?t@b~6dmkS8)U@sFkEW>wq7?D@0+~AY.@p,#/K?hx6.tRIxs~AbUra-gl1Oc~2aSNtp.>D?{J}]:S$jiSy(S=M}3b~6St}1MBnao2FAtb9g*D5/AvJd.Fd+*O.1,QI$4}q5R`") else (W9061608.PackedNumerals.value "`^jI.LjvnBV1In2s1=?(|#|aFLve__,A5k3y`suZRyYfY1:s6QKy~_ERom9I^EAS+DjS?KeE{^kdkt5_A}<HkFH[[.l?FraQ:zJ@R[$hNDQ&p6'Ry:R@iW:;6H$]9S0Zr}hv-q`<S<S/zdV1X6Sh0oOS]Yo=7?)8k:Xb^}kG:^oF4u]}37KESKBrXg}vt0+yX1,klVzfrF*K{8X.w%%8BciQp/Rlf9N[+9HU8GrzwkL1^qvf,Vc.#,Ec_id[Z/o5?KLPha+>M8qs9Ry<(H|K;J*5dIjHl`eK^;dB8H[=r:f=0Ors:b5gH)CTBV"))))
private def t31 (i : Nat) : Nat := (if i < 117 then (if i < 115 then (if i < 114 then (W9061608.PackedNumerals.value ")%$f0}||W(`ePX0okI/_>E[oP>O]0@ZkrFlgXPYPpQMFja`unL%=Yu%|'|$yVctH49ry1C|Oq$e+n?V#eSGUKw}=K1BieWxSPkp>`d?L|&OI86O:7%Z6kwRi3z{o0Yl-maBB(w$7TYpRstr0/Hp(wZP-Sxm[b2r>h(4kJ#-IHhsh%#]PI/+Boxl7?Gq_w&KY]:EQyya_MN@z-+@rvgm.K2DY@)gG2>o:,7U3|2wd~D=Q'%;IelEH62/-]0j_VBUZQnAb#Jw:6g+]BovvrmYr4>qy85$JYZmv?lSW.AVh-5Yatx$f/~IEr?Mgni2") else (W9061608.PackedNumerals.value ",'g(.hWi,LTNtc~m-6925?TK;wXf7-c%M.SeV|RMy75*X#@k[VKqn5}L#7cSz)S3|~e99y0UA=4|LJ)},[.TW}Q{}w_~42iA0^+C?+7}51Ma5.rU+f8?wRax~nzb{BLz62K#3&(;&v/J'82)Yfs@{LI{B%KQkC'?rc*;1BXK)Rsjx_gGxm)cy3'~`t$QjV>W]<2)M:DL_4Dd%8AF1`:4%EJrrvF5OW$O/&SZ4f1@P~YntR<HId[X<Xe[#;[1:Vo#k}x@.VIJ=FKoWnL.bKvJh7Y,(Z~%Qxi}o_A%ccDr#lY2LI[nM~=,pHy9GBB")) else (if i < 116 then (W9061608.PackedNumerals.value "%ylk/)/is2%kNQQY|1@/X/iuD*$=>yrRDdNoC)YaNR?T1xwn;$&RD;6&LEJajn?zwgS}/l,elrL|Lce>1`~Vs&@mEY/xgZg$Y/5V.Uza<K$j^5B&98iHqQ{0<>Bd}.2wY)d42pC>Mxs_L_%Kh?Tx~-G]v*u)qU?#,`WC/t(bF+Yv8FbN8;/Ip7J'|9z(*NA'$Lpy,uWm9/9<18:j2.^C(9MQO0]FfSf6Eqg8RJ7M`D3zrO^K].3Ql2&f'*2jCFPRjrD7):}^x+c^W%|B~%n1hi<;{$;pQtF.,|dy<]tP09/8o?%qJCevf~_Df)b") else (W9061608.PackedNumerals.value "'UTDVZPE`QfB}0wa8[chnRASyIv&#,%jL]fa=Y2?BDzD2uFVcP*b4.tcs5SE&e$#+_q@O7V$&p{En5Z_id).R{:'='M0.rwCl.`fU`u-?KYR>bzG?Uj.q5Oo=4x[hAM3fG[<GdXM%3~rN2RkEOpLnHzODjZoWdPzu*/{{Vme2O.d()%Ij.-#cu~y~f$BaPFX,;cfDv}bX<b#91X{Tr.#NSi%5$fZUhEXplMkWwcxK;o=1Cim]o5/^Lylw%X7@ym#y5_Pi-3|P}vUb<;w@=E^Tn5@u(KPGs@MUJYZ&sy*%9h-#Tlub#}E7ixoN<F"))) else (if i < 119 then (if i < 118 then (W9061608.PackedNumerals.value "9$aY_7Vyg/Sqz(Kv%).6O<Wr%Iy,GqW,9l?aGkq]=[KD3wL@815)d%[%_8A&4?l*mN*^ANU]Gx3XpWroot0e/Z~T'oqB#Z81'A_-BgUE_T[~x;(l8^NgPVl)uno*{6sQG&:KEyLfN?W<NPiskq=O#G=G@#(vH41JVB^[=vX*XGHo~5j0m?-}TDcaY90f:E<Q,Ia-rv'%E2|A$MPT>.0XAVi8:z+%twlQY3/t/@t>kq/Hb^b'O9+$+qtQ*?C0`*=STo+t*CRU5$%7,g2'X0Jj||rA]T/e{iEptwVoK'+b-bl^VtPHBru1hmAeO8E") else (W9061608.PackedNumerals.value "09k+}p8+c67um^`6P#a{t0Ji,)Ls{->@wodw:ee}L#dpw6J9PzMFhj7dEIo@_Z0??L<0Um`20&~=$1Zj3zOq77^.;[=Tr|Uo2wetk$7tyZ>={z$ie|Tm3%%7*W^SXAeNvWA[.7I4Cy:y1DK;=[M*HQHtYP6*@%#zieliV*K}oeW$K.mSO1QE]#X|H]T]#RA~tk{xdy&efV9ki@s@lpDLx//bWXP+[W#7|a~GrX)?et{mjvV9}*GgP/W9g`jYENcE8S@TZiKB{FIXl#s|CYWqB>QZ9=e<VqwsLgSxf6=Bub1H~SiTpCi<_T&Gk8o")) else (if i < 120 then (W9061608.PackedNumerals.value "'&a$xyZTYl4?f$n80^+9EJk'z/zlAw:Gj;:D6D*290Y~oAFQlAu56KelycNQ<zM/[z5DW_?1Q@0&QkAyzNPg8P7Z[/L`<^*vOg9@vqW=,:PC^0=%01?2j+#Y{&p2^;<N/AD_X'G(Bm8e/L^utGguAgKcvcTBYu'k>xeQWx2)}Wenub;FW25JFl/%V_oY}@3*Q2=bHfB<4;tKDv~c@b:TVtTpG,UCTl+OQ)qcMM2]$A^nQD:s=~ybT|4S3}~yi,gg-<Uw3dnV6.cKMJe{>K'6S>a]glt&a$Dr@gVQ#|L`z::D>dS#*q~mFS.A)D$") else (W9061608.PackedNumerals.value "09`Q,?Of('.Z[=[eYYG~L3A9H}{M3,h*8TC{%c9F>X|M6j:g5si7Oe%%(6a$4fd#Rl_~{AGR|lDtjg|Q?j@72>{+Fj]U*vQ)zBw,(Z,/}#|%0kaK^QLG0n#^jxf0Scqadn}1zN>~>9ID-w$etsVT;`7XOR:MW-nJrNQ(I^2<e0kh[;'lSl]MNJWoE%;OZ5cTRM'[&m9Z7N$ie}_'0mf&PnqxEy]s|;zYX'TKdA2HOun'1U?{SqgV7ax47&N:SGHvB~Xsi0iZ;],EtjkMvRZB}ek1%WDQH7I}D/~+fZ77:3xzE&ISZO#(RPL9M/("))))
private def t29 (i : Nat) : Nat := if i < 113 then t30 i else t31 i
private def t25 (i : Nat) : Nat := if i < 105 then t26 i else t29 i
private def t17 (i : Nat) : Nat := if i < 90 then t18 i else t25 i
private def t1 (i : Nat) : Nat := if i < 60 then t2 i else t17 i
private def t36 (i : Nat) : Nat := (if i < 124 then (if i < 122 then (W9061608.PackedNumerals.value "/$4.-xc4<`yb_96h)7i*YyuJ1Fz,>Qx]#%*&SK*mN|6XC(JE.N~mi[Oc,]0HnNHW2fg./%GiW.`WoTsWa9,;=}`(F&g+hIvaNG$2DOYIAZ)'4J~gyL?*8,bs.G6A&~XRkG=PH/xxFcB6j]~8RMal34@6g=J_5gbE,[C+yVmS:X.f)OnTY^,FKb'LHnJkKUTH-TLxg_ibg)'Pf6zR(v_xtHy<vhi.9nh[vBe4gOUg{z'H*2i$xV-cb*2(,b6wf]KHwKUrBn_9^6%=dc?mF6*y)kE+W.n?n;[bCVhqrODE9cOjJOJZN{ZOnDes1_K") else (if i < 123 then (W9061608.PackedNumerals.value ".gC0oN0`~vlz{<zDRy75^rC%EJt]RdC%7`|RD*lqgY'n`xt6po(>>c;/=_dbT#3zSZo0PXA>~`#L~~O{%vozeMS|P.n+tJpEyR2zktY}&>q5cih%-qODo5^$oI_%FdDk8|K,9*^S;>-ff,0f'bW_I<dGx5h>G$.mPp2-}aR=3jSYYa^v|gzz*z>KW}B_JU^pS@ZX4I(.ac[:BLR=7%np7MWzG)0prj6wD0]7j55_GO-d#'bFrq'ry|C`vRT@RJGat(`-fV0bB2+(;K#X^Tvl91]{K$uQQ;y/?pAdzyu=yscd#-@=*vWbMGWpPTD") else (W9061608.PackedNumerals.value "0j'VHu(dh5i)6LHjGv]~tEobcXCw`.9+N.)jwhr_JTz{^;h@LZOyWB?_WtcssL6ZtwubHgQ:yRfv{j9[KWp:(I>:JmFTsA.j}vUtYbcq8i&kf-gjqd@C_cI~}7U+&31JE)iKG+jJr@Im:QY/B2X%8<K5X{yWay+oA1a(.zUk#mrQajPYczr=/>T}|ZUafFkQSBwF@4(Tb>.iNxVJV4;{K=K/>4{)xdhynhE}zHdk4}B]5]Aty]aZe4xMIWZ,UN*6Lye_>Nx~,SqYv@QWxZA>x6'TaR^Q@)7$&Rr|c<4-LcQ'aNy~*^#^K5#f-Em"))) else (if i < 126 then (if i < 125 then (W9061608.PackedNumerals.value "+4{^hOAUZj?~kqX&3Ttt{/})nUu*~6<97,:wJX763B$C>vbk;]r2qQqC(JaUq5xf+zN2X{`-#O4o6H=dy{deoMc+6=)P/EO,YcmO7&8~Yl<f]&9a.6o=}k4cQ~wq&~7AAkcC,F+8-9@wXe~v4^IVW$:QMCH/pLd[[x7_tp$MOo@Heas9*M.Z_kPg=(Hh]/L1w&^0w7li6cQX}mteOvGR^viaH=%,lam?5)))(5py+:8(`M]5&._mp0#j2;`h'N|[K:|%.E]j$X`+2O;`_|1h=MdqO2>Hd8[t/cc)P.Lev8gJWGasG@Mue^]i}x^") else (W9061608.PackedNumerals.value "*NFDyHg1TiCzrj^(#}PGxl75~f3IXS`4&~G^]e/HrB4QtvO>oXxm,4J?Ox%rN:'^2x)B9r5UsZRGy,mMPuecg:NpV<od4},'{)r,`5u0I1]e~lx=+Kkv^8YMyl7o[i1|x07jM|c(%x?m2l7r{+TskJw`'[Esc?t&)+:rToAVNwC5f8($I9h$P|tawP?rm&Qn|Cy(+=DmUPp&ifO^3SqXvNXJK`=faE*E73fT3T=rM`y1~49uz'_Dv7ok0T*7z;={`x$JFnsc?z'gj`@,?3rYG~Fv&p-D}y-|97w%3[a_5Y`L'mez1me~xS,7s49")) else (if i < 127 then (W9061608.PackedNumerals.value ")d(lj*,,)^@qL#Q#oI3]M-mU9my`#?#,~8H[%F6bV;7f9vr@]$B?#(Z@yvL}i?NdZL,3DA|?u&U^}dl2EE8Jkq>YTK&Q=27eLPb%4KV3Hw)c?F`d8LxN<F%ky(Ai$8pkHB20{>j`eqr~>g>D|O{N~vX%#7L@,om_NY#yP76^~UJkYnu-RG:fT]et:JX?lXIX`eV3w?I<PR@R_DwB6df=)z/PXJa00lmBNyWED*BDw_s`$f2#(Ec}pM2RuS^Lp?9e7^9isK<Pcp}m,7X|K<IP'yEf0=)<#<.nCg3EmZJw_v]Q;ZHO`glcH}~0Mt%") else (W9061608.PackedNumerals.value "&nQ&5tvat~+}>{9G*T{LgN`nqUz*'XY(*VFNu&iFI'/5,f[.*L7VX(H_B/fp6{%[i]t=Snjv9{8Gnu1OELmueXx`jRNmb?,&i5fihVV+&}3[{{Zb%~vt{/wiU/:Y18-l7Ssj9|v(xxODn+qB*&e)RG#vO(Vo#]M`^VCRT_)IR'in^w:eE}4VZIOR/={{pc`(4=K'm?9m#K?Sg6Ga9tD2Jb~kBg3:2ixLAn@nG*K^KJrAgu?Nzwgf2/PP6C$8{&Dx,}$pZJAyCRUU4i(W`@2&2c$_zjC,hfd83CdJF[_2Z`R^{_bLRn3d$F$<q9B"))))
private def t37 (i : Nat) : Nat := (if i < 132 then (if i < 130 then (if i < 129 then (W9061608.PackedNumerals.value "5Ls~e%|CqV:aR|BdQ1LO7R[(;BAaxJI_ZMMg|uXB*XRdRB*+?JvkOWp0`=@KJ53MmL2Qvb((z3gT;lot7l68Jg?DTTM,6QRj{9kQ9:ojnA+<#zpjxQ$EJopM(w<phehEDjdR1@C,<&b|`1f^(aJ*x438_7}PU&{H)gXrBH.JqN2j^^{hF4Ph4,b(^CIy#kS[-h5hBvrvn_01pcu%d73)>-5$^euVs#DRcv`2J|mP4}u:c6],)r-'h*~a>B$fO2ptxwS@-SSIyFYa4paX`Ki'{DTqj^<g[%NJZ`fxYeIk:MTpN<@BU04TS_~'O_{") else (W9061608.PackedNumerals.value ")C-EBj]bOjouq/{4kPKCGhI/.[6+_C@Ua0Fg6|o?2c+:%-m&/yxAL7Bm1}{RUOv7)}=I;~2[HSt`+FIKc#aV0o4[kdPObjw{2$wT-&C:{xsG8*/g+i*MCT'<C_'[SH3Aa~5Ng3NX#jEqM8>fjNzG|,mZfU^#@3k`SIE]1dm+87#q#0D;M[l@rL`*b|E3haGJy;PKr$6nvF[-d/ooi=uUxSY[x`v,74b[;4]gz74xnAB9HifQIb)3Wtxpt#?<6+Ko]HDdfv$~LsleRh>=pBPz7L%U01<YAJt?lhB$Z)|c@sq8P{Osp_J^}JpN[Ke")) else (if i < 131 then (W9061608.PackedNumerals.value ")kIEG3vqCs-R)Ii(,y@0&xF~UKYzQS]PsQ);4{dTHD5Tz5KuF-xVh^2&q.{Zj#xz[a&11_-ihhiaRlUHSZ*z>eB@/3.F[H0}g?x<i5OLF40A&hm7UQO8?8y19)<VvJN|M-o2['ZI}>rLXtWMrSv`%D`-=y*>f/v#@Py^9daS]`vWC5P<_h<>*MDwF{wgfOhSgn:'/wwwLp3UnExlddLVVx=DlFN*qGk;s]>>Ye)gv^<iy-kOFI2eue?'O[A.pr)]+}>Ym7^00`qai[SpijTkyK94^|uH+9gI=)kK##yIY+uLCnYrc[f%1K[:HZC") else (W9061608.PackedNumerals.value "$FWo^ys))w~<2X|m$L+W<T]q:/uRf#NF,D7%5gUm>#(AkT;uWt`.lC4@<UZQ]+F:ilR@OfNaF%)@](}($G3|@>rCMNutduy@vIVB{`s'#OX])oEwfwMQ9O)rph,NUmjL9v1WCUFSro%N*{_~D^+M&a9Aj|~/1{:i&CV5V>[WY3YlRwx^&Gq#svouOC(LNDC4}x`=u?TP$i)mz'ANmS2KC<LU]-Gb#sW(@/#l'nw_jH9tdW$CoK5UvyxakpOdm]_y[>{/k$*;/[X~p~DLK*t%;$hVnVAE_5$k:@:%i-abO}XM<YSfl]l<zN9l{E?"))) else (if i < 134 then (if i < 133 then (W9061608.PackedNumerals.value "8^Unj/cxka=PbEq9>3[r}#GxFi{_oNUK{)v1<bs;Lv,(Ku*2O?_QKcZ@/mg@-@]*fvt$ib1#0yn<x%I*N]:5:*Gs'Pwa]xGN||T**+cB4NmcUPV)BgOh)0DuHD9H*YqL%;VX<M*@r>#i'aO'./$PQQZ$ltMyV7>2>9(];V0{AbAGM'CH[Y]>h9)6NYBg&$[<bJf,/[BMcAiNO3:<uWv+95*[1V$s:1xLS)m&5>b+qn)x9rX$r%|z?6m,SmwlR7XA<?#^/1#Gktd^Iw+*lEg^d>kiNuxFXQeT$IYD]uJ;&WD94C}v&B=OYpX3_Y") else (W9061608.PackedNumerals.value "-_fXb%/Sx|?UEGMkaM~L*NZO3<(SBYhBHq|yz_J)/rY:%I<O5K%>su>kDHjAT(BKNB6p.p)PT'pa#SrpY6aNq]YoaTVOs9Evb}Jip,$AAhiii=Z4=|=gh7?=o9Tg7cO<}{t%cI2~^5RMg'gkR&==MX.N?1z]R8mGKDaN'2j,~pb&~N*f??rN)|]VjpiFoaZe$*kfI||LN0Y(}{D||4eBdotzax~=Y053t1dJPEH:){s9vM_dQTTw4d|PgRuy'Mhq2CjFF3JkG'1_2E[_<c38+#;M.OQ(h~hLs}Tf`*r:D&kE?isIis_7mwU^8Ul")) else (if i < 135 then (W9061608.PackedNumerals.value "%~L'=iM`MrIquMywXq9[8e>QTf[^^|7n?;xwFE,PuX7IdmGEHv=r)/V9dqKFe&`qln-_s[K%U7kZ3IjPVGs9){wbY#m:0Nx-gpycte]f.pM#dL2&K~cJ*BK(/5p&e3GPm^{H1$.:g8f`(TRUzCO9o,PK%d@[lfP]Z##joI$DNiEgiN=^]YD]nAZ|D;MqjddvG`Wb#&&LjV]I.BGCzvIs'34e3f0Tf&GP^&:|v;6v?/e#mcrp{L3+Zv-Id7HZv>|uIRFDLNA{WGV88Yr}@qt0V*@j8)F?*[UL+~cI^X0s^<VpyO:#'k:u&l2Z^J%") else (W9061608.PackedNumerals.value "3IO0{)p.eF_vB9a:B|F%%a9%D@+hKD,`zl><`B^KzwJAfF)NASW+A$_}dOV~?aL4V^.>Q(G[DmB^T`H2{$q6wJT%{K23F7tY:&#g0JGR~#Fk'[A[S]g_):7%]^:tfpC7PSYf'jKTGY0,$&mo82PP9`uxi?z+snTP1[e_bJ-y:2_TD='^nLjncW*Ea:#]UzLS885u3k.if,<D732{D]$i2_u>&q#$CDz/jbb$*]Vv`0}XKGJ#<CW10$1<f612F+Q^{I*IAp'ky;^yK%(f_ebkXy64:ay|?I_Fhwc7HU._RZam}_{Ip+WNl`S*1t"))))
private def t35 (i : Nat) : Nat := if i < 128 then t36 i else t37 i
private def t39 (i : Nat) : Nat := (if i < 139 then (if i < 137 then (W9061608.PackedNumerals.value "5s3i{Dw`5=fVvj,8sf:;4+D4s?emNe/Vi&~r(8aSsT_T(5*ch.(Fds{05H.e.T5&^A5CY^BNm_f;hs{;3}LH;:1PE2YP4O)5df{SlXk5$I1Wnv~>3|BjR5|eVyY]lWrQc`6Q'C7.v>3BYj&;IVwa54<kEz7NvT]}0;OyIN.]bhXa$w8mb'/#:)Y)%WUV+K.6j|cOlv,(M>`Y,VXf=+8K.Y-}C<'/^^Bp6AsN4n,,uA9987a^4.Z<B?q@I@o^5L:@`TY@$S..?xFL`9YmB0nqdr?H:OoY8T&'~ArLi/7>?D]WPMb/LkTllIC@KI") else (if i < 138 then (W9061608.PackedNumerals.value ")HwW=gQV:Ir0g%Rf.NDV=u?_X|1rdI-c2)/2Jo9ChAz'&}d@OR4|Vz~cn;S}zCwr.sx4^$Zcju;1}+v(=A7:(+In_;~i8{{2X`{$IJa2;n^Qx8~oCD[LpmmdqE^p{(b[1,)9=SIV.Q`>wZQRY.Q[%`M1x`kwY848E#5k*?dC1rik)VyS7ZpO9RsuV0O3<Oo`Izx4<A]l;IW`MHk0Cl_0zElxr;oeYtu`lFs}HYMph1`#?C-0X::qa[PhKkrM~7BeMmfTBhZ]qn)?:R;/}jlC,shRl4oqlNl'uri2A8cM4GU[(y<glF*n2Al`6|.") else (W9061608.PackedNumerals.value ".(i2q[LX3|zT<gBV6#jDX]2-e^1i6yR0n^G^u#J:fLv}haKsies1wuC'bcgPX:6*D~VnW*t&$bwanY'(#WJM5t<;u?L-0:'?sxat=)[e(^`FX8+cm=%@|1BTfTMvNBW?;Jc?=d=UNytM3^vMZe_H4p,<(qtkLgVs5kL+%U%{IHr?s8=^?r4.fEM3lMo:[~qXF~%BEnuG;+s%~W<b(Zdfsl+H_Ub*Qj)Xzvp:JDD/IjH<-PolSe-lcx/%pHdy'[fV%?jp>shTPKfZ^fI.fS9}k48Go1;C8QG*|wnLg.ic[mrJG'i>YYB($d#qcXX"))) else (if i < 141 then (if i < 140 then (W9061608.PackedNumerals.value "(9=~MH^9#wvGTKfP3h#%d?:,pI;@p`N$HG$=zH]ICIVA#9404O%DvngR&6`HnvW;j'N*)L--%V(i:te+3ae~1hH>0$W^soi>f^qfUN?$b/Y3#F1P4ZKGLV#Sx,j,G=E'9$P`N0g+bX(YEj={$(uL|`VY<CExTf#sG{:rYlsGx+n?@n7e:5C4jGb}mPK#4QGxH4Lyo`1ZJz{SUlc~RI*Y|(+0,fA.*QH^,sVb%8~&^AC~]Uh%Eu](t~/;ev%/{f&Xh6a)s8(AMv@v@l.pMj[@>ysL2tepEA>.Ia^SQuC0ln4%haE:-He@J?CdDna") else (W9061608.PackedNumerals.value "-6BLmAhK;X~%P3*GmFJZw>VZxp=hUP9$[1>)7|e>_RA005)`<0e$&^-A8jZ3IPf|uC(f30FYcYdH$wE>J:Hk&`G9Vo~*0q`73l5}Bfm9MM.bqG&#rXoY`)F.7'4u,[b5Kxm2^m,=aPR|NT/*?4G-2=?HMgo55AUr&{%4_[YAt16Wo(K_ofN?G2-XVs:%Z?Mc)PhQ+Qv78>m-Q+Cx3,f;Jg~UC@h24l8s%/'):C]xM)^+-Jy0Faq>J4nmw(&Pe+[qA,nm1Csw^&C&xdOcrjUy?Mkz5RKFr)b%&`MenxB[*EwN4h;9h${-#WLfoi)")) else (if i < 142 then (W9061608.PackedNumerals.value "&dQJ{ou{a7k%}^$_~[yVl:-e_5tm8xlAHEHD<kfGmmw}P5>,F@a?@s[mRt%SLHA+VA'O`W)T.i]Fav7=kOkmmU55yQ(kRb<@7^-N1LGp]1p0in^*N996dN_Ov2]K@uNwL8=Q2Noq_|um^=}/pe(+wN5|g[(hmpIY-$qc#9|1?({c0{.^zL(W-^]xCNH:3BvzjsL4xGP$$4bv'9j7LQ)-GtEYQNH,'8tk((R*ugN=yu6r+7y@`Z^[/dOL0u#3'1PueA'Yw^[s2r6(oAR,lmtQ1(Bg`vuMgZ@Q;f-'|U~#_f(r=@SrELL4_*RtreB") else (W9061608.PackedNumerals.value "(x6kAPl;z};&|)L2Cd4H,)nX(#I0U}_.O)a`nqJjK0O}VtoCk~D+/9;`pNrslr&_@RB*>]]OT=`+9/YRpk)B+y-.B463F=ET2ji1Xo&&b#a{&EH`duDf:_<*d4@xk?%42D8IZHUn5uXOPPMBR,2)y[{d_2</~I#&ntrUSF#B9Qe^BBqX@54EYhR.]D=KO>m*)|l$v]w#QG64Lm-XYtG|s:|Q1@?(q0Kofs&XP*?ebQA/%|10cf$ClnK]G@WHd?/`ZjZlu$Gk9jY+~enaN*aVkt8p-aWn#XJ']UZFl7ZVSrM_]|baTi-YF|g/mv)"))))
private def t40 (i : Nat) : Nat := (if i < 147 then (if i < 145 then (if i < 144 then (W9061608.PackedNumerals.value "7:}|#2dZHA:,O#i=wAG?zD8WCg.100hfZ#bWUz9chQvKv@a}'fUCov{{+.o]G/h}%cmSarrS*wEl{V>+p]i#qxaQ6nJjgh^+e|f;HsKEsm>4p&Q)G-u`z:J|OW[Hk8#7Z,a&=+ID`~U{@}hhjotSA{Y98h1T2-pbL3|TTHg/sR~rA`5M1LBqW_y=+m2V4ho[2[-BJ.?{F1cdV/yTD4c;hpe5a{'<25:gLFFsoK%kk%IMMpB9lZzYrEQ(EmY<dK[se_9sVq=>.0aB>/b2r|z)6R,|k8?)nw#a>Hj'(6^WgH6k,9j-LKfc[e9[59s") else (W9061608.PackedNumerals.value "$]Rj[T&/$wr|b:Qtk1Wh@8'0Bwu|0bE;n;7NF-MsL7_[4),5D@qJ>b'-oIQN;}(a[IZH7$*Vk3v-DoIXi]'uk6-lVV2ho:3*%gm-y&V#}3s2mz#T#nd,'H~1BD2~^C.H>_-&nDA_FLtBj&1Zk4OeDCr>:/gyC|Z}<<&HFyIN/Xt1pO2?`Sc+%vwRQ;n;40Z&2hj-Mt#Fp%w2QR|$IwDBfg&%[Z/dF%Rdp.GL<rsU>c31umV?21~ecC{}V90$+4G@bj@4uMh5TI0qp<;8Y5.,;`CtHnw.+2-9>Hcg$Hu-Gcjj,x<sd>%e]='Zv@0")) else (if i < 146 then (W9061608.PackedNumerals.value "6Y%=7gW}hkJbTs;0wQ<_n^CFPKki`44g;&eZ~Kq3hFct.sdiJ}<Lfpsk6NV^Q(D+IeC%>v}QHm&D7m[Pxo5%$bFDm5TQ#n;RB*oU0)>{e?]$-_eQ~z.)YSLCHTGfjb9'at,k}7[VMeC7(g8BpAc:R]f~YP,Rhdu#HuSi?e2{F#POXep)7Q2/NSQYANfcrCjOXSkh3z301a#OrNcjP.P~{$hl>YPKk~)d0$p|QS$?5XUyi;Fmtn90*=jWY+xOB;V_[jMHbcfZ+:/}KEmmhR|#oE.5[-qyv@-/V6++T;K*;Nq>c2x%&N}*Jl|.*tX") else (W9061608.PackedNumerals.value "4k@?(:5_,b2;#)XjD2M&z#R&{O:vO?:muy^7IXi;4G?A%@P37[tJ6%F?DU?Mn'C&/Gd+e~#BN-nJZ:lX2f`bCw5Nv`ynPd39):sDh@#+M1%9L*l..O5cy::4f~Qrl>OW@_Z]L.k.HOdyVI)@_CRU%kVbE*2H(#%.l*Xo},*oIiGFE[KQ3LeG=.H)Os,[~udmf]ZORDd(9fLtd9'eIVbM|kXGqm,e-rY7Kk=*ET@*d-)shK[P_.ud__X:QWhw=Iy+HdT?~O:tAvaRKpJjEN4Wci;04geX0OqgQ<>Sjty}:d$`X/+S~pM@uME6d,w"))) else (if i < 149 then (if i < 148 then (W9061608.PackedNumerals.value "(D=Me6)cVI>,[sSwtb?lc:-jf7%i/Blp,;j%U8$3-Srdk8hC5}qr9ySWz^EDS}ySm15S:izRirzBTUGWmnb=]7m]-/K6i%*d(dJ,Q[@u#~HxTazlZn4`RZf?Ta3]'><(6G>l&pPS)WbMZVJ:=jR-'_>e^uz2P6tyKl+[+9<U@>Xq7opfnvqx?rt7S+}vtvmV~NgpN.9@B@fd+cBB*DzAtuP`UP0qxH7$^.qA1m%;Graie*Qk{wc7ab~7AUYY9jQ%n,O~]9DN=~kP|t,)&I,%7J*<yfgg<_+#<Dq]2$.gGY35}*s~u'N0[N7F_He") else (W9061608.PackedNumerals.value "*ALl?wpt{Q>/1G&&mhRN`|K#kG-CtC;*{rg8HI2+821,&U/RHW?,DypVo.Kbl-@0}<H8EcF59~700Yt&Qv}}$*B}Z:hTa_IDM++IPIcA^PmHC/~%DysF6@N%-gqB(5('-RU$5UXKycok93l%-c3/9.~^&n)k:KPnaU7B?=*FfL}d|M+{9Oq=lnw9}lfHZQVcQy7*F{Ls3m]r$G~J4j';h@EPzJhoe]z=_9jyB'reaN@*(}RS+xFEFq~r5/Bt&<_QFp62,W;4a|TYqTX0XfC9NoYtvdr2buD>F@96YXH<+jx^-)R1(qo#p_&~H*^")) else (if i < 150 then (W9061608.PackedNumerals.value "W#?#8w?iIVy^3vChnJ##2S@}dAL&X2#+NZ&wOIV0U&ZO&#`5)[xrvS6r2g8;Z7@iet$|f,9#YxZoK1f;fn+Npa-c^0UX0XEy'=$?l0p{bxI+uxtC4Lg$[n0p*(CQ2IC2[+Tj&T&ykNM:zY1KKgV3zo@*%z.oshqix5c]NCdIz'x1G#IutPi<s.s7pg_[[JB0K?JpKxD5H(/w_l&0-.T9=Cb(b(,-;sj+O1N^{Ae+1NG(|@72O'?I_2XumFBj'+%_giTI/e]1V$rw{?#B#Mr0?u9k2wtS=0x^aV90X-[0u6Ecf{-L*)=0VN@sXn") else (W9061608.PackedNumerals.value "/t2DGE2NqGwS%B-CLfle.T~y}YM2S&1l~85B:jx(3Ca%eBlStLr>@;Jc8%(A0,yPYKgCdJZUl7';'Ewry>GISZ7p8_qiaqDnxI7H3~F(z6+;>G.QfkW99u1_mOk,9m9?ojewX;1W`4/&U*uyh}C112Y[y@0Y`c=V'3I]>2`zqcI^mRIbd;a-=(wGh@7d6T9,`[qH2~)*C^h/(FoPl3G~d}>5V]<Wo8=B;v5#v'aPXY]_o{d~-zd`zwmZVVN^O50=h^xxI^5-F2%xb8t(ef%8%`WY1U7(Ty{UHt@53@,^tR]kz-?5HoRA^z3vL5*"))))
private def t38 (i : Nat) : Nat := if i < 143 then t39 i else t40 i
private def t34 (i : Nat) : Nat := if i < 136 then t35 i else t38 i
private def t43 (i : Nat) : Nat := (if i < 154 then (if i < 152 then (W9061608.PackedNumerals.value "(uP8E+(D%_G.3^wbX3RE3Ndh[v/o)`#BY8ZqAjjr6^QPo|4F-9@yW9o4rHc1~g$]nDls>c7*YhMChhX7JVDn:bg~7D&3|~[Y%'n$4m/.+~)T}cdFvF/+ZlK-|d'K~g[p,:ONE_A):8hkB>5VS8[TYqY{A}X&{3R4=RG#E$kODJd8O?scaC{ZW9P$DZt`rMIM}>&SWqHqR4Rx1YmkAX13jn<1~buz-X$jdAA=reF;n5o6O?JcW3r*N'7GLtbEh4~{z621|}?JfUG{>2zP0J/bZg7B16A?0Z;Ro%d~KlW%&+48aLv37kQD:$1O)4>") else (if i < 153 then (W9061608.PackedNumerals.value "(Ls>0k95)00B#3'BE6YhM_7_})R@ws`VLsz$Ul?g}DNO,@6Fn&>xeVY042Q?=Vi^>ca^7iS%d`Zsph;=.C.ga$8b8z.k}-+}z5eLFcc?%DFB=e^zlY;>;mNuxawfgky[#tHJqa#c6h{V?Sywm>`Lik46c#RT$s{2mvvkaT(FULz[STirg.kbv0j2H`P{=^`2?Ca|{gTIAYGoEn|&$jR{7l1{<v8|Q<B6$$IgkYUvr3GgLPPX'TS;Mw2]lSze:afzm{F*>W>Rlq3*v3Q/>Zf^rKDNRrBI,1{wIhq]&c5RtNS(I,<l|+H{.CM[<&") else (W9061608.PackedNumerals.value "'ZjNST)0c5miJ<h2NVI15i:1*jXrx+qOD<^Nn*hI^Q5=[e*zTxUY>}?U6{aOPnUC6Jk-L5fW0[$dw>7AFHplwk1;D`+f.LjL1F8l+wAQ:@*UFR|)%Vx9Cf_053V>>LnZ*.Sca'/$^=uI%#Q>C'pILaG#L:c;x}82&fnvxPB?~7&rDhcQaF}xn)#Qi?:7ONf(uq=4rQ[lvQ/'Mb{QJk,OfUy)JBdy[9@GQA%{k%_62kwTta4Q4(C~;4)es%wQY|Z4Es06fS@`CY;W//Eye7dh<3YHj}0>{&L5$>C*)<XJ?L$@/6|N9W0`t^F/Z9g"))) else (if i < 156 then (if i < 155 then (W9061608.PackedNumerals.value "QwhDN{($J#e*e}iF=&9Bx|F]LYM4jPxX[Pu@J@qgOs<(oBJ,,'3@llM.k6&)o[[4sGe]o2a/kL5,#|8NcLjX4Xyf,{SxN%m+U5{duj*+-'nn]ph{(|tx4Zm;4eV^A?]>8ZD}pAd2e*3Y*<GtV;m~+8{[,xmz%cc@u)1.yPe8(-@`V$3S_ACgn8^SrK%1N%gSqAUM?$F%2CgKJbfpFAA(}goFvL|&vAIQ1;-UvC_n};OKyV1-HprZK<q8}6x8>kjb0bgqlc]1}>#G(LVGl5jbOjogpaT'uJ9hV3,z}A|BHLxww`BdM.^ccD5aYp") else (W9061608.PackedNumerals.value "/[:$nt%B',9.&#Je*NDN[DU3f2GDoV*nJ[_Ql:k#lx5cqhK2U+836z5#LY:Hbnu0I-&|IhRupeFhfHV~aJY-pK=TU|@E+<3[>4n]QH/]rp}^/|,(:V2X8~1tIC=N2jI9p%O/;sOik2Ms?RDBtn|M_U5G4Ss-/JGh6GaIYT)=4`'eQNBt_94k4S;k~qeJ'ssdS,1Uxvp=O}-]@;xOVzFoe?778;?Gy_B+^c:$2zLID'*(rnypW+hCQw{Y&j=lOPw%i#7`aa;u^u6uUcnlN.%}kD`^I;p||FU=Ez:wTo*1o.3bebe#Bh>&,+I$}n8")) else (if i < 157 then (W9061608.PackedNumerals.value "66(Uu-~'wEZ{WA@j_ObS&vTXAuFuukSf$=^y4Rq`2XT3';5j&Yu^e4OPKXzuE|%GKl`5~_7/Ou&[E$0~ZvM2:EK3P-sHuC)+J4K9FvQ224ZzP8HFP9e{,wxZu86aaKbTV5GX&VT;%kk5Ytw8NzOrN$<v|8;0O<-INjy'~Py/x%Xg9v'{*Kn]@HgE:&W9:}sDgUb&Z`I'[A7Q8V@b9E]w;(@'0|dwyC-Dk>|E$B/<s9,%L$QP%A&mm?6T{z'BW,FJ_7Z#QNo2nl|vvj^>ln(rI,`]hC>[v07'Gsgqrerzq~}:74?V@+?i%/HL*Ew") else (W9061608.PackedNumerals.value "%yIF*4@iVo_<SBoP'r`5}L~RU<Li(G#YWp=u:.Nr<|`8>x-/%Tl@IW24,JYU,.%/LQU3kmK5oF.3gQR)EDEC6Gt3J)}`.sd/^V#LXpeDjV{UE<X&32M<7YLVgo,AU<OCF#5SP22{5tntb(8,8gl+10W=z|Pd$9EC%aK)>Wasv=xKhNEQT{X4JClHSt3Vu(tML%BJrN{$F|Z/*[Xs^wBBU9zXUh`.r=6RX4u9Um?U1e#[.wdK(x#7d'odN+?TNrn]izGnR6ys6+%m>l'/qGH{#.pxtG4hnbYslvUJ2cK{/8$zLfWDy0YU4Efjn1V"))))
private def t44 (i : Nat) : Nat := (if i < 162 then (if i < 160 then (if i < 159 then (W9061608.PackedNumerals.value "5)1Fu8w)GKMT_hdPj3R%Kw8^l-=hyJU>2XX#_&hexJrH/uqj$eL~8aA.[|QRjmTJc'dV>Ywq)LnxVWSSF)|C1|G6vQpYlfOvir2r;EzzQ#9Au-zhrRl@N^d?,LTr8kp)vjv=Dauy[tsQ:M^'%qeKvxGF;TrLq<Zo5c)PpOAj;M&?}ARy:|mXhq9bB#(.02vVvjc=@lf5hs'V2eMT:'_3oVZ_7RyG_lduCZ14-wUPB%(smLrQ{DX:s7yr3P/h1p^hB#6v6xPbA,7K:prL4B?Fhkelz7o7-z=h1VD(3;WXo/%=?wf;BfVq,;WLT$P") else (W9061608.PackedNumerals.value ")%K^7n|Vs}D:t7^B#P03yB.%ey#uEq:ndd+<;zmIyC10Hq-0eadXb(8Hn)TrtJ5{P?)Yij2%MXlLQz4<9&LySmRW}5$PuxD8KlGPQjgjGzO:2WfhMu?77V|L.iKp6D.'F8w$u|RBP`mcj})(>)A(Z@fp4&gOP]~3K^Pt-IFsQP@$mu4kDTtD&l%BK|FJ^@UsA{lTTxIG&un|M2NR7w(lS^f19<v?3eqXOU(bZ&Nk6ot)[eI`4tM2o@R'_A=_zNE*zQNWmyE+&eZ[Wa;-FJp/K2-tj8$/avMFyG/Zytj+Xk8@wY}bLG6%FaE1f1u")) else (if i < 161 then (W9061608.PackedNumerals.value ")'SZ>jPlf_x;=)GI#b?[-*Y{NK#GmM=2WZ?-O+J_o.rmO7sC^~2841v5mBcVfp/`[){VF_7-?JYhpJz}s?rd|w@,:Ap:zY0iLUg_Mq]q=r>=~w5,r6Tpe'(i}Ukd(mK1AG)hc{#75(%?Er3&98~4mVDX*s>5B4%=:d|7<>+#+1`i:swUS_MAx-AW0Gtsm=6pTt1{1Nx$U_`&E5cO;Yjl3A?Y%bz>lr'hW(+Dn1sdKSFC(DO{e_mvzHHQHu)La@z0Xy}hdEzr)-:ZH=K=WS?LUpTP]&*ev2'X]r{Ajk8Jcl1wwq$w/nh|3=^sc0D") else (W9061608.PackedNumerals.value "6*ezUh4ZkkhQ]hcZEwCe<E7Jh'Jt7cuQa/<I3@MB$7%WyrrNh#LdzX`KMD`mZW=S#O&w$AeF,y4#F6<GFJDIeha8BS*l&Qye>;~QnxXg{i1&Qt#.>w{|%hI<jK.vh,%C`/z1QzQZ-v)hpX#;}ZMYf:]v)^}Zz_gQA]l-A8jmh=UfN43aXK[|G'36>L]~Kjssu1~2wOe}<mT19TnK%?l@3[a|gdxL9NHOew,9APz5IK<DcW1O+RN4'RJaN+m)k`Sg.1B}lHjk{_}n2hb}z_XH<K(3U[WrSBw_ZLaHVC=yv]]t3&lm^5qC~*bvoK^"))) else (if i < 164 then (if i < 163 then (W9061608.PackedNumerals.value "&6fXp=:b|+m4_?}>t#U)f+;dGz@=^x$t{H1Yf.)},ZWps(mo~2ARc6@7;A&-;:/%,.;VR%eo&*Or;@4><m4k|yr=2VM:{xBeN[A=kejTc=t}oE:-D2[+x^J^U:ev`dPu#eHDP/rD&(6+,Lx[GskBu14Q-+tLimBdn1%zOk~.6NjRd0cI]W4`?mb^I8=k$'OFz,c^WS){_6sLLM&h_AN$hBFoNSW$$j~34a=guIbYo)J*FcXmEk}6&puCyA)%u=:*Ga@Jg%hXZDiOx_?g1v~KDl6Cg`jiKEsd`>y;9[nR1[z^T6@PGjxW{I-`McQ") else (W9061608.PackedNumerals.value "5Lnz8;@fTi9eXwxV^Cq&4b#<QAtFLR4Np@S8O.m_-JR]99*rrjL7p-vJBI+,ovT7EuFal*Nrh8ED0Vh){wb}0=h45nN@ynJzY40Y$,4F3zVkr.aM7ef8zOXH,Wl,qP`=%]#+*xdKsTYPrEky8I[/Kt&eanaK#K_61M/-SX)vZH}/uvHt'4[M[~)6HyC7Y[/_{Oz]PECM>__oUBT83m[_l3.UbY}f/|sp(O~ynEJumHF8~Q|1%]@%~]3.Yv8|#6U]N{b;wru`,L7o#,5g{<b:'g;Ygzj>ocx]z2b[76gJQ[T-#&JvO)uPZ`XX<Mt")) else (if i < 165 then (W9061608.PackedNumerals.value "5,~L2hvq$:Vbw)L0E/ZFfiKMl#76PIS`pl+S`AFNk?dKzVK>5tZq^-V78d@+QRvTIDqG7qRl1E~CiXX33VR9g[C:%eCB)BrE;IfbtjVt)Q=p_F}C|^WqP<9;Oi_EQ<l{alB-t{j$XJP3n6Ykp=R#_94F4*&-pte]~5:#zz4ou|Xu9:MI~(H_q1*]SVJP9#~US->|2v6Y]c?$RfvRf9Z^PA&rnWiOD_'.e'l7OlH24>2@8p*&|+'::dE?N4,Mr4[^?A+)7{J8.B5;(;%7dec16k/gF`te'n)~HBqsVTJ%8-Rst853k?woT3E%E/G") else (W9061608.PackedNumerals.value "2v`OEf$*)7>y*Q#((R`zCtl9<_q|VlMf|nKhs/o7c9B8c$b7I#w$DGt$M0^lx@2h|,{;E_SbTf10Q#&Hk0&nE~43s5%}3`Af.Z^[w5WDmS>q,uOo3O:I=(J73cjWw&}%aK/mseq&6jQde5R/si;TEsx@e7A5*[0=e{mf?*+bki<s)M^0b^x>kUq,PG=<m}JOGlDdMt5I9'2die{Ofzc@k;zk#Ow{gA9LFn%OC#I/)_E0Px)Wd4k<C+-8mL|`UOKD%yf}BZC2DsZ6BN/A-w@%jn6oFgR~Z<>1%WwoOX~2:I.uZ&u3JnaTF/o?0m6"))))
private def t42 (i : Nat) : Nat := if i < 158 then t43 i else t44 i
private def t46 (i : Nat) : Nat := (if i < 170 then (if i < 168 then (if i < 167 then (W9061608.PackedNumerals.value "6A7NsP72G~Y}AKBe7>$'H%2F6L0/,x;V<RKN/|CnIr~>+@:AcrG6e+$}j}wvIO1|kBP6u_VAFNpW~2%gzhRWj?dc[Vmf=H'4n|SI,1;9'oQeTKl>H=cqG1.TfrOVad(.AlTX7}x>W''{Y=X-wU#9ks.#[R7m3pw#|<RSVO/sZ,v+>2X4(~)bI2@d?)s2}yAc/mVysrwuD7<A95lTX/*2sf9~<*|]LDMZO~dr#>l)I_iTg7&X^)rWV0AgFhk(r^;Nq-]jpn(C;tGv7v|C|{P{xdZ{%o?*]UX|&SO('{)+Y{y{/}USBJyuYvA8bc") else (W9061608.PackedNumerals.value ",Zl]6B(;D?8RlkQ9e9i-X(]a20jN&077aDFI`c|[3h^~18S{2,QPX:l^LZb@O`CMe<_71uM#4N(*~:tXQ>AC$Kvi4<;qY.tUWk:RkFIa*wRyN*MVl3#JLJC/B,a0[vU(#z2[4]Dv1Utq7@Y;L9l*kcLSnCn9J@o2h#DXL0$~d7el0?~/k5rue<EX.+)%0vwK0D2)6/9xK=t_J#e4HL<Hf3qK8w^3rK,d/Hn|=kRb+yQLL:W(JU@rkK~I-'8Ioc*OY5%?-RMFE6SE]6QtJur,G0H8tQ?l2wv4htU2,S#'ajmSfr;?T6#~a^5XhwM")) else (if i < 169 then (W9061608.PackedNumerals.value "'{kUfipF7]^>YLnbn;?_5#%AIVvzsx0|JDP$:8u)kiXCQ0@qM/x3Yw%Ec#[L>/|g_i`c(k}LhvkG7old$Q'Bxo;+01c^EaZ@Ico9'0F6juvE>e//8$mxip`w@AWe88g:q1`g+3Bg>U8i1~0reunAkG}:)geh5f(9(2uQ(nRFrV<0g4k$N7]R,O##'[`xPw6?}e?#1VWk0])Lw3Q]8T>LU<m^=NWI;sar{1QQ/09J&7<cb<l^/pF5,Y[8Y{'-Pl6Zg]QeiF*H1*i#ZIq&5jVcuLh$pX=Ns/sB0kH:nRfz*N5]MB}6;BPaf5rq&Aq") else (W9061608.PackedNumerals.value "84%9LLNdEc9[dcxWj(/@GlJPIH1p7-$NU6#S1cyd]9Bv'$d5X^IrolHY0,U~s<4c:uFn(s3l<Ay3^1ookYZMW:$]LYJ2Zf+m0tlUEP[AO=t':I$pG1%hkRRXDvU}3pSeo^p:>k)fg`}DgZ?.}b~`QGPg$lH[DVL7AMLE{7'#vmm4)qQBK`DTe<cg#{u43)::q#At7387{2>:p$4U{E.KORVpUgTRt,Nc{Tz0?+[KaA4{R}RlUb=rC`CDu3ov&Rei[]T00%P7i/L)k)UTA,LhjRi4fM@0dn=i*<Io~k'u+k`@iE^(d^~[IQ3CdEb"))) else (if i < 172 then (if i < 171 then (W9061608.PackedNumerals.value "1T%xjU>f@|]t})nPK'jC[1Aa28l%3[/&S(a6l>}um87V`_^ymR|1FF4)f?Ln.bUqz/6[>J<b2N.ApPYvP%48on49Xo~0%I^/,IoFj_r^rbfVW?|Bso`SmVx47@dRd)1jh'e)Q>+12M.3P+wwPj7*=+$ea'Qo@AaGsFtZeY`:4toxe#9{uYTB;Fg-fAe*ykA'Uat*F,&]:m'TH(XlN%8=uvNGTr[I0$vMb`u*SlD{B,W]OZKPm>EuV@7j:`>gxm|PCo]ys:z|#`G92N&m[3khfhk/v*P|re7:dD{7^'eGrVK%M9bf8F'8DMVs<SL") else (W9061608.PackedNumerals.value "*&+`aNx2h=r<}>VJwCH|/pJGL;K?vbfGr5I:,PTYDL'0sB}vESXIRoQVM?naHiC5@KuK&tV'fN~tFdNz[Bww0NN^J^OM9Raxddy^&Q?r4@VDsaRtWNG+[6<ul(QbOUxx`wAgTC@0gX63$V)@uDFBaGcG|RP*'HH,m|Yg%kD|W_%-])sP,91`r$q9xayoY=]V.X[fq.xi^I5e6Z~l^^P,]b*19PaUUuvtaf%F`<+FWog:]:{yJ,yWao)B@g?z6H,RzbiT*Tl@v@X(md0)0HQqD9D9^^O'vl>#d1^/)?hnZfZ~Tk<^:5OK%4d,L$d")) else (if i < 173 then (W9061608.PackedNumerals.value "pIh/?.oe>P);&fN-?1NbT};H(iy/]g9$jmzloWP5F=jvp*EIv/v=)|88%rhg()H6D~6l;H|SK)Vt...*.DcU>rv}86'teQ%O/Q{p{{bSI:;^G<2?]GTlrMjjLCQB1v])v*/cqX^kis*4m<;''}yfS2@#=WS2aR?a}uBtIPrW6l,|)KnW6+oEC$e'_y-H)U[>|3vLN'c(3QEyQ9kWYw7.=k@YjZ~1AxT}cU[#dZ4+8tmqV`fWB)[N^dM0`eE%F,Lj'Es$$^*Ch-W7a='XSbsRo:m&2b`MKoo}-jGe@?_Z}TR^C+<X#vRQ5o;r|S") else (W9061608.PackedNumerals.value ",i+-f&)d9VGh.2eqe5Td=T6}0SAx[znHIdPe~kM%E^Q<kM58e}14[IY)<WC$ZY>%cfy^N'lOnP>llo?pNpls`h%=A6O$4(a-ixnS@SJJklN0l40HJ?Y6M,Pz_MQmS`DUt;g[.4d%z$ftY<t<yB-g|>f~xxes>DIw`&[SHA7QUr6y|zBbwk)d13o@BokVZ):=u}<Y6LDdA446?s]=wXsdfZ:%CO#~Uhjq),|)Bwg8WNBi^l7J;oRkAwqW3'?bTM4_f~wWj5gSE?(}+mp??r&d[BCf80yg$qw7KL,.Znu.XoGLn8&g8f9ly4}yaG"))))
private def t47 (i : Nat) : Nat := (if i < 178 then (if i < 176 then (if i < 175 then (W9061608.PackedNumerals.value "12B'hssvAc^W*1x64TavmXQu7Yt56iKWL&+IkvDqW^AC$uF[X_4_6SGkaECz/&VYyGZ>US;'TD#P8cEZ8KUYXtf.S|I~)j&bca5CPVWyK%nS6uFDe:~z4#WF]p`q@I*85D9#PDI;|=#a,niX5zB,(Q-AHj55Or?,dTcO?Mu96mV0RN*4ac~=bQYT&'O_DWr4Q;IqZMEL{O.?CYF+QH;MIfRCSgWfeNp%SEg5FF^h]'4)Inn5xWiHpDyvT3h)8f8k8QOS=$,'4#3685&s@4yLp|OlJFTst^})HMBHsCg6;[H02[=N@Gs}C%vhSON") else (W9061608.PackedNumerals.value "$%%E|{56u&8F*:*E]60%U82B=up7K).+g#j/G~s-(Xs,+PyG<(,b`dh?k@#0[3#@NyU3<h/oqN6xLaE.F@?c[vIcJr(T6wRdlyrDI[R~Np}Lk^LY-0h8C|O<mk/_3bcvixtg>cbve=#K+(ovhI*7@i>9Xhzp2/m;er4'SXFOUVF;;*T,hZ6Mh%Bb6Z5E8R3gL1.lvAY?h5T9/IBkWp@yi_)/]UTCO0s;Ohmoj#Fz=#X#;~U.K`Bm.-ir&]j;EWnT/#]ne1`^taAqkl6cJbR6B;HFDRM|Y%J=vQR$Q9CrUo+e8|z(nB'^5YijSA9")) else (if i < 177 then (W9061608.PackedNumerals.value "(t#y=$>A~vn`U)9AQK}Rm-u]p^L~f,;.$3bX3Llr6rn|Lu~#(Z8P$>EU;W.'+HYFk#-.l;Q33VWJEG_gIro}ecRXp3LGi->mNQ6h/&O5b]6'NVPvWBmf>r@6oa=N3J~3L.=nfTK8v..XzOq5Hkx@I:tA>;@-gNIMbdBATPky1kY<r>G-2_0jSUS,`+^179j%YWQCu0{pOMU&8D'giII.2vSLo0{QWwQoqKl%({#<9$KI5Y3&4e##J|r{9gdZYzOr2r@aJFm*aw;zQLj3Tvk2Sbt9]o--I]MBK>&;.K_bz0Zq79lc~I$#v.DtG=a") else (W9061608.PackedNumerals.value "8h]mP~k6_`n<ZV^C1<q/NCRo]pn&}&Z);tXYk18b4oQu5,|}>j6mV>Qd>znes[gsH4vu(CfZ)5/C:cjk`a$qLeOsb?I)YfX@}|_n*3:,-}L@%6~w66KpKW4nA+uqSCzX*OQW^3cX{vL{|679.Y0MEk_*v_+(L~;*Rgv[Sya0|9`[zTK#@n19UL.B-n2sg6nhDH)T2-C&B'M[3+9='{*=N;6?4@Na;R19oprbvv4.#Y]E>fA>J_XU%c/(BDHy0'`,DmflsHs:/2Nh55_T,XkoKOa(C[VB;aIo5eb_+PR;s{1C>r1=H{Bw])k}~vw"))) else (if i < 180 then (if i < 179 then (W9061608.PackedNumerals.value "*P/l4(Ei@4tWG+*8*UjMbRpQ>9z90L`dBIw_n=P/H>H#ys005DF{/w>`VZ=:@ssfBuTk%H;oIgy}<@%E/[zJ2^Gp6gnRLgk|6W^guM,HkaOjDLd/l(?nI%lfX7'#d|a~n|42W}G$+8_P}Vh@E8HHV^.;/%,}L+E7r+PD#R?UhVw-e:al*mypMehLa1%~3)`J2-&yu|N83E_Zp,fjAg/)3.5Vxat=Tfd@uQc(}e,jQa(s@d%/B8{AG1ukt:KIoeqZ&nxYKP;5U:YShwOmR?iOn_LCp97T52E6w;:(5f*=z:=dYZn}CF>In#MyWFX") else (W9061608.PackedNumerals.value "5%Lvga0S?{mj|+2i<%zIO|lXjZY<_l87B(u:p'>3UduSuhQg@YCh(Se5RpRUZ=wNI]eQ@(i;S<~=nw.F2|:c>L]4Yu?q02j'60;-PL);]9ZTT'l+w811KDzY,Ei@$D9rN}Em,as-IiML<0_r;M<N@>O#}mrgOsDJ~5szvo6cZl.~uGS]~hA,@B48R/qVivsQ&m9Mg,bCQ5LmWpB~eb_|zXdIB-BMq?`}Jrr+8GNm^fc?0)GaG2vCd8ACHSXOMjaVu[~MK/nMUyE~Qh~{`;V(>6mzU@OXzEK]_rdNQqP:Ip|>$UfCXyetCk,iXX#")) else (if i < 181 then (W9061608.PackedNumerals.value ",)HTsCILX}]YQ#sf1E17=7r[`fzzA+7~qGr08r^0;367lMPT(*bxoC~/E66^laRb?Lj|G:]MANdUX$eQMPkj{0T]&^9oc;{oZhaz]T9`_j*Wx*]BxXq8Rk)V1VvnS2kh,9VKIgi@l/ACp_qN*{c:@;+sYNIYtxXNP&_.(?3{1elrqynU(ke.$-U0Mx8#NaOxrxr](=xZWIPMn6<bz,`(O+U<1ptSeVkO)PLJ*^/St#e6w+HqP@#`S,`WM#Ru>%zJ2FvDPtd|}_,mWuKExhY`?0K.|S{OTejjF653L@KJpdM.2]BA_'p&-TSfrMw") else (W9061608.PackedNumerals.value "1Hmo3w>=M%IKh&K12ww}E`,Dx?9p+rF[W'O9:G/ht8H2dH/j~Rz7Px;7IFy6wj'njnef0&e43b{Qi:v{SZqCA7+,z$(.L_%sDZz0y*w:Q8g)2(2'%ryZQ=BX*O)&Y'Cu%`FbN>D5AGm7R1ms2RTT0h1riweYjC<YuiSFK#uiFvjY|`]P)[e`B-r]nS_i~Ohsua_@Z'AU1rr]@dqyok41Wmjxbi0SfXP0F_w^/oX9#r^=2#]BxF^R=$HS9@2(}ch{M[|f[;>lo$bY/09EDAo#d12o?XB/IgsN;9xRL*IYFqb)SzW{k/$MAv1;N{c"))))
private def t45 (i : Nat) : Nat := if i < 174 then t46 i else t47 i
private def t41 (i : Nat) : Nat := if i < 166 then t42 i else t45 i
private def t33 (i : Nat) : Nat := if i < 151 then t34 i else t41 i
private def t51 (i : Nat) : Nat := (if i < 185 then (if i < 183 then (W9061608.PackedNumerals.value "+q~7Q:_I1_f@v/r8}v1Zxz2BP@nNoB:`)1j*6W@}k0;ih<CCd:g5&F7D`1E9dl}NO_>,wiMT{{/:gAF--3Wk18JZB/,qBnEG]$7Hob/g)#Pw`~c~l0mz8`z]D)10z)S0.O6/z(T):#`cb8)a=u6_kd>}24.A_f#/{>l^JdLL2Befa0ef=xT9hPcnAr&`#~d{Zm_HYlaSoM9A[d;W]KbITvub7^%}MeVi6`^hL_rt*G/t9he2e8bY,<^kB6LhM*H%S[orFd:/cB]Du)|+MCy.er<[[:hx7Oin.j~`:xsf0WtNQ9AJ`G2`*|6@Ah-") else (if i < 184 then (W9061608.PackedNumerals.value "t#,+dz4hU&AITxC~W}%pCfn5*xlWKIKovq`/4mFA>$k7SN,cBsdA@Tx(FATKjY~V~S9AL|%.>XCD*D0r0b66Z/4>O-RNIWgxh0@I/e_t4nZyB2c3b]FbnF-swWy|MVfNxx'pVMnc;]2KX22LR6[u:Ic*r0EUX=>oPOszeDRi8Xlfdgelz>>^XOlX3+3B?y=D8GjkUD'HNxZes(>W7(b/u^:Mu}LTOnG-@Wp8Vr&DJY98G}67GE2-o{#(9J>3f<UFo&(;PJ|,a^?iEfiJkF`tBrU&Km*tM~EeX8,+sSEl<mk.90f/T#03X'D6ra") else (W9061608.PackedNumerals.value "5T{@^<,1UEy'rVdz.*SQIVx0^+/ZM@/)q>*j~QGuofP6MDjjI}YQa3,2C7S{)#7hD&}9;sIwJTQ-*$z{Ap$tYq2s@Poj?wn?sAdv$K=X+x??mJu(dq4G_I${k~uTD)[586,}=?*A5J4vl'D._QM,mf5zWh@{N^C#@5-t|/kgdy(-r|44:_y<culNFx*N/LT$H@uC{)MbkaDkPms&1N;8Zd%Lkcd9__`|;m?@/Sz$??6DUsS2RcJvmDpuD+Soo*caBXqT05Ek]KI^0g*CZC.tR`err3=H+<K'Gf}Rn|p0h;IQ:m@:`QtOKVpPL-4"))) else (if i < 187 then (if i < 186 then (W9061608.PackedNumerals.value "-<Hd2QhQRX^S)V2uoF=1dzArm~/V^bx?A%xS'yj+6;IGqScNSr|dUyn0rll,('bw)UyMt'kV*ikTiwz+P)i~&t0yCp61$gz{VarUT`uPJ9C([L<;[_/5B>1D:vqQWmwl2{zX{*$~y50L0$J[O5)/'L7|x%6~:xFa>2plkh(2z&wByp7e,l,v_m&~@~anp|(kS]iFjedOnNeZ1lE{aWd[u64fuC19FX/lm%yT[~H,1]7gvbtA)K[?,+Y)0w)A(ri^n$=in4:V&j'nX{yWl=BToS=tf&S#({<@7W_TQ-upKbhCGFIQy%D0n>I1<K?") else (W9061608.PackedNumerals.value "6xg[J0HVj?g{FL8pcR:8B'eCOJy?n&Am+ck+sb+qLVQJCT9n_y(#Lq[OQ_toR{X#$5q'U-YP&tSk+Q&(EbjoPxBEpinL@@*WQ*4)TytzII73iPGa_AWSoFeAzQ,PP7~}BjT>OR7b7f+pZX{$jFg9&j9uD2n]7$aE/c]EYRKksxOEuwKbUIg(U).9j(9[WZ|Uh+:rW%q|Y$)QmH/uSAAb*6Ns7R]<'Be3CR|cqCos=:<[0U%q)35aaKb;yk1j08}&*EMVC$65?)Pj#W%h1:I11Wn}GUJJB#e>`>o1=B;f$H`Ug9TUODFZ6e$~8Z")) else (if i < 188 then (W9061608.PackedNumerals.value "5)tsI8SXU5Vv@]7LBVn^c,,@Yh[EcI3h6c0<)WR3UNsi-zLT+{ajT0n[p{WJD#Ue2=w<Y.mPwM/^k1-Uu-gY7E'`Cq=GDI'#:g<jsLmh'kEZ5{=-p_7?iJiSqi)w#NktWj1&]Cse2tY`|NbdG&~D(6olo0}oJ&p=Py.`OoM3z7m'(D5F/ua/+l:~%jgZ(6ggE'l`B/>IU)|s;<_;Mx9}B-*A75,hE0Fw<KL|Z^muH@tY27.XT]?=U2jb?j-Md,2LjB'H4#Ew9LmS:e;Gj7k/:FdOtQf[cm~q_F|QXB}r|aj>@[s&P&~U~flD6I-") else (W9061608.PackedNumerals.value "w~T.}=*/JzjtIj)>HQ<W|c(n`|t;Q#OK8O//q9RM+fih,qw[ik=//{x8I?cIP],lVR.waEb81IQN{~~W+.8qAV{~$yX1Q&S0FGm%4G{90C[TLAJm1`vh-_S]zhct)`Wwww=Ut.{-z/F~Bb;A}2gMr+/J53PnnAUB3,^uZ^&M-9Z}.4,|De`:rF@GCYjBRVS#og8{ZJ1r}L*Qy/;),mIF2=.Z#-qaQSiV]@<uFjSq@9TuqyC^x1jq4uK4}$12wkK8Bv%%V`O<x?gpI&,a=3&wD{^x;1{`w1vB'?9Fb9P$J/,q)IMV.R=q;:KD%+"))))
private def t52 (i : Nat) : Nat := (if i < 193 then (if i < 191 then (if i < 190 then (W9061608.PackedNumerals.value "'ZdDshMn4)]35[,Pv?@cOU)sVAo'fZ'@+#Z7LBoF'T&2W[jv}{vbkcDM@9.m'i5^6v}$}dxg';1NHKTtXt0s$)5sw%^Aa?USFst>Bq+awi<9k/5D|kk3TVN_OikO#2ercbFk57b_~>BPb{+PCnw,(*ux@p^iUU&sXua_<+B<`G<'QPG0a'jhbhEwxu-4^DpLRgXxfs/2Y6U6*.>P`bnx%wS%KgYBs1Uyp;vxp.S=|zGDoV9.;)ynqn3mG6P3j9.kjfqnHNocts-0hrNZLwb)990R~7fKn>Emi,.,}McAXvjVK0,?GKGLU8MqF~|") else (W9061608.PackedNumerals.value "$T:F5rpL`=?&-DF[Hg97ya~>W}IhY$KrEfgHt5TX-RP~dy0l:JNWcd+_@f<Ns`91UtR%.PHF5x>_4_}t_p-Ub+6G}8zC8P-b.Sz}yu{pe;Sv)E$W_2G5dVbP~yR2fNB<0gS.RN(JdSa-fvPEFJ+Ql.6MGULyH/9cDj%YLKiNyCc5p&]ePxkPi?uQjskBQz~AA{z:T_skQ8?PQ6=JdvptFo1vAt(I#aqFkC96'Dm(OjJrT*4^xZ?/_ys(7sV<j5>Eq2-k9uDI$[.j/~^7WE#USEkX?,{GWf(*iJOm0+~95Y^^3YoMUfe&X'<t-=T")) else (if i < 192 then (W9061608.PackedNumerals.value "i*Gf3zaqT&5(0??3&xeuiEf+X_#i@Epl:[Fl@[XOeoLoZD[7av2#*P4n5ZAw[GI.8M]Nd%AKrVSK;Tc435/DyJc]@JN7A6DxNhZeioNnS8|;k[^AW0BbXr@@U2SZ[=J}l^M%/0Axiy.LD|blS4Vae^:-x4uD0J1_]G:c>oDvk*h=n`IbdwLmNrLT`%][V<p2l,FVD]=,(h]j^W%RVP'y9PQGgs&-6cI+`ln[Js{<UC0y,C[6_f[y53tcq*}{,=dX}5[=gi5se.]Hy/)fq|gjJxkOFh$0.XMfs47q+oBBH94IoyWwg#eM=js4dx") else (W9061608.PackedNumerals.value "*T`CBJKRG>34:b}N~M=FkO/r*@}NEcJjmAH=shEWw,=`gx+I(|;}?'G-e9Kb#6['n~wYZ;24,0aLtOA*9VCs_w8,ZoUPo9Pe;N7>~6Im0RMJ1K@-s)]MT%PtQajRk,#Ph}z{E&H#P(J'0I%c]S`_Rj$1GS@;_5]RGM3BVTnz(]E3>T|mijD'6Z:l~I|vKCm*E<T;FP-&p^$)nz)'cF{mG[Y3I#+J}`Lk`PxQf5+gw@hf~/K2~cAZ1g-^<*95+6/5i3^h-:GIH'hanGYBnVdr+1>paAC}6cQAr_Z,eLz2-kC+|]%(X~9+Nm=bYgj"))) else (if i < 195 then (if i < 194 then (W9061608.PackedNumerals.value "-=8pQX*3SoMD2h]ABO:Dulg1k#N5|9+=A~po`LX`x991.##:Gh=YS6C^6F1N>YfNz~i/tJh84P{?c8Fbh^sa1ZmO15kyLv${A{6N/6gd5rZp;b~[Os6z%%fWF@>)_2KL4PN?4U~Y=wM>z#C]Fm7f>si8|oe,RH$IP}~{P;?vEzsqhXw/r.vQ^3cC^PO^&R%a][Ujn{JBIdcvq/cVh~@aG::y;5J?JVnbfQd}AGSA1>8Ye=P]e<~<|'z4|y0:.@'/*1;;YT|ae)XfZe5O#C.ije}c^vmq|jUpY;6theU<8*E|#8{BTKU^s<J[LG-") else (W9061608.PackedNumerals.value "'Xsk,^H.9z|sEu++:I:h4.ug*e;N#:gEOoBJL:>,T@O|$jOH*Iiw4gcEj8^x~<7+o{U}lAs)Y%t(.>kSmjrV.Kh]|pUw<g,K;foaobZ`fgy@Aj50^7Z:uNmGMn0&J%%G@MY>BU'K|k0=9ou8'|R5dA#D|D2oI]O4emi&922r^^Ce4FLf&f]Tych^@|ZIf+jqsL2yN4ygjcGp;'dT'@TV-<U(&#.]~Ii|>Qvp|]puC(r;FJCgd,2IRf/1<c]eq>J9{Rr67<`>G9`@@2l=p(xr7,8a1SvrPNAf=g[T@n4;hm*)k$+oRJ3J&>ZmpU~")) else (if i < 196 then (W9061608.PackedNumerals.value "$_8XH..m[6XBC51Z--$vS7~{]zrK2os4RP(ekDxOtO>[Jx:P/MV;m6Rq$V6&G2dnO;R/h?SW2XF`Nzx>bcOyvY^8.)n4^Qs=ddVRI(fe3-){d|u#r|;`B+mJgGleuAO<5&RuJ520i1%W#dH:<UyL7GW%b$d2$wffK[|V8~~cj'C9wd^MmsM_S|a[VvJ%chQu~HB6fMrcKD7H+q3Ifa3=?i_++gL[>/1IT'hoRk}E|na8'>6n6QU%E/AWw/rS+V])09@$::-cv|HS8|k4Ffl0A}X&C:oPkE#%*)vs[0mAI96v&IR4#]1SX23q3|j") else (W9061608.PackedNumerals.value "1j:pFhAbIZle2^Q=^2Xl+csLZX_DWI'e8bygzRh<W9/uzJNT?4PVKvVjN[0F:O:{Ao':PE6^.%5Z.rghsq7{9G)?1dcL;&}>+fwFX4QJl7/]iXSZDk)')g9Z~M0HDTxKF/+NsfGJv9`E(33'TGArezv</2O<]kaaiijx0zs8g({[Wn4lHZy.j?DrG$rfTJAx8`?W;>V@zoqF|b=inY0Mf<L+GNKCp&lM9O9DXmFyMHWoYDU8%-UX#Ts924ikQc{2]Mx<5tnmrBQ0.},3PYl%&bY?'da3k[fYJ.}ouw'DeE+:EXr$?D8g0syx2EK"))))
private def t50 (i : Nat) : Nat := if i < 189 then t51 i else t52 i
private def t54 (i : Nat) : Nat := (if i < 200 then (if i < 198 then (W9061608.PackedNumerals.value "&Fcp{Rn5Q_SyxX;8Bo]`r|Dq9*|HG5cGpoIdl'$5cLX(3u+ZX5n1^I+=$-Wj2l/nql(dJ)`cb-j/=p'cxB{CG4sf@1,VS`822HvP|wl/5h_5,g9$-DClvT<Wm_#[TQc_W.VC(qrUMe@<hu6fzUU=Ab#OF-vONb~sSbzE3t@HCpmz23ogw@ay'5V-,#n}L]a8i3?~h)sjI)b5;kL]qU~>HewR(KlgrZ#E:G0Y4v;o_[83~;.7qtNsv|`JP{KGRE@[Do+8k8Kx;yXGtHALz6YYV:J7k7:i=Jz8pDx*8Ti8@ZBEJ8Ufi4d7iW2frhd") else (if i < 199 then (W9061608.PackedNumerals.value ")Z9qVYnG]=-K7N1Or#>g%5sj`g}6T6X3S{Z#2VZmmPU^/GE{*qChM[b;;/RM`?-'}RdD1&0QWj`I0f]a(8yK^G]Velu->lf)fR-eAc}0ayvF}f&<eW%gq68**Rttt`.NOV7wbz9OYHHTd4_W|5gT*M|Z7]V773[g8HHbXI>@#'|8kmT@=Hk}c+vg|zL>^$W)]pd3%Cl255dJJj=R0q*5O%j*1fq@nt{8Yb|/TaN;Bgk8gkQ6a=}YahSbB^8Ta&P3.l|wF7R7P$cF&H.ZscBs3^#L]S(-'JdnQ/TcD<$,oXea-gy(ov)dM4WCM$I") else (W9061608.PackedNumerals.value "&Jp7E3CJQQNL:or)]0>r5lI>uYC;x**;Qs.dZUzDoga]S0^SQo5kqkFF,2L?vwc:~w<'yvJbP0hi+YeiZ)K^j:pi%VSu++QF,as+}J60eGo)'aNLD6?D@p]fC<7v/o/3H[JRYapm{bW;.)Hcda[6Zph;ykBM`r+0f-z|wbvHc.YSwi)bk5U=oX~v9ZdhxX+]-fl0q=(3z=;+Ntc0'_D9e%Cw2x0ueM@aOZ'51/zm3m}BN=UKj;7/Lsuo8oB)#YCS&kbs#)B}-@$<'s]Ke|4y9?/;Gfb_1olz~0)g.=C1c=3`0d4y9?^[nWilxmj"))) else (if i < 202 then (if i < 201 then (W9061608.PackedNumerals.value "I]zSVXMarM<e`6H0Ekb[ah/U[Ozaak~y5Vd)LLZaxW#&o5`AxZUPH:8hHTsfCx~7h@wA>)q;A'AKv:)WS{Z]YKAboN&(^.a_u;>v2`?E^e=R(r]x6<_*)ZTk8vyi/Gz;t&KZQLW3k_9^2qEIUfB6m~RwKAU'r_ul[sqwqdiP8Y@$DM48.MQd4l6diH3;s2LzP*Fxi3(|Yr[[c^N}}#t~.S+=O;aBI#5;II,1W9v$1*tTXj@C{=6dd7VEWVdm?3P2Yp,wsPAx2pa~$l'25Ro:Wg*gKoBdf^=zVR48uAS^@DT*`H}`0GQ:W=O.B6") else (W9061608.PackedNumerals.value "0$V<R1)gsx*8}yb/^F;OE-m$p4O2bRb5ZX(hvP%mLW=3IxJZ,Eq9|4_l@>:gF_JUYLEt/Ag2b]7I58:}*9{0kroY.)4kbo8kw%=95Wm`]gy8KoLZ'ff1(,aV8fyO%pOvM}ffS80r|+#v0Pb@)~@t(+_?;)O)~5E:[EJ?r8FsoI0|UlKf0pYO7%zx;VvC~Z$%rU.z*TzUL'D-o^U))Xz-%[Rb]koY4`E9URuK][QS<-Tgr#wwHN9r/{Uf-,t)_P-h41,gd9iCoY28Yy;oiF}*aX5mPmh{bbYa:bc~W5-aLce*Gs//tz[9XN&{9f6")) else (if i < 203 then (W9061608.PackedNumerals.value "/tubuqX3'8-xkCWD*`Ls_KE1Sr-DyAXEYo3Gme4IJkg%Dt65Enk76:(8L.I):jBpxVMzb#1E%1I5`AfR#`O`knovqthGYtHe&Z&N|+&vhjYiD}g<}H(-XR$%HUeyZqANKfD`^.HtU}jOgX_H=g}.K|1Nbmd/>P|IharH''4b,hT/'fZn6*$qj+[UV2^25t<+p3'wnPj:;^HqK~h1/q^{QatA%5S62R+^QP8f`]J#pCsdHE#f:U^/*lZeF@m,9rl(%nH('-dd#JWqj%-D<,x>~}~eiK'WZ(rTO#;)]5L*_gM'*UQZ(uq(x=,+0jT") else (W9061608.PackedNumerals.value "/,-LuTN.5?Zjma+>MF*l[A%ONN@8el1viWv8bA~9ZLR?`VD7,j'|o'TzAq_BG1>o5O:'}2u.+U4yl.?}iy>H%lDwsn^NU]TR*~Qxs.j0EeWg)tS;FCXZRW}$U|`4BTYqHmLD2/vc_$#:i0EQMXq^XSR{g&-p8`Mo8c4?l2/wyhT,WyH~$ZPgN9MujAYoYOy8`NnBpytneT=u9AP'Z&|/P1)(G1D^oD||w{vIJ#3'K7$1A/$o)_}Qx;R>@PhP~xl)I0&`7_#$Z:Q_F5(J3Otgy%Gy)S867;X,^r|?wii(ngizO_,I8#d{^k{Vg<7"))))
private def t55 (i : Nat) : Nat := (if i < 208 then (if i < 206 then (if i < 205 then (W9061608.PackedNumerals.value "gA[XKb487.>cf0Wd1C+o3yimX`B>aB;K/~t1xs@4tZ5t)]}c}6RQE/Bd6t+r*_UqHs/{SHxVwt#28da,7n&-YOMq9g0Y0db9k+nD9)|[f3E'8p^4RqV;rgZ:jEc'_](JLGKE'?kH3[JL~?Butmod/)a~U6DjYlMzB6U@V296](*Gr6|Vh$j4a5gRx5C2@)JaNBPH:@GX3Ud^&|o,&u/<qHEP&kn[p.Fbi$6s|Xi-?EuU#(6**T4PuG]mt`g}GVZ|c]v3$&OWD'D(dCug.e=[mAYLKn)8@IWS$LfCD[JV0Fo^QSM2m5CR^WSk('") else (W9061608.PackedNumerals.value "1,8Z`tFh#2z1nH)>TBdL/=%]aygG(yxHXdm@=u~[;U26C:_:K,8x#@[K540)f}SxPa}06(Qnk0]/cqQ{KFp:JX*`91_xo(mq)-y[D-~e88Y0gm[W]MdQ4ppgMag=WF[6rcG`{.;O_'lepc(oktOyVLf%9G1*:o.>?Pgd=bg+%(MfaoWhLM[8w:x(gBbyTSuWLx.YG*v'D6L8*o:^a)[W'53nxvEX?Y]4uW[$l`$D+KAc3,eBSmd1qF,cV8j5({^qu0TB-ls'8}f?s#1'x4:bU?]3dvF^BW:-|CZ>>&awsIDjziDUe7-GG6G<~lS")) else (if i < 207 then (W9061608.PackedNumerals.value "2~?;B#VD~Z*ICTba&IRWN_g8lsb(STx,Xb5XkBy'FQ-XFepY@WvPS<kL)]P8)?J8s5qWj-3=)2^h9[fO;vewoA=7|PhrV`M]=i%sO)bQzWRieE*NK?vlmSCFP(ftR^2f]~bQW)StIJ`j##y#@fmOa%oO>T}pYvl8#0GI`?XJU|W5~aHRA`c84Px%@xHBo?Qk)(jaQ/IC|@Qh<`2:.Ih{{>fHb?,ZuN1zV]=dORB.kdZi*y,GV'@}h{5/WWrOMKwd-;.63Zoye7jzp8U;q*Ir#2ltHTP>E<{Xk01t#aeFI0h,Kz#Nwn1QQ_Bk%6") else (W9061608.PackedNumerals.value "0$Q@vuQQZrYhbX`{hZr=:U%]=gin[#-t+s.{qf#`#MxE<r0;Zg>:o2:zr%hsVpPt->SspJ.-'r%mtLWS^67<mdRY$OdX0ff5=i.ub`AXW^9D.Th})97<mp~j_=tYHFG/ah4)a54h<jl[Fk>n|NweiA,N6Ar-C*B0|(Pa];~(<~oZ2g$fw&$7bSKZ|B@uYXUqrXos-/y2$u8yGd/rUVn<8@8vO(d|Bz_AnAuX^y$7K|tE%>moM]N4)9&T|+Wc@1cQ@1909&obx{*JffQGwv)n>Ty(+FBaFj7blfMYIqmj<1+meDP3bBAdAX:jo%k"))) else (if i < 210 then (if i < 209 then (W9061608.PackedNumerals.value "%naZ{wr=4w;1|XA6)rl|hTfy]RO,#<ot[iKab##~;ce1Z@YqkB{aa20R,(24T*UF?7XOjt=hx-:Ufzt*B(_FKbRKb6c]D*fLd;U+FaA0dw?NlMkWsF9R@[;X$*91hZbL]*'X7RoTxr:eIn.3Y}=TF7aUpiNu2{|_$iMj</qUd'vg%RbU0TjxFC4*2y*7EeWsC@j[0ZU4+qKwV4x3*5;o@ZVXC>gS$)h^C@p3`JMLPxOnBBxX)oZ4_.ZfhOfexmHiS_nK~6dv.H6^b~-L(T]&I|]tZ3&_P'x>N1[G?z2Drs$Tknkx,)}h2k,SS&I") else (W9061608.PackedNumerals.value ",a/py9t}=HW{Ezjap}8SGz,@T|4g*j&G=jPA3uG$7Z0zKClGW='N~?EX^6&4ViU57OCs)QhwS8augIh`1a:Ug<N?_]+BN0UVxzCn|cM|bL4K?r/L3k3QPK6-%R.s,D@?2Q3eNMJpW,/H]_]&v?8hv$uN$n[#/82.V)~aFy'dn,wb6^,NRC#/G*g6wOd-GTB9G-;d+6>Dgq}#^|)s+X;dsyHh(;Y`W7xiL+#Y5$UnL%$MKsWB}{&Gbv7EI+nPs8:)j?'Q~9>)-0&Mz62&|.<=$lvn4VAm7&oM|.7l56GFv5rYbWT}}p4y+*lA<:U")) else (if i < 211 then (W9061608.PackedNumerals.value "GRc+sW?w*R9p-jjA-+B8PTqKc4#f<p9f~;;()tHVO'TH0q]4xKStqH9.eV/=:]nEQ%CEc_uPJt|^bXAB*1}#.JSVcYVl~xI[[Ic-&i^[&2V_4*lGs|=O9-IB7`xB4,k5'6<2ROxB/BNKe%hj$m:,r}v,GdM[v#IWVh<K1U3~Xi&^7vNCXG`kFp.h}+:'DVBX>5f^rq9xR*2ct.(/edR#R+iA<w4{2#7HxWgmtGH:/0<@biWlS@01M#W%zlN%(L2'(/YSuV`UV_ut1<61=R7xPaa:Fn-Z6CF#X(l=U/&O#*6*70@0S9/5_~0tc3") else (W9061608.PackedNumerals.value "+Gmvza?S@ut~pl2vX<FfKuJoN|<VEKol.rfrjOrS0<2f/|&/O)D)~z(Vx[c`GZhy.J&QNb;3L`%$@.9xnCZ4g/F43`W_a1MCHQ_od_LAhjpNo@>OPw;Z^>rL%81]1G+Gt~|#.>-Q,JcWNx2x(+_`iH=&1WbU)*rH.Y18IO:]bP5:g_p,Yb%l-tsku_}O,C{~E$V0$W]Cw,gAjY%3{i*6.#)/%/ra}{qGmj$;exQxNw&c6Bh]sieCotDA45>:bH7%9g#<.2A`}T}'f+>t)5`)}D@4ydxqL[m@Jg/l2l(t7WZFxJso11n-+puE~3+"))))
private def t53 (i : Nat) : Nat := if i < 204 then t54 i else t55 i
private def t49 (i : Nat) : Nat := if i < 197 then t50 i else t53 i
private def t58 (i : Nat) : Nat := (if i < 215 then (if i < 213 then (W9061608.PackedNumerals.value "6F6Y~tMYd^D]#pJWy`3`V(J)qYQTAMOz8/Q'_3n^$4cL}}q_0>{G7q:E9a7?ZuQ4V|?=L<?bPA^|S2BAc}$XwgOe|x<'?rIKsHk_'K>e_2Kf_%5l#'yEwi2'wWho^y]/WhB?vY_U5Bc(nQ[usJ@D=MeOyO`_Mf6HVr*}p6`#`,ZaQsYZ{{2ZzVSj#vIEubkp0;VbVi%SgOYhtjRO[P{tI~a&()l.~P&?{y]4oL1_K4v}I.fKX[5vL?$E;=tx{U+IulKu81:;cLLFzpuS~X%#6oBz5F[`sU;2N9h#hN_I2|7SB'pK$WV$Y6Z@:$t") else (if i < 214 then (W9061608.PackedNumerals.value "-F|%>hP&PUQ;0cxu74^K}.HD$W:)9z[hn6D8xfjV3AG$|Z@.7$hQDkzGF$3(07L'X?4*<RF$>'])i{8GbFM`ks+hT$Ovh%8Z=Lu>1mWM5_o{,c)]/29.a'INqH`/|~/*%{Io9wuI$R5TkVsy'I|G_IP+h%8RCXO.Q{w-`<15C,FoFnUX@E,aWtPff%>{KnV**6jUPdxU&74JR.Uz}Yi&+cy^JpvLmS-p'V|/U8HVn'&m:S|&SI,(4*k9+rRHG*xXn)#ntbqUxjJ@|k+`^lxiWxae+th53Y12Kq=ugE7mPc%<>]u_5e@.Z[EL{+P") else (W9061608.PackedNumerals.value "%8plYQipmP)f':w//oX7&pr<a9QKvKIM0b&E|`HN}t<$c`sZgmY[-v=vCm-;r3r@7L4._+0*/K6aH=1nYP'RGzvoq|<1lU>mD|:'PS[@'(ojE=b)VUtKOFM6S3RS7@1}m,K~;s.T`E842q`;h[P-9,<a<6Z@Zv*+~EN*[4RgbHi*bRJO[vX/]nsLxP-oN19lh%I>P|NY86E83D9Z4H6+S%C/Aoz4g,FefHAAefAlhp0{Y&8Dh1O^n5vdPA04Zd&R5Yo_TWAbhi8:woso^FlwcqlZc8jS~P;pmqMXo(EF(cr9~Hg7x)~CW)uLhN="))) else (if i < 217 then (if i < 216 then (W9061608.PackedNumerals.value "*K^J^{QnOEBw%ZgQf/AVD:JU<g=y3wL,vO|kFad5L5Op>@YcQ'^L>~1`RUZ6*r|*y5F,GV.18wIH.+>=%%'vjM:.(#f_g6dUx+eHvRnfDG5`3$(sYpzz#hlJ(>20&=1NF+uOrO=#_nZaxlH,jk`%@jh}kZ-rs|@e;X3lah8sKYJB+JEIE#}{)E$FNOxa:]j0J0^-w+0N1Vh6L/,5oqOB/Hz_&MXF}#(f'xuipSli5V7PR2*^}&]U9BT|y)F(?YXkm;[az=Bo%#aSpj~xl+_>368WC0@o+LVDE;%6>z{:M'ug;~3OPW_sF6Kax%K") else (W9061608.PackedNumerals.value "8I#p%.WW7g#F**Shpy389}{@i6R'f])xI&F2^N|MX{ah+SWTrPJ<,`w3;7;5T>B6D6o>w;Dal+BM}uXw2vt.ZfR3,n7=nCeHJ%8YS@LfK?s7{z}ULkwoX/Je^,*C5?;O.$rBB.u4xRjc{/^g]|E,8Vs;L0$}nd>@:nv.lih3qeEq1`.QcB$G0+kEYmHy=+D<J(mA]5K0UY1s(7;{W$Ulu))S<lkxE:LiAlV;#E&c.^@r6-5K=*4use9w>4qaB$$e_u**anWN*w.@)BZ4-p(_ST8;a9Aknd|r6p<;4=N4jYg<1~nCiqNX'_y-:j2")) else (if i < 218 then (W9061608.PackedNumerals.value "$pA4pbL@qfac4=cj+=0FM&[_M^}B:IwHZ|zCSAm1d:SDfC~.j@mUywTwRiQh;<#1&hwrG*fgj1zk:QZs<iH/bH>]n@e+ciHN|tC:)RWq7{OF8^[~I$x*pqwnvaZgP%zL7r6q@VTEMD)?wv<y>u(Lj+AK_S`F2_-=eSCyBH;idN49PS?tWe$#2.1uFsg'HM={ZosNcEID,D(4J{a|WE8=953Gci]&PY/C-^2df}=,N$JpJuQJ{)]7YtX:.K5_ZHvGJpy+NDmJNF%#EfBh|KZrr8'k`qy(^+7}lLB,}ZCnR4TEW<{*cVB%08(+7oz") else (W9061608.PackedNumerals.value "q2{RcWw7CW6@R5rmOR%wINb>nJx4<<v)K8)MJmWw.}<y(;En;36UcY_~LK6U'2IYfzmZJ35o`cDW3Zg/N?vyf1'9N65U8#Ha#:]<[]JnU({oxNg/2Q(m>X$[UU>*xiQf_6Uh~a|<nOgItkFNL9k1*]}D,L2AkyiigCWsZK5<Jy:D_3faZ2%,mq8qhEcv]wyj]RtUg:SN2|0+I$OnHG(1CBWt4(7VIld@]qS`C=rmq.f+x)M`<Kr,(TKxlzS#ACzgiZq:$Y^;h:|X^Um0j-FAI;V<f&;+/;+Av#yUhD(Z#)'J(SxQ;,u19p~E5W"))))
private def t59 (i : Nat) : Nat := (if i < 223 then (if i < 221 then (if i < 220 then (W9061608.PackedNumerals.value "1cWDwITGZ9qub6UG~CQq[PCf+3TTl2(A0|x+$mkm2RPKm5Z5n:8&k5k>pZ9q.ghewV@^@v>8#E/2dj47d@bz1}R5iAEwBAMr.d<CJ`?AS=9&gX:8&4&@iG]HE5s|BOj}Mqg8qA$|LfSvy9='VC&xdtdQ&D20SAeV-st7reWu,)T_Z*IDJ>_M|Jf65RoRl1~c'-PPao8C]=YKRn8SuCf2DnJ=NEAzNf4(zBoF}K|wzZu}CdA*&%zebx::*-AU~^YpC.}Rd|u$f#;?8.GVauYp`6X]K,SM?[&jZP&v0(nERljrs#2AA*R}BI0~$:A") else (W9061608.PackedNumerals.value "9lT$PEbJ$1Vv1Tx+rc2k^&w]*47nJaVy(7_hK}}HXyLB^oqY}F#j]`:c+j%@PWKIwD-Q=mNSil7rAq'jc6^C7D#8'hySTH%v[;2@vytlRW|:8SeVGmU5fhIZ/EU'ZY2n#X=`PEQ5LZyizfkPeR04j`%EEqLGMM5r/c0zmL8]eux]HO6-;FnXLrp/wr5t0asF:'d,+J<Lwbn=o|M)UUi?6/ZD,V5*8M)%HgKu|(oDIJ;[XWvzmF};77^f6)Gs#.Q6_Y~$JX<xEN@C=u5SI/6t+nc2T7sOP33je@_`W8YfCjnG%9__[#9[[8C$$y")) else (if i < 222 then (W9061608.PackedNumerals.value "&4e-YIFszQ6WqE.9sp2LM2t^a6&cNR|)59f`{h?L#Q}W*8k]bLEA1Z>;t^je=#3Vy@mY~D<LMy8MHYznZ]-M5/^41nVQ-&{1Ms7,)pB3W%4E7vc`iu1u#jt#7)kXCNE]AgB/;jkVcN:]41KxwoIr}+q3rvZR|F@Zt*3|A/m5`4-MdEL]JEkx2)U.:%.D(olT(<pq<>wRhR8`'|3#z:S2Akrkjp>2Y*RaADw2^]u*bnU;v7zXi,>Jp]?WG(RkYpvsYb]6:Ay-S'b*q.B<@i0/>2t[j`lOp1:6Jlu'wG?A.H#cE05a$y@H(jb9fq%") else (W9061608.PackedNumerals.value "0$azlm&*AaE5xqS^w%&CWvo3dv$5c94HrXlsh1Xw,?o4Sq'x5Q$>Szt>Z}.QQG^1qM0|DbT6GzS-@O^&u`EB~I?su)P?1&m:QQltlS=0?EaULm[ncb>.3jA%y_sjjV>~e}}nP@{&f_8xMM.V5}x`TpCk{Ssb6A(7qb5v*(y,>Mv0iui=ikzRo;a2J,=nQQq-KPJP~^JO/06(8<~}eRZ9{v4*4{[`}u>_(_hN%0ZBUL3E1w8g*6zSP%Y.f{-DXM%8gi[LQLysC)7j3{PdqQe3d?)eG`R*1YO12e%>twY2hXK<]-}w}^2rYL$tK#W"))) else (if i < 225 then (if i < 224 then (W9061608.PackedNumerals.value "1g0tuqj=,LoOt8:|K>=;(ZT_Z~/p#Y*q;9.~wW0[isd+vN%]0f:F[8z](#]vq[9agz93@)%jb0{<OcDU'Ux[iPQ*K@PN|zPy)D.>aDffb8l$K$%Z;_l4w~ws0NJ8^63wuxO?[F*K'0F/q3wl'M;coEMU*js,>cw%Q,-z`txSusmI$$j&*g4OddpJ-D]yqkMR_I[C:aYmFvQ3<nYR+`.Aa#E3$ile{=H/^xg5M0B2j:nD51/kfVBa^jA;%Ac39=XK9jzO0`]X6>l{XQLikHbnTVD>QN<j-5Ey%Hjz5b-A15}ryGktuA6nK0>YCZ,") else (W9061608.PackedNumerals.value ")Dqc+fv@UT8T4jHT]}dCvs[2'GyT085?h-~$`nw:RA]TM(y9l|r:ItTtM?q){9_jY[bq?}:E}`g~x7+JWk}LYodLR{:upcG9QjmfRg$0n2,^*)ey3Q|(ef<<tks#|2q]/vdL.31x7cz9WVKzELjpZBQV2?#<9G>cDq?'8{D5QQjT?]1$YHaB5nawqWTbqG[TR%IhHGI:)(9I=0&:s3WWd8ZU.x>9_BAo%|eW/9m%8GC`IYg}tDvkIl9[RzPX(f/|aZ'G9ug9W<Bh2RQ,No4R7>@R~dx}=&qYm/L]srHs};(QIZH6rgQIipt0SKn")) else (if i < 226 then (W9061608.PackedNumerals.value "2jhKyOc+YsE[l4HfF(e9]8sWi?4x^neZTaAGGg1T#02{3yQ0x{Vt]O:{Iiim?+Vn$_^M.sj(IRF9@w(5h3{mhcR,AS|N-mk`hv[>)M(vR+>o@>oH;K|s?-7{G%DmvPNtFO?k`yl09/`W*Fb~hI4/Rq&03QXNX,_(B-1k7C[;tft*zDXfP;b_{'ZJ.[3hzh~$dN*M_9*Fud^%[*PE_DF6)Bd)p)fG,Z)K9l7/f?<s3t3o/>QC`rS(?J;#J;`v$Jf:sOD}I3gNmqoW)*$`I<7}o-w%A]h@r+T9F<Y9:{mBX<1o%hCAPv:`tLG`UkZ") else (W9061608.PackedNumerals.value "/^Z9q/|?oP%]&;q8&{Iiu(7Q5-+gflf'Y|lPb}93.5Zq`fY5=#[tD&a5^G=B,x}HbXr/'&}EIcL-ry?x/>4$tN-]H3LO'<Pj@/QLZZsttrnG|Ky*6C~e6i@jnBqQs)URly/b5G6gqG3o|%}1Z:bo[LG3S{2tL=d#/Lak,3eZ[X9y1GG]ypROeP7=/^E};ia^'zL7waMK1hK~7&|Hq^rp<>7n=o4YNN5'HG}8nyODG2++frvBXspFk3To5l$hk]**z*61*eb>o`81>OX.t(1EDd7UAo5v:Gd{?M}ec<`Vh'.D=5H9UC%dl#]Vj^P"))))
private def t57 (i : Nat) : Nat := if i < 219 then t58 i else t59 i
private def t61 (i : Nat) : Nat := (if i < 231 then (if i < 229 then (if i < 228 then (W9061608.PackedNumerals.value "RbKLn8?zV3T>O+5,Dai*njrH*uI]=Y2-i~U.tBxr-np(2/?RPG8vD60MWtA&;3acXS1CaE)IbSO1}vy%%_sBPk|/3zR;eBUIu(8=RmZ*q0GzS+V8JcT{L+87%Q::T:7Q?B/]sgo>/(h}xik_r_LxV:R9m0<IXt~n/)<1>H$i0<meszZzFVwE(ci0/'3@+^QP#`4`|<vGYYgRNDwm2Ahiw%=#V2`im50,J|>:-]#{ZsJ^QsV|W*WP+&xQ?*c$6ezg}QVS</@0b(+[m*LJz<?(<G{bLs52^41IQKI{(4U6]JJFo%H%u%D4^X6Rzd") else (W9061608.PackedNumerals.value "7{)3{Z1%7N`+*wuO$;M4[`in)|KNhc5dZUVq>3?4TTE{(jYKMkP(`sZhoj_mH93^IePY+%L0J(U$y-ZN6{b*MU$@DLhix)%KFj;wC@M;n<;M+s*W5nIN8QNy'5b8mP~H7^hHZn=1b*RQBTzvL&gA(>T.DF9-R'[Re4:G+7'g<s7gfp&WP{C'KSx&yKAAmG#+a'a;#w#Z*,{[~<:J*%+7ZJ7xl-},)x5WvC^Wl5>(Tc2@z^RB}/7G`?%#+2f6ido[9vf'rm/?OiU%W$al$pME}SHB)R}e}HJp^/IXyJ6rC}@FAQL(gw@UXfj$*OT")) else (if i < 230 then (W9061608.PackedNumerals.value "$_;gYpS(qW'6boIesg^b}m_+|dIvGiVp)m0C%{k-&}'cAseop(G8=?vp+d?9I@B?I*6m*V]wJ-^g.BF;Qqr+eNcTYg4L/4~n{cM{XjbFZ7#50|OwD#M_:#ty2m`g*QIn0YaBN'cI{Ciu;M?gXBx]-I';umxS{|.(M4^9g41uRad&t%PCMWa568}NssyBsrpW<jJ(r:B/HvGw;KUrtn{vAY|D4wAFSC&BKmN)gso_t)JtVX*G&`[a*DAd$-)hkLv:p?@~Bvt<`F8<YwA>i&[jh5wSd|;O518ka+Jb6FQ4Agp:jdqS3(x3u~*3q[-") else (W9061608.PackedNumerals.value ")=@P'=GD-+[D8OF8fY`cL4_<=7z9'GU]~eVz2hb<>D-ehh1XUYXB|DbwH]}N~rg`?v(7v)X-_SM}GJJx[2Pz=x&RHebz%^$tQE.2NGF?,MF10>yA6`S^21AlGy_qqm=%+*{+3tKq+0LVMb/sE'bow[j|$gHW-hr<T_3xl'OVeqmma8hEOqV8cA]phKT[06g4xtk?.jZJJ^)f|vp{q%lQiDYUj^n'9A?@gd]&:x)MX:,g-8aVZXcqV52KcmrUQb1<)v+Y?SyX%=r#ufEaj2h8_;Y69O@y>m<n08qoL]S%#{n)@IQqDb6iEfg,LzL"))) else (if i < 233 then (if i < 232 then (W9061608.PackedNumerals.value "'~YzGRVh3&,:%M#1e6Z512V<a(^bBysI71(?Gt}azM`#-TX{q^%&3u[:So]A&I-b*A5zNUk~%fW&wc#Dd>G=We{[lfh[Ysg,ha1`wC)yv_^M5V3N+%s(5[5O+&nY7T&L~lqDToJt~=*|*s[N@8=/C5x%a?'&P%8D[d>iK&P'M.8J*9#`W`FKM~]olO+w-eAt|YDAv64{saoTVKX{W=(5>^Qash/Y;}hG?/~38yiNhC*SP^*ngQ-u}*/9RWtS>YgMC]'R=8-'l,Z<C><1phMbSTHgO~q^pO9kexT}Ij_py7qSI5=#PC$wf~fx9T+") else (W9061608.PackedNumerals.value "6pv&$uH~@KX14;h6tUF{5R]l;)]R$X7uN^O@j>arr~E_=rj+zvLZ.HcGOOcoo%5C5b]V9/{j9pkIQm8xR_mv+Z[Srf]fKwWPJ7R*.cTvL`7P]oat8X2|,;:cJZg,YZ/2d+i}'Y#h&SjBAv;2PO,L_6buc3_,=<P)d*NK+w|vWoM-v^lu2j~D8LfVRF}#/[TkPhFfSAQFR>scDI'G%M4fR6G@D#8us#/^dCNL3dpB3v@Wv2eOL8$u(cDn+(j~vE_An3Ny[*6s*L5HTDR4dD&%[QKa(C_,b#j#5@OHGbeU&[(:hURmG,yM:=o8r<o")) else (if i < 234 then (W9061608.PackedNumerals.value "$MNL}m8E+NyqFSBjV$T9fn_d)jyP*)M|{I?*aW$${hG4*o)kH;eJU:}h_,_;/IeA}3B7UQYAVb-O3h66B=z=l8wb&:r5sSNw[Jwo1tRW1mIx3$pZ{D}&XdzZd_-{KL%,1RaJT)7-Qb]8T~'7Ia%g8LY3(#5[5CMDx4o0u#VC)/.CN4v3s}9nj7%%Ym34,h?bD:=&VBrkbOwIt3@l6q6>Kr7]FyD>v6D#WN'dvtP)S;Kd)`e1*7~3&B^%M=Qc:9P-WeAsUeLOA>XSP>aM}Ec9?a$uYQ3xUG4w#}EF?8X)1_JYw7*pP>hs?BIc_Kh") else (W9061608.PackedNumerals.value "-fW5$Z9&1isJC|RhC+rQR8l6v9uvG'gk9uA)|$[W1t$Wh+Nk+bu.x_i-:-dJS&:sv7323_BH/tbafopR65hkK'/JiZTjunNKm)/Au=+tamr?BtrakWFt<>$n5qKlW..)UqOp{L3|,}YztgxT,gNN}AeTv%>S,(f5vOhwBa`nzb,]{SK}'xRuzG(pRm.R6CYkDES_/@96P1D}Ns2WVzI$ZxSi7Um^#6Mlj|fg>4l%]'Z4|'jo'CM18,Mz#?E?y`'&#fSX8,9kX|@iZ<,2.&k0RN0f~w`ZX%h?<}AxXtAs{AU]O.hVBell$FY(LjB"))))
private def t62 (i : Nat) : Nat := (if i < 239 then (if i < 237 then (if i < 236 then (W9061608.PackedNumerals.value "%y5VV*SBP(kL$8#fV8Qzu'>c4OLWp0(zuMScc*acb:96D|b}Kh+xw}@FA/fDri?^>BDHy%T`MCxa%;M,qMD2/?]F_irk^U`>;Z4CdY-_Blb4EX4ZOC=dK44L90zII,{5PL,KXtX'0#mTdGOc$MOO*&K|9QCFun<jx,{3zoYjBK'viA0^2oGepN#f1jTe)reF*+ec-6@QV@im-Q1/N-TC9[K%efM8;}plIA>uUmzGnqgs,HsKHN~4R6&4D6micQe=GrKFED-TeAu1|<`c~SgC^U(@*0QWg$TGgLwxN8u:0X5%I;~fgo'ia_3vYd6") else (W9061608.PackedNumerals.value "(~p7pfEKOl'2Ed=DPa7|eOo^o?/FyO)7=/V*na*n[Cz0]|WKgZEs+Y+qNIC3k00uE96GCX*hBy]$bvgH|`BM>[w#-FfcW&0*iJ^X)8*59Q0L1Rj~w,ScRy8xQ>r}9VoYgRl$jUt8RSR^{M&sEtkWLJye7k]$FqY)p8=~9:pp{(??kHGQ%Jqt275W6(~T0XrQ;J'L+Moos4PcvVyFRAIIn706=F+&jXYJ>`V]J7S^?s_kRp=sq[[^hzAqJAt[/Hs,m09u(#l`E+'SZ{g}]6MfW'g{60zbBmH>3H$S.vvKHzr=qeLUT9?l[Q~A$Wx")) else (if i < 238 then (W9061608.PackedNumerals.value "7jDBrXW}8+3u'_YsDQ8>@Bz7di@7(k:*wv4ofGQ>sda7O(Or5,En+4box|6vz%tFY:=O3YX;&v@tVr:#;ImP}q44}:u%P,{NTmf@g,Eh[n$`QNn@,eWDYhK?t'<IZ1iF+>Gbz5^Ny>>PWOg4Q}e,[?1z<-u#8EV+?rr5O@dY%y}kZz$EJze.XEXf`mIGOXDdq7Lo_E2E3YRl/DaEouybb^j2c|u74tid-<yJ#z<P^BH8Bzyw|gvv~|iL]D.AW,IeUimxHyik{4lM0^;P?7y+m-SGYt}/HhhlaBEzfHnc0DtXC;/tZ$;Jqi>6kz@") else (W9061608.PackedNumerals.value ",STJWvcq0f-K[VVRH<,6|.z}=baZuGUlhrZX;M&=+x3wlQa)i*?Ss/Df?[VA5,{BWsCY$m<HVK*}9kl*>K:{QC.919^+-)eXi/VxRp4J+JrqHm?fp`JS_j3uUkgdX0@XG[UU+GM&iq6<#vlrUOn1NyCM44A3,'9`2uJ{u[J%GUW%y3LG+N6>Wh>Y%^J^E4h{)h~FGQ5tJ{*'|(Fy0d,sIKC>^ZR*@*+PUW;Np#L3)Df^kp:Ic{P]W9d$Y`@ypii%fN7fO]&(*FP4p{y}CHzZZBn5_sbJcGbed.hN[fa:7SUkUJ&iOP@NiJ*nqdj"))) else (if i < 241 then (if i < 240 then (W9061608.PackedNumerals.value "-4@OQ)4Xe8l*5.|q:::dr[Lk^z,g3ZVFWbjn.>e2>+'G+cD_9DR5kusf7IYOS^~Y$mdN%-ULAs(7fIQ#4*=u{f_f3gr`gzXQLaq_;W&~cwq19&y}Mr[3Mv.*z*G.B}<yD&f#G`E:?5~9W%mB/LXip0s3.xGXeyEW}~Q9tR.wp>yhJny&`-/H5ISPonQ3WBn*u|2`}`Q/`L#$nFv'o}DyZ#Yd${{~LZ$?'a1|}6%ZI6y_,_g/TmTsVMz11MmSRCcD?G.t$J[kfTWZW7(6o+by}T;57)y~7:]jh/,ok<nSHv'$f1$p)6il)cnef),") else (W9061608.PackedNumerals.value ".jgLP;Waxo9xbmq0B+e7ZK?kFW}Sxq{XAmI5jG3~FtuI9)4BlGR{}Fz],eZcI5M2^0,*jKXYAffW({?:cI=BnXJZ=t2B_)Tp3FN65cNN3MK`^8phpwNb+A|2(F)U-/4GY2ynRz-z'Q~bb7V^Vz/fwe@k=~w=I.R7HLdg299;%+qh[s><~)qeE@fvQLM5lgPNMr,`payWC].i8jx6'<}rK5TqKQc5$MdaM|,tuoLa~zhtx%(1p9*)fjzi`ipu_o|jWjK`)7|zjc>o/Jmz+35|8N4^klSkK+7M,vPs>#WXOhu,`1}`v=<.M*6.;HS")) else (if i < 242 then (W9061608.PackedNumerals.value "$`lWby1aA~5`EO5wN`'`mA?O8.L04Red^^)al(#c`$uxg}lo%~sul4ZMWSz>;[Fxq'R2pTb<vE<Kt~3CVSm,L8f68Aib33A<W3Nv}'KZqAi6t~rbWpZ[=R3n-QO~ik^-@8EPqA?u=^3B_g*{3AcFvrr)`9U7%~Yox+$%qPuw^0}(c27Px:oH~L|*[Kr5xdH|M`|B,:d,@N#{0,epqw5GZP~w3$3M;P^bt8)HW{nN6d23FXQZ0fg7Q{h~RYbw-nalo~y8Is636^Q24h}z`#LCA1;F=?45=Xcb=Vgr*'kzXQ|c|)xxSY5-ykSiZ&r") else (W9061608.PackedNumerals.value "%NZDv{:xSeSeD3,n&h5bd;8(uGC/Et,067Vnl8>NhO-1{v#?Ut143P2vf4K[BK+o@:y2V5/(uePa1UjT-qEqpJzE|v=L'xyotM2929-u6eDef$ZW+>5%<aaz3(I~DOPA{q+W|(I0vX9fVq;$<?;*:]W.a5Xk$2M_/K,]y:vXV;Ph1z=r`Z)U~:e1bbyi['#'i9+j['lw4&CQV88SJ=/XDaFHW[Hg%y:HR<xL,I6<@Wn&,t(Fa$?qx$L-.3^+-k7e(jHh;H*+Ez9VS6D1-_J)u,eegh"))))
private def t60 (i : Nat) : Nat := if i < 235 then t61 i else t62 i
private def t56 (i : Nat) : Nat := if i < 227 then t57 i else t60 i
private def t48 (i : Nat) : Nat := if i < 212 then t49 i else t56 i
private def t32 (i : Nat) : Nat := if i < 182 then t33 i else t48 i
private def t0 (i : Nat) : Nat := if i < 121 then t1 i else t32 i
private def w4 (i : Nat) : Nat := (if i < 3 then (if i < 1 then (W9061608.PackedNumerals.value "$%H6nS09=_PxusEgkMEOG]/~L#kd1'3nWO.viD]L-F)6$'bE]=Y*RYIwER80AO6@XJ+7:^MV'5J1:YX3W.=T'$MO|j_nag??kCq|d~X@Pef%/zFNcBXSav^'E~?93&AWBOj-KZG@dsCL=zazcaYRZ&?Y-TnW1DR?UZ~rl[;JMf`n1-<'/Wy<u}+?#xv=Y,&Gz*|Fmghpw>U{</k9@>#c_srKgSo_4sxCh8ln]{_hX@L>JDoEp?9RY4J}IUM9HPJ]SNQ") else (if i < 2 then (W9061608.PackedNumerals.value "$<Aj6HKSXF[%G`>'%KI^g}0LBEHA>3,9a70OcdZmI6=*hqz0M&a?vB3x'_I,x[U*Ngm4uj,gXL[$4rlU_jgq]U,{aO*90&zlDC@E+KcgRd,jti9hT|qVQGOc_ff'%{zY-f/c^o_vdz:FFM?E]tg+=WRHP*njCdQGG|l}~_-s[Otz#?T}I$|j~pCe5OJMiz53z[(PJl{]X'h&@S^Za]p~|3O`>yzvy`nTPPxuZ?0u=HOU}b;4_V.>qM`Zu3%7cvzg4)P") else (W9061608.PackedNumerals.value "j,Q4ia&TSNdSC*cP(QfMU?Q:_<`C^XH5Xld}DEn5*_F7.>|r&G>Tk+DrR{y}emMY$W|h^hr4%Ng)X|1sd),|SFl#lyC<?$KVba=='bN]aTY%9'KZ:)eyRJ>6*oU3I[&y$R,(I1:PrY$%;`9t'P1o@sSIPBrzm{)B*hw=]`Q,#N9Z:.0aS:fH{s>B6i'U9MPpZOkD,DgY1j%N)K^$?*d1vpRwp)3tFYN),r={ibCMP-$^8Tuk5b``b:,rM)>-iZK*O{"))) else (if i < 4 then (W9061608.PackedNumerals.value "^L0t4)ZW)X/8L=AV68/;Ss(K#Lvb4jGY^+/66x2O6<>xX<|8RV1ao2q*<D$Ypvr7cV[I?qI6Z_3Z>?jp(foL}TnjFO2Q|aI@]XUyZQ(BJ=XBN</m}0*WuB-g%'r#LVOcMQ?ip~((4ud:^:,d}fE?[feH[S(iP;l?7?9v|(/2Meu)Hx*aXaI+~#:9*^2mz-HL7_N/dtr7Asy]jRmX?JXV7y&ElzmRIo);o.$F@mie(@`eRRMYf[[/LwxxH7AGD?L;t)") else (if i < 5 then (W9061608.PackedNumerals.value "4`b:|>w9?|Fa4`SlN,MYK^|6tjNRw+EHB`9$^EnV*4(o^tu6sY$bbw.y8ECgnklubf@|%_+6Xo'PRF'ivb,p@-[Byd3rVN|RPzGf>m;[d?5U'<Cu3tq=n:3>=RV@9Ss&PF)`YyVzJ*KO<s^e0WQRroX:A9f]j1mZR(V4o)e_(u>u[gi{=I{Um)iYD^'fwiDoR)xyX8_4b:GkjdI#@Ias#hbuo]na?<4R@B(dI]epS#&0_3h7L2}he1.mIht-$9J$+V") else (W9061608.PackedNumerals.value "$0bEzqz%L9Wz1$CS+FPwAZZ*.RBsF>CD9+#aPRS6`i#zBVj:DodRJBuo-RE~(%,FUwV($hn)mF-8L9IoL.Z`bvhf~e<2;?fO5x6wN%7-P9t.qz`H=InEvm`;'+bV+Qv)5x<tg)eL~x>8'3I<SDi/;3R=q(sM-Y*sGeMkd+3hlRQ}1(Xa0*eeE0@@by5vGeq;I8|TqLYQbE^?ig.[}K-msbeR<~K@Bjq{U1oONYkoK={xz'=D.W,[N_(/p=XRJ-OKz)u"))))
private def w5 (i : Nat) : Nat := (if i < 9 then (if i < 7 then (W9061608.PackedNumerals.value ")$>#Hz%EO|XcWlU:jNBT%IUx2t~(e(EntO#_x),##(hB:dHi_vT^t)In#^BT)yk:YU>L9J4+0VSI8(oR[:Ii1A?@L3U83LndpRk<NrTqF0k3wo3R^CK$__MY7-57:$1yl(hQ]85|OTzUayS-e7T2k_sBRvCJIK:8'{T&8(-^DaZ7,=uar~A}}N>9?w'M?=AA;$C-48Yl)UgSW(9NBsvs:TU{Pa*-aR^aTT/x_GE2gI8,H}%A500[jn(Y:Tm)JwIZ]a") else (if i < 8 then (W9061608.PackedNumerals.value "$<A<:p~<D&:C5~nwQRFIkH5Rb%D#<I-8TQz`70c5ooJ~:~}gyMLmFIgx/Z3L*iG7SNbenL4(&=@z[1Hy#A[>/e3fw?r_tZQ|GE-k,D,U^Q;fwzAM;.~O,{rR>:qLWaq;0n#Y?dmvjo$)IS~~@Sv5u;~2)kRd}Hy{h]CZ'Q.JsiD>(4qard&W#0,~dx9}yBN-~>:nKC(TR_j1i%BOvFJ=H8/F;fFkt#6q)nX<-'l{BuUD9vhagJ2M`F%Y<,(pk+V2h)C") else (W9061608.PackedNumerals.value "$<AWTU&%og@`_}>Aw>-[5:Epml7j7[AP+Fdpk<,K=y;4+Lbayhz1ESzpXjLbd~`n^KKSP+qL|M1P/aN14PR;TsIP,(%h2BK51J^t1LXa4r.$4C;t|1EZk)o[;+eVE_09j`E;k9aj./3vT>b})W'F<zO+I8GcqJ,D_p(Ar}gs>s<2V(c^-_A=XwSwa.EJ$]7P1/=HjDMeF@(LlfXppjaib?$/nmoZO*hKk>|]]Ot,9'Q:ENi#4x#B1$Yi;R6D~B/97Xl"))) else (if i < 11 then (if i < 10 then (W9061608.PackedNumerals.value "$8u&LVaNPx:{hbYz]laRWSaPm[kc4*G[U?fSFNR#&$To]|];J_GglTlH~&~Tt<6u6l8m='q,kK%2(1dv+VQxxblU^:*IX};[),5UOB<@Rdn%IU1N^p|:wVrt4fyCN~<9;kDRBy:;?2cf,J~WfV,9:&8J(<B5O#o-Xg}~@oJ+:v$K%{u-If=.6gTdTsJjvNIM#?*x.Pt:tt/FeJP:ry8^Cw4,JZxO`U#tdf{m6QH0hq6u%RMnjE.zh8Um,hg}x`OQ&HL") else (W9061608.PackedNumerals.value "W[q&]mMff7o9BYmWrR'3jppW>s$JnNYk9`#+i<Yvop+$>we^>GNJx0*/0L7aE7d4w[g[nR9[0G,kPN8&5iTQ+{{Pyqjxz8a^-|;.C@=G}w3rYIb7I%;r5TVqH;l`}1X<1^+9V=Fu$Byln~yj{Q^W%SIh-WO[}4EecM*eO5>u?9-^PkU',W<{tu2J@(jz+uR{I&>`wyC9i:0J|2=GmWkG)0Y)PhOT'w}K49(o'F4~oT7xS.AN}}:'0{76|O}yTe^YHy")) else (if i < 12 then (W9061608.PackedNumerals.value "$<AZX2WcB<[kCtR:4+RDAaiSTg7z`UFvr9fzIm[QFpM:b:VQFw-yf<2BNJ.6?wu`eR9&hD-@/ju$}z9V^'^N2Ci23h=9UnF9.dw{LhHf;wR|GN>2W8];ULh76UOgn7%8`Qx]s&lP0HfcEBkiLSxT>p+T^X>Q##{r23&fP-5qLQ<nrS}3Nat<A3')KU&y~YXu7XR:G5tZqTx8J3'-fok9wPV>zH4.(g`>|u-U%`6p%1iaW>DO@jtq7(#J_0I+6^B:,Sg") else (W9061608.PackedNumerals.value "QIKb>rpT^]N3;~2COf8Sd}R'%V$u4~@,D82^+zPLid+seoU[q`AR,FV%Vb4Ha+Pyoe-tp~@7z_,F89&exy1p^Sy2,&**f$sf51aMkS<AQqK=nh45O]<$lw?]A'E3.KEEo<&iyGLX*>{p~l,WOn6:X.<c4OjRebl`v43Ff:^vH{,>F}D%.6+K~k_dM9uj}SNJ>j2vW~WYdaL&|GvbvLb^y4LE-EbA<+Jp^ahEtp/3k%l<.EYg2_K;YSMy2w{-_P4@N'"))))
private def w3 (i : Nat) : Nat := if i < 6 then w4 i else w5 i
private def w7 (i : Nat) : Nat := (if i < 16 then (if i < 14 then (W9061608.PackedNumerals.value "kDAnW105#Ds7V:M<NR'.fCxBp#_@+|V~^9|.JMWS28O$8;)$@lzU}%wZyqa.ph3?|PIoBY_Q;7.=6}koyN?Q;)-8Ey[kDm{/-@8Z42c{$pU_Dyr~/Mw;6wK{U@l/xxI949Z~1glYJuM>.0Xi~,qtnMg>2B#vw}ZlTm9.,0,V]9pAQ^<T.GN[(:E0h'O6Kesque}Y2js$R.7AaH1_,AF@LJu?@6Wd7~me{%z@su|80[1)4)1U*=(hK`}?Ud>Pdmv$Zj") else (if i < 15 then (W9061608.PackedNumerals.value "$<Aj6HK?U0Zq3;EqyA;Q<Fm>YiG*SdCwGL?eSy_)J9QXZ,zF$BCY9F7NEu-1w/(9a0^ASwv+fid|}HdRK;A,t2)J0AP.7N@5Kk8v.O)brSRs%W:g19CZy8[J]]fE/i?-x&|3)[zsSJ|k7858vW_v^}t.mOGE0hpx$=V*|1r0COkq$ARz<N5p2mGBEy(pE6ENlEJB?BlaArvuptwZ-}Kn2ylzZ_~(W&Pn,ro4Uhe;E?@SS'JLPJOH@r5~X]fG`h2)~+?") else (W9061608.PackedNumerals.value "QllVZN3?}HFX[0g$NFbzo5|IqY7Nyzca3@jfY,o)}]}]dK)(P8%.[41tiF5YuyzPv7rM?*P)eVnU~=OGN{KQ@0ZF1dILQ'^f7=MkQeKrJ)bB(|i^EiAd/Xhde70(YFw#>C*)=N5`XWp}yX<(XDAaY:ck:C#l|w.A'{Lnl$13~VUAUpas~#{pCwnkK-:.c>?s*iw%;/4{~j9mi.PZ`Ob[|%'S;3HsIMV`l5n~uGW?:1R>$~^>^*{1;8Ps-]%so]Of9("))) else (if i < 18 then (if i < 17 then (W9061608.PackedNumerals.value "j)=4(HuP8Azc;DxB,p.xFm2_Rm63,nWIgyeh+acI~x=MYn{P#ArNo$JI1UH/V1SI_rX=[|4f~|<qwCrZxb?P)}.}z9%VQA_(SQ694Qk$EJ(KC{xtI2pv9Xz.Zq#>lqY+I];.9~kzUAm{]cd)v~20pZ~=nkWP^53k4vAIuC~r?yvCjW7iNJdod4V_>0$pBxY*zRWeSD%=*mvsW)vW{JW2H%A*5ndR^rP>5NKTe6VP$`3+$#bd)7T;[epedgT<tJy<61") else (W9061608.PackedNumerals.value "$<AQ_~eHuuI7_C/IHCp}JfJL%pyS;,>7Z@%+?tRJ.,&m2&#DQXs7ns9*QN@dHj3~h*8rd_%`<v9pR^QAt)'C?sa:S(]jm`I`-BwjxgAG@8sHv`id4ptOEM,zrRy3aDl$<5Bx%tsI;3:O<^K;r=;Hld%(bXN@|0C<J;RHtjd0(VhoH>'`h:y,Rgq@6W-gUy7E%.JW8Taq}^_WK+*^@xcp2{7LyMf.fHjce5Uy`OoE<r5v-<pPBOrGDuUOUzzfvWj''P_")) else (if i < 19 then (W9061608.PackedNumerals.value "$<Aj6HC*<0mtSOu$w%;s;}BxTFh<VSI0(q&wA^7>lE+gj0@CcN(Q=.,|.UoI#1U`3HF&4/?`Runlhp|&5s-j4geDZyz9bpNkOsr^[i>Fm-;6BSnBZX=a_e5.cV]VYbmxS]y$FMSsbt{<St%9kyj@25i%=Gx1&`;|_9m1ve`oX(8;JQj8Ih<WvJH??h11%ds)Azyom'v3cdGttKENdX&@nhSGBWa(53^uJE|ztVh](nwEsl1LH*cAkbs;pf_MbmK5FUD") else (W9061608.PackedNumerals.value ":-b(e&ON^g}bzsw4RQ}NuW_fhQ?'Sc:$3H665>Rgjp8c^zRHo#3y/:be(Ghyv.#YUv`huY4QnKid?BP&(m04@7ro|u*>jN8l_rtLYG&M4iQ[?J{o]Z$M7-A'mV{4.=VL$7PF/rFnMwOm:6R$0p^+0WWKQb=FQx]/e6gUm5okz`{fn=R);$|'5evW}oD`z']5QGu}8zOE4w0e1SQu'MUO)F%Zj6TbnBS+P]LY%/)2'>fK[?3gxj.GME9p(5;>AkO|$>"))))
private def w8 (i : Nat) : Nat := (if i < 23 then (if i < 21 then (W9061608.PackedNumerals.value "4,E/U_%n0urGg@OL29zz.VH/e479JGUntX:2Ex|<2u@'@?`di.Kup)6s15Q;SEn,jmx]D?Z|8'A_X7MUxI0c#t&3a0{C2fdn7.Qv^7ie>Dd/*P%tO2l2T_S,DRI8'p?UGdwQc)R8mi:X;]b/D_KPN>fR__<^IRuM3:~bfQRK6b+.NX14H^x^v$P@ac+v@1NV;yV('''[;x.80f`IiRi~Q73_,-j0YF4>^|W'0L^XH{);2`*]%raOR8W#n.rK/y$7V") else (if i < 22 then (W9061608.PackedNumerals.value "ug7m>Imk{l>a4F}KIr2P@&0.UfzC&/^W*h,8C>V7ccl@WK.ypRgJf|TT_HBVfoeAd$[h']<Qmc[zY,{}E*eCeF$H_B&XZ>&iTii,~LU6ag9KT6VmXc%o$`+J7TX6(:)HW%5JFOS4Xkjm8F@Hw]I7q0fP2>eqlJ1&4jiE*unqzucq9uj6IHB+VpzKi0w0'dtT0m0Dn48HR:0(lY,tr0@%Kk|6)@oSonVby'RuCZUvF&oVE/*pzWIK'?I(<B%oZ|5^`u") else (W9061608.PackedNumerals.value "$6QWX/4kSZE%G#0x7.+)tac4']e_]H*Lj8Q}wO'FZh+xaO^?D>K*~Ggk+Ns03likQgOP(4,{]C1PD&dAZokd>ZW:[Xi|'-W7udTM`OXc4==7'X]A}i.$N`LDMJLeEo6mf4FYH;Y]SAj(MG[c4u}:f7^LAYWmwS$}vxaIm.(G7Q*F;$prR|<Ea^BE&1C=Qo6.-X~ib98l01_.+2b[.Z4evccz%schvzhc7Eva>vvt`8~]Gl'3f*t~|Xiv`l7%vFEUzL)"))) else (if i < 25 then (if i < 24 then (W9061608.PackedNumerals.value "$<AiRsW~4tL/^$x|jG%0YnPHlt6b2v}/G$Y1{xKlve#eWPX.u)LQnM[rZ2kgPiF],,bqj^XPJ5%AtFDYYWa:2tYr.)ZDWR5I#t'TLF17L<edu5tktETLCTP+QRAm{S]0(9^rd,*,sX4ty6?RzF's,[{T]sat}5ZlUss<~4=gYA@(<)]c+ysk.URGCk'jEGN+tRz3w#4%H&t5#;|L|w[~y=Ks2Fvbo&^i2w@ku_hO.MSyPfO0sk5(;X;L_(x$d:._y-B") else (W9061608.PackedNumerals.value "$<Aj6H=r(.VIGPMfZ;,4i{YMFS1qJ<H~S6Ks6>,UF4IG8#3xhD#)nAA4R=6C3:}+nG:]r$h-{=2fV8F&6}.s$`aliO#i8oi18K(L[705m=E>CIHF[a5)uk}gVjoN^~6T1rP@:T.w4hXQi43w=q(%R5ij-4,T6_+'Zmu~9/5KGxl~5QX/dt?USfW5ADZDm+D<Ys5>Y<J?N^lo*IXl=4~VNkUG7Z8%m'2t}6.MikD.cjIk-_h]B@^D'38crLy3SF%G5vc")) else (if i < 26 then (W9061608.PackedNumerals.value ".pH>+rO]y_Po?2$0aAy47(]9#]IYR1y_^'Z8>vYDKV.Zp~Y,8Z+nlrQ%^b)16GYzv0O%-?{ajT=DuruITZUONhxF;6}M.U+iZ/8Rvadt[fx;{&NRt8?~L0=;;4SmYQ=va*Q438qQQiysw5K*eWRi)Hp9altpM+6$SPFn8'2UL%N]8yg,D3jcy-T'1^e9XSym=tP=qhjd.:Kj|]ocaszK=1lPnjBI<[m`12Y*lkUm#]m,LrTb(c'H[SrwA0~qA]Tc[H") else (W9061608.PackedNumerals.value "K|Lk*>zVi.BJ2-6N2;EgM4[/i~CPH|VT3,6x/bVe.@7)_nhAnm)^BM$t-)w/E8;9/R&Dy(caPT~Jz>`aH6Ht(><SsVnMK~ujbt/Uk+5/%%CZ|Butw?POvz'j1{M&|M;v{>(5&}&Q4yK$^B+DLatmP4cx-'-sV>p<(f?,~EW_h#I3~INK{`,w#WC0mFYz1m,.sn[ve#%duSn?-870Q>avoEn,gCe.o]umO#-00{#e&ejfh&npd}$h%wRl:0JZ(>3vuK"))))
private def w6 (i : Nat) : Nat := if i < 20 then w7 i else w8 i
private def w2 (i : Nat) : Nat := if i < 13 then w3 i else w6 i
private def w11 (i : Nat) : Nat := (if i < 30 then (if i < 28 then (W9061608.PackedNumerals.value "4,E/d@XNzi|9Hy_x|rrfM8B]Iu1[A0iDrBnP9Fzrd$C}YMt%]o4U~C0~5lQu47i/ersiFYiEFex2'(Hdwn(p-<dSrAws5Vq2a}JNy'.V-oS0<()g:Gf{*.#ms0urd_*8,_%_9fd#9B<1N)mNjz71hyIiiJjhtGm..AOWMNh]SvH}T&AF:gNR7kM<;7T.:0lETpudX3ZMqkS?&$odAjKV(S/8+B<Z:Ij4-Y.g[@-Y,b7OOS,{35N0n6V/63_lvbam/") else (if i < 29 then (W9061608.PackedNumerals.value "^+I?0k]d@,f6{LO;o)8{uZ9P8.},^:+ny-Vg^JjRQc$wNT[lul}^m8aqd/v5-^{_2Jyg4NfQ'x,|&A8)sG~09gspFM^=c^@hDZek=Nl&w>;if)sm)beFw`EBndAv>2;%_>[p1jg(L4M|S,I6Jmwe[Ws0=LZr7I]wNvH[MWe7K?I_`XzOI1bM.1[H6S.8&595jI%hy0~C`NiLsR3cFu+~nK=qKvo5|b/%%ksz()?~^Qt696sK2ik.}-th5-{?TRH>0Q") else (W9061608.PackedNumerals.value "d<8>4>}r9%)X/91%8Z&9QAf>fI:j6D1bXK.(pThBehqrV`cd%w};,GBWR1Wk==8RKq'AC0A~A+lA{^VxR+/pn#SGXT0'm&W[po8OuQ45#uDo?^(MRo9x0@zeYnO#&di<qgA$F$:f;6[K?xQ$9k.oSKbd?<Pd.l.HSPp'BLQa~;+%tz?7A>cHcZ~x<bc_~m?j`QK-i,~v_e_+eLY(Qe*QD0|]p#]8''>I&Un7QEe_]OG(W*%D}mKM[vYx)ynRURZgSM"))) else (if i < 32 then (if i < 31 then (W9061608.PackedNumerals.value "{5m)%5'O?dtpe6j9R&v9P|?^pvS1LYg'Q-))NoXr.KU{C~-,<TE@B-0/gu`(SPVKt##0E(^o~=2}EfbAJ8l41{&#QN2]|?A~c/2c4/a.P-BKc0[2:hod0]^LaerU@?_`:}M-Tn<)ipc&4Mgk[+Wf);':C>P<,oWMhgnK+dAcZq|^|+o3aINh|HWO;.6Ii,SHx-M[MLN9TMamM>P<fz7?pM5x~W&gV,q=W3t`Uyh'v^`YkG+fNdH1rT,p5.co6EzR/:") else (W9061608.PackedNumerals.value "$*r4/oWKyYUf.CXBmN6npy8J5M//%K/EkD/XIl|L4j{Mj_hyVjx1:(Dq(W'aX}mq{q~Jq]8=L)o|3q]_(Z72xR<HLyMM;-;,ciH`Ono]@t]yRF2St}G[oiUIdhR,`2RM*0scZ#Zv<I(2>J6)Hutug%sM*D-Ka2{h{MV0j(5<8Z+j#zkD6lXLK$h,j,E)xPcsQze:Wpgh6#A2mOvwgNM6a#=EQhFj,0K&.bJ6dPvD61p]Ow'w>wD[+<$VciwXa^KIIXi")) else (if i < 33 then (W9061608.PackedNumerals.value "$0bEzqul<pH+x$raq'v$46p)O/-l]W+D}%sOFCbyu9[eSd+aG5c{inl&^p<|QhRty6?[iLKtxOa9^F2gp(?T$Fu-C+T5vqOtQ#yNx^3MU<E}fy/oTxqnaDu4%~PNGOs}bNnCcY,#XJUT[#jqI+#yLWtQT`V~f]{GY3M]%|_M'%xv)}??[Mf`?wrY5{qLx#(&FEYtH=G6COzC~gWB&I{`hRxx{{+&sZ8M~%Vkvv4Vy,3NGifn7&[sUY>%<lhLoMU-75;") else (W9061608.PackedNumerals.value "$<<)xMb;S#Bu+c(K6+2e>K'?x^lY3d1yRKZi*7n{+2/l/bhe%/oq7LY]vMl;nr|4$Jg#~$1{A|U~g1qk4TtA%1J9q|_3lvxgiEjU*|VfE6mvQcUyMYnd.g1%MSekg*0aQ5oB1z+fAFsA?lv=p(#;S;UVY[1Af5p[fVcDGtz?jFIy;Zb.+oyHjs+'OK(bv=:J6)XaPn5w8:v_2P+;nhR~1_@kIf#7>:wPco6A27V-5}]LVx:1SQTk+Q%ZapT:Qy:y4Pl"))))
private def w12 (i : Nat) : Nat := (if i < 37 then (if i < 35 then (W9061608.PackedNumerals.value "$<AV)V*a{dV.:4H'kG<G(;OZ`Lm1-/_B{x+$GX7H/HAPU]r[1'uvRv4Q{S?s3~8g.Lzhb&jc4a#mb.#0%c]hir7t9.EpF=[j*w>^ISIr**&<3A(]v;-#Ij;i>`)zsyB1MD}avo&lp#/C~lL=~0?D]zp8sn/b9Cg])K[8dxR'/:0`vKYM|}cQ{4S.<;j-+(h_H}cy'/p##2wW<&Jq=8LQ@C&=,]+&Kyi0I6:tXGfI[fUdP_^(o]T8D-|Whx`Vm7/AmIe") else (if i < 36 then (W9061608.PackedNumerals.value "$<Ai`Ja,RBt:o[*P%O6,U[7#}2+@4x&d.EJ`jXfJi[8fS#dn+FYxPlHBDe9Ts<(mII$?6kma^9t#VF>9spq*3c7Z_qT4g#UmNux7F?p;Ah$J@dOj&9SLFl7~bb{$8Bv[+9|QL[e[wR}m?CyqVn>odOV}|hyu3H`<?}G_rNSV.t7a#]uv1I`Z[+wWy.+ILPyuGh<>;x,R#SDlY}v,P0Dzw9Ug2y5EJ+FD]FY%g`*ExdWqJA^)V>r#'IP[0goCb03Yjn<") else (W9061608.PackedNumerals.value "$<Aj)qCJ=XA_&kNWCL=c,VQWP5FAe0KEZDj(=@M#d<L2w;S$~kL}/z8Z9tVSL8pEl6t|x1moFd8jtCL*?I0BF13uZOu^Ae&dcpQwxp}g,<8e7X/qQ5d=pJ]gZx*d{Z?9=O5$wJ)sssLy9G>~y|jy[Q#er|-I.4#'GJBJF8U][G[l`t<XPQX*[o1b4M*>jYHhW$G<3cyo<bcQCV9(^18JT8@xwNv`N#dBEPUiGnuwTZ8[V6MGm^ltoU-<'Aur}q]J&.A"))) else (if i < 39 then (if i < 38 then (W9061608.PackedNumerals.value "$<Aj5PrW|&he4%HnU2i=O2Qf7e#g%V$Yr@]X$KYif#%S@D3c*3&Z9y{<6mCo*h53+#DhIE#[JbQ-4IOV1p<sq8gX@OZ+[PE15=-sn(~GQ5D8%m^<*}MSwoZ&ZDNUYD%/2pJg(.$%~>b5k*A,S``<;QPw}0IF[/Y7udisUyEwRW1r,@:UPZ`;pCr<sJxhXe+/My]>B=#lZmpZ]VCwfc>0#YlQJ,?RLY0`EQddQNtadymp-OxaaQxmA3rIkXsjcuJ]H@(") else (W9061608.PackedNumerals.value "$<Aj6HF:/^*vqikcIT=k,{`+wTNfqT6jZ/)#`IdvV?35&b<qN]=vH^J,0<v($wYHqG>K[0~DtGASybC9X/M;,gEq{(khU?Hp'Mo4okjfCB7}0v}t.IZ_QN4qu8g9Kq+[8UMy-3[HO-'0c5<Dp/s5;Vh#omYw{Vt{o{n3.kc(GdoDfk+Sp|Gs$r<K0)<@-}@%ZVL=5+9m9}rGZxZM;Sf4.:gO5{Ts]<[v@%7n`F`zn1Vj|q1&Zn7<r@[pZdy@t2od_T|")) else (if i < 40 then (W9061608.PackedNumerals.value "$<Aj6HKHW^Me~h6,vRu:-*qIW40^2pqk^k^J7IUF)d3,B$*(gKClF/yj46uFL^:#SoyyqpwDbN}=*L/ux^IJQ[ai_8:(>[@p;XjIJC,N:3Uth@&.SV_K7/1S^lb[mIA#I|1Px[8^eO4v$Xqa1NdaLj+^u(IZuE0BXP{HQ%F-]}4Cb2QHtUJe.^-Ut@z,NZExMwB4.AC*PN<6z]3T#i[g^_Ud.wt>Pw%_?IDi_Q}A*Q]9sj<k>9,j~mB#$1C4>P>j5iI") else (W9061608.PackedNumerals.value ",<M%(e|EN'Ux6WzPE6Dl}cd*+8~-ThB9QL<?$?cO%|8Vt`VIT[g)@^P^X:ELI~n}gFbb_'9#yK@S8VtyDb2tl;dq)zHGSex(0y:f4a`jQGJmp(,T%N.^|t0(Kp,jB~^(%9fm7Q3nINhXlq8/lm4z%u:Rk{1Ot9hMo$1eJveO6.jODj3hc4=@3&Rq/CMHUK+$eODC)e{*c23GSRIB,lO@|D*[1]=YdXJs;*<We]d(?+{Y|~#`?O-K@@6ZukmT$yz4N8"))))
private def w10 (i : Nat) : Nat := if i < 34 then w11 i else w12 i
private def w14 (i : Nat) : Nat := (if i < 44 then (if i < 42 then (W9061608.PackedNumerals.value ":Lj4Rtx'SP.I)Hx~+#kjEjIuwcD[tUuCu>Pq:3aVn.c+X[|*(BHl&Iy:ac@+jg|5ja3{PW}Dk_aZ}b}bOD<AQE{4O'}$IKM?S3zTD*Mz4oJx9l'4|i$-BcNWx1`3>H>g62#Gr;1%<}S8#C=nunCVj&:yjTT@'oJsaH2*]}QPMwGh_;EI-j~n-Tfq~H^QDY?P2`>AzfLM09RV%6$mXIB=eMGoL;8;n1^T;Pd*L,_fX1LP7%0E9qzPqcyx|:3CFk7j1:") else (if i < 43 then (W9061608.PackedNumerals.value "@Fj#,t~w2%kfwRZ|U=sf<:h;ErOhlp3/Hs,U~C@W5>t.P7)ghuM%b^003SS$S<:]Tl%qUav<EBXw+s[T.EFX|]%*=4w6-Cb+K)C.Uzm(Dd;=+ZSY~N{Z+Mg:[:'x(:1mhF%zL74]0QSqf{nGWxExc#Fnf'R3Cvwt;yOUFX7Py`}HK+*y6+T4aO>F*h;MF}S0SKOo[R+)$^n^[2]UE`)W%;u3f?_I~m$u%0{OPfqZ*sz[k/Im~Ev_H^#y%3r^;[?F2a") else (W9061608.PackedNumerals.value "QIK`*L+o;cPbyJ7^Yl[)i7~mOrXw1J&DauZU:|*)lO{J-w,ITcA.e~oQ0t7W(Dn]iXll8:.k2(w7]*NYGsK%20VgjK}nB}+uIPr$`m/4H'KU(b`^|.:1z:eU#mB>}k~p+hEC|=@ZJ{S#30LKf.k>r9ikQj~[tC7Dmf/VKLzxUMcd;~RB<q-V{wjJ|{oHv>&IYZnFY{=FMCDJrSf9V-bw@mxJn_52d;8}&+Wy;1QU|l~._7WoGeKlZt3a3#?tDdVf'6"))) else (if i < 46 then (if i < 45 then (W9061608.PackedNumerals.value "4,E/Ys2^kAVq/P*J2_34o/])g)ku<05f+zOD0$)z/;Kd&OU3eU~*WAQwo=I;XE~-7jd<jtN[isb[K>;JH#u9D[+_w5l}NAk)Bce8{MNemTyL-M^oJE07,vo[=^.)ub1@KIjWR4Pse]]ofV46)>].~v1q`)?Q-`*NOtwRqovSGf,U,M1t%}?o{B^z)8[#?PduLOzz~zTZAG=,$2kGfb`U;%;j,c_8-<Jh>y[1yk'8`H4]-(RXGmMVP5_#|6^cq=BX2") else (W9061608.PackedNumerals.value "^)pV:Cn?s[4uwYXBplbk]t>4wm<ZVS98X%TP2SNs::HUghFe'sL+-jQg-t?ClBqLy<GE[@vtIthpw0)xVuTroD~?%#}-Sa7VXB]A1#tApFt.fA><%uiMbwa=O'~;<pqXNo=^~}6sSSka6[f*ReVF&:}i,K.]:?8QQ=O&_[u6z:&l86WQ/%hBYy{j:q$wl|:A);9hy}S#uXnSX<G>J=@(*d;gC4a.%W]#^oIk{3c[j='ee7DD?oO{6OPs_-;ieFmf$&")) else (if i < 47 then (W9061608.PackedNumerals.value "if734KN#',[j&'>V[1'|:$S39y/.J`-Zu8#NX#KIQ|uQI_n@?GpZ`5@^5hUD]u'a0zmQ#ecDla2hS.h<9`i2.[UK<y+7=UHd?VUXNaqFNhV|yPenurg(]ZiWDt92S{f6Fa-DSWte463:?]9RC14.NU|e<xf2xH@AOTxcm%{&@;6}xE(NzI9>6;t&-r(`ZI:hteqO~rLL)Z+3do~,D.A/F<uc~+,4)/xHv`B~TrlL{gI,YxmU8TlI,6iV`a#)E@GR^p") else (W9061608.PackedNumerals.value "oUHmMr'/sia0&il<;6?NlH.YRyxT$,IlAyc`;`+.n.R-Z@?x_-2=#<I:TcYd4_}^csgExV?Y3}Kn6+-_p[HbA[yIeb5<dW9x&1RO8ION6]1,WAduww_A_SCN$n^}l3K+7n>ZaLMQf6DtYyTokWLbmO`9L*{W2_{uV$p?kzyg(ekO.[6bh-GeR=%<%WWn#Q{z)[3*=IPqG,^|W:ZXcRxvp}:`J{w(JtGUcl<#_6T|(Z#[w(P=g]PsjV`|0U*vr^rCAQ"))))
private def w15 (i : Nat) : Nat := (if i < 51 then (if i < 49 then (W9061608.PackedNumerals.value "{X#n:y+7c*ftC%D'PDtFq&9T)0u7KZS4T4PO{A5)bU684vcUs+Q2DBt;}m:[9)^^p>a;Y$u/|aQjn;OHGV;.Q9Er?%PQE<Mnkg/Upuvn&w6g|M3Km3Mb>qD-V&1xnu_N@-obM<{yYEj7o9s$2L]~(-51Bp=~<5>lq2JSe;PZlqGNsTN#F&sE[[c]G~c#p]qGaHG.~lj1hP5KS'<@]fX)B#2$7oe99@X6kGHWj}L|Y:nn)FWdj5qj^.1x0N}56e/#-@") else (if i < 50 then (W9061608.PackedNumerals.value "$%%~c>KQ=S$y7O6:us3{.QD/EH|OKXFa:<Hcq|{_^cp&eOTD_&l7D_[ebKjsD5a3,-85Lbs|jGqX4%p3_L^',JY%gYssw'[dbTO~jkd^?=|rp++N`qw$h/8-Zx8Aq*n#x4O;RU}$2vYAAR)ccXW6v=Obn{owM6LYF2B9JFMwQTD*b0,l@(gbR9d&fBZ=)o_r'm`RWm`LG1S?B^.F5v-wg@.LxNEKBCm;yd3hN;WLROHPAJg#Ml`+wYD7g.WvN)pQW>b") else (W9061608.PackedNumerals.value ")$>#HmG,}p*cGx@xFuz&n2:;Uv_wO`y:b;*9k%*`8mHq$LL%%lpO#]Z4w/.Gy3~<*5P5CLbNeqlII[EY>5H|XvU+23mlG{In(2Qf^9)2[qOY6doo$*<Lhn-S32.c+a.Ba>O7YuTwz}zZH^x]k6LGNNTEw071bY^RG.z14ISL;|:g*/+u:F&:x(_vJWc'$$djca=O>)gJVFTkw,J[$^mcW`C/i-CClnp-<qdRuj2VBc7sFawe;}j+hiG@/2()Ws{l{O"))) else (if i < 53 then (if i < 52 then (W9061608.PackedNumerals.value "$*r4@Wb|Ss'0+_B&kv59?YT^p.jc%g-|'rga@,ESm#-}vDOQ2e8|0x|U^sTSDFQH}pCZhy]2{9XH#LhPxbB:3&@WOKnOd.1]'N%&|o[S2,7j[nYi.ndR+?g&EK2F(+vyYG3K@XF.~o4Wl'MxGlSx05PTI*}d/n:5gRH#b]z`n7JxH.1WO>r^@).WZ@oYx*|G(Wt+#`A~pcDy'|10+2ttnq@S_S&eMq/a^[&_K5.d'JT_3'@Ot;Z_`yZ)#`w0q+<feE@") else (W9061608.PackedNumerals.value "$+8FJ8FKZDMsq3?QV295np0@;hty=x_skt{s#>lG3u9tq'spv|sv.yU_2r3Rog{xh^Bc17Li#+H%FdE[vdYyuf,I3AIkE.E<Hmk,'$T<8Q{UDCZMr6aC{h'`g.7Ro;7RM72}~E:AE_@~BAi&@BVN=_schh=8/U6;-?9&5$R8kI5(erWg-7LMB%NJhqNH2(mVRKz<cPvbydBfkLh6%@j^]#,1S[L7LVGCpUXNJ#8,#FMaTEl;~=pfz+$|MDR$#oqhbaj")) else (if i < 54 then (W9061608.PackedNumerals.value "$0bEzqyrH+A[kBzne?/+qbUDXmbM6H=P=WGO^SC9Ds:&FOzN<>RwL&,KZu<7ZZSn||)8}ZOS#(AVqh%HiD*njm#)o9y[qCLxH_@h7Jm*zz.`TEG>z78e~rpT^^Y&yw1i9g}k1M^PlClXIY?N^I(wuA1f1shZ>z8J4yjY5,V~_Gc@+1irp.y0a(Hd<:QYNu3'MmMN7BzSf4,vLzoms;)]-uhz:l9@QoMkt1D0NVx];uJ1y#DsQ78?1{Q{qvQag<Ss=jy") else (W9061608.PackedNumerals.value "$1(HHZzv'X&-/]y(6P~n5tga7M[Xe-+8AKDNREO^^{bsUZU:Zwbo,-^qyr#ky^C}[oqPCAf8ygt}|'sVc#0Mnvri6kf45I*i4D0Q0;i3*]o'EZNU?]qH[dfN*l${C>bLlq8I>4idXV&}DX&z1?2~9<jKh&l,;Nzm?{}oiUh'xXpp4u7%_pAE^~Cbw;292I^1d|8m67jQ{A|_g0`Q+E`0I'62U0w93en&@l[{xDy.[zZvTJx6T<^6jF?wZE*pgsFv(~M"))))
private def w13 (i : Nat) : Nat := if i < 48 then w14 i else w15 i
private def w9 (i : Nat) : Nat := if i < 41 then w10 i else w13 i
private def w1 (i : Nat) : Nat := if i < 27 then w2 i else w9 i
private def w19 (i : Nat) : Nat := (if i < 58 then (if i < 56 then (W9061608.PackedNumerals.value "$:2$2)At.z`<(;gj=`Hg0o5|cJoK`%o2Qw'Ndw%uLN*wJ]1hM2)$:+xs#j-uMv;#w]9J@Sk9YDd2FR3X_L;l(Jy->_D1e?c%(skG4M|fI*w553P8b,Uu.~COD9e`gqUB*V1y`ISfcie#uj;0dDa'Vf{]h>kzw%/dNzmH+YbtaO%La<qDc5pMo.J}3uccEl^kk-yx9e3~JGr1[V*3[%0w#y>-m}z0{y?o:voxn|e{heATK/`XRV3a0La(e0J?O/v0hz&") else (if i < 57 then (W9061608.PackedNumerals.value "$<9#;>]I%{MHEyH7P(Y{S*u~cviN8.+^giOGdl'n7N7S7~eGzdCK/=<SM]},Ld[}$QaUS.AOH.Vb]q]PZ?oMQF-6sjxUGS@`n<_[5M.O/#uPl5@?t0)-A{2$+4qbTcgv-IG^o3DQH.AQKFJ:;^KIWo)ra$@R~F#0j7<d_~F|nzP{}.|3xH<Q-w7vp.nkR`-Xu(7lYw]M=/bufbca^O7^QHWB:2y13Qjspe4[Q?iAb]6oNp3n?}I-+:G+H$(ryLk}w3/") else (W9061608.PackedNumerals.value "$<<Y',-^HZ';V-P;q.@ekvx~vaUwg6Rr^2{-UCyx+QQi$rGE/J7I^7bq1Q]K>cV:jb1')]vY'+DMnjll9#{[^fsQ];p)`-HhehjE=(M`1g#dNYL,L:V^1Nf[O*0F~q=[rpelpWhHnF;7?H,MJR'wllpHCLIc/RMX:el&sR>,7|4t%HOjyuK,{<a_zVDVQ6bFx=:~o:Jhnb3VBLJeMIYLXcJPB.18~FQki)UFrl`#MOnk;q((w.^@q9YIG80FkaC%xE#"))) else (if i < 60 then (if i < 59 then (W9061608.PackedNumerals.value "$<>0F{o|9uqD?b4JZfY{uSS`+SSa1t2m>nJ}PoxGQhi5cMRf`^8.`'/mhK~Hru8kQj)P=M(DMIHgj[UYtaWb:K,?wlr?e<&Dd,JQ&^^4&~D}b#zWCRj6?fWOK]uX3k.KiK'I-cu%$J*}{5]}c8SA[>9Dz<m4CX3DQ?pT+VO0XPOpQ?XF/OHwi2Z:tZ@%*j|Daqc@3VQ[D<1q&V'F<O)?ce0+_D:9>n2B',%i@r(*8qb$%ZO7:l{R3JLA`j-Q>Ke~dq*") else (W9061608.PackedNumerals.value "$<A<Wt[4wTcxT'^*vM5R5r**E{Zo(@B5p5Ro`5Dd/yMH-hQ1tR3l(zsU4BBy4=B.K_eACPh<N|)7](/PmdGe$]|LuF=<$:987SZW2o,YC6.5-P>]M*HkJ|Z6kORG{$-vNe][@wXW3s/wtZd^#$9_q@;x$kRjJnIHw@NxnR0u$IDlbqaNn@o8*Jq}glO<nfwPp)|+{fo?iq}I(UOCPDpVJM+$:J'^fY@(Y*#e07@#UEaIxHk5Mx.+juYmw;V2OTW1Gg,")) else (if i < 61 then (W9061608.PackedNumerals.value "$<AQ_~eHu|6WLrrV1)bvyO^j}DS}B<Q{orXibsni~K1Jc#uop?2slGwjaWF~F}_)X21.^H/m2[[I[oo:+{?(|09tG}L:Rg8qB/Kp}%().;1F3{IuBdh7>7>?{M-.}Q?UOTZ#T|=qObnZc(U?mKg)#wTZ[[7'<Pxr,ge[eOXvH/hZ$;-}_b4cyqvi?gE-nUEs|v@<I3-V{.P|N8,)>PAW2*V#zyZiyh+(4aX.?&Jsm#Y}|]:MZ?U&FxtWV=psJ#O&IIP") else (W9061608.PackedNumerals.value "$<AV)V<Mb6JrjQA>]#7ji64ExM=PN~>>hw~aZtUjCxQOgvj50;VL6]dOvz-Faw#ts3hF%:c.%._#lh9|rt^>a{ti=%LLUtHF:eQG,Lv}QdZe%{v6BkqH/G[v&/4wJnS&1Ub6H[L,*:tu%:[#iqX^wr?+N%dn]1-,n>deZix/t}r`Dj/2ic5A3#`.mZ_3{Frkrre9a|3G-,YgKlXex^^y;8`hczGWHq/Q[H2D'dxv8mJiHGAUd@gKAM4wcTU$P=}f>F|"))))
private def w20 (i : Nat) : Nat := (if i < 65 then (if i < 63 then (W9061608.PackedNumerals.value "$<AZOQMqLF,RA[u{m^LibAJLQ9q-j[pr24ULL*%8blA66xqf-.ujvnSaGJ}7/;`3V2o^ZoO{<D0N+EO}~JFzQhn<c`Q;V=Eb>gmi}acpaUhL2>7}~kLtAXa.nj9J(KJYyMF:]zD*()=j:ULL=1=fzzB6^um,isYhw*cZ<n9AU;W;kR=H=Q8UBJh/$gZ$oz]~)Uq6O[y;;U>s<{_fwOuzxa7UI~H8h~.mc:|lEAGoFM{yCC@X(`@Og8~i1ipFB,<BSQf") else (if i < 64 then (W9061608.PackedNumerals.value "$<A](1S)z,_UOO+W>xo)lmt$d3RR|Ey&_FO6{s-u%.F{BuS<VBfC/nRi6jH?Ms(sB&0aQ]NM>0@KQpl,Jd'DWV;,$},{6[rmi%$^@+]Q6+),zF/Ei0>(?P1Di'*.wXXufn^7l]L&Ht_uj-Z(mYwQ+P-QpQ}X-c];`51hn,6DU:&8Q7l7$P-FkyW>5jU8>X#wT>arz>2cdC&ZdUlLdmZP6g#)tzJ7aO(?]j5{+hzot|rrA579S$T:E4w){Z?=*#sh$JH") else (W9061608.PackedNumerals.value "$<A_vOwE_KMO00UkoRIXS_K8qA/$:`}~?J.i63X[nKK+DOE`V3N5)76Byx&Cau)n=mMC8z;ZE/d(>j<'~zY)sl^P:&[wwW;Mag/2Go/>:@5hq]6d%?DNF$KOn?(#SlZUoR$EE<5d*).ua]I>bW}HUC.^>u-VakZXAz[s&,+~:l7,q889zQ|w{t)0Fhzk0t`+U<1WT+~U60Jo3#AQjI'(WmGXmXmTTT~tg@&wj$eoFsE9C<dsQkx4:+T_,t#qx{A279v"))) else (if i < 67 then (if i < 66 then (W9061608.PackedNumerals.value "$<Ahnh=}YY`/^:C]kTe7bzn6+$,aPc]s.5l|:'fWxnmszu7bb(Y#2Z^.W0kswMqyd|sweg;jO#da~>Im4E$3-Uj7g'PrzSTvfFs8Nie17yT+Nl@mKcUguICb'-8ux$?2HX/$>dt[^Mkt#p916pO)`Ey)[N'vHW;?C9>0.EVz9hU*u+k^5k.Gi-Xc-6nosGGbn}r<2gS&8{1mVn;;q/L6>sVe(=s'OM=74U]+&QZ1xJ3H.y(s9;-ZpqkSn|Pq*Lph%'6") else (W9061608.PackedNumerals.value "$<AiZ}(UL3A3`T?M@m<$YwC3R4X.5k>aw=rxqWs{B/<%&&=MBo]~N#^{i&-+l4OK9$.eC_LHsU3R{wh22m'&_8yg^Flooj=Ul:{8jRl(5=2#shZ{YepLK/[(IX73d/iO~(->-4oY<o$0KNegWGQ0qVX@>&tnr9.4&(ykEuFeB}uox|_=)W0J.|<PyqCdj_DgI-t4^UI8(~C3]NP~Z*z/7=2<fcJ9<';&pXA##J1CvAqvJYltYl{oQO=A>Z6$2RhzSQW")) else (if i < 68 then (W9061608.PackedNumerals.value "$<Ailf35^W+#YQ;1S#A-NrCm5fjEm^VcRtF<h2l@qj~ikC)RiLs7R+2#5/C:6^sZ[K=c03u>gQ>vbGD2X;|KA(x@txhuN1*OGK<*Q@a0>Kc5%{Roaz_BV1hsI[j$aKv9wsY@kwVskOVsZ}7h6,4Mt|'TNQm'hZ/+H'hgD2bjv%cSz_<qi.-+dC}&@K9bG;K+{#J9M?joHn-v#Nh`(qnnJ$?1{JgAEFsrlfAe0B6yT)M2IdT}MgPcliEiD:W]g:6rGoS") else (W9061608.PackedNumerals.value "$<Aiu,8[}u}gh%9t53:HU}4-4b=O<Z+<Nw1$,xTiqUYj[g8d3Til2#Rw#/O,jW}nmG-hXoCoyDdk{YWMY`iw~DUFvqE/li5F:mg5dSae7xrP}8mFQwx04$JDKQMQ6bkwKCdF5c=jPd<ZMw$$em{Q#7kQYjheq.vt<qtQ38%>zRwlcIqU$>9E-jYb7H:>Z<,.6^#$f&]cAcUXLgjqBUKw}eb,B``IE*1tOBmwY<aXEs+N8G<g>Y>.NPKZpwm$z&@I-7l"))))
private def w18 (i : Nat) : Nat := if i < 62 then w19 i else w20 i
private def w22 (i : Nat) : Nat := (if i < 72 then (if i < 70 then (W9061608.PackedNumerals.value "$<Aj%`@eSAQmm[Qg%`pV9/7/Nl?$DVI_<2aJb79k:;x_H>.Yw^FlheJhByTdu7TT78UD&T>8~EfqpQ:-5r}5uu4*bmeL^#*tGuL~%?yEuox9N0S^PpyA%K<on&q^L(7f.{51mZ1Lg>)P?Js[&7+5liv8x.`mv@}@/).7cLINcq_{Ge`mqI/w8AIA7ht&-p'auiYb*}4Xkc`/ksW1(CCv|+7(ycz|p-hIm#AyJz$e%arM:C`-|t`@tdmz*3B,L~FdE}d") else (if i < 71 then (W9061608.PackedNumerals.value "$<Aj2JiZ{LiGO7G_EB?][RJ9.cD*Su7g9kZl&lmo|0WhyCKmy4,4[<TeJiF3}|}{FFoq0X1tJVJ>KKzj8W[[tu~Rn2b}4yv|eIX8r$uJY~MrWMDJltcop%wO|oURjYszmRA:ZqahUj]RE6C$4/xr3sryx#CdV$bzYG?;){Qv|1>wVKd,SBr/.(&r=RKGkEwTV$-m^iT6osrV%Cs/uotiVNq$Sj<c.$xS(v-)ivAPIX[:~uO*Th[[}IEQ[U}CgU0G(:W") else (W9061608.PackedNumerals.value "$<Aj4|MN5qeU6HCao/Lo{Pg0<f{/ffyK=bnfu.Q#9*l(^m{:e8Kik)&J2.f.%F;VID0l@VsY[X=texHNi[t]|I7ZAQBOzp,R*xPV#$|Uo~}Nsgnvg|-SDuHbVZ*SSMaVK,7>QPz=ihov)|Ra`|FoXWoN.q;DJ3*Zl7.|7Ydb<+@ai5q%k@2T8$PH:3a+X2GeRoJiCTf^?U:1r]n_VX]ZnCwvml(.e:1/K<7CV?=|T_<T,{kf2m#A+z^tI'c(&259}t8"))) else (if i < 74 then (if i < 73 then (W9061608.PackedNumerals.value "$<Aj5hvjt%Shu//'.J;y/#R'|h;<:}C,Ap@~jG*;vdsUOGOn;#z6y$kFZkS@lX>]ihUg-e%n3K6y4E5M3/twBz0QwK+^E+P]G4<&i(HJHn)2Zo',V'<tXSkWrG'%+Png((Ek50x}AQ~ZXHsv`@oVrQL(bT>R<4S{AMfEmbse>.bgOPA|IbZEox&vWlC|cm_>}0_S#4sVlorlzZ6-Fq5?%X1&&KHA795nUL2tkW:Hjm)X(u4,hm2V%H1dd;}b($le,t=") else (W9061608.PackedNumerals.value "$<Aj6H>qF|3F&LJI{wh|Pae}Ycriy{3?QFtBC.fr.2uO.drxy|'1=J}1;aX}OI/C=5-T+SZwC75cw?ci?K<aaadmfegUyCfWny|c,y]DpU%-i?ba2lR7+7HA&G.*~Ibe~gG)6#`;ONgK$CZd?_'VY)Eg~%1PmSSZ8.n675NHYQHUg*6wNl`)g:X:&O6_6q8wE{x1DZrU?7&mPH^)G?TvTw,S-]7=B9^5B,<v9oR3[*7g:R*A[l.'tpHWEL=/UM+7IK&")) else (if i < 75 then (W9061608.PackedNumerals.value "$<Aj6HA%v<2a=||`gMLeJ>gHp{Zn]7.uG#u%?qh@hrN?vI92DJ%yB?&>ym;cdS=u{fcKe%)&Ya+0Npo/NRFJQBwvx1vsVAyyk811xhVvB@WS27b{717Fr)5b??(FFzcZ9k+9im~x2*xTTuB~swJd%qSP=b8OE1?O~I)qlg:I,K*Uj9#x=rR}Oue[En%Y'l&)'M9lM<;x4~f%Ht63j/)XEUq,J-.)K3z}3jN7gk-`y_LQb=^_gl08JGm&+RYcI9-hA$J") else (W9061608.PackedNumerals.value "$<Aj6HC0Plr_'H*MAtdrk*uS`TzE[NqPdgV.Hfx6Ik`j`9U1H=Ytjr7OSdCAz<m?rp)i.FBmwlFZ6>+yTMB.F@g_OdBbWv;gpP*M%KJ,BX&'AcZ[q8CvTUqZ3SrAn=FQe<Lf{Q5ss;+I?8^;dsO'6do`W*tN}$b'N.sXP6$Iu6xH/XEmI1:4lXtO1=jx)eP<gN(%kity13/X,r?(9y?_7sE<ZaEvWGCb3?;<FpQg;oV(>{uJFvCh7]*MGlJe8BwhRQ/"))))
private def w23 (i : Nat) : Nat := (if i < 79 then (if i < 77 then (W9061608.PackedNumerals.value "$<Aj6HGE`/]TF[4f_`>{1VnqbUm=qY&ptl'xb1FawF$ZZEaa%TV;a8U~F&oxbSp:h?)1}K}Td?iy;ns#5,+Oaw1P>>9pqn8?V]R`A7,'OMf@;%XL,%6X:=aSJ[0{veXE#l^gEOb9(k[+r-Q~e&E_<jU|1~l$&]u*kU/u(m&ef$HNn64RtTpGh?_r4J^99RyjM&%PG~GEot@w?>udabQR28qA_6qLJ_S}d3J4KIk#Mb=$;^cdVkXuJCE+xQ/gz8PL$wp") else (if i < 78 then (W9061608.PackedNumerals.value "$<Aj6HJTXW#N6dCG~sN~@cx5o_8|j:6`R0xg9)It{Vx9]`wVa.P75(K}VL8+1bq2W5n#@z^'Z'&-9it65ShX^R]iO/PG[|tb7:6<4A;H='XcN;s/&K6byHR/=vzA`V{ic?No,4s@-Z&as~o8ITBJ@WQ;@{uSzJ_EP~,+UXpVHQFk@J0cUHlQ&[j-Fk>qcNIW~_MgUR>R_c*%>kxE}1_6{E*Qm:^vq.^w2><y_Ubw3S9BQA(|+ussAUch0m,?Q?<Ifi~") else (W9061608.PackedNumerals.value "$<Aj6HK3dO`tX1~E-A|3`gsg*W<0~l@}Yc6^p*&jTVoA~Qk:;8oVj;M{V{7^uOhKD[,+/c~#E~U-J#)K@M[y?rl,7u}VX%f3qd(]B;E>?5mO)BIguGaG]9kd*);[soiRm+:s=?<k:RD>'9)1-lP+|Nh.Q-<j>9PK'-DczGI_W^<>D&8|Aa*%dt18g/m_TR@B~ii#vagWe*'e4`A,tq=_gs9.iI'8ayD9p6C6@%Yc%vY.wraCkO[cIAg@qo/8-E8sIVv"))) else (if i < 81 then (if i < 80 then (W9061608.PackedNumerals.value "$<Aj6HK<T?|?BnPwmr#Z[<`5SBzm}v'B{VRX`7=_,Cvt_@v2Nt^bTxTAS$p1Vl)z)azLz2ud>gD?r^W[2|^p'KE$y1^^=&gY%+1Bu:4Wm7_R<LRNC6Y5#F';6<R;)*x0]Wy9oPIdsthMhA[trQ?Q,Ek87BY/ZMEDiX2LqS3DfMfd|0i+'@+mAq0|NvQY@.0gJ5zMtKxs1@nOu&SGC-.Tr)eFllE?W`qz`j*x&]Y,fw+3'>B}1'ukP/<u2BbEExN`{V}") else (W9061608.PackedNumerals.value "$<Aj6HKHW^V8Ms:^<0K(7H=[]X$}Qy`do>#Q-h#E840@]Iac<F)fWrNws<Noyma0X7LWK#u#:]A`15,<q]Q7[Nr81:B]_tQZ5=QauH';(9}p,wA.2e3;`LhUHx@2fjcBK?4/iLc{k4Yh6A`lAq|rnw_)>xI^h/niTTf[x%.~@mBl`Uwsymr^GdSRSb)08AxPY+4SJbTW04p+n['QP7zY%bADu|c]TFRU]}/XU9wU'~k|02t&55M|IlOGwQf1m+n|lf;")) else (if i < 82 then (W9061608.PackedNumerals.value "$<Aj6HKQipwgip#_;O)jbD'k_aw|_aXOg3(g[xLc|&7EPvl2Q?(o2}d_S`8<|/U,53tDsKaYLei-w?lg[gEw-vJzJp4|FxJHyZ5X2zjIMj28/1z+XMjGrKB{7lvjVn6S>k]LH4Ae-9?tN-|`d%CwqCR1bMn_WA0EWLO]a'AlNh)a5Xnm{}$t1HhjLkOzgr2.b0Gq~clhS7+=Pw<Q<=UJ'jMF+NJ+z7dgxGDvRs0lg=aky%SmApq1,V<)bv-@m&K>LIO") else (W9061608.PackedNumerals.value "$<Aj6HKS{)6^Rh{WJg9^)S~g_fmU*J2G<8`V-YT>_];}/M`}-(`fps/mMoPCzTT[.Ns}8)^kqrNJeZDOds6>y)~z~mjhXJwYwAu@(X22n^^O`ij&c:iMjQ*F7pK-8ZlkO&1qqRZ}/)K00tBgWeCBf5twb_6b:]jQ&8SiYF)Eku:+9,G6lypI|,64qY1&y_#.d>z^^n7l%}?Y*LXAlPf>R<d#(^*Gf4U<?BKRbfqZ/`zH3o[/&B.MaR1c=1LcPdr$CAX"))))
private def w21 (i : Nat) : Nat := if i < 76 then w22 i else w23 i
private def w17 (i : Nat) : Nat := if i < 69 then w18 i else w21 i
private def w26 (i : Nat) : Nat := (if i < 86 then (if i < 84 then (W9061608.PackedNumerals.value "$<Aj6HKTY]ORJZ{*BD/SylyWT4)xhB2>a/5ig,We=oJ_b`%2ztma>*c^gS}.%R//GB1UvhZBiu]+vK8n.>^38y^,'&AbwWmyP0>vom^u89eathPwuB.%,[gV*+p&K5gPDc[yLc`:Sdny:{s;_Bh%ioypf3aO].+T3x$Ibm$@^sF7O}Hjv)j#i+,=0u/cD5V@`8rzNp3#Rr/1>-(pb#hS5Ck5'UD{ra#RgR377UF?C?|HUjQpjG~bk,:ubV=c;0PQ)WI") else (if i < 85 then (W9061608.PackedNumerals.value "$<Aj6HKTZ|).1}X/qM2SPy3Cu*Lg5Rb,KI6<|5yc?@m?o(i5d-RjCZ%pQw4iDb6O1/b9ncJ-W<NRY.WfsZyL44gIOWGa^.h2qA,;$mF#wZ-]j{.7Wt,VGh`L5Zu$V/7-IYMR99RBrkl#|pse(T5II;:[5b?*hQ5(kr~$/7]YavZWh*>IL>LYyk'vCVe&e~VaDjE3$LKun*>Bdaj7He$u5@1Bzs]Q${w$7I$t18C5R'=Em^.uT-c1YGCQ+9Bk{c[$$zu") else (W9061608.PackedNumerals.value ".pH>+rO]y_PlZdd:v}:)NRw?z['H,@R]KwgTTK:MJ5kJJ`(eV8,mJhuScPc&p56dm@e6mY50`B:x5dFmC-Vt:Fi<wGWqw:H'=gZ0aB}mf.Erki24-)z3c22,x)Q>K-p:ts?,oQ+$d4~2f:i1(WTY}b=w8Y^Eks&QAaBU%^x_m7J-l:{'U'PhveX9eJ-5f^b'0z}x$/:j;_3YDRxJB?jtRYxl=bBAkezPn'ch2O>|D/5?,SwxLwn*'oL~Tj2'i%90$n"))) else (if i < 88 then (if i < 87 then (W9061608.PackedNumerals.value "4`b:|>w9?|G8S?s`&BuR0>JttH{3vw&1:kuv^>i5)hy%o^cVcF~9HR|^A5$+T9w5wse_vj)^~DzUzdzt{@A%.+U6djG1*ltr5,VmTU/@g$h/=qoX4}0=B:iPWFLy3T}HN+XOkF{(8c*'`H7T8np/N-b'&MMM/#;'v-3OuL~'CHvp(:SW@R0u(<(W-B6TWEEAk5]~+fpzMvC([/}[L0uQiR3p<)*?E4XYccWgR`^urPa3;q=/J64/UZV+H&TL}EYl7w") else (W9061608.PackedNumerals.value ":Osu9U<;PHi`A&/6P[rwVA;2~h5AK2?3bsCy.kZ3S=[XE#t4^2H5uGy`w#=X59-/~l={ivjs6ETc/gdprJRk$Hjs>=AP$GtS4GyFMWtR%'5|OVZ(YK7GvE,?#WJelvq6OC7]CN#2OBaBM2;W#0o?4Fo&Rr0w]5He:66P_SThL){f_C#EU~D6yVrFuuKQpCP<}JSvH*t:>5/NqO59nLOPBH2YWc~xHN?0<~r~V_#L6~w@_awrX(dDE2rNaMRdK#QM.G")) else (if i < 89 then (W9061608.PackedNumerals.value "?yrj=Jzgk,_Nmv_+^>;)=^qxr''}<N8pDn>Cy}NT]@m6:<D~7=p#lq$ksDj&9(3O4aURd|.[%96B84|*t|~983vf.DUdha5EZ6-/l`a$d4drC3H-:n0#|~*7N/nI.h-p*R3pLL+gW2YQ%z,0M8$EoXN;$X}G|*H-`xWl41j$I}Bk^c4>_LB@?'[~)cvOI~BOW_{1nr_m&9Y}L/#:N1NKcl;;Cgu8:$;X53dT0EvyZ:cd_,5cjP6~>b&Lc@8%b3JdW-") else (W9061608.PackedNumerals.value "@@3oKM7wfkiGF/*pb;.sjV<+JM^4DtngN;J2&X+R`}8:96vm1J#H.MY4h@yH=$Lfq/DELY=R$_0UGU@G0hs_+frMrS]]^Ks%@NLU%_S#/mZThH&~AY>0m-U6r>k9jXADOi|Y0>M8Z+*~>xl<C|PXE#pSQHreHVUoe}@l$3J{3b&#mUT.4=m+m'*[[K2MCFS6kPkN6KUK)JHSNYCnbdQl)j&E*CfoB``0Z9rY/f1qzsu9]`6Txlpj5A>/>sI(^>~S)$"))))
private def w27 (i : Nat) : Nat := (if i < 93 then (if i < 91 then (W9061608.PackedNumerals.value "F0;0m(4O;xZ7u2q1uL%nW)BBv_5O&1Zyw9I29oaxy`(2.yRJdT&=U'tYG(B;h:sPt;{<`uXt'kL,C7=DJ((S^$N|mL/%|o%i4tbwyVM^P9]%tabA54/9+SgK?_2k?UN2s&DSuS1pvZnkBteQp4@s4hC3[[if3P<_3;%@Zy0gTvkT^smBQx^XIY1F$}5NOJna1q{HH,wfEp21dV0~77:o@+s>n5++*g%>#C/}%0HUC}/s$,^~Bv${0v(aOH4jA$HA3e") else (if i < 92 then (W9061608.PackedNumerals.value "Kb$k;bRc+LcoY-7eh4r=rtU6~_Be,4}i<$24gID`Lu5~d'hk(#nuQr(57k-$uV<K7|G3ozuT7OUl%(s+^l>q9-k(~RilI8C*Y&{[~0eFyg{xzaY:kpm*xWY]4;F8B|8+SRj1N/R[apwi$F/2miL;V^#Lhfw_2<B-sn#|gW)xUqqygE&Y'Q%rU}~w%F[Kr8hU#bVoL^K3dnGdU1rvayAFw#8|0KE+k:f0MoIMa44RukdRjAO]NN^.o27ivv.?)Gu=2v") else (W9061608.PackedNumerals.value "QIK`*KK{~qA5hy0CN8[Wcro`~aOL,BkbG&%K}<cd2DC@T`pih<uk{}J*pIA{$cQH03HKRo^HU63+iFGSEUvnUt+(40+.]_z0?al29{m1y%kE/b8Z%Hn<Gyi?uaH]PbShAAukkH..?:]k_6fhy3_rPPnU~ci_H2cIbIb6ug[bT.qAFl%l-C]@AHDyUmArGd{4zN*[q;7[,;b.tf0j%<|b+jwNEl.bfwY?^Gx1FV<~2;e#t|H;|HQnX7;i)Px|^,[hi<"))) else (if i < 95 then (if i < 94 then (W9061608.PackedNumerals.value "Ql_HCUp6_{f#XD6_'OC`sTRw$'3SSm(&Ytlt=Wdc:6s'S)=U5O{9*w#>x2y%HQ0`adA-7`gs95oALHn*%+WNB&cPu$vB%auuI#3CwK]sZ7c't$M33K_A}Sfizi?]3xF'V=y*u8(RPw$ik$.`#*cD54LTyGsqI#EqmGGcBW4L-g8$PE.ob;bT^=LhBWq@?<&7-Ljavhxcyo>Vo{;>w61.NAk{6G+.wPJ,y(ciPi`:P1(CLNCEJ/9~.X:e9Np]|&7zfK") else (W9061608.PackedNumerals.value "4,E/V%wQdDRe_}Lh,,6~EsYnM=|m>/|i@o;60?c#EbZ?P|nZ+4Vf'd~~<o@,I@u8gTh@36PDi3AY+D:[.~%{xBBkg_R4i:pboIqC5na8TlDhi6pae.YnK=Rh__.QwTIGV;]r=_bK/*f?nxIV;mj7kB&N8y6&:n,Z:-9l&#h+7^ox.elp(B7$kUQ~bwBj$_6$I?E^6~7^tm[#nOd66-{%fg1y0`C0RR^Bc$&2?0kINn/g<),2~#k[x~KK#^F*G,u}=")) else (if i < 96 then (W9061608.PackedNumerals.value "4,x-A*+qt`JR)LRi`Pli|v5odHFcy2bT5;*kvC{eb~xK]ZS5&/6h?4:-`6Y6%ale`ygU+@}3p6`Vy*Q-,6JjZ$/W=s4(:p|KD%Qs-8>@sCtn;Z9HgD<$=5A+5lUN}$9@3M-87Cn;'GrUDQ&n_ohvcP<YTbw<kr='6)-MoggE^x9g*E[g4Evd-vriVcoC:*EHc>B|D$;u9T^A02JTX~?@M+q&1ompz,$nACXCIqW]ugB61#c;gj)^y?)e?E`3big1F") else (W9061608.PackedNumerals.value "W9^=Cc4k[R$r>/IA]pk(Y(o,xV.zs53^]lnoI#MoLql*2&l7o*Z9:C9b4y]/=v)gSCjiQ&Pd@@NeD'p7xj+Q@TjMAt=*v(EG_$z{yl8|n;f>WXpQ,*7-~'vjo^Z})FxwF)<24;0xhAN#uD3rEO:[*P9yt8N^oA-)~<0WqjnKqW3jx)V]6,L6?b6:?%)%/,.?,@/TZ]gmG9`cGznHa/C(f$w.':KFng8ZvJX]=i$+o)M2nRSX16:My4k+GLF$S*W?eg"))))
private def w25 (i : Nat) : Nat := if i < 90 then w26 i else w27 i
private def w29 (i : Nat) : Nat := (if i < 100 then (if i < 98 then (W9061608.PackedNumerals.value "W[q&]mMfNDWAMLaPyF+U}y_95opW/#MZqpC).pIw)N4Z0>L:%`;Phg:UhWD3P5kDGNl_iIzO68v~0nVJ<F^;z#+zmi(/As[(6fL81]Xz%rS[mWX%@n{=5>iZ#lfeS/?_f((iV2w>cxx1o;.>AAWnWmbvSl$~$t4h}1W&dyl}EOqg5msY@M+7>Oe/{Xb~e,.lovB[x?utnL+n@:}B2+iDw?9AWR*B.2{'Y-Q_m-A&.=n)@l[eEj,uAM6_9P]4gJmHqX") else (if i < 99 then (W9061608.PackedNumerals.value "^)ow^/yjYkA_qC@Ke`{Lk5s5/:[(^V4}5?*7X5*n}@nbt@Xd*xFmo@>I~q.u[~wAf~auUtYo.rfzXPD:d_^ZBW}5g/2qH>?$oD_S`q+&)1gCIkpzZ5J=E6WeF@a%/H`i9Q;f8#PAQ%vIy8+Sl8Cycmc7~Fp7uoa)w;=:T,y#4D}0X5R,zmMtyVC:w7`V/VoN]9Ah*r(/vB40.BmLrr=/:39|>WZZBT94WoKpDpV5A%uWblfJ2ZCvMYe`(Tho4et[@<") else (W9061608.PackedNumerals.value "99PoB%x~PULp(^mTM41@#@~w]6CNi$Re.l6p2E}gE_X9ra~pdgP,cRrc0+6lk>+*7G{Oc^ZK,PHu;23S)IRnmZO.M.Bb(^'mh#XwLTKK=e{@72Es]Yg2a7YL*XBt4Bz&%^fQ.3IK@l5s(@b%Ap',-:T<LnrL$uS5@aV^WE?,/n#h.2RZzb`e[f/@DKE*gBX3V@abiDN/%6?)*9t3Ygoy@gvP<k11,i#1Cw*TO.%d@XloP?.Rvr6SAZ:%J|+vr*8+|"))) else (if i < 102 then (if i < 101 then (W9061608.PackedNumerals.value "cv76jZ8AH%?kta@i;H^Vzy1<.0Pc)WDV=p1KO_eD4G=nGq4BeYY{fDLDS:yMP1o8e.U~1|(kH?j~ZM9uJW2_uog5K`59[9AgYeJ^siUAvx}6@,$n'/T=9gPQ]eaFy@['u}jmEk(<Zcf5.}'kW~zXhDw#C{O;68EZ=#b.'wJJ0k-e:'IaBEDPc>Uq-`AK}lXr3y<=JHYDA0IF.(9SiIz7]MvJ~@uysh1E0|Ty3iTRNN{c)2{nx|4V(I{){4=pOfTtD:") else (W9061608.PackedNumerals.value "d<8>4>}p-wm@@-Z.Yx3tFEq^;q#DCg#)_]48_M9SzqpR9:;$8kMv|2Km-&oRD$sazs}GR{_tE?&8L<;@Y4Dj.Bg&CEo.',biTFlvOf@|kl3]aCT|@XI9[,wh.>;rQkzVlX=_:/E'2t(4GwkG%p%dl40RUq4@y@W3wm4nVn$81%/7a+[uNBWEl5Zjv[z67xGR%o)IJDVB|yE6u{sSLgAl=2f/6%GMp|Z?o,ZfnoNYn)b4W0g(<BAUT,-5U%CCae)@a3")) else (if i < 103 then (W9061608.PackedNumerals.value "if734KMb|5{n`[%w|ZaAlKN&62>#&jbA-#p7x)2eV|VcD~|RXcI~p{4uhL-=Wcmm6z03*GX59[z/*2w/C?;)~[C--zSj&*y}'-r{bt21_v$sTQIm;aX,b*Dz#_R,WPFX,OpBOl|`BhTG^QBasNZLJtHLJF3gPGEOiV{oFczm2).7{Y4xBk7ryBC=)LQrxXc|JzF/l9VY,=jFm%z+BYF.AFJc-en=~]srKK_G]AQcc<,'H.R+G7,KNDzQn:G7zSlepu") else (W9061608.PackedNumerals.value "ikGBPjE5x@1SSN(@]As(cMn5Q69T4{Z5aSQtmX-B;}6:_u/KMT&U8'*+.|/d[{3XvQv:IHftTK>.eylSa<uCP-;VIN3ArA]Tv`>a>/AHkBUdLT.L#/pW|>JO2n287ic)eW<2&dB0rz)J{|mM69[X+O%|FD]H9qGV]8E>mzl<*3/{P7{NOFU_l;d?35J53sev:Q[Tj81$(Pam30vS/(Z.R4tquQrfwbz)_1HloNF[|fV/4R[<pFEIVFu6qcxVFQbcD4"))))
private def w30 (i : Nat) : Nat := (if i < 107 then (if i < 105 then (W9061608.PackedNumerals.value "n+rux/^L9jYhYwGG,ZpjEbY&+iMAgX@=Y[+Q^{>oj)z2#U~92~DBGf3gy=A|0U#_dcD*d5c;@DK`uMFF~^{E7/~1Y.gM6[#k)xVH?0pUtw#M*)VZ7cqksC2}|@T:KpiPKs9D`T@)&nz?Zxx8(o{bI~z21]/C|~i88Y<o(1+YfMSTILTLpWp(o1F;O8Li@qns1Cym=(xlN/s?,_5V'@3U>wNJ1bkYs7]RWM*EFm,D9^0a5<:W|lTXhR@tVpZw,HT8'd") else (if i < 106 then (W9061608.PackedNumerals.value "oUHn:vL^&sO_f_G@whKx]P#]HH.(XUMp$;w/e+ntX{)d[}PPj#7lr/ALxwh>fy*fo*r&Zu@(MDhFP3n)0A6/@r@1+HW[-Vud?LtIg2`IBw?9E8M3>'QDYF3t9tGIJk,`(lu:n>}qXGChFEfJDVRq]9<&LOM_I}1W+SCA[mGcU`)kTT,$/J@{3]]f9_3;tpHq3SwBvDL#qW3D1}&R8a=2YxA68(3,`{P'c@xjf<HF6|6>1D=GzWkxIXz`Xn$Tty6{(R") else (W9061608.PackedNumerals.value "ox[Ugm)gKhRD~d6%.FEYRRy%p5<?#~F,XXQ-~6Ui,GzQo-)k,q9,%V)6l+Sq7?~E%.+1]LI$?}v)=<T~/o5F/L2il#YQh>;N~'a08I)yw8~%~aES-IZPEmvw'/_5x[:K|2DYFF[f2}e7`f=aEuB&X0~jUrQ{y,ZhNRh*e2wgkAHbyvQM29iSaIls/_g2;+7#qtB9/AC+_K805NqDJ8Etvw/T-@z;qZ>e:hUGK|#hP_dx'@_Fzn_@F$}|,#{<EJh,:2"))) else (if i < 109 then (if i < 108 then (W9061608.PackedNumerals.value "uhn2?P2-V`H;WF3=Q{QK#~t?'Wf{0859{jw(='ST7S3y0U*>V`U,YGJ7'5E_I33P-AZhP:Mfs.w&6UF^6'I70t-O5v}LMR$^4}+;-BVM@-/>W5>3;$XCYQfxy8R/fBdveW.0iPV}66t5&jm{:s-W:zWg9FIeY'Yp@w>4tV2BH|;_S{l<<3S&r4K235Jr%Zptz1`J5(`:wyni#txj-qT2Qy'J{:Rx}2Yk:[Tm&WcM9%0HS]f1@y[/8htppzz2gcZ8n?") else (W9061608.PackedNumerals.value "{5m)%4i1=SsB*u1AIA{.-]5Sp^`a8hs0,LnA/5IgT5xQwr5up{0VtX`zvN#Rgk|YbkvfoFN&ZVk<$pbtOI.)gN7IW@I|,y=KW+mW&KgDyGMD_%R59[+0U1/Pa(p<6#ptir<ga%lOk+p{`F,<=m`6hCQ_)<2CGd.^c8G^z5UfDq$:~-ok#y}]y^<X[O/mHB<cGPM:vkg,?ZT%o$A`j2Szd/jeyR+-R>'b@C>U+fI$[jGga1<L=o_YGw%YWkJrh#fcg*")) else (if i < 110 then (W9061608.PackedNumerals.value "{X#n7{5Fa-(9ou#fQs1c-h|^Z5:#e(xqf:*Zfu(5;8YJz@Co>N_zGfqj))gBgTi]b2)Cb&C@^-n?tBm~wVUO%?O$@P*i.gj5dU,)>y%364KRbOR(*WF{IVs@v@Kn,W.GT@B%]TS])=YS@[dbBIgG1ALUT.DHa{1$Hv1gddR&`5@[(yGCp)Lch<&0z%Ix6|s]IZL2RL~R#I({@[Y+5s*;&@W?5LvV@rWLzG$z^U)0JEsJ)Hdf#y6}y:6L%GgIvDtxOg") else (W9061608.PackedNumerals.value "$:|@*.9n/ga&~/odQx,Yo{-Ds-^Nfn)C1Fi_7.>b1_$ej2X5XmgT@n%X_M4+i1I*)+(Ma^vw<7LMq2k+Kxh/N-y?3T3>h$$?qIG{w<Gc0zQ{y8^vj$Qy,ZG/~f'RR$SAa,#qMqz<PI@_HcWW3*"))))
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

theorem bounded_two_defects : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_upto_local 21 (by decide)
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
  · exact excluded_of_packet P13.packet P13.checked
  · exact excluded_of_packet P14.packet P14.checked
  · exact excluded_of_packet P15.packet P15.checked
  · exact excluded_of_packet P16.packet P16.checked
  · exact excluded_of_packet P17.packet P17.checked
  · exact excluded_of_packet P18.packet P18.checked
  · exact excluded_of_packet P19.packet P19.checked
  · exact excluded_of_packet P20.packet P20.checked
  · exact LocalCertificate.ForcedWire.Spanning21.root_excluded

end W402.LongestPath.Fixed

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := W402.LongestPath.Fixed.bounded_two_defects
