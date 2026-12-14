import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H3_R1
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

/- Finite graph certificates for the bounded two-defect dyadic cycle theorem. -/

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
      apply Finset.ext
      intro i
      have hbit : k.val.testBit i.val = x.testBit i.val := by
        change (x % 2^8).testBit i.val = x.testBit i.val
        rw [Nat.testBit_mod_two_pow]
        simp [i.isLt]
      simp only [Finset.mem_filter, hbit]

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
      · have hin : i < b.diagram.size := inside
        rw [Diagram.neighbors, if_pos hin]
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
  apply Finset.ext
  intro j
  change j ∈ (Finset.univ.filter (fun t : Fin b.size => (b.rowBits v).testBit t.val = true)) ↔
    j ∈ (Finset.univ.filter (fun t : Fin b.size => b.diagram.edge v.val t.val = true))
  have bitEdge : (b.rowBits v).testBit j.val = true ↔ b.diagram.edge v.val j.val = true :=
    ((b.rowBits_mem v j).trans Diagram.mem_neighbors).trans
      ⟨fun h => h.2.2, fun h => ⟨v.isLt, j.isLt, h⟩⟩
  simp only [Finset.mem_filter, bitEdge]
  rfl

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
  simp only [PackedBoard.quickMark, degreeTable_eq, PackedBoard.weight_eq, Diagram.markTest]; rfl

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
    PackedBoard.weight_eq, Diagram.quotaRejects, decide_eq_true_eq]; rfl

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

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 4 (branch 2 (branch 1 0x985f3c1fb0bf21f4e5321695654cda7353e6a42a68d4d5246464216d85e8c292d517adab0f43958870999b64b724ef602380bdc89aa88d5d16d324bcf5b910af03f6353c056e6a9c50841eaf89f368524b24c1f2de12c29ea5eb3c0fd52524e9ca652d32ca99f4e6a821534ea6aa23232b0b422f4e1516acbd8d5a781e6d21c2e64992fce6f616380be089aac0d6104d324c4f13980af59e6b5442d6e6aac42041e87d9e4ead24d2541f5be82ac9eaf82f59e85b65be1feed48b0e70a9d6a4f29cfbc26fb9252766b6bd6a01c211c3bf93d5de73a7abf295e98cd441b1cd92a0338ab6354b550416cab49549586c36d4b0db3c17969aa2f97f494d54d56105b64ae4b03494a1796f5bbcce30844e309acce0a2c67184c29d615c19aa8f92809d95aad85662acb0401cd83f226f0a79627a1e5fd538958199b7b348149b925d25e1ab56a526e784cd7e554c2c304ae094d5ed6010512c12612621a9a513cdf41bef95e4ddbe729c0b62a8a12c153d667087ca726182bd3c1ad00fd25e9e6b6def5b2671e13b29a7ac3675b029a473916be579393b0c6d6d95abab0bd984cd36ee50a4e644cafe5ac23bd6b6cad07b3299b3ad56e4d37d6b6c4df7a6106699d6b6c4f599096beb5b626f98536b6caba7a13297bf261122f5088b35420228db5ae6aa4db08b612f6e176612d797c5acb2d218844ac33cc2ca726995f7b1088d021c05f544d54e6b53d0c274c9363d09e4f271561f1b6b13d0c096e6aeb0e2504f420b0f97f0b4492e3d0c99584361f37c755d2c3ecf27e118bd394cc5ad5953769cd5e42a71d4d6446465716a65f1c322d997d1ad4f099510e17326e4db276f617380bee89aabcd6f06e9927078de5e2bcdf0ad5f0bdb9acb108107b3c7780abc96c9707caf3d444f43e4fcdf636cd38737a916270a820cd69776d9d35726dd84b5e944adcc24574d5ca513907985dd7019cdf585f3d7713d9863c9f2c9e9acdffffe342da954db5b35b841554dd7a4de4e03404aaa6fc2f9e9acefbf3429ad9adc20af49bc9c068094df85f3d86823fe6b63e4a4ec8b45c37f8e28b31d8200e54940a293e6f36eddbcafe4535c29e48b0502df93893a0d16dfb4d28b6ff80caff2da61c36f3dbcafe45b5d14d76d78105a75149e49e86dfa1a5bfed9e45f2e6fbf3bf8f015149e49e86869767910860e677f13ce8bddee7088a5bc4a8b0f04539899c29a7ca106708a61ecdfee22a75d801f9886dd27c9eba63f3dff7f0dfe1df5340706c4a7932a27fe600efe1b083afc9641779039040dde9f4f0c3df7f62100f384e060109da91899c9ba1bdfc8baab71389d95d3c2fa253e6ceff5452785c04aa63f2e9e4e669f8522f48e77f458653bfa699dfedc9e88b0e77f4eb7d3c28ef55eaadd46078ef1ec8c6ceab8130d6aec7e55b934df55ea930daa937de98419 0xd57aab72794b4eaab72795aef933b37cc39abd5519390dbc32a3240a8539f4c7a7f3b22cf91ebf3efa7d92ff2c8f59a731016d0e98ecc41b17662130da77969c564f156eac9aa9af901595ba4f8f443c7a41ec4a7836253d74969d894f565e5bd70dd4f137da74e29afda1c20b75d483c8406b92dde89ed7d44845ac2edf64104918e25f49c5356b5f0416e93e93f0d889ecf5dbb6fe74cfdfb06e96e2067b93ae007f67e4b53d83ce590441e135af7c7cb255b9afda1c20ba9079080d725bbd13da1e72cac6a37f3926be9cdbff130450fe40bbca243e23b3117e414d12d1480a590a3da90bba0dd58a9625d577a3f15b47befc20f9f4ae9920613bf093e7d2c7ba4df7f5f9494b9d105fd1cefe8da3bd3129245ec94c252d8bf674d1410a528f7dfd6befc28c8c246ec8e61296eddd29e980defe647131fa6900b1f952b0a43ecefe908bec473933a2272ee3e4de64a889bcbefe9323df7f3e647a65177fed78fa0ef18fba752818cef8f2966500a545e2d21107c42fa9537f9cf9c992ef9878bf42628b4a948531e2ab7c85caefc44c9221df443bec842da9aafce66537fa24aef53cbe6de91b5b786c911b0f792f817c79a5e2b5e266231321f32a6f3188cc0a9329efbc2cf58a2faccb30298a957d250786903a64369d7d464a6291b4ea55f7ac1ba1ee26ea4c878529a14f0cd2d460828d4cc8b48c868d6812d3a3792f19fb200f8f58704338513f5ee7ea6c12f7d902e1ef79159149c9cd84d23ca7a1113e8990f0a55a746685696082d3a6645a464346b40969d1bc978cab209f8f5daf8dfd7b937d84ddb274cf479ebcae4b4e0fbcbc1bf3e5d3cda1bbe99a4484d91a0f8b1030b05342b4b041468a44bd3324922c1a6528d4fc1f60681981bc97a936c9301298242e641184f31a94c8a7b6092e3ccc944a0b7cc146d59fe7cfab9299265abbfa31fbb933488af9493bf193268777f0f41326cc04939bd132ff77fe1caf86c15fc8ec8f06a14b4168d895ffa8535fdf6eb7c39449dd97f0fdbc0123d23e1ace95fda16f147909337ede60efe3c14a8775ebeb40b87be194f235a0fa5f7f49a64613abf9ef72515f61306abf41efbfb1d381943bcb5473a994fbf2726ebcf10ff3edafa7d7736c404b44156d2b3dbcb43267e710cd4400a5bc837f567109f3429f6fa29b4da9d20da608a7d2fbf948c7d94c344cb3917d4c12477879e0a530a99dff5e41ded7bdb67669abbef54209cc677c19326ea866510a51eeda6324c5bf56727dbc2b1532877cc2c9ee8b08985889a85272b7daf5429f4bc0ca853a7ba180d498e37aaa946cfde22c9775146dfa1e94c40f3304bb019a88395edeead59660fb2de5a1a78b585316f3ebd55331034d442c0f2ade4910e48881f6547ea3d4b79e478ac8bdf8f3aa95c0839e5f4d755243de13eaf5552ee828f505) (branch 3 0xb5e2503ca858959220491083ec8c256a3e9e2dbd82dafd79bb6cebb291ac13c4635821edd5263915f6da11936eba6fdceaaa5577de0794ad75527d240e9c859cdf509a71f93833add694dc5e5c54dc7e5c529303474f52a95d7c85beb75a5371f971588a14f52ba991fdbcc0caeb409f7caf3ab907bebbda3f731e1552fac69f473926e13d4b3dcaefbd3dd3d46fdcace3429f6e2d6ceea542d5f5552ddb324e1d5d5e30ced2e7f8f79993c5f6db1b17aed861b3970034f27b68a24e0a7d270990dfce435eaaa50f949a6baaa9428b1fd80162a69275408b7ddd62a752a2cf5552ddb0ab387ca8559d3c5f6d12604d552850d2605d552850d196e4eaaa545a75bad2b7abb93d13c975b93b4df5bad2b7a9e88a978496e413ecc3fb72757261f5552ddb6d980149c5c0295e2994715e54584b135144e46379537041e309cec5198fd15c5b13a061c993b2c3d4fc756126bd6b554b76d481e65e7dea1b17a9619f67b7b0b0ee9ebdfb209ffcaa9d6ab6412a207ded33ad69532b1b501bef75db6cfaf5addb5c4aae5b27abeb2acac845f5ab0a2d53d5c2ab543675aad93d5df78596b5027aab4eb5bb5324e9a879f7a167b935eb5aa0269917fff6b0b2d69530c2d69537cd2917a5eb5aaa54f57c5c37b5bb530e6d6953d55a405feb54f577c59eb5a5bb53d5f1559d6b76a084eb548785822bad53d5def5ad552d609eaf987ca99d6b58790a7abf6bad696b0f214547bad6b0f214d350d6ce8be2c4408c2fb5f6e9eafee14d7e435ee25b9c333cecbd35d6cdf0da695eb7f4d712dcf314295ed6700e4ed679ab87795c260693e01caede89b52095c84b7cbddf1c8a153d04cde4d7bb2883434b7ed3d35df1c8a2852df1c9d3851de144c0d27c004ae425c83574cf58127b2021b7a969e20c5e049d49e86868a053ddeb74cfb9287c83ee571bf0669effe4ba0af72b8bfa1a1a0ef2b84c25727e7a575353705a6975eac4692dee4d2cc47ce45aba9a5c5a6b3834922934509e51dc84a4c5757a6e0b5e5d7ab1224b7b9796622b23722d5d5e5c5a6924444caa13ca3b90ad74b570a84bc096ff9729c9a24df8cb03c8d05ff9443a6a865854a354b5eeaf5a45a44b485e519090632e9695184ffca32120c65d2d2a36b0f5be5a44b48df8f95399348c9c1b4d4dc87ac05a4ea6a8684317709695d4d2481ffedca6aee0c46b5eeaf5dc189eedcbb83b7019dc90a0ea6aee98b734e2075dd316eb3ffb729a4d7babc9948813ff6e26bdc9bd86f169c9aebfe9ae51be1af528b030bf7135ed350d7a9581c9ac68962b93f6fb532dc5ef817f06f82167e092ab268b68e33a068fa9541a2090e0d40952acb145ac087b73f054a9087c2f2c4edcfc152a580bfe6861794062752689ac877ab258bca5bea2caf8bbb43cb25854d1352209cb283bd6c58bdf50b57d4d00ef 0xff157f1b146612ad52e9dafcc9a248ffd31a94ab0850a1e9d6c5a66ce63f8b44dfa0919c3c65415dace163fbdcb10033a90d7828b570a9ace010e0cc1fe58709b73f2a508eb62e7807ccd619d54d130b5ce932423fd2c10f49ac20cc1fe5114cbd2c10f5debd61074b0004ffd2c10f5dec3afdf9d5d2c10f5debc0cd4dd005b4dffd2c10f5debc010acc27cd7a1eb56bf7c135d69a85dcb4d756a35eaf4f29a6a0561ddec05cd75fe54ff65aaaf29a57b946afcb32b7c5c14ab52689f5e6aad104960692956cc03d76bfd984d62eefcabe2c0a55a93ac026efca9ab344125c1a2255a93355057b946c3014a4a9b0ae51bbf31c89f17628d2a744c84c5e32b82944fa0e43e57214204b5ddb891049ff71a52d96ae96b37cd96abafe36c5553ba9e12aa8b40cd4594f9a1e96aba209f1c1e68a1bcdd5c65b40b770a51745735fa26ae5fec14a292d806eefce2006190a5022b539ae3fc509a0589c50fdc48b81ac5dd28a64262a8c8b15b1a40173a7e2ac05956b170b2b16b3d5d6b2d57266d94f189c945a01feb55fec945cc12c02ca08d0f7c6c94513e38b9a2b2bea62f2e54ec9458af3e8397fb25155f8a2e69f165324306d857f74bb69aa163a183a5aca9a9a713dab52684e84374bd2a6bfdb126329ea4a2fd1397fb6a4a2c55d5a2bc8a9dff5e31a92c06bc9a44d62ee96b2a715afa684e13602c8594f54b96bac1a774b59538ac0134276a6ff81da1589c51a712f549e9083a5aa9b52e7d7b5fa43537e38b9a2b1d687ad65aca9eac9a62f4a9ea484f86bd6a813fd6b2a7ae4f32b754bb02ae35e027eed6da1db29357c28a6e54e5369a2bb6dd77b0d5535fb0e9d46b372d9f3c2dce30772f37ca8a982b4d30b598bf3f92d59ddcabe33d1c18ff3aa8ee5b3c5d4eaa176b7cab1753c68ed778fe66f59d82d00ee5b88b6cc5eb6bb3c7640c5f0d59b70fb21b3b0bfb89744d5eca1b56c5b4c9323d6e70af13e7bd71ddaaf11da383caf6cf2f6d3bc95e2b03e87c07b2dafc6a678c1dcbd1f2aea60b12d6e2fcfe4c967773af8d747063fcea71dcb6b8ba9dd42ed7193b1753de8ed7b8fe66f990c5bb0ee5bb826cc5ec6bd3cf67662f86ec938059b990cbfd89489abcbdb9aca09a64999e272b95ecf01edceed5989ed1c1e3bc1f95493bc9662b43eb3db3cbd25fcc689dbcdc79faa69879cb85ebddb0501b6bf27ac9c39e71e7e285f8e3dd1e7ea9a1eb9535a802139fb6db3956d839bb6471d8736b8dbfcd91f16275b571e6fe3a37729cab6cb853fce47c209d6d7f1d137ae75b2ae0f1395f0b2d8fe3e7c67c31aaec35bf303ccc7154eaf1ddae347053a8077938af069d5ea03fe18d6678ddb127edd4d7b87d30c0be69f35f9b7cdebf45fe9d240f0100cee573f3bb41198519fa3b43603e4ec80c9fca4fe9d40f0d773bc8168843d93b2033767)) (branch 6 (branch 5 0x7a7503c1dddfab3943d66c851ddaf747053a867793d0d3a86fc8bed8bf59ec6d9db10bfd97ca1eac1c3f80ef26a1a73fd37db3b60817e35acd330f78bfdc34145bbc7309f66981bbbfdef6318eb73f5442bdf21c78daebd93ec608d6afd777e84e13f58ddb23eb17364640d8abb4bf5570d70fd54fdc3012db743c342718304c2ecc3c553f523bb4268e0bbd3e779040dde9f7f954ff6d09ed9db17fb2e031fd6bed9db047ff4ce7ec27d8a89bbebd8d397715f6dfe026dfba7305805847f9de3c6f9fb09b27d9b20963bd8df750c1db7ee9cc03f4e757e57f90e3c5d43f5d8fd77c562cec55826d8ef131c176dc61a23981e6c0f3262745da665cae17270527be2cc65f5f3d26e1aea73fc35e1a23bee9e36344f2ba36023972b95c28d77daa4230281633bc84e8843d9d998eecb1bf11e18ec689e8d81680ef2761b1dd8fd84349876c06a42fc5dee99d3727beecc62fd817eadf0d12c467a85f89f660485f8f7df70bb20ef1f167ba7a849cff4efaab18660e4bb15613148f78178d7799330a772b562b949bcceeffdb9df5230ecedf6ecee5cd2b676775c5faef6fb28b1c347bf5362b04e1d60fd448ac36068f583fc0cc63e6c3480b75deed27372e761b5479fe6e8fbd4174c60ec7ea24fa89158b9d889f9e03eaac7f271d556ebbdda0f25e7b0dedd77bb76703ce54a34ed7f91cd7aaadc07f1f2eeb3d55777ec27da88ad9c45413f82ef53fc62cf90a42723ea20ad25420bbc3b6fd3cb750ccbdf91108334f1b3483f4a356d361f55d3b6cd1cefbd3976fd3cfc25dc200cfa030d3f503f0976aa6a7c8557f45961519ad90b628d1721621e3e28d55766c80b146db6c0443a8d354355d4eefdca673f4555f476b233bb48d555f4774834c3f5772c95a3b5919ddaceafa3ba41aa7e571f60bf5bff3fedbcff7893bb6bf5773ff8c81d8da8c69d9b5ff3fed85e9cfc8ae3efd522be1acf8c14fcb23824fc8ae7f329e071f8fbd3f2b65b017115c7df8365abc52e4c6a5cfc281edac242e1855c1b2fb6bf602ecafef82b5400e8efd5c1eaf96d97dee47f0f057bb6b09a7ff30957184e0847b69f5da7102b5142dd6d53f2f77ead8d8cc24e0d32fc447781b1ded09783db4feff5c7dfec583f513c6d82c354941edb2847c1b2c1b580bb05a702797f9099e1c179e6797e30c4308f6d23c1f80842840d9ea275dfd0db86a6ac77dca185e8c677d417f3a5d9a7730f43a17eaff88d9187fec018eefa5b8c0cdda82ff4ee96e142fc7ff8e081d8d2905f933b31bfdb98447b6ca431e41fec01ae9f46bdb71e41feac790689e610c309ab53f8e8faa6d55183e36c7a6c41459b17d65846a8aea425413016eac481f94689d483fcb12ba9095030f52c57f98d800ae9504b15fb3d6dd2a07f1fcc09db504a81fee51fcb55eef6c1aa2b0ab69e4168187a54d1a 0x3ad64777e689db753fc918e80775a07f9a0600075a09577ecfe7ea39503d94152d8ed8316c071ed2333bc74fc20a37ef0d84b6636306c666c7df3db805fa4a89460d86eff12311837448c5b9fcc7a67ca2ff31b863df7e512ba7ade4c0aa25e922cc4cb17d29766dec4dc6363b763b76222bb76c762636c4f7133bf833b3195a380cee0d1dfd8cee592fecf24a68fd6be8fd6be8fd62ff8a8b8a350b9dc9350550bec3201d55a9ff1b67f3209f8a6e8e2c658e2ff890ba3b4a1e8f1fd19047724a4174769cc7f4668c7ebf1c16c7589dce96923d19e2274e2fd98de427a3cb1c5f568946792570b411dce96943c8c74e2fcf21c82c5f568948fd47a1d8b32d614ee09ebc91570a749e8baa277ea8d98a5d5ecc5cd1fe77d723f598af362da27487b317344163796cd1e8cf513a4aecc6cbfcd17f63f03b44eed0e92c72d119f63b4747fe0b1d1fcc691ba3bbcb3f5e051fc0a91ba3bbcc7e8de05d1dde563cc73409fd1dfe12058b747779865db0d8f958d0fd1d8ed5e0523747779b4734548c0b1d8b47ba3bbcb0cb734a2c6814b00aa99638fe2702e8eef3b020ba3bbcb0fdbf7a4413f44ef9225ca051ea31dde413e0ea35d1dde72cb1fc13e39dec55b02d13be4b1f76cc5797f983297ecf2ef2ffcc2ee290f4c454e49fac4dd15e9c53f8e00f3f1dea92c5c7befc85c0ed8eb385fc7e115cffe436e8900f60b7597525b034710e17eda2eff77be04c89f16f3747a1bfff77c2e0754aa5dbe158a034488df65fbfff77bd964c88135eb04f2fe39c1eff835df3316ef7f0383b1bb149829fc1fff187ef3b92eeccb2a5703b6c7de9f915cff589866f2fd931b3dc22c242991b8c5d03411d1dfb63efcceef99bfd04b692ae85efdc2208e96c3477060b068ef2f2fd9ed61815b44f33f23ff3fc0cb003451d1dfc75de20b05ded9e41c5cfc581f7b6784cff53815db57b44bf8658222786675e2c574da5fc1ffc4f35f8d8aace0f4ac97a7447baf3fe5b034517fcff6222bca0038804715794007132dfc12ef7db4bd60edc199955acb7f818332f2fc47b71f9abcb48f14332c26c8fcd63764679aa67afd2349cf3b772194dbf14bbe66ff2560258515c67a9fd4fe74bbb32ccc75e9da972ff600ae9cfe74bbe7fe0b77ccdfe12eadb60c2baad4573fd1e6ddfb6dc3a63a82f9998653680502349b1589805595553f520688f42b477ffa2b645d12d8236313ca3cfbe71cc89e514e1c945b5be69ca07efd574e503feb4df02cbe16be95f1dce93b246cecc5cbb9a27466ab44e93b0aafa57de7e777c7c797f7a94fa77a7d830dffff1846edd7b62557e777c7c797f3f824eda476e1dff94777c7c797f18bbadbd3b1a277a29fc0e12917db719fbc8ef6e7fafdf3b6be3f8c8be5fc78bb0764d7623aec4764629733b6f637f63d1e323951f667c797f3f997d) (branch 7 0x3fcd9db47dfdf1e5fecbe7c797e3df6dc67cdd6de23632ee2982fe3236c6fbd8a5c8a2c1efe3fc8bedb8cfe3118393ddb9b6bf7c7f8e6fb6cf7cffe3085dbff622ec4e9d4763cbfe51777e3b8c3dfe30859c68ccfe3f1201c5083384219c33f6f8f2ff23cff1dedc5f4a5dc66ecf9191783212b1b8a243c7fa86b30cfdec9aef073ff57ef2fcec8c8eb79afcb3bd4cbf8cdf7c3bcbfc166f947afed09f1ffebb1924dd78c4d8ebc6bf0f90ebdff4dc643c6a203af4212877620f89dd389442d143676cb720cca7afb397a9bd7bb1b73a7629797e3bcf913a533917f8c7d4ee93917b68ce2f3e33826e19c7c8ca844e7b3d2d8cc649d1f39797301dff162e5897acd3f8cc60f62c8c25a0c82af2fe301ff63cb260067f01d39fc60b0d8c4c91afefadc75e0e5f3f4a4fe332c4b7fecf4b1fce7ef397c0e5f3f4a450d22630cc9cc753fe7ef2088e0d8e2798e419c95f4e9e5ff0ce4610cf8fd9e184702267f36ec672edf319d8ebc6495a39cbe8f5a4afdc40e83e66661c1bcfe19a49b15be133c64bd339cbedfb1ed25ce4831bffcc249c9204274c31b78c2cc74e5f3bda5f4fbabe31ee8abe9f797d9ed9b67d962ca3b6fe91a30f18dad91b60fad63b6b650cf4ed6cbcc7b3f6d6c47cf4af87f658e986b9255f67b7b5b10b6239b18b7cf9c89ddfa4c640dbeb91e460cff195b899b9f8e1fcf544ec9c33f31b23b31be9f1e5fdcb3324bdfa62d86d2f113ede32d96d1fdbc8f03d0df4f8f2fe3162566264edb0c74cfe13325b9962f2fe3a1b529db7fc680b7f91e3e6398c1b2ee7a71a7ab344fc6885dc3063d91842b7d3cbf83bb1bd5edadf4fa7c797fbae4e8d114fa7fa660f4ddfe5c50c440cb3ee66f07e7c797efa2cff7ec408c92e366f0fe2c6f8fe7f18bdb5be3e3cbf8908c79d18433e448471f99669feb4efd8811925c6cde1f797ec6fb6be3cbfedbffe85fbe35103bf620c649634046340da2e686df4de5fcfe8906f37d379797f05c8c92e59e7fbc8d95e0c0ce4da6354789a3c5fa58fdae4652e6d991a350f8c96e42cb2fda658e59972751e29e7c7358d98a64be3baf80ebfb3428ba0e0ebac4cd8d30e10ceb14bff4bcc6da96e4a7599d68b324faef8faa1b31b2db14b9427d7c4959ee59f5f9618820f3ade5cb369cb03637f666c2e89d1879a7987cf7a9c3bf798d41e320edf1be863bf3a11a0fe737d37766faf7bfa7d8cec66fbe9f1e5fdd5cb37cd72f7ef630379d367676432a3c6ca3be9f1e5fc6963163ab6f7301bf49c6f399d6638700cfd8d604ed797f37309db63a37cc0ddb0e00a34013fcec8f8572f6df62f7ff4af7a7d8ddcee7f3f33f93ee26ede9a3fa1808eee7c797f1f06cfa88e7717ac8d3ee1e7468868c219f30066da7c7eb4e8be752ee7ebb9fb773cbf872be604cc096effa3bea3530edc3bc6a9d8dfcee749 (0xda39d8b26cef3a3529675e763f5367658b7737d3b9f4f2fc3cddcdf4df1f4f93fa24c3cdf4df1f4f8ff9bb9f4fdbb86da79be3e9f1fc7cd75cdf1f1fdc5bf39be3f8d6659b31cff7766b92195641e42fd965bf2f9725d36cf85acaf8898374f8860768b4783de6fc2ddb72fc838444ac7f0b4f86772bb1dcb35506541c5e61ea2097b3550657a763e05071fee4bb202c97dc65c3ee8c21a34433e0b6f597338cccc69d8775d6fae8a79cbb4719d3f9fabcbf872c1e145f30f2cdd577f9b41999b7c4e6654171cec52cb85658b3a671b047d3cbf92ec30b9755cee7d3e6510b51ae5ece3b8fcacd283966b99d4b6b3ebbe7af57568c79e6c1182b7d32d2dfc3759f7f4b311944ed7c797f7572ff97ef568c01e6b2ddc9b7f366cec9e83d4b6ed7c797f1a58ebba04c01ad8bf7887004ddaffed61cd6c34687f1ff1d1371a756c3afd1abf376be437993d1f018015a5437553586ec4ddaddced7f3f33f93ed9925ead379bb5fc7c2632a2fcfe380719c9f6913ab6a26ed6ee7f18b0d5c396ed6ee6fa76be3fca793f97d9afecb2c497cbaddc717f2dedfec1bffc40e76c76028e469706b2babd94c3e6fb80be34f65b7572ff2285a03b92c711325f74cb596b38cc91babab6a6ed7f0d58c5b52f55bf96dd5cbfd7b2d9f3d0bdd5d5b6dfedffad87407da6ee66d7b5daee797f46bab3793e2f5756db5bdaf6bb5e5fc5cb12b1d4798735d5b6d7b5daad75756bf8ff0e1e56db5bb9daee87bb9fc9fb70deb6dafdf59379419319a79afecb2a72f9665387d8ec6dfb37b1f10f1db1d80a4d31dad459b6eacdfe4e03a973daed7ecdace33375f3e2575756bd8f6bb5dcfeaabae59be639bd5d5af63daed7f1b161cb18b12b1d5f322e68320b34b20f35db2aa5f2ccb92ba50ae61259ba74dec7b5daee7d3cbf9841eb8f49ec7b5daee7d3e53adb60bab966fc9acaf9df28ec8995b26f34a616d3a4ec3b4738f14f508f453c4e40ca59339872dcd994f3480 <<< 2488))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x61a4518883b1d43204aed70f55b33d6ab358abb2cdad925d5aaa280d9dce870aa192a622389544e7312548a22fa8d429e5a2613e9c521333a9acd352a698211052c4a6ba53549d49a4140461f0f070e44d67d1d3f4653515989c4eb514663a21ba86d2a1504df404f26e7ea829cf9a0689eb44a8569e076773a9cce26f369acd2665b994c4d2589815cc32f97291412d96189452b9535a52a553ca1a6a1939b24d250bc92472290c823f1e8ec72371a8cc61b0d78bb6e2d158a0c031138936a231087c3a1b0c3042e15098441e0d058240e0501, 0x434241c2403cc136203fc0383e37bf392c1a18be19033bbd2a1e3a32bc25312ebb1b3d2d231f13023530342f063321bab91d0a07b8b728b6050fb516b4b311091024b2b1b014afae0bad2b22150d1c08ac17ab26aaa904a8a7a6a5270ea4a312a2a1a09f299e9d9c9b9a990c989701969594939291908f8e008d8c8b8a898887868584838281, 0xd0b0c060507128e028d8c038b048a890e01008887861185840f83108281, 0x1300229d239c210c9b159a2006991f0a98041114971c9695940f0b0e1a1e1b0993921d91900d8f8e8d0807058c8b8a19890288038786858401838281, 0x10006850284038304828105, 0x940f10aa1791351bd0ad069⟩

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.BlockPlanData
open W402.LongestPath
open W402.SlotMemo
open SimpleGraph

deriving instance DecidableEq for PackedBoard

inductive Task where
  | block (root offset : Nat) (inputs outputs : List (Nat × Nat))
  | combine (root offset : Nat) (children : List Nat)

structure Data where
  recordCount : Nat
  rootId : Nat
  board : Nat → Nat → PackedBoard
  task : Nat → Task

private def board17 (i : Nat) : PackedBoard :=
  (if i < 331 then (if i < 165 then (if i < 82 then (if i < 41 then (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000148000280000500000b00009400006, 0x11⟩ else ⟨17, 0x80400500000a0000140000280000500000a0000160000280000d00100a0000148000280000500000b00009400006, 0x11⟩) else (if i < 3 then ⟨17, 0x88000500000b0000140000680004500000a0000140000280000500000a0000148000280000500000b00009400006, 0x11⟩ else (if i < 4 then ⟨17, 0x98000500000a0000140001280004500000a0000140000280000500000a0000148000280000500000b00009400006, 0x11⟩ else ⟨17, 0x84000500000a0000160000280000d00010a0000140000280000500000a0000148000280000500000b00009400006, 0x11⟩))) else (if i < 7 then (if i < 6 then ⟨17, 0x80800500000a0000140000280000500000b0000140000680040500000a0000148000280000500000b00009400006, 0x11⟩ else ⟨17, 0x8c000500000a0000140000280004500010a0000140000280000500000a0000148000280000500000b00009400006, 0x11⟩) else (if i < 8 then ⟨17, 0x80800500000a0000140000290000500000a0000140001280040500000a0000148000280000500000b00009400006, 0x11⟩ else (if i < 9 then ⟨17, 0x88800500000a0000140000290004500000a0000140001280040500000a0000148000280000500000b00009400006, 0x11⟩ else ⟨17, 0x80800500000a0000144000280000500000a0000140002280040500000a0000148000280000500000b00009400006, 0x11⟩)))) else (if i < 15 then (if i < 12 then (if i < 11 then ⟨17, 0x80800500000a1000140000280000500000a0000140004280040500000a0000148000280000500000b00009400006, 0x11⟩ else ⟨17, 0x81000500000a0000148000280000500000a0000940010280000500000a0000148000280000500000b00009400006, 0x11⟩) else (if i < 13 then ⟨17, 0x81000500000a2000140000280000500000a0001140010280000500000a0000148000280000500000b00009400006, 0x11⟩ else (if i < 14 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000b0000148000680000500000b00009400006, 0x1⟩ else ⟨17, 0x84000500000a0000140200280000500010a0000140000280000500000b0000148000680080500000b00009400006, 0x1⟩))) else (if i < 17 then (if i < 16 then ⟨17, 0x88000500000b0000140000680004500000a0000140000280000500000b0000148000680000500000b00009400006, 0x9⟩ else ⟨17, 0x88400500000a0000140000288004500000a0000140000280004500100b0000148000680000500000b00009400006, 0x9⟩) else (if i < 18 then ⟨17, 0x84000500000a0000160000280000d00010a0000140000280000500000b0000148000680000500000b00009400006, 0x9⟩ else (if i < 19 then ⟨17, 0x80800500000a0000140000280000500000b0000140000680040500000b0000148000680000500000b00009400006, 0x9⟩ else ⟨17, 0x98000500000a0000140001280004500000a0000140000280000500000b0000148000680000500000b00009400006, 0x9⟩))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then ⟨17, 0x80800500000a0000140000290000500000a0000140001280040500000b0000148000680000500000b00009400006, 0x9⟩ else ⟨17, 0x88800500000a0000140000290004500000a0000140001280040500000b0000148000680000500000b00009400006, 0x9⟩) else (if i < 23 then ⟨17, 0x80800500000a0000144000280000500000a0000140002280040500000b0000148000680000500000b00009400006, 0x9⟩ else (if i < 24 then ⟨17, 0x80800500000b0000144000680000500000a0000140002280040500000b0000148000680000500000b00009400006, 0x9⟩ else ⟨17, 0x80800500000a1000140000280000500000a0000140004280040500000b0000148000680000500000b00009400006, 0x9⟩))) else (if i < 27 then (if i < 26 then ⟨17, 0x81000500000a0000148000280000500000a0000940010280000500000b0000148000680000500000b00009400006, 0x9⟩ else ⟨17, 0x81000500000a2000140000280000500000a0001140010280000500000b0000148000680000500000b00009400006, 0x9⟩) else (if i < 28 then ⟨17, 0x80000500000a0000140000280000500000a0000144000280000500000a0000148002280000500000b00009400006, 0x1⟩ else (if i < 29 then ⟨17, 0x80200500000a0000140000280000500000a0000144000280000500000a0040148002280000500000b00009400006, 0x101⟩ else ⟨17, 0x80000500000a0000140000280000500000b0000144000680000500000a0000148002280000500000b00009400006, 0x1⟩)))) else (if i < 35 then (if i < 32 then (if i < 31 then ⟨17, 0x80000500000a0000144000280000500000a0000144002280000500000a0000148002280000500000b00009400006, 0x1⟩ else ⟨17, 0x84000500000a0000144000280000500010a0000144002280000500000a0000148002280000500000b00009400006, 0x1⟩) else (if i < 33 then ⟨17, 0x80000500000a1000140000280000500000a0000144004280000500000a0000148002280000500000b00009400006, 0x1⟩ else (if i < 34 then ⟨17, 0x98000500000a0000140001280004500000b0000144000680000500000a0000148002280000500000b00009400006, 0x81⟩ else ⟨17, 0x80000500000a0000140000280000500000a1000140000280000500000a0000148004280000500000b00009400006, 0x1⟩))) else (if i < 38 then (if i < 36 then ⟨17, 0x80000500000a0000140000280000500000a1000160000280000d00000a0000148004280000500000b00009400006, 0x1⟩ else (if i < 37 then ⟨17, 0x80000500000a0000140000280000500000a1000160000280000d00000a0000148004280000500000b00009400006, 0x101⟩ else ⟨17, 0x80800500000a0000140000280000500000a1000140000280040500000a0000148004280000500000b00009400006, 0x201⟩)) else (if i < 39 then ⟨17, 0x80400500000a0000140000280000500000a1000160000280000d00100a0000148004280000500000b00009400006, 0x101⟩ else (if i < 40 then ⟨17, 0x88000500000b2000140000680004500000a1001140000280000500000a0000148004280000500000b00009400006, 0x1⟩ else ⟨17, 0x80000500000a2000140000280000500000a1001140000280000500000a0000148004280000500000b00009400006, 0x1⟩)))))) else (if i < 61 then (if i < 51 then (if i < 46 then (if i < 43 then (if i < 42 then ⟨17, 0x84000500000a0000148000280000500010a1000940000280000500000a0000148004280000500000b00009400006, 0x1001⟩ else ⟨17, 0x80000500000a0000140000281000500000a0000140000280000500000a0000148010280000500000b00009400006, 0x1⟩) else (if i < 44 then ⟨17, 0x80800500000a0000140000281000500000a0000140000280040500000a0000148010280000500000b00009400006, 0x801⟩ else (if i < 45 then ⟨17, 0x80000500000a0000140400280000500000a0000140000280000500000a0000148020280000500000b00009400006, 0x1⟩ else ⟨17, 0xc4000500001a0000140400280000500010a0000140000280000500000a0000148020280000500000b00009400006, 0x1⟩))) else (if i < 48 then (if i < 47 then ⟨17, 0x84000500000a0000140400280000500010a0000140000280000500000a0000148020280000500000b00009400006, 0x4001⟩ else ⟨17, 0xc4000500001a0000140400280000500010a0000140000280000500000a0000148020280000500000b00009400006, 0x8001⟩) else (if i < 49 then ⟨17, 0x80000500000a0100140000280000500000a0000140000280000500000a0000148040280000500000b00009400006, 0x1⟩ else (if i < 50 then ⟨17, 0x80000500000a0100160000280000d00000a0000140000280000500000a0000148040280000500000b00009400006, 0x1001⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000148000280000500000b00009400006, 0x1⟩)))) else (if i < 56 then (if i < 53 then (if i < 52 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a2000140000280000500000b00011400006, 0x21⟩ else ⟨17, 0x80080500000a0000140000280000500000a0000140000280000500000a2000140000280400500000b00011400006, 0x21⟩) else (if i < 54 then ⟨17, 0x80080500000a0000140400280000500000a0000140000280000500000a2000140020280400500000b00011400006, 0x21⟩ else (if i < 55 then ⟨17, 0x80080500000a0100140000280000500000a0000140000280000500000a2000140040280400500000b00011400006, 0x21⟩ else ⟨17, 0x80800500000a0000140000280000500000b0000140000680040500000a2000140000280000500000b00011400006, 0x21⟩))) else (if i < 58 then (if i < 57 then ⟨17, 0x88000500000b0000140000680004500000a0000140000280000500000a2000140000280000500000b00011400006, 0x21⟩ else ⟨17, 0x80800500000a0000140000290000500000a0000140001280040500000a2000140000280000500000b00011400006, 0x21⟩) else (if i < 59 then ⟨17, 0x84000500000a0000160000280000d00010a0000140000280000500000a2000140000280000500000b00011400006, 0x21⟩ else (if i < 60 then ⟨17, 0x98000500000a0000140001280004500000a0000140000280000500000a2000140000280000500000b00011400006, 0x21⟩ else ⟨17, 0x80800500000b0000144000680000500000a0000140002280040500000a2000140000280000500000b00011400006, 0x21⟩))))) else (if i < 71 then (if i < 66 then (if i < 63 then (if i < 62 then ⟨17, 0x80800500000a1000140000280000500000a0000140004280040500000a2000140000280000500000b00011400006, 0x21⟩ else ⟨17, 0x81000500000a0000148000280000500000a0000940010280000500000a2000140000280000500000b00011400006, 0x21⟩) else (if i < 64 then ⟨17, 0x81000500000a2000140000280000500000a0001140010280000500000a2000140000280000500000b00011400006, 0x21⟩ else (if i < 65 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a2000160000280000d00000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000281000500000a0000140000280000500000a2000160010280000d00000b00011400006, 0x1⟩))) else (if i < 68 then (if i < 67 then ⟨17, 0x80000500000a0000140400280000500000a0000140000280000500000a2000160020280000d00000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0100140000280000500000a0000140000280000500000a2000160040280000d00000b00011400006, 0x2001⟩) else (if i < 69 then ⟨17, 0x80000500000a0100160000280000d00000a0000140000280000500000a2000160040280000d00000b00011400006, 0x1001⟩ else (if i < 70 then ⟨17, 0x80000500000a0100160000280800d00000a0000140000280000500000a2000160040280040d00000b00011400006, 0x1⟩ else ⟨17, 0x8c000500000a0000140000280004500010a0000140000280000500000a2000160000280000d00000b00011400006, 0x11⟩)))) else (if i < 76 then (if i < 73 then (if i < 72 then ⟨17, 0x80800500000a0000140000290000500000a0000140001280040500000a2000160000280000d00000b00011400006, 0x11⟩ else ⟨17, 0x88800500000a0000140000290004500000a0000140001280040500000a2000160000280000d00000b00011400006, 0x11⟩) else (if i < 74 then ⟨17, 0x80800500000a0000144000280000500000a0000140002280040500000a2000160000280000d00000b00011400006, 0x11⟩ else (if i < 75 then ⟨17, 0x80800500000a1000140000280000500000a0000140004280040500000a2000160000280000d00000b00011400006, 0x11⟩ else ⟨17, 0x81000500000a0000148000280000500000a0000940010280000500000a2000160000280000d00000b00011400006, 0x11⟩))) else (if i < 79 then (if i < 77 then ⟨17, 0x81000500000a2000140000280000500000a0001140010280000500000a2000160000280000d00000b00011400006, 0x11⟩ else (if i < 78 then ⟨17, 0x80000500000a0000140000280000500000a0000148000280000500000a2000940000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000b0000148000680000500000a2000940000280000500000b00011400006, 0x1⟩)) else (if i < 80 then ⟨17, 0x80000500000a0000144000280000500000a0000148002280000500000a2000940000280000500000b00011400006, 0x1⟩ else (if i < 81 then ⟨17, 0x80400500000a0000140000288000500000a0000148000280004500100a2000940000280000500000b00011400006, 0x101⟩ else ⟨17, 0x88000500000a1000140000280004500000a0000148004280000500000a2000940000280000500000b00011400006, 0x1⟩))))))) else (if i < 123 then (if i < 102 then (if i < 92 then (if i < 87 then (if i < 84 then (if i < 83 then ⟨17, 0x80000500000a1000140000280000500000a0000148004280000500000a2000940000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80400500000a1000140000280000500000a0000148004280000500100a2000940000280000500000b00011400006, 0x1⟩) else (if i < 85 then ⟨17, 0x80000500000a0000140000280000500000a2000140000280000500000a2001140000280000500000b00011400006, 0x1⟩ else (if i < 86 then ⟨17, 0x80000500000a0000140000280000500000a2000160000280000d00000a2001140000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a2000160000280000d00000a2001140000280000500000b00011400006, 0x101⟩))) else (if i < 89 then (if i < 88 then ⟨17, 0x80000500000a0000140000280000580000a2000340000280000500000a2001140000280000500000b00011400006, 0x1⟩ else ⟨17, 0x88400500000a0000140000280004500000a2000160000280000d00100a2001140000280000500000b00011400006, 0x101⟩) else (if i < 90 then ⟨17, 0x80000500000a0000148000280000500000a2000940000280000500000a2001140000280000500000b00011400006, 0x1⟩ else (if i < 91 then ⟨17, 0x80000500000a0000148000284000500000a2000940000280000500010a2001140000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a2000140000280000500000a2001140000280000500000a2001140000280000500000b00011400006, 0x1⟩)))) else (if i < 97 then (if i < 94 then (if i < 93 then ⟨17, 0x88000500000b2000140000680004500000a2001140000280000500000a2001140000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000508000a0000140000280000500000a2002140000280000500000b00011400006, 0x1⟩) else (if i < 95 then ⟨17, 0x80000500000a0000140000280000508000b0000140000680000500000a2002140000280000500000b00011400006, 0x1⟩ else (if i < 96 then ⟨17, 0x81000500000a0000140000280000508000a0000140010280000500000a2002140000280000500000b00011400006, 0x401⟩ else ⟨17, 0x80000500000a0000140000280000508000b0000140000680000500000a2002140000280000500000b00011400006, 0x201⟩))) else (if i < 99 then (if i < 98 then ⟨17, 0x80000500000a4000140400280000508004a0000140000280000500000a2002140020280000500000b00011400006, 0x1⟩ else ⟨17, 0x88000500000b0000140000680004508000b0000140000680000500000a2002140000280000500000b00011400006, 0x201⟩) else (if i < 100 then ⟨17, 0x98000500000a0000140001280004508000b0000140000680000500000a2002140000280000500000b00011400006, 0x201⟩ else (if i < 101 then ⟨17, 0x80000500000a0000140800280000500000a0000140000280000500000a2008140000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0000140800288000500000a0000140000288004500000a2008140000280004500000b00011400006, 0x1⟩))))) else (if i < 112 then (if i < 107 then (if i < 104 then (if i < 103 then ⟨17, 0x80000500000a0200140000280000500000a0000140000280000500000a2010140000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0200160000288000d00000a0000140000280004500000a2010140000280000500000b00011400006, 0x101⟩) else (if i < 105 then ⟨17, 0x80000500000a0200142000280000500000a0000140000288008500000a2010140000280004500000b00011400006, 0x1⟩ else (if i < 106 then ⟨17, 0x80000500000a2200142000280000500000b0001140000680008500000a2010140000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0200160000280000d00000a0000140000280000500000a2010140000280000500000b00011400006, 0x1001⟩))) else (if i < 109 then (if i < 108 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a2000140000280000500000b00011400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140800280000500000a0000140000280000500000b00081400006, 0x101⟩) else (if i < 110 then ⟨17, 0x84000500000a0000160000280000d00010a0000140800280000500000a0000140000280000500000b00081400006, 0x101⟩ else (if i < 111 then ⟨17, 0x80080500000a0000140000280000500000a0000140800280000500000a0000140000280400500000b00081400006, 0x101⟩ else ⟨17, 0x80080500000a00001400002c0000500001a0000140800280000500000a0000140000280400500000b00081400006, 0x101⟩)))) else (if i < 117 then (if i < 114 then (if i < 113 then ⟨17, 0x88000500000b0000140000680004500000a0000140800280000500000a0000140000280000500000b00081400006, 0x101⟩ else ⟨17, 0x80100500000a0000140000280000500000a0000140800280000500000a0000140100280000500000b00081400006, 0x101⟩) else (if i < 115 then ⟨17, 0x80200500000a0000140000280000500000a0000140800280000500000a0040140000280000500000b00081400006, 0x101⟩ else (if i < 116 then ⟨17, 0x80200500000a00001400002c0000500001a0000140800280000500000a0040140000280000500000b00081400006, 0x101⟩ else ⟨17, 0x80200500000a4000140000280000500004a0000140800280000500000a0040140000280000500000b00081400006, 0x101⟩))) else (if i < 120 then (if i < 118 then ⟨17, 0x80400500000a0000140000280000500000a0000140800280000500100a0000140000280000500000b00081400006, 0x101⟩ else (if i < 119 then ⟨17, 0x98000500000a0000140001280004500000a0000140800280000500000a0000140000280000500000b00081400006, 0x101⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140800288000500000a0000140000280004500000b00081400006, 0x1⟩)) else (if i < 121 then ⟨17, 0x88000500000b0200140000680004500000a1000140800288000500000a0010140004280004500000b00081400006, 0x1⟩ else (if i < 122 then ⟨17, 0x84000500000a0000140800280000500010a1000140800288000500000a0008140004280004500000b00081400006, 0x1001⟩ else ⟨17, 0x98000500000a0000140001280004500000a1000140800288000500000a0000140004280004500000b00081400006, 0x21⟩)))))) else (if i < 144 then (if i < 133 then (if i < 128 then (if i < 125 then (if i < 124 then ⟨17, 0x88000500000b0000140000680004500000a0000140800288000500000a0000140000280004500000b00081400006, 0x11⟩ else ⟨17, 0x98000500000a0000140001280004500000a0000140800288000500000a0000140000280004500000b00081400006, 0x11⟩) else (if i < 126 then ⟨17, 0x80000500000a0000140000280000500000a0000140800290000500000a0000140001280000500000b00081400006, 0x1⟩ else (if i < 127 then ⟨17, 0x80080500000a0000140000280000500000a0000140800290000500000a0000140001280400500000b00081400006, 0x21⟩ else ⟨17, 0x84000500000a0000160000280000d00010a0000140800290000500000a0000140001280000500000b00081400006, 0x21⟩))) else (if i < 130 then (if i < 129 then ⟨17, 0x88000500000b0000140000680004500000a0000140800290000500000a0000140001280000500000b00081400006, 0x21⟩ else ⟨17, 0x98000500000a0000140001280004500000a0000140800290000500000a0000140001280000500000b00081400006, 0x21⟩) else (if i < 131 then ⟨17, 0x80000500000a0000140000280000500000b0000140800680000500000a0000140000280000500000b00081400006, 0x1⟩ else (if i < 132 then ⟨17, 0x80080500000a0000140000280000500000b0000140800680000500000a0000140000280400500000b00081400006, 0x81⟩ else ⟨17, 0x80080500000a0000140000280000510000b0000140800680000500008a0000140000280400500000b00081400006, 0x81⟩)))) else (if i < 138 then (if i < 135 then (if i < 134 then ⟨17, 0x80000500000a0000140000288000500000b0000140800680004500000a0000140000280000500000b00081400006, 0x1⟩ else ⟨17, 0x80000500000a0000160000288000d00000b0000140800680004500000a0000140000280000500000b00081400006, 0x1⟩) else (if i < 136 then ⟨17, 0x80000500000a0000142000280000500000b0000140800680008500000a0000140000280000500000b00081400006, 0x1⟩ else (if i < 137 then ⟨17, 0x80200500000a0000142000280000500000b0000140800680008500000a0040140000280000500000b00081400006, 0x1001⟩ else ⟨17, 0x98000500000a0000140001280004500000b0000140800680000500000a0000140000280000500000b00081400006, 0x81⟩))) else (if i < 141 then (if i < 139 then ⟨17, 0x80000500000a0000140000290000500000a0000140801280000500000a0000140000280000500000b00081400006, 0x1⟩ else (if i < 140 then ⟨17, 0x80080500000a0000160000290000d00000a0000140801280000500000a0000140000280400500000b00081400006, 0x401⟩ else ⟨17, 0x80100500000a0000140000290000500000a0000140801280000500000a0000140100280000500000b00081400006, 0x801⟩)) else (if i < 142 then ⟨17, 0x80180500000a0000160000290000d00000a0000140801280000500000a0000140100280400500000b00081400006, 0x401⟩ else (if i < 143 then ⟨17, 0x80100500000a0000160000290000d00000a0000140801280000500000a0000140100280000500000b00081400006, 0x401⟩ else ⟨17, 0x80000500000a0000144000280000500000a0000140802280000500000a0000140000280000500000b00081400006, 0x1⟩))))) else (if i < 154 then (if i < 149 then (if i < 146 then (if i < 145 then ⟨17, 0x80000500000a00001440002c0000510001a0000140802280000500008a0000140000280000500000b00081400006, 0x1⟩ else ⟨17, 0x80000500000a00001440002c0000520001a0000140802280002500000a0000140000280000500000b00081400006, 0x1⟩) else (if i < 147 then ⟨17, 0x80080500000a0000144000280000500000a0000140802280000500000a0000140000280400500000b00081400006, 0x1001⟩ else (if i < 148 then ⟨17, 0x80100500000a0000144000280000500000a0000140802280000500000a0000140100280000500000b00081400006, 0x1001⟩ else ⟨17, 0x80100500000a00001440002c0000520001a0000140802280002500000a0000140100280000500000b00081400006, 0x41⟩))) else (if i < 151 then (if i < 150 then ⟨17, 0x84000500000a0000144000280000500010a0000140802280000500000a0000140000280000500000b00081400006, 0x1001⟩ else ⟨17, 0x80000500000a1000140000280000500000a0000140804280000500000a0000140000280000500000b00081400006, 0x1⟩) else (if i < 152 then ⟨17, 0x80000500000a1000160000280000d00000a0000140804280000500000a0000140000280000500000b00081400006, 0x1001⟩ else (if i < 153 then ⟨17, 0x80200500000a1000160000280000d00000a0000140804280000500000a0040140000280000500000b00081400006, 0x1001⟩ else ⟨17, 0x80400500000a1000160000280000d00000a0000140804280000500100a0000140000280000500000b00081400006, 0x1001⟩)))) else (if i < 159 then (if i < 156 then (if i < 155 then ⟨17, 0x80000500000a0000140000280000500000a0000140800280000500000a0000140000280000500000b00081400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0200140000280000500000a0000140000280000500000b00101400006, 0x201⟩) else (if i < 157 then ⟨17, 0x88000500000b0000140000680004500000a0200140000280000500000a0000140000280000500000b00101400006, 0x201⟩ else (if i < 158 then ⟨17, 0x80200500000a0000140000280000500000a0200140000280000500000a0040140000280000500000b00101400006, 0x201⟩ else ⟨17, 0x98000500000a0000140001280004500000a0200140000280000500000a0000140000280000500000b00101400006, 0x201⟩))) else (if i < 162 then (if i < 160 then ⟨17, 0x80400500000a0000140000280000500000a0200140000280000500100a0000140000280000500000b00101400006, 0x201⟩ else (if i < 161 then ⟨17, 0x80080500000a0000140000280000500000a0200140000280000500000a0000140000280400500000b00101400006, 0x201⟩ else ⟨17, 0x80080500000a0000140000280000500000a0200140000280000500000b0000140000680400500000b00101400006, 0x201⟩)) else (if i < 163 then ⟨17, 0x80800500000a0000140000280000500000a0200140000280040500000a0000140000280000500000b00101400006, 0x201⟩ else (if i < 164 then ⟨17, 0x80180500000a0000160000280000d00000a0200140000280000500000a0000140100280400500000b00101400006, 0x201⟩ else ⟨17, 0x80100500000a0000140000280000500000a0200140000280000500000a0000140100280000500000b00101400006, 0x201⟩)))))))) else (if i < 248 then (if i < 206 then (if i < 185 then (if i < 175 then (if i < 170 then (if i < 167 then (if i < 166 then ⟨17, 0x80200500000a0000160000280000d00000a0200140000280000500000a0040140000280000500000b00101400006, 0x201⟩ else ⟨17, 0x80400500000a0000142000280000500000a0200140000280008500100a0000140000280000500000b00101400006, 0x201⟩) else (if i < 168 then ⟨17, 0x80c00500000a0000140000280000500000a0200140000280040500100a0000140000280000500000b00101400006, 0x201⟩ else (if i < 169 then ⟨17, 0x80000500000a0000140000280000500000a0200142000280000500000a0000140000280008500000b00101400006, 0x1⟩ else ⟨17, 0x80000500000a0200140000280000500000a0200142000280000500000b0010140000680008500000b00101400006, 0x2001⟩))) else (if i < 172 then (if i < 171 then ⟨17, 0xc0400500001a0000140000280000500000a0200142000280000500100a0000140000280008500000b00101400006, 0x11⟩ else ⟨17, 0x80800500000a0000140000280000500000a0200142000280040500000a0000140000280008500000b00101400006, 0x11⟩) else (if i < 173 then ⟨17, 0x84000500000a0000160000280000d00010a0200142000280000500000a0000140000280008500000b00101400006, 0x11⟩ else (if i < 174 then ⟨17, 0x88000500000b0000140000680004500000a0200142000280000500000a0000140000280008500000b00101400006, 0x11⟩ else ⟨17, 0x98000500000a0000140001280004500000a0200142000280000500000a0000140000280008500000b00101400006, 0x11⟩)))) else (if i < 180 then (if i < 177 then (if i < 176 then ⟨17, 0x80000500000a0000140000280000500000a0200144000280000500000a0000140002280000500000b00101400006, 0x1⟩ else ⟨17, 0x80000500000a0000140800280000500000a0200144000280000500000a0008140002280000500000b00101400006, 0x1⟩) else (if i < 178 then ⟨17, 0x80080500000a0000140800280000500000a0200144000280000500000a0008140002280400500000b00101400006, 0x1001⟩ else (if i < 179 then ⟨17, 0x80800500000a0000140000280000500000a0200144000280040500000a0000140002280000500000b00101400006, 0x21⟩ else ⟨17, 0x84000500000a0000160000280000d00010a0200144000280000500000a0000140002280000500000b00101400006, 0x21⟩))) else (if i < 182 then (if i < 181 then ⟨17, 0x88000500000b0000140000680004500000a0200144000280000500000a0000140002280000500000b00101400006, 0x21⟩ else ⟨17, 0x98000500000a0000140001280004500000a0200144000280000500000a0000140002280000500000b00101400006, 0x21⟩) else (if i < 183 then ⟨17, 0x80000500000a0000140000280000500000a0200160000280000d00000a0000140000280000500000b00101400006, 0x1⟩ else (if i < 184 then ⟨17, 0x80000500000a0000140000290000500000a0200160001280000d00000a0000140000280000500000b00101400006, 0x1⟩ else ⟨17, 0x80080500000a0000140000280000500000a0200160000280000d00000a0000140000280400500000b00101400006, 0x101⟩))))) else (if i < 195 then (if i < 190 then (if i < 187 then (if i < 186 then ⟨17, 0x80000500000a0000140000290000500000a0200160001280000d00000a0000140000280000500000b00101400006, 0x801⟩ else ⟨17, 0x80000500000a0000160000290000d00000a0200160001280000d00000a0000140000280000500000b00101400006, 0x1⟩) else (if i < 188 then ⟨17, 0x80000500000a0000160000290000d00000a0200160001280000d00000a0000140000280000500000b00101400006, 0x41⟩ else (if i < 189 then ⟨17, 0x80000500000a0000144000280000500000a0200160002280000d00000a0000140000280000500000b00101400006, 0x1001⟩ else ⟨17, 0x80000500000a0000144000284000500000a0200160002280000d00010a0000140000280000500000b00101400006, 0x1⟩))) else (if i < 192 then (if i < 191 then ⟨17, 0x80000500000a0000140000280000580000a0200340000280000500000a0000140000280000500000b00101400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000580000a02003400002c0000500001a0000140000280000500000b00101400006, 0x1⟩) else (if i < 193 then ⟨17, 0x80000500000b0000144000680000580000a0200340002280000500000a0000140000280000500000b00101400006, 0x1⟩ else (if i < 194 then ⟨17, 0x80000500000b0000144000680000580000a0200340002280000580000a0000340000280000500000b00101400006, 0x41⟩ else ⟨17, 0x80000500000a0000140000288000580000a02003400002c0004500001a0000140000280000500000b00101400006, 0x1⟩)))) else (if i < 200 then (if i < 197 then (if i < 196 then ⟨17, 0x80100500000a0000140000280000580000a0200340000280000500000a0000140100280000500000b00101400006, 0x101⟩ else ⟨17, 0x80000500000a0000140000288000580000a02003400002c0004500001a0000140000280000500000b00101400006, 0x21⟩) else (if i < 198 then ⟨17, 0x80000500000a0000144000280000580000a0200340002280000500000a0000140000280000500000b00101400006, 0x1⟩ else (if i < 199 then ⟨17, 0x98000500000a0000140001280004580000a02003400002c0000500001a0000140000280000500000b00101400006, 0x81⟩ else ⟨17, 0x80000500000a0000148000280000500000a0200940000280000500000a0000140000280000500000b00101400006, 0x1⟩))) else (if i < 203 then (if i < 201 then ⟨17, 0x80000500000a0200148000288000500000a02009400002c0004500001a0010140000280000500000b00101400006, 0x11⟩ else (if i < 202 then ⟨17, 0x80100500000b0000148000680000500000a0200940000280000500000a0000140100280000500000b00101400006, 0x801⟩ else ⟨17, 0x80000500000a0000148000284000500000a0200940000280000500010a0000140000280000500000b00101400006, 0x1⟩)) else (if i < 204 then ⟨17, 0x84000500000a0000148000284000500010a0200940000280000500010a0000140000280000500000b00101400006, 0x21⟩ else (if i < 205 then ⟨17, 0x84000500000a0000148000280000500010a0200940000280000500000a0000140000280000500000b00101400006, 0x1001⟩ else ⟨17, 0x80000500000a2000140000280000500000a0201140000280000500000a0000140000280000500000b00101400006, 0x1⟩)))))) else (if i < 227 then (if i < 216 then (if i < 211 then (if i < 208 then (if i < 207 then ⟨17, 0x80000500000a2000142000280000500000a0201140000280008500000b0000140000680000500000b00101400006, 0x21⟩ else ⟨17, 0x80000500000a2000160000280000d00000a0201140000280000500000a0000140000280000500000b00101400006, 0x1001⟩) else (if i < 209 then ⟨17, 0x80000500000a2000160000288000d00000a0201140000280004500000b0000140000680000500000b00101400006, 0x21⟩ else (if i < 210 then ⟨17, 0x80800500000a2000140800280000500000a0201140000280040500000a0008140000280000500000b00101400006, 0x11⟩ else ⟨17, 0x88000500000a2000140800280004500000a0201140000280000500000a0008140000280000500000b00101400006, 0x11⟩))) else (if i < 213 then (if i < 212 then ⟨17, 0x80000500000a0000140000280000500000a0200140000280000500000a0000140000280000500000b00101400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500800a0000140000280000500000a0000140000280000500000b00201400006, 0x401⟩) else (if i < 214 then ⟨17, 0x80200500000a0000140000280000500800a0000140000280000500000a0040140000280000500000b00201400006, 0x401⟩ else (if i < 215 then ⟨17, 0x80400500000a0000140000280000500800a0000140000280000500100a0000140000280000500000b00201400006, 0x401⟩ else ⟨17, 0x81800500000a0000140000280000500800a0000140010280040500000a0000140000280000500000b00201400006, 0x401⟩)))) else (if i < 221 then (if i < 218 then (if i < 217 then ⟨17, 0x80400500000a0000140000280800500800a0000140000280000500100a0000140000280040500000b00201400006, 0x401⟩ else ⟨17, 0x80800500000a0000140000280000500800a0000140000280040500000a0000140000280000500000b00201400006, 0x401⟩) else (if i < 219 then ⟨17, 0x81000500000a0000140000280000500800a0000140010280000500000a0000140000280000500000b00201400006, 0x401⟩ else (if i < 220 then ⟨17, 0x80000500000a0000140000280000500800a1000140000280000500000a0000140004280000500000b00201400006, 0x1⟩ else ⟨17, 0x80800500000a0000140000280000500800a1000140000280040500000a0000140004280000500000b00201400006, 0x21⟩))) else (if i < 224 then (if i < 222 then ⟨17, 0x81000500000a0000140000280000500800a1000140010280000500000a0000140004280000500000b00201400006, 0x21⟩ else (if i < 223 then ⟨17, 0x88000500000b0000140000680004500800a1000140000280000500000a0000140004280000500000b00201400006, 0x21⟩ else ⟨17, 0x98000500000a0000140001280004500800a1000140000280000500000a0000140004280000500000b00201400006, 0x21⟩)) else (if i < 225 then ⟨17, 0x80000500000a0000140000280000500800b0000140000680000500000a0000140000280000500000b00201400006, 0x1⟩ else (if i < 226 then ⟨17, 0x80000500000a0000148000280000500800b0000940000680000500000a0000140000280000500000b00201400006, 0x1⟩ else ⟨17, 0x80000500000a2000140000280000500800b0001140000680000500000a0000140000280000500000b00201400006, 0x1⟩))))) else (if i < 237 then (if i < 232 then (if i < 229 then (if i < 228 then ⟨17, 0x80200500000a0000140000280000500800b0000140000680000500000a0040140000280000500000b00201400006, 0x201⟩ else ⟨17, 0x88000500000b0000140000680004500800b0000140000680000500000a0000140000280000500000b00201400006, 0x201⟩) else (if i < 230 then ⟨17, 0x98000500000a0000140001280004500800b0000140000680000500000a0000140000280000500000b00201400006, 0x201⟩ else (if i < 231 then ⟨17, 0x80000500000a00001400002c0000500801a0000140000280000500000a0000140000280000500000b00201400006, 0x1⟩ else ⟨17, 0x80000500000a00001400002c0000500801a0000160000280000d00000a0000140000280000500000b00201400006, 0x1⟩))) else (if i < 234 then (if i < 233 then ⟨17, 0x80000500000a00001440002c0000500801a0000160002280000d00000a0000140000280000500000b00201400006, 0x1⟩ else ⟨17, 0x80000500000a00001440002c0000500801a0000160002280000d00000a0000140000280000500000b00201400006, 0x41⟩) else (if i < 235 then ⟨17, 0x80000500000a4000140000280000500804a0000140000280000500000a0000140000280000500000b00201400006, 0x1⟩ else (if i < 236 then ⟨17, 0x80000500000a0000140000280000500800a0000140000280000500000a0000140000280000500000b00201400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280200500000a0000140000280000500000a0000140000280000500000b00401400006, 0x1⟩)))) else (if i < 242 then (if i < 239 then (if i < 238 then ⟨17, 0x80000500000a0000160000280200d00000b0000148000680000500000a0000940000280000500000b00401400006, 0x41⟩ else ⟨17, 0x80000500000a0000160000280200d00000b0000148000680000500000b0000940000680000500000b00401400006, 0x81⟩) else (if i < 240 then ⟨17, 0x80000500000a0000148000280200520000a00009400002c0002500001a0000140000280000500000b00401400006, 0x401⟩ else (if i < 241 then ⟨17, 0x80000500000a0000140000280200580000a4000340000280000500004a0000140000280000500000b00401400006, 0x81⟩ else ⟨17, 0x80000500000a0000140000280200580000a4000340000280000580004a0000340000280000500000b00401400006, 0x101⟩))) else (if i < 245 then (if i < 243 then ⟨17, 0x81000500000a0000140000280200500000a0000140010280000500000a0000140000280000500000b00401400006, 0x801⟩ else (if i < 244 then ⟨17, 0x80000500000a0000140080280000500000a0000140000280000500000a0000140000280000500000b00801400006, 0x1⟩ else ⟨17, 0x84000500000a0100140080280000500010a0000140000280000500000a0000140040280000500000b00801400006, 0x1⟩)) else (if i < 246 then ⟨17, 0x84000500000a0000140080280000500010a0000140000280000500000a0000140000280000500000b00801400006, 0x1⟩ else (if i < 247 then ⟨17, 0x84000500000a0000140080280000500010a0000140000280000500000a0000140000280000500000b00801400006, 0x4001⟩ else ⟨17, 0x84000500000a0100140080280000500010a0000140000280000500000a0000140040280000500000b00801400006, 0x21⟩))))))) else (if i < 289 then (if i < 268 then (if i < 258 then (if i < 253 then (if i < 250 then (if i < 249 then ⟨17, 0x84000500000a0100140080280000500010a2000140000280000500000a0001140040280000500000b00801400006, 0x1⟩ else ⟨17, 0xc4000500001a0000140080280000500010a0000140000280000500000a0000140000280000500000b00801400006, 0x1⟩) else (if i < 251 then ⟨17, 0x80000500000a0020140000280000500000a0000140000280000500000a0000140000280000500000b01001400006, 0x2001⟩ else (if i < 252 then ⟨17, 0x80000500000a0020140200280000500000a0000140000280000500000a0000140000280080500000b01001400006, 0x1⟩ else ⟨17, 0x80000500000a0020140200280000500000a0000144000280000500000a0000140002280080500000b01001400006, 0x1⟩))) else (if i < 255 then (if i < 254 then ⟨17, 0x80000500000a0020140400280000500000a0000140000280000500000a0000140020280000500000b01001400006, 0x1⟩ else ⟨17, 0x80000500000a0020140400280000510000a0000140000280000580008a0000340020280000500000b01001400006, 0x401⟩) else (if i < 256 then ⟨17, 0x80000500000a0020140400280000510000a1000140000280000580008a0000340024280000500000b01001400006, 0x1⟩ else (if i < 257 then ⟨17, 0x80000500000a0020140400280000500000a2000140000280000500000a0001140020280000500000b01001400006, 0x1⟩ else ⟨17, 0x80000500000a0020142000280000500000a0000140000280008500000a0000140000280000500000b01001400006, 0x1⟩)))) else (if i < 263 then (if i < 260 then (if i < 259 then ⟨17, 0x80000500000a0020142000280000500000b0000144000680008500000a0000140002280000500000b01001400006, 0x21⟩ else ⟨17, 0x80000500000a2020142000280000500000b0001140000680008500000a0000140000280000500000b01001400006, 0x1⟩) else (if i < 261 then ⟨17, 0x80000500000a0020144000280000500000a0000140002280000500000a0000140000280000500000b01001400006, 0x1⟩ else (if i < 262 then ⟨17, 0x80000500000a0020144000280000500000a0000148002280000500000a0000940000280000500000b01001400006, 0x1⟩ else ⟨17, 0x80000500000a0020144000280000500000a0000160002280000d00000a0000140000280000500000b01001400006, 0x1⟩))) else (if i < 265 then (if i < 264 then ⟨17, 0x80000500000a0020148000280000500000a0000940000280000500000a0000140000280000500000b01001400006, 0x1⟩ else ⟨17, 0x80000500000a0020160000280000d00000a0000140000280000500000a0000140000280000500000b01001400006, 0x1⟩) else (if i < 266 then ⟨17, 0x80000500000a0020160000288000d00000a0000140000280004500000a0000140000280000500000b01001400006, 0x1⟩ else (if i < 267 then ⟨17, 0x80000500000a0020160000290000d00000a0000140001280000500000a0000140000280000500000b01001400006, 0x1⟩ else ⟨17, 0x80000500000a0020140000280000500000a0000140000280000500000a0000140000280000500000b01001400006, 0x1⟩))))) else (if i < 278 then (if i < 273 then (if i < 270 then (if i < 269 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000140000280000500000b00001400006, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000144000280000500000b00001400026, 0x2⟩) else (if i < 271 then ⟨17, 0x80000500000a0000140000280000500800a0000140000280000500000a0000144000280000500000b00201400026, 0x0⟩ else (if i < 272 then ⟨17, 0x80000500000a0000140000280000500800a0000140000280000500000b0000144000680000500000b00201400026, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500800a1000140000280000500000a0000144004280000500000b00201400026, 0x0⟩))) else (if i < 275 then (if i < 274 then ⟨17, 0x80000500000a0000140000281000500800a0000140000280000500000a0000144010280000500000b00201400026, 0x0⟩ else ⟨17, 0x81800500000a0000140000280000500800a0000140010280040500000b0000144000680000500000b00201400026, 0x408⟩) else (if i < 276 then ⟨17, 0x81000500000a0000140000281000500800a0000140010280000500000a0000144010280000500000b00201400026, 0x408⟩ else (if i < 277 then ⟨17, 0x98000500000a0000140001280004500800a1000140000280000500000a0000144004280000500000b00201400026, 0x208⟩ else ⟨17, 0x80000500000a0000140000280200500000a0000140000280000500000a0000144000280000500000b00401400026, 0x0⟩)))) else (if i < 283 then (if i < 280 then (if i < 279 then ⟨17, 0x80000500000a0000140000280200500000a0000140000280000500000b0000144000680000500000b00401400026, 0x0⟩ else ⟨17, 0x80000500000a0000140400280200500000a0000140000280000500000a0000144020280000500000b00401400026, 0x0⟩) else (if i < 281 then ⟨17, 0x80000500000a0000140400280200500000a0000140000280000500000a0000144020280000500000b00401400026, 0x8⟩ else (if i < 282 then ⟨17, 0x80000500000a0000140400280200500000a0000140000280000520000a0000144020280002500000b00401400026, 0x100⟩ else ⟨17, 0x80000500000a0000140080280000500000a0000140000280000500000a0000144000280000500000b00801400026, 0x0⟩))) else (if i < 286 then (if i < 284 then ⟨17, 0x80000500000a0000140080281000500000a0000140000280000500000a0000144010280000500000b00801400026, 0x8⟩ else (if i < 285 then ⟨17, 0x80000500000a00001400802c0000501001a0000140000280000500000a0000144000280000500080b00801400026, 0x0⟩ else ⟨17, 0x84000500000a0000140080280000500010b0000144000680000500000a0000144002280000500000b00801400026, 0x1080⟩)) else (if i < 287 then ⟨17, 0x84000500000a0000140080280000500010a0000140000280000500000a0000144000280000500000b00801400026, 0x1010⟩ else (if i < 288 then ⟨17, 0x80000500000a0020140000280000500000a0000140000280000500000a0000144000280000500000b01001400026, 0x0⟩ else ⟨17, 0x80000500000a0020160000290000d00000a0000160001280000d00000a0000144000280000500000b01001400026, 0x410⟩)))))) else (if i < 310 then (if i < 299 then (if i < 294 then (if i < 291 then (if i < 290 then ⟨17, 0x80000500000a0020140400280000500000a0000140000280000500000a0000144020280000500000b01001400026, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000144000280000500000b00001400026, 0x0⟩) else (if i < 292 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a1000140000280000500000b00001400046, 0x2⟩ else (if i < 293 then ⟨17, 0x80000500000a0000140000280000500000a0000140800280000500000a1000140000280000500000b00081400046, 0x0⟩ else ⟨17, 0x80000500000a0000140800280000500000a0000140800280000500000a1008140000280000500000b00081400046, 0x0⟩))) else (if i < 296 then (if i < 295 then ⟨17, 0x80400500000b0000140800680000500000a0000140800280000500100a1008140000280000500000b00081400046, 0x900⟩ else ⟨17, 0x84000500000a0000140800280000500010a0000140800280000500000a1008140000280000500000b00081400046, 0x1100⟩) else (if i < 297 then ⟨17, 0x84000500000a0000144000280000500010a0000140802280000500000a1000140000280000500000b00081400046, 0x20⟩ else (if i < 298 then ⟨17, 0x80080500000a0000140400280000500000a0000140800280000500000a1000140020280400500000b00081400046, 0x120⟩ else ⟨17, 0x80080500000a0100140000280000500000a0000140800280000500000a1000140040280400500000b00081400046, 0x120⟩)))) else (if i < 304 then (if i < 301 then (if i < 300 then ⟨17, 0x84000500000a0000160000280000d00010a0000140800280000500000a1000140000280000500000b00081400046, 0x120⟩ else ⟨17, 0x98000500000a0000140001280004500000a0000140800280000500000a1000140000280000500000b00081400046, 0x120⟩) else (if i < 302 then ⟨17, 0x88000500000a0000140000280004500000a0000140800280000500000a1000140000280000500000b00081400046, 0x120⟩ else (if i < 303 then ⟨17, 0x80000500000a0000140000280200500000a0000140000280000500000a1000140000280000500000b00401400046, 0x0⟩ else ⟨17, 0x80000500000a0000140080280000500000a0000140000280000500000a1000140000280000500000b00801400046, 0x0⟩))) else (if i < 307 then (if i < 305 then ⟨17, 0x80040500000a0000140080280000500000a0000140000280000500000a1000160000280000d01000b00801400046, 0x0⟩ else (if i < 306 then ⟨17, 0xc4000500001a0000140080280000500010a0000140000280000500000a1000140000280000500000b00801400046, 0x0⟩ else ⟨17, 0x80000500000a0020140000280000500000a0000140000280000500000a1000140000280000500000b01001400046, 0x0⟩)) else (if i < 308 then ⟨17, 0x80000500000a0020140000280000500000a0000148000280000500000a1000940000280000500000b01001400046, 0x2000⟩ else (if i < 309 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a1000140000280000500000b00001400046, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140400280000500000a0000140000280000500000b00001400206, 0x0⟩))))) else (if i < 320 then (if i < 315 then (if i < 312 then (if i < 311 then ⟨17, 0x80000500000a0000140000280000500800a0000140400280000500000a0000140000280000500000b00201400206, 0x0⟩ else ⟨17, 0x80000500000a0000140000290000500800a0000140401280000500000a0000140000280000500000b00201400206, 0x0⟩) else (if i < 313 then ⟨17, 0x80000500000a0000140000280200500000a0000140400280000500000a0000140000280000500000b00401400206, 0x0⟩ else (if i < 314 then ⟨17, 0x80000500000a0000144000280200500000a0000140402280000500000a0000140000280000500000b00401400206, 0x80⟩ else ⟨17, 0x80200500000a0000140000280200500000a0000140400280000500000a0040140000280000500000b00401400206, 0x900⟩))) else (if i < 317 then (if i < 316 then ⟨17, 0x80000500000a0000140000280000500000a0100140000280000500000a0000140000280000500000b00001400406, 0x0⟩ else ⟨17, 0x80000500000a0000140000280200500000a0100140000280000500000a0000140000280000500000b00401400406, 0x0⟩) else (if i < 318 then ⟨17, 0x80000500000a0000140080280000500000a0100140000280000500000a0000140000280000500000b00801400406, 0x0⟩ else (if i < 319 then ⟨17, 0x80800500000a0100140080280800500000a0100140000280040500000a0000140040280040500000b00801400406, 0x220⟩ else ⟨17, 0x80c00500000a0000140000280200500000a0100140000280040500100a0000140000280000500000b00401400406, 0xa00⟩)))) else (if i < 325 then (if i < 322 then (if i < 321 then ⟨17, 0x80800500000a0000140080280000500000a0100140000280040500000a0000140000280000500000b00801400406, 0x1200⟩ else ⟨17, 0x80000500000a0000160000280200d00000a0100140000280000500000a0000140000280000500000b00401400406, 0x0⟩) else (if i < 323 then ⟨17, 0x80400500000a0000160000280200d00000a0100140000280000500100a0000140000280000500000b00401400406, 0x208⟩ else (if i < 324 then ⟨17, 0x80000500000a0000140000280000500400a0000140000280000500000a0000140000280000500000b00001400806, 0x0⟩ else ⟨17, 0x80000500000a0000140080280000500400a0000140000280000500000a0000140000280000500000b00801400806, 0x0⟩))) else (if i < 328 then (if i < 326 then ⟨17, 0x80000500000a4000140080280000500404a0000140000280000500000a0000140000280000500000b00801400806, 0x0⟩ else (if i < 327 then ⟨17, 0x80000500000a0020140000280000500400a0000140000280000500000a0000140000280000500000b01001400806, 0x0⟩ else ⟨17, 0x80800500000a0000140080280800500400a0000140000280040500000a00001400002c0040500001b00801400806, 0x420⟩)) else (if i < 329 then ⟨17, 0x80000500000a0000140000280100500000a0000140000280000500000a0000140000280000500000b00001401006, 0x0⟩ else (if i < 330 then ⟨17, 0x80000500000a0020140000280100500000a0000140000280000500000a0000140000280000500000b01001401006, 0x0⟩ else ⟨17, 0x80000500000a0000140040280000500000a0000140000280000500000a0000140000280000500000b00001402006, 0x0⟩))))))))) else (if i < 497 then (if i < 414 then (if i < 372 then (if i < 351 then (if i < 341 then (if i < 336 then (if i < 333 then (if i < 332 then ⟨17, 0x80000500000a0010140000280000500000a0000140000280000500000a0000140000280000500000b00001404006, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000140000280000500000b00001400006, 0x0⟩) else (if i < 334 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000140000290000500000a00001400012, 0x9⟩ else (if i < 335 then ⟨17, 0x80200500000a0000140000280000500000a4000140000280000500004a0040140000290000500000a00001400012, 0x9⟩ else ⟨17, 0x80200500000a0000140000280000580000a4000340000280000500004a0040140000290000500000a00001400012, 0x9⟩))) else (if i < 338 then (if i < 337 then ⟨17, 0x98000500000a0000140001280004500000a0000140000280000500000a0000140000290000500000a00001400012, 0x9⟩ else ⟨17, 0x80200500000a0000140000284000500000a0000140000280000500010a0040140000290000500000a00001400012, 0x9⟩) else (if i < 339 then ⟨17, 0x81000500000a0000148000280000500000a0000940010280000500000a0000140000290000500000a00001400012, 0x9⟩ else (if i < 340 then ⟨17, 0x81000500000a2000140000280000500000a0001140010280000500000a0000140000290000500000a00001400012, 0x9⟩ else ⟨17, 0x80400500000a0000140000288000500000a0000140000280004500100a0000140000290000500000a00001400012, 0x9⟩)))) else (if i < 346 then (if i < 343 then (if i < 342 then ⟨17, 0x80800500000b0000144000680000500000a0000140002280040500000a0000140000290000500000a00001400012, 0x9⟩ else ⟨17, 0x80400500000a0000142000280000500000a0000140000280008500100a0000140000290000500000a00001400012, 0x9⟩) else (if i < 344 then ⟨17, 0x80800500000a0000140000290000500000a0000140001280040500000a0000140000290000500000a00001400012, 0x9⟩ else (if i < 345 then ⟨17, 0x80800500000a0000144000280000500000a0000140002280040500000a0000140000290000500000a00001400012, 0x9⟩ else ⟨17, 0x81800500000a0000140000280000500000a0000140010280040500000a0000140000290000500000a00001400012, 0x9⟩))) else (if i < 348 then (if i < 347 then ⟨17, 0x80800500000a1000140000280000500000a0000140004280040500000a0000140000290000500000a00001400012, 0x9⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000160000290000d00000a00001400012, 0x1⟩) else (if i < 349 then ⟨17, 0x80000500000a0000140000280000501000a0000140000280000500000a0000160000290000d00080a00001400012, 0x1⟩ else (if i < 350 then ⟨17, 0x80000500000a0040140000280000500000a0000140000280000500000a0000160000290000d00400a00001400012, 0x1⟩ else ⟨17, 0x80000500000a0040148000280000500000a0000940000280000500000a0000160000290000d00400a00001400012, 0x1⟩))))) else (if i < 361 then (if i < 356 then (if i < 353 then (if i < 352 then ⟨17, 0x80000500000a0000140000280400500000a0000140000280000500000a0000160000290000d00100a00001400012, 0x1⟩ else ⟨17, 0x80000500000a0000140100280000500000a0000140000280000500000a0000160000290000d00200a00001400012, 0x1⟩) else (if i < 354 then ⟨17, 0x81000500000a2000140000280000500000a0001140010280000500000a0000160000290000d00000a00001400012, 0x5⟩ else (if i < 355 then ⟨17, 0x80400500000a0000140000288000500000a0000140000280004500100a0000160000290000d00000a00001400012, 0x5⟩ else ⟨17, 0x80800500000b0000144000680000500000a0000140002280040500000a0000160000290000d00000a00001400012, 0x5⟩))) else (if i < 358 then (if i < 357 then ⟨17, 0x80400500000a0000142000280000500000a0000140000280008500100a0000160000290000d00000a00001400012, 0x5⟩ else ⟨17, 0x80800500000a0000140000290000500000a0000140001280040500000a0000160000290000d00000a00001400012, 0x5⟩) else (if i < 359 then ⟨17, 0x80800500000a0000144000280000500000a0000140002280040500000a0000160000290000d00000a00001400012, 0x5⟩ else (if i < 360 then ⟨17, 0x81800500000a0000140000280000500000a0000140010280040500000a0000160000290000d00000a00001400012, 0x5⟩ else ⟨17, 0x80800500000a1000140000280000500000a0000140004280040500000a0000160000290000d00000a00001400012, 0x5⟩)))) else (if i < 366 then (if i < 363 then (if i < 362 then ⟨17, 0x80000500000a0000140000280000500000a0000140000288000500000a0000140000290004500000a00001400012, 0x81⟩ else ⟨17, 0x80080500000a0000140000280000500000a0000140000288000500000a0000140000290404500000a00001400012, 0x81⟩) else (if i < 364 then ⟨17, 0x80200500000a0000140000280000500000a0000140000288000500000a0040140000290004500000a00001400012, 0x81⟩ else (if i < 365 then ⟨17, 0x98000500000a0000140001280004500000a0000140000288000500000a0000140000290004500000a00001400012, 0x81⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000288000508000a0000140000290004500000a00021400012, 0x1⟩))) else (if i < 369 then (if i < 367 then ⟨17, 0x80080500000a0000140000280000500000a0000140000288000508000a0000140000290404500000a00021400012, 0x1⟩ else (if i < 368 then ⟨17, 0x80800500000a0000140000280000500000a0000140000288040508000a0000140000290004500000a00021400012, 0x1⟩ else ⟨17, 0x80800500000a0400140000280000500000a0000140000288040508040a0000140000290004500000a00021400012, 0x5⟩)) else (if i < 370 then ⟨17, 0x81000500000a0000148000280000500000a0000940010288000508000a0000140000290004500000a00021400012, 0x1⟩ else (if i < 371 then ⟨17, 0x81000500000a0000148000280000500000a0000940010288000508000a0000140000290004500000a00021400012, 0x1001⟩ else ⟨17, 0x98000500000a0000140001280004500000a0000140000288000508000a0000140000290004500000a00021400012, 0x1⟩)))))) else (if i < 393 then (if i < 382 then (if i < 377 then (if i < 374 then (if i < 373 then ⟨17, 0x81000500000a2000140000280000500000a0001140010288000508000a0000140000290004500000a00021400012, 0x1⟩ else ⟨17, 0x81000500000a2000140000280000500000a0001140010288000508000a0000140000290004500000a00021400012, 0x2001⟩) else (if i < 375 then ⟨17, 0x8c000500000a0000140000280004500010a0000140000288000508000a0000140000290004500000a00021400012, 0x1001⟩ else (if i < 376 then ⟨17, 0x88000500000a0000140000280004500000a0000140000288000508000a0000140000290004500000a00021400012, 0x1⟩ else ⟨17, 0x88000500000a0000140000280004500000a0000140000288000508000a0000140000290004500000a00021400012, 0x1001⟩))) else (if i < 379 then (if i < 378 then ⟨17, 0x80000500000a0000140000280000500000a0000160000288000d00000a0000140000290004500000a00001400012, 0x1⟩ else ⟨17, 0x81000500000a0000140000280000500000a0000160010288000d00000a0000140000290004500000a00001400012, 0x41⟩) else (if i < 380 then ⟨17, 0x98000500000a0000140001280004500000a0000160000288000d00000a0000140000290004500000a00001400012, 0x41⟩ else (if i < 381 then ⟨17, 0x80000500000a0000140000280000520000a0000140000288002500000a0000140000290004500000a00001400012, 0x1⟩ else ⟨17, 0x84000500000a0000140000280000520010a0000140000288002500000a0000140000290004500000a00001400012, 0x1⟩)))) else (if i < 387 then (if i < 384 then (if i < 383 then ⟨17, 0x80000500000a0000140000288000500000a0000140000288004500000a0000140000290004500000a00001400012, 0x1⟩ else ⟨17, 0x81000500000a0000140000288000500000a0000140010288004500000a0000140000290004500000a00001400012, 0x1⟩) else (if i < 385 then ⟨17, 0x88000500000a0000140000288004500000a0000140000288004500000a0000140000290004500000a00001400012, 0x1⟩ else (if i < 386 then ⟨17, 0x80000500000a0000142000280000500000a0000140000288008500000a0000140000290004500000a00001400012, 0x1⟩ else ⟨17, 0x80800500000a0000140000280000500000a0000140000288040500000a0000140000290004500000a00001400012, 0x1⟩))) else (if i < 390 then (if i < 388 then ⟨17, 0x80800500000a0000140000280000500000a0000140000288040500000a2000140000290004500000a00011400012, 0x1⟩ else (if i < 389 then ⟨17, 0x80800500000a0000140080280000500000a0000140000288040500000a0000140000290004500000a00801400012, 0x1⟩ else ⟨17, 0x80800500000a0000140000280000508000a0000140000288040500000a2002140000290004500000a00011400012, 0x5⟩)) else (if i < 391 then ⟨17, 0x80800500000a0000140800280000500000a0000140000288040500000a2008140000290004500000a00011400012, 0x5⟩ else (if i < 392 then ⟨17, 0x80000500000a0000140000280000500000a0000140000288000500000a0000140000290004500000a00001400012, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000142000280000500000a0000140000290008500000a00001400012, 0x1⟩))))) else (if i < 403 then (if i < 398 then (if i < 395 then (if i < 394 then ⟨17, 0x81000500000a0000140000280000500000a0000142010280000500000a0000140000290008500000a00001400012, 0x1⟩ else ⟨17, 0x80000500000a0000140000290000500000a0000142001280000500000a0000140000290008500000a00001400012, 0x1⟩) else (if i < 396 then ⟨17, 0x80080500000a0000140100280000500000a0000142000280000500000a0000140000290408500200a00001400012, 0x101⟩ else (if i < 397 then ⟨17, 0x80000500000a0000144000280400500000a0000142002280000500000a0000140000290008500100a00001400012, 0x1⟩ else ⟨17, 0x80400500000a0000140000280000500000a0000142000280000500100a0000140000290008500000a00001400012, 0x101⟩))) else (if i < 400 then (if i < 399 then ⟨17, 0x80000500000a0000140000280000502000a0000140000280000500000a0000140000290020500000a00001400012, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000502000a0200140000280000500000a0000140000290020500000a00101400012, 0x1⟩) else (if i < 401 then ⟨17, 0x81000500000a2000140000280000502000a0001140010280000500000a0000140000290020500000a00001400012, 0x401⟩ else (if i < 402 then ⟨17, 0x80000500000a0000140000288000502000a4000140000280004500004a0000140000290020500000a00001400012, 0x101⟩ else ⟨17, 0x81000500000a2000140000280000502000a0201140010280000500000a0000140000290020500000a00101400012, 0x5⟩)))) else (if i < 408 then (if i < 405 then (if i < 404 then ⟨17, 0x80000500000a00001400002c4000502001a0000148000280000500010a0000940000290020500000a00001400012, 0x81⟩ else ⟨17, 0x84000500000a2000140000280000502010a0001140000280000500000a0000140000290020500000a00001400012, 0x1⟩) else (if i < 406 then ⟨17, 0x80000500000a0000140000280800500000a0000140000280000500000a0000140000290040500000a00001400012, 0x1⟩ else (if i < 407 then ⟨17, 0x80800500000a0000140000280800500000a0000140000280040500000a0000140000290040500000a00001400012, 0x1⟩ else ⟨17, 0x81000500000a0000140000280800500000a0000140010280000500000a0000140000290040500000a00001400012, 0x1⟩))) else (if i < 411 then (if i < 409 then ⟨17, 0x81000500000a0000148000280800500000a0000940010280000500000a0000140000290040500000a00001400012, 0x5⟩ else (if i < 410 then ⟨17, 0x88000500000a0000140000280804500000a0000140000280000500000a0000140000290040500000a00001400012, 0x1⟩ else ⟨17, 0x80000500000a0000140200280000500000a0000140000280000500000a0000140000290080500000a00001400012, 0x1⟩)) else (if i < 412 then ⟨17, 0x84000500000a0000140200280000500010a0000140000280000500000a0000140000290080500000a00001400012, 0x1⟩ else (if i < 413 then ⟨17, 0x80000500000a0080140000280000500000a0000140000280000500000a0000140000290100500000a00001400012, 0x1⟩ else ⟨17, 0x80000500000a0080140080280000500000a0000140000280000500000a0000140000290100500000a00801400012, 0x1⟩))))))) else (if i < 455 then (if i < 434 then (if i < 424 then (if i < 419 then (if i < 416 then (if i < 415 then ⟨17, 0x80080500000a0000140000280000500000a0000140000280000500000a0000140000290400500000a00001400012, 0x1⟩ else ⟨17, 0x80080500000a0000140000280000500000a0000140000280000510000a0000140000290400500008a00001400012, 0x1⟩) else (if i < 417 then ⟨17, 0x80080500000a0000140000280000500000a0000140000280000500000a0000140000290400500000a00001400012, 0x5⟩ else (if i < 418 then ⟨17, 0x80080500000a0000140000280000500000a0000140000280000510000a0000140000290400500008a00001400012, 0x21⟩ else ⟨17, 0x80080500000a0000140800280000500000a0000140000280000510000a0008140000290400500008a00001400012, 0x1⟩))) else (if i < 421 then (if i < 420 then ⟨17, 0x80080500000a0000140000280000500000a0400140000280000500000a0000140000290400500040a00001400012, 0x1⟩ else ⟨17, 0x80080500000a0000140000280000508000a0400140000280000500000a2002140000290400500040a00011400012, 0x1⟩) else (if i < 422 then ⟨17, 0x80080500000a0000140000280400500000a0000140000280000500000a0000140000290400500100a00001400012, 0x1⟩ else (if i < 423 then ⟨17, 0x80080500000a0000140100280000500000a0000140000280000500000a0000140000290400500200a00001400012, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000140000290000500000a00001400012, 0x1⟩)))) else (if i < 429 then (if i < 426 then (if i < 425 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000144000290000500000a00001400032, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500800a0000140000280000500000a0000144000290000500000a00201400032, 0x0⟩) else (if i < 427 then ⟨17, 0x80000500000a0000140000280200500000a0000140000280000500000a0000144000290000500000a00401400032, 0x0⟩ else (if i < 428 then ⟨17, 0x80000500000a0000140080280000500000a0000140000280000500000a0000144000290000500000a00801400032, 0x0⟩ else ⟨17, 0x80000500000a0020140000280000500000a0000140000280000500000a0000144000290000500000a01001400032, 0x0⟩))) else (if i < 431 then (if i < 430 then ⟨17, 0x80000500000a0000140000280000500000a0000140000281000500000a0000140000290000500000a00001400112, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000142000281000500000a0000140000290008500000a00001400112, 0x0⟩) else (if i < 432 then ⟨17, 0x80000500000a0000140200280000500000a0000140000281000500000a0000140000290080500000a00001400112, 0x0⟩ else (if i < 433 then ⟨17, 0x80000500000a0000140200280000500000a0000140000281000510000a0000140000290080500008a00001400112, 0x0⟩ else ⟨17, 0x80000500000a0000140200280100500000a0000140000281000510000a0000140000290080500008a00001401112, 0x0⟩))))) else (if i < 444 then (if i < 439 then (if i < 436 then (if i < 435 then ⟨17, 0x80000500000a0000140200280100500000a0000140000281000510000a0000140000290080500008a00001401112, 0x800⟩ else ⟨17, 0x80080500000a0000140000280000500000a0000140000281000500000a0000140000290400500000a00001400112, 0x0⟩) else (if i < 437 then ⟨17, 0x80000500000a0080140000280000500000a0000140000281000500000a0000140000290100500000a00001400112, 0x0⟩ else (if i < 438 then ⟨17, 0x80000500000a0080140000280000500000a0000140000281000510000a0000140000290100500008a00001400112, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140400280000500000a0000140000290000500000a00001400212, 0x0⟩))) else (if i < 441 then (if i < 440 then ⟨17, 0x80000500000a0000140000280000502000a0000140400280000500000a0000140000290020500000a00001400212, 0x0⟩ else ⟨17, 0x80000500000a0080140000280000500000a0000140400280000500000a0000140000290100500000a00001400212, 0x0⟩) else (if i < 442 then ⟨17, 0x80000500000a0080140080280000500000a0000140400280000500000a0000140000290100500000a00801400212, 0x100⟩ else (if i < 443 then ⟨17, 0x80000500000a1080140080280000500000a0000140404280000500000a0000140000290100500000a00801400212, 0x0⟩ else ⟨17, 0x80080500000a0000140000280000500000a0000140400280000500000a0000140000290400500000a00001400212, 0x0⟩)))) else (if i < 449 then (if i < 446 then (if i < 445 then ⟨17, 0x80000500000a0000140000280000500400a0000140000280000500000a0000140000290000500000a00001400812, 0x0⟩ else ⟨17, 0x80000500000a0000140000280800500400a0000140000280000500000a0000140000290040500000a00001400812, 0x0⟩) else (if i < 447 then ⟨17, 0x80000500000a0000140000280c00500400a0000140000280000500000a0000140000290040500100a00001400812, 0x2⟩ else (if i < 448 then ⟨17, 0x80000500000a0000140000280800500400a0000140000280000500000a0000140000290040500000a00001400812, 0x4⟩ else ⟨17, 0x80000500000a0000140200280000500400a0000140000280000500000a0000140000290080500000a00001400812, 0x0⟩))) else (if i < 452 then (if i < 450 then ⟨17, 0x80000500000a0000140200280000500400a0400140000280000500000a0000140000290080500040a00001400812, 0x0⟩ else (if i < 451 then ⟨17, 0x80080500000a0000140000280000500400a0000140000280000500000a0000140000290400500000a00001400812, 0x0⟩ else ⟨17, 0x80000500000a0000140000280100500000a0000140000280000500000a0000140000290000500000a00001401012, 0x0⟩)) else (if i < 453 then ⟨17, 0x80000500000a0000140200280100500000a0000140000280000500000a0000140000290080500000a00001401012, 0x0⟩ else (if i < 454 then ⟨17, 0x80000500000a0080140000280100500000a0000140000280000500000a0000140000290100500000a00001401012, 0x0⟩ else ⟨17, 0x81000500000a0000140200280100500000a0000140010280000500000a0000140000290080500000a00001401012, 0x4⟩)))))) else (if i < 476 then (if i < 465 then (if i < 460 then (if i < 457 then (if i < 456 then ⟨17, 0x80000500000a0000140040280000500000a0000140000280000500000a0000140000290000500000a00001402012, 0x0⟩ else ⟨17, 0x80000500000a0080140040280000500000a0000140000280000500000a0000140000290100500000a00001402012, 0x0⟩) else (if i < 458 then ⟨17, 0x80000500000a0080140040280000500000a0000140000280000500000a0000140000290100500000a00001402012, 0x4⟩ else (if i < 459 then ⟨17, 0x84000500000a00801400c0280000500010a0000140000280000500000a0000140000290100500000a00801402012, 0x4⟩ else ⟨17, 0x80000500000a0010140000280000500000a0000140000280000500000a0000140000290000500000a00001404012, 0x0⟩))) else (if i < 462 then (if i < 461 then ⟨17, 0x80080500000a0010140000280000500000a0000140000280000500000a0000140000290400500000a00001404012, 0x0⟩ else ⟨17, 0x80010500000a0000140000280000500000a0000140000280000500000a0000140000290000500000a00001410012, 0x0⟩) else (if i < 463 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000140000290000500000a00001400012, 0x0⟩ else (if i < 464 then ⟨17, 0x80040500000a0000140000280000500000a0000140000280000500000a0000144000280000501000a00001400022, 0x1⟩ else ⟨17, 0x80040500000a0020140000280000500000a0000140000280000500000a0000144000280000501000a01001400022, 0x1⟩)))) else (if i < 470 then (if i < 467 then (if i < 466 then ⟨17, 0x80100500000a0000140000280000500000a0000140000280000500000a0000144100280000500000a00001400022, 0x1⟩ else ⟨17, 0x80400500000a0000140000280000500000a0000140000280000500100a0000144000280000500000a00001400022, 0x1⟩) else (if i < 468 then ⟨17, 0x80400500000a0000142000280000500000a0000140000280008500100a0000144000280000500000a00001400022, 0x1⟩ else (if i < 469 then ⟨17, 0x80c00500000a0000140000280000500000a0000140000280040500100a0000144000280000500000a00001400022, 0x1⟩ else ⟨17, 0x80c00500000a0000140000280000500000a0000140000280040500100b0000144000680000500000a00001400022, 0x1⟩))) else (if i < 473 then (if i < 471 then ⟨17, 0x88400500000a0000140000288004500000a0000140000280004500100a0000144000280000500000a00001400022, 0x1⟩ else (if i < 472 then ⟨17, 0x88400500000a0000140000288004500000a0000140000280004500100b0000144000680000500000a00001400022, 0x1⟩ else ⟨17, 0x80400500000a0000142000280000500000a0000140000280008500100a0000144000280000500000a00001400022, 0x1001⟩)) else (if i < 474 then ⟨17, 0x80c00500000a0000144000280000500000a0000140002280040500100b0000144000680000500000a00001400022, 0x9⟩ else (if i < 475 then ⟨17, 0x80800500000a0000140000280000500000a0000140000280040500000a0000144000280000500000a00001400022, 0x1⟩ else ⟨17, 0x80800500000a0000144000280000500000a0000140002280040500000a0000144000280000500000a00001400022, 0x11⟩))))) else (if i < 486 then (if i < 481 then (if i < 478 then (if i < 477 then ⟨17, 0x80800500000a0000144000280000500000a0000140002280040500000b0000144000680000500000a00001400022, 0x9⟩ else ⟨17, 0x80800500000a0000140000280000500000a0000140000280040500000b0000144000680000500000a00001400022, 0x1⟩) else (if i < 479 then ⟨17, 0x80800500000a0000140000280000500000a1000140000280040500000a0000144004280000500000a00001400022, 0x1⟩ else (if i < 480 then ⟨17, 0x81000500000a0000140000280000500000a0000140010280000500000a0000144000280000500000a00001400022, 0x1⟩ else ⟨17, 0x84000500000a0000140000280000500010a0000140000280000500000a0000144000280000500000a00001400022, 0x1⟩))) else (if i < 483 then (if i < 482 then ⟨17, 0x8c000500000a0000140000280004500010a0000140000280000500000a0000144000280000500000a00001400022, 0x1⟩ else ⟨17, 0x88000500000a0000140000280004500000a0000140000280000500000a0000144000280000500000a00001400022, 0x1⟩) else (if i < 484 then ⟨17, 0x88000500000a0000140000280004500000a0000144000280000500000a0000144002280000500000a00001400022, 0x1⟩ else (if i < 485 then ⟨17, 0x88000500000a0000140000280004500000a1000140000280000500000a0000144004280000500000a00001400022, 0x1⟩ else ⟨17, 0x88000500000a0000140000280004500000a0000140000290000500000a0000144001280000500000a00001400022, 0x1⟩)))) else (if i < 491 then (if i < 488 then (if i < 487 then ⟨17, 0x88000500000a4000140000280004500804a0000144000284000500000a0000144002280000500010a00201400022, 0x1⟩ else ⟨17, 0x90000500000a0000140001280000500000a0000140000280000500000a0000144000280000500000a00001400022, 0x1⟩) else (if i < 489 then ⟨17, 0xc0000500001a0000140000280000500000a0000140000280000500000a0000144000280000500000a00001400022, 0x1⟩ else (if i < 490 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000144000280000500000a00001400022, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a1000144000280000500000a00001400062, 0x0⟩))) else (if i < 494 then (if i < 492 then ⟨17, 0x80000500000a0000140080280000500000a0000140000280000500000a1000144000280000500000a00801400062, 0x0⟩ else (if i < 493 then ⟨17, 0x80000500000a0000140000280000500000a0000140800280000500000a1000144000280000500000a00081400062, 0x0⟩ else ⟨17, 0x80000500000a0000140000280200500000a0000140000280000500000a1000144000280000500000a00401400062, 0x0⟩)) else (if i < 495 then ⟨17, 0x80000500000a0100140000280000500000a0000140800280000500000a1000144040280000500000a00081400062, 0x0⟩ else (if i < 496 then ⟨17, 0x80000500000a0000140000280000500000a0000140000281000500000a0000144000280000500000a00001400122, 0x0⟩ else ⟨17, 0x80000500000a0000140400288000500000a0000140000281004500000a0000144020280000500000a00001400122, 0x8⟩)))))))) else (if i < 580 then (if i < 538 then (if i < 517 then (if i < 507 then (if i < 502 then (if i < 499 then (if i < 498 then ⟨17, 0x80000500000a0000140400288000500000a0000142000281004500000a0000144020280008500000a00001400122, 0x4⟩ else ⟨17, 0x80000500000a0000140400280000500000a0000140000281000500000a0000144020280000500000a00001400122, 0x0⟩) else (if i < 500 then ⟨17, 0x80000500000a0000140000280000500000a0000140400280000500000a0000144000280000500000a00001400222, 0x0⟩ else (if i < 501 then ⟨17, 0x80000500000a0000140000280000500000a1000140400280000500000a0000144004280000500000a00001400222, 0x0⟩ else ⟨17, 0x80000500000a0000140000281000500000a0000140400280000500000a0000144010280000500000a00001400222, 0x0⟩))) else (if i < 504 then (if i < 503 then ⟨17, 0x80000500000a0000144000281000500000a0000140402280000500000a0000144010280000500000a00001400222, 0x8⟩ else ⟨17, 0x80000500000a1000140000280000500000a1000140404280000500000a0000144004280000500000a00001400222, 0x8⟩) else (if i < 505 then ⟨17, 0x80000500000a0000140000280000500000a0100140000280000500000a0000144000280000500000a00001400422, 0x0⟩ else (if i < 506 then ⟨17, 0x80000500000a0000140400280000500000a0100140000280000500000a0000144020280000500000a00001400422, 0x0⟩ else ⟨17, 0x80000500000a0000140400280200500000a0100140000280000500000a0000144020280000500000a00401400422, 0x200⟩)))) else (if i < 512 then (if i < 509 then (if i < 508 then ⟨17, 0x80000500000a0000140400280000500000a0100142000280000500000a0000144020280008500000a00001400422, 0x0⟩ else ⟨17, 0x80100500000a0000140000280000500000a0100140000280000500000a0000144100280000500000a00001400422, 0x0⟩) else (if i < 510 then ⟨17, 0x80000500000a0000140000280100500000a0000140000280000500000a0000144000280000500000a00001401022, 0x0⟩ else (if i < 511 then ⟨17, 0x80000500000a0000140400280100500000a0000140000280000500000a0000144020280000500000a00001401022, 0x0⟩ else ⟨17, 0x80000500000a0000140040280000500000a0000140000280000500000a0000144000280000500000a00001402022, 0x0⟩))) else (if i < 514 then (if i < 513 then ⟨17, 0x80000500000a0100140040280000500000a0000140000280000500000a0000144040280000500000a00001402022, 0x0⟩ else ⟨17, 0x80100500000a0000140040280000500000a0000140000280000500000a0000144100280000500000a00001402022, 0x0⟩) else (if i < 515 then ⟨17, 0x80000500000a0010140000280000500000a0000140000280000500000a0000144000280000500000a00001404022, 0x0⟩ else (if i < 516 then ⟨17, 0x80010500000a0000140000280000500000a0000140000280000500000a0000144000280000500000a00001410022, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000144000280000500000a00001400022, 0x0⟩))))) else (if i < 527 then (if i < 522 then (if i < 519 then (if i < 518 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a1000140000280000500000a00001400042, 0x21⟩ else ⟨17, 0x80040500000a0000140000280000500000a0000140000280000500000a1000140000280000501000a00001400042, 0x21⟩) else (if i < 520 then ⟨17, 0x80040500000a0000140200280000500000a0000140000280000500000a1000140000280080501000a00001400042, 0x21⟩ else (if i < 521 then ⟨17, 0x80040500000a0080140000280000500000a0000140000280000500000a1000140000280100501000a00001400042, 0x21⟩ else ⟨17, 0x80800500000a1000140000280000500000a0000140004280040500000a1000140000280000500000a00001400042, 0x21⟩))) else (if i < 524 then (if i < 523 then ⟨17, 0x81800500000a0000140000280000500000a0000140010280040500000a1000140000280000500000a00001400042, 0x21⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a1000160000280000d00000a00001400042, 0x1⟩) else (if i < 525 then ⟨17, 0x80000500000a0000140000280000500000a0000148000280000500000a1000940000280000500000a00001400042, 0x1⟩ else (if i < 526 then ⟨17, 0x80000500000a0000144000280000500000a0000148002280000500000a1000940000280000500000a00001400042, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a2000140000280000500000a1001140000280000500000a00001400042, 0x1⟩)))) else (if i < 532 then (if i < 529 then (if i < 528 then ⟨17, 0x80000500000a0000148000280000500000a2000940000280000500000a1001140000280000500000a00001400042, 0x1⟩ else ⟨17, 0x80000500000a2000140000280000500000a2001140000280000500000a1001140000280000500000a00001400042, 0x1⟩) else (if i < 530 then ⟨17, 0x80000500000a0000140000280000508000a0000140000280000500000a1002140000280000500000a00001400042, 0x1⟩ else (if i < 531 then ⟨17, 0x84000500000a0000140000280000508010a0000140000280000500000a1002140000280000500000a00001400042, 0x1⟩ else ⟨17, 0x80040500000a0000140000280000508000a0200140000280000500000a1002140000280000501000a00101400042, 0x1⟩))) else (if i < 535 then (if i < 533 then ⟨17, 0x80080500000a0000140000280000508000a0200140000280000500000a1002140000280400500000a00101400042, 0x1⟩ else (if i < 534 then ⟨17, 0x80200500000a0000140000280000508000a0200140000280000500000a1042140000280000500000a00101400042, 0x1⟩ else ⟨17, 0x80000500000a0000140800280000500000a0000140000280000500000a1008140000280000500000a00001400042, 0x1⟩)) else (if i < 536 then ⟨17, 0x84000500000a0000140800280000500010a0000140000280000500000a1008140000280000500000a00001400042, 0x1⟩ else (if i < 537 then ⟨17, 0x80000500000a0200140000280000500000a0000140000280000500000a1010140000280000500000a00001400042, 0x1⟩ else ⟨17, 0x80200500000a0000140000280000500000a0000140000280000500000a1040140000280000500000a00001400042, 0x1⟩)))))) else (if i < 559 then (if i < 548 then (if i < 543 then (if i < 540 then (if i < 539 then ⟨17, 0x80200500000a0000140000280000500000a0200140000280000500000a1040140000280000500000a00101400042, 0x1⟩ else ⟨17, 0x80200500000a0000140000280400500000a0200140000288000500000a1040140000280004500100a00101400042, 0x1⟩) else (if i < 541 then ⟨17, 0x80200500080a0000140000280000500000a0000140000280000500000a1040140000280000500000a02001400042, 0x1⟩ else (if i < 542 then ⟨17, 0x80200500080a0000140200280000500000a0000140000280000500000a1040140000280080500000a02001400042, 0x5⟩ else ⟨17, 0x80200500080a0000140000280400500000a0000140000280000500000a1040140000280000500100a02001400042, 0x81⟩))) else (if i < 545 then (if i < 544 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a1000140000280000500000a00001400042, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140400280000500000a1000140000280000500000a00001400242, 0x0⟩) else (if i < 546 then ⟨17, 0x80000500000a0000140000280000508000a0000140400280000500000a1002140000280000500000a00001400242, 0x0⟩ else (if i < 547 then ⟨17, 0x80000500000a0200140000280000500000a0000140400280000500000a1010140000280000500000a00001400242, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0100140000280000500000a1000140000280000500000a00001400442, 0x0⟩)))) else (if i < 553 then (if i < 550 then (if i < 549 then ⟨17, 0x80000500000a0000140800280000500000a0100140000280000500000a1008140000280000500000a00001400442, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500400a0000140000280000500000a1000140000280000500000a00001400842, 0x0⟩) else (if i < 551 then ⟨17, 0x80000500000a0000140800280000500400a0000140000280000500000a1008140000280000500000a00001400842, 0x0⟩ else (if i < 552 then ⟨17, 0x80000500000a0200140000280000500400a0000140000280000500000a1010140000280000500000a00001400842, 0x0⟩ else ⟨17, 0x80080500000a0000140800280000500400a1000140000280000500000a1008140004280400500000a00001400842, 0x1000⟩))) else (if i < 556 then (if i < 554 then ⟨17, 0x80000500000a0000140040280000500000a0000140000280000500000a1000140000280000500000a00001402042, 0x0⟩ else (if i < 555 then ⟨17, 0x80200500000a0000140040280000500000a0000140000280000500000a1040140000280000500000a00001402042, 0x0⟩ else ⟨17, 0x80200500000a0000140040280000500000a0000140000288000500000a1040140000280004500000a00001402042, 0x0⟩)) else (if i < 557 then ⟨17, 0x80000500000a0010140000280000500000a0000140000280000500000a1000140000280000500000a00001404042, 0x0⟩ else (if i < 558 then ⟨17, 0x80200500000a0010140000280000500000a0000140000280000500000a1040140000280000500000a00001404042, 0x2⟩ else ⟨17, 0x80200500000a0010140000280000500000a0000140000288000500000a1040140000280004500000a00001404042, 0x2⟩))))) else (if i < 569 then (if i < 564 then (if i < 561 then (if i < 560 then ⟨17, 0x80010500000a0000140000280000500000a0000140000280000500000a1000140000280000500000a00001410042, 0x0⟩ else ⟨17, 0x80010500000a0000140000281000500000a0000140000280000500000a1000140010280000500000a00001410042, 0x4⟩) else (if i < 562 then ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a1000140000280000500000a00001400042, 0x0⟩ else (if i < 563 then ⟨17, 0x80000500000a0000140000280000500000a0000140000281000500000a0000140000280000500000a00001400102, 0x81⟩ else ⟨17, 0x80040500000a0000140000280000500000a0000140000281000500000a0000140000280000501000a00001400102, 0x81⟩))) else (if i < 566 then (if i < 565 then ⟨17, 0x80080500000a0000140000280000500000a0000140000281000500000a0000140000280400500000a00001400102, 0x81⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000281000510000a0000140000280000500008a00001400102, 0x1⟩) else (if i < 567 then ⟨17, 0x80000500000a0000140000280000500000a0000140000281000520000a0000140000280002500000a00001400102, 0x1⟩ else (if i < 568 then ⟨17, 0x80000500000a0000140000280000500000a0000160000281000d00000a0000140000280000500000a00001400102, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000510000a0000160000281000d00008a0000140000280000500000a00001400102, 0x1⟩)))) else (if i < 574 then (if i < 571 then (if i < 570 then ⟨17, 0x80000500000a0000140000284000500000a0000160000281000d00010a0000140000280000500000a00001400102, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000520000a0000140000281002500000a0000140000280000500000a00001400102, 0x1⟩) else (if i < 572 then ⟨17, 0x80000500000a0000140000280000520000a2000140000281002500000a0001140000280000500000a00001400102, 0x1⟩ else (if i < 573 then ⟨17, 0x80000500000a0000140000280000520000a0000140000281002500000a0000140000280000500000a00001400102, 0x401⟩ else ⟨17, 0x80000500000a0000140400280000520000a2000140000281002500000a0001140020280000500000a00001400102, 0x1⟩))) else (if i < 577 then (if i < 575 then ⟨17, 0x80000500000a00001400002c0000520001a0000140000281002500000a0000140000280000500000a00001400102, 0x201⟩ else (if i < 576 then ⟨17, 0x80040500000a00001400002c0000520001a0000140000281002500000a0000140000280000501000a00001400102, 0x201⟩ else ⟨17, 0x80080500000a00001400002c0000520001a0000140000281002500000a0000140000280400500000a00001400102, 0x201⟩)) else (if i < 578 then ⟨17, 0x80000500000a0000140000288000500000a0000140000281004500000a0000140000280000500000a00001400102, 0x1⟩ else (if i < 579 then ⟨17, 0x80040500000a0000160000288000d00000a0000140000281004500000a0000140000280000501000a00001400102, 0x401⟩ else ⟨17, 0x80000500000a0000142000280000500000a0000140000281008500000a0000140000280000500000a00001400102, 0x1⟩))))))) else (if i < 621 then (if i < 600 then (if i < 590 then (if i < 585 then (if i < 582 then (if i < 581 then ⟨17, 0x80000500000a0000142000281000500000a0000140000281008500000a0000140010280000500000a00001400102, 0x1⟩ else ⟨17, 0x80040500000a0000142000280000500000a0000140000281008500000a0000140000280000501000a00001400102, 0x1001⟩) else (if i < 583 then ⟨17, 0x80800500000a0000140000280000500000a0000140000281040500000a0000140000280000500000a00001400102, 0x1⟩ else (if i < 584 then ⟨17, 0x80000500000a0000140000280000500000a0000140000281000500000a0000140000280000500000a00001400102, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140400281000500000a0000140000280000500000a00001400302, 0x0⟩))) else (if i < 587 then (if i < 586 then ⟨17, 0x80000500000a0000140000280200500000a0000140400281000500000a0000140000280000500000a00401400302, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500400a0000140000281000500000a0000140000280000500000a00001400902, 0x0⟩) else (if i < 588 then ⟨17, 0x80000500000a00001400002c0000500401a0000140000281000500000a0000140000280000500000a00001400902, 0x0⟩ else (if i < 589 then ⟨17, 0x80000500000a00001400002c0000500401a0000140000281000500000a0000140000280000500000a00001400902, 0x200⟩ else ⟨17, 0x80000500000a0000140000280000500400a0000140000281000500000a0000140000280000500000a00001400902, 0x400⟩)))) else (if i < 595 then (if i < 592 then (if i < 591 then ⟨17, 0x80000500000a0000140000280100500000a0000140000281000500000a0000140000280000500000a00001401102, 0x0⟩ else ⟨17, 0x80000500000a0000140040280000500000a0000140000281000500000a0000140000280000500000a00001402102, 0x0⟩) else (if i < 593 then ⟨17, 0x80010500000a0000140000280000500000a0000140000281000500000a0000140000280000500000a00001410102, 0x0⟩ else (if i < 594 then ⟨17, 0x80000500000a0000140000280000500000a0000140000281000500000a0000140000280000500000a00001400102, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140400280000500000a0000140000280000500000a00001400202, 0x101⟩))) else (if i < 597 then (if i < 596 then ⟨17, 0x80040500000a0000140000280000500000a0000140400280000500000a0000140000280000501000a00001400202, 0x101⟩ else ⟨17, 0x80080500000a0000140000280000500000a0000140400280000500000a0000140000280400500000a00001400202, 0x101⟩) else (if i < 598 then ⟨17, 0x80000500000a0000140000280000500000a0000140400284000500000a0000140000280000500010a00001400202, 0x1⟩ else (if i < 599 then ⟨17, 0x80000500000a0000140000280000500000a0000140400288000500000a0000140000280004500000a00001400202, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140400290000500000a0000140001280000500000a00001400202, 0x1⟩))))) else (if i < 610 then (if i < 605 then (if i < 602 then (if i < 601 then ⟨17, 0x80000500000a0000140000280000500000a00001404002c0000500001a0000140000280000500000a00001400202, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000b0000140400680000500000a0000140000280000500000a00001400202, 0x1⟩) else (if i < 603 then ⟨17, 0x80000500000a0000140000288000500000b0000140400680004500000a0000140000280000500000a00001400202, 0x1⟩ else (if i < 604 then ⟨17, 0x80000500000a0000140000288000500000b0000140400680004500000a0000140000280000500000a00001400202, 0x801⟩ else ⟨17, 0x80000500000a0000140000288000508000b0000140400680004500000a0002140000280000500000a00001400202, 0x11⟩))) else (if i < 607 then (if i < 606 then ⟨17, 0x80000500000a0100140000288000508000b0000140400680004500000a0002140040280000500000a00001400202, 0x1⟩ else ⟨17, 0x80000500000a0000142000280000500000b0000140400680008500000a0000140000280000500000a00001400202, 0x1001⟩) else (if i < 608 then ⟨17, 0x80000500000a0000140000290000500000a0000140401280000500000a0000140000280000500000a00001400202, 0x1⟩ else (if i < 609 then ⟨17, 0x80000500000a0000140000290000510000a0000140401280000500008a0000140000280000500000a00001400202, 0x1⟩ else ⟨17, 0x80000500000a0200140080290000510000a0000140401280000500008a0010140000280000500000a00801400202, 0x1⟩)))) else (if i < 615 then (if i < 612 then (if i < 611 then ⟨17, 0x80000500000a0000140000290000510000a0000140401280000580008a0000340000280000500000a00001400202, 0x1⟩ else ⟨17, 0x80000500000a0000144000280000500000a0000140402280000500000a0000140000280000500000a00001400202, 0x1⟩) else (if i < 613 then ⟨17, 0x80040500000a0000144000280000500000a0000140402280000500000a0000140000280000501000a00001400202, 0x1⟩ else (if i < 614 then ⟨17, 0x80000500000a1000140000280000500000a0000140404280000500000a0000140000280000500000a00001400202, 0x1⟩ else ⟨17, 0x80000500000a1000140400280000500000a0000140404280000500000a0000140020280000500000a00001400202, 0x1⟩))) else (if i < 618 then (if i < 616 then ⟨17, 0x80000500000a1000140800280000500000a0000140404280000500000a0008140000280000500000a00001400202, 0x1⟩ else (if i < 617 then ⟨17, 0x81000500000a0000140000280000500000a0000140410280000500000a0000140000280000500000a00001400202, 0x1⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140400280000500000a0000140000280000500000a00001400202, 0x1⟩)) else (if i < 619 then ⟨17, 0x80000500000a0000140000280000500000a0100140400280000500000a0000140000280000500000a00001400602, 0x0⟩ else (if i < 620 then ⟨17, 0x80000500000a0000140000280200500000a0100140400280000500000a0000140000280000500000a00401400602, 0x0⟩ else ⟨17, 0x80000500000a0000140000280200502000a0100140400280000500000a0000140000280020500000a00401400602, 0x0⟩)))))) else (if i < 642 then (if i < 631 then (if i < 626 then (if i < 623 then (if i < 622 then ⟨17, 0x80000500000a0000140000280100500000a0000140400280000500000a0000140000280000500000a00001401202, 0x0⟩ else ⟨17, 0x80000500000a0000160000280100d00000a0000140400280000500000a0000140000280000500000a00001401202, 0x0⟩) else (if i < 624 then ⟨17, 0x80000500000a0000140000280100500000a0000140400280000500000a0000140000280000500000a00001401202, 0x800⟩ else (if i < 625 then ⟨17, 0x80200500000a0000160000280100d00000a0000140400280000500000a0040140000280000500000a00001401202, 0x4400⟩ else ⟨17, 0x80000500000a0000160000280100d00000a0000140400280000500000a0000140000280000500000a00001401202, 0x400⟩))) else (if i < 628 then (if i < 627 then ⟨17, 0x80000500000a0000140040280000500000a0000140400280000500000a0000140000280000500000a00001402202, 0x0⟩ else ⟨17, 0x80000500000a0010140000280000500000a0000140400280000500000a0000140000280000500000a00001404202, 0x0⟩) else (if i < 629 then ⟨17, 0x80000500000a0010140000280000500000a0000140400280000500000a0000140000280000500000a00001404202, 0x2000⟩ else (if i < 630 then ⟨17, 0x80010500000a0000140000280000500000a0000140400280000500000a0000140000280000500000a00001410202, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140400280000500000a0000140000280000500000a00001400202, 0x0⟩)))) else (if i < 636 then (if i < 633 then (if i < 632 then ⟨17, 0x80000500000a0000140000280000500000a0100140000280000500000a0000140000280000500000a00001400402, 0x1⟩ else ⟨17, 0x80000500000a2000140000280000500000a0101140000280000500000a0000140000280000500000a00001400402, 0x1⟩) else (if i < 634 then ⟨17, 0x80080500000a0000140000280000500000a0100140000280000500000a0000140000280400500000a00001400402, 0x201⟩ else (if i < 635 then ⟨17, 0x80000500000a0000140000280000580000a0100340000280000500000a0000140000280000500000a00001400402, 0x1⟩ else ⟨17, 0x80000500000a0000148000280000500000a0100940000280000500000a0000140000280000500000a00001400402, 0x1001⟩))) else (if i < 639 then (if i < 637 then ⟨17, 0x80000500000a0000144000280000580000a0100340002280000500000a0000140000280000500000a00001400402, 0x1001⟩ else (if i < 638 then ⟨17, 0x80000500000a1000140000280000580000a0100340004280000500000a0000140000280000500000a00001400402, 0x1⟩ else ⟨17, 0x80000500000a0000148000288000500000a0100940000280004500000a0000140000280000500000a00001400402, 0x1⟩)) else (if i < 640 then ⟨17, 0x80000500000a0000148000288000500000a01009400002c0004500001a0000140000280000500000a00001400402, 0x1⟩ else (if i < 641 then ⟨17, 0x80000500000a0000140000280000500400a0100140000280000500000a0000140000280000500000a00001400c02, 0x0⟩ else ⟨17, 0x80000500000a0000140080280000500400a0100140000280000500000a0000140000280000500000a00801400c02, 0x0⟩))))) else (if i < 652 then (if i < 647 then (if i < 644 then (if i < 643 then ⟨17, 0x80000500000a0000140080280000500400a0100140000280000500000a0000140000280000500000a00801400c02, 0x1000⟩ else ⟨17, 0x80000500000a0000140080280800500400a0100140000280000500000a0000140000280040500000a00801400c02, 0x0⟩) else (if i < 645 then ⟨17, 0x80000500000a0020140000280000500400a0100140000280000500000a0000140000280000500000a01001400c02, 0x0⟩ else (if i < 646 then ⟨17, 0x80000500000a0000140040280000500000a0100140000280000500000a0000140000280000500000a00001402402, 0x0⟩ else ⟨17, 0x80000500000a0000140040280000500000a0100140000280000500000a0000140000280000500000a00001402402, 0x1000⟩))) else (if i < 649 then (if i < 648 then ⟨17, 0x80000500000a0010140000280000500000a0100140000280000500000a0000140000280000500000a00001404402, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0100140000280000500000a0000140000280000500000a00001400402, 0x0⟩) else (if i < 650 then ⟨17, 0x80000500000a0000140000280000500400a0000140000280000500000a0000140000280000500000a00001400802, 0x0⟩ else (if i < 651 then ⟨17, 0x80000500000a0000140000280100500400a0000140000280000500000a0000140000280000500000a00001401802, 0x0⟩ else ⟨17, 0x80000500000a0020140000280100500400a0000140000280000500000a0000140000280000500000a01001401802, 0x2000⟩)))) else (if i < 657 then (if i < 654 then (if i < 653 then ⟨17, 0x80000500000a0010140000280000500400a0000140000280000500000a0000140000280000500000a00001404802, 0x0⟩ else ⟨17, 0x80000500000a0010140000280000500400a0000140000280000500000a0000140000280000500000a00001404802, 0x2000⟩) else (if i < 655 then ⟨17, 0x80000500000a4000144000280000500404a0000140002280000500000a0000140000280000500000a00001400802, 0x1⟩ else (if i < 656 then ⟨17, 0x80000500000a20001400002c0000500401a0001140000280000500000a0000140000280000500000a00001400802, 0x2001⟩ else ⟨17, 0x80000500000a4000140000280000500404a0000140000280000500000a0000140000280000500000a00001400802, 0x2001⟩))) else (if i < 660 then (if i < 658 then ⟨17, 0x80000500000a0000140000280100500000a0000140000280000500000a0000140000280000500000a00001401002, 0x0⟩ else (if i < 659 then ⟨17, 0x80000500000a0000160000280100d00000a0000140000280000500000a0000140000280000500000a00001401002, 0x1⟩ else ⟨17, 0x80000500000a0000140040280000500000a0000140000280000500000a0000140000280000500000a00001402002, 0x0⟩)) else (if i < 661 then ⟨17, 0x80000500000a0010140000280000500000a0000140000280000500000a0000140000280000500000a00001404002, 0x0⟩ else (if i < 662 then ⟨17, 0x80010500000a0000140000280000500000a0000140000280000500000a0000140000280000500000a00001410002, 0x0⟩ else ⟨17, 0x80000500000a0000140000280000500000a0000140000280000500000a0000140000280000500000a00001400002, 0x0⟩))))))))))

private def task17 (i : Nat) : Task :=
  (if i < 93 then (if i < 46 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then Task.block 0 57 [] [(3, 1), (4, 2), (5, 3), (6, 4), (7, 5), (8, 6), (9, 7), (10, 8), (11, 9), (12, 10), (13, 11), (14, 12)] else Task.block 13 744 [] [(3, 13), (4, 14), (5, 15), (6, 16), (7, 17), (8, 18), (9, 19), (10, 20), (11, 21), (12, 22), (13, 23), (14, 24), (15, 25), (16, 26)]) else (if i < 3 then Task.block 27 1711 [] [(4, 27), (5, 28), (7, 29), (8, 30), (9, 31), (10, 32), (11, 33)] else (if i < 4 then Task.block 34 2428 [(3, 13), (4, 27)] [(7, 34), (9, 35), (11, 36), (12, 37), (13, 38), (14, 39), (15, 40), (16, 41)] else Task.block 42 3053 [(7, 34)] [(14, 42), (16, 43)]))) else (if i < 8 then (if i < 6 then Task.block 44 3230 [(4, 27), (5, 28), (7, 34), (9, 35), (13, 38), (14, 42)] [(5, 45), (14, 46), (16, 44), (17, 47)] else (if i < 7 then Task.block 48 3391 [(4, 27), (5, 45), (7, 34), (8, 30), (12, 37), (14, 46), (16, 44), (17, 47)] [(8, 49)] else Task.combine 50 42 [0, 13, 27, 34, 42, 44, 48])) else (if i < 9 then Task.block 51 3726 [] [(5, 52), (7, 53), (9, 54), (12, 55), (13, 56), (14, 57), (16, 58), (17, 59), (18, 60), (19, 61), (20, 62), (21, 63)] else (if i < 10 then Task.block 64 4530 [] [(5, 65), (12, 66), (13, 67), (14, 68), (16, 69), (17, 70), (18, 71), (19, 72), (20, 73), (21, 74), (22, 75), (23, 76)] else Task.block 77 5583 [] [(17, 77), (18, 78), (19, 79), (20, 80), (21, 81), (22, 82), (23, 83)])))) else (if i < 17 then (if i < 14 then (if i < 12 then Task.block 84 6161 [(17, 77)] [(18, 84), (21, 85), (23, 86), (24, 87), (25, 88), (26, 89), (27, 90), (28, 91), (29, 92)] else (if i < 13 then Task.block 93 7098 [(18, 84)] [(29, 93), (30, 94), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99)] else Task.block 100 7503 [(17, 77), (18, 84), (21, 85), (24, 87), (25, 88), (29, 93), (30, 94)] [(34, 100), (35, 101)])) else (if i < 15 then Task.block 102 7929 [(17, 77), (18, 84), (20, 80), (26, 89), (29, 93), (31, 95), (34, 100)] [(17, 103), (20, 104), (21, 105), (24, 106)] else (if i < 16 then Task.combine 107 3712 [51, 64, 77, 84, 93, 100, 102] else Task.block 108 8433 [(9, 54)] [(9, 109), (25, 110), (26, 111), (29, 112), (30, 113), (31, 114), (34, 115), (36, 116), (37, 117), (38, 118)]))) else (if i < 20 then (if i < 18 then Task.block 119 8969 [(12, 66), (15, 40)] [(9, 119), (12, 120), (29, 121), (30, 122), (38, 123), (39, 124)] else (if i < 19 then Task.block 125 9573 [(33, 97)] [(12, 125), (29, 126), (30, 127), (38, 128), (39, 129)] else Task.block 130 9802 [] [(29, 130), (30, 131), (33, 132), (38, 133), (39, 134), (40, 135), (41, 136), (42, 137)])) else (if i < 21 then Task.block 138 10355 [] [(38, 138), (41, 139), (42, 140), (43, 141), (44, 142)] else (if i < 22 then Task.block 143 10616 [(27, 90), (38, 138)] [(27, 144), (38, 145), (41, 143), (44, 146), (45, 147), (46, 148), (47, 149)] else Task.block 150 11025 [(15, 40), (41, 143)] [(27, 151), (47, 152), (48, 153)]))))) else (if i < 34 then (if i < 28 then (if i < 25 then (if i < 24 then Task.combine 154 8420 [108, 119, 125, 130, 138, 143, 150] else Task.block 155 11376 [(4, 107), (7, 53), (25, 110), (31, 114), (34, 115), (36, 116)] [(7, 156), (25, 157), (34, 158), (36, 159), (48, 160), (49, 161), (50, 162), (51, 163), (52, 164), (53, 165), (54, 166), (55, 167)]) else (if i < 26 then Task.block 168 12056 [(3, 13), (23, 86)] [(7, 168), (23, 169), (25, 170), (34, 171), (36, 172), (53, 173), (56, 174)] else (if i < 27 then Task.block 175 12507 [(11, 36), (19, 79), (35, 101)] [(3, 175), (11, 176), (25, 177), (34, 178), (36, 179), (53, 180), (56, 181)] else Task.block 182 12974 [(3, 175), (48, 160), (49, 161), (51, 163)] [(3, 183), (25, 182), (34, 184), (35, 185), (36, 186), (49, 187), (51, 188), (53, 189)]))) else (if i < 31 then (if i < 29 then Task.block 190 13656 [(30, 131), (53, 189)] [(3, 190), (30, 191), (56, 192), (57, 193), (58, 194), (59, 195), (60, 196), (61, 197), (62, 198)] else (if i < 30 then Task.block 199 14593 [(19, 79), (25, 182), (43, 141), (48, 160)] [(19, 200), (48, 201), (61, 199), (62, 202), (63, 203), (64, 204)] else Task.block 205 15164 [(7, 168), (9, 119), (10, 32), (11, 176), (25, 182), (44, 146), (46, 148), (61, 199)] [(10, 206), (11, 207), (43, 208), (44, 209), (48, 210)])) else (if i < 32 then Task.combine 211 11363 [155, 168, 175, 182, 190, 199, 205] else (if i < 33 then Task.block 212 15682 [(12, 125), (18, 154), (41, 211), (52, 164), (55, 167)] [(46, 213), (48, 214), (55, 215), (62, 216), (63, 217), (64, 218)] else Task.block 219 15990 [(12, 125), (18, 154), (20, 104), (22, 82), (32, 96)] [(63, 220), (65, 221), (66, 222), (67, 223)])))) else (if i < 40 then (if i < 37 then (if i < 35 then Task.block 224 16313 [(9, 119), (12, 125), (16, 69), (18, 154), (26, 111), (36, 186), (38, 145), (41, 211), (43, 208), (46, 213), (52, 164), (57, 193)] [(12, 225), (20, 224), (26, 226), (32, 227), (63, 228), (65, 229)] else (if i < 36 then Task.block 230 16933 [(3, 190), (29, 130), (33, 132), (39, 134), (40, 135), (41, 211), (56, 192), (59, 195)] [(32, 230), (36, 231), (38, 232), (43, 233)] else Task.block 234 17426 [(10, 206), (41, 211)] [(33, 234)])) else (if i < 38 then Task.combine 235 15667 [212, 219, 224, 230, 234] else (if i < 39 then Task.block 236 17604 [(3, 190), (18, 154), (29, 130), (30, 191), (31, 114), (32, 230), (36, 231), (39, 134), (41, 211), (42, 140), (44, 235), (45, 147), (48, 214), (55, 215)] [(3, 237), (10, 236), (30, 238), (31, 239), (40, 240), (42, 241), (46, 242)] else Task.block 243 18673 [(4, 107), (7, 168), (10, 236), (18, 154), (20, 224), (25, 182), (26, 226), (34, 184), (41, 211), (44, 235), (47, 152), (54, 166)] [(7, 244), (29, 243), (32, 245), (36, 246), (39, 247), (45, 248), (46, 249)]))) else (if i < 43 then (if i < 41 then Task.block 250 19075 [(4, 107), (18, 154), (36, 246), (37, 117), (41, 211), (44, 235), (50, 162), (64, 218)] [] else (if i < 42 then Task.block 251 19165 [(4, 107), (7, 244), (9, 119), (11, 207), (15, 40), (28, 91), (32, 245), (41, 211), (44, 235), (62, 216)] [(9, 252)] else Task.block 253 19456 [(4, 107), (7, 244), (22, 82), (27, 151), (39, 247), (44, 235), (45, 248)] [(7, 254), (9, 255), (11, 256)])) else (if i < 44 then Task.block 257 19848 [(4, 107), (18, 154), (24, 106), (41, 211)] [(11, 258), (15, 259)] else (if i < 45 then Task.block 260 20015 [(4, 107), (8, 49), (18, 154), (41, 211), (44, 235)] [(22, 261), (24, 262)] else Task.block 263 20212 [(4, 107), (22, 261), (41, 211), (44, 235)] [])))))) else (if i < 69 then (if i < 57 then (if i < 51 then (if i < 48 then (if i < 47 then Task.block 264 20392 [(4, 107), (14, 68), (15, 259), (18, 154), (24, 262), (33, 234), (41, 211), (46, 249), (61, 199)] [(8, 265), (14, 266)] else Task.combine 267 19063 [250, 251, 253, 257, 260, 263, 264]) else (if i < 49 then Task.combine 268 27 [50, 107, 154, 211, 235, 236, 243, 267] else (if i < 50 then Task.block 269 20767 [(2, 50)] [] else Task.block 270 20777 [] [(2, 270), (22, 271), (24, 272), (25, 273), (27, 274), (28, 275), (32, 276)]))) else (if i < 54 then (if i < 52 then Task.block 277 21905 [(1, 268), (2, 270), (3, 237), (22, 271), (27, 274), (30, 238), (40, 240), (42, 241)] [(3, 278), (27, 279), (28, 277), (30, 280), (32, 281)] else (if i < 53 then Task.block 282 22591 [(2, 270), (3, 278), (19, 200), (22, 271), (24, 272), (28, 277), (29, 243)] [(3, 283), (19, 284), (33, 282), (34, 285), (36, 286)] else Task.block 287 23153 [(2, 270), (14, 266), (22, 271), (33, 282)] [(14, 288), (34, 287), (36, 289)])) else (if i < 55 then Task.combine 290 20753 [269, 270, 277, 282, 287] else (if i < 56 then Task.block 291 23828 [(4, 107)] [] else Task.block 292 23836 [(1, 268), (7, 254), (9, 255), (11, 258), (15, 290)] [(7, 293), (9, 294), (22, 292), (36, 295), (37, 296), (39, 297), (40, 298), (42, 299), (45, 300), (46, 301)])))) else (if i < 63 then (if i < 60 then (if i < 58 then Task.block 302 24871 [(5, 65), (15, 290)] [(7, 302)] else (if i < 59 then Task.block 303 25078 [(1, 268), (4, 107), (7, 302), (20, 267)] [(5, 303), (9, 304), (11, 305)] else Task.block 306 25235 [(5, 303), (8, 265), (13, 67), (15, 290), (16, 69), (17, 103), (21, 105), (22, 292), (23, 169)] [(1, 306), (4, 307)])) else (if i < 61 then Task.combine 308 23814 [291, 292, 302, 303, 306] else (if i < 62 then Task.block 309 25934 [(15, 290), (18, 154), (22, 292), (40, 298)] [(4, 309), (8, 310), (9, 311), (11, 312), (13, 313), (16, 314)] else Task.block 315 26738 [(4, 309), (15, 290), (19, 284), (29, 243), (31, 239), (35, 185), (39, 297), (41, 211), (49, 187), (51, 188), (53, 189), (58, 194), (60, 196)] [(16, 315), (17, 316), (18, 317), (21, 318), (22, 319), (23, 320), (31, 321), (35, 322)]))) else (if i < 66 then (if i < 64 then Task.block 323 28066 [(2, 270), (4, 309), (8, 310), (12, 225), (14, 308), (15, 290), (16, 315), (22, 319), (26, 226), (29, 243), (38, 232), (43, 233), (44, 235)] [(2, 324), (8, 325), (12, 326), (19, 323), (21, 327)] else (if i < 65 then Task.block 328 29225 [(4, 309), (7, 302), (10, 236), (11, 312), (16, 315), (17, 316), (19, 323), (28, 277)] [(7, 329), (21, 328)] else Task.block 330 29347 [(2, 324), (5, 303), (18, 317), (29, 243), (33, 282)] [])) else (if i < 67 then Task.block 331 29399 [(1, 306), (7, 329), (12, 326), (20, 267), (34, 287)] [(2, 331)] else (if i < 68 then Task.combine 332 11 [268, 290, 308, 309, 315, 323, 328, 330, 331] else Task.block 333 29480 [(0, 332)] [(5, 334), (7, 335), (10, 336), (11, 337), (12, 338), (17, 339), (18, 340), (20, 341), (22, 342), (23, 343), (26, 344), (28, 345), (29, 346)]))))) else (if i < 81 then (if i < 75 then (if i < 72 then (if i < 70 then Task.block 347 30370 [(0, 332)] [(5, 347), (7, 348), (10, 349), (11, 350), (12, 351), (17, 352), (18, 353), (20, 354), (22, 355), (23, 356), (26, 357), (28, 358), (29, 359), (33, 360)] else (if i < 71 then Task.block 361 32031 [(0, 332)] [(20, 362), (22, 363), (23, 364)] else Task.block 365 32252 [(0, 332), (5, 347)] [(20, 366), (23, 367), (26, 368), (28, 369), (29, 370), (33, 371), (34, 372), (35, 373), (36, 374), (37, 375), (38, 376)])) else (if i < 73 then Task.block 377 32817 [(0, 332)] [(20, 378), (28, 379)] else (if i < 74 then Task.block 380 33000 [(0, 332)] [(20, 381)] else Task.block 382 33230 [(0, 332), (20, 381)] [(28, 382), (29, 383), (33, 384)]))) else (if i < 78 then (if i < 76 then Task.block 385 33352 [(0, 332), (28, 382), (29, 383)] [] else (if i < 77 then Task.block 386 33484 [(23, 367)] [(20, 387), (23, 388), (29, 389), (33, 390)] else Task.combine 391 32017 [361, 365, 377, 380, 382, 385, 386])) else (if i < 79 then Task.block 392 33694 [(0, 332), (5, 347), (18, 391), (28, 382)] [(28, 393), (29, 392), (33, 394), (34, 395), (35, 396), (36, 397)] else (if i < 80 then Task.block 398 34642 [(0, 332), (5, 347), (20, 387), (22, 363), (26, 368), (29, 392)] [(20, 399), (22, 400), (26, 401), (33, 398), (39, 402), (40, 403), (41, 404)] else Task.block 405 35795 [(0, 332), (29, 392), (33, 398)] [(42, 405), (43, 406), (44, 407), (45, 408), (46, 409)])))) else (if i < 87 then (if i < 84 then (if i < 82 then Task.block 410 36232 [(0, 332), (23, 388), (29, 392), (33, 398), (41, 404), (44, 407)] [(43, 410), (44, 411)] else (if i < 83 then Task.block 412 36551 [(0, 332), (11, 350), (18, 391), (22, 400), (29, 392), (33, 398), (36, 397), (39, 402), (41, 404), (42, 405), (43, 410), (44, 411)] [(22, 413), (23, 412)] else Task.block 414 36938 [(28, 393), (45, 408)] [(11, 414), (28, 415), (36, 416), (39, 417), (41, 418), (44, 419), (45, 420), (46, 421), (47, 422)])) else (if i < 85 then Task.combine 423 29472 [333, 347, 391, 392, 398, 405, 410, 412, 414] else (if i < 86 then Task.block 424 37442 [(0, 332), (5, 347), (7, 348), (8, 325), (9, 311), (10, 349), (12, 351), (17, 352)] [(5, 425), (7, 426), (9, 427), (12, 428), (36, 424)] else Task.block 429 37649 [(0, 332), (18, 391), (36, 424), (47, 422)] [(8, 429), (10, 430), (17, 431), (18, 432), (48, 433), (49, 434), (50, 435), (51, 436), (52, 437)]))) else (if i < 90 then (if i < 88 then Task.block 438 38972 [(0, 332), (8, 429), (10, 430), (29, 392), (41, 418), (45, 420), (46, 421)] [(29, 439), (41, 440), (47, 438), (53, 441), (54, 442), (55, 443)] else (if i < 89 then Task.block 444 39579 [(0, 332), (5, 425), (26, 401), (29, 439), (33, 398), (40, 403), (44, 419), (47, 438)] [(5, 445), (26, 446), (29, 447), (33, 448), (40, 449), (45, 444), (46, 450)] else Task.block 451 40386 [(0, 332), (5, 445), (7, 426), (40, 449), (42, 405), (45, 444), (47, 438), (49, 434)] [(7, 452), (40, 453), (42, 454), (56, 451)])) else (if i < 91 then Task.block 455 40809 [(0, 332), (7, 452), (9, 427), (17, 431), (33, 448), (43, 410), (45, 444), (52, 437), (56, 451)] [(7, 456), (9, 457), (17, 458)] else (if i < 92 then Task.block 459 41171 [(7, 456), (12, 428), (23, 412), (28, 415), (40, 453), (41, 440), (45, 444), (51, 436)] [(12, 460), (17, 459)] else Task.block 461 41333 [(11, 414), (12, 460), (46, 450), (50, 435), (55, 443)] [(23, 461)]))))))) else (if i < 140 then (if i < 116 then (if i < 104 then (if i < 98 then (if i < 95 then (if i < 94 then Task.combine 462 29455 [423, 424, 429, 438, 444, 451, 455, 459, 461] else Task.block 463 41447 [(0, 332), (1, 462)] [(40, 463), (41, 464)]) else (if i < 96 then Task.block 465 41707 [(1, 462)] [(42, 465)] else (if i < 97 then Task.block 466 41944 [(0, 332), (6, 16), (40, 463)] [(6, 467), (43, 466), (49, 468), (51, 469), (52, 470), (57, 471), (58, 472), (59, 473)] else Task.block 474 42578 [(0, 332), (1, 462), (40, 463), (42, 465), (49, 468), (51, 469), (52, 470), (57, 471)] [(49, 475), (51, 476), (52, 477), (57, 478), (59, 474)]))) else (if i < 101 then (if i < 99 then Task.block 479 43135 [(0, 332), (1, 462), (38, 376), (40, 463), (42, 465), (59, 474)] [(52, 479)] else (if i < 100 then Task.block 480 43370 [(0, 332), (6, 467), (40, 463), (58, 472), (59, 474)] [(38, 481)] else Task.block 482 43544 [(0, 332), (1, 462), (6, 467), (37, 375), (38, 481), (40, 463), (41, 464), (42, 465), (43, 466), (49, 475), (51, 476), (52, 479), (57, 478), (59, 474)] [(37, 483), (41, 484), (49, 485), (51, 486)])) else (if i < 102 then Task.block 487 44596 [(1, 462)] [] else (if i < 103 then Task.block 488 44604 [(0, 332)] [] else Task.combine 489 41435 [463, 465, 466, 474, 479, 480, 482, 487, 488])))) else (if i < 110 then (if i < 107 then (if i < 105 then Task.block 290 44611 [(15, 290)] [] else (if i < 106 then Task.block 424 44622 [(36, 424)] [] else Task.block 490 44633 [(0, 332), (1, 462), (13, 313), (33, 489), (40, 463)] [(6, 490), (13, 491), (15, 492), (36, 493), (37, 494)])) else (if i < 108 then Task.block 495 45451 [(0, 332), (1, 462), (10, 430), (18, 432), (33, 489), (35, 396), (48, 433), (50, 435), (52, 479)] [(18, 496), (35, 497), (37, 495), (38, 498)] else (if i < 109 then Task.block 499 45900 [(0, 332), (1, 462), (6, 490), (10, 430), (15, 492), (33, 489), (35, 497), (37, 495), (40, 463), (59, 474)] [(10, 500), (15, 501), (18, 499), (41, 502), (43, 503)] else Task.block 504 46828 [(0, 332), (1, 462), (10, 500), (18, 499), (33, 489), (37, 495)] [(10, 505), (35, 504), (43, 506), (48, 507), (49, 508)]))) else (if i < 113 then (if i < 111 then Task.block 509 47210 [(0, 332), (1, 462), (15, 501), (33, 489), (35, 504), (36, 493)] [(15, 510), (51, 509)] else (if i < 112 then Task.block 511 47477 [(0, 332), (1, 462), (10, 505), (13, 491), (15, 510), (18, 499), (33, 489), (37, 495), (38, 498), (51, 509)] [(10, 512), (13, 513), (36, 511)] else Task.block 514 47755 [(0, 332), (18, 499), (35, 504), (36, 511), (37, 495), (40, 463)] [(33, 514)])) else (if i < 114 then Task.block 515 47851 [(1, 462), (13, 513), (18, 499), (42, 465), (49, 508), (50, 435)] [(36, 515)] else (if i < 115 then Task.combine 516 41419 [489, 290, 424, 490, 495, 499, 504, 509, 511, 514, 515] else Task.block 517 47976 [(0, 332), (1, 462), (12, 516), (39, 417)] [(50, 518), (52, 519), (57, 520), (58, 521), (59, 522)]))))) else (if i < 128 then (if i < 122 then (if i < 119 then (if i < 117 then Task.block 523 48383 [(0, 332)] [] else (if i < 118 then Task.block 524 48389 [(0, 332), (1, 462), (12, 516), (43, 506)] [(50, 524), (58, 525)] else Task.block 526 49005 [(0, 332), (1, 462), (12, 516), (50, 524)] [(43, 526), (58, 527), (59, 528)])) else (if i < 120 then Task.block 529 49575 [(0, 332), (1, 462), (12, 516), (43, 526), (53, 441), (59, 528)] [(53, 530), (58, 529), (60, 531), (61, 532), (62, 533)] else (if i < 121 then Task.block 534 50174 [(0, 332), (1, 462), (12, 516), (43, 526), (53, 530), (58, 529)] [(59, 534), (60, 535)] else Task.block 536 50348 [(0, 332), (12, 516), (43, 526), (58, 529), (60, 535)] [(53, 536)]))) else (if i < 125 then (if i < 123 then Task.block 537 50417 [(12, 516)] [(60, 537), (61, 538), (62, 539), (63, 540), (64, 541), (65, 542)] else (if i < 124 then Task.combine 543 47962 [517, 523, 524, 526, 529, 534, 536, 537] else Task.block 308 50708 [(14, 308)] [])) else (if i < 126 then Task.block 490 50718 [(6, 490)] [] else (if i < 127 then Task.block 544 50730 [(0, 332), (1, 462), (12, 516), (24, 272), (50, 524), (55, 443)] [(6, 544), (14, 545), (24, 546)] else Task.block 547 51099 [(0, 332), (1, 462), (12, 516), (43, 526), (48, 507), (49, 508), (53, 536)] [(43, 548), (50, 547)])))) else (if i < 134 then (if i < 131 then (if i < 129 then Task.block 549 51434 [(0, 332), (1, 462), (12, 516), (14, 545), (40, 543), (50, 547), (54, 442), (58, 529)] [(14, 550), (40, 551), (48, 549), (49, 552)] else (if i < 130 then Task.block 553 52027 [(0, 332), (1, 462), (6, 544), (12, 516), (14, 550), (43, 548), (59, 534)] [(14, 554), (43, 555), (49, 553)] else Task.block 556 52227 [(0, 332), (1, 462), (12, 516), (24, 546), (40, 551), (48, 549), (49, 553), (53, 536)] [(24, 557), (40, 558), (54, 556)])) else (if i < 132 then Task.block 559 52409 [(1, 462), (12, 516), (39, 417), (40, 558), (43, 555), (48, 549), (49, 553), (54, 556), (61, 538), (62, 539), (63, 540), (64, 541), (65, 542)] [(39, 560), (53, 559)] else (if i < 133 then Task.combine 561 47946 [543, 308, 490, 544, 547, 549, 553, 556, 559] else Task.block 562 52999 [(0, 332), (1, 462), (12, 516), (38, 561)] [(40, 563), (43, 564)]))) else (if i < 137 then (if i < 135 then Task.block 565 53253 [(12, 516)] [] else (if i < 136 then Task.block 566 53260 [(1, 462)] [] else Task.block 567 53267 [(0, 332), (1, 462), (12, 516), (38, 561)] [(40, 567), (43, 568), (49, 569)])) else (if i < 138 then Task.block 570 53685 [(0, 332), (1, 462), (12, 516), (20, 399), (38, 561)] [(20, 571), (55, 570), (58, 572), (59, 573), (61, 574), (62, 575), (63, 576)] else (if i < 139 then Task.block 577 54160 [(0, 332), (1, 462), (12, 516), (55, 570)] [(62, 577), (63, 578)] else Task.block 579 54629 [(0, 332), (1, 462), (12, 516), (34, 395), (38, 561), (41, 502), (62, 577)] [(34, 580), (63, 579), (64, 581)])))))) else (if i < 163 then (if i < 151 then (if i < 145 then (if i < 142 then (if i < 141 then Task.block 582 54909 [(1, 462), (12, 516), (24, 557), (34, 580), (38, 561)] [(41, 582)] else Task.combine 583 52992 [562, 565, 566, 567, 570, 577, 579, 582]) else (if i < 143 then Task.block 429 55113 [(8, 429)] [] else (if i < 144 then Task.block 495 55124 [(37, 495)] [] else Task.block 584 55136 [(1, 462), (12, 516), (25, 273), (40, 567), (43, 568), (49, 569)] [(8, 584), (24, 585)]))) else (if i < 148 then (if i < 146 then Task.block 586 55265 [(0, 332), (1, 462), (3, 283), (8, 584), (20, 571), (26, 446), (29, 447), (38, 561), (44, 419), (55, 570), (58, 572), (59, 573), (61, 574)] [(20, 587), (25, 586), (29, 588), (34, 589)] else (if i < 147 then Task.block 590 55621 [(1, 462), (5, 445), (12, 516), (15, 510), (24, 585), (62, 577)] [(3, 590)] else Task.block 591 55703 [(1, 462), (12, 516), (14, 554), (15, 510), (25, 586), (63, 579)] [])) else (if i < 149 then Task.block 592 55770 [(1, 462), (12, 516), (14, 554), (41, 582), (46, 450)] [(5, 592)] else (if i < 150 then Task.combine 593 52976 [583, 429, 495, 584, 586, 590, 591, 592] else Task.block 594 55874 [(0, 332), (1, 462), (12, 516), (38, 561), (39, 593), (57, 520)] [(24, 595), (26, 596)])))) else (if i < 157 then (if i < 154 then (if i < 152 then Task.block 597 56133 [(38, 561)] [] else (if i < 153 then Task.block 598 56141 [(12, 516)] [] else Task.block 599 56148 [(1, 462)] [])) else (if i < 155 then Task.block 600 56155 [(0, 332)] [] else (if i < 156 then Task.block 601 56161 [(0, 332), (1, 462), (12, 516), (38, 561), (39, 593)] [(24, 601), (26, 602), (37, 603), (40, 604), (43, 605), (44, 606)] else Task.block 607 56647 [(0, 332), (1, 462), (12, 516), (24, 601), (32, 281), (38, 561), (39, 593), (40, 604)] [(26, 608), (32, 609), (46, 610)]))) else (if i < 160 then (if i < 158 then Task.block 611 57189 [(0, 332), (1, 462), (12, 516), (38, 561), (39, 593)] [(40, 611), (49, 612)] else (if i < 159 then Task.block 613 57534 [(0, 332), (12, 516), (38, 561), (39, 593), (40, 611)] [(55, 614), (57, 615)] else Task.block 616 57916 [(39, 593)] [])) else (if i < 161 then Task.combine 617 55861 [594, 597, 598, 599, 600, 601, 607, 611, 613, 616] else (if i < 162 then Task.block 309 57925 [(4, 309)] [] else Task.block 438 57935 [(47, 438)] []))))) else (if i < 175 then (if i < 169 then (if i < 166 then (if i < 164 then Task.block 499 57947 [(18, 499)] [] else (if i < 165 then Task.block 544 57957 [(6, 544)] [] else Task.block 584 57969 [(8, 584)] [])) else (if i < 167 then Task.block 618 57980 [(0, 332), (12, 516), (24, 601), (27, 279), (30, 280), (31, 321), (37, 603), (38, 561), (43, 605), (44, 606), (46, 610)] [(4, 618), (6, 619), (8, 620)] else (if i < 168 then Task.block 621 58250 [(0, 332), (1, 462), (4, 618), (8, 620), (12, 516), (15, 617), (26, 608), (31, 321), (32, 609), (38, 561), (39, 593)] [(6, 621), (8, 622), (18, 623), (24, 624), (26, 625)] else Task.block 626 58810 [(0, 332), (1, 462), (12, 516), (13, 513), (15, 617), (38, 561), (39, 593), (49, 612)] [(27, 626)]))) else (if i < 172 then (if i < 170 then Task.block 627 59036 [(0, 332), (1, 462), (6, 621), (10, 512), (12, 516), (27, 626), (38, 561), (39, 593), (55, 614), (57, 615)] [(13, 627), (15, 628)] else (if i < 171 then Task.block 629 59254 [(39, 593)] [] else Task.combine 630 55845 [617, 309, 438, 499, 544, 584, 618, 621, 626, 627, 629])) else (if i < 173 then Task.block 631 59278 [(0, 332), (1, 462), (12, 516), (14, 630), (24, 624), (38, 561), (39, 593), (52, 519)] [(24, 632), (27, 633), (30, 634), (31, 635), (32, 636), (37, 637), (40, 638), (43, 639)] else (if i < 174 then Task.block 315 60452 [(16, 315)] [] else Task.block 504 60463 [(35, 504)] [])))) else (if i < 181 then (if i < 178 then (if i < 176 then Task.block 547 60475 [(50, 547)] [] else (if i < 177 then Task.block 618 60487 [(4, 618)] [] else Task.block 640 60497 [(0, 332), (12, 516), (14, 630), (30, 634), (32, 636), (37, 637), (38, 561), (43, 639)] [(4, 640), (16, 641), (27, 642), (30, 643), (32, 644)])) else (if i < 179 then Task.block 645 60749 [(0, 332), (1, 462), (4, 640), (9, 457), (12, 516), (14, 630), (27, 642), (30, 643), (31, 635), (38, 561), (39, 593), (40, 638)] [(16, 646)] else (if i < 180 then Task.block 647 61020 [(0, 332), (7, 456), (12, 516), (14, 630), (24, 632), (32, 644), (38, 561)] [(9, 647)] else Task.combine 648 59262 [631, 315, 504, 547, 618, 640, 645, 647]))) else (if i < 184 then (if i < 182 then Task.block 649 61099 [(0, 332), (1, 462), (4, 640), (10, 648), (12, 516), (14, 630), (19, 323), (20, 587), (22, 413), (25, 586), (28, 415), (29, 588), (34, 589), (38, 561), (39, 593), (45, 444), (48, 549)] [(4, 650), (7, 649), (16, 651), (19, 652), (20, 653), (22, 654), (24, 655), (27, 656)] else (if i < 183 then Task.block 657 62083 [(0, 332), (1, 462), (3, 590), (4, 650), (6, 621), (7, 649), (8, 622), (10, 648), (12, 516), (14, 630), (18, 623), (21, 328), (26, 625), (39, 593), (51, 509), (56, 451)] [(16, 657), (18, 658)] else Task.block 659 62497 [(0, 332), (1, 462), (7, 649), (10, 648), (14, 630), (16, 657), (38, 561), (39, 593)] [(3, 659)])) else (if i < 185 then Task.block 660 62596 [(0, 332), (1, 462), (2, 331), (3, 659), (7, 649), (9, 647), (10, 648), (12, 516), (13, 627), (14, 630), (15, 628), (17, 459), (19, 652), (20, 653), (33, 514), (38, 561), (39, 593), (54, 556)] [] else (if i < 186 then Task.block 661 62838 [(1, 462), (3, 659), (5, 592), (7, 649), (11, 414), (12, 516), (14, 630), (16, 657), (23, 461), (36, 515), (38, 561), (39, 593), (41, 582), (42, 465), (53, 559), (60, 537)] [] else Task.combine 662 0 [332, 462, 516, 561, 593, 630, 648, 649, 657, 659, 660, 661]))))))))

def p17 : Data := ⟨187, 662, fun _ i => board17 i, task17⟩

private def Data.tasks (d : Data) : List Task := (List.range d.recordCount).map d.task

private def Task.requires : Task → List Nat
  | .block _ _ ins _ => ins.map Prod.snd
  | .combine _ _ children => children

private def Task.provides : Task → List Nat
  | .block root _ _ outs => root :: outs.map Prod.snd
  | .combine root _ _ => [root]

private def startCache (depth : Nat) (board : Nat → PackedBoard) (ins : List (Nat × Nat)) :
    Cache PackedBoard :=
  ins.foldl (fun c p => Cache.put depth p.1 (board p.2) c) .empty

private theorem startCache_safe (real : PackedBoard → Prop) (depth : Nat)
    (board : Nat → PackedBoard) (ins : List (Nat × Nat))
    (safe : ∀ i ∈ ins.map Prod.snd, ¬ real (board i)) :
    Cache.Safe real (startCache depth board ins) := by
  have go (xs : List (Nat × Nat)) (c : Cache PackedBoard) (hc : Cache.Safe real c)
      (h : ∀ p ∈ xs, ¬ real (board p.2)) :
      Cache.Safe real (xs.foldl (fun c p => Cache.put depth p.1 (board p.2) c) c) := by
    induction xs generalizing c with
    | nil => exact hc
    | cons p xs ih =>
      rw [List.foldl_cons]
      exact ih _ (Cache.put_safe real depth p.1 (board p.2) c (h p (by simp)) hc)
        (fun q hq => h q (List.mem_cons_of_mem _ hq))
  exact go ins .empty trivial (fun p hp => safe p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩))

private def localCheck (prog : Program PackedBoard (PackedBoard → PackedBoard → Nat → Nat))
    (board : Nat → PackedBoard) : Task → Bool
  | .block root off ins outs =>
    match prog.visit 128 (board root) ⟨0,off,startCache prog.depth board ins⟩ with
    | none => false
    | some state => outs.all fun p => decide (Cache.get prog.depth p.1 state.cache = some (board p.2))
  | .combine root off children =>
    match prog.decode (board root) 0 off with
    | some (.split xs, _) => decide (xs = children.map board)
    | _ => false

private theorem local_sound
    (prog : Program PackedBoard (PackedBoard → PackedBoard → Nat → Nat))
    (real : PackedBoard → Prop)
    (covers : ∀ x i b ys after, prog.decode x i b = some (.split ys,after) →
      real x → ∃ y ∈ ys, real y)
    (transports : ∀ old x image, prog.embeds old x image = true → real x → real old)
    (board : Nat → PackedBoard) (task : Task)
    (verified : localCheck prog board task = true)
    (safe : ∀ i ∈ task.requires, ¬ real (board i)) :
    ∀ i ∈ task.provides, ¬ real (board i) := by
  cases task with
  | block root off ins outs =>
    let initial : State PackedBoard := ⟨0,off,startCache prog.depth board ins⟩
    have checked : (match prog.visit 128 (board root) initial with
      | none => false
      | some state => outs.all fun p => decide (Cache.get prog.depth p.1 state.cache = some (board p.2))) = true :=
      verified
    have safeStart : Cache.Safe real initial.cache := startCache_safe real prog.depth board ins safe
    cases run : prog.visit 128 (board root) initial with
    | none => simp [run] at checked
    | some state =>
      have both := prog.visit_sound real covers transports 128 (board root) initial state safeStart run
      have all : outs.all (fun p => decide (Cache.get prog.depth p.1 state.cache = some (board p.2))) = true :=
        by simpa only [run] using checked
      intro i hi
      change i ∈ root :: outs.map Prod.snd at hi
      rcases List.mem_cons.mp hi with rfl | member
      · exact both.2
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
        exact Cache.get_safe real prog.depth p.1 state.cache (board p.2) both.1
          (of_decide_eq_true (List.all_eq_true.mp all p hp))
  | combine root off children =>
    cases found : prog.decode (board root) 0 off with
    | none => simp [localCheck,found] at verified
    | some pair =>
      obtain ⟨action,after⟩ := pair
      cases action with
      | reuse source image => simp [localCheck,found] at verified
      | split xs =>
        have equal : xs = children.map board := of_decide_eq_true
          (by simpa only [localCheck,found] using verified)
        intro i hi
        change i ∈ [root] at hi
        have same : i = root := by simpa using hi
        subst i
        intro live
        obtain ⟨y,hy,placed⟩ := covers (board root) 0 off xs after found live
        rw [equal] at hy
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact safe j hj placed

private def extendKnown (known : Nat) (ids : List Nat) : Nat :=
  ids.foldl (fun m i => m ||| 2^i) known

private def KnownSafe (real : PackedBoard → Prop) (board : Nat → PackedBoard) (known : Nat) : Prop :=
  ∀ i, known.testBit i = true → ¬ real (board i)

private theorem extendKnown_safe (real : PackedBoard → Prop) (board : Nat → PackedBoard)
    (known : Nat) (ids : List Nat) (safe : KnownSafe real board known)
    (closed : ∀ i ∈ ids, ¬ real (board i)) : KnownSafe real board (extendKnown known ids) := by
  induction ids generalizing known with
  | nil => exact safe
  | cons i ids ih =>
    change KnownSafe real board (extendKnown (known ||| 2^i) ids)
    apply ih
    · intro j hit
      rw [Nat.testBit_or] at hit
      rcases Bool.or_eq_true_iff.mp hit with old | new
      · exact safe j old
      · have eq : i = j := by
          by_contra neq
          simp [neq] at new
        subst j
        exact closed i (by simp)
    · exact fun j hj => closed j (List.mem_cons_of_mem _ hj)

private def runPlan : List Task → Nat → Option Nat
  | [], known => some known
  | task :: rest, known =>
    if task.requires.all (fun i => known.testBit i) then
      runPlan rest (extendKnown known task.provides)
    else none

private theorem runPlan_sound
    (prog : Program PackedBoard (PackedBoard → PackedBoard → Nat → Nat))
    (real : PackedBoard → Prop)
    (covers : ∀ x i b ys after, prog.decode x i b = some (.split ys,after) →
      real x → ∃ y ∈ ys, real y)
    (transports : ∀ old x image, prog.embeds old x image = true → real x → real old)
    (board : Nat → PackedBoard) (tasks : List Task)
    (verified : ∀ t ∈ tasks, localCheck prog board t = true)
    (known out : Nat) (safe : KnownSafe real board known)
    (run : runPlan tasks known = some out) : KnownSafe real board out := by
  induction tasks generalizing known out with
  | nil =>
    have same : known = out := Option.some.inj run
    subst out
    exact safe
  | cons task rest ih =>
    by_cases yes : task.requires.all (fun i => known.testBit i) = true
    · have required : ∀ i ∈ task.requires, ¬ real (board i) :=
        fun i hi => safe i (List.all_eq_true.mp yes i hi)
      have closed := local_sound prog real covers transports board task
        (verified task (by simp)) required
      have safeNext := extendKnown_safe real board known task.provides safe closed
      exact ih (fun t ht => verified t (List.mem_cons_of_mem _ ht))
        _ out safeNext (by simpa only [runPlan,if_pos yes] using run)
    · simp [runPlan,yes] at run

private def Data.globalCheck (d : Data) : Bool :=
  match runPlan d.tasks 0 with
  | none => false
  | some known => known.testBit d.rootId

private theorem Data.excludes {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b) (order : Nat) (packet : Packet) (d : Data)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (locals : ∀ i : Fin d.recordCount,
      localCheck (program order 8 packet.destination (packet.read order)) (d.board order) (d.task i.val) = true)
    (global : d.globalCheck = true)
    (root : d.board order d.rootId = PackedBoard.pack (pathDiagram order)) :
    ¬ Nonempty (((PackedBoard.pack (pathDiagram order)).diagram).Real G.Adj (fun v => G.degree v)) := by
  let prog := program order 8 packet.destination (packet.read order)
  let real := fun d : PackedBoard => Nonempty (d.diagram.Real G.Adj (fun v => G.degree v))
  have covers (d : PackedBoard) (pos off : Nat) (xs : List PackedBoard) (next : Nat)
      (found : prog.decode d pos off = some (.split xs, next)) (live : real d) : ∃ x ∈ xs, real x := by
    obtain ⟨u, fronts, unmarked, short, rfl⟩ := split_shape order (packet.read order) d pos off next xs found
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
  have verified : ∀ t ∈ d.tasks, localCheck prog (d.board order) t = true := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact locals ⟨i,List.mem_range.mp hi⟩
  cases run : runPlan d.tasks 0 with
  | none => simp [Data.globalCheck,run] at global
  | some known =>
    have safe : KnownSafe real (d.board order) known :=
      runPlan_sound prog real covers transports (d.board order) d.tasks verified 0 known
        (by intro i hit; simp at hit) run
    have bit : known.testBit d.rootId = true := by simpa only [Data.globalCheck,run] using global
    have closed := safe d.rootId bit
    rw [root] at closed
    exact closed

end W402.LongestPath.Fixed.BlockPlanData


namespace W402.LongestPath.Fixed.BlockPlanData
open W402.LongestPath
open SimpleGraph

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk0 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (0 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk1 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (8 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk2 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (16 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk3 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (24 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk4 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (32 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk5 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (40 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk6 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (48 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk7 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (56 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk8 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (64 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk9 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (72 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk10 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (80 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk11 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (88 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk12 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (96 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk13 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (104 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk14 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (112 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk15 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (120 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk16 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (128 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk17 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (136 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk18 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (144 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk19 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (152 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk20 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (160 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk21 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (168 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk22 (j : Fin 8) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (176 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local17Chunk23 (j : Fin 3) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (184 + j.val)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local17 (i : Fin 187) :
    localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task i.val) = true := by
  have ib := i.isLt
  by_cases hcut96 : i.val < 96
  ·
    by_cases hcut48 : i.val < 48
    ·
      by_cases hcut24 : i.val < 24
      ·
        by_cases hcut8 : i.val < 8
        ·
          have hj : i.val - 0 < 8 := by omega
          have heq : 0 + (i.val - 0) = i.val := by omega
          have h := local17Chunk0 ⟨i.val - 0, hj⟩
          change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (0 + (i.val - 0))) = true at h
          rw [heq] at h
          exact h
        ·
          by_cases hcut16 : i.val < 16
          ·
            have hj : i.val - 8 < 8 := by omega
            have heq : 8 + (i.val - 8) = i.val := by omega
            have h := local17Chunk1 ⟨i.val - 8, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (8 + (i.val - 8))) = true at h
            rw [heq] at h
            exact h
          ·
            have hj : i.val - 16 < 8 := by omega
            have heq : 16 + (i.val - 16) = i.val := by omega
            have h := local17Chunk2 ⟨i.val - 16, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (16 + (i.val - 16))) = true at h
            rw [heq] at h
            exact h
      ·
        by_cases hcut32 : i.val < 32
        ·
          have hj : i.val - 24 < 8 := by omega
          have heq : 24 + (i.val - 24) = i.val := by omega
          have h := local17Chunk3 ⟨i.val - 24, hj⟩
          change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (24 + (i.val - 24))) = true at h
          rw [heq] at h
          exact h
        ·
          by_cases hcut40 : i.val < 40
          ·
            have hj : i.val - 32 < 8 := by omega
            have heq : 32 + (i.val - 32) = i.val := by omega
            have h := local17Chunk4 ⟨i.val - 32, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (32 + (i.val - 32))) = true at h
            rw [heq] at h
            exact h
          ·
            have hj : i.val - 40 < 8 := by omega
            have heq : 40 + (i.val - 40) = i.val := by omega
            have h := local17Chunk5 ⟨i.val - 40, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (40 + (i.val - 40))) = true at h
            rw [heq] at h
            exact h
    ·
      by_cases hcut72 : i.val < 72
      ·
        by_cases hcut56 : i.val < 56
        ·
          have hj : i.val - 48 < 8 := by omega
          have heq : 48 + (i.val - 48) = i.val := by omega
          have h := local17Chunk6 ⟨i.val - 48, hj⟩
          change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (48 + (i.val - 48))) = true at h
          rw [heq] at h
          exact h
        ·
          by_cases hcut64 : i.val < 64
          ·
            have hj : i.val - 56 < 8 := by omega
            have heq : 56 + (i.val - 56) = i.val := by omega
            have h := local17Chunk7 ⟨i.val - 56, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (56 + (i.val - 56))) = true at h
            rw [heq] at h
            exact h
          ·
            have hj : i.val - 64 < 8 := by omega
            have heq : 64 + (i.val - 64) = i.val := by omega
            have h := local17Chunk8 ⟨i.val - 64, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (64 + (i.val - 64))) = true at h
            rw [heq] at h
            exact h
      ·
        by_cases hcut80 : i.val < 80
        ·
          have hj : i.val - 72 < 8 := by omega
          have heq : 72 + (i.val - 72) = i.val := by omega
          have h := local17Chunk9 ⟨i.val - 72, hj⟩
          change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (72 + (i.val - 72))) = true at h
          rw [heq] at h
          exact h
        ·
          by_cases hcut88 : i.val < 88
          ·
            have hj : i.val - 80 < 8 := by omega
            have heq : 80 + (i.val - 80) = i.val := by omega
            have h := local17Chunk10 ⟨i.val - 80, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (80 + (i.val - 80))) = true at h
            rw [heq] at h
            exact h
          ·
            have hj : i.val - 88 < 8 := by omega
            have heq : 88 + (i.val - 88) = i.val := by omega
            have h := local17Chunk11 ⟨i.val - 88, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (88 + (i.val - 88))) = true at h
            rw [heq] at h
            exact h
  ·
    by_cases hcut144 : i.val < 144
    ·
      by_cases hcut120 : i.val < 120
      ·
        by_cases hcut104 : i.val < 104
        ·
          have hj : i.val - 96 < 8 := by omega
          have heq : 96 + (i.val - 96) = i.val := by omega
          have h := local17Chunk12 ⟨i.val - 96, hj⟩
          change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (96 + (i.val - 96))) = true at h
          rw [heq] at h
          exact h
        ·
          by_cases hcut112 : i.val < 112
          ·
            have hj : i.val - 104 < 8 := by omega
            have heq : 104 + (i.val - 104) = i.val := by omega
            have h := local17Chunk13 ⟨i.val - 104, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (104 + (i.val - 104))) = true at h
            rw [heq] at h
            exact h
          ·
            have hj : i.val - 112 < 8 := by omega
            have heq : 112 + (i.val - 112) = i.val := by omega
            have h := local17Chunk14 ⟨i.val - 112, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (112 + (i.val - 112))) = true at h
            rw [heq] at h
            exact h
      ·
        by_cases hcut128 : i.val < 128
        ·
          have hj : i.val - 120 < 8 := by omega
          have heq : 120 + (i.val - 120) = i.val := by omega
          have h := local17Chunk15 ⟨i.val - 120, hj⟩
          change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (120 + (i.val - 120))) = true at h
          rw [heq] at h
          exact h
        ·
          by_cases hcut136 : i.val < 136
          ·
            have hj : i.val - 128 < 8 := by omega
            have heq : 128 + (i.val - 128) = i.val := by omega
            have h := local17Chunk16 ⟨i.val - 128, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (128 + (i.val - 128))) = true at h
            rw [heq] at h
            exact h
          ·
            have hj : i.val - 136 < 8 := by omega
            have heq : 136 + (i.val - 136) = i.val := by omega
            have h := local17Chunk17 ⟨i.val - 136, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (136 + (i.val - 136))) = true at h
            rw [heq] at h
            exact h
    ·
      by_cases hcut168 : i.val < 168
      ·
        by_cases hcut152 : i.val < 152
        ·
          have hj : i.val - 144 < 8 := by omega
          have heq : 144 + (i.val - 144) = i.val := by omega
          have h := local17Chunk18 ⟨i.val - 144, hj⟩
          change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (144 + (i.val - 144))) = true at h
          rw [heq] at h
          exact h
        ·
          by_cases hcut160 : i.val < 160
          ·
            have hj : i.val - 152 < 8 := by omega
            have heq : 152 + (i.val - 152) = i.val := by omega
            have h := local17Chunk19 ⟨i.val - 152, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (152 + (i.val - 152))) = true at h
            rw [heq] at h
            exact h
          ·
            have hj : i.val - 160 < 8 := by omega
            have heq : 160 + (i.val - 160) = i.val := by omega
            have h := local17Chunk20 ⟨i.val - 160, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (160 + (i.val - 160))) = true at h
            rw [heq] at h
            exact h
      ·
        by_cases hcut176 : i.val < 176
        ·
          have hj : i.val - 168 < 8 := by omega
          have heq : 168 + (i.val - 168) = i.val := by omega
          have h := local17Chunk21 ⟨i.val - 168, hj⟩
          change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (168 + (i.val - 168))) = true at h
          rw [heq] at h
          exact h
        ·
          by_cases hcut184 : i.val < 184
          ·
            have hj : i.val - 176 < 8 := by omega
            have heq : 176 + (i.val - 176) = i.val := by omega
            have h := local17Chunk22 ⟨i.val - 176, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (176 + (i.val - 176))) = true at h
            rw [heq] at h
            exact h
          ·
            have hj : i.val - 184 < 3 := by omega
            have heq : 184 + (i.val - 184) = i.val := by omega
            have h := local17Chunk23 ⟨i.val - 184, hj⟩
            change localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17) (p17.task (184 + (i.val - 184))) = true at h
            rw [heq] at h
            exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem schedule17 : p17.globalCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root17 : p17.board 17 p17.rootId = PackedBoard.pack (pathDiagram 17) := by decide +kernel

theorem segmented_order17 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 17) :
    ¬ Nonempty (((PackedBoard.pack (pathDiagram 17)).diagram).Real G.Adj (fun v => G.degree v)) :=
  Data.excludes G rules 17 P17.packet p17 maximal local17 schedule17 root17

end W402.LongestPath.Fixed.BlockPlanData

open SimpleGraph W402.LongestPath W402.LongestPath.Fixed
open W402.LongestPath.Fixed.BlockPlanData

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H3_R1.H1 := by
  intro X _ K _ a b bound _ _ _ floor exceptional separated near independent xs simple chain maximal eq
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
  have maxN : ∀ ys : List X, ys.Nodup → ys.IsChain K.Adj → ys.length ≤ 17 := by
    simpa only [eq] using maximal
  have realN : Nonempty (((PackedBoard.pack (pathDiagram 17)).diagram).Real K.Adj (fun v => K.degree v)) := by
    rw [← eq]
    exact PackedBoard.real_pack (simple.length_le_card.trans bound) placed
  exact segmented_order17 K rules maxN realN
