import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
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
  opPrefix : Nat
  oldPrefix : Nat
  mapPrefix : Nat
  pathPrefix : Nat
  keepPrefix : Nat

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

/-- Decode an eight-bit prefix in one lookup. Entries encode the raw tree
    branch in the low nine bits and the number of consumed bits above it.
    If the prefix ends at an internal node, use the original decoder. -/
def Packet.fastSymbol (p : Packet) (tree table offset : Nat) : Nat × Nat :=
  let entry := digit 16 table (p.window offset 8)
  let branch := entry % 512
  let used := entry / 512
  if branch < 128 then (branch, offset + used)
  else p.symbol tree 24 (offset + used) (branch - 128)

def Packet.natural (p : Packet) (tree table offset : Nat) : Nat × Nat :=
  let (width, next) := p.fastSymbol tree table offset
  (2^width + p.window next width - 1, next + width)

/-- Read a common literal directly or a Huffman-coded magnitude above the cutoff. -/
def Packet.field (p : Packet) (tree table cutoff offset : Nat) : Nat × Nat :=
  let (tag, next) := p.fastSymbol tree table offset
  if tag < cutoff then (tag, next) else
    let width := tag-cutoff
    (cutoff + 2^width + p.window next width - 1, next+width)

private def Packet.rank (p : Packet) (offset : Nat) : Nat × Nat :=
  let (tag,next) := p.fastSymbol p.mapTree p.mapPrefix offset
  if tag < 8 then (digit 12 p.commonRanks tag, next) else
    let width := tag-8
    (2^width + p.window next width - 1, next+width)

def Packet.codes (p : Packet) : Nat → Nat → List Nat × Nat
  | 0, i => ([],i)
  | n+1, i =>
    let (x,j) := p.field p.pathTree p.pathPrefix 24 i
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

/-- The opcode tree uses nine-bit branches; ordinary trees use eight. -/
private def Packet.fastOpcode (p : Packet) (offset : Nat) : Nat × Nat :=
  let entry := digit 16 p.opPrefix (p.window offset 8)
  let branch := entry % 512
  let used := entry / 512
  if branch < 256 then (branch, offset + used)
  else p.opcode 24 (offset + used) (branch - 256)

def Packet.destination (p : Packet) (_position offset : Nat) : Option Nat :=
  let (tag,j) := p.fastOpcode offset
  if 128 ≤ tag then none else if copyInstruction tag then none else some (p.natural p.keepTree p.keepPrefix j).1

def Packet.step (p : Packet) (_position offset : Nat) : Step × Nat :=
  let (tag,j) := p.fastOpcode offset
  let op := tag%128
  if copyInstruction op then
    let (slot,k) := p.field p.oldTree p.oldPrefix 96 j
    if op = 23 then (.copy slot 0, k)
    else if op = 24 then (.copy slot 1, k)
    else if 104 ≤ op then (.copy slot (3+4*(op-104)), k)
    else if 96 ≤ op then (.copy slot (2+2*(op-96)), k)
    else
      let (rank,after) := p.rank k
      let image := if op = 25 then 2+2*rank else if op = 47 then 3+4*rank else 5+4*rank
      (.copy slot image, after)
  else
    let k := if 128 ≤ tag then j else (p.natural p.keepTree p.keepPrefix j).2
    if 75 ≤ op then (.pivot (op-75) [0], k)
    else if 50 ≤ op then
      let (count,h) := p.field p.pathTree p.pathPrefix 24 k
      let (routes,after) := p.codes count h
      (.pivot (op-50) routes, after)
    else if 26 ≤ op then
      let (route,after) := p.field p.pathTree p.pathPrefix 24 k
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

namespace W402.LongestPath.Fixed.P13

private def page (_i : Nat) : Nat :=
  (0xd9e7c13b6bf2c56d31f839eff4e69d987672764f4d685a07aff53dc7cfa6f4e4c3bf9392766b30f50ebe2b772d01df3f457971fa1b3e2ff2c3b8e17dffbf1afe51fedf851f9e5f16d02f7dfdbf3718ee2484919ae8371d477ff3e9fd2130ec6484919ae83d63a8b42283bdffdbfb9c786fa68c38ce1b1ba150bf0e623ff1d861ca7dd3f0b5e2c251f958065bfb1df3f109f8585d3f374a39db1110236d23afdfee635cba46545847f81dcdc495fb6e47d6428cf7fed983e1c03717f07f6dcf500f5721a6b2ff6dc87ac4a7dcfa19e2ffac8bdfd6adb8b2f07f5ab8c868af7feb57187d32a41ddeef04bcff82f7f94788b4cb68b7ce3cad0bd7f7af747fbb8715d8cb5e70ed1e0968798955a6c0170e593b7658a278d2d7be1fefe183bd10ddda09fbd56f7adb8deb1dba7bdb3ef613ff69e4db72633b2da298d6c2b56f3d61eef89255088725566e2d82186ff6597037a07f3fa19ffbc97bd06c83a87623721c9ef01c49a4b501de2492535e130b2ff5b73b33a449a07501d6524819ab24cc84f4846d5a3c7f117244bd77c8f8a289b18ac9cc4c8f13684488bf118cd79216e9ff6fa0fc444e2c9ed43b22eb59841385e40b2fc4e175647cce164271fb813696423c3f2401bb5db17c7edcae4e083312039ce559d89b471dcfb75858a67fdb01327e413986c975a2397f3647e69f95c767cc7575caef24d8df6abb63fd861b1c0473961fde213678d1a05e698d8aba6e32f883cf5eec0749a03501ddab690d34944707ef10cfc7cf5d9e0124d11a80eba434d2301da0f8844843524757c49a211baadbebb91f11a4751708d17f8b228160eb5e9d653967dcb26dfd76d6707b3c69242bf21b233e248e5be8df6b9612f2645f75999738cd7976ebc18157ebdb1e01b01d815c66b6ec67615d96b6b47d897d5b4e9b0691e291fb7be4ed0880c085c341d6bf2f605954ba771572c646d7443f9bd351bd3be6d6af46e74727bc524eff35f5e2521ea1b146929a25f5449a5135af248bf7125146b77a5f35929ee22bc5a7e771146fb88a5f758b95fe9c7b4bb2aa72fd504904294fc8c83d65f5551eaef94bfce99febbed990ee5c955afb62872e5105bfebb88a6df56ffca210a59af58f41dc140a38af72a0b747b562b7aeb63956790feaae7c2e512e6ab68fd2a2e510d5de5657b2fd678f01900040da0a36e7ecdf6d4785ca36bd54770feda8b94ce180ac6adaca5fe3c044001f3c397cccf0f85ca36f95eda020b2d645f5772fe9b3135504d4ad5eff56c0c55a5c2e97c5e2c4 <<< 872)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x3e1d4e21b65d04d0671208c39400ca95aad09f9ae7c6317cf43d3c67b38e6721007c3b3b5193c9d3a4f2753739354e097379b27ca4d19aa72687028134453399290aa21989b260a197cba5a5396280992b6935144549533653282bc9e4c6f9298648cc91c8a43208fc7a3b1c8dc6a33183145da7166b1a5af158a44e2511880c02f0f87436190b3042a13080c41e0d058240e0501, 0x1d159d0e0a1e1c139c0d0c1b9b161a189a11991998120f0110970396950994080b06049307029291908f8e8d8c8b178a898805878614858483008281, 0x70605118b020c8a04030f0e891088870100868584838281, 0x1d1c100f0c04931b1512920a911e0b90198f0d8e0806058d078c8b8a898887860285018483038281, 0x100028382038104, 0xbe0190171550680820b6051, 0x8d708d708d708d708d708d708d708d708d708d708d708d708d708d708d708d70ea30ea30e4f0e4f0c6c0c6c0c6c0c6c0e4e0e4e10d510d00ca10ca10ca10ca10e9e0e9e0e9d0e9d0e9b0e9b113f106b0e6a0e6a113e10630c530c530c530c530e4b0e4b102f113d0ca00ca00ca00ca00c4c0c4c0c4c0c4c101e113c0e9f0e9f066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600cd20cd20cd20cd20cd40cd40cd40cd40ca20ca20ca20ca20c540c540c540c540e520e520ed10ed10ccd0ccd0ccd0ccd10cf10ce0e9c0e9c107310720e700e700c570c570c570c570e500e500e4d0e4d0e220e221020101f0c6f0c6f0c6f0c6f083008300830083008300830083008300830083008300830083008300830083008170817081708170817081708170817081708170817081708170817081708170a620a620a620a620a620a620a620a62101d113b0ea40ea40c610c610c610c61061806180618061806180618061806180618061806180618061806180618061806180618061806180618061806180618061806180618061806180618061806180ad30ad30ad30ad30ad30ad30ad30ad30e550e550e210e210ccc0ccc0ccc0ccc0ad60ad60ad60ad60ad60ad60ad60ad60a690a690a690a690a690a690a690a69, 0xa030a030a030a030a030a030a030a030c1a0c1a0c1a0c1a0c180c180c180c180e1c0e1c0e130e130c110c110c110c110a090a090a090a090a090a090a090a09109d100e0e0d0e0d0c190c190c190c190a080a080a080a080a080a080a080a080a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a060a060a060a060a060a060a060a06060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050a040a040a040a040a040a040a040a040e0c0e0c0e1b0e1b0c120c120c120c120a070a070a070a070a070a070a070a070a020a020a020a020a020a020a020a0208170817081708170817081708170817081708170817081708170817081708170c0f0c0f0c0f0c0f0c010c010c010c010c100c100c100c10100a101e0e160e16061406140614061406140614061406140614061406140614061406140614061406140614061406140614061406140614061406140614061406140614061406140400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400, 0x60f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060f060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e0a070a070a070a070a070a070a070a070a060a060a060a060a060a060a060a06080208020802080208020802080208020802080208020802080208020802080206100610061006100610061006100610061006100610061006100610061006100610061006100610061006100610061006100610061006100610061006100610080c080c080c080c080c080c080c080c080c080c080c080c080c080c080c080c0a050a050a050a050a050a050a050a050a110a110a110a110a110a110a110a11080408040804080408040804080408040804080408040804080408040804080408030803080308030803080308030803080308030803080308030803080308030601060106010601060106010601060106010601060106010601060106010601060106010601060106010601060106010601060106010601060106010601060106000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600, 0x40104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040108070807080708070807080708070807080708070807080708070807080708070a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0e1d0e1d0e1c0e1c0c1b0c1b0c1b0c1b0a190a190a190a190a190a190a190a190c150c150c150c150c120c120c120c120a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0e100e100e0f0e0f0c0a0c0a0c0a0c0a060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020a080a080a080a080a080a080a080a080a060a060a060a060a060a060a060a060a050a050a050a050a050a050a050a050e0c0e0c0e040e040c1e0c1e0c1e0c1e0403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403, 0x602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060208010801080108010801080108010801080108010801080108010801080108010800080008000800080008000800080008000800080008000800080008000800040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040302040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0x3700e7477d7bdd0eea1f3f39faa93353bd3be5671ddae4bbcbab6798ed42d9300f9f9cfd5498b9a9de9df2b1738ecbbcbaf03d011a08ebb506a1e064c1f381d7a61c1ceebefc8ff8ef730c66baebaf7245207b7695db552d528e27b751b3da53c539fe3d117490ff81c5ce116d51dec787519fc07becb3db1e9c7ede7114ccf6ed914d8f47c9ee65bda06b4e92616b7ed008d3ebd6dd5a3e7a5ef9a5bfbb0237217787411eba8718f3af312a4cc9c2386acb623b8c65a5c0b9eaafe1f30730aa4cb4e09c25667b2b12dbd704f2b97a94b7bc6c75efee42dbf72d40f695db6500ca417e43e80f09f5113ee2250eaccf763be02fed91ed7da0b7aff066cc13f5a2651639a42c5cd7a85733d973d426f984e0ae716b5b8fdfb75ea2d044effb98f51ff50aa488af77a795c8a344e05e9f3728a497ef5f77dc6ca97e5a730c5957bbb3ce8a44f7306d9df03e29b56c08c9242b123a9b51c78fd448894f6ed891d1ae72302370a0e25caf19c11b3e35b7da561da0a525b7404f8ef1143fb7af8c2544954e46a7692087bc7e396e913bf1e8e67664e27c7ce925ef6b7f4bf8f6d975ecaf7a5dc0e0fff1f3bd95e5e972fcf9df63ac8f2f4df6f9a23e71332ba8bfccde01aa27c7de01adbbe467f8f94147ebede5446bfe688f9c4cfce1cd30a18ab7a906f52dfb6e91028367abb8f5208a1ba282235ebbf8e70e2f86175a410b66fbb54db92900be1c72d61abebaedc9ac2d143f470fbac2d916ee2150b48571cad21d85cf45b374f6deb370a44fb9a0ee887d75d0f5b2c756bf44a1eb658ead4fd44373ea44fa1f61ff6f684483f5faeb4369c0d6fd7d110ddffff3437669d7d535ffcd1f9875bcd40da48d95a37d6a3a9a2fa46a940258c99de4067d5a86c264cf8723b2a8cadf49d196fd3dae87e9ee1a678fa5b87fd48f5ed387b8cfdafd6b161221ebdda1bdfbe2967d6f0b8fffcc05642a63d55ebbde526d1b8db6f4e6a5edd1d2a4fc9c47b8fde64bc9fb6a487e64bc9c242b7b5e0bdeac6f184e1304d2bc6f1775d987215de1f14cd2a689c5bbf14fa9d927c7cd29fcc218758c3561a9d01fd6bc696651d5ba1759b0c963d488a91cc8724683dce6a581256cbf70e4cfd3eacfabcb51b83813fd3ea5a3d5ce670c3dce6958125446ee1c3b7af95befa8bf118189cf5a5d697055bebf42b5ed79c2a7e176e154d7f330ec7015ab2d99c170998a8da8446c9dc392b295f16c6e0f4fd80c570e07830c27f5b57935b5bae8511f83e3ff651b52cac6e1474b070714388ffa6d7a9a229fa78b70c05fa4e3fdb657f007704ef4a3a59ca5d7b36c7d06306d962f1b0bb28da1e141bf99ba3ef60730067f9374d75ddb34e93c8897e09c6915470f0b11c6466e45fec67d96910cf7b765de864d555573ed573539db508baacdbbd23508f70b5747d5c1e7eae1d6fd03 (0xe896a277daf0224fa77b74747a531493581113a1abffb51c51c335832e65f12f811f40b094d2e58daf7d2b975897d76e9bcd614d8bf109cf66d7bbb2cde4afbbe8997569d5fa91aaaa7404c82ee36c3de14f24db13a16563b8a16743e31b839cee73c458133755ba73b99326107387faf8985f2990f739e22c099cee64c9859aeb127f4dcd62c52e1c57f97009801388be2ee4e6e5f0dca6c6f535f5f4a3e4c2edb03e99722f4fd95d60cc9871fd1ecafdc117007bcd9c031bb88bcc63bb8f3d9a101453c8025c7c56377e2c3007d73db8a7d2227ec53261447e9dae733261b9c7fcb9657f007b216d0a2e79dbbdb5a9cd3fd2e39541ddca009d87c4306ee73305dd5a87c43d8d30c980e74990df8fea6f0f879331abe41f0f2370071617228feda111e46e00cd32674cc13c8025a44457afadf5d68cc8cd0ca6672d5191403b2ee3c740d082b1bd3eeadd50ed5390ff0b3b56ca03ae864226c3932e3230bc3a8edf138cbefa7553bc3991902df575cdaa1f998af285c1828e259bc805ece5638abe8624b6b6d89476ce4e3bc58d84eb85bafa72b2bbb5f4ec32ec640accbdd216fa55a8c72b272e5e4114c5a982c164d4ceaed3d5580026df334ee6feae8aea35898317b0d0e73573b99f9f930838a7cc29e8ef3787fe1a7d13f8be2f2617fb9fcf13c86fe7c0aec8e17b585ba4667eff8511f86439de7f9f2739fe7fe7e03ce90c63590d03a687dfa84791c4574bdc68fc0e387f3c0f818c7dea0052fb391f86aed2a66d098f4a3dfbd18fbf9e49e9df527582cfa76d3f405b47cd1f7a20eddbf93cb18d98c72613e4227fcc39e84d83b5eca5c985fedcd30e9f74d4bf6a65581c75f127dfd2e5320ed65d55f1cfa3ff25d8b7533fc37ff5f24ff3e6564c3285429138558d52afa63cd8bf4ce9cc8c6271e99f2ee48a2ccaaeab124a62e6916d76654553624ba4f90bb31353328021774a9daf6dde80dcdeb3a785edd7acfa63b9dcacfc0778a51dc2b1527dd5b5455f5570c39b42dcb848dec4ce007037f8bc213e56567fc256560c758f62613c0489f9f2b19cee567e12a7c1d57f9f8ce56175b66e7e416229a3a8ad3eeac2a2aa02ec803d57e49f8e6772b3f24492a2621494fe49f959f7636e6d9a37028168e22b4fba9da8aaeb55c80a75bf35c7319cacfc9153b3e48603a0532368f23bc5703774dcde6ffbd53a7a7614fa71d1e06c8e45e3d1645c174 <<< 1216))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0xe21b3a1c0dc670fd184ad63ad1689432b32e841ea0d01a47334148a023298727e51268be7ccc2a4f5a0cd521acd53c9dce93821278883b395318e704e9b89040cf3912daf369aa94c53499cc99c6998cc146a097cb944612c4b5aad12627cde55964ada92a69a7937299449e4d259248e45214ec823f1e8ea86391b3646a33186c45e2c1818456291389446210f0bc3a1b0c8598215098441e0d058240e0501, 0x1c28212026a71a1524a603220801a5a4141b0f2725a31f1e2305a21d04a1160c19a0109f0b09179e9d9c0d9b9a99119897960e951894020793120a9291908f138e8d8c8b8a8988068786858483008281, 0x110c0d8c040302070605008b8a8901880e87868584830f108281, 0xf0a140b1f1a11951c0e941e0493920905910d90198f1d1b8e15088d8c8b8a89880302878607018584838281, 0x1000284830582038104, 0xcf08005808f08c05f0c4057, 0x8d808d808d808d808d808d808d808d808d808d808d808d808d808d808d808d80cd70cd70cd70cd71142101e0ecc0ecc0e540e54114111400ca50ca50ca50ca50c620c620c620c620ed00ed00ecd0ecd0ea40ea40e6b0e6b0e6a0e6a10d21073081808180818081808180818081808180818081808180818081808180818081808300830083008300830083008300830083008300830083008300830083008300cce0cce0cce0cce0c690c690c690c6910681052105010230e9c0e9c0e210e21066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600ca30ca30ca30ca30ca00ca00ca00ca00e4f0e4f0e220e220e1d0e1d1053101c0a9d0a9d0a9d0a9d0a9d0a9d0a9d0a9d0ca20ca20ca20ca20c610c610c610c610c580c580c580c580ea60ea60e630e630cd50cd50cd50cd50cd10cd10cd10cd10c4c0c4c0c4c0c4c0c9f0c9f0c9f0c9f0aa10aa10aa10aa10aa10aa10aa10aa10c6f0c6f0c6f0c6f0c550c550c550c55113f10510e4e0e4e104d102f0e240e240a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c0cd40cd40cd40cd40e200e200ecf0ecf08170817081708170817081708170817081708170817081708170817081708170cd30cd30cd30cd30c9e0c9e0c9e0c9e0c9b0c9b0c9b0c9b0e720e720e4b0e4b, 0x80a080a080a080a080a080a080a080a080a080a080a080a080a080a080a080a0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0c230c230c230c230c050c050c050c050e030e030e220e220c1d0c1d0c1d0c1d0c040c040c040c040e080e080e010e010a110a110a110a110a110a110a110a110c160c160c160c160c0c0c0c0c0c0c0c0c190c190c190c19102610a7101a10150c100c100c100c100e140e140e1b0e1b0813081308130813081308130813081308130813081308130813081308130813060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0c0b0c0b0c0b0c0b0c090c090c090c090a180a180a180a180a180a180a180a180c170c170c170c170e0f0e0f0e270e270a020a020a020a020a020a020a020a020a070a070a070a070a070a070a070a070e250e25102410a60e1f0e1f0e1e0e1e0a120a120a120a120a120a120a120a120400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400, 0x60e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e08000800080008000800080008000800080008000800080008000800080008000a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0c110c110c110c110c0c0c0c0c0c0c0c0a040a040a040a040a040a040a040a040a030a030a030a030a030a030a030a030a020a020a020a020a020a020a020a020a070a070a070a070a070a070a070a0708010801080108010801080108010801080108010801080108010801080108010a060a060a060a060a060a060a060a060a050a050a050a050a050a050a050a05040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f0410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410, 0x40104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040108080808080808080808080808080808080808080808080808080808080808080a050a050a050a050a050a050a050a050c1c0c1c0c1c0c1c0c0e0c0e0c0e0c0e06030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0e140e140e0b0e0b0c1e0c1e0c1e0c1e0a190a190a190a190a190a190a190a190c040c040c040c040e1f0e1f0e1a0e1a0a1d0a1d0a1d0a1d0a1d0a1d0a1d0a1d0a1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b0e110e11100f100a0c090c090c090c090a150a150a150a150a150a150a150a1506070607060706070607060706070607060706070607060706070607060706070607060706070607060706070607060706070607060706070607060706070607, 0x8020802080208020802080208020802080208020802080208020802080208020a010a010a010a010a010a010a010a010a000a000a000a000a000a000a000a0006050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040304030403040302040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 2 (branch 1 0xe17c3848e78853358c3293fa5067308b1273e8ae7e67e34779c5f34f9a887be8ac71a37d19ee326c0b37350e3f9af49b778fc5f4991e0d2474b9fc486dba3e65e33455ef99fcd0e1ebd7c54e3371a1c7a0a845ebf9be3493866c3cd171cc3cfe40cd876f800bdefb2fc21cd6484119ba33597b3701cc04ae84ce670349fc496d87674426534ca9b715822c61c2a69f5c22c5b1a3ef5a5384d4b0667e1a0938d03ebe6e8858fded3efda9cda29d05fea615355d421cdb00d6becf3a2ca2e34b43e75d6d291585aab4df68cead9575365d932dbb5ca0e11569b0de14d2800d2c466e0fbdfbda7d1f6a753956d2c82a33b54614eb79e0a94b6400f002c5562651a9d32ca9a1d3f1ce09a61d4ccedc7232b8ab79c805509a6876a1c9310e71c297a10f24859b4e92c5f26f2721e9c97c4857d389d7471744b22e8ad3ef7bb8070a3e49c4b17c9bc9dc3df692f89789dc7b92c8fbdf69a1308509997f1dfbb6a778850b3fd075a3a0fad3b65c3d42c3339613acc9a708a438579937ae114ca6fa850df7b0f7ed0d357f8b09863aa253800610943e4950915e94ea0ce5d90371a8f30d384db024f9f08cfde9203780e93fdf37846650cd7244309519b82627702bb6ba0d0d0bbd23ed7a23e8661ba1ceb98c3de908e704655acd5b08dd0a375d22fbdb5fccd936bedaa871926a0246f7c47df68686cd0dc2332a15a4f6787d27bec13d2f2b4761198f93c19b9077b82f80e7eb5b88476cad859f3eb68f47d6e5109b585b9435c14ab9f78308e7c40cc9e361c94bff8329f92eb6347dfcc169ee6e2eb4d91782cf83141d18e7a8cf54e553f8e6e39dc5e48bc166fe3950d2f4ee66fa57b5c6b427b93c52c03846d0285080b3721a3db3b860be1899713354e753f8e8e3a5c59ae13f22f2fffb86e1ae0c1a6559998f738cf7899973845c2cda65e1f1a11efb52e8823c54cfc3e343ecb3ee72fc1a65830e8b91eff9a106e312f2c09f30f06e7e0dc2851a3c90b3e587d7db794d19837dce5c37aeacf24648a787d7dbbca2d58f506042295fa8f4bcf5d2b3d2f189c15be0d05ffb0b72d1fd964eff74e95fc8bfa7fc1a21bf8a59f8ef5c384db18e60c9b5433fad80167a1cdf6d8d63ab1a76dd0cb7f830470a39f3de994dd536cc384dfb9258d3b74cfc83defaa47ce0adedb67b84694e1f54b2c3e846659639e0b0ca9c306e24382c382adb62e09182af0f32afe0fa237c170b1f823f872f82f3f07c346f3b8bc13fdf054d2c577ffc1c98aabe7bf9b84b4b7c12df5cb0fafb6c308ccb0970ba704da91f921ebe487af3dcb7244ca286dbc13fb75f5f98c2b6956b71a563f0599de60b1f82d352f5e227965ca132f57dafa22cb50c954cbb7b36a7647415b207cd9947cfebf0581540a44a67c083801f52ec137be0e4c56184c0dc911eea0f5f04ba94407de58e2509 0x156d5d3dedbde74da30b7d6e382bbbd7047dd8609120ce09156fcda44d9c01224073c3ee8576782455d23d17dd86cad48bf37d9266fcae48bec933756c8c98fb2fb392d6478c147a995ebe2452aaeab4d0069104041c91f5077cd400ef2966321873de9131b47b9233519ac7a947f601f7a4308d79229447a3d962dc6a6e54fd6e1d8375381f2acef80ab1ed7c8ec7a846ca95abe4e3e3d8077abe2b2c32ab671b6639831f41f38f2aab38f57cda55ac707e6fd919512ae3d5f1b2946a0154ab3bce7efa28ed95d37c0b6cd46fe91cf8f7103b9c88e263debec1bef8639c76b48aa55df4b7c0a3b1ef2c67d8f7b15acd63bbe18ce5c7bd895e38ee5da98c7cb9b31c72afb01f7129de70a8afab7ec6d9a8dbcb1af8b85b5f20b2aea85cba55d50b31f561b1b3b06d2e55d50b9a45f39e23c7fd38ffec6a02cc67aa1162ab4a2e8700c6d692458fcc07ddf53292786b66866a02cc67aa1156945d0e010cd6c2455b5b1809bfe0fcfe38cc03514506a3245d3c411b229a94e0914d04e60db3c66494d010f39dc049b2f8794f8cd1a1e69b0ef2f7e4f6b7448a7c9c000be0c3e7cc01cfd601f14f932d2e022c4f298b346879a6c3bcbdc67b5e002298ce002c46189cfd6760f14c5cf82700cee3310df14809438cf6de04053e0a88d5c63a0be25fc4436631629bf118f1c060c72f9e7463a1d5fcd3817c4b96dca897c1f5299fe8086bcff0ae2fbffa5adbff371ed9a312fcd93bea142be6e397e9feafb58458cdc7bf2e63a2ccde731f5eb9cd73859a9e70ba76ce174a3b6799691931788e065cedc47b0e2a5e717645f525a32137a0e78d8a83307cef0234d7d8d2234fc44e9fd47788af1d3a7cecfaf1deb6dd1f1936b818fb337dd452ccde4e3d47a9ce0c7d9ea2d2fbc7024e018fb337d1f3010603bed735d9102ec546f3c49c92fc733d3fecfff5d3fcd930f5b3a8001704b19ef53357f8bb6571261dea6db355b28c4763ea1cd2ab691f04c7862c9d7a24e10ce5062c993bec3ffce615c9f35022b91a89b3c3164ebcdc4f03dc0c7d99ac33d91c080cb818fb3359f63dc837c70863ecccefa8fe6c495e2e0c7d99a8027cd66431f673624066e81cc6c16d80b6caa63ecf2ad21accfa579b1ababe29945ac7f6d79f30f779ee79a35692d769295dc7732164af4e5abe734586186387389e7138f0e6ffaf2bf149914cc2b281d674b68c332ea0eb447ba4d5278ee6e33d5ba1b168cf4ad17307504e35de8627623fce0eaa50fec803aef5d8272cb861899884a29c6b971e736a561c7395a7bc457e7e9e5e9cc9c53f163ce44e35cfc1fe527d38bd39939c4e35cf55fc24d9244832be86dfb0f4313b11fe70143fb2807f78278b4a1899884a3abd82e3c9f52b0e398ad3d5c57f7e9e5bb7b28a66583f6fd83f07f0bbf4e2ddbd94e6dfb07aaf5aeec613e1) (branch 3 0x49f4a66adfd9feef767f39e293e9221facf42e347e0967bfbcc590f1726a5adfb5eec2feaf4fcef095182ba54e2a5d87a25a4f53a7ecd6fad623462b8e271fec137d25957b81d3b3e732ccf4aacd71e9c5ce2c16695b32754e0267ae92cab41cfdb964a2fa79bdd398b8583c778b165e9c6f2ce70770ee7dc960b35959537e1f8cba72f366ee725954f59fa71cae2e167634cbc1dacd1730e687e92ceac1a0f7cc56ffd2db6055d21677fd8ef832fdfd92fed16feb97bfc10ecfec9c3f58d3440cb06a2b8a5b3f5ff62b9673069eed49a1aed91f4fbc840efb2d4754b76778d10e17e3c092c8b4170bff8358c5d93991fa4b6ad69b1f2dd89bf967135556bc5677b6434d9091356684d0df35675d9477db52a9cfc1d601259d5b3a69935b2b553ab72a9ceee53ba7bcec120c99872b8d769acef799ef7dabb32df97093e34a6ae4972581e5e572b179d359086ffa9327d15c7ffdaaa1b656d9bf2d12179d7e80ad59fd9f032c496e6ad953a7833e96d504c5901665d1f9d9e95a7772b8e51fa695dab89a9efe4beacb3a6daed4e6015c4d5da9eff1fa59d6b087e5da6afe2ccc03c5dbf8b03c5dd9a7e7d9bc2fcfe3467e70c5c8bb5737f530b3bc26ac89f0592f3ae7285969ecaffdb68b732db85545da6ab3b398b8b924f33a826b8f0b31b1054e7bf1c5b39dfbf6f94766f398cfdbc238cd34ba9b9b31aeff225ea3fff3a4ea356f4fff893d82e26bdc72dff62ee4ae0a20c1a18d6e9ef2f2c5f0e6b440aed26ca4830695b796962f8735fa057767168306959f5aa7ce5b67182b4176dfb4456c32afc235f3714b9673364de4eebaca6a314cd1fd17ff4ab89ef06b3c1856287eb21405a6376dca55d1a73bb9454dc6410cf8fee124bfe478c262483f8f27ff04d5ee5724881e758a5e61827f5bfcdaca26ff38863c48461856ff652336a8008b159a3c1b726d61c41b72c2c79c006d6e6cb47fec59bd69d247009f9ad2c733f4170d69dadccb29713feffacd035a4893d14c483f36b0e2a035a6db5ff3f39e8e63593d15ab04b918b5d319d7eaaf08a8fc49df4dbc37b1452227627fc4bf8949adffd787ec1fe0d7fedc3ce19542df4750ec83c3aebe56ba2ff63c7c114b0553db37fccf7df5650c7340772c32a296926afd9c4dec8ab2372f4f37a4960f497deb2f4b972c44cbe18a62840c0e69edea3a2afdbe967b389a2fa793960f7de97e972e59a7999b09fdf476c9d6ae592809a22b93f940172e585c97647d8e2d8e357e7fae6cfcefc9fb29e3acd8fc6b81d6ddbada07a5cb3d3132074677c91fda0f7cfb266752efa7af3e972e59aa9eb4ca0b362269c3f7fbb1969ec3fd2e5cb25852ddccb3dcb27e1b1f83d973c1c462f2f4f66ca0fbf8bff9d01d7cbbb0362ac77c772e595a9f0fab36af11b113dfcc886143b94aba3969d72c77c19375aa (branch 4 0xdae59ec6f87e77ecb0fd342e0b27e1f8488883669b4d35cb1aed33db283e994da9502b53cef6018b50063cc5e543b9564e835e94890ee1df1f6aacb32e543f40550a83bbf6b796ccdcb3afac81fa856fa867da69ac14ddcb4c959c7a009f6ac4fb99efeb9975ab3327dcb9656bbc8ee7216c4484fb63293e1566cc46cf6597f326fd3d9b545b50b622622559545f954b9630da3e7d23ffb50750d984aafb51892a31257efbde39a437234e7bd5fe32c0fb972778b9669a0ccf8468ab286944acdfa8c68635d2d1b6ffb1ad3f9eba4a36696bac323e8de280b9bd47de79ae752fdd9af6bea260d8ef2f0a4d9f1644f7ced4fbd887e46bd32e0f1172cc0f0e57c4163bba69e6fdf1dcb5f81662df5ad01de1de3d3c0f701795b149be4d0b082221e1b32582d79f11387093af1530124ba842e7c2aa213d95ce31a920fe30a9cf91557621f7a4e465177cef59f621eb5f53cafcae90eed6e861c9f0a334e48f63a8feee548d86f199a457ecc0c3dc3bc13f55f0ef04b124d9113c815f7875313ad786a06ea04aefb6ea1b7d67f989357c1becc0634ebb8270c2a1fbd270e83393327fec78f17054669f7b66596e598678262ac0dc3d2f6f6e588f03c7ef490fdd8e4fcfdae630d8e7b9632d861fbd243d5956f6e59bbe6e0ebdd34dba83b2b5a67f7762ef47699231384a4a6c87be7ddabb2d583772966f8cfd4b233c3f7a51abb72c77c197dabbe97b72cf41576f6cbdf2c15eaed597b60abb565edcb3aab22e5458051f76aed512b7b965abb7b5addfeea3596b29673e6776c57eea43753311220699fa417374ec96ea8606c55f59df64e449eea3c073c314c815cbe94965cc3754a2513c9930257ba8c97bae9bd9372fa84bf27f085a5f4b8fd7cb3aa784172cafbe52d10487718e4c61a3bf55dc28dde61bc22195877509897cc789e0b05b4ad52be4f0d74462b3d92df5169e6ef92ecd1e38bfef8bbba7bdaf179f04575522bacc30c1387dbdb962d52a590c57ffe073ff54d873edfddabda8afd4abef6e59bbed9e61d5824c8c30da39bddb34a9cd1f86d1c5bae2f697bda9a7fce0cb6c8dff2ec4522d5a7b2f6cdf11f83441b3ecbdb0a9bb0d9558ec37edb2af671de3f7b3ddab4abbeededcde44f1c3f7bbeeded9b1f7ed3b832055dbda8b00fdecf76aed597b73733fd0fdeed597b7377fdf1323b5f7ab9ac37e9b0dda2aa6f4fe229254de9597c8f118aad455edcdaf842d2fa5e3e6337fa94572709fcf39655f595762af1342f12d51fd46bb6fdad1582d517436fe193232657f1c298030659559747b3d3d9ed3d678f953acf4c5c064b05a9ba9331f7ceacb5e1d5e3ee962236c7ee3110cb2207b3b83cae7bd9ecaac7972a8f66137ce32ab3b52d974b96750ebfef7df7b5f3486de686e9b46929f157a35f1f8d3dbedaed9e6d86b367c55eb51d4 (0x3796b0e8d6e32e562d544cba5edc0a974b30661b849c84cba6b3db62928428b552d912f5cb153875450a898ae1b72d974b1516a19dd04c4eb759b4f69e6f6414eb75d39004eba59a1acba64654b75b2f6cbdef5f6df54efbcd21af1a1b46cc556517b1a7b7db5d2e3585f9f84216aa5d2f42152e9660ec370962de1ce785aa9762dd6cba5ed8beaa288feba0b6ec5bae966e7ed9ed3d7b73be1d69d57bd3bef3486bc686c3525f153874b8145b7cedd6cba5edc55a62d510145b6eba5ef6ef5af7f77ff50efa14be76cbdb99468bc6f9dd8b65d2f6e1bf385c8f4f67bbed0af82b6caed5ddefcea3dcbabebbb63bcfb740 <<< 6264))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0xca64659f4ec7433d503677a9d4aa2570c9e8f3506b94c974fa7534ea702c1469854138989c2369d2c9e4ca50789a5210524a01c359ce91471207e8c713451688cd2ad0e849f2b5059d4067a6cdf3f693454e1d9f331a93d4e4f04225111a85f3b684e8e4639c9ba709d314de6d3551166686199cc94131524c14b2f4f4ba5ad6534b2572a6aa8cd3299449e4d250bc92472290c823f1e8ea84d91c8dc6a33188bb622d1518450311389446210f87436190b85426106083b660d058240e0501, 0x3435312e2db43218b322211917b22c3330b127231b0126b0af1206ae022a20141009ad2928ac2b2fabaa03a91ca8a725240e081f15a6a5a40ba3a20d0ca11d0f1104a09f9e9d9c9b9a9998079713961a16951e9493920a91908f8e8d8c8b8a8988058786858483008281, 0xc0b128e03028d05040d06078c8b8a008901880e1087861185840f838281, 0x17120c139c209b1a9a100a14991f11980f06970b09961e1b04950e9493920d91191d90158f1c8e078d8c088b8a05890388870286850184838281, 0x1000284038305828104, 0x1890960d202809905d05a14a, 0x104e10230ecd0ecd0c9d0c9d0c9d0c9d0c620c620c620c620e550e5510d3114b0a170a170a170a170a170a170a170a17104f104c0e9f0e9f0e560e56114a101e08300830083008300830083008300830083008300830083008300830083008300ca20ca20ca20ca20c590c590c590c590ece0ece104d10520c610c610c610c6108180818081808180818081808180818081808180818081808180818081808180ecf0ecf0e9b0e9b0e6f0e6f102011490ca00ca00ca00ca00ed20ed20ed10ed10ca40ca40ca40ca40ea70ea70e1d0e1d0ca50ca50ca50ca51050101c0ecc0ecc0c9e0c9e0c9e0c9e0ed40ed4106b10730aa10aa10aa10aa10aa10aa10aa10aa10a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c0e9c0e9c114811470cd60cd60cd60cd60ca60ca60ca60ca60e210e210e250e250e220e220e6a0e6a0e2f0e2f1024101f066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600cd50cd50cd50cd50ca30ca30ca30ca30c690c690c690c690ed00ed0114610710e720e720e630e63106811450e6e0e6e0ad80ad80ad80ad80ad80ad80ad80ad806d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d906d9, 0xe270e270e230e230e1b0e1b0e010e010c030c030c030c030e260e2610b310220c1c0c1c0c1c0c1c102110190e120e120e060e06101710b20c250c250c250c25080a080a080a080a080a080a080a080a080a080a080a080a080a080a080a080a0c240c240c240c240c0e0c0e0c0e0c0e0c080c080c080c080c1f0c1f0c1f0c1f0c150c150c150c150e020e020e2a0e2a0e200e200e140e140e100e100e090e090c0b0c0b0c0b0c0b102c10330e290e290a070a070a070a070a070a070a070a07060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050605060506050e280e28103010b10c0d0c0d0c0d0c0d0a130a130a130a130a130a130a130a130c0c0c0c0c0c0c0c0e2b0e2b0e2f0e2f0a1a0a1a0a1a0a1a0a1a0a1a0a1a0a1a0a160a160a160a160a160a160a160a160c1d0c1d0c1d0c1d0c0f0c0f0c0f0c0f0a1e0a1e0a1e0a1e0a1e0a1e0a1e0a1e0c110c110c110c110c040c040c040c040400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400, 0xa030a030a030a030a030a030a030a030a020a020a020a020a020a020a020a020c120c120c120c120e0c0e0c0e0b0e0b0a050a050a050a050a050a050a050a05060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e061006100610061006100610061006100610061006100610061006100610061006100610061006100610061006100610061006100610061006100610061006100a040a040a040a040a040a040a040a040a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0800080008000800080008000800080008000800080008000800080008000800040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f0a060a060a060a060a060a060a060a060a070a070a070a070a070a070a070a07080108010801080108010801080108010801080108010801080108010801080106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611, 0xe0a0e0a0e140e140c0b0c0b0c0b0c0b0c090c090c090c09109b101a0e1f0e1f08070807080708070807080708070807080708070807080708070807080708070603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060304010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0c1e0c1e0c1e0c1e0c1b0c1b0c1b0c1b0a190a190a190a190a190a190a190a190a1d0a1d0a1d0a1d0a1d0a1d0a1d0a1d08080808080808080808080808080808080808080808080808080808080808080c040c040c040c040e110e11109a10100a150a150a150a150a150a150a150a15060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020c0e0c0e0c0e0c0e0e0f0e0f0e060e060a1c0a1c0a1c0a1c0a1c0a1c0a1c0a1c0805080508050805080508050805080508050805080508050805080508050805, 0x4050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060308020802080208020802080208020802080208020802080208020802080208020a010a010a010a010a010a010a010a010a000a000a000a000a000a000a000a0002040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204020402040204⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 3 (branch 1 0xd6a65c1af143c68d6461a5a2f378d73d9f69446d74d08aa32d2bcfdf967cf7b1e7e8c6b609b09daaf3b84de560174497c6902471d321cb139ca5f2f4acf867c769f410ee3dd455fdeff6badaf1545866a37dc84e6a3ea2c3b2f68afa749dfbfda3a6e3f70b7c9b0eeedf6fecb82b0eecd8ee184810c265d26f39c4d055313a543fa7567bdfae209b252f96c2acef67c75bf4f42cc7ba0aa3bf6bc54cccdb8f69ddb7f4e98ea5bdf3bb2a65b0b7eeff454bc844d73b5cf7387ecafede4bce68845173cafa4e8e5428f7fb2cf1f2008ffb49a8523cd15e545722542be889545e7ef1f88a985050e62a324aa6fb1df6a4ea4ea9bbcdf69cafbb4c34fc8d6858b0a4b1d49d49d5377da72da49d1ed185ce70a15484c2a29ad7207e756476886b2f90a254ed867b51545d95f2348bd5ed489d617f589ad935395f26b6fe02ccfe6453dcad9fef833da8bb2be64093f954c953caf98d31615146a9b435d8a6171483fd2f1387ff6ddba97200845c34c186258cec8ecdbaa5ecb757be46163278859cb9fc22f9cacbf2be4cf68fa1a4a3d326199460baa82b1578efed0ad823496bd64020452ddd515008d42fedb2d9ba25bbbd1a2fedef5b08917af97f6f399b4b2b6e5ed7aedfb222c416fd913a1542b65523d8ed14b3d2f5e02840542aa6d32f5f2a16d3254297ae54291fde8d153da57a0a856c2aa953049e34a68554965caa923f95e6d095e62f6950aa97d829d43d1939f94354914665ee8ff3e5f4aaceb028c74cab7e9e9575f653fb1df7765b8eb3e9efd0cebafb4dbbed3dd16e95f69eeddd8594309a34abceb136156c4e970f61d79ef1b8827394be5e959f593e3b4fa581dc7b12ace3af15533b9b8f76ed1533aa3ad6f746fb6d96fddd9b3154050d5222bf4d767a0a254ed16c2f54108b3d4ad9958d7a49d8167ebec7ba259fc41e9f5a57937d91f04a9a511b2c957db608a950f6e4c5d0d7392c2fd925f3af1e7e684bb14c2c751540ed0eddbb6d1bda85be95b768a1afe50f9b0d34676c76eddbe95eed0279843657ce7f322e9b0c676425a6e348ff6b2be519b262e1af74cf4e0f9fb22d7de492f25f5be185f5bd63e9afac44c6db71b726d07c13bf59c904eccbf4a61dec9fcf3e364fda2d605e3c95f16baff0eb5f634f187bbdd372bfd2c9f0a27ea8cd934efdea40f3d2ca3ef5e2d3ea77e935fe119a9dfa39215cf2c9a2b2f6a8aa7677f89bd43811332fb8113040c4998c0c4b849f4681e89f72302f35137bf265a89f1e4c8f82923aada4b29c29c337692cb434aab7ceafb49b904a12890244fe0b19a0da24246d4c650e510dc7439c41c4b743700a5484acb436f86c3cc7207f45fef7c7c14c823fd6d48ce10e1dbe01caf096e527a9fa1bfdb40df3982b7f31429f63c950780a66da9d5590d3157e6bf8244b3fb7ff195c943b71d0596f (branch 2 0x3873886f9195a879505977f6f82dff86d4287e5417ac3fc1fc5092c450f27111de070e712dd0f484afd51d977c0509cbec947c68460e12bc0d49b045f7226572331f27cc6685f04a7fd30d148518a2e6bad9d300d0fc6a86093e68f88a1922968d429a564dad48cc0b22c4e451a5e397d97439672c09134544a9663330c047329716b56f6452d1a9aa7c0473d7f8f94c0a2722cbbbd4178524112a9b97ae76f4a944ce56f4b4524a6689b4d1ad6d05234570d6f5ac5821adeb5baaeab582b7b08b699ade4c9c95114b304bfffc7ba8660d8532fba14d25aa66f75996f853892bb5ff2ccbdcded4a576bf2ab37cad7a4ab2890d8c68f6dc835176c34670c73edd9156a54aed7f61a60eef51a669032ef7c7ffbc77b87f1d1ef9204c55161248744671975ff050affc1dffa3d8d9070a70cded4b1434ac6e47f1c5f513902a2347cbbec3c8590460aa305b1818f20a23318cef8e15bda9ca2ff644aa1c83d1b5c2b11a6d55a552ff7b69f19a5ec6805199a334169490287d08c42a06036dff1c04beeda300c4ff9999ba8e5435ff0dff2a060361c1ee5b950c6831cf343a909132795f8b61b7c267ca4b5be791997b9a40087bf9131d503649efcdddb931cb3d7f8f91a5c119be6451a5d7dd523f9529a45b2d371b7580bb723d35bb5e1e64aa36a3437169df90f57cdd7ad883f653ed33c96eaa4d93315ed607cb5af196e6dd932ef056fe3abbab73f4aa36ae1adb72dd44fa0af9f146a437b6cfd054154fceb7fe5b46472a0aa494bc72bfecd5f97b693e322b9546d54808eb4c9ffff1ea1c7292d69afbdfe72ff8e407a889f0c8272d97677c165714b94872cac3b0a44764175dc993b0a5320af694f614883f5636148855ab75a5b2fd52dd69457f6924bd415beea5c225147ca4b75a2551b54b49775a5949179f118f22f7054154cce132a5e5cb7c6445b16f8c888f177e4225e8e78a4a824760af346d57e8f749ba56e72e4556ce99e251623cd31bcdaafdcbd6196fe98abcd1bf35e787fb672df3bfaf446615e68ece5be7222bcd1d9cbd0579907510abcd1bf6ef4b7f35d54af34777a5143bf7f48af3465a4de8727aaf323ec4955b3c2b4dbbde9579a36a2a9dd3cb7cd4c54af32df27dfcadaaaddac7aaf346fd2df3bfb21a5379bf6ef488aea3d49c6a26955e77c25be74ae82dd1a1c3ee5d2daef34690bf52f5eeae1e3c6986770ffc1d279a4695ea32f394d585ff7c6116c6bdbf0ecc469bdb2a8bd52fcd25e20aa25f3bbeb561991a90dff372f88662dc89e997fc90deda898685c6af446ba540a1f58d796ec6b11c6cbe6beb11f02dcadf55bb30713c1092f3df3fd2b7cc37d1aab0238d97cd7d623e05b955bb305889e0bc48a2a5998be9558528cca8a911984452b857a46ccf4e5fe959c4f05e444446654abfdcd23bafb4d18d046cc0cae 0xe2debe0f0c3bcadf46cef995ba0bef89a30dec5e2c17d91e4d0cb1730ef261524bfdcc45c40030856ea8333e32660b5c7bc6261551f49502f58c38f91f190fbfe7ea7f1143a8f3269dd74167afe5e60a7f8bcbd1a1ff1bc811a24a0aa39b71c1b77fda495477ceaf15eabeda44f9ffe210c0ffcb5d52a8ef9e57c632ffc17db4913055137fc305ff2d7545f02f0fe7d729533e0aa3511b2bfef9fc278a987a74d2dff8be0fe7c118603c5bfeaa82716d3418cb8497db188807fd3d68d2479e4d062c720cad7c4d062c7d13546451979963e82c635e5f880735858390f395477ceaf214d19f328a9667ffa5519970657005df73fb05436a7bbb98f552366a4b3a814215dcd7aa8cf9975c23de488fa53dd544a28751e640bbee7b3e36a7bbb9b4de585362f1604afb885e59f323e94f71871fc8f36a7bbb9b49962e61de4fa53dcd90abcc8cb6e5ab4a6f354beebd746f2267c6bcac87bc2cfcb195fb10472a36c98a3223226e417233fcb5bb3e87bc2c1a544c265913b187bc2ceb1fb6e5461ac2e34d20af951137c6a7ae87060820f3620be5578725953d740f0ca6114f5d8f1ca046a7aef3059d74af9c70c094a097df9872b49d746f5c3b51593529e8fc119d1f3e33472b2851f274082a82d8b0ce2550ca33e8f3212c8b5282db90b4c828996ed4bc3f24c3621194f47501cb23dd7fe5d2d71706f72327f33fca7a27425d43c81067fbe4eb8e91a95a27a3e33a202b44f46773a174f77c9d520aa7a23ca33efdf32054d45959d97502533a3f93c83de37cf5e6a42bbce91cf44f49e73b72d2ab44f45e75e7bf505528dab4befeebe34bb3bed8af36db7c54d3a2cb8fca4d28cc53021aa7d313da850d6bd9368b9890c0f74bdb979031f6a7c083344f68bb2af35c1ece17aecbbc24451776b5f84fef4f670a0017020dd13daee05c4f6f2140837017fb874b1a99d386f3c99efcd59a79296b218ad82a67bf399b8aebeba43cc6a99d37ec379f227a2bbfa003e67b4d413824799dd0786784fcca019427cabb4f815280a9c49d050963a9c49c151d5c7533a7686e7862b6a9c496609b8ad6a674eeadf8dc8a8618ecaa7125ba99d3bfb6bad4fa0f4ab10b1e10f0de7933df9b11723218ae59efcea6e2bbfae90fe06e2c3b3c379f427b2befa201367b4db658fe0ec01733c24094be554a038536ef13e384e14dbe9e015c7c21efed97862b0e1ab33426e8f843dd5b5db9697863b0e1ab37c21ee7b5696f8be017fc3769afff46cc4b9efcecac3ef50d32ed357de0d95abc52ffbffaca0bfe15905ff646696236f5d95ff5ebb2b6083e02fb697e60967bcdf76193e82b547b4195b20402aeda7c15f9761e9b52ed567f9cacc778fc2d7f68bed70207a41741c49f482a682e04fbf3b25ed633ee825c77c596c8c315dd566e8eab65be30c776dd56c8be1f69)) (branch 5 (branch 4 0xd9a81a01715838f2c6363e9cc11d6f3d310c69f618ab5944fee9ba340a870020faab785b70c75b352da00e16d0f6d7c6b685aa040821e0e44c538e87c31444dd1de143e18e1dbbc1f0a1f978fdc0172f8b90af5a04ccf85f2c406df7ae50203ed35d58bd83d13e24d09d1b3de9048b2fa59e0f7ce83f0b2e19f13295033666befa90b7fdbc7bc00ec01342cc179316efb916805cc6078e839b26d89343b02772f7c5046a208efe526dfe18e2dbb7acb7f1f07d8b0a115e266604b3fb1ad6cb8b22e8607e3eed747c2fb80b49737927d33dad433e267ab37fecf39facb1eff26a73d724f0b3666893756536be097b00fe5335252ec3f0a802e6cb64ab2849ed0bf32d66e5d337068077c48f8d8b48d9fc7da0d0736666f6c1d09ff8099891b5119bb4cfb257715777c5b7dad0a044343735f299867de1503e64166e8866c123c655ff88e05744a0938337f3395b68250817dbf8215d18b9028f0e3df00fbb1d3a4c04a1fd60f7fcf63a053eae3e6c86e4be3aa5aa067c437ebeda7289ddfee9e6a5010d09beda71739d8df05364ad57e5b0ef8d8eda78edd215aafd7db4fb95f003b6e2c7856db4fc9b9ffe569fb0fb66b5dab571f3bde5fafb7f2f0a6afb7f2f003215abbde5fafe5e1db62571a957ebed3362657537a90fae43b8b6beb3a7ca9a5f59be585abac5c7b6f95966397db7cb2a80f6796d7e83f3432fa9124746e2818e6e28424b143f1184d9d966e7037783eff97d489b1138e6e2ba24b14271184d9cdce06ecaf8ae91b06e1fcf9f44791b83e6d7d48c0b38f88c27fc47d04c93ef76ea3fce9b4d59d6af583e9b02fa3cd37fed04d42fe802fef59f1f48d8e003fc0e1f4220324e80d5eb6766c47a1f018be3eb44b800ff9b5a85fdd8e1362317c6ffc7d23638006c5f7f98f49357d6b59f9237dbf09a31acdca28093ec9f0aee32be42af505a14c8fcc7ab0df2742fbe4a5fcda6fb07a2bce946e2f8f869c94f8d93ccb53a7e3e4fbccd5d5a033d6f8dff89f1caa9eb770423b0fc87b4db2efb07c28a417d55b58dc506aa6e27c05032faab6b4c0cd07d3e1f4597d553713efe797d557ddbc49db6322dd403713e0931e805adc8159f0539b246a7a6cebe1f4594f4cfbb59343f90ba5289ca3c95a7bb2ce934bd2ab5af09f834b6eeab178d934d97243d5a5848b77b6d4b3b99cbb33d2373a0cd7ce0fda0fae56c6136822fd85ad0906f91f831c47279ca70b5a60c792168f6fe5f6778cf3c360ca37e95754aa60d9e2f9577156104c38e137677404b3c24f9ae5f2f1b270671ff4e3f41c1e3bc773c3157db6f1c56b3aa6e8edb78cf6ec9dc9a38676edf5cc2d5662fcb436588339620cf0cb7f3aa3c29f61b06514cf1736900c26ece3d9e12b4d72f95670672df49e0f1ee4e18aea8e5f33266e8e8f0a69be3b59b3c33b76fbb608bc2cb6b 0xf596fc28da2ef3ed398ecef1c33b76f85754b50bbcf078f231ee647557c5ca365a9f7ba59bcd70b3c8eaa6cc1ddd84fb74f36578f3f4676fb22b3762ba1a15ab3441bebd7a01025f73d2e6c343f373de6fa196b1b176377135c2e770a3679fcb3ede4776132297350e8d9bb7ddbbdb4f82e6a85279a18b9f9c3b0d51b377f86a2431b713aecfacd39d2c0ab06c189f48bb09fda5e3a5586293641cdd1df2fd74aad2f0ceddbeef121d69db89fb1a26d399f7d7a767c3461a73730c364eff85aa2968d26bc1e3c314ccdd1df2c33b76f8532a62d0c9c6fb46b37d315afe51657d17262d385b77caf947ef0b2e19f096d661cc3458c380793be36bbdb5dac6d1897fb34029661f893760615f60f4f686f33efb361816a24dd22a102d7e3b4aab56bf6bcc33b76f8da5dc09a193ccfefbc52e6d32e67fb4a02716c82d586f2718b10b7b5dfa6de8aea63b3c33b76f85f2c56478676edf2f7cb3fef9dc33c7c2ba531d4c7c4e0f1cdb722f5ef66124df19ca18c2f5ef569731c1f5e7b79c31f76e973393162f89bead4c5993679179dc05c6bfcbce11fbe1d98131e71036576fbbfbdbcc06769df3886457ddba13ec05ab1596f73433c298c4f33659bb5660b5da16c9e96ac310fbee278caf507fce993da1a40f7693b76fb4f7c8c243f919e6b9b08409173d23da1ff0b9e68bc76f5af30ceddbe02bc5bdab5679cf5ce8eefa5444ceef0b6f6ea5ab159cd0cd3bcd0bde3193da1a45edeed3b2845ae2eb1ea63d7ebc848b3102e027d602b090fb417c8cc4b5da236646c7ab0dabac2d0f82f3ed6862123950b27808c9e673229193cce7928b80f792bbcaa89bf27c6c626443403377e4fbd47da1d9afb1388263d6dddf73cd19ccbf95afb1336ac566ac5661a13a5767658d02d4dbc3cc795f55ae673dcf72e19dbb7cb562b30dcb5ce9f213a4d2bb2bb0b801af64f6cfa1eea3f055ea1a6bc6495b34df450f6a6409a22ffe658f3bed6f3e0a8cd3ede64f0aa2efb5ac45b9b5fac5ff78cdeefb08fa5fae69919768cbb157efbbc6ee5fbcec911f7dd9377337fdd5987d694ee1edef35d5b21ef257fb389bdccd7db55ba8bb87b6920fbe3a9c08cb9df7f5b57356b3bc66f76d27a58ec70fff2e6aefebe337bbe7ab3a9f1f432fd6c4cfa69b49ca876391ff97eb9a7fe03779799173befeb770e152b0776ee9fe61757c5d2dffea7f9cf191a3fadb7e9b9dbb7c3e6f4e754db78cb8ecf3c93bed9eedfe77c751f1f7124ec4f31ad6c8d982803f84cf838cd37dd5ef724766628846ff734df75aa2731322b57d659b86c7fae7b6fdf1b33bb60bff061b2cdaafe778e8fbae7eccb76d77cafdf9287eeceeb7326e6d7eb9d7b1d3afd7f1f64a7c42714a75fc71c21ef2f1255e3e8732ca0eed8df985f51ad62fbe0dc534df0d3aa3b1df6c57c75a843e1648d5f06e) (branch 6 0x29a6f869efc343f37c81ddb05f3b751d2eaeafbe27bcabd5ac30dacf1acfadb57dbced97540d35fc035128291f82511f5f8dedb266bd81ae76e21434cf487bf1d5f96fe7bfc1e118eab3ab86787876fae1202d5868b27dab71f7832d3da22f0edf628c823e7dda3e7ddafbdc60de1dbee8cf6a19e1df4d153f90cf0b06ed93d2d586cdd94b56e0b4f688fcc1bb7ddfe420ae2c404366ee95ab70edf0be5880edf78e437b51f867877d002dcb70fbb74fe486e81ad5f7ccd8efcfd5ab0c9a6b30ded230b9cfe3e5f877134a83375fa42edf04f165e1471aa1442766f0ef43e143c3b7c6de8de842f146267850a2137850a213e79a25ab1030d0a2ab7fbb0ae0b20acaa845c275c6b9dfd779d5d3ef0a24d63c7745a67cefffb14105e59845cc9e9b5fb1faf3bd1a6d5fb1faf89415f74217b81f8b649e16b1c1017fdd41e7ab6bf63f5cf66e36d05736bf5f35c169ea24cbf77040d2422eb3a08148845d7b7fb2f3196635c1fb7b53db6af2e9a9aa0dde5eb5741b5cdab8cdb0666a837324adedb1f88ffc7039bc3b7d62b35d5598f62cf1e45440b1e97ee2e6ed73838f60a7d5f70009e2673dfe72e6f0edf74673c2fe85ab08f235bd74809d4047087dd8628d0a2da9a34e3ba606f83ff6df34b44fde68d4c95b6da02ce0df70690928ca355a7fcf2ca62edf13582e35c3a170e6b87a1a2fc0729a7dfdf8f7e25f14c2cde5c41fb8478439bee91212caf1b08737dcd0f5cd6c0238b44166f4477ef087c4bf72cd7d33966fdbee6305ddbc5677cb560f088470a3037378e93213150a30373787dc1f40ab160402dd7b6704ee781affe45bf9ad26be44bff9e9f9b5a5d76de49fdb54ff4ff63a5a7edb49c35635591db5d3bf3da53afbf2bfd7c2b6fe6f4aac57b04fef09fff28abac57514e2cbbfe2bdf2d773c360f0ee3830fa0daf1f7374dee6f4255ac3f3ebef0ef19c7ba71de78c7beecfba55dedb1e6381faf0edf53b15dd0dd2af75fedf1ea97dd640fdcc65be82eeaa7bcba7b0baf0edf71e74676c1590d04bdabbbb74e3ba610f8b569f5ef749afb5b160af7bb0dec3f6341bbb70e3b8745c303780abb695968478dd126e39363c9ee969e217611bf5e1f6278a3174d0a57997df89abf5e1f76d252eb974c782f1262ef80ba16ce6b6692f3f064415074dd285d7dddc3b557b0bb08e143f5e1de28c478bb3157afd787ddb79a161562ca176143c6b5e4af617611c2884de1de233157b0bb0a2137877a7d7b8376a17613787600c58280ac0bc2c0b75eb9e73e9e2731566136d96ee5bd25e0cf7e3a3f2c8e476427d6f94358b82ce585efb590a884d943876c5776edea63db22ac53bdfd8fd663cbb76da4fc796f67d607ef8cb9ad9d0b67ca10fd1e0765e5da5b7b6cd675f777391a76278a00ed3b15ddb9ce5f5c7bf96aa762bbaac4f732ee6a57b (0x44ac3ba55de1cb717ebb7d4ec5c23055ed169acdb11c610b8bb7dc79db09e434d6dfd1842e33295ebeeddec3f0171db210b8bbe11055db5b546175c5faef8848714621d32a2f95185d57b08dc5faec2903c057051af5ce5cfa73f79aa82edc1633d53a3d9e4ecb9abda3c76c76761a65629deb8bc3b4e2f8711e076af5c5e157629bf5db2f5c6a9ded17b9c5fae6faa14ebb9af655ed17b9c5f77fce79db3c0d3abd7b9c53dca9d1717e87e81402a08828d79a7427d3b9d3e363b3aee4f72b14dc5cd974c6ac53703dce2fd73787d6cbdb15dc5eb558703dce2e6fbadceee74673ced81c8700bc17c0b01fbaf14f44fa773c4fd9c265cadaaec3a5ee717eb9bc3bb551bda762bb95761ee71737805029c3e0f30f416c0b05855ba5c5faf0ed384e97038bf5cde1d8 <<< 5824))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2c32ce865a886cdb5013d3cea706c1de9c64389a29a7314134394c25964a94ba5144e45267d24aa4e265219947278868c5011b528b441007c3d435050a82d35328e80a79fb35513e6a9a8c69f9e9be78d09db38dd3a688753739122784d384e094a6229bcda6b349996a64a198988d3306b2925f2e6bcb6592b5295e549d9495a50a230b4a4f2692c90d9239148640d98fc7a3b1c8dc6a33188bc5a2a308a44e25110c4421f0e8685e190b3042a12da8441e0d058240e0501, 0x393f3dbe323b363c052a20382d16bd1b342fbc22173e35013a37bb331cbab91a2926b82bb730b6b52e24211db4b31e13b2b131282725b01807af06aead0d0c0bac11ab0a23aaa9a81f10a7150fa62ca5a404a3a212a1a09f9e9d199c9b9a089998979614959493929103908f098e0e8d8c008b8a02898887868584838281, 0xd0c8d12078c020304058b06118a0001898887860e85840f10838281, 0x16109d239c13099b150c21200f149a0e990604981b0b9711961e1c0a951f1a9493921d91900d8f8e8d078c05088b8a19890288878603858401838281, 0x60001850284038304828105, 0x7508e1231630601a30630a3, 0xea00ea01072105210cf11490ed30ed30ea60ea60ea30ea31055104e0ea70ea708300830083008300830083008300830083008300830083008300830083008300a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c104c11480ecd0ecd0c5a0c5a0c5a0c5a0ea80ea810cc11470ca10ca10ca10ca10ed50ed50e6a0e6a0c620c620c620c62066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600c690c690c690c690e630e630e9f0e9f0ad90ad90ad90ad90ad90ad90ad90ad90cd60cd60cd60cd60ca40ca40ca40ca4104f10210e6f0e6f114610500ed00ed008180818081808180818081808180818081808180818081808180818081808180cd70cd70cd70cd7102310d40ece0ece0e6e0e6e114511440ed10ed10e1d0e1d06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da06da0ca50ca50ca50ca50c570c570c570c570e9b0e9b1020101f0c9d0c9d0c9d0c9d0e240e240e9e0e9e0c560c560c560c560e260e26101e11430ca20ca20ca20ca20c610c610c610c610cd20cd20cd20cd20e9c0e9c0e250e250e530e530e220e220817081708170817081708170817081708170817081708170817081708170817, 0xe1c0e1c1005102a0c180c180c180c180c070c070c070c07102010380e1a0e1a0a120a120a120a120a120a120a120a120c060c060c060c060e290e290e260e2606000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600102d10160e2b0e2b0c0d0c0d0c0d0c0d0c0c0c0c0c0c0c0c0c0b0c0b0c0b0c0b10bd101b0e300e300c110c110c110c111034102f10bc10220c0a0c0a0c0a0c0a0a190a190a190a190a190a190a190a190c230c230c230c230e2e0e2e0e240e240803080308030803080308030803080308030803080308030803080308030803060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020e210e210e1d0e1d1017103e103510010c1f0c1f0c1f0c1f0c100c100c100c100a080a080a080a080a080a080a080a080e1e0e1e0e130e130c150c150c150c1508090809080908090809080908090809080908090809080908090809080908090c0f0c0f0c0f0c0f103a103710bb10330c2c0c2c0c2c0c2c0e310e310e280e28080e080e080e080e080e080e080e080e080e080e080e080e080e080e080e080e0e270e270e250e250c040c040c040c040a140a140a140a140a140a140a140a14, 0x8110811081108110811081108110811081108110811081108110811081108110a020a020a020a020a020a020a020a020a030a030a030a030a030a030a030a0308000800080008000800080008000800080008000800080008000800080008000801080108010801080108010801080108010801080108010801080108010801040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f0410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e0a040a040a040a040a040a040a040a040a050a050a050a050a050a050a050a050c070c070c070c07100d100c0e120e120a060a060a060a060a060a060a060a06, 0xc1b0c1b0c1b0c1b0c0b0c0b0c0b0c0b0e0f0e0f0e140e140c110c110c110c110807080708070807080708070807080708070807080708070807080708070807060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020a1d0a1d0a1d0a1d0a1d0a1d0a1d0a1d1009109b0e0e0e0e0c1e0c1e0c1e0c1e080508050805080508050805080508050805080508050805080508050805080508080808080808080808080808080808080808080808080808080808080808080c1c0c1c0c1c0c1c0c0a0c0a0c0a0c0a0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d04010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104011015100c0e060e060c1f0c1f0c1f0c1f0c1a0c1a0c1a0c1a0e040e0410211020081908190819081908190819081908190819081908190819081908190819081906030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603, 0x4040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060308020802080208020802080208020802080208020802080208020802080208020a010a010a010a010a010a010a010a010c060c060c060c060c000c000c000c0002050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 4 (branch 2 (branch 1 0x985f3c1fb0bf21f4e5321695654cda7353e6a42a68d4d5246464216d85e8c292d517adab0f43958870999b64b724ef602380bdc89aa88d5d16d324bcf5b910af03f6353c056e6a9c50841eaf89f368524b24c1f2de12c29ea5eb3c0fd52524e9ca652d32ca99f4e6a821534ea6aa23232b0b422f4e1516acbd8d5a781e6d21c2e64992fce6f616380be089aac0d6104d324c4f13980af59e6b5442d6e6aac42041e87d9e4ead24d2541f5be82ac9eaf82f59e85b65be1feed48b0e70a9d6a4f29cfbc26fb9252766b6bd6a01c211c3bf93d5de73a7abf295e98cd441b1cd92a0338ab6354b550416cab49549586c36d4b0db3c17969aa2f97f494d54d56105b64ae4b03494a1796f5bbcce30844e309acce0a2c67184c29d615c19aa8f92809d95aad85662acb0401cd83f226f0a79627a1e5fd538958199b7b348149b925d25e1ab56a526e784cd7e554c2c304ae094d5ed6010512c12612621a9a513cdf41bef95e4ddbe729c0b62a8a12c153d667087ca726182bd3c1ad00fd25e9e6b6def5b2671e13b29a7ac3675b029a473916be579393b0c6d6d95abab0bd984cd36ee50a4e644cafe5ac23bd6b6cad07b3299b3ad56e4d37d6b6c4df7a6106699d6b6c4f599096beb5b626f98536b6caba7a13297bf261122f5088b35420228db5ae6aa4db08b612f6e176612d797c5acb2d218844ac33cc2ca726995f7b1088d021c05f544d54e6b53d0c274c9363d09e4f271561f1b6b13d0c096e6aeb0e2504f420b0f97f0b4492e3d0c99584361f37c755d2c3ecf27e118bd394cc5ad5953769cd5e42a71d4d6446465716a65f1c322d997d1ad4f099510e17326e4db276f617380bee89aabcd6f06e9927078de5e2bcdf0ad5f0bdb9acb108107b3c7780abc96c9707caf3d444f43e4fcdf636cd38737a916270a820cd69776d9d35726dd84b5e944adcc24574d5ca513907985dd7019cdf585f3d7713d9863c9f2c9e9acdffffe342da954db5b35b841554dd7a4de4e03404aaa6fc2f9e9acefbf3429ad9adc20af49bc9c068094df85f3d86823fe6b63e4a4ec8b45c37f8e28b31d8200e54940a293e6f36eddbcafe4535c29e48b0502df93893a0d16dfb4d28b6ff80caff2da61c36f3dbcafe45b5d14d76d78105a75149e49e86dfa1a5bfed9e45f2e6fbf3bf8f015149e49e86869767910860e677f13ce8bddee7088a5bc4a8b0f04539899c29a7ca106708a61ecdfee22a75d801f9886dd27c9eba63f3dff7f0dfe1df5340706c4a7932a27fe600efe1b083afc9641779039040dde9f4f0c3df7f62100f384e060109da91899c9ba1bdfc8baab71389d95d3c2fa253e6ceff5452785c04aa63f2e9e4e669f8522f48e77f458653bfa699dfedc9e88b0e77f4eb7d3c28ef55eaadd46078ef1ec8c6ceab8130d6aec7e55b934df55ea930daa937de98419 0xd57aab72794b4eaab72795aef933b37cc39abd5519390dbc32a3240a8539f4c7a7f3b22cf91ebf3efa7d92ff2c8f59a731016d0e98ecc41b17662130da77969c564f156eac9aa9af901595ba4f8f443c7a41ec4a7836253d74969d894f565e5bd70dd4f137da74e29afda1c20b75d483c8406b92dde89ed7d44845ac2edf64104918e25f49c5356b5f0416e93e93f0d889ecf5dbb6fe74cfdfb06e96e2067b93ae007f67e4b53d83ce590441e135af7c7cb255b9afda1c20ba9079080d725bbd13da1e72cac6a37f3926be9cdbff130450fe40bbca243e23b3117e414d12d1480a590a3da90bba0dd58a9625d577a3f15b47befc20f9f4ae9920613bf093e7d2c7ba4df7f5f9494b9d105fd1cefe8da3bd3129245ec94c252d8bf674d1410a528f7dfd6befc28c8c246ec8e61296eddd29e980defe647131fa6900b1f952b0a43ecefe908bec473933a2272ee3e4de64a889bcbefe9323df7f3e647a65177fed78fa0ef18fba752818cef8f2966500a545e2d21107c42fa9537f9cf9c992ef9878bf42628b4a948531e2ab7c85caefc44c9221df443bec842da9aafce66537fa24aef53cbe6de91b5b786c911b0f792f817c79a5e2b5e266231321f32a6f3188cc0a9329efbc2cf58a2faccb30298a957d250786903a64369d7d464a6291b4ea55f7ac1ba1ee26ea4c878529a14f0cd2d460828d4cc8b48c868d6812d3a3792f19fb200f8f58704338513f5ee7ea6c12f7d902e1ef79159149c9cd84d23ca7a1113e8990f0a55a746685696082d3a6645a464346b40969d1bc978cab209f8f5daf8dfd7b937d84ddb274cf479ebcae4b4e0fbcbc1bf3e5d3cda1bbe99a4484d91a0f8b1030b05342b4b041468a44bd3324922c1a6528d4fc1f60681981bc97a936c9301298242e641184f31a94c8a7b6092e3ccc944a0b7cc146d59fe7cfab9299265abbfa31fbb933488af9493bf193268777f0f41326cc04939bd132ff77fe1caf86c15fc8ec8f06a14b4168d895ffa8535fdf6eb7c39449dd97f0fdbc0123d23e1ace95fda16f147909337ede60efe3c14a8775ebeb40b87be194f235a0fa5f7f49a64613abf9ef72515f61306abf41efbfb1d381943bcb5473a994fbf2726ebcf10ff3edafa7d7736c404b44156d2b3dbcb43267e710cd4400a5bc837f567109f3429f6fa29b4da9d20da608a7d2fbf948c7d94c344cb3917d4c12477879e0a530a99dff5e41ded7bdb67669abbef54209cc677c19326ea866510a51eeda6324c5bf56727dbc2b1532877cc2c9ee8b08985889a85272b7daf5429f4bc0ca853a7ba180d498e37aaa946cfde22c9775146dfa1e94c40f3304bb019a88395edeead59660fb2de5a1a78b585316f3ebd55331034d442c0f2ade4910e48881f6547ea3d4b79e478ac8bdf8f3aa95c0839e5f4d755243de13eaf5552ee828f505) (branch 3 0xb5e2503ca858959220491083ec8c256a3e9e2dbd82dafd79bb6cebb291ac13c4635821edd5263915f6da11936eba6fdceaaa5577de0794ad75527d240e9c859cdf509a71f93833add694dc5e5c54dc7e5c529303474f52a95d7c85beb75a5371f971588a14f52ba991fdbcc0caeb409f7caf3ab907bebbda3f731e1552fac69f473926e13d4b3dcaefbd3dd3d46fdcace3429f6e2d6ceea542d5f5552ddb324e1d5d5e30ced2e7f8f79993c5f6db1b17aed861b3970034f27b68a24e0a7d270990dfce435eaaa50f949a6baaa9428b1fd80162a69275408b7ddd62a752a2cf5552ddb0ab387ca8559d3c5f6d12604d552850d2605d552850d196e4eaaa545a75bad2b7abb93d13c975b93b4df5bad2b7a9e88a978496e413ecc3fb72757261f5552ddb6d980149c5c0295e2994715e54584b135144e46379537041e309cec5198fd15c5b13a061c993b2c3d4fc756126bd6b554b76d481e65e7dea1b17a9619f67b7b0b0ee9ebdfb209ffcaa9d6ab6412a207ded33ad69532b1b501bef75db6cfaf5addb5c4aae5b27abeb2acac845f5ab0a2d53d5c2ab543675aad93d5df78596b5027aab4eb5bb5324e9a879f7a167b935eb5aa0269917fff6b0b2d69530c2d69537cd2917a5eb5aaa54f57c5c37b5bb530e6d6953d55a405feb54f577c59eb5a5bb53d5f1559d6b76a084eb548785822bad53d5def5ad552d609eaf987ca99d6b58790a7abf6bad696b0f214547bad6b0f214d350d6ce8be2c4408c2fb5f6e9eafee14d7e435ee25b9c333cecbd35d6cdf0da695eb7f4d712dcf314295ed6700e4ed679ab87795c260693e01caede89b52095c84b7cbddf1c8a153d04cde4d7bb2883434b7ed3d35df1c8a2852df1c9d3851de144c0d27c004ae425c83574cf58127b2021b7a969e20c5e049d49e86868a053ddeb74cfb9287c83ee571bf0669effe4ba0af72b8bfa1a1a0ef2b84c25727e7a575353705a6975eac4692dee4d2cc47ce45aba9a5c5a6b3834922934509e51dc84a4c5757a6e0b5e5d7ab1224b7b9796622b23722d5d5e5c5a6924444caa13ca3b90ad74b570a84bc096ff9729c9a24df8cb03c8d05ff9443a6a865854a354b5eeaf5a45a44b485e519090632e9695184ffca32120c65d2d2a36b0f5be5a44b48df8f95399348c9c1b4d4dc87ac05a4ea6a8684317709695d4d2481ffedca6aee0c46b5eeaf5dc189eedcbb83b7019dc90a0ea6aee98b734e2075dd316eb3ffb729a4d7babc9948813ff6e26bdc9bd86f169c9aebfe9ae51be1af528b030bf7135ed350d7a9581c9ac68962b93f6fb532dc5ef817f06f82167e092ab268b68e33a068fa9541a2090e0d40952acb145ac087b73f054a9087c2f2c4edcfc152a580bfe6861794062752689ac877ab258bca5bea2caf8bbb43cb25854d1352209cb283bd6c58bdf50b57d4d00ef 0xff157f1b146612ad52e9dafcc9a248ffd31a94ab0850a1e9d6c5a66ce63f8b44dfa0919c3c65415dace163fbdcb10033a90d7828b570a9ace010e0cc1fe58709b73f2a508eb62e7807ccd619d54d130b5ce932423fd2c10f49ac20cc1fe5114cbd2c10f5debd61074b0004ffd2c10f5dec3afdf9d5d2c10f5debc0cd4dd005b4dffd2c10f5debc010acc27cd7a1eb56bf7c135d69a85dcb4d756a35eaf4f29a6a0561ddec05cd75fe54ff65aaaf29a57b946afcb32b7c5c14ab52689f5e6aad104960692956cc03d76bfd984d62eefcabe2c0a55a93ac026efca9ab344125c1a2255a93355057b946c3014a4a9b0ae51bbf31c89f17628d2a744c84c5e32b82944fa0e43e57214204b5ddb891049ff71a52d96ae96b37cd96abafe36c5553ba9e12aa8b40cd4594f9a1e96aba209f1c1e68a1bcdd5c65b40b770a51745735fa26ae5fec14a292d806eefce2006190a5022b539ae3fc509a0589c50fdc48b81ac5dd28a64262a8c8b15b1a40173a7e2ac05956b170b2b16b3d5d6b2d57266d94f189c945a01feb55fec945cc12c02ca08d0f7c6c94513e38b9a2b2bea62f2e54ec9458af3e8397fb25155f8a2e69f165324306d857f74bb69aa163a183a5aca9a9a713dab52684e84374bd2a6bfdb126329ea4a2fd1397fb6a4a2c55d5a2bc8a9dff5e31a92c06bc9a44d62ee96b2a715afa684e13602c8594f54b96bac1a774b59538ac0134276a6ff81da1589c51a712f549e9083a5aa9b52e7d7b5fa43537e38b9a2b1d687ad65aca9eac9a62f4a9ea484f86bd6a813fd6b2a7ae4f32b754bb02ae35e027eed6da1db29357c28a6e54e5369a2bb6dd77b0d5535fb0e9d46b372d9f3c2dce30772f37ca8a982b4d30b598bf3f92d59ddcabe33d1c18ff3aa8ee5b3c5d4eaa176b7cab1753c68ed778fe66f59d82d00ee5b88b6cc5eb6bb3c7640c5f0d59b70fb21b3b0bfb89744d5eca1b56c5b4c9323d6e70af13e7bd71ddaaf11da383caf6cf2f6d3bc95e2b03e87c07b2dafc6a678c1dcbd1f2aea60b12d6e2fcfe4c967773af8d747063fcea71dcb6b8ba9dd42ed7193b1753de8ed7b8fe66f990c5bb0ee5bb826cc5ec6bd3cf67662f86ec938059b990cbfd89489abcbdb9aca09a64999e272b95ecf01edceed5989ed1c1e3bc1f95493bc9662b43eb3db3cbd25fcc689dbcdc79faa69879cb85ebddb0501b6bf27ac9c39e71e7e285f8e3dd1e7ea9a1eb9535a802139fb6db3956d839bb6471d8736b8dbfcd91f16275b571e6fe3a37729cab6cb853fce47c209d6d7f1d137ae75b2ae0f1395f0b2d8fe3e7c67c31aaec35bf303ccc7154eaf1ddae347053a8077938af069d5ea03fe18d6678ddb127edd4d7b87d30c0be69f35f9b7cdebf45fe9d240f0100cee573f3bb41198519fa3b43603e4ec80c9fca4fe9d40f0d773bc8168843d93b2033767)) (branch 6 (branch 5 0x7a7503c1dddfab3943d66c851ddaf747053a867793d0d3a86fc8bed8bf59ec6d9db10bfd97ca1eac1c3f80ef26a1a73fd37db3b60817e35acd330f78bfdc34145bbc7309f66981bbbfdef6318eb73f5442bdf21c78daebd93ec608d6afd777e84e13f58ddb23eb17364640d8abb4bf5570d70fd54fdc3012db743c342718304c2ecc3c553f523bb4268e0bbd3e779040dde9f7f954ff6d09ed9db17fb2e031fd6bed9db047ff4ce7ec27d8a89bbebd8d397715f6dfe026dfba7305805847f9de3c6f9fb09b27d9b20963bd8df750c1db7ee9cc03f4e757e57f90e3c5d43f5d8fd77c562cec55826d8ef131c176dc61a23981e6c0f3262745da665cae17270527be2cc65f5f3d26e1aea73fc35e1a23bee9e36344f2ba36023972b95c28d77daa4230281633bc84e8843d9d998eecb1bf11e18ec689e8d81680ef2761b1dd8fd84349876c06a42fc5dee99d3727beecc62fd817eadf0d12c467a85f89f660485f8f7df70bb20ef1f167ba7a849cff4efaab18660e4bb15613148f78178d7799330a772b562b949bcceeffdb9df5230ecedf6ecee5cd2b676775c5faef6fb28b1c347bf5362b04e1d60fd448ac36068f583fc0cc63e6c3480b75deed27372e761b5479fe6e8fbd4174c60ec7ea24fa89158b9d889f9e03eaac7f271d556ebbdda0f25e7b0dedd77bb76703ce54a34ed7f91cd7aaadc07f1f2eeb3d55777ec27da88ad9c45413f82ef53fc62cf90a42723ea20ad25420bbc3b6fd3cb750ccbdf91108334f1b3483f4a356d361f55d3b6cd1cefbd3976fd3cfc25dc200cfa030d3f503f0976aa6a7c8557f45961519ad90b628d1721621e3e28d55766c80b146db6c0443a8d354355d4eefdca673f4555f476b233bb48d555f4774834c3f5772c95a3b5919ddaceafa3ba41aa7e571f60bf5bff3fedbcff7893bb6bf5773ff8c81d8da8c69d9b5ff3fed85e9cfc8ae3efd522be1acf8c14fcb23824fc8ae7f329e071f8fbd3f2b65b017115c7df8365abc52e4c6a5cfc281edac242e1855c1b2fb6bf602ecafef82b5400e8efd5c1eaf96d97dee47f0f057bb6b09a7ff30957184e0847b69f5da7102b5142dd6d53f2f77ead8d8cc24e0d32fc447781b1ded09783db4feff5c7dfec583f513c6d82c354941edb2847c1b2c1b580bb05a702797f9099e1c179e6797e30c4308f6d23c1f80842840d9ea275dfd0db86a6ac77dca185e8c677d417f3a5d9a7730f43a17eaff88d9187fec018eefa5b8c0cdda82ff4ee96e142fc7ff8e081d8d2905f933b31bfdb98447b6ca431e41fec01ae9f46bdb71e41feac790689e610c309ab53f8e8faa6d55183e36c7a6c41459b17d65846a8aea425413016eac481f94689d483fcb12ba9095030f52c57f98d800ae9504b15fb3d6dd2a07f1fcc09db504a81fee51fcb55eef6c1aa2b0ab69e4168187a54d1a 0x3ad64777e689db753fc918e80775a07f9a0600075a09577ecfe7ea39503d94152d8ed8316c071ed2333bc74fc20a37ef0d84b6636306c666c7df3db805fa4a89460d86eff12311837448c5b9fcc7a67ca2ff31b863df7e512ba7ade4c0aa25e922cc4cb17d29766dec4dc6363b763b76222bb76c762636c4f7133bf833b3195a380cee0d1dfd8cee592fecf24a68fd6be8fd6be8fd62ff8a8b8a350b9dc9350550bec3201d55a9ff1b67f3209f8a6e8e2c658e2ff890ba3b4a1e8f1fd19047724a4174769cc7f4668c7ebf1c16c7589dce96923d19e2274e2fd98de427a3cb1c5f568946792570b411dce96943c8c74e2fcf21c82c5f568948fd47a1d8b32d614ee09ebc91570a749e8baa277ea8d98a5d5ecc5cd1fe77d723f598af362da27487b317344163796cd1e8cf513a4aecc6cbfcd17f63f03b44eed0e92c72d119f63b4747fe0b1d1fcc691ba3bbcb3f5e051fc0a91ba3bbcc7e8de05d1dde563cc73409fd1dfe12058b747779865db0d8f958d0fd1d8ed5e0523747779b4734548c0b1d8b47ba3bbcb0cb734a2c6814b00aa99638fe2702e8eef3b020ba3bbcb0fdbf7a4413f44ef9225ca051ea31dde413e0ea35d1dde72cb1fc13e39dec55b02d13be4b1f76cc5797f983297ecf2ef2ffcc2ee290f4c454e49fac4dd15e9c53f8e00f3f1dea92c5c7befc85c0ed8eb385fc7e115cffe436e8900f60b7597525b034710e17eda2eff77be04c89f16f3747a1bfff77c2e0754aa5dbe158a034488df65fbfff77bd964c88135eb04f2fe39c1eff835df3316ef7f0383b1bb149829fc1fff187ef3b92eeccb2a5703b6c7de9f915cff589866f2fd931b3dc22c242991b8c5d03411d1dfb63efcceef99bfd04b692ae85efdc2208e96c3477060b068ef2f2fd9ed61815b44f33f23ff3fc0cb003451d1dfc75de20b05ded9e41c5cfc581f7b6784cff53815db57b44bf8658222786675e2c574da5fc1ffc4f35f8d8aace0f4ac97a7447baf3fe5b034517fcff6222bca0038804715794007132dfc12ef7db4bd60edc199955acb7f818332f2fc47b71f9abcb48f14332c26c8fcd63764679aa67afd2349cf3b772194dbf14bbe66ff2560258515c67a9fd4fe74bbb32ccc75e9da972ff600ae9cfe74bbe7fe0b77ccdfe12eadb60c2baad4573fd1e6ddfb6dc3a63a82f9998653680502349b1589805595553f520688f42b477ffa2b645d12d8236313ca3cfbe71cc89e514e1c945b5be69ca07efd574e503feb4df02cbe16be95f1dce93b246cecc5cbb9a27466ab44e93b0aafa57de7e777c7c797f7a94fa77a7d830dffff1846edd7b62557e777c7c797f3f824eda476e1dff94777c7c797f18bbadbd3b1a277a29fc0e12917db719fbc8ef6e7fafdf3b6be3f8c8be5fc78bb0764d7623aec4764629733b6f637f63d1e323951f667c797f3f997d) (branch 7 0x3fcd9db47dfdf1e5fecbe7c797e3df6dc67cdd6de23632ee2982fe3236c6fbd8a5c8a2c1efe3fc8bedb8cfe3118393ddb9b6bf7c7f8e6fb6cf7cffe3085dbff622ec4e9d4763cbfe51777e3b8c3dfe30859c68ccfe3f1201c5083384219c33f6f8f2ff23cff1dedc5f4a5dc66ecf9191783212b1b8a243c7fa86b30cfdec9aef073ff57ef2fcec8c8eb79afcb3bd4cbf8cdf7c3bcbfc166f947afed09f1ffebb1924dd78c4d8ebc6bf0f90ebdff4dc643c6a203af4212877620f89dd389442d143676cb720cca7afb397a9bd7bb1b73a7629797e3bcf913a533917f8c7d4ee93917b68ce2f3e33826e19c7c8ca844e7b3d2d8cc649d1f39797301dff162e5897acd3f8cc60f62c8c25a0c82af2fe301ff63cb260067f01d39fc60b0d8c4c91afefadc75e0e5f3f4a4fe332c4b7fecf4b1fce7ef397c0e5f3f4a450d22630cc9cc753fe7ef2088e0d8e2798e419c95f4e9e5ff0ce4610cf8fd9e184702267f36ec672edf319d8ebc6495a39cbe8f5a4afdc40e83e66661c1bcfe19a49b15be133c64bd339cbedfb1ed25ce4831bffcc249c9204274c31b78c2cc74e5f3bda5f4fbabe31ee8abe9f797d9ed9b67d962ca3b6fe91a30f18dad91b60fad63b6b650cf4ed6cbcc7b3f6d6c47cf4af87f658e986b9255f67b7b5b10b6239b18b7cf9c89ddfa4c640dbeb91e460cff195b899b9f8e1fcf544ec9c33f31b23b31be9f1e5fdcb3324bdfa62d86d2f113ede32d96d1fdbc8f03d0df4f8f2fe3162566264edb0c74cfe13325b9962f2fe3a1b529db7fc680b7f91e3e6398c1b2ee7a71a7ab344fc6885dc3063d91842b7d3cbf83bb1bd5edadf4fa7c797fbae4e8d114fa7fa660f4ddfe5c50c440cb3ee66f07e7c797efa2cff7ec408c92e366f0fe2c6f8fe7f18bdb5be3e3cbf8908c79d18433e448471f99669feb4efd8811925c6cde1f797ec6fb6be3cbfedbffe85fbe35103bf620c649634046340da2e686df4de5fcfe8906f37d379797f05c8c92e59e7fbc8d95e0c0ce4da6354789a3c5fa58fdae4652e6d991a350f8c96e42cb2fda658e59972751e29e7c7358d98a64be3baf80ebfb3428ba0e0ebac4cd8d30e10ceb14bff4bcc6da96e4a7599d68b324faef8faa1b31b2db14b9427d7c4959ee59f5f9618820f3ade5cb369cb03637f666c2e89d1879a7987cf7a9c3bf798d41e320edf1be863bf3a11a0fe737d37766faf7bfa7d8cec66fbe9f1e5fdd5cb37cd72f7ef630379d367676432a3c6ca3be9f1e5fc6963163ab6f7301bf49c6f399d6638700cfd8d604ed797f37309db63a37cc0ddb0e00a34013fcec8f8572f6df62f7ff4af7a7d8ddcee7f3f33f93ee26ede9a3fa1808eee7c797f1f06cfa88e7717ac8d3ee1e7468868c219f30066da7c7eb4e8be752ee7ebb9fb773cbf872be604cc096effa3bea3530edc3bc6a9d8dfcee749 (0xda39d8b26cef3a3529675e763f5367658b7737d3b9f4f2fc3cddcdf4df1f4f93fa24c3cdf4df1f4f8ff9bb9f4fdbb86da79be3e9f1fc7cd75cdf1f1fdc5bf39be3f8d6659b31cff7766b92195641e42fd965bf2f9725d36cf85acaf8898374f8860768b4783de6fc2ddb72fc838444ac7f0b4f86772bb1dcb35506541c5e61ea2097b3550657a763e05071fee4bb202c97dc65c3ee8c21a34433e0b6f597338cccc69d8775d6fae8a79cbb4719d3f9fabcbf872c1e145f30f2cdd577f9b41999b7c4e6654171cec52cb85658b3a671b047d3cbf92ec30b9755cee7d3e6510b51ae5ece3b8fcacd283966b99d4b6b3ebbe7af57568c79e6c1182b7d32d2dfc3759f7f4b311944ed7c797f7572ff97ef568c01e6b2ddc9b7f366cec9e83d4b6ed7c797f1a58ebba04c01ad8bf7887004ddaffed61cd6c34687f1ff1d1371a756c3afd1abf376be437993d1f018015a5437553586ec4ddaddced7f3f33f93ed9925ead379bb5fc7c2632a2fcfe380719c9f6913ab6a26ed6ee7f18b0d5c396ed6ee6fa76be3fca793f97d9afecb2c497cbaddc717f2dedfec1bffc40e76c76028e469706b2babd94c3e6fb80be34f65b7572ff2285a03b92c711325f74cb596b38cc91babab6a6ed7f0d58c5b52f55bf96dd5cbfd7b2d9f3d0bdd5d5b6dfedffad87407da6ee66d7b5daee797f46bab3793e2f5756db5bdaf6bb5e5fc5cb12b1d4798735d5b6d7b5daad75756bf8ff0e1e56db5bb9daee87bb9fc9fb70deb6dafdf59379419319a79afecb2a72f9665387d8ec6dfb37b1f10f1db1d80a4d31dad459b6eacdfe4e03a973daed7ecdace33375f3e2575756bd8f6bb5dcfeaabae59be639bd5d5af63daed7f1b161cb18b12b1d5f322e68320b34b20f35db2aa5f2ccb92ba50ae61259ba74dec7b5daee7d3cbf9841eb8f49ec7b5daee7d3e53adb60bab966fc9acaf9df28ec8995b26f34a616d3a4ec3b4738f14f508f453c4e40ca59339872dcd994f3480 <<< 2488))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x61a4518883b1d43204aed70f55b33d6ab358abb2cdad925d5aaa280d9dce870aa192a622389544e7312548a22fa8d429e5a2613e9c521333a9acd352a698211052c4a6ba53549d49a4140461f0f070e44d67d1d3f4653515989c4eb514663a21ba86d2a1504df404f26e7ea829cf9a0689eb44a8569e076773a9cce26f369acd2665b994c4d2589815cc32f97291412d96189452b9535a52a553ca1a6a1939b24d250bc92472290c823f1e8ec72371a8cc61b0d78bb6e2d158a0c031138936a231087c3a1b0c3042e15098441e0d058240e0501, 0x434241c2403cc136203fc0383e37bf392c1a18be19033bbd2a1e3a32bc25312ebb1b3d2d231f13023530342f063321bab91d0a07b8b728b6050fb516b4b311091024b2b1b014afae0bad2b22150d1c08ac17ab26aaa904a8a7a6a5270ea4a312a2a1a09f299e9d9c9b9a990c989701969594939291908f8e008d8c8b8a898887868584838281, 0xd0b0c060507128e028d8c038b048a890e01008887861185840f83108281, 0x1300229d239c210c9b159a2006991f0a98041114971c9695940f0b0e1a1e1b0993921d91900d8f8e8d0807058c8b8a19890288038786858401838281, 0x10006850284038304828105, 0x940f10aa1791351bd0ad069, 0xecf0ecf104c104f0e9f0e9f114e10520a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c08db08db08db08db08db08db08db08db08db08db08db08db08db08db08db08db0ea60ea6102610ce0ecc0ecc0e9c0e9c0e9d0e9d0ed40ed40ea30ea30e630e630a170a170a170a170a170a170a170a17114d10cd0e6e0e6e0c5b0c5b0c5b0c5b06600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660106a10a90ed20ed2114c10211020114b0c690c690c690c690c580c580c580c58083008300830083008300830083008300830083008300830083008300830083008180818081808180818081808180818081808180818081808180818081808180e6f0e6f1025106b0c570c570c570c570c610c610c610c610e9e0e9e0e9b0e9b114a10d50ea80ea80ca40ca40ca40ca40ca00ca00ca00ca00e530e53104e114908da08da08da08da08da08da08da08da08da08da08da08da08da08da08da08da0ed00ed00e680e680c620c620c620c620ca20ca20ca20ca2114810500ed10ed10e540e540e560e560cd60cd60cd60cd61023101f0e1d0e1d0ca50ca50ca50ca50ca70ca70ca70ca7101e101c1072104d0cd30cd30cd30cd30ca10ca10ca10ca10ad80ad80ad80ad80ad80ad80ad80ad80ad70ad70ad70ad70ad70ad70ad70ad7, 0x60006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000c210c210c210c210e2c0e2c0e1a0e1a0a260a260a260a260a260a260a260a26080c080c080c080c080c080c080c080c080c080c080c080c080c080c080c080c0e180e181020103f0c1d0c1d0c1d0c1d0c0a0c0a0c0a0c0a0c070c070c070c070a040a040a040a040a040a040a040a040e190e190e030e030e3b0e3b10c0103808010801080108010801080108010801080108010801080108010801080108010c280c280c280c280e2a0e2a0e1e0e1e0c050c050c050c050c0f0c0f0c0f0c0f0e3a0e3a0e320e320c160c160c160c160a270a270a270a270a270a270a270a270a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e103e10370e250e250e310e310e2e0e2e0c110c110c110c110c090c090c090c090a120a120a120a120a120a120a120a120c100c100c100c100c240c240c240c2410bf10390e1b0e1b0e3d0e3d0e2d0e2d0e230e230e1f0e1f0c140c140c140c140e130e130e020e020e350e350e300e300a290a290a290a290a290a290a290a290c0b0c0b0c0b0c0b0e340e340e2f0e2f0c2b0c2b0c2b0c2b0c220c220c220c220c150c150c150c150c0d0c0d0c0d0c0d0c1c0c1c0c1c0c1c0c080c080c080c080e060e060e330e330c170c170c170c17, 0xa020a020a020a020a020a020a020a020c0c0c0c0c0c0c0c0c060c060c060c060c050c050c050c050c070c070c070c070a030a030a030a030a030a030a030a03080e080e080e080e080e080e080e080e080e080e080e080e080e080e080e080e0801080108010801080108010801080108010801080108010801080108010801040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f0611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061108000800080008000800080008000800080008000800080008000800080008000c120c120c120c120e0d0e0d0e0b0e0b0a040a040a040a040a040a040a040a040410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410, 0xe060e06109b10150c1c0c1c0c1c0c1c0e1f0e1f0e0a0e0a109a10200e040e04080808080808080808080808080808080808080808080808080808080808080806020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602080708070807080708070807080708070807080708070807080708070807080708050805080508050805080508050805080508050805080508050805080508050603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060304010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010a1d0a1d0a1d0a1d0a1d0a1d0a1d0a1d0e110e110e140e140c0f0c0f0c0f0c0f0c0b0c0b0c0b0c0b0c0e0c0e0c0e0c0e0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0c1a0c1a0c1a0c1a0c1e0c1e0c1e0c1e0c1b0c1b0c1b0c1b0c090c090c090c090819081908190819081908190819081908190819081908190819081908190819, 0x4040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060308020802080208020802080208020802080208020802080208020802080208020a060a060a060a060a060a060a060a060c010c010c010c010c000c000c000c0002050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 7 (branch 3 (branch 1 0x227d83094c47b8fc140e48b2a9e65156794f42cae9b9ea5156bb69d71b17bd0ea476af72772c0ef16605e6dfcf2efb8e0bd9d55572e627d2e36fa0ae5e4b43504b405f01e685016f595d183ed167b8e59ebed2bad2e81baada8545990f5175b444324af310bf7ab751dc44b6e7aec23b837ab47035535235c92d783f896713aba66beb59345d847364df647289947a83ad751dcddd63f5f3aa1af5aea2191fa9e5ef20b305fb935f82c2e0b05039a2cea7a1455a653d4b2baee7b1455b6b8dcbde850477af72782c0f116605e6dc8e5e371c97b28555cba09f4b9db50ae5e8b43654b505f01ea86516e6792575641fb45a6e3a647fb4aed4bb06a16c815168423c5dedc90f795ea27d77ab5cdaf97c92df91fb08f00d1edf2068bea26b6a5b720ff12d2250e98e6d6baf7d7d3828e8c1f647389506e6d7ad64d7cb1dd756a46b2ea3ea811e5dfbe8261045d039b973a868c9ec07d7d4e829e6ec7c6ef260740fae84768df50d3ae650d593e82132dbfaebcb6997c62cee6163eafd8f7d57e4fd2724f7d5d83bf7eb99d0eda804fdcce8742c7dcdde0e5bc866afdd8e82777e65328cc3c07d496a4b58cc7d4e83f48eb4760df53a9d7435975eafdf2198320404b425a8663ea7951d48eb1bea7ebbaa1aca11dfd23ccff7b63a3763eba1b9de623a11d43797baa049dfb1d1b990fae86e190316887b9a5fc11794aeaf21ac379813d481bcc06fd77e2d7bd793cb7982fc0ddf50d45bb5c3238c612321b1c8c8f69841ef22e7baf21bee0f030d8f104beafa321c8101ea9730d212e8e40cc7f2e43c88f447a8dfcb90f975c87aea26b25a6e0ef7171d8f25f464398203889744ba8cc7c91ea8f61bd5fbf5eae26b26b905bf0fa13ffdc1ddf773bc15fd5f940fab9de9b39dc1dccbb2187f770df9445cb78b25fa2cc3bfbbbfa2cafe82091f3bf78874043fa95b228762df876dc86f275f27ee5bfde21d01248c47aa3d86f23f7eeb96dec7efde48fb91f18a7b77e30303d3708faf25e77eef708fa5f0878fa43a324afe8b3083a5f034775bc876997710fbdd5c4f4d87edef6dbdd177b6d10b7fbccbeec7ddb8fb2ee20fbecb8fbfb77d977107d5f76f63de4ddf491245d3bb5fef32fbb1f745edd4bb8b332ee2287624220dfbf745efdf65c7d23edbee38bdc3dbcefddee1e97cf7f493a2eee3f7771b6476f7837ef6dc81cccbb88f9775f36e45bfde65f77dd7ceddf65fbaf90b76b5ceca984daff79cdbbeda813bee6713af904fdcccbb89dd7ceed36edee3afeb6f71c432d257eeddbf4b302cc0b3079547e1128fefd2cc23b5392db905fa98a3b61495a0a869d0857b72092db9005901a6df37cbbae37af72f327d2ed6f90ae5f0b52f217f50cc5bc04af88bcdc7a95f697c0d12dfe1517343b47edb841b33bf257f77ab5ee4bf677d847f86eedb80d7be (branch 2 0xbed2ed99ff12f2244199af9d70d5579a3bd1e63d7feb7389dd17d6035efaf9bb78281dd16f53e6a2aed29f8595f373f4a2af75c7c5ef42223f57b93f9607f8b302f36eaf2ffb8017b22555cbcc9f481b180ae509686c025e02f808686005b3d2be33dfed176b80b3bfb4afb4840d12c782a2e687710b6390e6ca8626eef56ebed9c97dcefb08fe0dddbec0d70d74d5297bcf7fe25d8489d334635cdd6e7ee8f3cf9fb23bc4ff1eb3d1ed7dbf9ee8beaaeb01aef5108f73f8386077f2f3e5ec3ebf97eea7bd3f1b3381ec3ebf7bf86b6d1dd9fb2ea1e07ea2205d6f5e02c5d758b9b2e2c7d5d3efe6f1fdfef93daf7f3d82e2decbbf7edbdc25f65fb178eff07cde43d505ddf012f697c198ffdf047e23f46ffdfdf75deb85fbe43d06ef6004bda5f0663ff7c11f88fd1bff7f7dd77ae11de9feed6f62f77b5c11f7e2f97bbf391f7d73bf732ede15c1fbdbffdc3787bea1e9eeeeedddb9fdbc87e8f3fef89181a301d5481482198f733c88488637b9d56775d5d74d1eb67c1fce2fe460e846170118033c906908331f351111146e9ebe9a3b5cd2f7c0483484198f9a88888a374f7476b9b79d04efe84fc1165d883057b1f7ee9de3eae7782dccbbb86f0ff9657857ebbea023dddddbba595dd2c94c5bcf063702398c82242248dd17a7ac8688dbeee6338870572201dc72c80c8a44a450cc645e82252258d9feb23ad3ad083bfd889efc7157ef3a6f2ce546add18eea9e0f57fbdbb1f62007df5f76f63f77d27853fbb5fef3a5721f49ec7ef8f57df17b87b79c59dfbbdc3ddbc21fddddecbeadcbeeedee2ebefedd2f4055f7777777be874408eb76a890fd5f17bb4c2d9fbfbfe0f9d27abebebbe13fbe82fdff93d4606e5f7ef8bdbe2f6041f5316e7b218118ca1e476b66144542205f9326c30a09ea664bac2876a7626dc8ef26b1f8fa3f6ef9378092018f86eb49167df5f4a3e57598cfbeb7c514435218f86eb45274b3efac6e967df5b97d74b3efaf5f9ae37216f801bd5ff212d4904510124924c663ebd7165514514c6faf5f8caf752f5c79d7b5f49360b574def3dd5039a7efc43cd20f432001245248663eb72d1351486ff1cbeeb8ebac2ebe429320eafc3dfdfffeff24d7ea68d0b9f5d7c73580214990641c54034de788c8280f48aff5a9268a8039692a92dd31cbd6fbd94540dc5159f11be2e5e8abd9ebe3ac5adf82fc3d1ccf7fdcbaf8e69803fbf0c970c997ed28124be70a08bf2348821b6616c9a26414f5ca148616964156982024b06df4977bfd2b7cc7bef13808ae1a586df45872def8dcb7bef1387ae5bdfd6cea011a5be7aa1a2c68b87b0603701c3d7bee007a9c09e7ab8fae005be46b942eb81696be3cfb1e3e91a57a9af44c4220cfda06c5a8c623649d701cfb24e6fcc45745a1b24eea041dfe93be7d5c14c2520d7da06c5b 0x938f07d70192325a9b6e43083b1ce5e7ae931a3c41ffb78c3bf9ee7d5d7f6c0f5f39e079bfbad692c7dc382ef63ef0777db4b5dc419ea59d6a66686907bedd7b1801b93d72df8c012df1f43dedf3d801f5c9b4b5f7cf522103f0e4e3ceb96e510048efec8779ec175d7b4b24e5ca430bf79e51a25f252bd3144d9082fcfac573eaeb7e1dbafe427e01177350bf1f7e1bbe85cc7cf91f6406f175bc027e98b7fec9bfb3dbf57eae86e857ea40afd5ffbd99d1b07abaf98799889f775f3ea472326e7b238ee06123cfa4ec08c3c3f8104500e5d28fe4208c2ebe5f3e47f6930c738bb308f60cd2121433d8584470d4290c0843fea8dbc2218838e31e323888254d8632dca25f09f3ec52c1115ca2ff47cf0b80467ddc48e36b4e1ef9500ff59f4a1434aa516f9f018c2b9e638b72b144da2ed3918b78ce2d9f1bc6716cfb95ebfb78ce2d9fd7eeb9f722ef8042f40250c9440cc7168c4231237faf9fdd636a2f9bcaa1057fbce2ddfa16ae6d07424c8f31eaaa5bca98e8064be0765f287f290807512854a18663aaf1918646206eab8beba9afdd6348f2407f7e3b63f87dc30b9b9dc01b984350e232f4386bdc1f7791ff8253d030f20c900bd7a32daae1e9b32acd803318610d120128580c318ff6285b63230ccf431b3d8790b1e340619d567b0f212655424d18d7e9180fcf61611a440faff5c587c2e6de7b103eb8b09c5107b1269164233ed2b0faf9ee77358a247dba2efed8c2ebc18c7f1d1c47b1e69210468e9128230aa4bf7fd15d8a61100949a5290195319a45296f8232acb32a3718cabf875fb38c65751ba34504f7e3a48a08c424fc22b16c2ca380252894af4c7f04654346a32ce346e35ff759671b775c6e8d35f080497779149988ca232a37f0ee8d23a537cf65611a4b43212ffad9b1fb7f43ebf8327e78f8faa0b70279ecac2212dfd7f07fc1f2bdc2452c7b2fbff593f265f7cf6621045d66b6340b193b1e7b29d669cc49f98c7501ec74a5e47316c91ccd14d11cdd196e539e0b7aebeb357b17bce6ff7b763ee700f3df92142ced3047dfb707c17df3df90884cfea05c97fd1202bf8f3af83d8b8121de7bf3af85e60bb837a628be405789ae7d75c0bafef25df6d533d048ff67bcf62d79da60f6c6813f4c44367ebad3175d4937f67bcf18b6663260f6235316499e882ff0a1f7ed01c0bcc177cf28932008941722feebcfc414e7d662fa412de2fd47fcfa5e89090a555f799080fd7da19c77dae50dfa8ab49b94a7ebc239ca0a8aa67cf26f57031466b1eed19d0c681b788ca3c67b11bfb7e0cd3bacdc97f6fc1debe3cef7981acd28a4a50666b1ecd119446646f63dd67abd1a48f0807bce1ee610fbe867acf728778fbc7ed2b98f7bce3a2a82b1d29415154cfdca6ff47b2e6c1330359e1fabd20929de99ac7e63eaf7f1467436f1)) (branch 5 (branch 4 0x19b7b11b347bceeb376cd32d0933babf47b5f18e09fb32e4dca0fd0c6eea53a92cce7895f9b7bfd20f7f5f8c9ddb67f1d84245f7fbde4bcfde64203f52bfdd66e4c8bef3eeb3e69ca876a0b1e097300769db9ec7ee71080fd7b213ae507fa8cb493c84322854629991b32efba9ce4b32e53afde0c1efb9dc98428c364a5473930a51863118a462c6e57ba9ce5304c23640ff7561f09dde450af647dd6cf31d79ef647dd6cc1df64ce4a6ed775a3a93263ec9fba27e7d8f64fd837bcc8407e8d63a2a0aeb92ee47ef3ef3dcf49f1ef321afe143efdbd3f4a2d7efa3cde280407c1ae96ded6bed0c41ff7f9941a32ebc2d2795cd56bfc7a82e4bf0eeb3d62725fdbf0b91f787b9fcb1587e8d31da3168c70ddbf6ebf077a95bdfbcf0fd1a66b344b45c1bf0ee8fea9e69fe52f598facf97d7bc7eb31f732e30bbdf479bc500c9e862da466b34752258f505e3d9feeb3d62d65dabefa3cde283188e44750f505e5eeb3d62d63c9cfa2c8e11f6e7a93ef9cf86fc523eeb8122ef70b250fba25417ef41d117ddd7f9af33bafead9497cf20179ae314f85efa3cde2cc5f7ccfee274335d359e67f7ca6ab47e2230f50720d56e8f759eb1662fbe67f7d7050f8fdf479bc462232250f505e87759eb16a8969f7d1e6f11888c8943d417a1dd67ac5aa3c11b85bd92c7a83de4e97ec8b8a78ce4f7515ac6dd7fb22fb97db51ceb25319fbe2e73a87d20930c7d28930d78e40da603eea76aa322f42fdf7c5ce752ebdd8fba9c5e07be2e73a83eea7162cf7c47ddbdde7be23edcc8df7c5ce750fa5126184cc7dd4ed547a1263114f8b9c3eea75e2c88b7c5ce1f753afeef3defbd9eebe120ebcf7bef67b2607bdfea99bfb4a41947f75f3eaf22f6f2835c25efa3cde27e9414fba5ad8287490b5f687a5bac1d6c25ff32eeb3d62d7a7bf76f7eb37c795a8dca68d1dfab7baf519f378706d58be8faa01bfe6594d1a3ebf45bfca68d1f6c75eb940e831787c7df1f7f54aef9d7ef38bde69fbfd697c2fd93a8b417fddbd7c8374b17664539e77a874f950e4e20da3166236775e4e0f47efa2fe3ede07be8b47dd48dafdf49061f6d90b117e6968bb171efeb4f043bdf479f8f5d3b73157df479bf43e929c07418f7d1e63ef939f459de07abdb5e7504599f4798fbebf097b947577b53eebbebe7d749eb2855772d02efe922ef781eaf6dbdf479bc4bf8fbacd4c95f7d1e6f16bac7dd6646667dee7fa4a7de05925dc7b77af9338eda42e2ef73ef7aeaf7be8f3789face9f31eba674f9f759eb16bd5ee2e2fa3cc7d2d72227c653367079bf7d1e6f10fbacf6a7df479bc43eeb3cea16de16f75fb77b96feaefdf1739d47453126b33416ee8ae8ce88dfbef8f3eb77df7c7be5e39b5742da49c4bdf7c5cee7d6efbb703df173bb99508368b3df1e93dde7be3d277df1739d47 0x47ba2ba331667c7bea1ab1f7c5cee962cf7c5ceed8e24b9f52082ebb64d6e9018d2ffbd75e40a36f1b68dcfafbf8f24720316c7d1e6f13f4e58aba5cfa5c972906bf8f39ec820bf2d90405984860b96f73ebbf9568640821f5aef4435f41fc131889effd3e4dfd829da49bc91974de2acc895b0468232e32750ee2ada2a4de58ce06d1a3173d2fd43d8a891566d1979f73dda5992822f3edbde73fc7af3d2cb6a5eee7b18b3b1a9f21c2d053cf49efff368f68cb8aaf1b32256a6fcddfd0dcde7b18b351e763cda32d3046793351de5767306ff94caf992b8f67c1b910e990c0f731ea8fa47d8deafbebc8f689ffbfff9e720a3703d0c47ba3e86fffaf57904dbb83e623c91e83793a26a9e18510e400bf0a0a012e8977198f6a3dd1f437ffd13209b4dfc3012e8977198f6a3dd1f437ffd8f648f6d0bfe1f62e9d38a7ff4e29b3b57c877cccc47d23ec6fbebda27fef90414ff4877fdabe79e8c47da3f86f775ff89dc14ff60de9f63ebf7ccc174e29b73803677fd98bdef99f4e29bfdebfd38a28bf6cf90ff90f243a349b636f288b46f9bd7559cf9bbffbe61e066e0c6c5f244a349b636f28a374f59cf9ae9dc1f7af28a374f5d2588fc7d27214f0edcc5316ce063df9057dd5e97dc27f77f82becee97dc27f770ff4e29b24af90ff99c0863ebaacedf20b9ff4e682585e3a3bfa403f257cfa362987c08e3eba2c85cc64e1f3a785e3a3bfbba92be7d1f18123ac8dc11b3ef98f71f499ee4dab77ba26e7a77ff7cc7b9409f139a86e5bd1373d26fd3f6fe5fdde92dc1fbfd6f7fa7144f0edbb7014427a813e3ebd2bd910c439aaebb3ef98f70be89577ff7b59d7ff44a3fd38a6ebef70beee9d993afe929cca96096ad9f4f0df31ee647a253bffbe63dcc8f44a7d3c37b991e9c53c20b23d38a58890ee07bdcc8f4e28252017917f5ee26d9f4ef7744a77ff7bba2536dab87fa714f7cc7bba71494eee39a6d81fff720e092033921521856992259ce89d32230d9ce8f44a5e9230efbb5d40fb7e70b494fddcd47dbb83ba2f4470b7dd47f6c72eb9f7f35d3f7735e93dabb8306fbb5d43a7b6a425ca9efbb837501647185bbd7c6e3bedeb7a7145d3e4e0f4e29751ba09441bdfdf4e2812e549ff745d45f6f5d89898d81f76deec5f72a9e3e9c517e5fbe0f6f1afaea3794ffcb9e6ff66fba7145e33f7ba4a2fce1698403811bd9d9d9d9046cd0535fbb101b21bbcef72e4d14f293bd68e3eba2f4977a7ba84863a64491bd3d746ef1492bf0235dc11f5d1df20bf20ba8b4db251721bad912634180fbb3a4fa4ce94dbf6d3d7a6d4977ddb787dc98cbd920cbafba45ddc1eef902dbf202539d496175169b64af781cc07ddb7bbffb2bf8fa7145d7f74777aea2fe407f575feee8be2600bbc7d38a6fceaeac6b7b6449804b8c2fedd93ba5d1eda6d92be4) (branch 6 0xdfdd69fb16fe9c52fe5efabae9f082162e8f4e296a308bbd3ef7775dab9c957dd25c2c5ff4e2815950dbaec9580ba8de850b78b10ed16dcb349e15c752cf7576b273b85c1ede4d08ffdf23f113c23cec17071e78e0fffda882027840b23c529c1049da6659fb4ce167281653abe8e3c0ed5be0c09e9214914fa1d3225bd237d1e967faf4bd0e7783037049db5228569922de81d32250df47a1d7a59fb4d057d3ee7f6f10ee7e55c46e6de97f3a64411be9d757702fffb8fe76d48115a64897d0e991046fa75d57a543f82b7c1814893a644a1be8f43af4c0826bfcd20c4ec4ab6d1f5e97a168f76f4893a644a1bd0ebd3cc0f1f6ea20d08d7d3e6d3c7ddebc5bbb86b4d60ca0482a22bd383163eb3f936cf369f2a5f34c6c736ed53784671b19004f769005cf4f7884d8466fa5db9f5208a30d045d20893fa88d9139352a9cd7be9ef10aff24119afe17392873cf97c9afa73d3f767880dfe75d67f9723efe69e62d4903a64511be3d7f9cc3e92074c8a237c7aff3736f3c42ea2ee08faff3392105ab163edc8d9463700bff4803a644f1badd662fe591a94b7722c2ca80a200b07d3ec4f1f5d6bc4798f4b0b8c82fe34572511e5667885d36ebacff217c8066d3fb698a98d4d9516583e57287dbc47812c3369f6ceec2fc7d36573f369f9c8dcc0fcda7f4e29208b28262af6444378d7dd442b967a01a122d3c6c6402db537c8027cdb061fed34e7dca1919004f78f4f2017f189aa7fe7f2009bf268a4fe694d0f13e638f2b8c0fce51715827ddb15829b604fee60b66e3bad72db7e729a7627e72c88faeb730f8fb9c9623391b39207f3bc7d73177e729a7396447dda1dcdbcd0fcc1f7e72c8ddc1ebac760e60a105a3e72c8db0459479f2dc0dbfe69b47d71df22f967ea54ddc8b252a81ae573da081e56082ee726cf9dfd2e2c479b052c254233f3945c5722b0604cee60b66f60db9976fd899d7b07304c5df9ca69ce591ee72c8990bf394d3d2b695cb39644595e2649e5dfdc3f919431fa7b9d2fa3cd45accf8ff6b8f740ac12a80abcd5cba7503b05e71792a872fe4d572e9c50ec17bbe3fdae3dd015036e7f3adbab974e28fa177c7fb5c79583dcda6db6f995b324fdb7c7fb5c79543af948bf1fed71fdbc0fe921b503667c7fb5c7ba0560f79df1fed71fdb4ce813fb5067ba0560f49f5a541782570f2b04aa1d38a1d40ec194c4e5b22e8bc7be64a63751e57219e7eb3ab2329910fa43a903e80e41fe4756c19d3fec74cef2eae0eb5393cd85acaf0b65118b8a194fbe6da725f36c4c4cb9a477e5db8a1f4854881164f9c93628773f043821f48653c08e7ab4370eac4133d3b2a1654e75cc55ce9460a86b69d70408fd289e1aa2f72762e7d4f90281c99c04dbfc9db840479513e5492b7e08f2a6e09ca4a70180aa86f8bd7465676e01ca3f695 0x1924f33f906e36e8231de57ed050a3169b6240acaa226e12a1818af56eb86ab3e296cca3d847e06a36a80688ea5ea0cea5a44902667266beb5f9a2bae0e0cea3a44f42523d65d1ed74d54706907d37ec754ef2ebe0ec5393ce05acaf1118bca1e8fbf24bf6d898997348e0576e284843e910bc9b143b4372f08c428b3c18e7ab436eeac413a33b2a367d73ae642e1ea30547db4eb84047e94510df4bdc9e0b9227c8148e4ce026dcb9db848479533e5494b4b11e5544a4e521780c05642917a3cf14edc0595bed2a2a47e70f9062b63c231df17ed950a62d56d942b4aa627413e8c0d5bab75bb5c5954b8653d847f06a6df406bf35bfacb3a96a1331381c99a91a97aadadcf2cea3a84a82111ebd6a8e8f6be9e5a54f53f94d6ae678f24dc9e64ea3b06fd3a94dcf5a7c55b3d5ccf1a9f1e4993a8f01ba8fea983daf92874c15f878f269bd3f491ec7ef2e3c9838551f840ea038d15cbc1586fea9b65c494f827dfac7926c74e228ee2fe5c93caea46c2ea63462da6d53125d3efd3fa174e22e4eb7fd96f2ba8e4536904ac5c25ba94fd2bf5f4e2479e7e53e71b9fe8250e8387c08004ed056b3c90488b63c03e0f74ea431c98f86a9746751f837bb479f0a62f829f8d02920f17c1c6ae63d11135cee53e76e10891a65528fa4e4d8312970a987284ba62590c52aac0578e62837259b37e5880b484fc0594215bf680632a31bdf78924e256c481c85c39244c226e4bec22c44d5a7cc9e0210034bb15b84bedbad4dab52f73a75b33a92d015caacb1758e5267edbad4dab20496814bdce9d6fea17b33a89e7411fa1c50c56adafcd1575a90f3dff250e703a8b99ad49345401fe3e33a9207263e3adf7f93a8a03d157f94afbfc675563a5633aa685fc43d104254d84c198f8cea298df165699b7c09d4913931f19d4511be34eddf32751446f8d3f2e24451389456b521d55da5ccf9b319578a75148e823fb4b72e98e4afb9a75ab73f54726ab5a99af174c65985df37368a99026ba55955b71c74e99fed85e335fe335d3ea8a2955da7e67b5c47cbb6ec5d7f8e5d21d56b5335cedb6da6b9d3500162742d815bc517964f85f8c140ec12b99fda05c32624d00e039f9d499700e4c7019239f9d459708dc070b9fa6d99fa46bdf01641da25456adce1b9fa66dce34a93bf312a2b54330474f33be66a8474aaa99fc948f19afff1ade955ccf9b90318c14651ccde0ed97c8d5a6be32cc2e9877953138acab1d36818e9d7df98a6890d3ccefa7114ec4bfadc66ba5572079be4bb7f19727c78a932bcd5051f9339f5ca60798368320ea1a624fe9ffa6d3f8e8d572079b9992e27a62fc5d73ef9d4875fa01014d48e478b35357fe2cd07c0b83907cd73b16694e0a82e560e284078520415cd9bb6203830df6cc28c7faf1a751871bfd78ce2a98a181e1c8d81279b))) (branch 11 (branch 9 (branch 8 0xa01c54ea50f0188589c99f68ba5c54ea30e7411fda29c552a10f783c41013a944b8b3931c5be7cea3123716f9f4aacb4c510af14993a8c48df3e98a271a62957b87c2310cd9ff32b990e28a078b2c70fcfed2a64ea316372b487c5ef993a8c60dcea6f16451864ea31a37b0d2af32ca0ec51b0e9e4c75147cc4a8af9fa65a6f7f4ff9bb627eca28ef14909709993c91d7eceaab32c0215da0fdbf7961448695063f964ad27eda38e203b21c7762d6fd1ea29c63869fe20ec149f842213727c6181c72bff1d65a183461a6a010b62cd48efe8fb23aa3f31c33a8b07411fd885a1641c34d8cdf7f1667947d605559a83193a8b03d45320e1a4b5f8f2cce2cd193a88e3d453214fb3264ea239d047e8455886a2990a71d66244b2d3f2d5e291d38fe551c76af70f946219b3f83177ca0ccce19fce51904c9d4461ea2899d1a6df9c919faa383a999621e95799e2a8e0e90a6cdb2518c3f54d07ec8c62c50f31f39bb621155ccc7a8aa64df9a558e9c44af32cb17a6bf8b33f3002ed81d12f176254dfc185db038e7299b73c695b62f664b7e4838e729b679002907568348d595fb7e62d02b4017af0c018af0ab48d4dbfb465c3df28fc971665fb7a1ed0181cd9f972c8cdb497f8e12d28fb6050f6b465313fc5fb4c51a5cb1da03c092d2fc1e468d26d1b94536f6befe22d55d4b9a1d2abc49778847a5fcbd4b2ef961e912d5575ce561b974db8e25fae72b1fabbf92645fe7a8ca9937cb4cea6d4d5388b17cea6bcb4c69555ba24c5d9b72b52bb7188897f8e729fa55a47345be74d1f50b1cbda31247fb2f885fc5ecb32fd9f8aff6332126a6e0e9b838be0e2cbe9892665fb3f1a6de25dffa9f56a7124cfde8ea7e65fd4fd2fd89bcd197b2fdb27e3fa557cd70827c2eb9f41eac7e87785234d7cd73a6935232c40b9443f0af37b2ccbf17c6994643daa1175b726fe34f07f58c8dde308bb82edb778f780f185d8a057b8e3b6c76cf15228ac28f39f95867ed5994dba158eda0f85280bbc7251a6e0a095d933afc70934d140c2bddedc319f4d18b7194822a0a77972a903697532ad3b86081b53918629dc8e40db1fac8f4e836b7983ed505e1de27c25a97947f80e41ca5c45652004aae41cd571899b314c9feb52e28f900e52fe2b2900266ea9cd571892198a545c7d53e58e92797aa7aa81d2ac07c2e72b5321ebada40aeab734494be7430820be5d327fd2ba4f3881f2f88b8d4c3d6c6a633a66d35972d5368bcf185363cfb9f5fc74aebf2ceaf4c89394d7cb1730fc5d9939593f7e9911b68d5c7ff84ae3ccd56c6951352a20223c74aebe2e90f83f03e5cc8987d26b36aa6cbaf9d5e9e71c8136c846b2fe9db13b1a008bf0949987c695e58453557f15ebaa39766c8b0858f4ec247c252634bffa93363cfb9fa699793f959a26026a010b0b3c9033f 0x8cb84e42ff262af7874cdbf2e954dad234fd7d25c3e14375698a469b55d32799f2d99a6c674f397e467cba494a506b7f8b9136434ede5f4fab4d43e75abcd799352f9db0c902f96b1721e8adf96b1667e5ac5c8f58b90f4417ac5c87a34adf58b334fbd10415840dcd5e8fd32907c7964e4a324d252485c90285242e4810b251c7299378c28d8f1ec2c25a8a673a4d0615ecb8f02b2df946e171850c2927592ce6ab8df3a9be547e4382e4b179166ee5a94d7c20a70fb87dfa9560cfe3373f4847ff1a7c8bee18160cff2bd2ad34af00aff6d993157995d4cda04b96a9b7cd8a6a9bc5b8b356f482644dd29a9a04b578c22489e96992f9c9ad85df96b17b2e13712cb170d3ee1f70df1b7e8d7d63481eb1a7cdaebeb1a4d84beb1a5c2fd7d3292bc61495e9369bd746432c67eca8b6167a9530d205e2b57471ead5cf850a4bb2b0a0d28e52ebba41e117e1a52c7355c6ffa9540f8694b1cd571bfea40f97c4aa611bb7a8d532ed29bef2a91d33005de5df2e43d5874a65f564d7e74b7f174b5fc7394d2ad35ce9a911eb12bd154d32f8c2024b8edecf1ec2bd00c0bc603e146f6690d574e22e76d3e352e16df8caa1089827e532c491a4b6528f09dc53a66504545aa7822b9e5530a5960028f53c76a7298c6e70fe0d10edd7997d28939aae37cfa5503d28939aae37cfa78c24ee566593964e46897c6d2983c81a11ec2ebf1cff8b12f49d933aee9e30a5cb857fff1dbcfd3144ff9b0153ede9ff837a7eda82ff41f4aa8a2bd53e1aa78b1d36fd05f2d587494aa7a093fe6c74c9cbc74e28d1894b352c3e3a6d589e725e4a225358a2d53cab1d36e92f3f22554035f2ac58e94127fcab1d38c00a28afe24f64afd042ed49d4a92a8f9b03814d29467cbbd257eaac111269c445dfb797029a7f814bfd36551b7a41941b89a98ec1070c95e92e2fe10285b7913ea54e46c0bc61491a991f10e135ef18c892fcfeb741a35f8eb2b90ff5c107d4b71c7dd2ffcaff54fa6dfe0bdd32e929415ffdff95ff4fd3894b2c3ee9dbca9b4662203dff95ff4da72a001effcaff2a45282bffbff2bfe9c60006e2f8eaa3d170bb7962d9efd3fd7b08322c832cf9cff5d414d92f2511b67e46c68393c4b901332e6bfcb8594f20bb2463a26251d347b361c842929481e44ff22a7228f23f791f0e419d8228f63228e8a3c52437c0df039648e09499c28232d68db8933c97e22b017dd8cc0ac0c265a62da0813027a2568cece2e240313e13d00229a2d69465c41c9995819a3933809b64a9db89a11e59b3e54a72c4a11e59d394a7b80c067d0dec5b2c5167f19d9c252418d70d67c0dbc9c08c5374229db7f4ffd69e205a56584d89c20332b744effa7114b5b62650a0038d2a375a3adeb5f19d4a404de1ca526cd4a35d12b45b5fcf4676850a5a4242f053b38b89211fa519) (branch 10 0x6107265d60660e4ce026d9acedc4c08f2cc9f2a53563511e59b394a7380c06750deb9671ef2767094d86d8ce046299a114f5be286f2567442738756ebf9fc6708cb06dea70068b6895adee75292136272668d75bcd7f32d3b428538bf8324fe74058cea52c7262c5ff4ed0a1491cb2fceac68524f6bf19aa8538fa63a5d7d63f4dbfb105fb5f429c57431f4c15f9d58b27a40bfb8b57bebb13e214162472ce2979d9b33c79a2ec5affa14e0253984c53336678f371f4d0a5426b86e6e1b6ac63a6dfcecb7fc7d9cc2ffb1a33edbd536fe2d7e765ac685388624ba7d9a8ba14abdac651cc876b5c44b1e4f47f3b2e69ff3de536de16bf3b429c41ff6254274f25bc52621c782697e328fa9c81a761c786083484f14d99abced29ad7bdce119e0c6b38019abf8cea53e7263357f1d6f6e793b428539c36aac7e23be3f8d8704834ae9f9333a77ed72661fbe14e2691f9240f3a1ddaac996ce119e01fc67529f3931fc75bdb9e4ed0a14ce91cedfc53cce85314f2b2acc9da1429277d3aa1a14ff13ff692c66ba557c01bb91c74fdfc772998be33a324a4e1d8cb4c54132ed9585aae853204d4944cd55b7c71d3a67fc7728cb8cd7f4aaf80229d4f829dc5d73ca484fd3309324ad258c089882c815a4b6cadc010343e2945824333053f9fc3f224dc51f52a457e529563824206a64f3534836c714e9edfb51955e65900f1d66d9d4a8d9b4e4c78e336336b37bc7676850a5594e89f90a38c78eced0a14c15fc0d653f7ffd36fe3f5428df8352608341e943185804ea54e726336336b37ced0a14cdbe1f4907d2b02752a739319b19b59be76850a60e3f485bf2e76958ce91d25fc78a908c7ef627d0a77df3276850a710277e40aa1a14a67fc66a678cd7e9effc66ba7e5fe35bd32325cc155c752dfb1a786a43f1de076a2c4fc1b5de99d8dfff6c229ddfab07d3ba14e7da14e0d3efb17d56bc155d0a710b1b31d3afbfbd42998efde9dc11a50a6d8e4877e040ca14e229d4cfe1e08016e335fe080319ae9fc6b7fa5578edb020d60c7eee47bac96ee60d8de2949af6e4d3df0d312758935b1d9b9aa18300cdab94c0db1cdc4b83c74de1034cce6380dd6c6dc747422a34f8bacdacdf48769ec4fc934460c7ef4ced8e4ce4a67bd25258125b0487bd7fea79252582adc7793392c71f823199c94ce4b63017b07a27bd077783ea25f77f87c78ebdb96a7c52ab047f9fc314abd8d65b44bdbc556c30fb59eaa0fb5a7df4352042b8b1cecd99a0a857faa5186930db45478407853c2de1d3a9551c98f0b786bc3de153b428531550a55c35ec1268356c3beb616295d9ecd15ff19f06bfc85852407db0ba5e173a9559da27267db0db61d6c3ed85d2f0d7873c3de173b4285369e9fb1d577f1f8c45fe2cf5399c63bee7dd338803f9cf22fb4295715f7c150a663be 0x990efc0819429982bbdda0f26baf8610f9a127b83014eeff069285326fe0d250a42d8abd7bf06928536c2f1d1d02fef725bca3fc59ed1bc3b57627dbc828ac3c52c6710e0fe08dc1eca41c1c9dcb1ce9bb4f09e7a4783522fede4ac6ffb791b792a14c5629e1df07d979b178793d542cfc5cc56f25bd33bd98fc9ced0a14ab5bc8e4ab8882ff72de92a4b5fdea772930df78a45835964acd99e4a3d31cae4aa184ed0a14aacfc1698a2e5aa3a82853b45d15950a551c4cae7f8793d4fc12fe311bb4f260aae85381fe0e1518f17f63d4d8df8bb4a985f3341c13b608df033c0f3ed47f1538a599ffb4fced8bb9e43e3823314b4cc25b55210f099a1b68edf86aa57db4f55426d877e580d1eb19aedf17fc012e6a1fe0836de51f9017f6f276f28879053b56a9d83094297e4df94d7909d9c7bf2b6f26b4fb695ed53c4c24e12b6bf626b794c0da6b099c781312bea71ff1a9b090b4c2aadbca6fda9d54b0403830993c6514787c3b69627e0daccf7b0462bfef4cd7ffc184c709810cec4d81bf51fccf7ade4e85295b7c56efc826b843c25f907e557f54b040258d794570fca21e4151ade633c9b7f819ca62b3e10fc83f2bc73d9a2a14ab7bf214dbc9d8de5dff43843c2746da14aaff8450a71209e211e36bf21b6fcc3a8be11ac3a853636e25985e10fda1b0c77f1ce70f3c80f857fce7af0964cfcb7f0af0964cfcb53ef0964cfcb5f7f1ce70f3c80f85784b267e5a955fbc27012ef31d0fe15cf69c05199713b801cf4bbf857fcfcb53efcb60209e7c43013f2cf095efcf2d3970ae7af097e5a989d784bf2d14ef13f8d73d64cfcb1f8c9e3787e29948f58e126c81da93df60e2e7bf14993c3c1c5b61a9f63db308591be877d838b836e9e68979d787cf78eb6a60fa920dd9771f86114e4fa9a9acebdb47e18367a6a1df17ee4c32fe1cd5f435de0e2a929e6b3c635cf78eb37796184e1a87ea693c32f76215f438f0414f7d1f86121c3be09fd37c4a13e46ca2a42d35abca652b44a4f4d658daf7d0a4949288e7affa7184d74fd0a714b09add106f7e34e307d0c5b2e0bde07e3c9119aa7132ebf429c5b2dc43c71bfb8301fe220be853b8878e37f61db0230ff6593b734084704004f3fb2f62dc183d964adc43c764f4a7bc6a1e39a6a100bb0df44e37e69c0dfe2d9624227a4bc8d424a1a067b3a9d3433a9a63de8ffac323e04f1e03c520218830613ed269cf005d7c4142991386f4b039fe22c418351818ea7031c9cae08042a87fcf03e6460e652bafd3b84d7e85248317fc0d950a72b14c840c4dde12880caa8d01dffbc66b744b3e01e1e67cb0c38aaa2055a907e274ea55bdf8d39da0edbc74d04e51aa010fa93fc39ae01f0a4e4870081eaba5707e853890aecc842315de279efc40fc5d6a4d48be2097f4ec3f3c410f3c429e5709a5e136)) (branch 13 (branch 12 0x579064f601cf6c1baeb2a390daa6fc50db39d7a5b88239a98c7d6a885d739a142941b837e6c09aa57e5ea9f4299909417cb5213229bcf096dd62bb426b179bcebc0a080bf2fa14c68de57c0a0982bb426a588a81baadc4de29eb03046bf1919e5a1d978118a0d93a88a14e6f617df7bc5da6f460fea037f51487cd812e8538603018d7e5a934e709b2646f4d49023e59784d12a5f0dff10e60e5f1555605aaf64e9d4db227f97495f24ffac14a0dffe1cd702b053372fdd14e3dc0920fbe92d1b0d81bee2f98dacab02977f81bee2f98dac9bcc3c10723a1f8292b4dba1689937081e1d007e1843fa55e59f69ab3209c8b335375778d081f3fc77b3cb43ab17c29b644028be917f8e64a25632fefbd634e7c51a29008bf9c28958cbcae9f0bd4dabdbedf09a9205bb9a95fbd969ed9e64e043961ca03958f4d68e1c0969e1df27221220657966ca0e08d6fb91f729f53c3cf0f32d5cf872d3f537fe0db9e80f096b8fcbb40fe30e5c6a633dc7d3139c724fae6c4d724e0e8537dfc73241b4292e4d79ae2ee0cdd3323795ae247cd4d635f49761bd1a3dc94135f9add1cb2445fe3c56256471fefbf8f158d3f924c5d990da14da4c527ee31c9008bfc5625642ef5895929d0a708c432844d20848fc1b73e19a4f0cb4e0e2a79ab30c2460db8832adf11f01eff7e42c1ba39d7201a9affd34290454aa0101358bfd53e6742998035f54fa14822bc959e01894829a41cfc8fbefa710cf8444d6711f19a4f0c910e498c5053c6474f5066fb06eb41f8b8ece21b540fe37ccc155553e633a7e5d26ca3794a0e18c462ff2aad3f285668771982aaccd53f19ecfe4d330007b30555fa7e941b3c093b095e38ff2387c310a3aa518c9d88f28c608840f97862ec757249901f2ca30bd9ce31ebafcb58375a5d67c1c794f935842354f87a3a220048ec3cabacc1fd9a86ba0b4e55c46d413c4b1f790f427ed60fb79b2cf4253ccd6d4116717c4f0cae8f8fb9824169da07c3c312c03fb93e7dc63980e2c6c60c87e432d3349d0ee53c72098e4e1c8cf91c3915f90443490c64aead83d9a7d88714267bdb60fb46d5a705b1c555615707a68cb561028e1fa1a4dcecf711fdaba795e393afab2c5bd25697e33b389ed17a7b119583381d6b5e92b4b33389ec07a4ad3aadaf19dababa14b6049ffaba12d63b27cb821127fb723cb7ccc075a76aeae8527f77bf5caebdfb0bc04ed5d5d0a72df3b1c7de0a7bcbc24658cb4e7846abefe5ea28533a99ff1cbd465cd756aefd35706f27f2f018300eb55d3e0b8e5e93069285397a3b56c7474135fb38baeb55fe0a86af066e90e9f627e5e3e6776cbb5b7dc59ebe99e2cf65a4d72b9e28f0960aed9a473dcb58dbc541ef57b9651e10165bf19dababa14e615b5b693f4b7f2c09dababa14cdbe04ed5d5d0a60efced342742be3 0x1029ef2f094e5e9eeefd0a7105f7e853962abfe27e433e53bf64f972e119ef06028525fdf65cf5bee0dbeab65d418b692bbe23c2fda84f1ebdbb31c146e7b2fe62cbe246c35742989e8a0e693a7a1866450276aeae8536f03f628b4c5f574a6a28cfcb76ae28ecbce5c4978a4b4f71bf2e333ecbc1d9845bf94ac170dc5336feb13ad5b978b9efec4f4c52c0f2f4693e1994786e34f63312d9ef1425e3841a6aba14ab65965c667f67e177fc362e85336ff0dced5d0a72c581bfc0f9d4d7c6b86f2ddabcbcde6cc6bf4d5c43f0df087f2cb55d0a7615bf8cf78587c2bd2fc1fcb2d57141bf965aad5b2cbdf865e94bbf8e161f0afe6ae999fbf07f35612fbf0c04fc09bf0b4e4f4bf065bcfc5329bd63849b05efa14e3b6c1b6d99acb8072f6ea4edd9acb8041dab6484cfe5c4f97b6527f6eeff97b752bb6db4c6995e9b5b4dadf0e3627c96aba14c1be3f0e0eae9fab42f3537fc0f233d6ae159620bb8d5d38542821665ffe1cd7034e5f70e73e8c6612e00a103c3c4157491704014e5c8fc8f81a777e16b6f29207e5c3e25c6b2e843bee9cd800ade25d5d0a72e33d5fd5d356846002bdd58177fceb5214e2642f2cd97361b8d5f4bc1b73e5e5fbf970f896f4d369908d008bf9745896a57a14ee8be379721dd775df1be411954cd1b759ae603f0b43711eb2c11ba757a177afaba14a6bd65e5bb574d5fac0abc2195c7ba9afaba14917f0b436b12a6abcf60a76659f0e5ff726d047cb5244bc1c9b6d3471f8dc3de2923c03506935973c6cf194facb39aba14a6bd65d5d357eb055d0a48beb17e357a14cbdfc10708717971ccd65a339f0e5ff63e5a09909cab5cd2d37f0263e115c0af79b4b617a139ce6fab84fdbe1398d22d96b5b5e965761240f52f02b69457f2e98ab4055f9456ad5bcada515cb2e04c07a97815b50068e3216b6bd595d8797bb58b95fd0a65079a5277fd9dbe0904105d9da9090452eee5edcf85782ec871664ee0ff1ec6766ac9206fe666dff47df59a1af66d6fe9fdb2af4bd6538723e4e4ebe4100c543110df0d8391e7dfe5238e56d0686bb1424560287e5e2786f642fd99ef2fcf0946b81acf42b20456bd25699c4f75dd5d0a5db01e45fc54c9fd9d9cd28fab6713dd7757429cb7e07a992e23f66ae8538888d67e4fced0a6da712aee765498a3bf885f8d0d0b5bd65d472160d4d5d0a731b6b7286bebbaba14c748bf9ee9ab9ef6b8a4b8c2aba14ff1f5149ffd01495cbd6a169d00a576f870f7429cf23b5bb7f142f87baeeae853823782ff2ea0aee9c11be26b693f497fc50b842357429b94aefd0a79efd7757429c02b7c31477fe3b225e6fb13c3dd774d7770a7f19c0a4ae618c4a95fdbe13f7c375dd39fdb5def9fbe1baeeae8539a25f5dd5da34fdfe3b2276a573f7574d5c521fc6713de13d01c37c2bd35dd37) (branch 14 0x2251cfd609786eda93703bcefe39797c1b796b02cbc1b5cc72d5fdde5f545c798f76a57579de5f2f6f6f56c929aca22502ad4fa79e10eb6ac471abcf0f7b2c21930be930fb512bb8f3a3f663447400fe308677620a743eae9abf59620a4409cac660138c10642343a5cc1f3c2196634339a67ea2121703ec4079f5c6bb635590187637915cf0f7beed865ca3a20ddbed659e28f45db0cbb3a503e7e1010442ba6bbbaa4d9724ee817836e7c03e2f277f6516e469381d7c8383570c0a3fb0311414ac345189f3762a1296b5dd5cfac03f2a84753df1be08cb8cf79affb57aee290e3978d43be11c37c3aa8d7035196d4726479fc7f18a1f0a494239eac7ab1520a5af723330a5dd5d0a4d24569b42c0e05f0eb9edc93f2da74357aef5deb59d9fb9f55a9f858f6b9de350bcd069f35e360f1d8b2bbc2a7cc6fc6772747b5cef039ae063cc7847bbf5aa3aff9d8f31ebb16aba00c54339381daf54ad499efa6e7072a56b1ec339382c56ec63b573b3dcfaecf0b9a2d3e0e4db4387b9c69d0d5c451bd797d6b3b3dcfdda3149aeeae524562b02cb59de62d467be93093419ae62d8d5dd5d0a6dcad4da4da6b7a94ca557292acaec8f5f9b75dbab1136ebeaf1aaebb8eebe6dd776d11b7a43d6300644c763d7516b8b9bee57b65d1884c440222d6a13110088b87c0d1395a6d0dc72445882853f900790283aba14a1aa168053fdf10afdd3c667cab354dc889226a87bc3e0689cd5d0a7357b9a07b3af6d5db020aee05575edabeddb0dd722a0e47c7ec3a40f76fb59dacb43542d0157ad7df6b2fd67757ab4bac0aeebbeddb0d7e88bec3b7aacb13b56cae4efd65e8522776c46dd776d42c8bec3d7421155caf45036ebbf42779dc6687654741a103b5d7b6afb76c382f9720e94d3c88c39381d677676a18e0c403516ec018bf738506cbc7eb5e1d4d07d433b3c3f6a34202d2cb58162810428953abbaba14beddb78235e283eb552d42fc4e3e038f57843ab5dd5d0a73b7e2f8e1dc501c72185335852a1a79afd0a710c4557c9827f90c219ac2150d3909ac4312a150dc0fee1e26bad743861e1d6b5a7303b53fb3f8627f89654295dfe5140afa7861e1d685396fc85f5714371d99d9ef5aa96bc30f0eb50d6b429ad6d836316db69a5329544a4aee3bbf8b725babad6ea33028138a106353d5f280ebbeda86d3350e9a0b0ff28cc85a17dbb6eb6e65c5f2f778d685f6edba30565e4707aec1a96fbd59d71f35aebbcd59dc399dd3a1b3c2e893861b7043851d5ad5d0a5e464b668db9f4bd9c0df149d1c81d9c3afc2755d0a708bf22df8be0b880673e19ac214c8becea71033d9dc2770c3c3ad5d392f6a7f67e745f19dc2753b08fef5e1d787ba3aaf0ced4fe1e77bd7875a3aacb7ef5abc38bdeb3eb6a16fdb15b17b4d2994ac85254515d20fad661ca5b75 (0x19c102714204b445b9eae16751d574fb3a8ea50390b404af4641f35f8be7ba1b07c35f70b39e5acb47543429711eaed86a9f3bdc2ce796b2d1d429ca5f9abf2df81f8be2019cf2d1d50d774d776d836ffb55b7ddbd5a694ca544292815656a56e516b662d95fbbd5db1c8cdf7b07303df6f570d70acb475435ad774b39c2f57dbb61a47daf7ab86b8565a3aa1a70e7e42fcedf96fc0fc5f5dec3e7df6e1ae1596a1ad6acfc1fd9fea7f09ff0f70d70a6aec52db0dbf2d2b6ad6c56a369a53115ee52502acaeca84a396755c6579db8385eafb76c722a3bd83319eeea23f6acb4715ed5ad5d2cbb39c07dbb61b42dccb48b73ade16e56db6a1628c6c18bebaaa25657a150d6b5dd5d36e363d6ebb6fda3db25bd5a66913cb9d9c4f73f73ea1a303690df2189834fd14b63ed28b602df56d9b41b1d6e16896eab14 <<< 5680)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1248d44010ce2a65d90eb63b11dac2790cd80b44b17d7cee7daf1d0da64ae9e84e6b111c4a35c1187ab6702d87d545614569b559ac0a437572a558df5567d52a6572a932a42629d444873a8084d54f27949ac5012d3a9a4d10530384e4fd2d9b4a51d253d486651e8ca868b414f456a9ca8943672a6854169d027e1d6a4fa7a689e34a773a4ece54338312726ea09b1726b3452ccd373298960b2619818e5ed8511a5492e969ba58a695b5db72a949b2501793c9a4b2491c8a43208fc7a3b1c6cc6e35196e4622e308b0622b1489c4a231087c3a1b0c85c28c1098441e0d058240e0501, 0x2b5f5d5b4ce35c54483c2302e25a58e103613e17605e43403a591955442f1c0f0ee0154d3d3b2c05dfde33dd35dc4f29db452dda38d94ad8525047465753564ed739d6d5d4d3d20a64d1d020cf14301bce1d16cd28cc0913cb3463ca412e1e0b2507c94b31c83f100cc7c61208362a2162c5421f0d513201c4c32726c2c1c0bf1abebdbcbbba11b918b8b7b6b5b424b3b204b1b0afae37adac22abaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a99989796959493929190498f8e8d8c8b8a8988878606858400838281, 0x120c060d078d028c8b0304058a0e89008801871186850f1084838281, 0x23160c179f129e9d9c2110131f1a9b06119a14209915981e0b970a0f960e95941d930d04921b911c09190290078f058e8d088c8b8a8903888786850184838281, 0x10002850384048382068105, 0x7007718f06c14706f1d70b7, 0x8dc08dc08dc08dc08dc08dc08dc08dc08dc08dc08dc08dc08dc08dc08dc08dc0adb0adb0adb0adb0adb0adb0adb0adb0e9f0e9f105411560ecd0ecd106f11550c9d0c9d0c9d0c9d0ea30ea310cf11540a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c08300830083008300830083008300830083008300830083008300830083008300ca10ca10ca10ca10e9e0e9e115310570a170a170a170a170a170a170a170a1708180818081808180818081808180818081808180818081808180818081808180c620c620c620c620c9c0c9c0c9c0c9c0ecc0ecc1055104c0ca00ca00ca00ca0115210260ea80ea80c5c0c5c0c5c0c5c0ed10ed10ed00ed00ea70ea710531151066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600ca50ca50ca50ca50ed50ed50e720e720c9b0c9b0c9b0c9b10241073115010210ece0ece0ea90ea90c580c580c580c580c590c590c590c590c610c610c610c61106a114f104f10520c630c630c630c630ed30ed310d610500cd80cd80cd80cd80ca20ca20ca20ca20c690c690c690c690ca40ca40ca40ca41025114e0e1d0e1d0ad90ad90ad90ad90ad90ad90ad90ad90ed40ed4114d104d0c6e0c6e0c6e0c6e1020114c0e680e680ca60ca60ca60ca6101c104e0ed20ed20cd70cd70cd70cd7, 0x101910551044102f101c100f100e10e01015104d0e0a0e0a0e640e64103d103b0c1a0c1a0c1a0c1a102c10050e200e2010df10de0e140e140e300e300e1b0e1b103310dd0e1d0e1d0e160e16103510dc0c110c110c110c110e280e28104f10290c180c180c180c180e090e090e130e1310db10450e340e340e630e63102d10da08490849084908490849084908490849084908490849084908490849084908490e410e410e2e0e2e0e1e0e1e0e0b0e0b0c240c240c240c240e250e250e070e07103810d90e4b0e4b0c040c040c040c040e310e31104a10d80e3f0e3f0e100e100e0c0e0c10521050104710460e120e120c370c370c370c370e080e080e360e3604000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000e2a0e2a0e210e210c220c220c220c220e620e62105710530e420e420e1f0e1f0e0d0e0d0e510e510e320e320e010e011056104e10d710390e270e270e260e2606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606, 0x40f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f04100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100a020a020a020a020a020a020a020a020c060c060c060c060c0d0c0d0c0d0c0d080e080e080e080e080e080e080e080e080e080e080e080e080e080e080e080e061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110c070c070c070c070e120e120e0c0e0c0a030a030a030a030a030a030a030a0308000800080008000800080008000800080008000800080008000800080008000a040a040a040a040a040a040a040a040a050a050a050a050a050a050a050a050801080108010801080108010801080108010801080108010801080108010801, 0x8020802080208020802080208020802080208020802080208020802080208020e1f0e1f0e1a0e1a0c150c150c150c15109c10210e060e060c1e0c1e0c1e0c1e08070807080708070807080708070807080708070807080708070807080708070a1d0a1d0a1d0a1d0a1d0a1d0a1d0a1d0c0b0c0b0c0b0c0b0e110e111010101304010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060308050805080508050805080508050805080508050805080508050805080508050a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a040a040a040a040a040a040a040a040c0a0c0a0c0a0c0a0c0f0c0f0c0f0c0f0a1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b08080808080808080808080808080808080808080808080808080808080808080e140e140e200e200c0e0c0e0c0e0c0e0a1c0a1c0a1c0a1c0a1c0a1c0a1c0a1c0a090a090a090a090a090a090a090a090a190a190a190a190a190a190a190a19, 0x604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060408030803080308030803080308030803080308030803080308030803080308030a020a020a020a020a020a020a020a020c010c010c010c010c000c000c000c00040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040602050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205020502050205⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 11 (branch 5 (branch 2 (branch 1 0xeb8f5d060c2ebc306023c8a4a33a8e9f3a9043f025046ea52f209a17a878c033ac6eac1c5e4fabbc8852fa6dcc0c2c0fbaa2adff824a73e29a6a0a0914892a6a7cab2adcd55a8815e82463e22a22b195bef2b77132e5098958a9cbf608e5777e415bd5b562964957dde196e9e2095ade46eee370d1cdba7c0de0e539d21d210ad92bdb2e10924fdb9e437a3d4d8ad4d27ba4e00f6ee0490510dd9f1300b40e2bd1dd2e03f1f5fb05e2d6926b0151753d626be456c1c0acd60df025090cdd383721d8b575b02d8ae86b4a925e8a3ead3aa5465517c8ffd1fdb8a6c16e5fe13c426bc4fba5c454f6534b987cd7acfab6275d4c0ac1c23123eb9faaddcdf53d1bcef85f84950a25e6057bb0628df567d4d9f5ff5bf1af5c98ef40f0af4fac7a9f3e64400945b084276c822fca41122f4da4fffae735654180da8ff8bd7907f087f1db9342350f1804f58ad582cbc9957790d4db9818583b753d507e0838a29a828245224a5a9f2ad2adf2a61048c55c90a36e60613d555eaa547957b8996284c4abd4e5fb1cb95b3f92c6f55d90355e828956dde186d5f104acef23577db868dedabf03782d4e7487364021d5d54515ed97c849266dd3c86f4e902a6ca8a693dd204a7008d9890710d8af1301640e2fd29d2e040fa35fb0d62a692e5475240f0919e44f665eec1be0a3ab090cdabc1b90bc605c6c0b60aa1ad2a4a1a298aab2ad6d60d4651b7ba063918fb5bedf53632e5fe73e21376265ab71151d8ae97f0c81e4ded7e15897b32c7846297db9f633b9e29207967a9f33e732b14dd997670628df5dfb6f3e07c2fc6bd7e63a40f4fac7aa784f2bf2c251b0690b03d055acc08fc7925429452f315ba4ca901f3a683f901d9fe80c0850a494acc75d2a781262302174493b644c2493ef4cdd298c4ae9e80e5d018ed310e7527782ab98f25ef4c3137a7a5f523a528a6665f74571679d43c812d725e4aeecba3a9f49a9525e47cba4e9c0623e7fa0992a2c17d39d6c9749f548ae9508032e239d473b264a9bbdecbbd516064192d3b0d0cdd33044367a3ebe2cc4d29d459862b97f13f1432a457ea64629c54332ff9648ce8afd73d49d80925f4288670bf134a7618ae5fc4bc4fca92ffa9970a714fcf964b8e97fcafd49138e1e39e38cbb8a24777a0925df948e393fe4a600626f72a458538a7e62c971dea789c61c4dc4eca92929c53f32e3bcb3d4a73850a694ecca5de583534c9c832783c194383f852532314ed51a462a46a9e4504959c29729195732e48dea524e013c3fe64f078150d5042be2fe62dba674b9231d624280e39d4f4441e2d6e9e18a3f3fb9cb851cc73458460e00cb92e04f2a1d400e90c9f51c707f07f07500e112fca421218ca20f09613be783be783be9c14a9d62106527750fc49f6f1e65f71b1643012a1a65493bba63bf41e195a092 0x362a62ae5495a09234b0540aae65874ad04f0fd1a99fc6a81949f8934302fc542ab8656c56c57ca92b413d62592a45573e1cb0e827857ab1183ce72eb722ef39200254b4ca60f1974ad04e2707772a1522a79823bd5909c7c4976994e88fa2cba56821f4038e38a2cb92e0e071c0e3c87f938e0fe374a83f8ff41aa41613f8485374dc5fa06ea1c707f062ac8742832e1412962092c0ea1fff061085613f9e28ff00e87e0a773c0e023b6479c92aa8495b7a92cc657ade58eb33fa61f5e9d5259868ad15bcc152cc352dba599bbc2d616034ef51962bc38b3b3762d4dd9526e82cad15bccdd2dba6ef1af0babe40a1582b39869dedc0d18c1f133da60d2856cae661a899d05fad9d38ee50ac95acc16ef1aff24028564ad660b778d004cca0cb49ecb0f2dfac9ff56c71c9ff445e7a3e2964d57cf854b6e82e5b966963f8065765832d050ad95ccf8544ce9660bf5babc896142ae56b3e1505bbd644b18afab456cd5cc85455137854b6e14b3e17570195d962ecc7ba855cad67c2a0b77aca1957c83878b64e5c9fa9aafc5bb78b64e5dc5bb52f4f54096391a50ad95ccf85417133bd6e97d01a99c32c2235f56c18b7fa0b525b2b85773e151a74172df931d8142b456f32dbbc2f8b5bbcb44ade09b9e5c3fe65de0fe33e14e89a3474e0cac0cb9c65d0544dfefa0cac2c51b1bcbb8bb0df89cfaad372231fe071c65d370e196023d1c700cb011e52dd5f57c21e3ff0929a0cb6ff1fe82549621a5873e757bb4ff7a8f8e24eba5bf54f1a89a86bf8065b654a9c73ea4cb832e96e26ab9ab7c32a4b1c0cb88caa109c7a9aa019393d950cb80f1974a7d5226a2c4f019399521aba63d72ef54f1a047c81a9dc32a4b10d0cbbd53c692812a54004a9c7068cdb20fe0eea3fdd00e003f7fcf0d6ec4b41fe4355b47011ccc95258826a3700e84e855566484f4ec22eaca7956811d01d8767fa0b17ca55e83fd025f8982409b8f77817e449d22beb0dda218b05d01ea789fcf53fa4a211f689fb6494fb44bf4963e47b67618b3957a0451a2940047d1ff40e0d5d3179587ea4338153806600ff5273a5a8c60a690a45219c0e055a8c61a66204f08cfcdec5d6312c7dde2424b2779251a4bdde2629ce913763242154e59c436c6e44989bbd9f514d27ba5ae04f48a04369fc4c08e81c68d1b34b81497ec518c9d24d69aaa2a4210c7249b2e0dac848a5b02de9706e4998d4d87fb13d0c69758eae975ab42143aac3e47beb0e72ff44210c5ed816f4ae22c4d87fb34b4218633ed9edfedb6302cb846323ea77290ffcd9e87e6214b06eaf062c4fa739817c1fe31e21187789fad7ca3ccf8fde1e41840d60fe2f5e41fc21fc76e4d21ea1e302275a2eac462f31eaef2484db3f8185893baca558f84b71989a828245224cdd4f95542a9cb3820918ae94851b67f0309e) (branch 3 0xab57acfa8f343b89a8942625a55397ecd2b9531f91b37b435a54de4b47778a6dd5f104b53792ada76e1a56dbabf03788ca73a457210aef2d8d89c84931f6d4721bd93536055349ee8a3021ec6522490deff13028a071b3451a5c0b5f6d57ec878cfd24d6a2b6b53d108f39276c66cee0df09e848a7757837246c6d59ce05b37d0ee95265e8a32ad5eb4690d579c953eecfa9d4d8f1cbfda5f5121e31eeadc4599b2ae89f0fa0f90f6fc636c66ed708c66fd0ffa72ee6ca9e2f9479e7b4b361646c66cc60c581f49fdaf9f31edb78ef93c65de3ff36782fa21eabf149600d6098c34c227e3cc552052c32c6ccab746213f0534871d62184550b18b1f313ba13f559d26aaa4d146b1a32498f346777a46322cd13e5d13c2d1943758f197991ddbd92a165165e61cba1628f07a11102bcc8eecba14c6449a4daa3fdd1a4d4fcdac9815e6565d03f48d6546613c096bdde270e684c8dd65c6613a997789eb3233970589a833395c5e27d7c569eaf96b8d02d1a3661910c69634f2a4887b7c3a5a25a7996be6c875d221e31ede76042b789de4e385f8cf2d0c32218d1c69654910f364305a05a59f5ac30e910f6ff36112a12da949a701c26678cba5aeb3f1a1ad12d235a79143b0c3851b3dbf5a18d1d691699ad4c8a43875c29bfc6109c19a345974de0e085677917750770ba149a202786690c0a6bf3ba6e2f9714ce8621dd6918d3150cd4e0ee32e143b4870ec8675890a1c2ebed220466b4f81532e4b813ca9c7038f21de4e383b8dd40171384de770ba1e3878a9866a83821c1c10f612d670ba9a3700e1d6ac878ae4e496c6a3b576e9b8be433ec320e3671b595241944785b05b598f1d20f90f514d8b15c6b61e2c95f8da2dbc38dcc6ee5488791c6e5b25b79f3c88dde6df21e87ff03c592f16bc9871b78dcca9108f23696c96d663c7791f903a7d338e1e3972eebbe166ef42ebee995110d6cac5afbc5b84ee3fd05d48f9c6e4465bbf4dcb78d6fe452ec70e147944746d8f223f37d6d3c5bc4b59d7aea415245c1446f17610746ea47ce5c288e8de238dc2e3fff1b4ee03c5bce05eb942238d32a2ea68dc038520a5af81ffe68fa0cd727356835b8f174985efc5dd571ce562ffcef7be1815e19071c1d8e31c28e32a4831bc712ec225ba5c2cc831c4bb08ba38f24f37a57aa35ae66ea617b8e514bf41871c1c70b2a46f0896e970b31c422e8e3c93cdf4e0f2375a319791e900e48d5d8ed6ef07b72e0ba719725950f75eeee5767009af209706b78c2af8af7b87486bafb9845d1243dfc033513382142e1170f30f3a43893c475a9dd8e0eb845c335c4c8a5a43ce1449e228655f20e1e2eb5e5c9c941972ef553f578f57baa81c982a1708b8798921e7788a7e419721801a60ca8cba243a7e2fcdf7e7f9c65d56480cb82e238e3756bb13aeea68c93 (branch 4 0x828dd81e3089ccd71c2c61fea1c17d4b7a92a9bb7fcdc5da17423ed70f51c2c6001c1e1c0c2f6fe0661176b45e30bd5a99845c2ae03384d918f7cbb5c2cb811954213f5b0c0dd8f1887866b34c5f5781974b49b548827c89ae38cb84d79704f2edc2e918970700d1b03764d7977b5f1826bcbbdae8810359dc335c718167d7731077b5f180e66b3865ded740bff358735e5d646a8e1281bb26ba9bb001c1ffd50dd0f1c2e8780bb2ea68c704e4c5082ecb38c9927d411fde1e4216b0ff9364af35c49fc05c66b89012c2c0460e195f81438eecaa109c4af5405c66c5d9ac29b34e05c66b5d9438cd6401c32bcd7c0d61095e24dd91269026c9af809da3a95d0ad3ea2ac863869e2ac865d8f134f0dc0bead01ca709ce908fb4470a3072941c9cffcf54322a7356828cfc2042f668413fbd939ff89f4097e66b28fe636539ff89c273ff2ad07fc4e8093783d979be34189bb30f07827fcce294dd3f34c674e844c70be44e38fb2d0b91b2d2913865a4558e4ecb4c72a5a6765a292d3c062e5c8d9685ca9699969157a262ee969eaaf0178c4422637f6c353931f5c848c9e4cac72f4bae62ab97351b6060639339ce5f2f639d6bb88b9fb17a5ec315782639560708c723e92ca915796fb42012e4172f3eaaf5e8b5d157a27cbf80ed4e086274c462113859396edb108917a05f8e3171f0e3918e4e5484fd132a8b8e5c9cf954aa7427e03e8922108917a0cba13424f0cb80cb824c503418d5374ce8aaeb61c06d4fb47761fd001099fd021202c5a436a2a7245d719231f93231c9d2eb94a812e5a36d540c726639cbe12c732c0b88b9bb00d0961f2dc722d56118e37d5f2a7aabc122a2e317273e89f12954ef13f01f2a498a01a6335374ce8aadbe1c7cc42703bb61c11099c02245a0415f8dd2e36184f1c7c7232a427e55009718b919f37805d09fa27ca8962e050b74b8d98a9de6e7c840a16e971b3153bcdc8c1c69f4197509a1cedf2050b14b7731bbbc4c9116d588e54135da01b684f10992c5419c62638f5aef554913ae417262acc55226553a2af01da061c71b1c7ca9224b8e5c8cc02ef2af44e9c0e4f019c62a6b8e5c88ab315402e8abd12383d9ae319c723b0f96f4b478c807fd132680ecdbd41a6505dc1d98e5caa2e67d372e69ae76452f408e1489a01a55516c898065578924e3a0ce41b6d462691326eec78b80500a139ae4a1fb2179f768776ba018db2a97009a62f144b95d444c8a0cba108db00dd6a1dc8baf0699771091607c16e25932e047e8a881abc66e15c051b72e8da7e0cb92809a79a9d87d00a80f90c7427d01d9bb0084e448268b21912e7ce29a97e45011ec45c917a138914047b09ab8709c534e28a64126c9f61dbdca1a0cbeae0bddf50782461d243820ce603ad068e773c669eaed22fabf8bef576d090a0431ce1b7d4c 0x73e04c3024bd8e76c5bb0263a116c099d8b7604522d812684325cfd8b76042e845b02662d81219745b027af7b41e32d1f1672092e7ab1a04efafc744ba5871d3c7532a4bd0cf92e6a2e9175332f79126a7433e8be4bda2e8a69d077ddb5fe0ec2310a6d38444f16fcc1ff0059a4a5ee4a121842233e0ef9df5f8d82e76186b1d0c7472a435ebd110b9c5d1cfa8888e86bc67d78f171a9a747f2eff684264003167c1fe32e86ae19803bb5c392e8e1e28071218f78a0b4128003ba0405d74a2c328333ca0a3d41235ee6ecbb5ad7e350b630e36765a9ee39d2d7ab3b2d4f2a4b5bb584ef512f16c6cb53d2e74b5eaccb5bb584af43979d2d6ed610bc87a825a80122c42a4a0b60b6731077a844b1db050b64b9d9979de409ac81a0cef36e5d2f6dd0a1738ba19865debcbbde197521a1b6da2ef36ac67006740bdcdbc68d7c021c38e96c338e9c339d86548662248a5d1d864ba70ce619915d0cf92fc8876033a068b7b378d1fda2418e1c74b619c74e19cec32a433110812297476192e9c339866457433e4bf2212342d79ae8e1c74b1d3ca922974cba999a9de4bf4526d2c0674cd169fdc65d22ede4285d32ea666a77a29d2106db566db07965c7da135d3cbb6dab0fb6b69c04da9f3fb874d544b2393fc832edbea0cb8fb6b033a5a7f71b7aa2311f54bb93fb85dceeea89b510675492eb2b892ebbc3981ce81d0fa447680a1758baf9911778fadb29c74e757ad0c75b5d72ec1aece4521269b850fbd1143019d63f16bae263b12f0fb7a661f3a1f488cd33e71b7a8db6e2cb9281c141db09d41b7070f038e374e7e03a80e90c104e90c870803a80fe8286b6f51ba80fe80ea049d6419d73d8f1b0475226cf8db0ed8776ae98fb072ba44669c8478d800cecbd4676865d21269291aee50f032edb9a9f97535103540cec978da3bbe7f8ccd23a424d2226ce0cbb6f3aed65c63b7838781971fc8cba945210707b171ea23e6362431f68ee38d764ea03fa0a1a3e4319dc077b12803a971e3a79a7ad887c189a245f1fcae1e17e6de1b6d8d378d6dd3ec7074fb1fcf0decbedb6fdb0d8e7f0e08277f4d053548447d025fff28277d2fc1df451434a2869ecd2832ca461df3be77ff9bd97db6df816019d436d2534cd77428f0e9f12e26eab5c294d448cc2bbe43a740a34b1b04ff3229b331f2cb0cd3c777635b0963bd1a849dcdae64948d42534e002ef6cd5b1ad848bbf3546a12ccd51a84a69c3674d51a84bc1bc036a0ce67fb487b7c93e1b14386de88b1c0c7772a59e114d3818b865d8cc2576c4534dde7be3c78b834496c0f8abf6f921f2a5d20def300757465d6630e040e2431ef141d473d5ffa01d5e492dffe80816ca63ad450669147e60e78ae7d6a43a76862cc578719fb20e381209ae0f382a4831eeb814834485c186241edcc3120d9884a89))) (branch 8 (branch 6 0x1d0c48366210bd6be7a4d3c0335cf89e6417482895f478facf864a1700b839891de7bb610a1700b839891de7a776c2c98cac9ead971f6b6b8a699a906c98c926b806700f61360be26e8f6243f465db637a435fd4b5236f4a6beec98cbc4fad80019c13a7ef18668930e399b0f63a70f3b99e521e914ba7b126c3c5d88921ecc490f4d374490f7897a2ffc06704da4948c38e1e3986ba6a425ae6522974e24eacc49d522ba24eaf1ef1244c3b5e6b98a174cbb199a6ef45db76f0285d32ec6669bbd174e033a65e3609f281d22cd33f91976df20cb9134eea76e90cb1b05276b245a6fd2833a649b75e2626de7899773bbee91606800f032edb977248865c3e07e0e34809681274f070782ba0bd97cb9c878943c6e9f6a568246f15df1e6a819e5df6d771e4f3d6c527ff4aa40136b5dfa002f040d0046b3034011a9b514bbd440d0046bc6cb917b433c38bb8e2e549b45c52ef6600779af6d1c061c5dc7172a4da2e2977b3003bcd7b686d88f50a15d2e2e66d3af7e8de6bfc2142ba5c5ccda779a128f516e52cb08a250f0e9bb172b41215346b0fa8c717658c77a58ca92c4005de2efe65886cef511a963db5e015744a1e152ad04874d2c61c7171deca9001778bbf986cef512c46bdb5e009f7daaaa15d2e2e66d3bcd759d8850b8a5decc00ef6d27ef050b8a5decc00ef6d24e281351e5ded5c68f51972588f514693004a171d2cda34c544a1e378f8c2b4580aee8c1f0fa8ba307c6963be6bc0a436d77e8a4bc1003b30058084a8a5dea200b010857460fe31e3631a404a1637b7d170e3bf8f0654b8a968a4bc05e1ccdbbbd4401e36f29ff112878df2ad1edf871a38f06548a4bc05e1ccdbbbd4436f6ff2958a32582eba80a177cbc198a5de36baab9272409aa06f4577b578371a3d16e28c32e3f465d4df68b6b8a30f4534a2047a49d4feef00bb6a9830dd47ffc535df2f044581b3116068a5de7b3540de363b047bbdd4a0050bb65ddcc0cef3d9abc8bfec447af1a8557aa176cbbb9819de7b357917ffb8142ea176f3115ded556d78142ea176f3115ded557047af1a87c9157a6182a6bb65dd9ab33540cef3d9aa24f229fceb831ea85d42ede622bbcf7da8ef735d48f542ed97773033bcf7c8baede5c005c74a34bbcee88bca25c24ef29d071bbb5397c15da3c177c93c098f0944e2ff777782544f38ddda7f9b3e730d9de5fd47ae40114bc66a25063bc4ffa5b3dded0b5b7a900173cbbf986ce803fd8003da1b45aaa55d18e3173cbbd9801ded0b12e314c050b9e5decc00ef680fe045ed6dea7972e5973f3341db7a8f2da0876dac30a47701429a54f30477960c4dd532e59ae7e453422d70a2cf0897445fd69b6102ed045eb4401d9b5946d7fe6d88f2f971f0ea6cdde5f2eab089ba5bf2f977ff7aeccb2de189bb5692da897160692ea1 (branch 7 0x4b2a79f39823a6795ac0c02852ca9e608ef2b3aa0a14b2a79823bcac550250885f850a9957ccb2e8afc2533ffa432ed46cb8040dc0492c0a88bca25c24170f0a9e5ca9957cf9ccb2ef2fea22bf09d62f445e512e2854cabe7ce6597797f51e1138d82614845e512e624ea9957356f215734b7e732cb82abab4501f2fea3c21a13df05dce5c83545dfa6a645e512e629eab95b35cbc8a2d96dc155d5a282797f51eb28492197202ac4712a72e4e1b59e2aef7b5372e4fde19720a5b27fe8afac9a22f289739174f542b65cbcf9ccb316bbcbfa8f5cf5b345f445e512e23542b65cbcc5aef2fea3d73d6c95bef865c9c4488e5de88ae8465d4c87043de103b2ef07128c88bca25cba303b5f0353cbdaf81972eee48b173feb9cf9ccd07797f51eb9746076be07e5a6396045e50a173cbab981cef2fea3da1ff6d3c915abafac5f84bd9ac47022f2897142e797573039de5fd47ae7b42ac445e512e7b6942e2973f3341de5fd47ae7b6aefd5564b0e378baef972eb4b0cbbb8ff08012f47b37a21876ff8ba9a67142ee13a0cf9cbbd7bcf7dbe5f9b476097a3d783019c51977af4bf36960cb112f47b977af55f72dd2018d413ff3628c0352ca7cf160b2ab2cbfe097a3d9bf3e72ef5ef3dab6225e8f66fcbbd7bcf6da83eabee0cb93b5e0cb93c12f47b37a21476fde1116e60df2ef5ef3df6f8ea215c897b2ef5e3ac6d41a66bbf1f26267225e8f72ef5ef3dffee097a3dcbbd7bcf69004a25c08d78174274157a0dbd45d7912b27d01fd01d7688d11fa06e2dfc34097b2f5c3d536e70ae07f83a5e7feb7ff40775a81abe10277fc4e9890309762f2897206584caefedf1517edfedf9f4e77ea2fb84495d0140aaeadc5435047797f51eb9e0d045c88bdedc67612fbb4bf21d7a2bc6d171a91758400bb4bf2e3b6eb185210378340d540b8033bb4bf2ea46ffb6f0c2925d1eb4db0dda08bd683515c09082250652f8dcff3b93e6fe7dacca6d2058bbf32b3a56821e2c8513dd529772ed539772e128fe04bbed797118355a5df6ef6b04cb8cb83d6ea59bdc269653025de3fed665769032e96682aaed9d30a56218294a07f3ed7c238f9fef0f6bfe89762ff01591b6f55e8924210e7d7640748d545c429b7465da8b2ec5f2e040aaa189409762fe892344bb5512ec5e5068878db0a1fcbbcbc8c7812ee5c7444bb17cb88d12ec5f2e3a3aa12ec5f2e128345b44bb179440d97797f06db110365de0c846e4c2909762f28cb82abf974c5d34d479762f28cb82abf972025022f28db0d9c4c01edd0b845d344bb17944b99f5df5c7797f507812ecb9971d112ee5d71ab08689762f289733ebaef2fea098e44bb17944b9035dd7fe7d76eebfdde5fd47ae7832c2004bb179465de5f6e881b2e3fcc32e8bd5db39922b155dc0aa06eb0a04bb17944b99f5d7797f51b 0x7471d9e5c7f9865d174e225d8bca25ccfaebbcbfa8b9aaa1de12a22f28970056803703c043e85008b9a0fd021407f407740850700f93c7c9e42835590ff0d93bcef1ffadff89f8f454b8ad0a86fe109f834a4e9d09feb69fd21de849d4789a5d8bca25c99a9c74bc4ee9da7769ee2f4aab7552d5d3445e24ac5a1ee2e169c492ef83bacfdbd985ffefa8d27757a4523a7b27ce7eda5dfbbfffbe47e08fedcdb89feac7ffb557c43e20edc42d0e8fc27f3a28fc7efff690eb13bf87b6efffb7921607efd3a322a77f0f63a3fed78477f229ded2168723dab2785d5ef88fa7fab142dfe94edc42c056477f64ef8e6ad3a3f1bbe44a347e36e593bcef6bff7d57be47e21aabfaa53fa660147e173bbffe514a9bbf7b8669fb5a63ffbeab6ce8691f8db9bbf361ded55ba2c9f7d22a1660fff7c9db3b6e48a9d9ddfb57ca21ed7fef93efa458e2afb69fff53bbddffbeb157d5efbf645db885bfee2de9ddee9148e9eafb774de4a5dbfddfab95cd5f6eaddeefdbd985a537b30bb5633d88d72366da3982b6e7fcff885a18efedcd3edc67ffb4847fc51f81fb62a34ee2c69c7e39953062437c00f447788325f438654c4ec517292a47254762b2a915e62b8374a915fda7eb9e0858222605bdc18713b145ca47254762b2a915e62b8374a915fda7eb9e2b1f111a5302f0ca989189d95252538a8e62b8e5df6a7da455e3f7848bdfa43a6f1922aee1f117f11d871471532a419542ad9829d15ca7eb9fa3fc18712f13b2a4a4a7151cc72ef915fc94931647c4765d29197570ba48ea7515917346ae8ef17862bc4bc4eca92929c54731cbbeabfb4f1d06988fd7706ae8c389789d95252538a8e63977d57f69d310efdd3ceebff4a3e22cc9dd9f6bab858ae5357b8f9e8f074752cc9dd9e5d5c2ca782768cbab85e43b44779132a742f2b77291cea895882b3054dce8382beb9e0849454701829f9f9dcf2b7729ab05660acc150d3a398382beeee2b1f1228d52392a2553306efae7ffa63a942a2553306efae52c931d4b30fdfdfcfe47efef0eeb8384f7f74bd5f12356aa1ba6d983f5ea69d0eff6841977074e877fb420cbb8e065d5c2a7ba23bcb1963b3520a2ac56730d3a6efa2b820e4c16fc50ac159cc34e82beeee347ff791f260b65d057efc4b71d068e8d58da48d63aec70cbb835637a8c9b1d763865dbcb1a2252496594eece28f7aed4cbbed30d46b8221bca492cb29dd862e9a1acbbed30d469e591de7465d1a3ae0cb908a523f7850b887ba8478ac4a9977ff4c7565d5649db619ef1fa8d8691ab3217765094bfbd54a78ab91910de52a15d2bd9841df5a41b4e7e350dd11294474f122ff3bb2efb4c6b8221bca5e5deecbbed31afc1971d7065dc6894a23a7f3b9d1afdeae23a27c232e4e377e35920cd110de53372c3a78e4ee78b2efb4fddd1ae08)) (branch 9 0x86f299b961d2772efb4fddd1a1fb299b9e5de397570bf7746811e79b899d8bab858d11297f7aa9b8cbb5086f97570bf3ffd10cb826e8886f29cbb8221bca72ea34871a221bca72ee0886f29cb886e01d31c53689d2bb44fa6e3746ae886f29cb93ab5161bca72ee0d5db8060753a843794e5dc4a24fc0cbb062c4da073f0779d3479d39bb17c6b174afd1ac3086303184b27f18ff75c38d6f95fcc21f5a9addf5989c95d418bd4ebbaac5f842b7cb03308465d359ddc54e14e2317ab7cafe66b7420357970267ca1cdaac0f229ae6b7570b35a4be8fd4ddd060405f9439dd8e8cd0811b759fe97426d403f50eba3535fe108c87570a84465d5c28494909b80e81bb10e5ee4e3ab858d11b623fd2e84da804adf9f30652e8732b3862956f9533577228d411d5c2cac85c1971de00794861197570a8384381ddc54c238e8575ff2b7225d83bc9e95e5deb3c689b4b8bf04842b7ca9e610823a3535d1fd1e67e3478e87f38bcb9b7e0a93a91f96ac7b3fa1370e29e2eac9fc5e8d56f95dcc69df448412e8fdfe84f7b07793c5d8256f953cc11d1aa3fa3cd8e1fe9dd07771d068f605c3794fb007977b8cbd2f1758f754317caee7baa50865d1a9ae8fe8f3abfc065d78e872e8d1d7070e5c948e1e2f21eea1159870f1d0a345523878bdc5e394252f0e8f0a7552b7f7b020e2ed6f95ecc20e8d0c5dadf2bc6afe4535c20eae16343176b7caf1abf914d7083ab858d0d1abeef0e8dbe741b5a743470f6cacf2ef1d9e8f77cb465d5c2c6b8e83b2a1dd068f32a71b76358235290905681d1dbfe095a08b0f1e395dca078ecdee8ddf448428fe8f30ffc1c32b6e5c38e5d5c29d7070ba564a470c110245cfa241011e782133d1e3573b940f73ab85840894bc3a3c3db413b3fa0878b787d4d9771b576c2cc7a5d1fbf530fef7777f46e773f5365d5c2d5db230bfa3c3fd21b8c7e37479e946e635aa1134ad1dc1bb2ec4cf2e541de7bf7f521f842b818c0593f8c1842335be58198cba109ae1fed47efef0a43f5c0c602c9fc60c66b7cb0331974d70fe8fa4bfa3f4fb543809af8a60f0fccb9488135d70317d64fe3066badf2bf99add1987e759e2a388787e67880debfb6d9fb52204d6bac1f35c0c5f593f8c19aeb7cafe66b74661f98bf5d41fa9102b818c1593f8c287f5be583987ee8cc38f0e95e602f1de83810b4b810fab4bc51e3121fd6f960e61c60587ee8c5132e4604148855c0c61ac9fc6240b5be587987f02ba1c631b6a18c1adf2c2cc38ba1fa547ef50ec5e3bd06a6971855be587987f02ba1c405e0c60d7c90877a1fee31205adf2c3cc0ae8c5bebd5eb30fda80004e30c6ee76c50839c03c5489a33f82e033adce1f7007a046504738044626013413bf48bb50412118fe9de8a107e23b3511d9d13ea47645c0675beca3189e89f57e7e7e98c6 (branch 10 0xf47f0fab45080fabf573cac7eae7f10812975bf9cfe8fd3bd1fcc1c78bef642f08ab44c79b58c9b6b5badf2cacc0f7450f12508ab44c79b4912ab818cb593f8cc8735be5979872e81f34bb780912ab818cb593f8cc8735be5979872e81f34bc530455a2638ca5ddf56f965e61cba07db507d4501156898f36a8d7e7387c55fc8455a262bad5a9126b818ca593f8cb7899df5e97eb81f5be595981ee8a21c9d72d1232577456665bb924ffac736b1955be5979872e81e77a776235b7aafcc724a5cf5f2f808dcba07c39a157236c7b76fbb8caadf2cbcc39740fb68fb6a1971fe95ac8eb4a8d1edb808d5da2e0236b802e0236b815c0468680baf0f98e437b0fab21d5c2c59d89507c8dae070a0f67c8ff61f237f39a1f308dae023575ee1dbd4ac1b5fcc2fcbadf5d9de9d831ac3457fcf5242e7f7f39c07895e8f0fe6da23ee1c384fb8708504ef4be4964d320efb560b797274b1b6b36d31db1ffe8f751afdeed347b627d4759e5812c2e5dff0ea0fdeeef4ddb09fe91ddd6d85d7b17ffa77a5ff3f4777e6d8ae7e368fabfc0441bd9ab9db13ead3468ea3ea2023b294f2be4d39b27b077da268a74d1ae4fa86ee52bfab95cfedbf9cdc03e0e84a21bc4d8018b4f9f681cedfce3157d70bc0eda7bb1a219fadf2d235a7cd344d9144d43b13430eae17bed44d5c09be89fbb9dac6b8aaa9169f7db4f762e56f967e65aba268d7fb964a335774567a5bbcd759cac65d5c2fff4eedc6b6037845a7cfb9a7d04f5c3e7b654712b38e87fc97777dab4e3996b4375c8b4fbefe5a7bb2eb4e7fe8b4fbeda7bb2eefb55be951cd3f67e5a7bb6e8b4f756f9fa2d3dd5bf5bf69eed04fc22d3efbc0e3a1777da4a8e05a7b8fdadfb4f773803bb9c1c279fe8cbaf6411604d169f3ee7025befb544fd82d3efb2d7bed47c5b437b39bb073e5c94cad1985e43b08b6b3ee6d8f27d6d8eb6c1ccb8f07a2dadf6dabb2edbc0b6cce72eb4f37569cf69e0ac5b5bef36cb6aecbab85fe8b6b7db6aecbae01eabc7654b82aa2dadf79b65b5765d1a3f465c75432e4f8b6aea367e611cdb1d6d839da8e6d99751f099ab7b08e6d8eb6c1ca66a73aa89f98f8a9322dadf6dabb2e89f53f2eae16adcb458d1b7cc13aee8ad165badf339c99bb90abe4f6e6ec185034dd049621be0c3992fc765b94ea34b590bcdb37e4c8d02c066c9983095b2ab954e7e339f8dcf5d1bbc3ea4e80a5831459c7a46131f06ea63ea3c22d0494a03ea76ed223d64da5f26537a4fa8ebfadc22d5dd1355cf74e24b187d5419f46969916d9ac04794dc78d29a30d044987a4991b40a8a4db1e935a24d49ffb5750b1abaf7627df358adbb5269b431ff6aed5da529ef4a6a7b41f4a090af4439eb54c3b13ca434aa574e255175096abba0c0ad4117d371ad7aa9358e34f14a3a934c6c7093678de2d5bcd 0x1f144084ee3ff04ee59eb83ae1ffc697a8d2df08d3b834b9c5bc8d655df8ad487ce1bff7b7562f6d7f5bf486fc3c3b235c634f4f6ffc4aea85f84130c0ffa8a60af6d23606151bfdfd6c3d0a57dbdfe849389cd7d2715bbb5823931c636920fbfcbef860b567d71d4bee630c8ffbd1fe5e4ec4e0c147057c993423f7fc32916478cb89ad2bae3d21bf0e8ba454aaa6eb969b7b37abd92857760550a44adc6acd26eb7540e39948755bfbda6df85d4dbb1bd5d8942a5d426d556f7f7941d7355868376f76bb727d4dafbf56fb6bea916eabdd73bb9337e33ebe9b7e175f24a92548aadcc33ebeec0d0d84ba39ae8af4fea99763a1554de8e6ba4a99e8fdb1de6ecd07fe067dbd6c75b436ef7455f79d3abbc9a9605b14d0fbf5d5a222ba1f0d16dde32ddfeee1f18a63adb00a6dbbbd5bb2856ab7a4141b7776b764f88a449c6d34c8e55d4ac52e9ec7b43e41b7776b764f889b5c0a25dfdd48486dddcadd93afbf5d7a25d479d2af9aec2fd87c6bb3d1de76a25bff5d2a69f26c5c6e597f376dd880e67d9d50713a7c31de576e27966fae3d2117fdd842ae9ef66c795f53bffbbd7a6c7fa44dd8edbbca5a47f7df816ac22cbe5f8e0ec76dde42d77f5367df8195f6dfd88d7f16fbfdcadba91de6ef897a2c5dfe90dec76dde536693932ad6acb1cbd8edbbc85a2605b1e52dfde936b6ed20b85d8912b7b22caae55763b6ef19b34945bf7f2607d55348eb0381397c779bbe87e3ef44c7b8d4d8edbbc85dd7f5aee22dfd8edbbc65ed3fb62f487863bcddf557a37927ac3ff143e9efa1df5e57d48ef377c47dabdb3cb7d76467f950fae3e999a4cc779bbe6fed0f25fadfa1c8cdc9e82395df88ab82887fef55586f6bfacdf36e13bd47b7fe2575a8b15f0c2d7fd7b5eda41c0aff7eb72bf5714afb7d6ef91e131b65ef3fcbef85e75bea5fe2cc30163077a3fcbf05782993b72617dff0c345c1e32eed695d6ff90a1e48b3554dd711350baa17b20610a41ea1baaf71b155bfbda6df85d4d0aa084dae2b7bfbca0eb8caa0823efd71d582dd5785c809b7e1755a15828245d50ab7e982feebf7eb93dd5f30caafe065eca2afcd7317a7f556e397b12390247bc6b82aade8fdb74a222effc03ade363ad95b607a2afbce5d5de4cdb7ad8a53f7eb9d424ad3f0cc7fca0b438c531cfd8f5350bf64c45f3a8756b47bd20a0917ec988a449b7a6981caa1155a5cbd8f29a082089b5b54497f752121d37ec9befd742892a3ce0d7cd7457ecd035d2e8ef3a7123ff5c1a227268dc3e597e79e8675a8e274f86f7fbd777966fad1a25af8e90aa89bdbff6aabea77ff7780cbaff48bf6ced96e1fdf7e040b54b2f97e37acbb659e7f52efdf8123ec4fd335fc70fbfdca9ea967511ea3cb615fe9122eb6d9b22f253bb4596362eced964b02d8cd0bf7a4afb6ef282f6a44)))) (branch 16 (branch 13 (branch 12 0xade48b2a74a5585db3645a51f7f240fa8e4575bdc09cbecc223c87b43dbe338c0bb9b65ec7f59d7114fb1ed96ddfdb0ed19c37b911e23e87e71e75ff895f5b7edefb66bea58888f41f04f5df51eb91d7f94afb6feaf22e6efa23d63d4f9278be663adcd0a0110c3da426fb3eaa5fbed3c2ffc4eafa92fca5fe538ddf904ccbfdb296fd63223ab0bff13abea4a5fe53b3296fa7cc3a9be9d079eabed36e74465b929c0221e7b4df662972fb4de537fa8ff2a904ccb904836f476fd8d0f8837d9dfef6fb4d47f953cc11bdfa8993023b294734a6ff3ddcffcb7a537ec8444bf2e1f67f1ff96f7ea49300443cd5bd1d94c13fd93eed8dfe75bd044f7550f31d94e5beaae5ba1088eca72defd8c171a063a7a413dbf9becfa8df6755eb40569be2a2687ab6114b752be4890091345234b6b6c1a54b7526e96e6c7fa44de4a38d2d85a6cfbd26468a05577961d0c7dfc94dce5f2dc3b8d3d9bb65bbdee22d4d9bb65bd9be8770cdd2df82bff18719fa5afa9374b719f18f43815fe58799ba5b8cfb678ec0adc773fd218d6013861e0a582a6ff7e0484526b7f83f97e3475a4a856ff7e05335a84d5dbfb8e96fc28e96fedbd1ebf8d835b243dfe6b69582ad1815c521e1afa8b2ea4d9f09a6bf9cb7875fe914f5b0bdbf25b452e296f8c6eeb7a882fc2df616877efd644d8aa32cdd6cd1e2ade8dfefe4b46b7d27014692705b6fb51ae12a90d70557abc52ea91b7398de3cc6d6b728449c37f0544ed68dc45c0d70a89147eeab77623a3cc21530aa0dfdbfdb1ff8cd35a3ce0f47fa5afa9ac855955c2a469bdbfb779bf9ecd8ff2b15c6c856855b69bbc77cf26e6e88c004f81f3728f779aa465fe9137928e34befd69abbcb63efe4b2e72f886366f7b88b6b66fa2187d43ff1a3f4ed7d48cf8c79e4deff2d1cc67db3c84dedc96060bee351fe59b99b1b81193480845cd24513ba83ad49ded323112c7508966bdb6c9a6fc30ec41ff8daafa9364df0ec423c7f969e66c9be1d6eb7075a6b7b236f0bff1a35f526c3d9bdfe59b99b1bf5a6e0ba604f0bff1a35f526f7f968e66f6fb80e9ee7b9b5a3dcdc969a11767b09f6be6e51a25baea122e66db648a3ca23c6ea911c6eff2ddcc423c88e376f50fe36fa0b735b3d6baf575617fe37abea470ff2decc6f1c37a337d6e69770225ead48e1fe5bd98e1bed9c28ff2decc70defd43a79414fb953357b950b79ee6b8ddd2da0ea6e3a7941aaa5f9f5d48e09af22a927dfff260791e63d6e7f0bfdd2a2876facfe16c0e952b8cf735c6d235c051b86e8e703a79415bf111fc2da1ef16c119876387bd51ef6e32288989f839ae13de43b1c374f9d70dbeb8919875b92e281b4d124661d6eb791196e8f35c626c71ae46d30ec70a37db82ad8425ba3c1b4cd91b81b4d59d39c4d8013e6ffaaab553728faaab198762379 0xba117797dd919f669741924626e97766f98657adafda6918d1b6f8bb4ead8776dfe797c7117c72cb9945b86554b6ffc736bea47117f12811fe5cccc712aa2f2df96c24de9679792b6845deec4d34c974e24e569bf7b6c824b3606598e657a751ee52cca66fe547d6a45b093fcb9798e25545e128b5badcb43ab34b382dd81151fe5bd98e1bed9c28ff2decc70dc7c2f01d3513ee5ee6b8ddd0e9e506a37d726a3747384fb90794da91c135e4267a7419648cc348c639b58c9f5f47cc5b09408dc28ff2e5d71b228b62d6f4b77d6632dfe1960267b14ae321dca7dc86e13ee5b86e141d3ca0f6a6af4bf8b5272d099ec4dbe94dd953a5fef74087d6d77d6fbb5b806f4f3501b72de8e2fabd281d29bbb40f866a1ef5efe9a7996e38c73bcbd71b4fcfae8e13ae97b5ca06f4f32d9b76a7e375b9ae7769ec707d6dc76bdfe5b8e1b93678d743b369b679796e384eb6e7e0df4eb6e0268882806ff61e65b8b604c0b3ade45e8db71993691ff6c9c1e9f676512c9fa5f37d9d22986a1b486fa40c7549bfedecf77d6358d2cee9be1affa076188912e0743e7fe3a30fabea48b12e0743e888ff2e8cd599166a87d111beba3a0d2eb6993ef7f49fa9fbdb2491756c111610ddff8eb1aec747afa9aecd12e9aa9b6a69b7897354db43e7f9752b8d914db5354db4d4dcc6aa341a9d368f9927eb7cdca3b491937aabf23c33543ebd50a4ffc706bea5ed4ef43ebda15448ff2e0e6e2677ae2455123736163063ae3ef752db56185ff8dcafa9355ed24236bfcb7331b5bfc2e01d843ffb3f237b99ee6b8ddd5bdc382dfffecd403c8e36f5ad8d703a8c714dd1b9619b4ffc6c57d49b5287f96c6650dd12c60c2ffc716bea4da7f97173369b9dee6b8b85ff8ea57d49a9fe5d4ccd4dc24ea66badd4716e93b0ebb5d3bfd8b7e6fdbda6cc253eb76e70d6955af2dfe1b687bd7bf98ee17bc3fc3deebbbbe0deb744de03fadf5df6fc9c0117c3d976467a4a7ca4f13ff13c4b9fe24fe3f9b4e69a2d2ad28d30e479e5be2a30e6da1e79dfe7958e834b3e0eb403893aaad289d336f1d5a7f9914ebc4b6c8a252526de68e47a250894dfe5e191fccd14d1c8fc4a103a6ddb8d06aa651386f5549fc5fbae8e45d6b044585ff8f19af3747afa8291e6f346ff2f1d71b2281d4d152bd34703a68a579a36f440e422eb5d919e838b41c7bf83e627f3fe91e58e63edb54dbfa986479ff8f548fd7d495e47e2527f96b6668e47e47a576fff413eb7f0bff1e3afa92bcd1bfcb5b32bb704fadfab6085c2ffc78cd79ba3d7d414af48f3795e68dfe5ad5c6c8a5795db8bf64c7f88476547f96b66576f7f05016ff4b534ab159093c6517cd6139d27f3fcdb71faef475f82619a3bd1c293ff1e3afa923d23f71f84eb8f4274d1bfcbc79bd09debd0174d1b7a32939e01e774cdd6eebc76) (branch 14 0xa872dd2e8b018b250349d2f824d01a77979a66804fdefdf46f6bfc93cdf2f3a90048f3fcbbd991f801b9f8147f977b30037bf50be5f86f212799ecda4523c8a736adf78523daf306eb72ef75748f1e076690decda47c06e8f0123388a5edb38ed183ceec3ce942dfe96fac8f3a5bebafcabfd28a5ea0480379ce08bdeec31df7b22114a362979e7f476f8bbb9fea2d7adca68dfc942d48633007b6deaf23adf5de882dff73fd47f9796b8d9148ec8eb7a293908be588773fd47f97a3323bedb44a0dcd8ecfedfb202fd06e03b36fd45b1bb43016868dbf6f6a8f7bf0efe845d1ec884528989f5eaa9526ff29968ff2e2666ff6dbd5e5a37a1dbf61d3ca0c4146fcbd00223813f1ff9f6d9b9f816c8ecb7bf55f283cfe7c28a229fc7bd4fde7bdb8c245b9647ababceb4fc91bff00f29d6de966eaa81ba3c123923fb671e52221dc1541fe2ece1b37a4511d9be9bbfbf108a65e58ac6fa2ae2292b4029b93b56f6d7f94ffa1bdf1237d7065e27e17ea3fcff1fced4f9788bc4b044481b3619e6116f4bdfd1d9f0c27cb7308b7bf6f86101128caeb775acdc0f2d845345a2f3f108a7c8b9f21e52df05e10dbb7a3922436c74d54f22b7e5e951bfd914ee44520b8c3a7b2ef0ce598de2114cbc8a64bb66a464fcdff482410ad9554ab7a95422114cbcdcc7251d32cc436fe9194f32dcd84343723446edcd32c599a23c25d003a6598dfccb7a2d4780803a6596f432118fea79fd4304d9ff49a69f33fd1d32cc6f14bdb367adb725802c0d359beb6df5c87b32cfadb7200e9966376f46426812cc43da6dcd8dbb75e488452dcf03a621ed36fab6df5812cb7136c828c03b3fdd2e226460ec411d32cc6f108a5b9e074c41b86f6cd74aafe074cb314cbcdd1804444bb0e1a7de11e10845c0ec966378a65eb66b6e6c6ddb1c917f1ac0e996629979bd81ab4c44790909ba238114b8d8efb56ac74f283778676a4672cc6f108a66f8ab064f38dfb1dbd76ef1529bd7d9da8b778e825a8eced35bbc84bf69bb3ef192c93d3ded152be90bf2398bff2fd64aa98b5be5fc965ce5f10c6cda67116d6c4d4430fdaf5fc5cf9142cbe327eebfaf226afb039fb67ea114373c8a95f485f91cc5ff97eb2554c5adf2fe4b2e72f886366d3388b6b626a2187ed7afe2e7c8a165f193f75fd791357d81cfdb3f508a1bf22e34b8b98bf1357d81ccd6dd3b83172bec0e6266e06f2e1fe743959f3e6b9899b89648e3b46fe5b9e465b836ed4ff2982fd868e3be7e183ff3182e48ded6eb5934133144af106eb717efacc6e986326bec0e6b98a1ba1a3bb2dcf88f8494763de572b6367a49c3747103a97dcc65c51bcc9d6b7766b96ebf5b38da5976072b298f1ba1a32dd12d1f98c176c66236ebd6e1ba643465b83616f23e6b70ffaf59be16d0a3035ca38846c47bcdbc8eeeeaa6 (branch 15 0xb93772cec7ea0567022f67c68ee0ecee2cd1dca3035ca043747700362d52757fce2330a784766e53a35b66a57f737c48dd6e0cb7374dbf4d7ee37fb16d9dca45b1bf1454dcdf1857dbef37c65bbfe8a3dcf3842db3b96f479ee2a2173086e30d41bff2a99ad6f42deadc0df7113580593da0d85bcbdbd935bda9d1d7381687caa5edae5783626b5bd0d7350ffeda7a3c37e057226bf9ede6b9135b7ed21b64fb774d43b086c0bfc582a7d6043b1477ad46f0479c3a83419183c944cb915a0cc2126cd70c035fc72165f1d095500d7d81ccaa84a196e7234a37ec8b55bee47611c8ecdb4edcfd0de5fa98476372201d996f87723b087350749034a3e56ef385840a86e039151026f9dcb75b9f3df598dd36feb9032dd2a37f73d577cf4beafc3ae4f654cb74a8dc8ecafa0566c3f4f17300e9ec30d0a9f95114d454866eb206b91d2dce45dfc5dbfe21a2f518a7bbf8bb70dd37f0582a7d52176907bcefc3d08c258187dec48e2031e2dd1df0e37060bbc305e84186bf8ea2cbe3ab7b750c710ccd55f60730cc0e6e6ea1a5eac35fc6f2cbe3a11c57d81cc32defc21f61fd1845deefa9eec74238afb039ae638865b96f0e9e77f9bcedf9ed81ed7b4fa3ae75d0e95bcf6ade5ed6e723a76f377f176e8f40fe8e9e77fe67f2df6e91a3a5b8e77ff3e760a9c74f7d4f3bf1c77af444f98cd72defd4077b526da3c5bbdbce241855e6dab6f0fb7c5dfe2a6dbad54f7ae47b015ba0dc06c61afe380b2f8e3c7b5f6073225b9ba8697ab0d7f1c0597c71e3dafb039912dc7eca16e9f72f6a22869b9deb10fa0230f7b02692031e0e77cc714f7b1e1880acc39dffd88b1e64299d6974f2bc6e79fe8e578dfbdab14f9d8789e56f26b0efa5f33d82f5e0c762bec0e7bf7ef520644669b7a1eed1df4be67b1d8afb039efdfbd4819a6df9f4a4733caf4c8e67b1d8afb0399a6dcfb831d8afb0399a6defc455fb05fff818ec57d81ccd36f44005e31b35f60735cc41bd1c03752f1ccf623d7d81cc96eaf4c8e67b11ebec0e64b7bf87720f8477de43df9f4257ff3686fbf477fa21e44b306620df6edf3fc2ce802209b7626e92a26ab3cfbb78fbc23bef21e6f7eafe8cb7dda043df9cf4297d5e4e2a8b719573bfcde733d240e67bfa2dc407733d276edbcaef9f4b6f2147bd665ef5335c3d1dd4eefbcee06e05a16c0debf96fde7e6ff46876119329481c5bcba21cc39bc43f074f7dbb7a9cc7de422a8a21287a4ea3c0e887ecdd1995a1e9624f5d1f54b06a7b1eb3f533f12ba6f7c4c266d6918d14cf7a0206f31cd3bff87f3455ddfba3d5f9cacf2d87f3e2552ba3f267ea33a3f9798e3f9a2ad8c1c0e8fde93fc2d7a96ab539f8a89cff0b539ef535af5acc7a8e6d4694937711f8fd5aa01386fb02d4694b5eaff8b54cfead7abaad07f752d7fe2d7fe2d5037f42 0xea201cfc9d6bfbd5d5f272693ee757e8ea5afea653be3f6d4694735626124507a2ff33667e275fa2ffaf33b075e29a2ffe27f8611bfb2d7db1b1bc1bfdfce4c6ebf2d5fc1bea55bd9f1fbea55bed9bbf647c7d6f67c7dfcfbf5cc845b3e184e8abf837d4b63e32f1cd8e6eb9d41fe57951554dd375cfa0d52363debee7dcd149c2dbce4d554afe0a4ea6de726aaabea56cd12ec5020a0d06fc2caa13ee7de2a2bf825da0837e165509f73ef152fa978fbdb6ce2dc7c3ced9aee7367afdf7ff02fa97a33a3c66bf5e1af02a6dd1de77c5074668705f0714106d56e55e61838ce06e7d1bd9afb637838cc457fbf891b7af0d07467babfa2ffe05f5293f8eece2ba355925e39d5d1d196fb07b19fbc438506dcbb9af1d07452bfe384d83d8a3ee23d14536ab90deec9af0736486fee3d1e335f50d7939b243dffdc28cd14e183afa8b2f8f041d7dbc66423fd23675e5a32e274fd7f3bff817d4bdb6157e6c2acd196fb07f7e0437b6fb9be5f8f46bd346691c72b1f6fb07484fbf0393afe77ff02fa97b6e1afcd8a331457f1a8e21eff35ea563eac3ebea5483f69c8e3fdfcc76360f628d815fcfbf4e8a286c141d1292ba6bfe9186d5e395fc1a9ed248e3fdfcc70b628d815fcfbf4e8a286c144a4a915ff75436af1d7d4bfff8184ff1fecd48cbff4feff3b645e861855220ff7f31d47f3efd3a2883605752faf1d7057e6cf7f2f3513ff51fefe29f786ccfdebebc72257aea3f8be41fc364fecea3f9dff239815dfc40e9c5fa60e8cc0b306ffd81448348e4656219a8fe05f7a283ea11b82fcfe6a3ff6320dfefa2ad07a40b4679218a0d5bcae8e90d48390db1b20fc13c7090dfc2d7d6cd06ae8521a8d9f19760f6437f308a0e8cabb75528d21b7838cf917c942437fe320d70b9a8e70fa3fd2521d7d4d157f291b403fcb0ee3a1fb5a1fe51d19838cf957a1243f41857fb63637a3f40706273adcff5e4cadf84b5d04fb34fc49e52b2c42bed8d8dd388041bf92b637499085bd47166a57c21ceec5b6addd8f7271bdfc852e84da978655c4830ab120fcc5f58b637be743436370162b90b5e05f58ee43637081c3b917d632092d93a32b4f671b2cc3a7941aa40bcc393bff46569ef11ba32b01d7c295a754b67fdbfcffb75b9dbf031ef788908db5961ca0f5f06569d5836b3b7c3fd1b9fa0b637bf0303e83ee372345f42031087fd79b2b532c443ef323b474f1c86c6c6ffbceb2b8ad73c8273c90b637af8dfd0f5edf7ed94ede5b5aca57db1b1ba1a37cd8b509d4d6c6e7c7b6eb46b2588bf115da146c6c6f4afda0d8b509dbc1f3652b9856c23aaf115b93797c48dcda2f160d8ded5c1dd0bee3aaf161fbceb2b8aa33ce110b78d66e6d179913637a17dc192f8f9837677db1ba1585ab637bf659dd2917d94dd6de56efcd2d40dd9ea4a01857c87b4d8))) (branch 19 (branch 17 0x5b4b0b6340b65c7a8215bfb01b16a13b78185f910b6340b61b437178182c916340b659688f4561723438d83070ed94ead7812bb675f6e56a64fe07988649dfc1dfb176025c89d795ac48bf5f67d4824bb5f6c6c6eafde530d8dd0b81b1b8d6ff7ec242bb96c6e258be5fcb110eaff9a170370f29ddd43abf0acee00fc823ca6bc74d4d2de0b14afb63637b59639e2c6a04e9d46c6c6e0362b9c1e454295f6c6c6f6b2bbc3af1c593affe2ff51b1b1bda8ac2f1be75ffa56cb595848923bd7f04e4402a501afd2e92df7030b7f04e3722975bf17467f2f891bbcdfe33e7dab337dfbe55b4df3eddfa7071f9f197cab69a9f7ff2eb515f60c2f8d0f6f51078e3e61b1b9bb975a3f75c64fa2bad2ce96af9daadec5f1f374d3af1056de57e09e80bce30edaf2a66a3db01df52b86d8d8de8b15c5e2bcbc4136371f3a08d8dc6871b00977a33a3f35837ed94ef00f6091436375afed8be177f7edfc2f7edfc2e9d5f615e5fb7bf4a4a7af6a569e03bd27e63856bf88dbebe6c6fac345d1e1526fafb6363739183a2b5e2c9b549bebed8d8dffbf0a28eab1e38d978a74710951d3db7c7cd829befa8db9b56dede6885ed8dffb75a22b721488d5e0dab6f6f6a0e6b3f14ad4b63637a232df179d94df634086ffd0dfd911fcc7358d8def6663dc0459d19d1f9a36c6f44711abfe63a31b16760e8edf7aa1ce0e6e09d6aaf4a7f6bff165efe09d1affea397facfff5f992b5327f2104329eaf1dfdc6e024b0b6295f6c6c6fdbceb2b8b7b75705f28d6cda0e852bed8d8dd6d4bc295f6c6c6fdbceb53a5e01b83a9781d19d1f9ace68dbac598a7e5ea55ffdb58caf8d62f4706b9bd49f957fed53d7e74ad4c9fc718580c10c93a3992dfb653bdf16d8def9422424ef2b6370b3c2fbe2db1bada858bd1db1bd38ef8bd647316bc28b6051bef19e541cab3948e845d010b5a7e559df5956a439dd05a3d07e7fe28723afc295a993f8fe578a20237f62c84a5eebe0cad4c9062a90e1754a0b9784f33591fbbeb53959b04fbeb5c13efad704f7676b8462c88e0b84a116c6f835fe366bff197e3d0f8d0f8c7b11f5d91a093ad4d6b74fefea2ebaca6a7761e8f94dc0c6afd795ca2f3965d6528bd4597594d44ab7696c6ead7fc7fbf9ad6c3d1f0cd5cba9b9763ee1276777bb520f2c1afa9dffdd20f383348ff7e71aefcfdf81b55fae4d76fa26a455cd54d23fdfc7e75c6a5e7ef5115a7933bec25795caff69cbcfe3f3866ae7abd5fd07ca9fed2d2d8de779ac0c2bfa7a532fe13f19f97e8e8bc677efaa42f979fc7e70c83d19153fda5a5b1bf2c9c03f887f45e2b8e3c86c20af7f1f9c320bfda5a5b1bdc952e0bf873fcd86eff26ae8ede97f10b26dbe373ab6c6f6174543076b4b6374b38e969377ddc074bf8d2d86f0e9c3747381da99b9c3af37fbfbfb63738260d (branch 18 0x8361261a3b7a5fc5dfbea9b94554e9e8effceedb979df79b7d719fcb9580696c6f72afa41beaf4a076a6eed693781bb4ee468c82d2d82e7b76c6f78a70d21fc0def8fa056c6ef15d5a0c739bec636df607197d806db94bf197c449a4426dbe325966f7507690a0773798cdfc67afd8f97ad5e367e83c766b6fe4a682b8aef371696be32b919619a7211fed2d2d8df96695f97ac6c01dba3f2f5df23eb871e4c2ff69696c6eb703c6cb709fbe17fb4b4b63749d9c1dbba07fdf6eb71d3cb0da5bb4a5c1d37f0e7f9b1212f3876eff21081416c6f72b35d8305ecb709d9b4b637bf443034b637b9a9281db73875fdfcde06ef1b2100b78362ffa3aed768696fdff728ad76f0bd41bc54484696c6e347e5f783ebe3e88add72b460baedf601b6fb03bf3c61b6f88ae7455a12fcdb7c4581b3aedf4bfee74fbae33ef6e687f6d5c21d2771dd0109bb4b246fff28fccf736187086cff69696c6faee77b7d6b73afad5ef3e1c103bae66cdb57b52bfc21bbfda5a5b1bd3572f49df476fb90dcfc6fe5ca29bdcabec0e8abb2f49d9dfa34fc321d76bb7f74d9b9417daed3af07edcaa2f150dc69c36ae5a779e1049e2373a3f6bf37d80b5f97a52f1c7fbea914d15346dd7bf8d8df5e2d1f97af5bfb9d1d02d2d8df05f1b736b9d1f967971003a5f90d2d8dd6e05dfb91234b637b9aaf1137854b83a5a474f2c3aaa32d2d8dc75ccde0faf8f9b1b93f902e52fd3fdf115347af1fc394f4bfdf9173a1e1e97fbf3dfe9df1dbd2679a5bf4fc39dfdd0fd0cf6fc989940dfe4ae3b8c1bbddbfef8ff327891d12389cc467c9246769bcf926fbcdea66dff9a923b23eff7f1ef2e514b7f5247647dfefe5ca2ae1125616eb840a24726e6f5226e3a89b9125f1274dc315747f05f01696c6f9d61bd64d52126dda5b35c89b7696c6e6db9b2035e97ac9b76f794b9cef5ea9aa4234b734eb43d64d5211b1b99ec026ddb1b9db7a3922d7b5eb1b1bcdbf2e07ac9a6d3aec74f2c37fdc74677b719bd795e6a909238d8dc9f51d1edb4c8f23da47e29a3f839972d343beeffbd8d3d0febe6986ca73dc1ffaef7f5a1e66b94e7ebf38cf21e8ffd457812e53fa1f6b5a7a371c5b687e8dc22d929edb9d269028fe80495e933fe5418316f32bf963bdb8640b8ec1e57da5a5b1be947dc59ec59ec6fb917995feb4ea2de6efdadd59ba87a991bfa19692201a196fa5c8d0ca411f82f32bed59fc8ad437564e22f39d6f72e80822f2d6acfec1dbf9dbf991bfd18f6bdad2d961a86d0dc3747a2bfd186c348923888cd98c3af07b95c46fe871b2e4e45c1bfa1c792c5e6572a360bce76e7f10d8b32cec59dee759d0529aa933ef6b7cc233f657b637b9b1b434b637b9d1fd21a5b1b8ae6e424d8dee424aeff9ace90deb7fe63ecb637b9aee42405c84bbb237fa317bdad2d86d1d18dd0d0 0xdee73bfede1cdca95b6d5f60aff4634d1f56efcf23a31b2edc450e8c1a1cd5bfb3cdfdfb869dc13b637f8c78147417e22cf1fde72c70dc7f2dd16c6fe9f62e845c891a5b1bee47dc696c47102b959f66f8f9b1badbdfef246a0b8fe5bb9e89dcda50941dcee6d47317d795a86f6aa86d172f2b9f1b8e5b1bdcda8b7fb7a33fa52a2df4a34dca8dbb4e46ff46737fb5a5b2d4d0348b8fe5bd1f9989a9b1bff6d33aabf70782a18d0390e1bcd7183c67d536370d8df721a5b11c40ae705096c48c61bce5fd930d9f993acbf08fadad437b9aa907d3ee323a32f3b2696cf623d0d222a6c57f64369e3f86eab3159d2d22dfe7f3a0933491ff98e1bd5cf8ae7415e290df418d1fdd7ff17bb37d6bbeb5c13abf7eef2777ef62756aba0ece2f2d69f7ee1e6b827d04d9b7a4cf2bcdf9de6b0e1e8ce7bd7abbf5c969570573a1cd72d6f2bfe6d2dcda3a31bdcdae73bde7386ff3dedd5ceb6a456ba3f6567b7d3e87ef1b27741727d06d4d1d2679526fcea449e8c9bcd36db4a87b7e22bd9aee499bf5ddd0a69b39ef6c2b9a0df816931f8626f95e545ae8f6e8d58e8ea44cfee9ea66c6fce503d9128c7e18bca5ce77a08700c7f9c18b7b2252a4c312f5ef437644a71f88bcbb15c133ae7c7e1869ec9a7499e2b96e6f81b065fc70ebf5cfc69be3d5b37ec1f5d50c1b08b9afe777c9fe4cb8ae521bc7fdcbff73c3ddf24df79f76d7e4ff678b1a8f6dc8c7f6b2a52e777ab3e5dfbc47dcbcf7b5fe4c4aefde23d14ce42b5d5d9526c95f9d7e7b1fefe3f2f97934e6ce5d95e572be6c95f9d7e7b2457f1f962b4b6379331126a1175932997b6ebb5ea4af75f7a7fbf8fcbe5e4d3af2b95f2bdd7dda457f1f962b4b637b92de14d2b0d74fa5f9222fcbff7d8ad2d8defd5d1c97600e97f2fb8da5b1bd2bdfb0d76dff2bcd36effc0ddd7837bc3e920de62bbf4dbbf9a6cad4ffde2c76f66b6e85acb18ad2d8ded117ef1a287f307c37895bdbb3d8ad2d8dc9b8406c6e0551af1bf9a7ec5696c6effdcebc9dc8a949db4ae1af2b4b7b2a9cda427b6dfaae4ba37bcf4d9e88d4af37f438291fd1ee44d7fdcac6f1637895d2e96c3246f6245a5a5b1bf2cae45e2458ad2d8def34bd207537bcd2ef9e81b979a73808ff7b32d696c6ef1d181a5b1bedc1d378fc696c6f79551285f89d1dc3f69b3bbf577da5b1b8dfd0e77e747baf07cd9bcf4024f49e2f5e7e1edd7d80d9fafe23228945b1e8abd1ad97891f445b1bde897fc23b9e8ac5696c6f762db80bcec98ad372743437b9329b46fcbf72119e9fd696cb953d99d34370d237f43294e8d97bc62b637629550f66e5802e7c37a97ac8de250696c0f52f58d2d8dccb087a97ac8dda5beba0f531bb72007a97ac6f432b90f591bc4a0dc46ede9baf33be52f2cf2e07ac91f69d581dd4d9efe9b4be81b1bbd63d781a37)) (branch 20 0x6c6f83d0e89b3ab4b2ac3692229abaf6e51f85aab3ddddc0eaa5fa2cc199cf673ce726869309b22fa40fbdbfdf7fc7334fd1ed56b98569a7315584ba447df5db6f459f79869c459331558aa5fdf6e461806986945333db3d9f308a8624d7996f53637f66e47dc696cb953a3881f65b323a6f32de89e8c7b5ed696cb5e8666a3a336f26c372346de5bae46f9b0dee6d4d9799d8bbe2e6917996f46367ef34499db36e02ae3ad34985e9a399ecb34797ece84b260cc8e4cf16d6e63c1ed91d1a196fe2efd9908fdfd3d7360c29c6f2667abab96224f5add19f679ac6ff1a0616625093322ce62153f9885e8ce5b7a2215a79e2b54acd96de2fa7e3d460dcb1266459042a626747876203a3b754aac9fa2643b729c32adedf22ad3d4aa86092455a6f2114d5dbd5db374999e8b164af0432c5edfda7a88dc126ede1777f165aa6ed349dfeaee5dbb4ed2bb51fa3d572c1a4bc5683a4f35ca2b247d15291f228d53bc29366c49ca0435592459ddc0f3da8ee1e787703cd724e5021fb25e8af5383b3f199ae764273630713e3335cec09ceac9cb043c9ca043faec4d636059d6ef7b26b951dfafcf4f6691d3a11b15b1bbe324653ae5b0db376bce6ab371e818dba63a2bf3f873f9d3f872fca132b263a6430db1f940f4be547c0f7f678ac3a9aea52abf7a89d677da5b0510c1e4e865a5b3f030db1528dae1f67a587a0d7c0d8fc0dcdee87dca02d11a7efecf4f8be2bfdf2ee451062b7b2bcc8ca9654ad950f7230f93df79fed4b4197f27f925ebd9526acfe8eafa3696c7aef45d26f4f21bfc98a9f8acbd0dea7b7d73c37e7d9e9b5c67d8ee33f3a311873bf2c549bb0da5b1e4f550f678be1bfdfc7caf8f43f01614429718ad2dec6e3dfe8fd13d05b97e522fc9fe49f90ac362b4b637a3547944747e97f06273abe7f9cf3292985e4f9573fa46c1fdedfef7876f5d5c12fe4abfbc316ff8a360c9ad1fc957267165c9bef6ff7d2fab7efe1c18adec9afc5fc5ac3edba74751c16aa94061dc417f6722ce431e62caba0e4cc9fd72cf92f8441d4dc6b2f2d537e1babb6ed1076531a61b3d8951f7396a841f417a33f79d5db56e7e4aa3d241b1d4dff2558165eb98aa8d59570d0f3abb07fbf8af275ed2d8dec658fbcce95741c999e9d6dc1fedc45976549be3d0e367e4aba0e164cc9fcf39bb60a5f52a16b1b4b7f8f41e6d4ab859332797f9825244985e89ac7cef9b6eaed63ceece31fbc384744f2c45bda55300d796f659c37b12617a0ad8f30a55d070b266476036225fe3b027990b06f24aa8507f73e97e8ec3fa1af2b2d632775f1be8851e2f2d56b62a1b16bc5ec13e0938217efa02dd86c56c6f804ea9efd7eb9acbb1dd83d93cf4b06c5696f47fe5dc8a9c92145792245649122a5245d74aee1c8abec22e33fec82d2b1921ed39e9b630cae4fdbf8 (branch 21 0x65087f7dfd3e2e0def3172977aca58d04a7ff7a63d7b2a5de8b78effd7af654bf7ace87d952fd72c684ba16370a696ff16a87aa415b0c5696c6f0b26758551abdfac5fdd0f1641bec5696c6f652df2934a1acc843b1feff6c6fb7757ad810bfd8ad2d8defd2fd5bc64e8b9236ff62db14b1d1bb1527280ddc6da2b63227fb15bdb07a07dfb0b6394696ed3acab2e2cff62b77fef39e3934519dbb5ceff98a22763fec7d8a31bae23373b4df68330d8dec02ff9679583d1c9a3689b7b30c5696c6f7ec48d1db20d3bf8fdc9dffcac200763fec725bd4ff696c6f725b60a9516c0f8744b30c516c2919862b7b61476351b762a43c17bec4d0a58dc6f365b6189d8fffb2f4c330c56fcb3ca5e560f42fec62b637bf6dc058fb2b9ec8ded34397a5458c7db8bd30d36c28ec6a3b951b769d74d7cab7d89a1df97a61e8af58cc315bf31289e82e8628fe0c4e7639fe652654f74d2cfe91d05661bb30baf5a2412df83ebfe0f74aa1f65bb177ad45e16756c61f31ee951d0c37696637b1a07c2ab6074158add98e839ee9a1462164cfeb174a577aac21462164cfe17ce9d4e93d05ee9168c42c99fd5729f8f7463ae9d5046f1def30f5eca95f0de98d17afe42ef257c37a1bd3b4dcaee6779b762b4b6378972ecb49facc2231de6b43fc3b16e36758ad2d8dedc16db4b7cba46ad462ddc8ad8c899d661b9fbabd6c728cc34b637bf4696630eb1a311df9f87e97a75e9866186ded22ff96795d318e88c3d30c3696c6f7136bf64495b641af7f237ff2bad39d5e8b5e987a1b3acc34d815ff2b048968812c263eceb4b7fe3599187f1a5bdbb6d693d0d986ec3a3650f537d1651fc189cf773fcf6dcf6693806c17289d86f0c5eb0f825bf07cd3d0e5211c06a55d1d858f67f2cc8930b188eb3acc798dade96d7020eff79a7bdd6e7f9ed2aeaaeab2ae34945c0361086a28991cb0ea4313187d9cce79b9e6a956150b07d7585e20e6a94f5ecbd7f5370522f4356954d353cf530da5b1bc27072664e68ca20e528cdc913be44db1ea9661a5b1bdb45b196e4b785be52ba20e52f4c3d0d98696ce59e5a9ca3e563969fe88394b7b9b5e59181297a61e86d3652d8cb6c149c481071894bd0da9661b3958e574f441c6252f43661b2f2d7ec230f43a35cbe96b40ea12a1da5fa3fbfccd73fcf39cf31f3b9c8246a94c8841c9997591abe5488e0e4cc9f9d6d4885838eca5b7352ceb0d8ad2d8dfae998442c61aa36e6a59d6618ade0b8ec62164cc9d6610b186a8db9a9661a7967947cac72bbcb51bb4d0de9ae8469a4a3ca58a39a545984f0adb9a96759862ab5157556151ab2de4f5d0f226496a8db9a96759861b4b64a937459188386d266098d51b7352ceb30d348d43fa26a5ba1c69028fd2a098db9a96759861b66a24ec6ed7db7352ceb30c362b67385eb8efbfdf9 (0x7caf8c9c8843f60ad867643d8cb3f485a59a2ba57a0347694d2a52fd1f <<< 7960))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x47a311687419f0f67633829977345222e5713d5c0cb6f02248eb6eb6db2d674b5238f2782dda497680dd9ecc6db2d9033633b9c0d65127d88ae2ab09f6c0db178aebf5e6bd76b8293893ab6232a568e65026566b06426d5c39561407d9cd3aad52a6d469342a4d1669c8d456665459f50a7955566f2987a9c22139629a202e0904252a60984b4b51528dd49a451e8d4534d1286a94f9a14f426c50546d5a04fdac9e4e4f9553d544f1373b0ecea73389bcda6b3499a7665312ecc0b32f31cb8c52d964acc2d9524aa52a55028651279329a4a6c9248e45216d4823e178f3723b1c8dc6a33182d45e2d158a44c611288862210f87436190b85182130883b760d058240e0501, 0x60342b59562d215be24457e1614e2e43254846e001583b2f51635a5020552adf025e29543017de2c1e53dddc0b4d3e0e1adb16143511da07620f52d933d836043f39103d3cd74a0c0a455f28261bd6403ad5d44232d3d2184f31244b411d1915d15c224c475dd0cfcecdcccbcac9c8c70d37c6c5c4c303c209c1c01c1f2349bfbebdbcbbba38b9b8b7b6b5b4b312b2b108b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e279d139c9b9a9905989706969594939291908f8e008d8c8b8a898887868584838281, 0xb130c8f040506070d8e8d008c010212038b8a8988878611850e10840f838281, 0x2b262524a2a10c23a0109f22179e9d9c13211a0e9b042006149a1c990b0998971f960f11150a08951d949392191b911e0d908f8e05078d8c8b8a898887860203858401838281, 0x10002850384060504838281, 0x1a517f0981a20751591f10c1, 0xea20ea210ce10d30e6e0e6e115511540a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c115310d410d210d0115210d110cd10720e690e69106a10560c9d0c9d0c9d0c9d10cc11510ea90ea90e9f0e9f0e680e680c5d0c5d0c5d0c5d0ea70ea710cf11500ada0ada0ada0ada0ada0ada0ada0ada0c590c590c590c590ed80ed8114f105508300830083008300830083008300830083008300830083008300830083008300c630c630c630c630ea30ea30ed50ed50a170a170a170a170a170a170a170a17066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600c620c620c620c6210ab106f1053101e0adc0adc0adc0adc0adc0adc0adc0adc08180818081808180818081808180818081808180818081808180818081808180ed60ed60e9e0e9e0e9c0e9c114e10220c610c610c610c610cd90cd90cd90cd90ca40ca40ca40ca40eaa0eaa102710580ea80ea8114d10200ca50ca50ca50ca50ca00ca00ca00ca00ca10ca10ca10ca10e9b0e9b105c10240e1d0e1d102110520a5a0a5a0a5a0a5a0a5a0a5a0a5a0a5a114c10261025114b0ca60ca60ca60ca606dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd06dd, 0x60006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000e300e300e170e1710e210440e2c0e2c0e1e0e1e0e530e53105710e11061104e08050805080508050805080508050805080508050805080508050805080508050e0b0e0b0e4d0e4d0e3e0e3e0e0e0e0e0e1a0e1a102e10430e160e160e140e140e350e350e110e11102510480e070e070c0d0c0d0c0d0c0d0c370c370c370c3708060806080608060806080608060806080608060806080608060806080608060e620e620e0f0e0f0e520e52104610e00e330e33100110580e360e360e040e040c030c030c030c030e3f0e3f0e390e390c090c090c090c090e100e100e3d0e3d0e3c0e3c103b102f0c1c0c1c0c1c0c1c0c1f0c1f0c1f0c1f0c230c230c230c230c490c490c490c490e4a0e4a0e0c0e0c0e0a0e0a0e450e450e5f0e5f0e280e280e260e260e1b0e1b105110630e400e400e3a0e3a105a10500c380c380c380c38102010550e420e420e320e32102a10df1002105e0e180e180e4f0e4f0e310e310a270a270a270a270a270a270a270a270e240e240e4b0e4b0e410e410e1d0e1d0a130a130a130a130a130a130a130a130e190e190e150e150c120c120c120c12102910540e5c0e5c0e220e220e4c0e4c0c080c080c080c080e470e470e5d0e5d, 0x4100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100c040c040c040c040c050c050c050c050a000a000a000a000a000a000a000a000c060c060c060c060c070c070c070c070a010a010a010a010a010a010a010a0106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f0a020a020a020a020a020a020a020a020a120a120a120a120a120a120a120a120a030a030a030a030a030a030a030a030c0d0c0d0c0d0c0d0e0c0e0c100b1013060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e060e, 0xa080a080a080a080a080a080a080a080c1c0c1c0c1c0c1c0e1a0e1a0e0e0e0e0a1d0a1d0a1d0a1d0a1d0a1d0a1d0a1d0c0b0c0b0c0b0c0b0c090c090c090c0908050805080508050805080508050805080508050805080508050805080508050807080708070807080708070807080708070807080708070807080708070807109d109c0e040e040e200e200e060e060c1f0c1f0c1f0c1f0e140e14101310210a190a190a190a190a190a190a190a190a1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b0c0f0c0f0c0f0c0f0c110c110c110c110a1e0a1e0a1e0a1e0a1e0a1e0a1e0a1e0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0c150c150c150c150c0a0c0a0c0a0c0a04010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603, 0x406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060306030603060308020802080208020802080208020802080208020802080208020802080208020a010a010a010a010a010a010a010a010a000a000a000a000a000a000a000a00⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 24 (branch 12 (branch 6 (branch 3 (branch 1 0x66f551017904fc03f7e844782eba4340381c34444170940cc15b620748bdac8b105982cc1bd1819a80f83c36c79c358e1b65901f337c677a3641dd8cb8706b323c3f4f4d71039024e3e45ff7baff126b266bb67ac2ce8c933033a0a3f8aed3cb0b8bec0ed8cdc6e3196f5edd99b1a1d0ed675dcd553878db912da79cd7bdf1e3bbe45d59782fe3c4689f23ff0215741d94f8403e58ebe1f86d9aae8847bbbb8b636aad603dd66c6cdcde9baedca72fad68c6d1f8efe6dfa0c15ca6e3744ae5a148b294dd24a7206d08f3df17b6bc504aaea594adba59485a53878cac08505c1d7821684dd317d409ac2a4d9dcbb9745f6b74d7c675c7af057d0dd3a98a01686290b2d057057dbae9dbb9eeda1baa22bb72a03bdb1fea40ab0eef4d582baead545854afb07053b294aebab5417d85c5f774e2fbb67eeaab83dcd71cade14466516b185a3f59cdaf41fb76e8151759b40cd2d08c77af9a1730f19dc4ff59fc583b6c59dbdb3915cd59394e5bf5b07dafe1fb71ca8e5e4e3f51cd4e8080b4ae294e69e30242769e3a6168cc522f6d7b9dc3eaba18cb0276e5b64bd92f915e4eeda0b563756eca65761689ac5764b57175076db8bae8a1957dc4ab73dd58d7faeb89fce6e8b6dd7ab62f49e4ef5cb04b235c60fb8ecc15d72ebb744aed164df6abd874139b86562e4a429b4b92c3b93c935f9b5c49088e22865659dfb5cb9fbcee232497c100405772ccbbeb26a4bb845129b0b15a780b5219bcb01d74f0d9018ce81d5b972bd098018960b38b0f8b732afb87e5dc9f211656a17b0f2197c08d99d0cac1d892b4553e939bf00e90db9ab84efc327d5d85ecd21d5a85729eb9bef996edbd10a698a07c8b891d6648c675a9ab2d0a88008c81bf2cdd891590af5767546ccd5633a56d4eeb6ba200f97d7e5e6259018a004a97a507a999f16de26c1304e33adbeb23a936b2b5226a9217225f91e25958b24328a8a686281b49da93eae2d27e91333ea0e97f4bbab1ab968e84a184ffde85dd86b838f08d3d35c248127b850658d57b8ff0b6b21aed9d191863a06bf876d3c78b886c0ed8cdc6e2388d7b764ac68743b5933b931e28e1b69e575ef7ee2cff978559c22e9cbe7718d94f3203e58ebe1f34dc6c8f777671fc776a9d603dd54766ede9429cd55ad13da3e7dba0658e8315b947f8dbf5d5a141b294dd08a72fad08f3d742e3c10eca56dd13ca4282e8abe61684dd197841349b3b82a5d1781ba3aea8be6bd26414e6d6d0b7c276ebd877e68c07245abdbba4d32fb5ddc067081501ded8332ac08baef2d5d9d995a98b0a95eec12d5de8e10da5e5a3abddae0eee5cdabb606ea6b8a8e6b8a944664e6a905a3f3dc81e83f6edc5ea0acda066568463bd0ca730f12dcb7eb3f87876d1b3b7b4b07b9aaba5388f5b152d7f08db8ad64975d1f98e42e8080a6ac794 (branch 2 0xe6878c0909da78e933a32708ba17bcb8456f418cb0276e5bb0bec2e2ebaebb4ead51dd54b2995c15a18b15ec2d555c73b6a4bd3a0ee405f70bade6ea8ebfd59cb7ce6e87edd5eb06f46649bae5826c19088e2b5fb5b8daf79758ac6b209daaf05d0314860cac125214dad4905dc6648bf2071242159b7bf6b979ef3b97cca5f04006b3577d64525dcfa9972ed62bb601f486099603af6c36acf489abbd118bf8960062c3e3dc5b7dc7b0549f211f563af61e695f021649624ae06baba4e09e01d25f704f51f9164fab76bd9a6262b62d5d2f5c13be62db6f4da9a1838f83f123acd42d6c6ae71580672fafcb37624864edeaeceba1d9a4ed49b5b7d0a011cd55f8b98965bc5002544f5151481388244bb26ac685f5235a757d35490b86fc4b12c80c5921d488a541c6d6fa5dd49f5abd68613eb3d6d757ad41d23526d09190b9fbd0db001c020c48848848934d51e67a3a45934fd800c00e624290e9106883eb3d1dd06cfde877c7c67dd88672244a451a483c311ad5544944b83ef443e6ec4ec00a00b31240245a461a413c44d56a46a00a34fde887c2244a451a483c46b556784b846f449122922cd200f355a91b73e09998e09e1cc7d673555cc2ff2244a451a483eb54112e1304ccc702f0e448a48b34803eb38275229e15f430d6a0403c2b5892a0a5031c56d2f3f45d4ee3266b09480699c837a32e1a843af478082b80ac4a4dc2d7b69235be7ae6f6de9239d64ce50092bcf2dbb124d5e6aedd6b64cf52600fcdf1400d5200c499c91abed589ba45a469a67a89aa9b9e48d41d5bd400e0acf43176956869017a32e1a843af47808526e22bdb4927ae6f6de9339d64b002796dd8928aedd6c6cd5007e6f8a006a926312406afb49d3748b48d36a26ac4dcfa83ab7a80dd0babcbef0e2448c48d34dcfa83ff200645ffbf464ed38740dda70383afd0383f992e1a2eb0764de5b010011312419bcb724c91891a69b9e5bd5f6a0b1578f0ccde8dd801e020624833797c91891a69b9f56f50478655efd1b3b003c040c497c92092269263eadeaf9ae7d312e1e3843990da805814ac2ce0292e1a2c35e91fadf118ea841ba2525017a2cb87636399d84218ab76108627d6fab26ad1e5f4934a493b8a56925568b1beb7d54f97d150ff5a5d3a56ac7a192b50535e93b36d646d9d5f330a48bd16102a49e6385690c6218e6fad8aa74b1138ff54e89c3e53fcb92ad9012fa580f01578a0f00b69578ab8a96c803a196abc39c4be960e577fce567c803bdab745f3cb9aa7c8097c7d5f31dff3bdabf6e7cbe960ae64fabe7b5797320cbef2ce3ec9c1471f20fa18cb5059c416764049344e7f107f764759bf49c8c96d0a06b00b2b2498061266b3bb22780d00d98924dad0c5649949b34936a762b1e27eb6fad0d44bcfb8886bd2d71842337a6806e9371c5f6e 0x93af5c9db6f4f1ceb22d01ecdbbb127d5edeab766af403593b8a00c283cc4d2b6b5727526126cdad0e96c563e93f5b7d4eee8b67bf4c4d22f11265268d2766dcfad0ffc4fdd16ff2b1dcc1671b2915e9e679917abc5e649276685265268d2766dcfad0b157e09bf600c00c98934293293469b73ea775a11931578e199224d24d9a2b1f5b72ce3c893493668ac7d6dc7cd67957db0e5e2b99f3bd38f2afb7e2c9581a6dee354f37cced9db22f3259c00e456b8ea4f2d1f4c0faab575715a2d3fd47eaf43e73fc3da2cc4f8ac45a3b4adaed6b7ab8e97313cbe64ec55ef82b158e167be44f3bdabf6e797313e2b15cc9da26eaf1664eff9471f13e0f193cfbf4fbb71a9c6f600c60b3edcd8c711bd854f872fe8935134adad9ec9a659c1408aae1023484624d5c8534cb382a6524fa631a42994790a6982b5175aba79fff18c1f638843856d33f625b4da4ed934c1408808a624d39023948a98a98c690a651e429a742b515fd04d3d0e15ba4ed808808a624d39029a91525d308d349f42b502d73db58b749c41e299e312f4f85391384d93480702218920669829309310d051e40ea26b48e0eabdda5f6021022189052622629a453c81d69d0a79d21ecfb005c108c49a5309310d051f503ad2d7ff6e6dda6236dc5fde4d317ccd8eafdb69c5cf3eea13ee98985b16a1c5b736b8cd456ee033d2c2ea7789ab3f7f46aaa2696b12297811e45248b36b054cb4c74c83696c8b054d43c8b36bacbaada7c4ff74c5c8b50e3db58afd8b6d6e5626c4ec9141215e5824ccb31265c864c94ca34cb916027997ad4d435827c5a8716dd808e0906248b351321324d218f22eb2f5a9f16a1c5b6cf7bbfd808f7483824ad4adc532da6e44fac5a82791643264dd2ab16b76996b530df5929767fac55f5170645d65ea1ac67c5a8716da58c4ec047571412245312459a89909926916431e45d65eb50acb069ef7872262a639a659f516c952e8a44c74c834d43eb2fd8b6c5f26c4867f47ff8b50e45aef27357af3bca515b43f640406c070c49a921a0307a4e2651b4b60279a921b4ada1f5802bee3716a19cb503e6ee462dc4f6024ab1e0950798907c0532932cda5b07cbb3c1f35350da045cf8b7600e024189351321324d218fa1fad4f8b464e67c4e43916a07c68c9b4935243264a651b5120279a9a8616af89c44c84c934863eb51e77fe2731691321324d218fad4fb355d222721c9b501132932cda892ecf21b408f8effa59169721e062f141e0fba4c5ba5a762af7c22038b9e7f3bdabcb9fffa59f16b16a0a8a0d4b644660e7e2d9a5db2a9859bd97acf5946d6af5972ecfad301ae979ff1691219318dad5cca3eb3b197068b4898c9966d6ae5d9f5941658f2aa6b9e4089e7b1ff16cd2391ad5f4935a6652632659b5abd65cbb3eb2ab6ece7c5b349131932cdad5e)) (branch 4 0xb2e5d9f594d73c8c1a79c2fba345b34bb6591331334dad5eb2e247d69977a921f8fff34b387803c1fec55f348b3a847f1659cef6af9b5809671fad3f16ccb1f80fc132fa2d9a64426ac6acd689e6f89668716f5c4afa6b629e37fe098b4bb6b7226a00e324f3e0997db64ef6add19cf8265f6a00f5b0f6afdb9f049eba17b963caaac78555834f9076cea036953e41d407d8ff8265f4d24527749e7d5f6b4979ba179f04cbe3eafae19049f6e7c132f8f5802bfe098b4e5e79c5cf8b4ff356f702ff8265f45b349f5a45cf8b4f5dec67c1334c8877b9f2b6ffc132fa6991087d5f6b4979633e09910f906e7b9f2444e83ffe48f89c555f2444ef8265f45b34cdad3a17df814382d7c5961a582ad71ae6ec6490ed1bba1cdc40a25c4b6a3e4db8a6ddb8b2cda064c68463b991e39afe3e1db02cedec1ae84a72fad7f10dba1afa11f8ee48e80aa8128a724718121392388da78e997a5117be5f6a921507eb20276e2e0ed724708f5c4eb4ad5f577140ced814ccc9802837536c5a9cb1582b53d749db366d5d102ea1592dd4cd7fa8b9abe73747f6ea555cbd9cb0490202642a6ae46d7d792baa557d66d575c744e0cae749485345c773189f89211657236b925ef3bcc080272b9154fa4bbcf513962bd580a520b47d74e0d246afa2fde90cb18965e62c3e4df4228ae42b4af67828ab91997892b92aa7525d31f7eb0575fba65645756bde5e9f52ee244577875924681d0e9ab01f572317dd8994ae42b5faeaf6491ad8d2e6a4812f2b12cb18a0092966a659c482492350b49fabcd0329233226258bb8b247283e2469235a1d0be93b5ab910fadf5b5d4eeafb577a83bc14fef466ec6dc3878869e9ae244093dc4c32c6abdc7f8a35b0d76ce8c9631d061fc6769e705c7f6076c66e3740cbed7b7706c68743b5dabbc31e8ee44b69f2b5ef7ee96ffcc8559c22f96bef74dd94f9c03e58ebe1f9edd408f777745fd4b6b97603dd54766edec729cab5a34f47ea3755cb3e83177947fa83f51c855aca5375729cd5da11e7af7cbde02c594adbacf948505d697dc2d09badae001349b3b9919745e4aeb8b82beebc24dd29c8ed0b7c276ebd877e68d572c5ab8fbaf532f1eeeab3840a80ef6c19bf6045d77c05773b32b582b0a95eea0c0562e7086d2f2d525eeabdd377812376d5dd61380b9ae945119986d6d6168fe23925d07eddba656e8b36819bfa118ef8b909cc3d07707facfe381db8d676f71f2f1cd5965397deb6036bf886dd2ab7b5e58fe0b801d010190aef0a71738c0909da78e99da33448bdf2f6ab88545c319604edcb5557555d4af2ddb496b1b75936532b4f5a2cb15aaad652f92edc982ee8a589d7dc52b6add636bfd96e0fe7374736eccaa7de96cdaf5cb045532140c5dbf6b7505ed5766d6516483b55d3dd0594b8832bba1290a6d0b313dd (branch 5 0xcb658bf24b1242278bf7ed72d5ef3bccc505f04013f075f5b14977a8a6d25d562b1e039486419603ae3c36ae7abe83af4866db12c57c587ce39b17dd4f32327c85515e4ded8c93af815f2f7892b92a8ea4e41e01d333720f51f96527d5baaf734d9c5dc5ab277ae41df3362dbda0a2e4c93e5e624759a00d2aeb5c5d04ecd5df9737624fe257abb9d57366b2f5b5d2feb22081957e0b712c1f8a0092976a02a491c48225d49ab3d29d58d49f5ab94919912fcb5e2589d8b24729a15214c936a7752f436876972443eb7d47a17d27eafb5b5d411919f70d1c1cef486c91004804cc496124d250d138f224bed56ac0f0e8dc4360090099892c249a4a1a271f55ab02f4d587744bee274bb6f4a3e3e33eecb3391261264d342789d13f53b58256dc50577a59f37663600c80e18907a4e24f9a6acf13e4eeb43a1e547c577a5b76608932938683cf13f5a11c2dd3565b1ef2e0d596c9b5c677a70893e98069b53c1fad5edfb8e4832870fd231f553575a0b6e3f20ca1c194889809826908faa9075b5b860205d0530d6a39beb972ccff5daea153e0be390d61dec7a608e1de50fcb38de4ce218e22cd3de4db58b5af41145562f921a65c4af675d3d0a85ed1052aaed26ea6bde5d51717bdaa73ac997129182ae5e3b13595de563d92cf43814717f1404f5360c499712d0be8022fa67a691a65e97751c173cb3896973579a5f1c879fbc8e37934d035eceba7a150bda20a549ba9af789a8f5c5fb6f6a9ceb2460ab978ec4d6577958f644b43814717f1404f5360c4d0be8022fa67a691b4bba8e0b9e65c4b4b9abcd2fee55ec2dfbec56d71bf5065c8044e6f23f1c15c66de4defa1ce2523628e372f51ba9ffe394399faae828922ecbc4d14d2345d82e7d5e5d4760295d4c6c80545aabb899a6e40adf58cf0726a2971a6aad5737d64f233fafb1500d0be875d4906c053baa0d900aab55b71334dc815fea00791a6aa971a6b2d5837d6e7000feb8eac9f5b1a8c669d5e395399241c9a89aa6919f43bcabed90c9a81cbc57327f17990d07332a7fb08f55d43adf7b5f4ba691c939e005d437b5415aeae9b0b564df58eb9191cb99fea01a938bdd092abfaaf8597556143ade44d74d834b99e006a4e3f5b3c39782bed957db14e3cef4e3ffe003068df8862b6fd87eb7fb0a08bf0710e1e016d2af1575741071c2cf4117cedeaf3bdabf6e7a08bf0715cc9ded5f363ca38ff6e107fc5f800dfb7ef29e31e17540bf672918516372d63c5f7f547d0eb3590f337962d62d7c2b58be48cd9d6f2dfa082818ee733efa805eda973592e72c816936eb65b2004c882e02e9892e7a5082ca6da6e9a5cf5650593c00991d6d34a15854fadf759de5a01af6ddd710aedede05fa4dd80bdc49c17ae6d2dbdc239d64b5830b2e276270d5dc55b5ec965abd82f66d31405c52ea6 0x26ae9a16cda26e26f9b42cead72e87965a50d5c5ada6e67b0eb6336072d6c53ed678e5b77972d62e2cef2e9a2c9b405c4ded91420b20be0c03135714baa6f2700dada4ba9e284167574d5c42d5a4b6d5fbc9a3796fbe63c4a286e77fd83a63a31bdee1bf1cc1d6e55ec2dfbec57fbc9bc77ef2df7d0ee1059166a01babbfe397a4ac77bfb2915e9f81cc8bccd6e224ba4baa6f2700d2e92ea7d5c575ec857ec05fbb006c8060ad616e2669b9030feb6b3cbda7054b8d384b5886faeda5acfebdd6a2dd5d357b6f57958f9b017c180624baa701382697b3eae9aba95578e5f922701382697b3eaea3f819e55f6c3978ae67cef4e3cabedf8b25606975fde60631e2fd3f079959a1645e676c8a70ccc29de61f662b16b0624bddd8a9c65ac74e47d6f75532f72d47fadd6a2daeda5d60b752eec01cc392b25adbf325641665ec9e65ac14e152b6aab5bd9fdb8dde0b7b58b8b3f05996bfde617662bde62631e157b7aa372d63c5fa800f567df8c515de6307bc0bb71f573a7d8916d621e8b7991d3a16d55764972d52e60c80649892e73253929ca349714c943cb54b9e95759351d63eeb1bcc502ab018c9c7d925832019262694cc94e3a724dab54c93c97a55d29db9fadb18f9b64f6e13f36c3b66db66cdb0edfadb66d876d6db6ffb66f31705f31e4bbb1418d763a7216b24df5c98aa7fadab4a5bd5e44e3271cd149f56adccf6fd9bf10c1a37ecc562d7ed82bedfb3de65be0e637bcecc7b1ed4e3ec4ed38dd63befc640aba7275036583841b90032b7796d8fecc9ac21ecd9a8ea5a297a96d4624948af069ad3949cd345599315e0d359e2bea529f91fefc64bbe53be5ec0668338c492914539c9cf34c992915e013eb5e946ec9d80cabb2c6c800a5acddc4cd3720677d759e4848a52e34e6ad679bea066b3faeaf551d4a6a415960d3c31122939469287d48b3d29e448a4e51a4a1f523ec4867f0aff7e329d397a55abaaef336d62d77ce505ba16ec067abd60d09acc48af35c5193d3969ce34949ae289e6bd01d2b8f651a7b7b742d2270d39668ae7d0b4670f3f7b96d1cdb4915e6b4e6a738d15e289f5ac5abde55ee8cb24574e5a734d359f4af63a43e9889cb4e69a6b3e95ffd7556b21e027a72c3c1e80fed82a83eaaa1a96c5766643ed9bccb02b14bb736bb14d5506fdf166f69eaef431b5226b9b078af35d54d3e5ffb621d350edf913969cc3418f36228695eea7bcb63c29065dd989cd5ace37d5466b3fd55f4358cf43cb715e47489cc4e69a6b3c5762bd0d7658332ecd4e72d679bea06289fea36b585963caa9b957ec7fb645239996d992694c193989cd36a44d67d0d55fb24f8a4899e9cc36a4418fa5ff8a413eecc4e6ad671bd791551d489acff55fd0d6733387f0b1ae7b6107837fb6452393e7246c57b984d2983273139a6d488bf3))) (branch 9 (branch 7 0x59f43319e393e1c24917d33d3986831f4bf51642fba7ef330453e399b5339139c9cf36a44027834d7a51633c89cc4e69a6b3e86ac4a78ecf2273139a69acfa1b15eedc27b10b326c7711121bf79486f7b7621664eecb677babe75cc863a4305ccbceaf2b9917abf5287f6cdc98a7e67edfb0b5b7c63cab5e7617ca387b964aa3e19f90a0e80114c5526813e5d3160fbe297acc1b60f90a0e80046e5560aa7d003fa57fc8507453b658b742c9f43b757f3e4283a001f43aeca8007db9f2141c7add2ebf2f7a1642ff90a0e8a4f75d908ef33e293d417a69f243dcfdbff2141d002298aa43e877cb396505a4ff6e3ee152141d0022999b7cf5d717da0bf63a19acfef030b3c058389b62af60f4ab4ba765a866548ab0b4671577247ea760e2b21fe152c22bfbbb5efc5c7ee09c50c1ec36b7b1ec176e50e6c3e145e1d62041bdc6a6b2bda9ffc780a2f3f720595bf594db6d8370d9ac140cb2ee4165b2d76c1a6d26da2adee62b55bb350b3af73c1a0ad56aa349bb457029d2acf7ae6bb6f74e2a9ceb26da2acc8034d5ed15edb00bb13a8af68af6cac0d721b26d26db4b1067e6bc5019aa4e18936936d15753f4bd35a7353a069b49b6d28eb21279e2ae86d01d6b6efd33bdc42c8dabbe604019b4977ce580cfa40eb810d146f73aecf42d0bdd10692b1ab3e937662f389d3aac5eb806dbdd439d645e06a64e3b13aaae72abdb35af590066e01c5019ea0c6269574b1d682014e42730da9fa5e831f5b4d28eb5e956822f95964f82c2a22fe54ce508f86bd2575c42c8bdcc066d26ece5c64e7bd73696dee81ceb24f06860cec4e8ab1ab3f668083333698a02e28a2626b5ea726d137139a6d2aea7cd67d5686d6d02ede44924dc34da1f54574f791249370d3687d57b3095e7cbee7a2508050d0a4318df5a947fad4a6612ffbdb869b43e6df1c1fb9be1ca415f54394bfcef4dbfe6d07ee7f87c941e02baf83c1e575f7ca3eddfb2ca2b933f93fe6d07449fdedcb2b5efa1e44a0414cef98859bb577ce08033e92efa0b01a3481d79c0d3691564fbdd0bb450b4af74c1a8ad46ab1a4dd9cbe413ab55e7ae4e5b7bac73ac9a20d657b4cc83b13aeaf68af215d1d93691574075a0067e4e6280d15144c49b48abad7a5ed269389cd4e71a6d34b1d68c513e86d4fd01d6b665cff7ee67263d9b48d069acf92f1c2e00917c5e59aef90b36f3b5ff0e64da136ef97c9cda1d888e5cff1d628c92e40a97ecc3863c34977b99766a1675ee7834293768ae053a4f5cd76dee99ceb24b990069e01762751581ae436492d2c419f9af14066a93862497a9fa5e9ad38a9cd369475909acf24b43680ea58ccccf1d628a1c53f7327641819a0ce3124b8a29ce4e79a013eb5e944be84fde66fb7e8ed935833419c624514e7273cd009f5af4a23acdbd607e1f759d9e5dc6b2 (branch 8 0x273d3a0693cfa0359228940d3f6033c1a06249e9d04e89a4e1f40753f5aff733c23829925145827d0e2a4950bd633338d3e871542f5948d3e871542f595512cf1af844f6f5c920ba1b6de38759dc56de00b0dc811c667094879fadc8582c15833a0fb334647b49dc32ab17ee90db85cb0ba34f6e0bc40e6a5a5df26ab1d93211781aa0d63124e458cc845e9a29d24e99a4e4c81e2f6b41a588eb47fc7b496ffbdd36f5ec06a0354c48b19909a04e9274cd3207d2f6963b73cc71ed2cf7ee982e7603501aa624d027553ac69a27d2f6b40fdd4e8874ea9c35ffb2b7fa623650cfa663993bf758e36e50e22b39bad77fc5e213b039b36b72abf76b296d2d1641b648b09704eda770d3678b0820fab80eb63fd06c06d8370c48213b89dd34953eae1a1197113734f226f276cd2e07d5c559e57dd7b6036c1b8624109dc4ee9a4a9f570d081d6de7a0d80dc06e9892553ba9de34873e846a55fbb99f421e9b5a3b01ba0de31243a7793be697e7d4aea1eb70d688cede78e6eda492a9dd4ef1a439f52a3addabc89de4ef9a5f9f50efddeabd8ee1f762277d3c0682c1f57f595b35697bc7b756ca1695cc90d67992277c3c0c5e28ab5b2cf9fdb2ca2da1a5fb337dfb2bddbb837bc3bce2fbde32f34b034b48b33c5937ff1ed95fbc27044f1278cd16678b0969a5966dc8527913b29e134b43e9601433e7913b29e134b43e960d73d8fb37c9089e7aa60beed943e1489e24f19a2ccf2d34b22f3d85bd644f0a788d1647d5a0ff0ffb607802e64ae67cfe7f27b65950597e5a17d0dedeb2ce28711652ce1ee50b4b381fe17c75c410200f942ff127c4d2fc3e903e8b3fbce3ff40f6ab2d40c9f131f218ae93131f6e7a03d61a87ffc4d2fcf8ae4167c4c7ba49eab32bfe8093cf765cbf3bdc97fbacfffdef1d0f0f927c4c7d26a19e77b8deadbffb7fd044d2fc87d26633e8154f64d3cff772596aa321e2c65c09ffbdd2f939367d9b83e68c9f134b47ee89c7afa0f171fbab2dfc5143b50391430022c503961ccfb9a1daca286bbb9228a1d83861dc9dcf616ff650e0501c7a1eb0a072f6a76ebfbf1b053439b0f948e1fbb635b6cb21b1ece4ad0390f0523619dd681b17005b43acbceffef61762c9b3cb848706f2796b0fb24a83981ce624d9e5c353326d3ca9e734d9e5c350f26cf257535a99de6c3f4fdd02cd0ec5981af77aee542e6bde7074526ee95e6d3d4f5c99b6f7ace75902c1d7936ec4f62b9ba85ec92ba0a073e4ce280e55024c4d0468324ca7953d06d4d682e041e4aea1f537a99a1f9912dbbe39664c7991a0bcf1702c28fb6e0512ff2e5362f3c7ecff949663ffbb052a559579be70a3e7f7809ff3223ab2feef74a4a452c3f7783121a4ac87bde5bb990b9ef7a01d2ae1e937752e109eb7ae4d5b7bd873ac92b0301d9810ec4f6ab08a866cd0 0x583a326b1407328146249590fa09d06c9a4f327a4d25643ea6f419024fa99d046a68bfc9316ddb8898ef2f09baddff77de2faa4921d3bc9e534993ea1f32681ce5e6383f477c6726fab4b93ae4f9de9b7957d5f9783f47fca64abff93052a55c9bb24fe70b7cbe4e4a9fc9fe53e53b932565e3c7c35ed1bb750b7af7941cd49bb9d7994f43d7256dbde939d6409074e4cbb13d4ae66a13b34100e5c95c501baa4d989a9ad054954eea798da87d04c9a3eaf3533a9519a3fe58d68075bbdb649506f0394c49329e54f31a4d1e4aea1f5325f2dfad06f37bf341ed6c90e0de0729892653ca9e6349a3ea1f5339a01cb75bdfefde50dfcbb88343b8b3b244f3279cd2664d9f535437f2cb36d80e50731892693cc9e7349b3ea67534dcbde44f2a798d268fa99ade15babcffbb975a097921f340396b414fe6ff7ef386fc6a1f478a71b4e1649b073a7a7640807503acc4d04c0b4f4a7acda9b8167811a0ad048b9e3ae7edb4e326e135603a13d3b24db1583a81d662682605a7a53d66d0440b3c9b62bd05682475cf7bcbba34a3bce926f3abf1446ed90260503a41d46240a4f527acd02cfa09d05694775d39f77507044f5a7b0d030fa0ba04fcd6e6d80cd07598902d3d69ec340c3eb5e82c5e84fa1d889cd4f59a059f5acbbc25d9a44f5a7b0d030fa0bfdb9ed1ebe60be60c781750908859a7b72113d69ec340c3e82e8153c89eb4f61a061f417fefdeb86b07b7199ef547c0b2efacd6e447f8a71b4e204977d60bb373aa17ac1710faf687145ce670945f30dc8d78a2f8a143723720a369c52e28be61b9287145c97cc0a287154b80a1c50a287145f31b84fa1c517cc6ebb1f19ed696d3fbb886ca5859c3bf7be6c3d2d14bcf25b9c83c0903e6013e09f1340d81f3027d60075dbff9657ec07783c0c49804f827c4d3027d07eb0182e5efda5fe53fb01de0f03126013e09f134c09f41fac050cfd80ef0781893009f04f89a604fa0fd602813f2d06ed80ef0781893009f04f89a604fa0fd601bde52eef227c13e269813eb0150d19edcf68f877c89f14f91a608fac09757e2f7b444ea27c4d3027d2f78cea2d942d19f1e64864f97d57ab813fee3e1a60aed468f8cfbce228182f1beb5e4d1f3a999e83eb815950cbbc5ee37ada9c31eb5eae5ac1ed30977ba7e16be4df5c257133093107fae0dcb5d70d30530bac38fe13efdf20f828ae0a064c210e1f4b2f7fef3cbfdf2061769f204ae2e7bbce8494be570433e4d0981930877efaff94cc21eb830bfdf2061f326531ee7edff0f3032610876f9f030fe3392bdd81a4ffbbb5f35685305fe064b5dd48be01e66de8679833e6fed2c1668c098198182ec2dfc2ca1d8b38cd047c870dff26a3e6b341630bc15d9e91c37f2cc61a1d8b31bf97da91c3dedbaa58c25f6aecf83a3e769c35c6fee8f1fbbd1f8)) (branch 10 0xf7de7c06d6d4039f235706f796db06261a03c14ffa02cb7bcb0b0166d92bd6784d713b26226266281baaf100fb98832bc41262262a62d3f6af109fc98834c3cc44c4cc61e62262b52bac58eb75f76fbbc2c3c2c0bde4a10fe9ccfb9cd0772b261c1f69fcd93140fd07f189ac64c727f13fc6987d62e638f315ac6eb185fe5cc99963fc63ee8026f7e8d3147987cd8a073637c89a69f734c39f5b18bb8e0fd0df0e520afaa5c7cef4dbffe2eb1d0dec1c368ae2851791fa1fe12c32e645aa74a956e75d8c57a073637cfb77cbe4e5ccb864f3bd8fb0fff97c984fc5df60e02fc1c9e7f507f794c36ac05857b09b6af6364d8065abd807bcd832bd824d8d284c3a6dabd84fbcd834d8d5ce61cf3634afa50dd53ff145238226c26d9a281f573c1062f2dec244d84db34503eae65dedb35d2bc2f7cc7fbac6b079831d9996e4ba4431a87279860110a152cdad35937d542281fd160dc4aaa19834f660f668a1fac1cd8cc18edac1bfa07f8e4d1830d8dee26ed7644813416cc48a09b69cb34573e92d2853e6e7b32de628428ec05b06598915d3969cc3418fa50d2bbf6ddef2ecb6e46ffb01980cd3126b4e6a770d041f436b5d0b979fb01980cd3126b4e6a770d041f436b5e82f6e7d3f3037218f062c9edc8dce889cc4e69a6b3e86a0697661139a9dc34107d6bff7ee6f78187b7001a3b9d0df35977139ade3bde0ffe997ee6f5037231a2f30c68bcc523817981798a1c53c02cedc821b928715438a1798aa42f30f06d7c26860c66a06e1fdb80531bfb0bd93448f12821fb37fde5a44ee2794d264fa1143317a5305ff61a1c4113b89e534993e84179e44ee2794d264fa10593d86871044ee2794d264fa1140d306985aa5fba9abd97b9f549ef6bb32a93466e7b1b06bb318f17806a70c6b7ffbb7026ee5fe9c7ff4421fb2dfc26bb52fb0a60a604d76af27e24dfe876a1999f739a0ee4be12c78a6580f3e9f367f6e5238accb33973731a9c30bfdef948e18473e8cdb999f73062ca0f242586c02cc792c3549de6fcc0ef33035e2875f61bce294d6590c151a9f8e284b536d626940fef90f2691b3d366b0554ecd4acc5c533120fc5632bc583f60d31665632bc5920d31714cc4cc6a7f558caf169fe834c59a0d31731c7834c5cc4eb19ac6b77c63f3b5defe0ebf45719ad343b1673b01f80fe312637050c531c9fe4ff9a63663cf313ac66b1c2ffcc0ecd4a83e41f8624c627f13fa698d3eb13ac635df2508fef7e766b48bd2fb01f80fd3126270522a6353113f269893eb19a14f3b7ec04407c9893129f94fe1a630fa15ac48fc4ffa035a68760f00782852fa00ef37cef63fff406d75a60aa7c47e60779f2334a847508535712fdfc9a65262ba7569b352b34cc603741c8724d3804729309e457894fe4c49a626630f31334ea57530fedddfde7201d7 (branch 11 0xe0acc6ad3603f41fc726014d4c727f95cc27fe4c1a4c4c79e4c4c66b1bac70f7273df406c07e03f4c498d4fea7f8d31c7d63358dd5a3fbf23e3afd1802b8d80fe07f98931b8053531e9ff4a00d1807d63b58fb25efa03603f81fe624c7a7fd28034601f58ed63f5683afebcb173b7fe61356863b1bfab426014d273d3e869843e80b58fd0ee1993ae32cfaa8a2d77c8d7fe6076b406ad08879fbfab439716fbe7a81dbac47cf65fde678a50601e53603d15811507fc0280cac08a0900e0186c98f4ffab022a94040280d00e018688c03c03806183584d63c73d3ff79fe3601000409c9182940abc7a50531e698f8c23cc7e981a60bc8fef3fc6c0200081392305281578f4a0a63cd31f184798fd3034c1a7fff4b7b70dc9b00800204c48c14a0528234611f4c0d307ee406a73264780206e412506b48437d5891867f458a732eac1cc528330fb46985fa9ccc50f1a9c1e8fffbcf70dae940c8105b23040815787020e61ccaf0e49878c28c34a095e1d28398734c3c619e61f4c1d30873df3f78810c4ec020808331230d2834a10d18878c1d30b4c379ddfde2046c020808331230d2834a10d18878c1d30b4c3785cf6e360102041189184941250668c33e983a6158bde7b71b00810208c48c24a0928334619f4c1d30ac67ef102360104ad82041c60995b049183186941ab60a50918268c18c43c60e985a61964b903b0082020cc48c34a0d28434621f4c2d30c52e5c82d804181086246225089429a314fa61e9883883bde5c84d6bcd63b112854a18d18c7d314bb979e44a1528634631f4c52fbbfad79ac7631f5add285c635e730f4e287145f500fa19f6e36a1e6983e91bffbc043e5e88bff3f9dff3a36ad6da1d9e9c1650dab7f61dabd38bd43fc4d121d220379d0d96a4f6590b8ba5bbc6d5ed9ca38a490bf7f608a125c973a53890c1f56456d55bd83314c8c64135918c896a97b835d9956456d4944a9848c896a36928c896a97b8c93e928c896ad0cddf8965ec79d2dd80cc0220c48c84a2128937c649f49686d32287e5c45636ebdb0198044189190944251268c93e86d323c7333fe26a0360110044989ac8c64a5129451a328fa646992d77cb87ed2abf3bcff89b4b760110044989ac8c64a5129451a328fa6469935185dcb742305aff60078330c483273128834641f56f437a10f06628240885a44ee2669b90115f5649e32128852e34a2569166fab2e324ff5b7565686d3207c7efe96bff9852a5c0d46f3955f9ded9e2f7931f96c647f8b941fa0bcca11f68e652d2d225109449a324fa6417dae44112894a28d1947d326c76fd2d225129451a328fa64bc2f645991ffa037274b683f13219e9adb836070f2863e75a05d33fa28627669348a0cc077189ac8c5b22c0e4f72512696e458c93c5ba1b41d4f1fff133f4f4ecd268b4114198626 0xb23064e627b8d16c0e3ea2e8616cfd803c08a6248a98a9cc3418fa5ba8ad77c587edb1ff136c01e0453135919153153986831f4b7516b6de14bc891e93c68b4fab770f01eba2a7316bb8df50e831feab7515aef90bafcfb9ff1344989b1bf1344b49357e25a4b171394f3cfc4d121d450dce6c4865d27ece9b035a6c0ac5d91701095c506648a626b2322c193989ee348b172071f4948bad3a19fd0b7e243a8a174b60270330c49160c9cc4f71a071f4948ba5cd0d663868467c48741c2e9214504e50483316bbb71334dc8089fa9a871e18327314b8d3dcb48a37d595038feba55358b564e92874b9a18783f3df4011315338d170fa8a5363f158ae3712778b402e95250a703314120ee5a44ee2669b90027d592781c9ee52e34a2569146fab2a324feba558b55cadcb4948ba1b41c3213a4ae8a3a9c182113989ee340e3e8619ccfb11f2e489ee4a24d1927d0759ed8c8f7db97aeee225109449a324fa646b1d64bde44a2128934649f4c829f8950163932e6c07f221f89a25bd44eb1351b73287b7a832a98277ccc15af526cea98577f2c11db2993ab5ecd26982064ab181b9063935918c9834c14109b392b3b49dc53086d2506820fa4a3260dac9d6447acefc49d392d00de5ee3a7717b9ab5ec07903d4e49854fae4ad0614fca98436929893e92993046b05ac28ce4f3de58227713e469823e840f6e47dfbe4356b227d53f269893eb0adfb7913ea9f934c49f585adbf28bde582247a7d4d30a7d5b29f890e8786f281f340574b12c4f6033d5db07acb6b5f225b24b730b77ad6dd7129f953092dbe1b494b7896273127d252de2589e80eb0a383ffe25abd6c06783d4c49854faa7e4d3127d25a03ac2bcdc4e94ccd3ca7c49f18ef6814380cd150d3ca7fc49fd0b76033c1ea724c2a7d7256830a7e54c21b494c49f494d3a03ac2d88fc48759e1bcae96c07a83e4e49894fce4ad0614eea984369292a7d2500eb0bac4e2b5d63a5bde96c89369cf34027d2b37bcb79126d39e6804fa56f896af4326ffe65ef73df280b12d1dd9621ccc900c95bb76a053eaa6120136b0f00cc29f59700ea545cf99644e7a774d254facbd01a7e7f77e65913ba9f534c29f597a95b05cc40093cab21e1335281e5723649ef33e65ba045749221309320d350facb88d69b1ddf9963a101bc91309320d350facb88d69cc642e582e7d0044884c234d27d22cdef3e8022442611a693e91673e658e840404ba126429848836b0f11350facb88d697e8827e98a44c24c834d43eb48bddcd0d2bcc03242c431137eb21c324f99644c24c834d43eb2f5a5e173e6591309320d350facbd69aadd3147e13f12a003cae90792c07dde48828415d40fade062d14bc54d2914e77923fdec914c7e9238b9ec5f24f9038e62a10e8aff946c55a80f633e2480f90d8e65d4aba912f621c)))) (branch 18 (branch 15 (branch 13 0xe2870e7f3bdcf89500ba4f9ebae50abdf3572897b10b240dee74fc4bd0698d55b495d28a9e1b401348c013e594c0c4a31dda5742dd621d05ca38ac08a1bcde97d406b6dabd9b55a15a644549027d60749698f153782df9818966cfdc9125d278d169f5817bfa81a1f8bc5b9be29429e5ffe24449e4c234d27d2d17736f42307cd6f87290b0fda157e77b67fcdbfe6cfdc92e3493cb508df5d3169ec4d605e520b35b7dd17f1728363e605e472cc04c63cca0d9fa0d889599b4a11941f965128c7bd35a55433cd60733ee49ab2d31e6dd25d308daa9b79a4fa4a2dd4097f8b02b3b7178911269278d169f5b7b8d00f5d0930d6a41beba92ccff55bad3b9bf1261d251279ff2ca31ef4f135649849866d545b2ccfad21635df2055f9ee3d2caf611722c821eaca69ba12642d4937af5586d54d43fd6cf5a6cffcb2981dd42044c34c836aa6a1e69d59d56d8dc8e84666de830b5ff893093e2470b7e247cba07014c3c7e594c0c4b7478583089849866d56854b33eb0316eb4d8fc5f2a1b71e22612619a599f5a6e8530312043ba4264ad4a37d4190c7f5f035b3d6075a817d84ac6bff2c8b9205be76fcf972c5e1e8185cd87e594c0c4a31c721cd91a1976393565a63cb34c34c836ab42b4c89a87d607496accbff96518e44c34c836aa6a1f5662c7c898699069a87d5985bf30244c34c834d43eb03ab3163743981048ba4a652d4e37d572027f5f035d4d60750df2c87a46fcc0c4a31c89929946d322027d607496a1a847c89929946809f50c5473554233e6062518e0137494ca5a9c6f5d9155cd322027f5f02ba55d56b03a4b50d67f328ae13303128c7046ba4a652d4e37d572027f5f02ba55cad607496a182f6bff2c8982cd039a1be2f267f1e8cfcb298189463bd4503927cbaaf6569644d59698f014ca4ce36ab4c890d170fac0e92d31f4097ff2cb7924c22652671b5521a2e1f408b1f22492649a431f55967ca35df981264a50392b7e6062518ef522492619a599f581d25a63eab7449f98189463e6070f25d0d325414a320da15a644863eb03a4b4c7cc0e1fab3a7c3ff9818911325328d013eb03a4b50d437e2487279322652671a2e1e436812cdbd9c89929946809f50db91f9812ccd606606c6e6ae53335394cd376e6fcc0966797c03396633d350e359dfc7ffe6062518e44c24c834d43eb03a4b4c7d69a1bf1222612641a6a1f5a4b36f22612641a6a1f5a7ecc7e6062518e44c24c834d43eb03a4b4c7d69cd55df303121f12fcc0c4a31deabe5134c73e6364fb30528415a1f7c52abc2abc2a9568a55a1ff18ef52298cd630ef33e60631c5b4f92729812ffe605eaf2d28aba1078978a19cef73e62262e5aa2a79757e98ff303128c7f5d29aa28e2c5c406f5bcade4330660fb82f80f16e2058b88167807bec7e4e43e56820dfca961ccf (branch 14 0xb92a58587273b9a1d85978630eb3616fed72b0032265eac2c358048bf8265944d303128c797226b6dab8694ad12cc8625980c5a900ef9722c9467af655ab3340c2cc5ecab5f04c4a31e5c8fa4b4c7a0fc132ca31e5c83ac49f4c7a792ff826594b931272fdee051b1ff0490f5adbbf049de1d05ff71282631e5c8fb7fe099723d6ac6fc12c49c2aecefc12c49e9e49f82659448b922f65a9e7d243257fe0996513074f63dee378fc121d3eea17fc132ca26d4f3d0df826591ee91049eaa8f71bc6c7fedff826594c09f581ae9b8ac1330243bdf2b2c348dac2162a93ec47e2c4b9d4fd605990bb7c58ea7fd2edf177581ae9d63be5a6a7cc0d87e0996513463b3210d061f49b4c72ffe0989a6062518e43eea4ffc132ca269813e9337df9647ba54127f826591f6ffc132ca263d61acc7e2ca06e8334952edf167f2d71229f826594c0c48fac0e922ffe09981972385bf049c5ff826606252e476fbe779e16d083e0a79ff04c4a31e5c8f8a977c643df6f9f2e413f04cb289a2518e7d25a638bff04c48edf7cf80d064dbb42079f5af82626894639ec7fc132ca31e5c8f437e099647cd4a0c9f329efb7cdafcbfdafc132ca269818c7972268583e93698e5ffc133032e4549ec6fc132e47f82631cff04cb29723bdff9b493536b32e2b7af2d70af9b4935a92799f369a09089f36960b9f36934fcdafcdaccb8ac567cda4cbffb894b8e5944d303128c7901715797e82ae1d8e1bebcb10d31b78de56cbd776ba8ae16beb5d8a3c6ee2f05787cc36325c4ac6b22969e73c516a68d8b82cb79a0ee76f0f983ec16f15224b2f51f3817dc8a5a2a5bad67d99002de2a5179dc1923b919851b194302bde1710af7924057bcda5a5b0b8ccda8f3933dcad9e8641d82fdce5de3362f9c55c5e2e348b615e1f315dcb590a45325e9e9851fb765e85a54331523e5ba5c5fa2a211fe691e5bb431bb4331528bcd6450c08fe60cabf3ade2a7739aaee73078ce68319ccf19cbd7712f4d1126171a18b62968a3022d8a5a79cf2de42c66861460bc60bc63cea25bb07f48fca332f5150116b3463e56e86171ccf192805496f15224b3543cb742a4d642a59aa1e64e5e434b8dd00db3d562556286255b764d54900120146249091493a697a3a9aa524303dfe12364d50048051892424524e9a5e8ea6a9490c5beda3113b0028074c497a49d4c034da9e6a9490a5eac153c9e63a448758f3ffadcd52189b19fdfe141600ea606c920028104c4536b21260260994bd484752429b57cf1c15cf2c01d4c0d8082084622a9b59a5301308caa5ea693aa90954daee8e8f22602609a423a9b5ba012e82984b510df515349dcd99485b4798f5bd0575b2c6fb146c01d041312424c14c234d2752f4a426380db1f31d81637de707b0074104c4909305308d349d4bd290b6c7cc7f6cdafa 0xdb098f63985971d25d053096a21bea2a693b9b329085df2260a611a693a9098a181b5f16263d8e6160bbe44c14c234d275210a5d79c1d754c5bb5f18c12d31e42177c898298469a4ea4216f12f383dafd80761784b005e79b058d80ef05b3d6d5709b463119919a4a1c7e06b95b269046048392699a8984af2d322659a65cd43ccb53294d2c0fb24dec27cd808c08e724cb4c757a53226934d3350f34a994a65b16fb6d277b09f3602302398932d31d320d350f34a994a65bc29fb6b6ec042046312652632639a659d4d2a6535e93f6d2fb911a5d8bea35e934c2f62103a1d63fcf6079fc9ff648b734d6e3b2e6102fc42dbbe63bcbc279131931cd32cea653036ef98ef2f09e44c64c734cb3a994c57e4ba3263ad4837d752659dcd994cab3ad9fb011811cc499698e99069a8753294cb607ec04604731265a63a641a6a1d4ca532d8df18c62263a641a6a1e652997ec700d8d96238c18fc16e4779131931cd32cea65302c4718545f05b91de44c64c734cb3a994c3ef290a51bd8cd9e318eb79097487238179420ddc96724cbba5265c8634cb90d2ecf35243280a1c71fbd90f8f8cfbb92ce4ba5265c86348697679a9219405f3dfb2011325328d013cd452185bbe44c84c934863a9a9e3f207a1c9bcbd284ac31575e99ec5f37e6a316fbd5fb2011325328d3520275219e14fdb5fd22e0a91325328d013a90d63a4f03e91efbf6487c63a60864ca0eb1e790deb7e58ae5c06b098b1de3fc85bd93b012812cc49769969986924752148650152ec724dc776d79dee70a71382c695ad9e86539322652659a5d9e27280b03f7a51f089949966976789ca02f9e44944ca3404ea270b77c89289946809d44e637e42de947c31e277b116c2fb791251328d013a89d6639a18fc180a367ade5c6ba90a650e190c119e98d34275212995342c0f17e4299438641a684ea42532a686e33214ca379dcd994ca67f5b994332931e035d0bc1926c47c7c88f5b62f2fff24ca87adccafff0895ca432365e99f6d971c8532889949966976752128086f2d22652659a5d9d5405f3c8994996697675501b03e651132932cd2ecea0250c8b89dec579c17b6c8444ca4cb34bb3a80b5e82fb1dc88aa1b45b8ef58b656cf90a650e45044ca4cb348b2ecea42532940581f214ca1c8a0899499669165d9d484a65280d64c556d9f214ca1411245314d229d484a652926607c853285044914c5348a75212994a498273561b3ec1f360bd5cd859f31ad9637e42994449149f34d59d484a652926b365c4642994449f4c5348a75212994a6ad8163724d415ecd9f214ca2248a4f9a6acea42532949331d4564cf2248a4f9a6acea4990c8af52db34870fd37b49b6c737648f09eb6b6d496781a5c0d5396de1db522dbc3b6a45b6db1c7bc3bdc1661cedb1b6c16af31609a7653e7aae5a)) (branch 16 0x7e26200d2ee495eceba7a150bda40a955ddf33baaae2e9ad51cf5c5fb6f6b9ceb249c15d5c960bbb13655c92b17ac9f6492500014b17f1404f5523bc660ab24941ca6462fb99a679a4928baa49e2f9e5da8b8a0bc8c665bee899b69ec92409c09f78cc1424945f7334cc34923a8b91745e629950b31fd809809d78cc13e2e399a671a2e1d4928bed77e989ba98fbbce04f8b8e669a068b9174f17eb7656e5c589951f04e7334cf345f3c5cb26de46a43b3273fbc9fed83d40868ba78bf5920b72070f6bbed84f3b57e5dc928b81f0adf97677b10b7e5dc923a924f63b77e4945c3a924f9ba2efbbcb04cfaddf672edccd3396a79beb7755f977170ee6cd248a8f825b99a662d4e37d572491dcd9a5df95d4046a43b325be807a610df592924773660b736f87b5df231cbb7366afc8197640b7e409dec76efc819767dd9759eb7bc35d3009736ee6699869b7924797771ad8097be0904c5a9caaf3bc6609ff55cece49399a662d4e37d572491dcd994bb8be55df04b7334cc34923cbb14cf28a043b57c856acf3eee5aa7db07a679a491eb03e098e6699cb53cdf55f8b87736692410c5bd7f90e52a9f31da8f20bcc532a5f0de82cb2065d876e3c7087a090277b7768f412065d9ca4dfb7fce609f6f7fa772eebeab96dfdf898a2a53ca8d92ee4945404c04ebc6609f1522e399a4a9a2a1e5da92517eb9b609bfedf219bf4c10c2dc9c48d0eb7f3fd9b1e0dacdecf46d9b1d5e3efc0dd93700d015bc66097151ccd254d150ea6f2edaefb66d36789bf6fd9d75fd801a02b78cc12e2a399a4a9a2a1d4de5dd736c12fbdb2c176c445e019d8e01b1d5abfb5279db18503c6f46bafd25f820a0a432bc0b785ee5ccf49adf3bc404b97d05399a481a0a97c78a92eeb9b60961f3d0c82864fa5c056587334c434b1051e5f45416ef808399a499a583cbe1f203d858bcb87a62c23d33d8be6fb64be490f0cff93697d6c7b1087b03cfe4fff63816f092f8ab9b2c50dd6c6178b0d605e2ebefc1043277f0d92c00a8225e3304b97d05399a481a5897c751525dfb179f6f4b60086f82404d68aaabcef198227d553b3961ccd24d68a9beaa92c1dcd994be82be92ee429247f131b00577c1200ab51155e778cc12feb7d515d9cbe825ccd2156881beb62b7d2c4127736651525da42fb17f0de10e98a5f5beb881deddf6f7a0f82733094e5b095bfe3c16c6141bd1eead8aa4e809b99a4aad1837d6762a1dcd9a0996e58638075a617806c113ecc7111f8ebef8c72646a0ef9e51f90fed5f258df38c015d7f2057d371c101b919e9878785866c96cea6f115cdb041ef9efc089b8f0f0696cf10a6f708379dcd985bbe863d31e5bfb87a193bcb98fb83d858a2c8962b6daddcae7d88537a1ba2befc0f611c260a58bfe5e9537d5522a1dcd9a5b96150f7a8a167fb10e46 (branch 17 0x287b47b6206161aeef175fc81bc03dccd24ccd92c1e5b67f7a807b99a49ad1537d552583b9b34b6a87b0b14375b186c458db1b9126f5d5aef902afce139661635b0482d5f9bbd48a6f70c7514339fce91cebeeccc1c057d2066f04914817cf80cde092043e0962ff3fb47c07e40c124a6f76660e0390c810eed1f80e43379bacf76660cde0923c1f3763a5cabb607cde0923afbb330701bc81d3f9de34deeccc13fb179f6f48ef1f80874e323f7e021d385bf013d6dba94fbb330701c86409c25eeb116f12958f079dd427f01c8640cdcea6f637f01c86093ed5eeb78be04fc066e77ba13b404fc066e7dabafe0390cde093a9bbe7c066f049d9fe093fc066f049dd6c6fe0390c127bc8f96501dd93a6f5595559655986cccc7d4239151c8a08778cc11259b99a619a599e2a44f93b07c1541f5595432cac01849c4286e45044bc66094a0f829ccd270ca4ec1e78a913e59c06b9b30aefa19685984344f3b5afc8d77d862a6d36db5fc543b07dfbc2b00e162eb7a05e934230e4501cbc6608707b99a4e1a0f3c5489f27659ee3eb6b6b6c3e2f498b498681758b051fbc2b03f4b598a900b89f00ab00612710a1b914112f19825283e0a73349c3293b079e2a44f6f0df2de152ce023856da6f55964230e4501cbc6608707b99a4e1a0f3c4f93b2cf71f5b612ee3c97d1b998fbbb2c1bf786205b741c5bc8a3eef61baa1c4e05bc2f72a14a93ad92cdc8a09778cc1320f9672edccd32cd2ce5d9e4ec1f054064956c377e8705422e83199c086678ed02ea11c722821de3304493b2cdccd30cd2ccf2760f82a859e5f46a11872280e5e3304383dccd270d079e4ecb36afa0da46fbe716f12c2de8a74c06f559c7443744442952ce0a722821de3304483e59b99a619a599e0f80c14d5fda40cd47ad967bb6b0cd5fda4da8e1cb5de1faae2306e8529c8a09778cc1325db99a659a5d9e0a80c92ccd8a5f468637a063812371e7f753b74df40bbb7e80a161becf66f4502ed734c4ddcaf766608998915d43ac1d877d83b6cf1330e877c53b143a8575d7c4cc48ac7c9d0eed1e266245ba59167899916a6521592aa7d6ec5b7dd9982266eac1bb05308a7e266f9e266245386f3fb040ec04e52f9eeccc1122ba9dd7c48ac7c9d3acf76660876279c5b7dd9982eac6975be79c5d7c7bbeeccc1133f7c6c58c7433116c17b7899fbb33044cee95eb6dd9604cf792ca2c342ed0ba5fa0405fb0d34b113e0af184b157b0ab983938a2dd7c2ec5e2ee07c6ed089765005d8553a11ae6393ca2f8dda112ecc8ad8bcd0899db4837aaea3776accaaade663ea156839c8a0af78cc16649dccd35cd24e783a470026477951f1d55e0a84723dc681750ab391415ef1982cc93b99a6b9a49cf23a05d80132342bf2f86cb7a4a15572282b5e33057800e669ac6800791c93b07dfb 0xcab050e0a9110ab48dc8a0af78cc16649dccd35cd24e791c00991cb70b951de46a0ef2930b7a36b5b6f825e3163c1fbca3050e099951cbc807c1d00e85525e3786f9a10d1ae45055bc660ad237334d5348cf2f1cb70740016ee04476b7e0b26e6729f46d0dee9a9eb6d88555c8a0ad78cc15e00399a6b1a001e0e91c93d25a9f8a53c988fcccc7d76d459eecb60896f228fbbbab4960ec159b246e669ae6cb78ec8e49cf002a2eddf765b044b799e3a8555c8a0ad78cc15e00399a6b1a001e4724f96c342cf765b0735286e824399a6a9a4679a8594b03a4447e43edaffd5ca44ac6df7cfef87f27fbb2d83352f643af896f7755deb645c76920af23800e669aa6cb78ec8cf24f5cc4cda8f12d91e51e7a76ab57dffad9489500f27fc8df0487583f55f19ac7e1f2912a00df4bbbe77b1f28fffe474fab6acf12db6306e0ace669ae69273c00ccd8e294f0c7e2cf765b04863b74deecb60bce98a0322d30cf3d0b0def3a6121d9fdd99822662456d0e877d83badb6cf766608998743bef0edd5e0db75d7c4cc48ac7cd40e877c21e5916789992a2ef2df76660899b6b06ec14f694fc4cd9dbbe26677bbff5b74167f1331229eb6fcfe266edade7adbdbbe2667a80339484b3f8915b4eebe24563e6a1fc3b071de5bedacfe779acef77dd9982267ecf5b7b43ab1d0cdcffde459fdd7c4cfee91fbcacad8b43e3e50805a0350805a1f20b899ef2b944bbaf9e2fed8be0661a0742fed8c1783a1bac8c275f5bbad2d5c5b67cb7a33cf1612802ec77bbb4edbadd2ec0c17d2e6f7062b073364beddaaef3768402d0dd1687c2e2f8d82d0100d05e646f3666065c72c3a01acf765b044b622e809b99a6f9a5d0f2c6f09beecb60896d0afb91418178cc1832eae669c034ba9e5d25ee857e25b42bee450605e33060cbab99a700d2ea797497bcb73d996c396e13e83eecb60896c45d42bee450605e33060cbab99a700d2ea797497b99bc7d0afb91418178cc1832eae669c034ba9e5d25eec56c1f7bb2d820bee669c034ba9e5d3176172b63d8b9b44356c24987cf3fcb155d6713625b62cb03dd96c1a4a113722829de3305f9b0e669a669b079625d25b797715e3c5bf058a1339ab6fe276acf12d88ba0a6e669b668a079b141f12d88bac500a6e669b668a079b0f17853cc98fcccc7d745354fef2db42225b7aef6f9b2771d9743c50adc6ddfc5d740ead974be8d05f7334e01a5d4ed2bb1425d31742f1fde5b7797e8060399a704d2f678a12e92eace3f6df401f03e7d0df4072f7cfe4fc8a938a0e45097ab0b5a760f9e5f09beb0b7a28174be8da051790c134edb54faaef9760b7c212ddee0645c74d93b8ecba9e5d07cc3e1f023fb17962f5ec7ffe4eb914be8d16e7ed82eb08a7e24554b51eb2c51e76712e6a92c3c7c061ccd360d2e6793bee457ab58f84))) (branch 21 (branch 19 0xb0ba0c1bdd99822662454043877f6e5d6048a7a0f8999fcef1f766608999d8ddb5f8999eb73dbbe7daf8915010ef37cf637c9f55d7537bb33044cc48b14199605827d6e6f1f766608999f6be2458a0c5fc0f637cfe4f99ed06f8a0feb169bdd99822668283e266132ddd6f1771d133c5d1f65c7275a575577f7980d08bceb1c5d670b63da560a3b80eeb622f2c5522d06c147e802c9b83704d8c50e4736391fcbaa866c450c93ba322b62f3831290a40c4f82eee5bf1774e991c5d5080bb99a60ad4d37d52908ee6ccd36dc8b206b917c54f98f41f00273349734813cd9ab9b5df6216612c8b142a7cc7b229846045d134b16591f8bbc8e2ea84009ccd25cd204ed36dc8b3668ba380aef80bb99a609a423c8179dcde02ee669826908f207516c5dc6247ae674175bf058c399ccce90e5919b343be977331f6e058bba74c8e2f8fad36f2c943792f18f32a6f074b8f2494379072e513a099b113d21153eeccc196e5ee408991231c8bafbb33065b9024783e5b21602bb2f770596c9647bb33065b2544be7bb33065b97b2303c81097b67f96e5ee40d3076b6cb1f2d92b14214df2dcbdc81132245206aba58f96c4c89152f1f76660cbd9cadf9027b167b9911322f1a6f2c872c3c7c872b7c87132358b2f6a9b0fbb33065b97b902772f65efcb7204feeb61f76660c813fd86c854fbb33044c8ac3ba94fbb3304ef37cf790b2024482a193b2e59ab50de424a80cd48a1366bc825d597d5af24bd92f7466ac99a9266b56a883aac5dc347639b4a73bc9d554ed759ca4bccef2a4e7797f709dbaeaeb9f061f2599e11b732b59e118316e783240e753ba8f12cbd28a72b771422c5b9e0cacee7a165b5b18d5ceffb2e783253ad187e9b73c1959cb160bc7bdb2973039071e1dee3629d9eba14f9e1f6da7b72c58390b0a3bdc5e53cf06411f52c0a9e7c8f71b14ecf5d1566d3edb4de1f67c8ec366ccf9ebd2ebbc40bbd0b678326646ccf42c9d4b3ba595cacf42c9d118bf75dcc09dccb2d55acaeb9f3f66484ab2935d4aab6783274c8ccf42c9ee57533d0b2dcc292975172b09d42b1e1776a158d4baf70bb36af333c193a965daab58ccf0659950b99e0cb732922e525d5557ae9b199e0c87a0e1760a5dcf0659e0c86f5e20c61488244b7bb6353e56b9d9935ba93cbd9bff4dcef2ee11370daea8e9b6dd7c61b84cdbd52cef27fb0d7950bd617626785fd94b6a3b3bcb7b51e6d215d8cf0de1daed9d1895ca53bfb177f639fbe7ed5d38c473b331dc17e505dc06350220e5219b10b9753ac4b626c57132252d069e2fd276d839901a99bdc979a37ef9c3b92e12a960c319b43086772b0564f3666e151ddf2abb653dd97b32d70e42e5a2eb8baf94d5fcdb74196be82ec23e6db5a5f6ddf3bc90b32c38af0639f8db2e787ffac4b621df9fd3141ce285f27b9 (branch 20 0x4e5d20c6aa47efea9fd039c3775f2419b51acb91390c892e19f8f29aec6787b5c629c89c664496caec67e2d4ee9cedfac4b622e377b04cf2db9fa75f6cb8ebb3d9ec8cf1eee735bad7d6bed97cadee839d6b476b9e1cc6f77d2ace34f3d991bd6b4f6b49bdd4aac5a7bcc186eab36951d9bab5ac0d7b0b4fb2d45b9e3df6e2ebc37ad6a2e997588dfbdd291048927dbdd1a1839c4fed7dc03db39dd3b0ddb2f9f59c7ff45da47fb6dbb733c2feef76c6bffbcbffbed443bee664b8ab3d4e3dc1b9afb8fae511cfdf3f6ed1e1239eee2ae4363c19390b8fed1ebe1fd37eee3267796ef92c68dfbe766c1caa8f78f7bcd510a71fe7706e82ee8ac4b62608e83167ca6e3771d74159b42d5b2e0bfa45377494e2c20c423cf7ceebcc03655e4d74165c17e433f1e539e1eca7227199125b31578caece141752ae8f7cfc584dd915d15f401355929eec9ac4b623e39d711dd7954eb2b1d55814e04418e7e2c273c3b84e7e1d4f754ac4b62557a99cfbbd4739ddf915ac06f5ae858ae2644a4c054af30b5c80eab2948deb5d6b850dfbbea8bd6f77d4c16e1592ae61ec3dcd1ee1ceedddb3b7765421dfa26997ee759595bddf9335951bccae71609132245009a0aaf1175ebb46b30cf34ac77e49a64384917bf5e57bddbd50b0d348430447839c273c3bdb30bcc2e10baf3b77e6973ac573854ad720deede5d0197f6fbdcfcb85f92aea19dbdc87ed1fedd72e9851555d7eba69a698b173eccb5f558b3ebbbdd8559859163b55c0ba34a447d88a28a839ce469f4d2209135af5a31636f42a8ae2644ea33217a9ddf354d38aabedf383215c4c89d264ddf51ca777ce911f622993029ce0c957a5a79c4899120557c90d220913436961a878a36f42c9c50c2b25716bdb7812be0662b89913a4cd8c295852bd75c953ba69ee5aa12b2d213beba705e4faa14ba826162be14ae66a329ef69488fb1205499388147122644815592209135a0d4e6ad705c14b12c2b367bf141d899b8a70ac595ead42a2fb2441226a53535aba69575a6de084a4b5058814a6c39c92209135b6d08d06687686d2534dbd23940544ca0b54b81b595a9fa5ed01d64e85e44eed01cfbece8c6164ea3adeed8d4f95ae7ba6ed5ffa4e7f8bbba69b754186db66dea967e9dfebefd3f0b3652daa59f9bdee1bcda42a2f9e1bc3b5b5ba3094efec4dfd8e7ef9fb574e291cf76333b9c731c60bc2e77ba96a16cdb79c69f49db60e410d4cdee43cd1bf7ce1dcdb42552c1863370a8eef92a7bb2b66284390b8ba95f29ab765e5afa0c50e82eb796bd697b5f7cfcfa166587252dcfc6d973c3ffeb5298a0e7142eabdca7075a3f2354fe1bbaeaa0a9652ae2805de9833f1e539e1ed718a42b8a1b7bd307e7e2d4ee9cddfd0a5c6ef60964b19fa75ed6b8b53106739c57b7f3f17ecea7bb2d9dcfbdcf7 0x3ad686d73c398deefa359ed3eccd881ec0b5a5b5a4dee9d671a7bcc186ea2a3b3756b541ad6169f65cf1efb717c80deb5a6be8af3837ef7471591d00dbdd19f82d713fb5b70576ce774ebb76c3e7d67bffa0ed23fdb2fbfb6f377b96343a1dadc1df6f155c5502a71edddc1ddc791cfdf3f6ed1de239eedfaac7653f4864f85c7f6875f0ff03f770933f3fbbe2b1a37ef9d9b171b3797bc95b829c7f95c1ba0bb9b4ad970e832d394dc6ee1aaf56650b52cb8a7d229bb9ca7367b423cf7ceebac81b0ad56abd65c53c867e3ca73c3d9485dec9b6f73ef7642e32a98282e835d077cfc584dd8f5d02ebc135bf53dd91a567c73af70eeb884eaab16d76729c9ab73f16139e1dc273f0ea7bb0f4ad5c85339f766dce777d357b38deb5ccb0a87872a57c81c1a765291bd6ba17c80dfbbd38ad6f7737974c2b043987afee683b873bb772ceddd359abde62ceeaac37def5459d440de6573d61045eaab1175606864eefcad64538b1e30242769e3a74b4bbdd5dc4b852e22ee3a84069a4219708f07384e7877b67af3d79a5d59dbcca2bb9d62b9e54ad658deede8d0a9356fbd898b0bf043a867677167da3fdb8e6a6145557485d469a69938e7d98a1d565a75ddeeb7557592736ab8a7465e4ee0ca6b505ae7234fa6c9d476876b4115ede85532777ec162f53bbe1a9a714afb7ce0c7c9ddfb266fa8e53bbe5e4ee0ca2acc839c190af4b4f39aaaabaa86c9d47686d6cfa59c57b7a16466c61582316bda7936be065e4eefd82f852bc82b16d5554ee9a5b92e12b21e13beba72149f5720bec260e4a614ac22aaea7bd8593b8328b18107c59624732cc9d47697b53f4a13482162585626bf361d899b96ac2b2fef57b15d3b32751dac9d4c6b534a750ade082a6d9495990505dce4c9d476ad7ab8682743b4afa4a42b7a60a80a9a2a5d14581b595a03a56d0ad2aeb4c85dc78dffbf608b78c615fe4f648437dbc111ce490a0ab7a60cd269a642ef623f9dfbb2de082e724856f4c13485df69b79bbeddf6d1bcddc58f92de982690bbe77e8de3307fdfb080b42073dbf6c19faaceddd96f04473926982ade9857fbc821afc3a84d3deaad9cc7a147dfb1036dbf65bc119ce482a655bd310d0577cf70dfba89ff4990b3b77771ade4b7a644ca34ca9a9deb0b39951f2c4d39dba4b7a611a69ef9ee6642ffb7c5690a0a1c8d499edf9e83167eb4d32bbd4559dba345690a0a1c9149612de99469a901ef7488ac4b7a652d4d37d5280f72bb7c5690a0a16912de994680f7ce637dbf7b2bef336c3b73dd3481740fd3a7f549923dbdcc8c63511d85fd6db0d3342fcdfe4da18537f93bfc9d341d6f42c356929ddf1141dbe7062ab4aa2d53bbe339c18eac734f3aea4344a6c41d2d56f42c6563af71c190ac72bdb56d4a7bb12a397529c9563aaaaa7bdca39d644a6c494)) (branch 22 0x652b1d8a5d89cb56395a9aca6c8941da97ac9b783160e536ce7244a0ed0b74aba5792ede99a69b1076ad5a948977ba6bf69875ac4b0b5cb0eda2c34a8685496d7f61b616db0b68fe21b3b716df7635ee38c2390cd9ac33be4997c9bb27633699b3ef7652c36d48ba97463ad65ed73f0637b9c8b599b569f4df557d8e725e391cfde29b7a163dd9677e7e308e6b36ceea777ce7ff3dcfcbef9c1a1768d463afafbd54a9ddf316b3599a4e4be133f0749cf0df49cfbf8dee7069ad6a6d5a7ad6aaeb15f20efa5f5d8a8eaebd925b9c978e483a011fcd0e739a4bef3620e835bd0b32ecf59dd5cbbdd37ff59dc85035eed8aec54755796497b24beeac72b51a8ca7bb3a6b5f209cdbb52bb151d5d02e995cbaa653deeaad6c892dd3b6bd5a3b8e26df24b5add5c42d6e2f7059f597558126898d136a5268019576ad65d6559b0eb336dcc83b13b376dd4412dd15f455e42b29b3ebb151d596bce2ebdde6c41dac9d4fd6bb783256b344588dea28b9c9f5d8a8e5d5d7d9d7b8575f79b107694e936961326de9a8e4492cdf596b815f4151dab5686d4a41dddfb53fef38b4ee33431fca38a6b7a164a9ddf2b7ce0cb53bbe639c19ad3cebeb0d25c1ade85997b9a0ce57295194f7652fad39f55153dee81ceb22993c1a19add89d157aeb3f6497a57d01b7832d49473924bd64e94753915ede9c53453a1b53e4bee338b9fbee3ae8c9d9326de0c9739264dbd39268a664f76a4f20f63dc2e7ab5cfbec964fee513e4bee3d8af8ef25d5a19537fa8da196d05db99b24a41ade0cc73920d6f4e61a64c948af06ef473c6392fdcb19930c38afe0ac066273764c92faa2de0c973935ae64dbd39268af7ebd0d327bd8cf18e4b432ebd96f06639c906b7a730d3262bc1bbb4727fe8cd1fef765f7bf5d1ae85763e8fd0f19cc7e9dcd64d0ce6c2edcf686811a9c17c43a34764d700c9cb78335ce493935dbd39a68a300cd7de98bae81428e5d9bbee73bee7fecb78345ce49396f4e89a28c03273bb22c961acbcec31ececf76e7ec806de0cf739201b7a73cd00f7a157b3ecb7833dce4806de9cf3403df3dd767d876ed991ed1e67633dfae8d742bee3fa5feeacf6f9384b3dd7afb3f7a81ce77fe8fd0fa3e5e6eb45fbce9d761fda81a1ab35c83f75ada6a5afed79a8e24c84d189ade9a868bd34107772eb0daed50cd6aa179c6ad46cebf68d4ff4746436cef769a3b121bbff7a557f7f650711acdbfbb46a3fb81fed49a33f0693814eca8dde8e5dadf062edef64976bdfea3ef67fe8cc18b2af7a39edb06eff06ef44976c41bb95f4b3fb95ff4664e053de893cbe1fbd2c08d3e8cf7bb67b85f76da3a33458351fef433d977f8a3df733d79ed5f756525c1a4e41c4bedd9ccabb0ea5f683bbd1cbb424e6d9ee3db84fef273fbd4715feeb25c1b6cf7bb77bd125dbdd (branch 23 0xd967e2dee679830bfdd60d273bff7a81cfc3e757efb9eb4345a08f6fe0cf01c5070589461d70397f28d452c160a382c58777c3e3be2b236aeb49d85a3be32d64ea39c9831e51ce6fa3a56519acd5968cd66875cc2b11006a594a77bceb2ee80f6068b293326ade85d2ad677bd40eba84a9eeecacd2e149ed56b3a85a9ef7b8eb5deb22ce0703b95ccab9ac0a765dd550f25a1cb876c8b28b393326b41b6f076c9a5031ce48b293326b417a0a81b6f4f11a2ce4cc9ad04e83a2cbbd417de33c4fde78d18eb9456259475d2ba3aa862175ec8b393302ade0e373924cc0a8b3b7a78cd0262cfbd1ccd7e0d9cf41b2de0cd73926bb7a734d35f7a157ecb78335ce49aede9cd34d7ddaf7fe8f711905a39bfe82ffd9e67bff7fb2f7a557f7bf5b5ffbed350c9ac967baf5a55d75e73bffbae37d1d90d0e9974f56d12f03b1dfb6860738240c81b6f4f61a06c0ceff4ef60b06fbdb6ec81b6f0772d778dee727d43fbc0eb7a7b9c886fa86d43a06c0eef559675f8cf6e7ba3b8903ade9ee340eef42af25bd3dc681ddf3dcd6afb30d177775196df0d4310bbfbf87b51d4328cd947fc269905befdc4781e46b22db3016feeccef7d196794ef80c7c6fb6fdef907cbe8e79da1b4145df25ee177c9a183dd537e1e88d30130530702bbfd3be02c179f2bedff25bd3e6e4437d7055c1cc14c1f7aacf3aedaffd19bed9920b9f667b8b57d19ef77977ce5bef9fd0f2eb68fa3e8fc75ea2b12fdc4dbec59c0f0a7655657e169f7bddeceb643241b937d81f7edbffdda1ef977c59505f62ce07dffee57fa341167b3bd1cfef433e2cfbd6252c08d3e60fbede94fee17dde6c905f607dffee5e7df607dffef7fbd8eed34fbffdfdd7e06f7bfed5f46c875da22ca2ce07cc213417a0a687565dd682cb16703e613bff7a44fef5c215fec9045913be7e2dee6798381ff4020b7c59459c0fefb7eee246822ce07f7a874c26757efbc6d14bfb2b5add1e977ca3cb41e69dfa2d6dbcfd965a0975ae2877f8f3f6d2ae2c63fa3bfe17c73fff7d406d71d47426ac0687f4eed015025fb3bb73f56bfae303e0a2fc3ad6c98b98c98d806de0c2739262e3025aede9c298d4fdcc64c6c604032d7deec2a773dfdf836d012fd405c02b00bb805600ed02ea5b502314158e7e8cd19b1cf84b4106edc17b504bfbd42010aa029435c87262afdfb3ea06ac2ef00c615bc190b4821bdce4f5d8f56177d31a2adbd390e444a0beac1ab0eac4aaac60c61e98b157b8e643e3b42326821659eff51e3135d58043250fb2312316ffdbc08873934c78c8b7a50f18a68c48c5a3fa63463f7bfef2372137d42bbea1baa76462dbc0857392316de9429a31a317bb450bfef23466fde1f677cc8639fdefc39050381fd3ffa33458c52558af579056573c2e5fbc3d097f6efdc86db34ea1f6eeed10d044fe 0x74dec8c7b7810ee72463dbd2873464464c63f77ea1f3da0887191093b2de044b9c91936f4a24d1917eb8c9ee2972e446cb78112e72464dbd2893464f71f4493f6de4f6e5c8a46eafd45868233cd197199df6b722ef28c750976a37724d19919bdc5fb918db7dbfe4b7a51a68cdef7fe8fd0f68a35f47b837259f5a0b028bdeed5cc00f2caff51b384d814a7b97fec99e8b47fbdde160529efb981e77d47341a28be2fd586d041a3a47b97f2714117b23d6eefbfe3b4865a0f2cc488a42912f2922c3ab6d2cab447693dc15693412922fb536dc32ff275690e92a2b13021359683055a8cce86ff5dd1dbfad768dcda1c4b797d145f453a12e8f5354f4c0cec1d91a11a91ab1ad1af6f0241ce48d28d48d78d0b7a5211aa68d38d58111a1dee48331248f24c3f52d40b0ab145828d828ba52ebd2f0f2643f535458696600d0ef7fb6b2e4dbab58f8ed395693413b3b5fef9d75fb5a4636d9e7da09e9a02addab49a09f97829aad21e500d9f56f55bfde37a37ede050ad2886f7393ead2ab76adfab85de34a37637e3836f4a7dc886fab72adeab8156fc6e46f470237fbd708389c7c769fcb41e69d505e54356955c06828a76b57069ea31427646fc70ade04fb9c91c18e1470e37ede94f9a37fbbcdf6827e6ff51ec8dfb7813ee7246fdbd29f346ff7f6827e6c4342d35fea3d9f56ff78dfb7813eb4a11bdce4fab83de37ede94fb910df56fc6ff76b1fa324b1c73ddce63c9ff791fdf543bb2de05139c91c2b7a54468e0c70bbe7c45af6f258bfb3d5affed08dd68c91e1b93fbd3d42f8ed445a3151d5bf8e1f298e16c3b23878e1c385bc09f739237ede94f9a38547e37fbd65b3317fd95017ee076fa9f4d1bfde8edc9f25bd2a23470bbb5df644bf0de2d7ee51519dadf496207adca3efb76fdc0ea348b97de3ca4ffa539f33474ea9462a66829e73a5eae33b54db238f1c6b7814ce72471638d6f4a94d1c5ee5e7d85fca568f476cb7814ce72471638d6f4a94d1c5ef9ee6a4f267ab454afa36829a680ac4ab8d45dc9b36ec2caa295452ad82af7b94f8183cdfea3daee4dfb7bd1ccc4783571cbffa2d9b68ff7cc04a4df8738a271403cff47fdea0e07152cfa3283bd0abfbd1ffa1ed5fdafe7fd9923a019edef06760d34714966b27b2ef4a82ea27f72ffd933c717bdf8738ab7bfd9e9b6b1c5ef57173abda1d8d892fef8b22faf274b3ce977a71f7bdde3bf07894979485265f8ebe056269a99369ecb41717bf7ef38ddaa2b396f0f97e6ae4661058ae229fa22a0e8232fc5ca48ba1e077e847aba5815b424c069b9311272045bd37e4d9b57f26e044ba77bafba79d19e8177859a065501faa9a2cb2fda0aa9a034ddcac32b36d02536006acdecb7839d693a37b9c9f572ab556ef78e54a9376f4f3b910df5aacdca937deb7e3849f1df3ba53a292e))))) (branch 36 (branch 30 (branch 27 (branch 25 0xb2fdd2aa7d7715e07f2ac6c8e55bc0aa51b8e7249bd3723971cab7a79cdabf8e5c9bef7ff737e5ff77578e732bf3935c78d562f7fe5fd26fde1e9bbd18e6cf4104adf97f7ef0f40e3be2c038af8e5f8720a0717ef0f425e3e3bcb74e90a4cbf1d6c0ac4a37e177d97ef3cec8af3678b0b78154e72457d3726cf1cab7a72cd16115fbd46ce7ee9cb6620b1492e6aafddf78ce5ffa375cef2758e2501588e8cca0934dc835bd398683772f3d1d9496f4e61a0ddf3dd9ead73d1c711ecd9be490b27bcbe4f7c526d1c77e5fd2680a496036a53650c79829c77a399a3e0d827df8679ef76559b693dec7f963737bd6d2b294b3e352620b1de855fddabf49a034e37bc14d14935b3d310aacbaac942ff4017d602a55764a147302fc17f6513fbdf7efc39c525ecc5362d277b1ff49a03bd6d339df8738aa9ceaf18333d1bc73e0d81c3cb2468e6125fc0e76eb5567ac75bc3f006cb4bdfdb02b681aaced4e6e1b6070b03da22fc9660b2b1eb9d297faecda55d3833466cf273bddb1f3092fef7668cd0ea3dd718f25bd3d6e4437aee0d56150bd38316102fbd439e3e3bd9653092fddfaedf7bf0ffff65f68248b0d5fc0bb7a764da55d383311161df39b4767fd946acd10d7def476ef88dea0f7fef7e1bc47d29ff2fc35f4946390f4106ab00b7e5ff7cf0b9beecdc0e1ede7c769575653092fe07661317c6aece4d5fe83ade94a9b4aa131abdeffd0dc6fca615b9944d18dfeca63668d0bc3f7a3b76b50bc3d08720ef437fbc6717beca2c2fc3475fef143dde1c06a3cb3c9bf703aff3efbdabeca5fc0e7ab3acd4c87da3993fc1b04fefecbbbffa028bb937daacec70d587ce8f6b97da0d3f64a17dc0c949a2d05ae1537dbe837bef3c658b02c82e8dc0c91a3791791472d26125fc0e836e22e842b7ef37eab3ef7faee89b77ef771ddcae9fd1b887db1459a2cd103a0d2d20741a8cecd0b7b8e61becab33b6148e5a40e836cd397b8df7bdff2b7e07770b7e0ddc792bf9832a590619f3ff65599968f27bd5ab4b3fb85fecab32eb2d207507bd706514bd977b30ea5fde97bc6ce3c4ac791f6502e8bdeaa3baceedeca353bededecafbdeaa3308f1fdc5d5941b66a6e8b41ee339df9702fef76dee3dc2ff6530906ef55128a5fde5fd97d95665d45c9692ff6697b41a552ae2fbdffa1b98894c9697674bfee5ffb297f03b677f97fdeed497fa0aeff2bb94d2ffee2e3cb85c1414bc5c8314fb275acccb498481db3585ee5ffd2c81d44ffbff7c5ee52a2d79ff2d20d627bd2f09c15158147d94c0c9fdf697be04f709fa749239693092fe0d95aff7bff437346531e7dc4a5a41bbe5c2e97fb63761c09bef7a5fe1f64ac7122bf7f7ff537e389dec6787def50fb39b497cd2ce787dee293e2bf7fee566448fcf92bdefb45a0d8e5371b1782a428366fcdb895f5 (branch 26 0x61505e1428b66ba284615cfd04bf4eb7a3c1879c0e1e6032d26125fc0e8348726a6b4d8d4e561c57d1c06074870ee7f9fbbcdfd780c0e277db1fd780f7fd780c0e0ef7ce633a3fe8e032d368ef9c9ee6720bfd1c065a40eef5bface6727bef1b399e84659c0bcac78edfcf4233393c7d1c065a41a439358eef51d9ccafc5913dcbaa4066103bdeed146fbbc065a487efb7fd1c065a4c277ace672bb46033084ef30853e8e032d26125fed150eee5ffa398497f06a27fdf39fc065feb0fdde7fc060741bbd727272ece6f7f3941827d1c065a4bf81ddeae2fa37dde0303a0ddec7fc065a41bbd75eddf80cb481ddde47e032d20777f80cb481ddf39ed722076bf0196930903a0ddeaa5e7dc360303a0d21fbe73c1d758fbb1e032d20d21fb97b764c1a43f7969663766c065a7790efbef3a28dd5fdbb60a8ff148ae33e04473993d82e4161d7164c9c9ada5d725593935b4eeb76a791a82ea5b63eb7f63e91fbaba96ed31e988dd6c78ef80276d413bfe3dc45ca555464760b8ea8dd6c16b75cdeea8cb5196d6fca2e3ad251e4aad8b69fcff6394a77a5eaea17ddd45a2e23751711a31702e25d630e0649f79d01222dc56c54353aac74858a9e4e5e1a9d56560acbcf272c1a9d566e69cb1e4a9f356352ac9c05a107507eea1725b65a6646312ffd339d0a56f9dde8bb381d075ef9ddfb2f1c1da30bceb86869a7265530540c73a1765ef683bd5de54337cf7515c353e350fdf3def99ceb260c1e781aec4fa2b0dae0f664caa60a502d4c0b9c1d6aa5e5e3828e4caa60a501503d4c240b73f4f34d2a062983979dcb1ed3334ce74285be77788ece07412b7ceef46f1c1d630bceb8586c5e54cbc73a151bdd4075ab155bcdf3ba6262ebc9eca85ef9ef7b487590341db8bcec4f7ab5ea86ecc9954a80a818e704a55055e382264caa54d2a05a81f0173f4f32978a06c15ddde17b4ccba226cc9954c14e704abc705182a02e7e9e6979decddfd8e7044bc704a829cfd3cd01eed47b4cc907a2747bd6f657d3b45df501d7179cfd3cd2f205f72e995b5d34e76a3c85747bd4ded33334c043a5d37ba55650f69999a7b96611edd087b4cccd301efba855a0fbff4ba04129cfd3cd01ee58f04a73f4f3407b9befc27a0dcafec86d9a42b3effdec241ed6876ca685125f5b68d277d44749072c065e45e73f4f34bc8bd267bdd2863459effe63d9a0d4fade77978e7e9e672022f772c7e74c028d1b8e6e7e9e6a371ce5e776b77e8f4c154feffe68a95b68d22e12fb468efe18d46108e7b1d88e7eecb2714b4703202c172664ec6bd843202e5de8dda94ef2b6dffd978e0eb5aec767b0a309e0edfaccd433bc9981778fd3cd788081bdef9f6f796eeb6dd8e70762d76aabf78e0effa86f7818e7e9e6720207f70767d27677287f7a577fbdddb031a1df085f79ee239 0xfb95a83e8d2078b9fa79a607bf83c5cfd3cce404c0f72c783c5cfd3cd303dcdf4613fb97140d6283ecdc38def8bd7d95ff0db3bd18e26951b1be51ff7ac2a51feed1d77d9527677a5165938a541f469534c091a873f72c7947e4eed5f89885ddfef9cc60d741efcde28c63e77d77f4534fdefa9a60660e612617bf8c7c59effb6df2503d33901dcb1e8c7bcc1a60fb9577cdde9bd9339bbd8bbe6eef47f7f670fffdc2b1051c58cbc1e778fd3cd307dede6be7db91fbff7be7f7fc1e978fd3cd7880984ef6fae9d76aa0f0e42163c855df2537b223d68c7044a8e698acfee0dc41f4497fe6989821b3bd37dff65b3bc4dedb4781d990ea9eff34aceecb2714a82ef4c99d9a6989bbd37f7fee80272834376d9fdc272e187b2c9c52fcd3df7a48de7641c36e089059a6268208a26a384f185d8ee1ad9eb297d4404fa3bff34f7db5fdff9a7bfb6cd3df38753f6b8a435d3ae5837a39a626204fa39a7bea7ed735c561574de4a637b2bff04128e1330d05f4bea236b993159af34a71fd1b4c3c4d0412a228d8f47b4c3c4ddcbbbfde919fdf5d61bdd669251c27f70d511ae5c86351aedf5534e7a363d1ecbbd2e7ffbd8e09e8fee6a385c90304f87134f7cfc3d39d578f2d242dde4d378ef3595e76dd5d5fee108f7de5f168a24d92e12d24cb9c1eb78e0f797098573f4f34d72d24ccc3f7156bbf7dda6d7e2f5fefb5f46126ee2dee6fd14287afb2477fe8bdfc535a0f72f7efb7e8ef4680a8bed04268816814bb2c532a7d9323770a9fd1419ae7e9e69afbd1a2850a97afb2bef70a8bed1494dec9932efb5f64cafbdefb45bed1a2825fb2c9c52eef3553efcdb6f46fbc3fbde575a34afdfe72c2147bd45f21a5c25a499985ef47163235f3e59b91bb6c5fa246d687092c8072b9fa799c80969267bb57d93aac0f996022976fa5d1650856c2fd53770bd00e573f4f33901267bb57dea47a9953eea2c2792caf5bf772524972c50b5082a7fbb2c9c528329f3da6c04777fd1cd610d97ef87deb625877e5f4745a3c0f759ed3626beff35f7accdf33da6c51287717b97fde8b4cf9772e6bda26beffdeef59afb8abe4b01bfbacf9afbddef35f77c2b7fbff7b2be4d74b7da6c777cfef7da28a5dddfc516822d1bbfb37b246258759ae4a1282a6ba3844057aca5e5d766aaca0a95bfdffbed7370ff7929aebf0c6f64eb2509594d79aee1b2528f020fe35fe4dcf81f4c17b9be4a128e11535dc57fb9b6b83b0b9294e7bc8d163b832c361d76f1e8dd777537016ba96ba96be3ab520efbdd455f0571613e2ea2af85aeb59ff814cb992e8c955eccc4c9f14b43ab7dfbf31690818ffec989cc02a663dce0f0bc707ccc039fa79a627bdfb3db7639c1e178e0f998073f4f34c4f7dce0bf3d041ef9e18772bf64cafff72f8364aaa7acf463bf0bcfcbab43fc97dae)) (branch 28 0x241f3300e7e9e698f989eeca8e6e7f7b1950a15f1df5343c33640a7383aaf1c1f3029cfd3cd301313de8d8f17bbecbbbc7f639c1d578e0f0814e7e9e6980eef77fbfa17577f81546f2c4738b73689dc1d5e8f14e4a229dc6ff22b28f23b8f7ef77808a689021dc57de58229bef7a5af1feffdec1b3c7d1df7bd0d0b7fbdfbd851eefb3f7bed1452ed14ba0de8dd518961040a251c220fef50af46d21ddfec7f7d76548edd770232d47eabea96b59eca9df967bff8a0cd76db07fff773f4f3390114263fbe7b9abe4177fb9bd9c3812c1016fe29ee83fbff70979b77ff764eb602dc558a5a191a80462351fb6b402315a082a09ecbbe58a0297ca74797402640452baaaec246c9d503cb2c45fd90157a718d27d1df6972366392a973810578e041c6139fa79a30fbdfb3f639c082bc7020e309cfd3cd187df3ca8bce03d1b4ab90ddd6e31e8e97771911585ddc64c74edbaabcb8ca93ffbaa556828cb93e29f59dd18b11c41855a123324f37d82358bd6fb4685b8cd8a48b3d95ff7d53dc57efafaa7bbc7fbff771492e4288a7b961e3fde852714ee03a3db4ef286c9c1568aab43af3d753412da8529f148facef3e8a2dd5b5d9cab444bfd44992d01daee89f756969efa8af6d6ddf5174d55349d08cd9197198e7022ef1c08dc6b2a632a33232dcfd3cd19bdeb9283da5b7bea2be9b639c08bbc7023300553195196e7e9e68ccee276a3c8bfb23da5b37ff639c1b578e045636953005cfd3cd195dcbbbed2d9d8e706d5e381158da54c0173f4f346577cf1599ccdecafd323ddb34cbee62c7f7f65dc33cafe9dda69c9bff814333a115b2329ce0455e38117006329cfd3cd197deabcd6cf69c9bff43bd55bcacde5f6b34dee86b914ca7a7516cfbea33f36ccdcb0336c738311691aaafde3811df56665819aacdef1997e8a144db39fa799c808ceef50abb12877aabb1d89defd8ee8cf119283639c08dbc7023a335cfd3cd19ddd7f64788c9d8e70236f1c08e8cd73f4f346777cf8e34e4b4e4bba3553e3b4723648c4c9dea3ef92ff2268ce8cfeec918c281ac478f8ed1c3b47812519ee7e9e68ce8d2ef437385eefb2cb1ecf7b1d05fddcc9f239fbd9a765cd49ec6afe64e164b34b7d9097451452e8c08ef658cb50f89934c67203be7b9e3723c09273f4f339011a5ddeeff76af92fb412e8992f824bad8bfc351e965fb2c9c52a9d38a1bc536648c4b02291325535881df54e00a844b0229220f548961f03af28f12c6d1e258da04ebcf7909e22923e08e10992bfb23c4c9ce882eef89939d1147081902f3df2cc9665306414bc378c2ec0913bbe08e192eda5487114f7f12c08a7bbc7d94e8da6fc453de86e29e533844c9dae29873bcefa30ceb993c23a96eff259bfc7692b1d4ad488c32a9d9bff3273c55a520769526999322340aeacf690319023 (branch 29 0x237d854d553001dd8c8c966973f4f34d303bbd59083da40c645f4109cfd3cd34f713afca1ed20632046402139fa79a69ee5ddf6902084e7e9e69a7be78acce66f69022322fa54217d851f6213be0a94c795dec2f75651902321db1019ee7e9e682a01ef5642fca1eea2320111cfd3cd057737ba88c82a12b83cf77acba2662543f19196066067b9fa799c80807bd59d7ec59f190232002dcfd3cd203bafca1f190232002dcfd3cd203be7c7167c6406ab2106e57f1917da745b2b1d14f0ecb7d6b3d18ad8a0e5a3bee1558bb22b3d9582d5951a3465a2c51e01809465a2c5579f06d2b44d35c66c54180d93da6c23653244646e31a97f91ee2bed36194c9dc5a54f7c5217967b4d8efe2320ba6cfdecbeca6488c86953de86cc90a994fb4d8eef37fb84b4a98d47c27b4d8473268bdc2df69b0ca64b4a9ef65f64c9a54f729f65dda5488c8a6132aff0d4788a29fda591839eaaaac3fd18327547988901b05a5d4e296e634b19465a8dd6cc5915c4bae29df11968b146ea2c593ad923cb314ef88dd5e58aba921e089293262b340de93cb88a6c29b34ec4531a900ecee83ced3b114c6a771148ce50f69d88a7b893d75210f7569d88a7bd6529bde634ec453de80fef4806f69d88a6352fd3eef07f75e7ac105a258f69d88d4ee5560a7e5c5a40c531a97e9f741f1a9de90f69031a9dcbbbfdeaa042055fbab4b5229807bd406c59fdd0055fb2efa6a2c55db9a32a62e64c9715af249d697125a2c76f58a32dc1c9ac02a0c63a5303f193a3c9bd5bd9bfd1e04ee22c5e5877a99f470b1786b79c366a719aa66b299a8066afd9ac966b71356a8893f18b7650c7307b35a5affeb775eeef75d0f680ef72a02b6c74214d75b47375aed75ef73599b4d8d7ff7b293501b1b676cebffbf982344474cb1ffdc506178d9c4680320c2f179ddb1dd252c4179e7d4ea22b6ee629fd2063deb631f8defda50168cb7695e757c40c9819fb31ff85287b465bb4af3b68cab31695c257c42dae1ebb01763d465c6410449b1045bed2efb8aeff2ffb4b4a9c7b7f726fb8facd91cfdf3f6ed1e9264dcc239eeefacdb869ff0326e1eb0f2563af87d00e4df4166ac9b8a8b90e4cef2dda3549bb1a37ef9d9b966f2f51cae1f21fb0a88538fef3937d05c92acde08e8318fca6e3803ce600c0cddb559bac3a121d5ebcd7d459726f9050e1f2d42ff66b85e456e4dc52775d9a04aab4d89ba4ab1ecb937c867e3ca726e1f33c3d94e68f19937c6668cb65a428326e5a2ed6acdf7cfc5a86ed7acdaec750a9ee4b566df1ceb88efc5297ab54a726f8cc69418e7e2feb3613937c467e1d4f724ab374ce7dda61cee15a4cac5736548d271e4d3863dca4a46f5a4e2eda1bf769a9371b16fb4dea615cde335cd6953dc9eacdd5b3c47d32e4df418c7e830bc809f5736ad9a53937c6662 0x38c50a85d3f1b937d461e9d76c71b91b59bab70349b086088f07384e7877b5bebb7d76c7176a71cee15a508deed5141841a372df69b93951ad18e8a6df9fec937803d7774ed2b9bcd77ab6d286ecdab82e850c9b51a4e722b9b69f4d26f4d78e0dbd0924ac65737837518c0bd4eee80526f132fb7ce0d75632b9bc1ba4c87bead253bbef49b51ad1b4e702595cdb4f38936bb59dd2d0693620da6ae99b21edf6906f2b195cde0dd263671256c0b4a9dd280dc9bea302613beb379a327d56d714eb2b9b56e1561d4f7bd326d4c429adc27126d641a4d883698fa6fe80604da539aae6f03ef56d6b4ec8349b106d33b4dcd26d68dbc1ad26d4bf51bca301ce0d78349b106d08d3634d2d43eb5cd1b7f1e3de743cc7c779aa71406583face6b6aef76a6bcd7c35bed2efb8a7bb79cf6708e7ef76fb869fce30c0fd8ebe1fe96eef267e7f77f0fe4068dfbe7186336af50ea71f46b723b0474181fca6e3777d59a8492b2a870f96a1feebe20095b2e7e3ca73c3d94e6be32fc0141725fbe7e2d4372617692854f7265711df8a534538ceb73f17e139f8753dc8ea673eed38e770ad279615234813ead807692b4805dbe37eed3f1b96fb4dea73310e6b4a9ee50d5bdc47d3ce34ba0c3cf8146af1053937c628542e9e7dc3d3aedce377c558018ce709cf0ef6b86bb86bb738bb500e770ad2906f76a96302df69b90077e7fb303faeef777d5c459005c3c5d0a4519ce7234fa6d36a3896f42472bd77f7026f53bbf4e3617dbe702615ebbfb8cdbeace53bba3546cc6fb9c09969e75db2ee999af35f19a6aeb1119b6fb483e15ebbfb3471bd892b09b4a9dd3adb803d47e35e4faadfe29da56e2d710a7bde9526e38ae13ac9af35f11a6969c3d07c09b4a79f2fef56d9b4ec9af35f01a63e981a6c6806de0da521d47054d173926bcd7be68469b9a676b11a9b8036fe3c7be7ad3f37fc735832deed5f6cb479377dc9a3006df6906f2bd1b4a9eedfe29e7ac3a9ef7a5c275934604da53d2ac05588b4ec803a9bb783714bf739268c01d43e82608b7f1e3dc675b7dd1b5b7a436401b78371ce4803045bf8f1ef64dbf65bc1b4e72401b7f1e3ddac7e989badadf77dc24116fe3c7bd74739146de4b7f1e3df3d03cf235e4fbb33737d951e4ecf27c7bac16f177efd7501ce4d63e4feed77d94d18030407290b78b268ff72a3f347bbd360a376e329a3007be12c2433adf76d0e6f01cdf1bf2cb7bcef3d1d3fa696c97f26e04dbc1cee7248797f0264ddbf8f1ef84ecc6eded96f06fb9c92fedfc78f71cdfe9ba3d3738ff3efb2a620f74de2c82c7fbeebbffc50a7a4de7e29413473f5c04039f3b85dd0e49888c08c7b7f1e3deba2f36ef82a8bca01dd0ea77f23696c8cdb7811ae72460463c66dbf8f1ef9cb39951fa3c992dfc78f7be6d9f75cdad371cf735df659d))) (branch 33 (branch 31 0xc2421578bbf7eb163fdffbb3207fbdae68c0f16933dbeff2766933f1ef50f79be8e6892dfc78f7ce4d63e40bb7f7ce6d77e07b387297f71f407fe1ca26b9a303e6d43c1ef37f0f273593be12dd21e372370f2735f7c2584f6c7f0f2735f7ab1cadfc3c9cd7347bbd885b721f0f2735cd181fdec47e6b9b5ef84f09ef51df794961c99b6c055a556ec06db4a1a5e6c985199c6eda651e4da9b0dc6d346bdbd0bf70c1929ddd31be702670c19571aa7774d39c09c69e75db8ee9c8d21a635e36adf6902695b495b62d2a7b931c529e56d2ab694f7a9f709d60d31bf694a7d5b495b72d3b2348698d7d3674deb78132a361ce48d21a635f58dd36b4df8d9b7f1e3df1264efb357d3bafdfb92569c2952614adbf8f1ee547c96fe3c7bb06ccc4bffda70a54be4f8f7ce17ea63fe9ade849953bba6b7ce04e29ddd3ce7027da79d76fbba7e37adf6902795b6ad2a7b935c52a1ab794f7aa3709d6470ed2951ab6fda7669b9a706de04e28da73934d9d37b4e1c6e5bf8f1eed73c9c78b1c23df7a69f864b3f88ca65f55a690d393b770e16e84f3f53fc455b8fe50cd5b14adab7f646f4706de050b9c91b51b91bd1c1b7f1e3dee4d5e538fe4f364c1a767bf39ef87f1b78142e0ce727d5b956f55c1ef1b91bd1c1b7f1e3dc79399f81f05ecefd50dac42c0cec8e0dbc0a173918388e0dbf8f1ef728462a3b0198a4cfab8684a5029909516799ab8dddaffb6b12cf1c825f6fe59eebd6e5333f7ab839cf74a17db6d2fd545ac1c3baa74df7f27e6ad8a5a48e44726dfc78f7b930cad3b2de05438339c9f5723bc722dfc78f72eb0d6686a866b555b39d7ed1547fb686b4ec7062b99ee5d5e1a9bbba55357f76bfecad387938e415cce78a3b3ccf1bf972aa391deae46737b57c7270e999eeb952c96db5faabb69adf1c8e2d1543fb92c4d8636638284acd37dc1b6cd1b6b8d62d62dab835733bddfac9fc9f691964b7b7069ee32acfb95b6031356fc70429d389dd8cfbf069c3ef5c6e1308d3e397a717bddfbdf0ace967b131b81edef66af627bdc9c8d98e0c7209ebb91df4e45bf8f1efb8fda63663831c8e3f698d98e455b817fda6366391473e3919f87ceabdda7fc76a1b78663a21ab6414b170218bc00f28da58ffa93baff29736c5ff55d3ab8b4bbbbd52a3b2e14ada50d5d3654357ce75694621ac26ca86b1aa8940a280f2c96067e50b19c72a5bf9fb27759a8e7bbabe38ae7234f775a47063971c58e7dbed2055ab7055b88add3b4a9ee5255c5e2957d5cb53deacdc27591c38e2c74ed2959ab7155ba969d91c18e2e9cfb7815f1c551c473923831c38e2c74b4e5e9d38e7dbf8f1efbea851e51ffb6ecb78148e724712dfc78f7dbbec1c71eec74317ec1c16edff6d6278f759ec492dfc78f7c33738425bb9c9e158d59cfbc7149fe86a59cead2a5dd57 (branch 32 0x1c5b7da40af53dcb2e2959a9ef56ae13ac8eada52b556e5da7669d3b78156a3a4e7247174e7e9d58e5dbf8f1ef473ddd4b6fb48156a7b95fc52b253deacdc27591d3b4a566adc5b4ecd3a56f0295473dce4d397a74e38b6fe3c7bed27f1efba52e7a1aae5dd5ec1c6777923971cfb7f1e3dda93c3f5371be69f864b3f8b5cfc3944714397b8844b956c4c717bfb1254e192cf8e2f11957be86b29b4ba16684b517882f881c5b5a5db48ab783b23a71d6b7816ee724748698e9c75a3af6fe3c7bb19e3cb36d38e9c32e15e6cb7816ce72474c6917aa0563ad6fe3c7be721e59e7b1369d96f02d9ce48eb5bf8f1ef72d90d6f3b6598b8cfabae84b920f2eb99d95767bb5ffa68ed12cf75eac7d2ae8f6abad9cf74ba7c62bb60e862bc7eaf4546a58c42d2a78602fb1d8c80717f6e1ce28954bb71b70ee18355ddfabbe04dc77c91db8ee47763bd1df8dbb7f1e3dd8ff18a6f7d5ddbb2de05e39c91b71db8ee5bf8f1ef9b7865be4c2bf632e3432bb9b28e2f2d0d8571b2de05eb9c91db8ee4776dfc78f7ce5573f3afc65779f9a3056e8d668af2d24d18ee5bf8f1ef46af25bf8f1ef570cbabe9896fe3c7be7b9ad5e2da1ef14d1d6ffdcb6d3b1c18ae66f07bff7b9461a96ba179dc5abe96da4ae670c35f7c24e95ed5fdef9c0fafbfdb5b6cbee86028ce9a257324c31465f57e78a3b3ccd9381a971bf9fdd8e65b58ac5bc115782be50173d8eafef97d48d7098b57e17595ccf7cc15309a3dffef5d1ce7f1ddc3a65c41b694dd363b987939a3c599acfb6b0743bf26db9795c13150b6e1cd02ecf75669df4f971eeb05ae8d4d6a7bd01fc75c5adab576b3aedaff87b43c1c45abdeef1ef84a8f7ffbfe1d32e5ed90f65a2c196273ab45b5eef1dd30afa4f778b4586fd90c4d1ea3403cc4668c76a68bfcc5db25ed3bfdf6cd1b45e06af255daabcbdd8ff18aff726fec76a68ecee567efac4ee08e3c79296df7436265cc6dc9b294c76a68e15677b24fa3d47dc658ff7321b589c6cf671dadcdd3b1de8e7f760972e29628ebc76a68e9d7ef84c234f8969d9efb7a53e3c1df0acdd3373ecb1db0f6f7fef66a63bffdf0dc3eb77db5b70a2239f1da9a31e3223a2e15469d5d60b4f2f1e2c7fb6e15847689df3c329597795fb7bfc76bbdf2607518116b214e8e8dddd1dad3b5dcb2810a6a331972d70ac23b53443ef7ce433ac4f16def9caaf195fedb1cf0fbdf3f16f733cc185f72e5b5b70ac239f1da8f1f1eec67c76bbbd7e3b5dc5aa9175825cc08ed77cf299575b69319b097f1daef9f87c27b4d3e5f71ce1c2afceaffc2b08e9c76e25874cb886142473e3b51e3e2ed9be3b46dbf0ece5058c5e031be3caad5e186567eab5de1f6d9142ae98777ab3bebcf79f4f62fb13579589abca53bb62e9d17eac414bf5922a37a132a335cfdd6466c74e3cb694 0xb2ed3b23363d56f032a3b71e573923363b71d38f2e9eb8f55bf8f1ef723556b318aec5bdf0b7bec3edb6875a0c59625020625031281dd951d38f2dbed2065a8df56e9a9ee6671b99abbd77ace5a67ba5a08d234b84ebbe17ad0fabde48f571e31eeb4a59ca3395bd569d9f57abbe9edb7819ae0ca3d8e727d5d3abcb57aaaf855edef1d38f2e9ebd3dd1edb7f1e3deadf7dfba62be50ddb2b4e95bed34b70e0eeeb2a7b2edcf9c0b6d12a923d51d28f5dbf8f1ef817a8b199b7f1739340d73977592dfc78f76a4b9654616fdcaee8cb2b3dedb6925bf8f1ef46af25bf8f1ee5d5ef84b7f1e3ddaffb20f071feef6af65874cfb4e1e4f8b3196fa3b7adb12f2dcf9a3dde2b38f763fc62cc25bf8f1ee5e792dfc78f70b2e66de59c32cf423091ee8f7dbf8f1ef57973aedaffb26243c1c5e67b13dffbfe1d33ca1b9250fe23ece7d19403ce14447963d6447c78b1ff8ef8f21e70ac2fdbc7b859982a0aec65de41e70ac23d7c7be720bfd1bdd8f2f7c27f855ef73cb185611eac3a6797579557de57f574d6c5e997f96618929a3d474f6572c82fbb6589abd51e5e2eec5f18b291e243ca3c3af87556cbd62996fcde7e9b462cf1db405a29357c106f877ad06251ed6fab6b6c4d9e6198d159f6ac1c331a4d3da62acea6d3a084b0abe4fe690ab7e94d5f3d91ea8f7c7c23e71f2b78194e7247ae3df1f08f9c7ca3d56fe3c7bdcca55b2c799e2c146c7e758e7dc462d0b9a557af65951e62e3e77bf7679f6276a3b6a5171adad519625fc9608d7f857957aeadfd9f57c2ad6ef1f08d6b781aae0ce727d5ebae2ead6abebde3d73171ad1f5b7f1e3defb57ab1956336ffb6b13c7bbcdf60e096fe3c7bb58fb070c4342bd7fbe6a0c985623921f1efb47914b2c723adcc5f298cae534e46cb783edce48cac732809632a1b31cc1ba62edfc78f7bfefa5e46efb60cd391b2de04539c98e625a32adfc78f7b05eb915a72365bc096739235adfc78f71f4b76f258bfb3d47d59fecb4e407838ff77b1f6586693fd1bea6c3e269c8e2fa47b5ffe94ba5972d06a979d2d69cf83d3dafe2d5b23ed6f0359ce48fbc7dadfc78f7c3568b59f6daea2db13b551bf66dc3960d707bb1ff8f60f3b5bfbb3bbccfef4b2e90c998a15059e2b6b6055bfdde7fed6cdbdeacec70ca967b262735c0ff7feed5f6d0fa28c2bd67a6d3b91f6259ac94a8c3517fdb76b1f6ef84f1ca21e5193da2aa98fb777b0cf9fa78bbd5f6ceafbd617ba59811dbd0daf5bfed8ba8d969a3bf2b787cf6d5b5bb4adb6d5ec18a46ca8d18b43fecc50db339d5b4f6d78f36cd905f5a9b3532af66ed997d5bb7d26c737578cb151b12733a5b8d316d150dba6cffb7b18bc03bb7cb6938537a7a74f9da4d8f2e2ce964a4a4d1818367a8b0513603823f31ff247e23463f31ec8ff47fe6c805bf8f1ef724)) (branch 34 0x556d86dd7d1146787516816f7c2defad23cde4a18cb877ceb1c3e7d206cfb8ba516b68e37d8fd0c5b4443704a0b7da68b4668cd1a9e78cb879f40f0cc3101494149a4c7eeacb6836e6924abf0d0714d24957e079c61d2e45808ea923c9454ec8fc4d900b781b0e0ce727d5faabf75d902aec81d5f8ef1fa8fdcd9029b2071f8b7f1e3df7d6c2f3fd0db53852fb2de06db9c91fa8fddbf8f1efe86da941b2de06db8339c9f57eaafdf78fd47eedfc78f76bbf852f864ecaaffbe14bd5a382ac66158d5e515f1988a329cec32960c7810db466c82ade088e7247ea0ab7f1e3df7d89f47ff65bc0da73923f56fe3c7bd457e7378e0c1ce1ff2946c1949a7c47c76dab7e37c7955b6ef2e0d380b6b78f7428adadd5fbc78fb143504e756d9e01a0ced0ca76bc006c7923c71fae533640394d3c7b26c804703364021c2de0624701ce48fd63cf404a3818fd43663ce394792dfc78f7bff72810d893609b2de06d38339c9f5792afd778f247eadfc78f7ab66c6e620aef8d71e6d43428674b81cd900974d99d5d6f0381c19ce4fabf55d900ef1fa9b2016fe3c7b8fb6a3faec4d985c0363b7f7ce6fa6c46e703243714bda5a78c93640b1e74d5bf8f1ef731d912dfc78f7cf8ab5ed738989c328966160def979a2e3fb9cac90dcd258aec831735d9062e6c754e394aceec471d8a08b8eb639b9fedac4d1330f89a78e6c81d837363bb8e5881aac7e70be97de32aaff6df6486b89ceadce937439b4f5b4597248ec4d9068f5dbf8f1eff85624b7f1e3dc5cf1e5c38ec4ba12dfc78f7b9704b7f1e3df3ddf9ea3ecbcf5b6270e501cbcd1733f48312f8b769dc9b4a139dc18ab7737061b3b8a55bc1ef984d458cc79bc5784fef85b777a77a7b1bfd890d4ddeacec758ac7fb22adb4956e15677b9d019c3692addcdc2acef56fd5e674ba73e3f2f9dc7db2fa3abf0db65f27ba1b0a33a6c8301d48e8bf4d8551ad907e3c58ffc6d8f385604ef8b6196f930abd8ccc178b9c9e12e3ddc5ffa4cd906277c275d903c718bf0ac03ecd90aef5d906ceaff2c3e4d909c3a63fde4fd219f6ea4a1a6e73ab6e5355b71e6c2849b20dc7d9202b96a6a498aafc5ab3c7e67aeb8e26ffdb4a369b20d7f31c9279fedb66dc2ac9b20d9cf1dd2ab6eafce7558c09bf476f78b0bd0c6e1d5fe3cb1e25b651e58f13b5528d838b78a30af68cbf97a0369fcfe356fe9fcc788581e630aa59d29a7a71e21738f7b992ab6e3ebdf69cc4cc5c7963c4fef914656eafe55be48fe69e5989b7f1e3defaf3fe3ca4b7f1e3dfe3ca4b7f1e3ddaefc7948157fdd892dabd38563578a9ff2fbd187571db3ef2e3d3756e3cafe4e8aba98fdc68591a1449b207a796376dfc78f7bfff1e525bf8f1eec77ecf1b9cf74b4fce4d72c357787db7feb71e50f483c016fc794b9eefe71be3b735bc2cbcb9f4 (branch 35 0xb1abf91e58f166c837299b20fca126c834d907d3cba78b3641a1b33641e1b2dfc78f7abb59cdafdda4ca3c587c80f0311c782822e7a1b8fbdabf1e2670f21f78b198eaf8b9cbd9cab43ce339efc7bbdcf8f64727f4f17fbfca90b769c2b1651e5dc16006b7d5bef5b02adf08d9ebc40b5f5b7c64dbb565796059f6db2a8f8a3b22af044a251e58f146dee9803669ce706abcbb8bcdef8519b45f9786559d578ac4ee38322f1e280aef576b1d04c55e0ef72b956b07d76f76bbdc0cc6634844a3c51b68f2506ac2acefbee52f3fe251b78517dc2dfc28bef1e5b3feb71e5627beddf5bef1b657fedd893138517df0955ce15f5b6549b38a37a3c51b6c19a6cf7bfe16fc6df77906132bf1e82b93cb6fae4c4a36fbe13a5ef1b3984a9ea98fc151bba6cf70bb5c9d8fde9b3dec17be3a9df6f4f7f7dcff8fec7758334d9cf0b957269e997dfe54847594ab93128db086cd3b5deff85bf1b7df30f48dfe24c545bdf0985f8e6961328a5fa76bbd98752bb2b4ed77b11f5b8e9cd903d3b5dfd977a8761c576f6c6efa7876519ee7dfef70caae863edd9c4a3c5987e534fb77df7dff09dc9def57385fb953b829628e0c78a36f4fb77b943bf3defed5c1ab65d2998fcc4f7c38e3e90a377cadc71b4fb77b942cbbed2f5ca68fc777d3f134729095b8365fa7174f5f74a97d1dbec2db8db1e5118df8947963c51b71d5216fe145e9d1d3e7a79b4f071e37df8df8dbeff1bec4877bfc6fc78bbe158d5d5b9611bf1e28eadcb160cda17757bd3d66fb6c6fa231bf1e58db8ea9738734a8db410957463a3c7bdfffeff8f20f2c545bdeae458df8df8db60ff8f7db1c72e8467c6fc6d877be73c27ba547e3b257f6e55c6ff7abca55972c637e3cbdef94ae5a46ff7c279c8aaf04508cbf65db91bf12eefa4a295cb98f0c70eff496dff6d8df44637fbd5c8ce4f7ec256612b11f97d3640f68e39f15dbdbe5f71cf137f61f476f44637e251e2da28cd5e2e3deaf1e13dbf8dc2c2653edb1be88c6fc7949a0eef7fffb8bfef75118f293be3a177c79739bdfce413f8eaf3488c6fc4a3cb1e28eaf1efbef77bcdfe3ddec7fbd5f617fdeea231e58f171ef9ceae9d8fb9391bf1e28db8eaf7abadb7718e4f23721e37e3c5deff6b9471bf128f177ce6fa76c7e3b9305c73e16fa5f7dca88e244d1ca8e6e1171f9b5fd1dbf1b63ce3c43cefca2319d1bf128f2c78a3abc7d118ce8f2c78a3ab5716e52237d70a251d5f44633a3cb1d5e361f476fc78879df944633a37e3cb1e28eaf1abaf9cd98a2fcbe2f44633b3952ff476fdf944633ae21570b3904fa3b7efca2319d128f2c757d118ea8bfed7511ce78e25d9cdafe72dafe3abcd22319d1bf1e58f147578d5f9b1fe8ede88c6fc78a3abe88c756aef673ce6fbeb9d67de4308309df8d09adf06735f7428ae526cfab85de 0x384e702aaf035e391c971c28e539f8f1ef662d77e989bacc7ddd444725c709cfc78f7cf9b951f239f8f1ef9e3f3c8e4beecc513e82c938f7cf99b5df261a33ad5f9ae0d1c2228e215bf35f77b10b70475f8438727a7e6059ed0cd3d43dce04935c10e7e3c7be7095be473f1e3dfc8e4beeb1ad1f92e630a84cf1a94fcd1e8105eee2a490439f8f1eea9feec62c6bb4fdc06f41069af25a1d8c25a42718f159a3a25506fc96876308943fe4b43eda3fbd58e32870d90067cb3337becf78325a1d8c23c7fbe1c72cc2364879f0a5db25fb649b6afed482eff77e21c0f9d71b07f9ab1e3988ec73dbaf8526d5fa4905dfef637fbe467ba380defb3c364b4394bca31fa8517e3326d675f5e47e6aa5e3f18e473f1e3df3dad77c8157fdf5dabf2cdea452cec6ff77e204602e21763ae3cdf27877b94fc9f18fdc271c3ebec6fc9f06efa2fc1c8cea9c848dbdaa83f0e6ac95566879a4bff8530efb4db492618929ae00b9f8f1eeb6234972b8258f239f8f1effe19884271e3dfc371c26872ab0ded32f1ee815be6c859ae7ecc982a5ae6b73f1e3decdb7446866a85b4e7ecc935c0173f1e3df178c7f347e4b5e2f78d0a37c20d82a2b0366be24adfc2c0239f8f1ee5c5063b11f8d63f92d3083db435250a277a8283f0e6b85810511c96e7ef5077b1153f8735676097fc336a91d90b38f7befe26d148e7e3c7be5ea166b1ebb57ec8c97955c76c85859ff7feeb6235d72b92c7aa6f8239f8aaafc7baa5addf43cdad67e1eb5a65964239f8f1ee55be473f1e3df39d39da8fc3d6e4b1b38bd33ff8af8358d6cf657cda8f7823543f0f5b600673ac54972654a9d81bdd427fb38c3991ee3de47050430e33df1c72befb04c4da2c15decefb04effdf0e33a3edb23eeefb44f82b677befc15dffb8373e0ad9df232a5bfdc8c0f679acb3bee33bd77fb8577ef9dcd7deb0fbdde37e1cd43ace1d91c1517b25a1efbf89b4591c15dffbe1cd6abc138dc09188d1b85d99c3be70e8e8eb8637ef8f148e00e4b43df7e47dea02462ba37c2d74ed7d158241192d0f510c564b3ceff7d7b374df92d0f7dfeeb0df87ad6d91c1592d0f7df82bbe1eb7fb9bf0f5b92d0f86846539d0f7ebf0efc5e2c9b4776873df089f7ffb943253b3dd65580effbfee4beec037e1eb77e6032ff5c2ba6fdf9929af9e7b1f8951bf533ea789090e0ebe7e3ab9ca0507861de556464a60ae7708056f9f7ccf8a72b7cf7ba1783781f7be63bf8cc460b27b85c1e85a0a4a39fb320ef2b253055244c1c9ee7e3c7bafef4578e654217d304928e7e3c7b9577c8e7e3c7bb51f92c6c14cfee30657a359c7b8b4c2dac8a73b51f92e0a8533fba743d1c9125325a1c5a6f770c498431d1ebe9c34e1cf57cc908d5fac2aeff1eed47e4b4a51ea214cfeef99288d5faa69ced47e4b9a7a3d44299fdd982a)))) (branch 42 (branch 39 (branch 37 0xbfeef993d1b9230530431d4ebe9c3bb141bc77954c31d0dadfa37be6a143f8a54b81aca212024a4c1b9fb3249493e60e622301cfc78f7c6d10afb4729f609be37ec9ff7bb41a1e79b5efe818a5b5ef4a3fbe67ddabe8e4a64b4a7b6f7aca6757ae43303c639439f108848073f664929311180e7e3c7be10d365e13bd1f6dfa6c6f401b109b3be08e505d27a3bfd3fde95dfbfd75dc31bdb58a52f325a1eecaef5bca73e00f28c5dba8e60e397bff718369f3f1d5ce5051699b58a583d6b45a37f9b22b0b8f7a8f5bf6d416471ee222c8f6de3dd7ff9d29c7b9bf7e4584e3fdc20f6efefcfac707f17c63162033daff8e7ad13e588150af6b1588050b18ccf5a27d5fef98f692ff2143e9ae11448c52c96bce210c72e77deddffe287b95acf1df9e60e35093062f06e7e3c7bdfbb81724ad45dd68f258d96782cdbccbb5b16605f1ad5fc1ebbc979571b8d776239a32ab9e7b1ec7df3d03148320a30c9e15c34e2bfa88ddeb13d1d340140e180210c75e1e6b21c97df350bd0401ee2b843e538e4845dfccd67dea3d72ef23f0a33bdef593d1b6c01725f7c9f298534b7fbd6457501a17ccf47478b725f7a25ffef46f3fee4bee4607df3b821c97df0842bbf0477c0bf27fbd22a21f98179af8211f70af75fdca71b31a89dcddfc7e3ab9c8d220f40a1a2a83dc39a321380321270ec019a392d0fc6a3d6fd02080392d0f647b68d392d0fb47b6dffc313634ae57e38801e20f2be00e4b438577e00e4b43bba3beffb866a64b43dec8fcd1ec469107ef8f2c9100725a1f8a237c78d392d0f9e216b22fddc74a496acea739577e48c96d7be678d32462643e72c349b153e34883d071aea539d81e20fdf9c6da1f88577f1b687db77c41fbf3c73cf63e3184414bfc485347bda49e2429a3dffbd13e220b4b18b08fa3da4d13e22c6937dfc7174580383d5fdf20c2c95af9ec1307abfbaff397f7ae88abe7dfe4d8a5dc2d7cfee019e34d30988725f7bf7730924b4e1297cf1a502843bdd72b181fbf25eeee47f7ce1d1d7fa6118134708b9bbf4fc75739107c913478afd67e68f632440be34e762c6a3f02fb18179d5f9ee54fa3697578d39d8acde8e489a3c6eeb47c4218ece1f9f87a73edb2ef8e39e81e3f080894f213b60acf6583f1d18cddf51d421a4897feace629552244a349cfc78f7ba6efce0f7aa1239cfd991c9719ce7e3c7b8afdfe01091ce7ecc919ce7e3c7bbc5a28e7dc3b3b3725f7c2b374a4a3fddabee0f8cec963671b92fdeaceceaff8d2c3c9fa30d19dc6f51de1836f524f2911c971a4e7e3c7bbc71c08ac7aff780afd61bd186c9687be3db7bdc922e13bdfbb8b649527bf25a1e9c34e133cdfbf7bcc4c87ce176a649e19a410c198eeececdc97defbec1182772b7f7e58277f6907bbc707874696f86ccd67de8c7fb971c1ea4a824b93 (branch 38 0x4daf8d20dffa3fdf7d4e3fdf0d03c78fb26defa30159e19c3df0334176f678d2202314f3e06c852131b24725c6f399b9f8f1ef50602bfbd4f78690b31d1b1df0374132a7c69101e388d06adea73bc7c407bbddf7688f1a441e2032146cf15fff17e3b63cb533e98f243b8a637c77fd5edad32efd3dea1f364063a37d4f53ae39093f31d18ee7ecc931d18f1bd1bee7e3c7be7ad1b3da5977e9ef7fb7d43d34245e3ffa4b9fb324c7463c65b9f8f1ef5f9e195ad7f46f3f92dc947ab89673c63fd6615486639e8d0fefbff9fafcc73d1090ee7ecc8e4b98e7018c773f1e3dd8d40262d73f46c402329008d65cae58d37a3c96877bb669e199c147a3ef669ff733bfd9bd1b9c405f153469e4b43f1630883df5cea27c440f1f101da3be5e05eed87db78f78097b98f0bddf7c54b92ecc733ae3911f8b66f54880e4b43f1feffdff08b827cdb3d36837b6880f1b0ff7fc3afa011cc5cfe18335cd906f7cc9687e2f1feef77df1c97e5ddfc2f462b27880b80f7c0741782ea2e03dde584cbc877c0741cc1c9fdd4553f9b2090b6cdf39815f5642369c10d220f1181c5f8c48f154cfab391c852421c1d59e31868d1b4cb1035deaa83dea496781a8b91b9f8f1ee83d1b4cb239f8f1ee275f3f7c1364004ebf37b83f258d9c5ee954dc1ff845cf47c73d565d0db6cc2840dc046a2606a2dc05cfc78f7cceaf823cf755bbc5a3e43d1b9f304f4103707ea8473f1e3de8d8b3da5f01036fd32348f73f1e3dd07b4be0473f1e3dc4ebffaf6b5acf691e206dfa792f02ae0507b48fa371297cdf04d902b165ef8fdfa7ddf01e4b3f634830344606ce6006725f7bbcf63483034460536e2e4bef035f04d905a8f5cae581f036f9de3e98377ae0f085a415977f6fc88c00cd23fbe024b9c9b2582bed20c0dc1f94f7c2178d2dc33d8f2cfeff808572f159ec846077bb9fbae6c58b3d977bbffbacb90fdca730e17e6f7fc0dce069107880881b304663163e09d7ff9eb8170e61967acb91434883c40d982f1a7012c850e7e34883ec3f81b05034880cc1670f8d3f81bd84c13f08b8dba99f43415006424c454f8d30344db2c50cdb3e78d30344db5364b5e303f25b5c6913af9b388b1a82275faa7e06f7c042bf2954f8d3de6d8bdcd4e517e1381c17e244756a62f4d18d998243ccd27efc180c60465ececdc97dfd518180c60777cf5460630232efd3ee21107861312b95c834acd7f7e9f72fa4be32efd3ef1961560d4fdf83018c08cbee83fbd20f9f197df31b04e0d67967c60465f7cc7dda20dabbbb7e0c06303011abbbe5de518180a27b884308e0d1b09f181196e4beff181dc308e32e5725705fdc2e089f181dd07f77e31638b533eb6b21e08819317054190e06fc3019b68cb13533d7e180cdb1b6d7f0c0632df5dfc0b873ff7e2244d3cc2444bc9879b5544229 0xda3f76bbffb8be5e296ef1594a7c2a777de70b9579eb454b63699b2a55f622abc5325554a8d5b8b9579f445563f2bc65bbc1d987ceeae2ba67c8204116fb4db40d752942e9dcdc3d3f5714fbd53294a153ddf219dbf6e770ad7e8deedff98bb7da6efba673ec9847dc277b92d5c6ac70f1747eb9c8d3e9a636df6d03f55e13309d25b4a7774ca98973b94b5f23683487121f5878d9b7da6dabb7aa17685d713d57bd6a0898f70b94b2060819a4da6b40bb4db5b26104c26b17ac6ea1edfd5d5c7bcfbbd7f1dee6a820fc6f590d9aadef5aa85b1b37cecb79d939d6251948d9a1e9d7cd4db70cb286822065bed36d5def511d57bf2e17296411032626d36d6c82205eb0f6feaeae3ddf687373fdb37cfbcebfbfec1a06b7da6da4f629ef7ddc2e52c987b4db5b205e832dfd5d5c7be555ae7dffeae2f4d3fabf3e396fbff9f6ae3dedfbaeb7db2daa5a39d96e567178aa5aaaa9eef57571ef896aa33373edaf7b6f571eed6afca87beabfdf68fbffa316db4eceaeaefbefce0b57d2db495ccf57774fdd5fddaffa3b6a9ada987eae37f28e7db5df098b57dfef4af6d7577ca2ae1f39fcc5f57a36ccae4f0f27d5c599eefa04745df3df738fa2db94b46f0ea2b34196d71eff642cbcf60bc3d99eae3df297750bcebb6bfe8efb95c9f571df7ef05abf2a2438f7ca27b57e7c73fec87b395c9e7e4f8f7df7f7f3b285ff68ffbed9948cc28c81730e14b7b7297f85f7d5dee4b6f5328f0ad261f8f7c2b374a6f3f2969856912cad43bb157e1cb3abbe5503cc3775716afb66f9e05cc3cc7f57116b268d2a309f537e80cf2f75c7e52bf0abf3abfe251b7d5ed9be7ce84817d5c7befb35ce3e95965a88a3eddce330ad1fce333b773ef3d6ab4dda6f29f1be8bbe741b83de3bb5065266d2de58e4d8e4f78a1a982804501951228bf7caa3722afde5a8dc26ce3b35d0e6d9fb6bd51c7016470238769b6b640b8df8e15bfabab8f7c66b26a99f7d3fafff7a8ddd27e5bcefaa0fceca591bf69b6b6466c702dfd5d5c7bd1cf7e11b8cd8b1df53ee37e04565a6dad919a37c6fdfaedfd5d5c7bb311b9e82de2df25b9c71effd5c7bf8dfc7b8ded73f0e517d8cdeae3879ffeafcf8e5bff8f7b7ee91af9416d9303789f96a65a435a6953796d12a8b6e57b1783d5c7be52fdbe78ca81b4e3810d38571b2dfd5d5c7be72195067b27cb4f571ef9570fa8bfd97571bf9728fbff56e7fb2cae4ed38793e3eb6fb8bca3ab859ceefb40f678e565ffdef544f7768e38569a66dffcecafa35b1dbab8f76afa0d1c2888cd8e175716ffe830ac3be5137cfc2b08e177ce594afc2affc2b08e0755ca0fc284ce848cde3defb9c7da3ec62ff38cd47dbb9c6668237d8c7428ae525e54ba73de74cd20ab530ed4fbf37e8085e55037bc68bb81e3457ca2dfe22ae2da6da67d382d730)) (branch 40 0xa7be9ea1146729c038a58026ae2ec8e3c7223836feaeae3dee50aad4a8354debb6b2bd7a7a9d602fe8b4540d3f1c5da71c764ac8e2e38b0f169b6b67d5c7731bde38f6328d6c76b7f57571ef510fbd99fafaddbd1efcee01469bf60671ab8f7ca5de5c3556f998bf27396e7fb2cfc9fadbee27bb7f7b946b63b0bf7fdeb76dee4e546eb65f81b30e5acf8519d5deef947620658569c7bf17f93efb6652133a13aae52a3c6ca0729599d59dff2957df7d4cb9c7dc71d9238a768fe71998ca3ec604d1fce333196051f46d97aa8fa4192db719f9447ac56fcefe9f2c7d53515bcd9e6292e9fa7dfca919498aa60d949bae2ac8a88a4e1c03ab720fab93d5c7bdca9de2aab5bcaf3d6d1b662668eaa8cb79a4e7ca5fcab14673c30d5caa321b6472adfd5d5c7befaaa728f2cec63ed3e91987ffef67ab8f7a39fd5c7be55d852786ad73d44dd4d1563eb68f7e6ae53797cb3d4749eab4ee6f7eaef94b3c99d56c7fb79b4956f577cd908949aa674f2e7b79ef957357fe9ada8e675716ffe4b6bbd8cfef855ff87ccb6babbd5ccceaff933d5772fa3ab959484c284eae2302b7ef2afd56fe9e80e576cd514e1bf2bc76437bd0d68dc1f1c78e43b56154adedf58ef8a3297b87b8b03292954dac56e1b63902c7d5cfaba1c78f7ba6b47e82ddbedacaf2f2b7b55abdf5ca6c47bf2fae16a9b37cf45411c8682aa6c0aa6692c5c3b621fe5e71b5c52ca339e186b8abbeaae577eae3df7d55394763f316554d9c9aefc723ab8bdb3fc21c6ae453fedfdd2c565ba5928dfcb3cb316cdf3e3a3ca63a5ca63a7b0f571ef47fd958c6e65f7ab8f7ce6fb4f7ee58c741b997def476e59319df8dfe7e8de1db98f58e83ed3e97ded5f0f2ec223879ca447571ca57dcb364ce1e78f7b1fec8ab72961c7be51d533e9c70c9ee7aaaf1d0ff46d994abab951c8ca42674271ef7dce3ebd4202b8630f38d15c5343ebdbb9c66028ee5523df9dfd142ae12231c28e4473421b8e62d17df6756146611a3abbddf688c70a39b467669cb60c6fcff1ef7dca32bee55b62231cde3df0960758ca7f73ed91cd6e67577a3ff1cdeaee16ff7c27623f1b38f7ca27577f8d9ef8715b25ef8dfef87178e6fc737a87932fbf0b0ca5aa238e8729c7ba1ac3fd118e6f1ee2ee3a529972caff2688c7378f7bfc9dcb48e6e5789de39afa5d2b5ff44659e50c1dffbb19f2cfbd927f7c35eae295b7a2a8223851c88e6c70fab8df728ee5bc11c7b95ff1c8e3df0952df8e477795ff70bfd154111c88e6f7ca2c259cbfbd5c378fa2a8e6c70fabbe73c27946f7f28b097c70a39bd5de38561f455044723ab8f7ae3ecefc11c7be12c27947f1c0e2fb4fa5f7fc0b9671d5eaba1a2a45e268223851c8eae3def3d637b01e2ece245177ff0eb3455fb658f4145b1e83703620c3acaa9d03c730ec943f716 (branch 41 0x32cc63357f456cdff687fad8810d1a17fbff8759df9682816c78b03ffbeffe1d66c605ed9bfe81e2ff2881e8bbff45dff0a697d176f66afb037ab5a2bf971945dff6bf8ec6d58eaed51c798ae358b5ce9d0d1356a77ca6fdec55b50dffa27bb245c2a673f57571efb5f761b0aa1c22b71ef87197afb0e3992b6a1c22b77ba2a0c22b77e384565eb3541a627b2df9ee153fdf9e3df8ed49f8456ef845641456f4d932c703451804be78562da94a1bff9deb852964304cfea71eebd0e6b8f7e5f60d43c7be53d1addf50aa1e8143bff641859ffcbefefbd33d4a6a9b09e6b0e8b55f3d92872911d5aaf7a329b1d4f5ca57be5c432961d5df08adbbcd27b246a1a69aabff3559788bef9a02befa858266127166ab8f72b7d43c7be12f41df89318b8e6143f12371fbfa9aaef9410aefcd577e3bbd537a00e8766aa6beabefe59e8b355dcadfeffdebaf475d61be6abaafbfddbd64692c5f0898b7412ae9bfaafbfdee3dd5dcd4e1a739bf7e66abab5d9ade9dcd822b53bb75d67b70fcbc0ea30ce16e78dc8c74be5263ab8f7c6c15f7f7f58eb68bb1cfd5d5c7be3cf37baa68ee3ee1cbccbbabbe52cf0ace947fbdde8e5411d5c7bee3e81186eae35c26755aece594e5357fab8b7dc75e105ec7fab71f766762290e39cd6371ed378f0ed93d7ab8f7ce15eb28395ca371b8fb4de5f3bca6a3cd37a00dd4b2edc1613be54a65fbb8e9c92e794ca70b1437a60f476fd7b70d818337332f117d5deb9aeda59efca6c2230ddfd1a041fdd8a1961d07d823e7f776a39e3843ebb7347d9605a972860ee94c33f9c6d0998744cf3bdc3b309d5c6b9afde0f642677fe26ea73acf7e53611c313755395e3684ce613ab8fefeb7e78df7c6d63ada2f7ce616b3fb08da609dd7f956e72ae11e2ceb3d977a72afddc74e4903bf7e8a30d19aad767f73b7206984ea5fff56520eef4133fc7036b89bab8ba1354ea723893ccd67b70cb33c751b725ffeae3df55a2dfb7f571eed1523eec361d4230e72f32eeaef4a3fdfe389d5c7bfbb33b0fd5c7d95e3e0648fd8f6c69bc52bfbb722ca34df2ffe387a2b1d2ef97d7ae71a338fbd5c7b83b3d851e59fbe34dffa276f994c1bf4b2f117d5df3124e951ef8d2f8e5e776e70a9187cfab8a549edc0da135a0819d5c6fbfc7bd431e3edc40cef62bb0ccf283a3aef77dcf1c3eafcf5543c6d0de26626beae393255711e3e37f577135eab5fbbc592abf9ad69b81a73a2effb9ec345db4ebae9de58e0def67de542ace3d9417b1eca16d6b83d5c7bff571eed150beec361c61c8c397e43b3bd28ff7f8e0f57718143f7951efaa48a3187aca8dafb5c4b5c358e571ef957543355aed5ffca44755f68d00ecfbca8f7d524500d36b896b879788befa34b7fbf1f1b595e44706067577a2b243ec0bf7598d9e66a9cb4d069cadc7de8eee6 0x6a937bf29b0a36bfbeaa9c34e52078b2a2929de197099acf65bf3d5dffba0dc14eedcc4fab99ef456053bf33369b871758df9d5059ecb7f5bffd5aad1a72bbaa177e8dadfd7d395def29fc0b15555f682856f4c55d6b335fb9e7766765c5551bb99d158a1bd0eade9bab3d3d47e2ac50bf15fa2acab82a6ba75431c8ad4f1346d2c27a31a44d623690b5d9eb9e1625537577bb5c46d77befefe86911b4cfd5c7be51e60ac63c7c4d6de977fef62cf11b5deef211b5dff88149fb069caf3046d6cef957715c9330ba0b70053fb4de09adf75f577cccb8d5c4ca0deaa150f1b43789988daeab9583684cfaac3e3686f133eaeed7446d78daeed9e3684cfb89f237a2f450543c6f11b5fdf29e9aa54331ba0de6ad88d9b17d6e178d9a6c05faa94c078b6515f75aabea7deacde2d9628b094e18497e434ead639b5a9e6aa368024605bfbb1cdb148df9c8d31c176ae2b9af9e16277ab8372e5d8e6d8ac7fa82c0d38edd0b6dc44761f5b5ddf0474573978981ea2e3a01cce2b2fd2a3c8ee3a372b72860efc460581bd92b6d0da8e088e0acbef8da8e0b04ef8e09d75561f8e088e0f7ae7faab96236a3822383d5dd7a5cafcd4e53fcb80d69d754d3af1c36e202a955b56f658e9ed2d39e6b6c004d3aa38e556a673151b51c18ebf8da1be36bbd1580d8c993632dbc4de7eb6944ae8ac757196ca75555a99cd71c1543d5ccc6d71f5733aa128a14ef2c72e6735e12c01ad3bb53173312e11c1a2b2c0c78bac0ead4674707c6d3ac6ccce5e5308ea3ebaab9ba8c335c7077f4cd49bbf1a748c75ab53cd046c46d4742f3ab45c3acb0103f21b11b251a5c4bd35406b7bf215e94f8e9e32fc6dd1503f215e8cf540f1b7d3bd92ceb53cc246d47226aaf30d9a0b73b35a066b54cd3b0cd46adb4af754435078efb9dbe8a52a9d54ac7c9e398c78d357098878e53c47fd1612f3114332cc19dfecfbcfc43e2a9d44620750eaad1ce237033f73aad316a03653494a6488e5694cb2b4a67f6fddeeff26567553aa95ecb2b49eeffaa1648a8cbb6170ea681d1b0236040eb7db56a1dd57039f439cee53880d03a36046c081d1cbb7da6dab517a9870b94b207081d1b169b6b91d5c7bca85fbdcf8ed31641540f2ac15431780c6c3869a3631b1c85bedab50eeb073b94e20346c63638c8e85bed36d5a8bd4c385ca591b169b6b91d5c7be5570d47931fe8edab6adec82ce47571ef9eedcdfb7b21bfb8de32b0ffb211da8b7d159533758ebcceede47571ef56c6736bbf645a8ea623fdf110ea378facfff0e5187358e87571f8e877f8e877c41bd8fe1e81557eaffc321172d2df1b11d0e3df172c43a275cb65bb4b570b39ff5bb886736e23cf70da5b77c388cd6f04b9da6307e139c78a1c984de0f23ab8f7cb5b277984fb26925cda462babc1c29fc769b2b2d36d723ab8))) (branch 45 (branch 43 0xf7dd2ebfed2cb0a7fab8f76bbfd58894c1f5dffe5790cf69c29fbef55fdca0bf979f72f5b1b6d3405ffc2cae47571efb9972fb3e396fbffdeded15fbe106cc28ceaeedffcb8e15a71ef89b5de3b8ddaf6967ce84eade303fed39d59d5df2a336967e7c93bf7bee11f7182c9de206361a3f47cb4276e51fabb8eebcf476d6d0de8e46e343156c1710cb7e6af0db4c7ae5bd0de8a0298b9474393ca4fe0440f3f7a2aa25066caac0a8751b84d4a72a1f2a11c8eae3df1ea64b77d9e9ada654d85365bc8eae3df0ebfb7fcb972ada645cf1ef875fce1aae3ef1e617fb2b69931e5ce52e68751f23ab8f7de30f3edabcb132b0cc7922e791d5c7bd0cfa53870cb7f23ab8f7c3755e3cf1876f68b0dfda18a32a7a99edac28ce47743627f971b6b0ad391c7bc3950cb4b1bfdcc5658569c7be4caccbcfb6b91df28b0952cf656d77fef88bb8b57c3ce23236769f6d723a98ffb305b5dec9a7b76daef8d2865f6ffecfdf28b295f578f3abdbc77268fe11bafb8470a3e5b7dc2c9a3e5b7bcbe8eda29553e2316c7707955a4a97b3da8d72ea64d9bf436da5b698afbee213f949fb6ac0ca4c543b4118ee0c1fd5c7be392c943e87d1db4cfaad2284d3657b5c8eae3df28deffe23cc6da13df28256fdb5df18f3d95771f7b450efb3b3efd188465a791d5df2967980d77f10b4eaef4b3fbe55c3fe0f8795bb6b91d5c58ffc79079b6babbc39290caf73dbc971ef8857d58f9d5ef73d9723ab11767bb71f5b6ca8465213ab8b7ff2e394acca2c7335dae033aac195eb769b501b2b4a6f0aca42a2422a4464cf23abbdde0b6fa11690db8329a28908a911933c8eae3dd0fa1f4484464cf1ee3287fc794b289f4e549785fe88c99e3deac76efadda515499e47577f933d5dea11874f7d43ed3e9a5fecf6a115223c8effc8efe8abbe557ab8a7a3d1db4ffa1c653c69aac7c43c5152231dc933c8eae3721d1547724cf23bb77c38c4325118ee499eaeff1dcefe5ca38ee499ef563d651f50fb4fbdeffa2a4463c5c8ea6f9e88c78be3c5fe8a911c4573d5f990fe8edac081e726479445178b91dc933d5c6e54a2f173ab8f761fa13bf288a2f1723b9d5df74acff445178b9d5df1059cb6ffa228bc773bd5ccce5e8bf7f45e2e77a84597f2679a45e4cf7a1f74e45e4cf78ee3ea1f7f7bcab069c9562661d78c7851abb875c959b7dd86cfd15bd0563d5fedd076f437a028ef3de86bf5947a6514aca018f6becec7fb1f4036d2ecceaa1dc0ec367e3078f7ad8a8fbc93103842256f4e46c6a87bb81bd18d38741eae3fdffbff50f2047ff1dea623a10ae3c65603e9bab8f7a8f19610543dbf6cee953be8fcec5e39c2c3f9dd2a7ef57435fbd47ae3f3f66a7de9c8e9ca8570e5dd0cb99ef7ba3a929760aef165cfd96697f24878744fded88eb432c68acf18566e1cfd92aa (branch 44 0xb0dad8592fff571efa2f5f761b0ea150f23be52ce947fbfa95c8eaee040fb2bc164350a1fefc8ef986243f67d90d42878f70b7fbb77cb2723be51d70d874ffefc4decb0e7e3699efd0592fff23a90fd9f65c8ef0e126efe1cfcb27577a9cbd42cd70d560eba856c4b5c2823b5ba3a0decba9bbfdd0476e15ef4b853f8e8dee147761d1ccb0a8658dcba823bd2c68f773a08efc24cc2e38c3e351df8e2d0aa082269634543bd3d1e05096131fd961edf7e7ffbde75f1cc15555953b3ed773e8b4a2f6c54646434debf64988d55042a358def54772543a6c2e7242653ea1bdbc1959d8daa65574a90ef571aafadfb2caeccb2287ab8c3875fda3f2bb3bffc70ebebfb23dd962c465767d5ead7fa9ce40c5e65570d681f56b0a916cbc4556a10fd9ff1b5408a9ef0e13c9e4ddf2c8a92c8cfd5df36f0b35c36410bddfea7e6181bd9656763488bfc56fd96576622ff1da3dd8ee588e2bd2e57f88dafd87f2b3b117feb85d235f7a6a4cca862f8922f4513f706fd0350369446cc4771d5d5df1ac5a46ab8b613d9c6d288a3fdf101d2355c442bb88bd1318ba0dee82a1e34a88117c40aea3179955a07d5a64cd5638a4c3e34a88117c40aeaef4b7c45fef50a5faa198dc719a8f7bcb25254317e4800a2f7e19436a054dbf21f5f7ef955c35bb2a19502a6ddf5cfef42cf86054dbf577ad61520dabbda50da9b7eaeeba17a2f690f8650da815c8ef883ca3eaca5203f550f8650d237cdbb27da2f36fc359165c5c0f75b543f3640672c699b765efcd3ae40c2348df36fc73dd5c36bf75d1afc779edac50b950d00c9b5b550a9cb86c3b789a46aca80deedc08950e87c5f985921fa7353d1f0c0a9b7eaaccae85fbd1f0c0aeac41e73caa982afe11be054dbd4298b3e1815f36f59935deb08df02baaab8ba2859f02a6deb43a9c1bee236164c50dada66da2b14054e8ac9933bf27c38cb6b3951c44500563f276766ffa2b26286286fac50c9b5b4a8b3d6c5959eb637a858c795a0e9064f98d83ef2328b92bac5228aa0a83d28d2e5726719de686b6b572c64979ee669cc70b35059a5c66b0cae35644925455777fbee843dbba3b7e52073740ebeab5bbfe8d51e178e54233fc96e498b8bc8b7ca53e753de531a676213389e994451522422dd6ed3b1bee17d9eac77e0b5a8b77a4aa870e0fd48f293288d32a854aa1dd2ee20251d85aaa214a50ae9ebb61763868cd8d889e22788d8119b6fb4db56a3b7edf91d5c7bc44a8671c43be3b46dbd4fb8943b8ca63deddbca937e77f556c6388e5c66b943466c7131c4e3319bc65bed36d5a8edfb7e47571ef88ae5573d4651bf72911dbed42ad4acaae2b661ccadab796192ff91d5c7bb7db95f6d5bd97f6fc8eae3dd98b08fb26394e3ddaf6fea1f59c7d8e53b7eabfdb0d08ccf70fad37f1160fa9bc7fbf6fba5b7d 0xcba195d853f6ecaaedda8cdf390d9bf5195d40e976f6fd5c7bd59b9cc7d79be505beae2c47cb8f7cdcb372c417f57b25548e23ebdffcdf28caca30e5187398eb7571a3bf1d6efb6372fbbe6fd05cbfcae823adddbefe170c75bb851f8eb77abbf883ca3fc3d02aafd5f8724b7c66f6fc7bdbddd1b72daf2c0dfa11e5305b14394d56cb4d5e041adedddc36945b8b394bdcebddae542017c9d085a53bc1e47571ef8d064bed3eee3a483f6945be14df6fc8eae3df39ef181b8e7b67283b91fd6f697ddf6fdcafb4a2df0a6f8f7b985d5c7bb5dfea1f61ffda70a6fb7eadf589b8697fd1dfedfbd5e4c21b3f731294d1e3ed28b7e47571ef9bd6ded162bf4ce55339482daedf91ddbfdcc6656d76fc7be6e7fdbe6eb3cc76c34b3d95b5df37bb117716addfd9ba21b337f3d16fc8eab98f9bac1b3bd0ffda3abb964c77a814e51652beaf2e757f6f7abeff55b21cee510366e9bca4df577bcb2b4f0e36c51c171477e77fbd21888e72fb9757a1b2d36a337f2c3b85eff57a9b1838eab6859c42f7297b857b9d7b8d3822a4e1840ea6a6526f15dbf571ef8d164bea1f77a0fb269ab68366eb8edf91d5c7be73cd3632d4559afbc6617fb2cb50a36d66e367571ef88a8ea967db59b8d9d5c7be1bb3dd85265e7e6e367571ef95767ba7a8bb5cfcdf28b51d4dc9ecbbe6f4bae812ea59bf41dda38cfd3621194861dcba9b7108cedf91d5df3759e52cc5cfc42d3b7e47577c41651612fe4776afe6e885bd6f6fb4dbbe21839bf9f4d4cd8d3bdb5dbf23ab8b1ff9bac3b7eaef9ca56088657b988a1197ed6ca0556ff76e66eb0658860e160efcefd19be942c73758535b5dbf238f7a04c77e812e7284a34fcdd0b6d777ddf1059b9d034f656d71cdd5f8857e157dc91d23b7eaef5b56757fd3520cb91d576366e84a429b558509d5c4604dfbd0a233765170a47942d69bd9d94cb4d2c71851dfd6ff71da4b26051df9dfd623366c5cefd188cd9b54422dd121df902fcac3db17340a0377c426c6ef69b6bb7e3df1264a1cd7dd09eab1f55a4224637b75e47571ee5fdc9ecdf93448c39af23ab8f7c78a53328f19e6d147fdca6c3e651e4d12284f23be1085b72ff0c4a5a78f7cc14f66223f388ff97fd1e4f37f2391d5567e5042dfb6bbe70e2182ddf7a116e8905c86caf7b91d5c7be73637d1a2dfab8f79567b7a2dfab8f7c41d526bfe8b72e5885bebe47505b74d45bdb5deaef3ef1f47beb76fb4a3df96db50891dbf571cdd5f94af1731a3eae20b28b09672f448eadc7ff29094c8b7ca427238b7fb9222c72959c8ef9cab82c4166eabc656c3567e755f7e40115eb76d536521636db1a77a6df9b51a31b68916ee88c6df23abbe601937da1fed91b7df373c6edafdf0ff44636f91c7b85b8efca6628db946fbbe4a58cdcfbb285ad11931c843ce7d118dbe47)) (branch 47 (branch 46 0x1ee5ffe239344636f91c7be6e78860ef391f44844636fab8f7cdcc2fc798b28b373c0f2aa8e2f58ca0f8b2518e6f6ef1b7d5deb319b1631f69f4d2ff5bc43caddd11e477f447abbff7c35eae29a7e1c6532bf1db73756b745ba2422a4463bddbf23ab8df687fa2de3bdd5dc2dc4a5333ca665450e51e20f30b6333760a1cd7d12115477b91d5de566e776722a8ef757745bef351f0e116e8a9118ef76fc8e3df39b1be8d15477bb7efb6382f0e767b7a2aedfbe187f8ef438e39e6e7baa5f820b1059b9e60527566e72f8ef777d39882dbfe8aa3bddbf7a8be720abfef54b2b4ba0fa231deedfabbe73f8ef77aaf2245594fa87da7d2fbfd1522334f23a9f9a17d3558fafaac69f688b745488a2f19bdbf571f45ba228bc66f571ee8735f45ba2a446337ab8cacdcf6fe5a8b1059b9e72feaf45ba23d5c5bbe88a2f19bdbf577ce7baa5f8d12ca2ce4fb5b7fd1145e337b7ef882a8be720abf45e337be7a118fb5e8bf6fdea95761f50fb4fbfbde668de348d460b0c0cc7ae325561bda4769de8a58a66fda9a8adfb50a1fec61fbf46fcefff6fc8e39bbdf314f7c3b0bb1166dd86cdbb3d9befbfdeb6eaa6a0d73ad8bc86118e27128440c8f1bb271c49f546f1bb8daeae2c3fdee95de83fdea0ff57f8d3c7792a8c782105f23a1fbbc78e9eab3fbef91d46aff576fbad40f91da9539bf31a3b7571de6e3f98d51775ea83f98d5177a88feaf1a54efb6fb7e3dd4f5b6bdbcf8e3e477252f6ffab8f7f57ba069c6f1ddee47762252f6d75e3691aacdd079ceeddcf9261c914ff801a17796fb7e3df2c874771fbbad1d6aef2a19f5631929d54fcdd466ada9bb869af0db1bba85f5adc7bb0e378deefa8791df11445ff91d5df45abfd5c837cdf0e76350369cc6f530fcdc6a3bcacdcee26350369cc6f7a0fcddcc6f577ce797d0b35b0350a15b11a180989e52fbb30807c8e7d779e666f18766a85bbfddf23c4d68fea7c8f1cad295ef97dd7a5c8f101bb271e4aef2a19f1998ae6842a1cdeb3373eeccc796bbca872fc2994f931d5de5433ccd15303144399c46e507778f1e7aeeddfdfefdf3db5d0d39d9a4dbbce8ef57788950cfa5e1226424e8072cfdc110350e6fb3a9f71bd5dd7dd7c1ae7c6a1cdf7e8eaefadd67efe9f71bdd7dd7a6eacf1a87dc6f5775e6e9cdffabbd4e51e68d8cd55da9371b434896fab77ad1b7112a19e5b121020aa7e226ea36c6a331981a887d4fef5516cf9bb9bbea8f23baf9e6f0b8ea238c25bc5185c5dd95eb917dcc01e6fa7fb0aa7e21443eb4b8f7c74a81e72309e2396d1c7378de2301637c40ddc6d396df71b7df1bbb96fbe6fa5b77c6ee369cb6fb8def538d7859cad2eb0b54ea26084b6215e12ee8af4bf353954e6ecd3b1bbdf8caaef112a191242c909d7e61c4f865440da1a54de68adfca1a54de68fb67c44d 0x1e225b4024a09a2beebb057ae37982fa8875be91afdd9ac36ef2a6c57788950cfa112dc4f1240e0adb8b432a6f147b7eaef88ae5573d721314d89f8af9b13f15adf9767c3378a3dbd5194a4cea46545767129d844a5d18765c46b99bea996ad416e86aa37553e6ecb557d559556853e1c67118ce4fc6733542e7765a69aef112a7d4ac5e91248b853a0732557d55a337c66b9bf277e4465c4e9e86eee882330b19a88fcf6a7e7c3bf3b84fcf34fcbec23f29b08fca8031dbd73df20bf2a008ef994ecb2b04ecf60dd8c6b06ec6fd837626b06a88633dd19de4db1b76def768149ac08f5f48edef34f51e4e8a288a2a451d619f831a8ed8c8a46a6ea17fef385ef91bdf371cf231cd79d5f61786edf91d5c7bc44a9e9e61fdd490a71dd3b7e703eabc6d36020a1cb53a7219d3dbf23ab8f7c4573d77527eec6476f55e832d38b59f91e716d228fab8f7a1b7685b48a3edf91d5c7be72cf70fea6fe3ead7eae391966e5fd5fc599affe1053a30866e07edfdbf1ef9186b0d9cfd97571eff91c827238f7e40fc9ffc8f28caca2d8d147dbf57143dcdfc8fa0cae83b7eaef812791ca66f3777ed8d147dbf7db1f451f6fdea232a4ae86ff6fdeb2b94784ffabf0e496fedf8f7cbad80bdc0f658d51477f1b66a3b6b23f2c3b85ee8a3b4f6fd5c7be5d192fb4fb196fda7b7e47571ef9cc757f727b773e5b941dc8fda5f632bfd14769eae3df2ab91d5abf9ba2323447571fcdd6191ac38f7c8d5f9babff3758757e6e84b4f118343de8c8d945d19e02b3b29969e8df947a8f298bbf28a3448edf8f7c7a592fa87d8cb7de4da8448edf91d5c7be737bff91f996a3b7ef7f78da8add5f7b57f2344366a3451f571c8d5f9babf295ffd5f9ba1323427238f7e41aedc0cddb7f6e8a34484556efdbf5717d8dbb76ea28d1211576fd5df39cacdcf233bb81121155bbf6fc7b96ddc88edf6efdbf7ce75162d8df69f4fa2ab77eabb811bee55bedab5182cb291468a91145fb7e3def3186f1a8c592f31c05a60baa3e8aecf65b7e8c3b3e6f8ee478eefff77d8955dab02baeb9de43093a27111ba1c19e5aa7d578d8fab8f7f1a78b7a32e90839e1733fb6cf179abfd5c737c9dec7fabf8bb4c44d113af1153a8f5dabfd5c5ec7f8f7e46d1f88cd14fdbf7ac45e267ead4ecf21a2178866e97478d8c6d76fd5df55a391a0f51dd273e498724c939f47dbf1ef9ddeeda12eb58e2254fa898a89f66a01da3a4fac7112a7d4e88a86180afc448c6d39bf6eb7ee6fd5235e35cea36e8c063e4636bb7eeb9a737ca35e354d07e206d39bf6fdeb59cf10795a5add07dcdfbe56974e469a4edaf0456388953cce2a60427d4dd5655db764c4f3353713c47c2a6f1175f8654429bf47dbf1eeeaedc092b58e22799c9dad09c4a137114af1af4b96898176343294dfa3eaf94a6ff91d7) (branch 48 0x2aaedc782c56388953ea1841ecd48bc9c66b29cee21c8d5c856b8ae0275442a9be41bc8bd41cdd3f884fe2727d1144845baf047653507109fd468aab00d88be3909fd468a36db7da8b635d39780e83c8eae3de5ce3722c277f0b7e41bc94d41df95e0e273b5141e47571ef96bae642b9ebb7ee933622766f9a741e3dcbdb8a483d0791d5c7be72fe477e45d3b0e49d07bdbb454dd4d966ec7dfa11ea0e438a2dba75edf69b63cdfc745bf47c7be6cec97da7d823961f55dcb519b4e17a3e47571ef8c43ce6fdb9b89ce1cf98fbec1b8a66e84c8284e477e412ec2dc1bfdf299db832bc15118869228d123a3eaef98b64bec63acd7c73426d393f7de8f8f779f76866fc9db1f47c7be413b632dbb4d66a3448e8f8f7c275d795a7f1543e41450515223d1f56392c943d47e41450515747d5de8ee2e346def3ee9d20f47d5df3731d6bbe8a911eace7904cb6ed890511e8fbe73a5f89c554cfb5dc4d35c8d726adaaafd73bc8612004e22a897ada1d02e434579ff78528cda420e785cfe477e47c8f0e499767dbf71b64301d74499b1583111853ea009f11371b18d4747df51d07279e45859723e3d1ad8973c4e31388c35e0af057a5cdc2f7f077fbf23bf20051d1165ae6f2d2197a543e1881b434f46c38b87aaefd1b63a25cc842a87c40dae8fbf46215f3c58d5d44d625e84c4c8d78d701e2fcd3ae9f3c32a41e83d1f536534d9e65cf33e8c4f1025e9a8c8259193afc32ba3ea13888120a0117844e133116afbaf5de46a88f06f91c83243f11d17c6726f1b29bd6e8b7451af97d23a0f47c8eae3de004de54338f477e4720b66ffe46c3c72fdfdfefbf8fa4741e47571ef962b9bd72ab86b9ebd1809fc832422828a3e8fb7e477c73992fae53eeefb1beddbc7e414507a3e477ca3c274bfe414505147d1f7c45737ae475e2997f239211468b7e91d0791d4fb1bedd4b7e48e91c8ef84f39db1fc8fa4741e477ad87dfdbd6f75645436a155b75cef2184cb138844a13712f86c93b8f962b226866f2a1c192eee425dc066f2a19c4199ad04dd511359f3791c8316d3a651145f4b72e24be4697cc225d16e8a3450575bcb7a0f47dbf571ef20c8e6f112a19c663bf3791c5a896f41e8fab8f7c835c8eb88ae5570d73d5afdd2a4716a25bd1f56461c821c5a104bf91c8316a283cb7a3edfabbe2cd92fb4fbbbec6fab6c3f23e5bdbf577c41e51e137d5b4bfe2d9a1e5bdf2ab88ae6f537cde418b5147cb7a0f6fd5c5f50fbbbec6fb05f56d87e6e8a3edfabbe20f28f09e73e835bb7dff16a28f96f55c666f238b516fd07a3eae3581ab52bb6ab835dbd546abb5cef2184cb138844a1102462416a1640647112a1c5bcfe41e7f23e7ef4bcbbaad91cde225438ac9349aba3c3113791f2de83dbf23ab8d606e950c448fb7eaeebad5ee8bc6beeba04565fdc6 (0xe6f23e5bc8eabd9734320c8e6f112a7136aa88caa7e6f23923ac72de91d1f6fc7bc8690647112a19cd74091c91d6396f48edf8bed3eeefb1be8b2fb63e48eb1cb7a45d266f24758e5bd1f238f7e456e3a81ab2eaead746b12b7aae690630069b5ad890647112a19f90b82baa2f1afbaf4d11c2e2b37eb1cb7a47232c5723ae6f5c4572aa301d90d5b12024191c44a9e21510b27ca88ed0f58e5bd23a0f47c8eaef2c45b22c8e6f1c3950ba603f2bb43d6396f48e83c8ef962b8b6b91d737ae22b955c35eae351d5d4aeaab335bfaa756dd606f2244da8844a12f04dc48c45a2581bab85510f37c32ba03b43d6396f48e83d1f6fc8eae33399716c93c8e6f112a19da219f8657687ac72de91d07a3e47562a572c572d55c8eb9bd7115caae7ad44d542b2eb26adc2b29517adf576f5b8ebaabc83133138942204dc48c49d1158488a882aa1fd6fa03ac72de91d07a3edfab8cd0cb117e4191cde2254fdeb72a8aa86558b54faa9aae56eeb7aadc73b37acadf69b516eefcba403abca5692b731585ab9ce135d9aa2dad9d43ab0aa3eb22ab6ba1ac054480 <<< 4936)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4a2210a0f0401d969347a29137d4399af97b02318ed7a465e6f084bbdd8068332dd4f05c0c9eae973b95c516793a5c0f96fb75b6d96b3e9d6d44bb4da03677281b4582bb393ecc6bb29c2c8dcb1960e76229078a626261904561b008c415f2a0bc505514872bc2727575b15c2687ca35bad566b0ab2bd5eacd5aad50d4d32b54da15268b3ce3516a5419c5da7d383a59150929a2112d32974a53b6537495228e90a84e27e8f4654a8a8b444f50d5542a0b3280d7344fd9a6f9f34a7b3c394ed58d69d4e6705e314de6d359a4ce646398cc25e9d30cba5a6e964ad40a5954a542699429a4e6c934942f2491c8a43208fc78b71d6eb6e38da8dc6a325a6f06230308bc5a2b1489c4a231087c3a1b0c8598215098441e0d058240e0501, 0x5701023d3c5f19431f3be6671e0818543852401c3f3e3703e55a41453610515842e4e3e2e132e02755df262548de5e0fdd302adcdbdad960223917505c49d82b5d28160a2e532f2d61d74a1a47144d3a151331d65935d5d44cd321d2d1d0cfcecdcc0ecbca124fc944c8c709240dc6200bc5c4c31dc2c1c046bfbe561b33bd23045b4ebc0cbbbab905b8b7b6b5b4b362b2b134b0afaeadacabaaa92ca84ba7a629a5a4a3a264a1a09f9e9d9c9b9a9907989763969594931192916665908f8e8d008c8b8a89880687868584838281, 0x130b0c8f0405060d078e8d8c0212038b8a8900010e888711868510840f838281, 0x16002412a527a4a32625a2a1172213a023109f9e9d0c9c1506200a14219b9a1e1f99090f980497111a0e961d951994930d921b911c0b039005078f8e088d8c8b8a8988878602858401838281, 0x100028603850484060507838281, 0x322331bb10d16b07b20b0cb, 0x8de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de0818081808180818081808180818081808180818081808180818081808180818115a1159115810ab0ea70ea70ed90ed90a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6c08300830083008300830083008300830083008300830083008300830083008300e9b0e9b105711570c5e0c5e0c5e0c5e0c620c620c620c620ea40ea40ea30ea30a170a170a170a170a170a170a170a17115610d50ea80ea80e9c0e9c0e9f0e9f0660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066006600660066011551154106a10d30ea90ea90ea20ea21056115310d011520c630c630c630c630e9e0e9e10d110cf0eaa0eaa1071115110d411500ecc0ecc0c9d0c9d0c9d0c9d0c610c610c610c6110ce105d0ed70ed70e680e68114f114e0c6e0c6e0c6e0c6e0a5b0a5b0a5b0a5b0a5b0a5b0a5b0a5b0ecd0ecd0e6f0e6f101d10590ed20ed20add0add0add0add0add0add0add0add0adb0adb0adb0adb0adb0adb0adb0adb0ca00ca00ca00ca00ca50ca50ca50ca50ada0ada0ada0ada0ada0ada0ada0ada102a1024114d10210e720e721025114c0ca10ca10ca10ca10c690c690c690c690eac0eac0ed60ed60ca60ca60ca60ca60a5a0a5a0a5a0a5a0a5a0a5a0a5a0a5a, 0x60006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000c0c0c0c0c0c0c0c10e310e210e110320e4c0e4c10e010270e210e21105510df0c050c050c050c0510261025104810de0a640a640a640a640a640a640a640a64105e100f10dd1030102a10dc10db10da0e0e0e0e10d91060102210390e120e1208110811081108110811081108110811081108110811081108110811081108110e4f0e4f101710500c620c620c620c620e440e44105c104910d8102b0e090e090c340c340c340c340e240e240e0d0e0d105d10280e200e200e0b0e0b1016100a08660866086608660866086608660866086608660866086608660866086608660865086508650865086508650865086508650865086508650865086508650865102e1053102f102d0e1d0e1d106110d7104a101a104710140e460e46104d103a101510130e560e560c2c0c2c0c2c0c2c0a070a070a070a070a070a070a070a07060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060e1b0e1b0e330e330c4b0c4b0c4b0c4b103110d60e230e230e040e040e5b0e5b0a630a630a630a630a630a630a630a630c290c290c290c290e4e0e4e10591035, 0x4100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100c040c040c040c040c050c050c050c050c060c060c060c060c0d0c0d0c0d0c0d0a020a020a020a020a020a020a020a020a120a120a120a120a120a120a120a1206110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611061106110611040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f040f08000800080008000800080008000800080008000800080008000800080008000801080108010801080108010801080108010801080108010801080108010801080e080e080e080e080e080e080e080e080e080e080e080e080e080e080e080e0a030a030a030a030a030a030a030a030c070c070c070c070e0c0e0c1013100b, 0x803080308030803080308030803080308030803080308030803080308030803109f109e0e150e150c1e0c1e0c1e0c1e0a1d0a1d0a1d0a1d0a1d0a1d0a1d0a1d080508050805080508050805080508050805080508050805080508050805080508070807080708070807080708070807080708070807080708070807080708070c1f0c1f0c1f0c1f0e060e060e200e200a190a190a190a190a190a190a190a190c090c090c090c090c0f0c0f0c0f0c0f0e0a0e0a0e140e140c040c040c040c0408080808080808080808080808080808080808080808080808080808080808080a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0e210e21109d100c0c110c110c110c1104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010401040104010a1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b0c1a0c1a0c1a0c1a0c0e0c0e0c0e0c0e0a1c0a1c0a1c0a1c0a1c0a1c0a1c0a1c0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b06020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602060206020602, 0x406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504050405040504070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070407040704070604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060406040604060408030803080308030803080308030803080308030803080308030803080308030a020a020a020a020a020a020a020a020c010c010c010c010c000c000c000c00⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W9061608.PathCases
open W402.LongestPath.Fixed

private def archive : Nat → Packet
  | 13 => P13.packet
  | 14 => P14.packet
  | 15 => P15.packet
  | 16 => P16.packet
  | 17 => P17.packet
  | 18 => P18.packet
  | 19 => P19.packet
  | 20 => P20.packet
  | _ => P13.packet

private theorem archive_checked (n : Nat) (lo : 13 ≤ n) (hi : n ≤ 20) :
    ((archive n).visit n).isSome = true := by
  interval_cases n
  · exact P13.checked
  · exact P14.checked
  · exact P15.checked
  · exact P16.checked
  · exact P17.checked
  · exact P18.checked
  · exact P19.checked
  · exact P20.checked

end W9061608.PathCases

open SimpleGraph W402.LongestPath W402.LongestPath.Fixed

open W9061608.PathCases

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2.H4 := by
  intro X _ K _ a b bound _ _ _ floor exceptional separated near independent xs simple chain maximal lo hi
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
  have verified := archive_checked xs.length lo hi
  obtain ⟨out,run⟩ := (archive xs.length).exists_of_visit xs.length verified
  exact not_real_of_visit K rules xs.length 8 (archive xs.length).destination ((archive xs.length).read xs.length)
    maximal 128 (PackedBoard.pack (pathDiagram xs.length)) out run
    (PackedBoard.real_pack (simple.length_le_card.trans bound) placed)
