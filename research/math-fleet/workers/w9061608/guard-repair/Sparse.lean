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
  ⟨page, 0x1a0ce35188a04e260c03a1c68c49966988984c0518812e1f0e0c05e1acc8642e15098441e0d058240e0501, 0x4830282018103, 0x0, 0x101, 0x1008102, 0x62⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  (0x2315e586df73ea4ea0d1773fabf8abb6035755c6cda670cb95ecd317c4b259d3abd90b <<< 7912)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0xc2522893c9a300e8722d1526452261768b3d9ccb501bcd86a8944620cc3492e1f0e86c3216d28518212188441e0d058240e0501, 0x5030484010083028281, 0x0, 0x101, 0x2000181, 0x33⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  (0xf5d2b206fec14b48c6b357e86c473ce8e877a937e1f8e7f1b764f906f9c3ce24c0 <<< 7928)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x359a4d06228136231087930969e65c3a1a186994e18d26833e170a84b30c1080bc1e0d058240e0501, 0x40301840502838281, 0x0, 0x101, 0x1008102, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  (0xe3f1cd148bd526f5ebdb5b919deb495a6964c61a14749bf7e8eb259bf75d1f386debdc20712591837a03cdf33e955a4d3bf97d590f2ee8448d366e182166fa331fc333a00fdecc0392b5b72a17fbea11c0c258ce999dfa4218f6176be178e6edf289578a763f1f5c74 <<< 7352)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x68b353e73391449c200f075a0cf6748598cb50a813b20319863e4f268c23d1d25c72371a8cc60d6693145ca9168ac51a66889c4a231087c3a1a1886352170a84c202f07301320d058240e0501, 0xb0a09050c8f0807068e0f0d8d8c8b0103100e8a890288048786858400838281, 0x100, 0x70382080181, 0x400018302828103, 0x76057⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  (0x7902594427ff61886f29ff5bc0ebb2ac1328bfa98e59a81ff309ffe075d9773ee99ddeda95d597d87bd85de756e5faf2f3334aad32afa395f59337489ef5736c7d9119c974fdde3761a44edc574980806e7d896c35a6ccac46b0fb937a19bc1150669aff36f6971b8b6dadeee5b593f910e3af5cf1ffba7084cb7fddf1ef763d047b85230f221290d2be23944a65a84ccdc4342e24aaa2a5905317d8c7daf179a1e2179fab42b287f0cf4b636b734bc346424380 <<< 6752)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x19ea34fa70de6531950a64f27084401e0e8719d2c4f4acd92a94942504d1149e4d256a33648a2919a6446290c823f1e68b2cd452263423b1c4ec6e34558cc61a4cc8b9862c3050a822a4b8a44e25118805e1f0e86c32170a3042611070c3560d058240e0501, 0x10907060402880803878685840583008281, 0x201830004038281, 0x70d8402830882038101, 0x10003820281, 0xf20ac050042057⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (_i : Nat) : Nat :=
  (0xbb672f73d07dd37ded376d8e3031d74883b6edb1c6063ae89ec11749f471141171b463639c718183c3b6c3678d2b1d409c024f9f745c8a00fd80fa4496464083646d4b6b3fa38da60e86d23982201656be96cb40f9540f1da0b4ea0f48d7aba257ead7dd0769bb904bc329685a5da5b90d37bd25c172f5eecd720a80bf583e542aaa471706fe19895e8a65ef0cc76c55a1c61f65001d85f58315e8a65ed72db62ad4e367d5ac74b14492e7467db139575d173affafc17bdb6b83a6b04f57714eb474e40fa9c262b7dd50d5297fec495bb5b9ebf856eded55d1d54691f269c8429c6be0af19dd9e49454b9cbba29d7ac1efc913727deb6de762bffffb99530a8e66d59f0bde9acfec2bffffaad6b2ce6bfb849e74e82f2fed8bd1d59feae4e6d9defc1eb502655ee8e54b57a5a7ff6cbcc62cea17eaa7d42656d3bdf5bf87beb465d60230d22709a4cf25d3e7c35a3ad0ef3e7b31f3d613a95bff0377777156e67b7cea66e41627f733ffdcf1623c7fba459d1e2f3ffda7538846b88c700d8303b30726fb84926b3b1bea631df5a0e69d2bee6535165bb18eafaf3ee3bf2f80c7ebd532fbcff818c3409c89f99397dd9d7037c7e3f5e7fec78ef92421be3f5e5712532b44946d138081a44f1cd999e590ba8fbfc7cffd58e7d8d4423160337778a979adcd60f189624e2d1181 <<< 4256)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x6a28cc8552a1445e240f87840ce65ced447338cea724d9c4dc3a1c361489f3668b326a9c4dcd0d733274ca633067a913e72371a0c65011085a52f9734e5b2c9595a552994341406f3518496d566c9d3d2692c9246a191486411f8f130d31d8e46ca71a8ca7631173145831158a44e241788c40610f87436186085c2a130883b5a0d058240e0501, 0x1615100908960f0e9517140c9493049291020b900113128f0d0a8e8d8c068b8a0703058988871186858400838281, 0x60504038988020110070f8786858400830e8281, 0xb0a88110587860819078502840383828101, 0x100048382028103, 0x5a04703b0220170a805d04b⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402.LongestPath.Fixed.P13

private def page (_i : Nat) : Nat :=
  (0xd9e7c13b6bf2c56d31f839eff4e69d987672764f4d685a07aff53dc7cfa6f4e4c3bf9392766b30f50ebe2b772d01df3f457971fa1b3e2ff2c3b8e17dffbf1afe51fedf851f9e5f16d02f7dfdbf3718ee2484919ae8371d477ff3e9fd2130ec6484919ae83d63a8b42283bdffdbfb9c786fa68c38ce1b1ba150bf0e623ff1d861ca7dd3f0b5e2c251f958065bfb1df3f109f8585d3f374a39db1110236d23afdfee635cba46545847f81dcdc495fb6e47d6428cf7fed983e1c03717f07f6dcf500f5721a6b2ff6dc87ac4a7dcfa19e2ffac8bdfd6adb8b2f07f5ab8c868af7feb57187d32a41ddeef04bcff82f7f94788b4cb68b7ce3cad0bd7f7af747fbb8715d8cb5e70ed1e0968798955a6c0170e593b7658a278d2d7be1fefe183bd10ddda09fbd56f7adb8deb1dba7bdb3ef613ff69e4db72633b2da298d6c2b56f3d61eef89255088725566e2d82186ff6597037a07f3fa19ffbc97bd06c83a87623721c9ef01c49a4b501de2492535e130b2ff5b73b33a449a07501d6524819ab24cc84f4846d5a3c7f117244bd77c8f8a289b18ac9cc4c8f13684488bf118cd79216e9ff6fa0fc444e2c9ed43b22eb59841385e40b2fc4e175647cce164271fb813696423c3f2401bb5db17c7edcae4e083312039ce559d89b471dcfb75858a67fdb01327e413986c975a2397f3647e69f95c767cc7575caef24d8df6abb63fd861b1c0473961fde213678d1a05e698d8aba6e32f883cf5eec0749a03501ddab690d34944707ef10cfc7cf5d9e0124d11a80eba434d2301da0f8844843524757c49a211baadbebb91f11a4751708d17f8b228160eb5e9d653967dcb26dfd76d6707b3c69242bf21b233e248e5be8df6b9612f2645f75999738cd7976ebc18157ebdb1e01b01d815c66b6ec67615d96b6b47d897d5b4e9b0691e291fb7be4ed0880c085c341d6bf2f605954ba771572c646d7443f9bd351bd3be6d6af46e74727bc524eff35f5e2521ea1b146929a25f5449a5135af248bf7125146b77a5f35929ee22bc5a7e771146fb88a5f758b95fe9c7b4bb2aa72fd504904294fc8c83d65f5551eaef94bfce99febbed990ee5c955afb62872e5105bfebb88a6df56ffca210a59af58f41dc140a38af72a0b747b562b7aeb63956790feaae7c2e512e6ab68fd2a2e510d5de5657b2fd678f01900040da0a36e7ecdf6d4785ca36bd54770feda8b94ce180ac6adaca5fe3c044001f3c397cccf0f85ca36f95eda020b2d645f5772fe9b3135504d4ad5eff56c0c55a5c2e97c5e2c4 <<< 872)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x3e1d4e21b65d04d0671208c39400ca95aad09f9ae7c6317cf43d3c67b38e6721007c3b3b5193c9d3a4f2753739354e097379b27ca4d19aa72687028134453399290aa21989b260a197cba5a5396280992b6935144549533653282bc9e4c6f9298648cc91c8a43208fc7a3b1c8dc6a33183145da7166b1a5af158a44e2511880c02f0f87436190b3042a13080c41e0d058240e0501, 0x1d159d0e0a1e1c139c0d0c1b9b161a189a11991998120f0110970396950994080b06049307029291908f8e8d8c8b178a898805878614858483008281, 0x70605118b020c8a04030f0e891088870100868584838281, 0x1d1c100f0c04931b1512920a911e0b90198f0d8e0806058d078c8b8a898887860285018483038281, 0x100028382038104, 0xbe0190171550680820b6051⟩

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
  ⟨page, 0xe21b3a1c0dc670fd184ad63ad1689432b32e841ea0d01a47334148a023298727e51268be7ccc2a4f5a0cd521acd53c9dce93821278883b395318e704e9b89040cf3912daf369aa94c53499cc99c6998cc146a097cb944612c4b5aad12627cde55964ada92a69a7937299449e4d259248e45214ec823f1e8ea86391b3646a33186c45e2c1818456291389446210f0bc3a1b0c8598215098441e0d058240e0501, 0x1c28212026a71a1524a603220801a5a4141b0f2725a31f1e2305a21d04a1160c19a0109f0b09179e9d9c0d9b9a99119897960e951894020793120a9291908f138e8d8c8b8a8988068786858483008281, 0x110c0d8c040302070605008b8a8901880e87868584830f108281, 0xf0a140b1f1a11951c0e941e0493920905910d90198f1d1b8e15088d8c8b8a89880302878607018584838281, 0x1000284830582038104, 0xcf08005808f08c05f0c4057⟩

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
  ⟨page, 0xca64659f4ec7433d503677a9d4aa2570c9e8f3506b94c974fa7534ea702c1469854138989c2369d2c9e4ca50789a5210524a01c359ce91471207e8c713451688cd2ad0e849f2b5059d4067a6cdf3f693454e1d9f331a93d4e4f04225111a85f3b684e8e4639c9ba709d314de6d3551166686199cc94131524c14b2f4f4ba5ad6534b2572a6aa8cd3299449e4d250bc92472290c823f1e8ea84d91c8dc6a33188bb622d1518450311389446210f87436190b85426106083b660d058240e0501, 0x3435312e2db43218b322211917b22c3330b127231b0126b0af1206ae022a20141009ad2928ac2b2fabaa03a91ca8a725240e081f15a6a5a40ba3a20d0ca11d0f1104a09f9e9d9c9b9a9998079713961a16951e9493920a91908f8e8d8c8b8a8988058786858483008281, 0xc0b128e03028d05040d06078c8b8a008901880e1087861185840f838281, 0x17120c139c209b1a9a100a14991f11980f06970b09961e1b04950e9493920d91191d90158f1c8e078d8c088b8a05890388870286850184838281, 0x1000284038305828104, 0x1890960d202809905d05a14a⟩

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
  ⟨page, 0x2c32ce865a886cdb5013d3cea706c1de9c64389a29a7314134394c25964a94ba5144e45267d24aa4e265219947278868c5011b528b441007c3d435050a82d35328e80a79fb35513e6a9a8c69f9e9be78d09db38dd3a688753739122784d384e094a6229bcda6b349996a64a198988d3306b2925f2e6bcb6592b5295e549d9495a50a230b4a4f2692c90d9239148640d98fc7a3b1c8dc6a33188bc5a2a308a44e25110c4421f0e8685e190b3042a12da8441e0d058240e0501, 0x393f3dbe323b363c052a20382d16bd1b342fbc22173e35013a37bb331cbab91a2926b82bb730b6b52e24211db4b31e13b2b131282725b01807af06aead0d0c0bac11ab0a23aaa9a81f10a7150fa62ca5a404a3a212a1a09f9e9d199c9b9a089998979614959493929103908f098e0e8d8c008b8a02898887868584838281, 0xd0c8d12078c020304058b06118a0001898887860e85840f10838281, 0x16109d239c13099b150c21200f149a0e990604981b0b9711961e1c0a951f1a9493921d91900d8f8e8d078c05088b8a19890288878603858401838281, 0x60001850284038304828105, 0x7508e1231630601a30630a3⟩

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
  ⟨page, 0x61a4518883b1d43204aed70f55b33d6ab358abb2cdad925d5aaa280d9dce870aa192a622389544e7312548a22fa8d429e5a2613e9c521333a9acd352a698211052c4a6ba53549d49a4140461f0f070e44d67d1d3f4653515989c4eb514663a21ba86d2a1504df404f26e7ea829cf9a0689eb44a8569e076773a9cce26f369acd2665b994c4d2589815cc32f97291412d96189452b9535a52a553ca1a6a1939b24d250bc92472290c823f1e8ec72371a8cc61b0d78bb6e2d158a0c031138936a231087c3a1b0c3042e15098441e0d058240e0501, 0x434241c2403cc136203fc0383e37bf392c1a18be19033bbd2a1e3a32bc25312ebb1b3d2d231f13023530342f063321bab91d0a07b8b728b6050fb516b4b311091024b2b1b014afae0bad2b22150d1c08ac17ab26aaa904a8a7a6a5270ea4a312a2a1a09f299e9d9c9b9a990c989701969594939291908f8e008d8c8b8a898887868584838281, 0xd0b0c060507128e028d8c038b048a890e01008887861185840f83108281, 0x1300229d239c210c9b159a2006991f0a98041114971c9695940f0b0e1a1e1b0993921d91900d8f8e8d0807058c8b8a19890288038786858401838281, 0x10006850284038304828105, 0x940f10aa1791351bd0ad069⟩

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
  ⟨page, 0x1248d44010ce2a65d90eb63b11dac2790cd80b44b17d7cee7daf1d0da64ae9e84e6b111c4a35c1187ab6702d87d545614569b559ac0a437572a558df5567d52a6572a932a42629d444873a8084d54f27949ac5012d3a9a4d10530384e4fd2d9b4a51d253d486651e8ca868b414f456a9ca8943672a6854169d027e1d6a4fa7a689e34a773a4ece54338312726ea09b1726b3452ccd373298960b2619818e5ed8511a5492e969ba58a695b5db72a949b2501793c9a4b2491c8a43208fc7a3b1c6cc6e35196e4622e308b0622b1489c4a231087c3a1b0c85c28c1098441e0d058240e0501, 0x2b5f5d5b4ce35c54483c2302e25a58e103613e17605e43403a591955442f1c0f0ee0154d3d3b2c05dfde33dd35dc4f29db452dda38d94ad8525047465753564ed739d6d5d4d3d20a64d1d020cf14301bce1d16cd28cc0913cb3463ca412e1e0b2507c94b31c83f100cc7c61208362a2162c5421f0d513201c4c32726c2c1c0bf1abebdbcbbba11b918b8b7b6b5b424b3b204b1b0afae37adac22abaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a99989796959493929190498f8e8d8c8b8a8988878606858400838281, 0x120c060d078d028c8b0304058a0e89008801871186850f1084838281, 0x23160c179f129e9d9c2110131f1a9b06119a14209915981e0b970a0f960e95941d930d04921b911c09190290078f058e8d088c8b8a8903888786850184838281, 0x10002850384048382068105, 0x7007718f06c14706f1d70b7⟩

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
  ⟨page, 0x47a311687419f0f67633829977345222e5713d5c0cb6f02248eb6eb6db2d674b5238f2782dda497680dd9ecc6db2d9033633b9c0d65127d88ae2ab09f6c0db178aebf5e6bd76b8293893ab6232a568e65026566b06426d5c39561407d9cd3aad52a6d469342a4d1669c8d456665459f50a7955566f2987a9c22139629a202e0904252a60984b4b51528dd49a451e8d4534d1286a94f9a14f426c50546d5a04fdac9e4e4f9553d544f1373b0ecea73389bcda6b3499a7665312ecc0b32f31cb8c52d964acc2d9524aa52a55028651279329a4a6c9248e45216d4823e178f3723b1c8dc6a33182d45e2d158a44c611288862210f87436190b85182130883b760d058240e0501, 0x60342b59562d215be24457e1614e2e43254846e001583b2f51635a5020552adf025e29543017de2c1e53dddc0b4d3e0e1adb16143511da07620f52d933d836043f39103d3cd74a0c0a455f28261bd6403ad5d44232d3d2184f31244b411d1915d15c224c475dd0cfcecdcccbcac9c8c70d37c6c5c4c303c209c1c01c1f2349bfbebdbcbbba38b9b8b7b6b5b4b312b2b108b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e279d139c9b9a9905989706969594939291908f8e008d8c8b8a898887868584838281, 0xb130c8f040506070d8e8d008c010212038b8a8988878611850e10840f838281, 0x2b262524a2a10c23a0109f22179e9d9c13211a0e9b042006149a1c990b0998971f960f11150a08951d949392191b911e0d908f8e05078d8c8b8a898887860203858401838281, 0x10002850384060504838281, 0x1a517f0981a20751591f10c1⟩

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
  ⟨page, 0x4a2210a0f0401d969347a29137d4399af97b02318ed7a465e6f084bbdd8068332dd4f05c0c9eae973b95c516793a5c0f96fb75b6d96b3e9d6d44bb4da03677281b4582bb393ecc6bb29c2c8dcb1960e76229078a626261904561b008c415f2a0bc505514872bc2727575b15c2687ca35bad566b0ab2bd5eacd5aad50d4d32b54da15268b3ce3516a5419c5da7d383a59150929a2112d32974a53b6537495228e90a84e27e8f4654a8a8b444f50d5542a0b3280d7344fd9a6f9f34a7b3c394ed58d69d4e6705e314de6d359a4ce646398cc25e9d30cba5a6e964ad40a5954a542699429a4e6c934942f2491c8a43208fc78b71d6eb6e38da8dc6a325a6f06230308bc5a2b1489c4a231087c3a1b0c8598215098441e0d058240e0501, 0x5701023d3c5f19431f3be6671e0818543852401c3f3e3703e55a41453610515842e4e3e2e132e02755df262548de5e0fdd302adcdbdad960223917505c49d82b5d28160a2e532f2d61d74a1a47144d3a151331d65935d5d44cd321d2d1d0cfcecdcc0ecbca124fc944c8c709240dc6200bc5c4c31dc2c1c046bfbe561b33bd23045b4ebc0cbbbab905b8b7b6b5b4b362b2b134b0afaeadacabaaa92ca84ba7a629a5a4a3a264a1a09f9e9d9c9b9a9907989763969594931192916665908f8e8d008c8b8a89880687868584838281, 0x130b0c8f0405060d078e8d8c0212038b8a8900010e888711868510840f838281, 0x16002412a527a4a32625a2a1172213a023109f9e9d0c9c1506200a14219b9a1e1f99090f980497111a0e961d951994930d921b911c0b039005078f8e088d8c8b8a8988878602858401838281, 0x100028603850484060507838281, 0x322331bb10d16b07b20b0cb⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W402.LongestPath.Fixed.P21

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 32 (branch 16 (branch 8 (branch 4 (branch 2 (branch 1 0x5a5fda010411f41fb8bf08b8857d0d9e298c87cb0920e23d62a0dc49e8a1c5ae2333ef0463ad1b8de58ec0fa3f3861202e24025f91394eba4a8b541950025f929c3cb23449d70734a21582aa30930ca256b81d41505a9848e5bda75a2bfe5f2ce82abc04239a6095289779a64d66b9e6ce5c4e513a173cf607b85ac144fbea0a285fa8b36480ffa308ea292e61b7211998ab967c2466885ae601d2669bcd4b7d6a7969905e6a7f415ee135a87d53cb559eeae2aef81d41d6c08f86b9676e890f544f200390072d62b96b42cdbc2416b6c70d48a4f52e609ba652fabbe8af45f4e250ec780f701ea6abee3b4be9f6945156e36e7a1ee1298fac0cba7524d162f7092efd7012eba73d657b85db64a7350e84032ece683ce09d7a60f5959659ea25d7734469eea7734469087b97d67f9c7ba9ee130901ef73d31a298c25d254ac7bdeef7a1ea6f2da1adaf3db12ee0e7b725dc0ffb8573dc8087af07aeb35e4e581525ebc73dd80837799a2bb963284fd7bcf7ccbf3104e7d2e80f7a9ebc73dabdeb7a8af37e5b89209ada51759b6749076d5077945fe6baa56ab45ba8aa2d5ef53fef2fb3b0cd72890601d74181b989c39a7efb3ec359b7c0a80617e6bf9ee407f84a02ddb6e46a18cad73e23c16eca70cc8830f730fb2e8b49aca30403137cfd9f9a695ea0f483cd54c15ce2e81996541adddd7c3d183b9fa0694a6a38ccd030ae1b0f9f13b7eba583c642fabb4fbf17697c4ea30503733d96c7d7a4df03ec76822edf1d2d784f5b3d796031365ccf137c0e89da277328eb4edf5f9ecccb54566651e905a6a8adcca3d3cd668c826f81340f76a8be090f4c1e905ef2d04b378254575d6b1e37b8def13d226b6bcc4c4fa0dcc67c4ef3942bfcabb53c584f1bcdbce5da75ef0ab0b12ebcdbce4def07ba0d4b4bc735addd51b97b981d2894cfa1da2633d2803297daed3c0a05e7a1a00f1568f18bf4d57e53a03a3becfc39a6f983126ccdde4e99901dbb6fc2e614f34a516d9a47a40197b9eed0ac3426f2edb2f3cd3403ebbb66d6a46a22de983de5a0765b5d961ab9d48a34d018debd7af76de9039844b04899f01a3601a137aef3937a7f98077dd2740e9afa4ba0d6cf55faac5c43dcc0f0d1b947fcb5f67606ef0d88bbfb2fca783c12fb3f47fcddb254ed1439b08c2dc045f4fc2be278cf7ba8a2cb6b51b80f4e8186bb74e3a76446ee89e82a2ec4c5136ccc9fbdfda3cf29e8fb61ba0d75d65f6b227d0d75f60176396b987f07a413b17652534c94b6cb32c28bb1c91eadbf7e71d3949e0d09f532344d8ae16f5b9ddfb77bdf76f327ef5778fb7996537197c5ba0d7d2e456cf930e16efaab9b6511b7672cd7c096a7d1d6c555f664c6e5ae7094c9bba2557499109b766768bb1c95b7e49f485cac355f9c377e6c5f5e5ab3e0f338e76e9d5099fcf616 0xec71d6df8ebf7e9371b7ed38e9b2c9fadb3722ab57ef64fd9eedef7a73df644dd9355ccd96ce761c55d555d1ac12cf9f7916d64fdb7f687593b30ef0191174caafd765fa322be2e40c854d8d3a7a76c9dbab7ddaaf9b30f817b1df177b7d61ef677da71470b7d6aae8b65dd915f49930e1936027314fd29dfabb4dec8f640ecebb3befbd186b721c9fbc3d907b78efbbaccee75aef15fa13d7e17961a887e688412613532a65112ea0a82d4c24715445b5e57fc667d90550084734692a573471ac7f3c81d44881cf2581e617d27fcb299e101ff2b44b5b5b72119e1572cb848cd82d72ce0e5b9a62fa4a7966505e69af415e61359b7d39cb3b9eca278c01ae59fbb10f4f30d1248010072d02b96842cfa02416b6c086a40461e9826fdea5f517d1468b9844a1cf4c5e9d8e928a5b67ed2e61da7db3edcf33bcc25328947d4c4bae9c03a843de87991e6165392ebad3dee75a421ee05150f7b9ea6bcc2f5c39976edf4fb5e63296d9b4b4000f5ba88b31eb7f2d29ad49eaa26b525dc00eadde7ac010f4a9eadcf5c924c2f3d7008375f9b2ba50b9ac09e7b165918825d01ea73d2bcf52f77bd657aae5ab96f35a5a2b73cba483aaa83af376545997365759688a2d545516af539ff5f76eec33785120ed9d741dbddc70e697bb77d86b20fae28b90bf3d7e7ac01ff7545ddf3b91ade195ae594f5ddb21c335c0ef6dafb2ecb49ac432f81dfdf03ecf2bd3cf5bf9a758039c0d00b37c835aebebc3d183acfa0194a6a10cccf18500ddee595dbb2296598c2dfbbb4fb65ed2f8fa87fd37e7ab3e27d604dcc7ec76806edd7d2d784f72f5fb2e44b267a89b98f44ed13f9b375a76d8b9ecb76a8a0cd9bd6f69aa287366f75359994137319a07a468b1090f34f5bdef5501b32a4a8aebad635ef57bccaf571ad4f30713ef9b8dcb2bb52bfc43b53c244d7bd439c534ebd4fab0492ebd439c3bd4f7a746a264af354de546e32da3a51119f7dd5c46e71a18bb91ed3c0a00e674d00784347865d32abf51d01caddbbf0e690e6bc24d8dbbf3a668cedf3f85b54f34451559f37a8c3157d5da158384dfbb77dcf34d00faba808f34f7aa81f9a0ece2b5729228d34063797af2f711ea3735f26cd244db00d1b8b684de5de7b6799bcd17da6c9407337ed55d3ac5c455b47868dc43febeeddd81bbe361ee8b65fa8f07aeaeddfa3fe42f8bd83afaf2e2abf75803fe909be2c643cd514d9b66a5403d401db27dd953a2674545f166289eb1f7cb2d8f53dde2cb91c89f545f5ec02f8bcb5b5fc1e884f8b6c84a699437e2b33dd45f17923d589d9ca7b42651962278b5c3555eb377b30ed7f66ceb9b94bed64574ec987597d3aaec8b28a2cf16e632d4fa7efad55dbb2637217c64a649dd8aafcf2212d66628be2f2575724fa22ec986ab9f86efcf16d8a5ab34f7adc392bf4d) (branch 3 0x5719367ac5be2f1d720c375f4e9370a9df466d6eff22ab5deaede7bee9c5642df0d56decbb71d8717744aae66c136ecf151df4767bbeaeb276c3242fdeaafbecbf7f22bebe40c894d809fad3e536ab7d955f02cc34f2f59facbde277bbdeb759b3de1c45f4955d96cbcc8afdb261c3a6cc4ee4e989d155d9df6bbb46ed0ecc7bc59d257ac3db7f657b4deb1f661db775a070be12190cc875167483871c42a355eb0f7a433ce4321990ea2ce9070e388546abd61ef487187a1bd65f87390c88644a8b3de1c48e2953dab3a4eb5df7b3c5268855f8743221912a2cf7871238a54f6ace93ad77de27d0c8764428b1a1c40e2553deaf7a4eb46510e86443225459ef0e24714a9ed5eb5df78c01af8c3cb1011471238a54f6af58635df7b2c2efa1910c895167bc3891c52a7b57ad77de768888c3cb12121914c8b51633471638c54caf5867bddf6eb357e191cb1211ac519cb17fcd1887071b833efb4471b4d2bf1cfd1efd204c9d9e917d2401e93699299b083d2ad325915799dd993df93b94c372b44b3e973730c99133b13d6cdc8a24def40e6b34d2db3d26e6eb56a64f7e76326efd0761ce09f467b11324efb30eb019196cf9032513eb28b277db1da6f6c99301c90e4d53dfedddec9d6ac9df787b4cee76c2fc6791c6bf47127a45f49007a4da64a20f4ab4c96455e67767bf2986e568967d2e6e6193227ad9b91449bde81cd669a5b67a4dcdd6ad49dcec64ddfa0ec39c13e8cf6227bfd987580c8db67c819289f5945ed8ed37b64c980e48726a93bedddec9d6af787b4cefbfdb07a37e9238e449db239922a2ce11c88e4952c57b3bef0abc057d33df01c2bbf3dfa838df7e8e7e917e92e69344e19d6648b251459301ca0e5552772c4a65675bbc3d9853ebf1cb734898d3248726893b9c2c8e648a8bdeb4e11c88e4d5db13ad5ecefbc267d2fd1c8648b24945960724393549dceb57bc3db05fa69ad2e526511cbf23cd240e4d71288a5c754b3abf2a4baebf4b2ce23f36334cacb1298c97a26334cab2679e6b00e6d7a425fcd332c0aca64a68e6689acd333d839be79c57e7873632cf9b2670cb119e7657f34c7bd0f302533b7769a6e47dc5f96af34be70b19e5c3961cc2a7a2b2eeb3ace92ea9ca2590c97a262ac99e79ac039b5e9097f2c0aca68e6689acf60e6f9e715f9b267657def43cc0eddda6e6767a5fd7e6113d0c9964d28b3d11803981cd2a302bda6f7d0c98f75f4cd65356fafd7e7a0aa1cc57be864c7d34adf2c4e1c0fa66bdeb76e94da265fa68cf9c35fa7d6962a4fad527e99616af7ac877e99c2d57b753f5435f56be9a658a6bf2c57bd6c14b8af727bf2993867a0bee2d5f9c35cfa1df727bf298057b4c6a8929efca64e1af6985691f299386bda67784b449cf7e53270cf457b4c7e9159de79559d3597fe598a57e6cea48e7 0x3321e59d69d9d92c9373d44fbea03742ca2cb1228a379907499e996e6349ba5ad5a9e896f65289ecb643b0e984f60964cdbd13b2593d8650dcc72064fa7e9516764b27bd3efba4c473e3a254f44eceb176df3a75964f689d64ecc72cde598a26dfa78924f4fbea000f50b4ca241ea3699488abd0eca24f49ba3a291f529ba66538964cdbd1450bdee1d4658cb7149ba9ad5a92aca91344bf71d8754268827dd99544a277a7deeb28ae32065226c8a2ca2758bac7de640e80742a944edbfb2b192bd98f7d3de9f588f4ffbf5011d083a244629d36503289458c93a63a21d1aa7a6b193ac5de9abc01d07d24c9894f50fd326353d3fffcb444bf5183a47113a72194aca651674e44f70e8874ca9e99eeac8edbfbd3a7d7e897e8d0ca4652a8b2de3a51d32a74e7a67babd8edbc9f390ca2651a8b3d23a31d22a457bd3efa5cf43289946a2cf48e8c748a915ef4fbe96517d20e8eb3d3f5f47d695be74caa1d1d7be9a56a28e8a4074a7a9994fcb50d3aeaceb4b34ea277595345567bb5655d700eb17a426eb4b2df3baa517f355654afcf5d552fe6aaca95f9ebaab998ba58c72a528aa52bf365965afe7baf739b2ceef656595953ee03aaa643eabef76b39ec4aa8aa72bf4fad216abbfcb492ded56477dc86bead7d34d35fad2b2bdc724c67764a97dc92b5a7ce9ddae655df3a4c40ab5e7498ceed7ea5690d7b92633bb5ef773d3028a2724c6776a5a291c9319dd92b5a56681d2f91d300fd519f72fd4d217355f6dc89ee953241958a2c959d71d60eb553bb256596b3dd2aedbbbd73bdfa41fa99a6540ead0cac656a8bdaa5947563ad54b74f777bb2cb5ef5fb505f4bf482194cca85167747503ab54b74aabdf777ba5fa6b4b94dd3051cd21e13f4ab8865332a1459dd1d40ead52992aaf7dddeeadefd2afd4c865432ad45950eac758a94c9ee9d7af7bbda8ef4325594ca2cf70e98750a9ddaf699df7512bf4815fe6a6a796a02a423d57eb8ac7d5ae2c87eaecf5dfabf3d7e5b0ecad2619d95241d4f6c944a74ea92acb165928b29d256778ec8766a97d3aa59159d794e92bdb3ef7e6dfcb53efd586b5ce2275d962cb251675e5f4ef1d90ecd52c8acebcbeed9f7bc2f7eac44ebb2b9962a2cb31d88ec953beb3afdbeed9fbf56188fcf5eb3aecaea2c73d7ab2cb9ecf00ed17a425fcd9159de3b2a2cf3208ed39ed55f9bc4906bf9ebbd66f5913afdbeef785efd5889d765732c5459d79663b11d92a77d675fb7ddb3242f432b195ca2cbe1d70ec552cebdebf6f8ca2b10cae658a8b2cc7623b254efaf6fbb67e55542f7eae7eb17eb244b3659b2d1459208ed076aa97d3be5e2b2cfb647641cfbf4d11a0eba8b1f597ecb96cee61e02277cb21928cb351677cb207663b454906b3bfb30ed90b7db17848b6491264a3281458c43a01d0aa3257b30eb)) (branch 6 (branch 5 0x12bc0fa8394f739a811189940ca1516320e84764a9df5eb175916fa50ca0650a8b1907423b254efaf58bac877a1940ca1516320e84764a9df5eb175915e71945021942cb2516778ec8766a96457ac9defa2869c00783b2418b169fafe7be77d1664768021600c0277e6fa77ae2c8aaccc2b2419df483b208cefb80582374de89511da66437c0141c1039d73bd47ac3cbd95920ce04ea1ce8ed55daa5e2bdaa4833abbc0cd5cb3bee4a81d805cd6a89d4cb0baa25196c9caa8bd9597896c3b51db2bb54b6af6aef576f015160476b2a432d9d432deeaba14cb84e5545ecacb68dc76c3b8576a8debdabb5ddb674224bf2a709abbf50be547ad893d6e896d2b9970cb9517b2b2da578ee4774a945af6a96d2bbadfb5f99d99f2a3d6c865bb2e145ecacb68dc7703b954afaf6a96ddaeeb72fad5a7ea7ada8b772544771990e035b9cb3516c711c895eca7baa5999749caa8bd958de57ca28ea4772aed52bebdaa37eb1f65594ff2a7d52ebeb872b25637a7e548af9c157d1f29d241af64173ebfcf52e5318caaa64a8e9ebd63653fe05bcea569c32e96f954f76039ceb31f47f25935efa3b7ddb68cce58ffc0e392e9ee3722e60af7d13849fa65d2df4d7be8451232e09dafbd44efa1af239e974ba7babdf46785011213a17b94d4dc8fd40f72b9e196f3591fc0e7d5c3d53f4cb7caa9ad15f5f6be5beb9959503a9f23b4974ba54d66aaf7d1dbe73e55d6057d6f954f757b7c8f9c0a9cea1df974b7cf760af7d1db65be7bab96605f2eaf7d08fab5ee4ba5be544d7be8725c17cbabdf45d3a89523eb2dd2615edf7d7e4c2a67f3c854027eb4b4831c391eaf8cd974b7caa7ba3197b64e58cef8cd9ee8c6c94b98f8d59300be3367ba9a81f19b5f8cd9eead42a2523365c054f4c7c66cb80a937d3ba265090d7c66cbab9ab3e8768988cd9757e33689a8cd974b7b270232bdba592efc66cba5be54057b52df2df2aa6a7513919b2aab544fc66cba5be553dd5ed45690d7c66cba553dd5edddabbeecb205f19b3dd5efbb33b33e336a07c66cba553dd5eddda8b451466cba5be553dd18ebdbbb52df2df18eaefc66c63abf4bba15fbf8e227791c698475e704b1cbf6449c65b0e4e4371e7d72100b1c7ae963805c5dd178b185a84a7ebd58253b1956690672ddcaf35bea2fdd24180a93401a95aa8c1500f35ff9af2bfc266654492782ba0c373073511409454cc140ab9fdc8d45995e7199f33c373e5063afd749a8f28321e57af2f4a7311612e72741441a95af31619726830529a993337930a7c38d9a133d9e23b7234b0d8ce507735f7c4ed2e40ea305cf761418cf05f1e133c4bb41f76e9f4b542009e9f7bb6c019924bb42175a76ebf9ecd3daa113d28d354237a4b59e95175fc9137e49a079b68499af08c7a6bd28f76863f33eedb06969a01a00ac3b7 0xc74bd3aa01e6bc979826a779929b4d9e23bce9caff50ed4f29133ef5a79d53426bdd7bf3562925d7ad3ce95efcbdf83553183cc768579b556b426cdac01a7b6ded3c0a09e7f0d00794347965f68e80c5dcebf0e611ccb49a1767f47954a334d67fad4bce7fbcc31427c1ac35f864e7f857bf8c1c26bc4f6ddbe8e79a6807c56ebfbc3c59ea33dfda0666d2ea9a680c6f2f5e5efd3dfce633ce94daa244f8b9c2b426f357bf5ccbe4f4ed833226beefeca0266d26d2bfd85cebb036228639f1357e7e33586f2aa02e67898caea2e40f19eed8c55d2d827fa05061efd03412bd3e3744fe0a82657f66ca53c0c4d7dccd96db913e0426bee92c02ed3fc1e1f75a4a6984c4d7df06cccca0f1795e9da27e5a133a60845b2cc5570d7bd3a7657c9eecff68d290d80135f76bc8adc326188bf1d940cbf24b53e2e27fe6cddcb1298704d789fc899b9a445b2f24f87dd1e1bbeeb25ab3f97bc632427ff9e096d978eba3526eee57a7d09c815bf0c8ab86bda95f27bb27b79ef9c6565ddd3ecbf19d8626fa5b04f8f2ca895f27bb7bdf175b7b4765edc8d976ac8ae7590300a6d93f29cdadce5987f2595fde277fdd99ef07b4f9223037ebb2ff7915dfe4c3bf4e827da9ff577cbdfe75c7b49d659ebacafeca7583dedf78fb3fd9eec89f5cfafddf2ded17dcd7e824c26a654ca003a82a0b5309181a0135e57f83cc8a0aa0108e6084a95cc14d4373873a81007389c0f4f3e15fca2f33a01fe3281b7ebdb908cce95ca3824669e5ae7880c6f30fb94a794820bcc47d057a78d493e27ca53347a0a98035ca5ae9f0f4f4f502500200e52eae53016668482d6e721a901187879373f4be33f41a45f6a250e7bc1ef10cdd072f89da5f6bb4fbe26dcf711e9e29940b7c74975d38075087a6bd203d3cc3c4baeb4f305d69087ba5a0fbcc179b1e9e7af2320edf069f6bcc61cb99a5a0007a85008c7b83ca70d501e424d6a4bb801a2779d18087a94f24cd6924985e74a020da6cda1d285cc9c9e750c5262097407ad4f52f3a07bf2f5a1eace5453826a728499f23a4834350698da9a1517368758ad142c51545abd6a7fa6ba1d867f8a241ad75d06baef270e61d743ec350ef97d0c02fcd6f3a301fec68657e4dc8d59995ae5c8f32b900e19ff03697ebfb2ed149adfb1a836d7d2fd9e579d1ee0f314637e771439cda506a96eb61e8c1a3fa1d14a6aecccba18500db4cb93b7faa58a86f2d83da7db97696f5d43fcefe6d797c7c9c9bf0fb1da1d3b6e14b5e13de479ed8c04c819b5937e1d13b416cfe1d69dba4e7b3ff6a82f9fc3dc169aa0c67f0f5adacbca09bf09a079e2850121ef5bdc179ce87b9a5254575d6b17079c1e727bfc6a8399f09bf36132e4ed4aff7eed4f6004b83cfdcf8169d7b4156600975e7ee77cf681e7f35c04a5e6417c751b077eb3a517f9bf7) (branch 7 0x570133c6d0f056f1da781438cbfb401e7ed1ec1dd1aab733a0319743f0e60fcccc93784b7b3a6746edf93f0bf5d3cd7f421ce85ed18f0376bed0acc2897b76ed3cf34d00f92d0edef5bce7461b2fcec656add6451a680c74af695ed23da3e66a9cc9227fa0346c134274aef3ad7a6798175b23a832172355daac5c01bf59e1a377eff4d743b036d4dbeb71b2dccf0798dd0fd1fe1ed97b075f33bf1d56c1b007f9b26d96321ef5d0773fd6a5600f3f035a9cb4ac744bf9516cb3144f64f5f67f4f1ebfe596f1913e3f75b6016cbcb5faff83d7e9b2dc804a69862df2cccb22d97923c8d3fc4d03425d58a04b2d70d655efc3bded75c3ba695a6c5de8b22bb564c3477dbaaff5650672cb7e12d4f8b5f9d574326361ede894c1574faaf439109f5e7c116cbc95d6724fafedb61aadde1bbf2cb7492d59d03d40626ef6abf1e4d9f32db2f1d7fb86ebedd26eed3b4c99adbde4556bb6bee97ac18cacbbb9d557ffb2e81d860afa2ab79b04d0cb2a3b37ae9d73ec81da7b03dcfd57f9b2eff22badc8180139c4dd93f227ebadd1eabe96cc3a02f789d72ee93b2ddf3eccc9f1dfdca55768b2f8f22b91c9877c9f953bca7464dc55df177fddd1f5fbbe1d659295ecf7783da5eb6764f7b5da1df583bba2f6fba48432a197ca2c941df0efd53d75ef77b29cd5145f5ddb12197ec00a2c9f1801815491af7d7d9f582bf68773d1545faf80edcbe04e449f6026035164fce318018354e3ac91eccf67f2ca4d176be010c02c04a2c9918218354e3ac9fec8f6649f4300300a8b2446046095266bd9fec8af8030238c328028602603516718c18c22a5fd7b33de3bf7a1ddaa2257c14f6e5061164c8c10c22a5fd7bed38fb339f6768053db94184860460551678861461953cb5efb4e3edff7c540343025016ac0dce1f0297a42c11f9a159e51864fb830fce255f9a7ca15f7bc599d76ffbe5b61816e586f3e0862f855f0c63be0c39f087e127c28026796799e16f8600786b4c1d9a320f0f698411579b1d97f3c53cb3ce4d363e820f889b24c2626fc4f133388a06bd47194cb696db293656b56a78a7430add1cec32c268f9e844bf9e29e59e7dbcf7a5605b6cc818393e228b2fe797b46eb6f7c25e46106315d9cef44a35679679f7b5d9bdf176fd7c2792782be0c01e14d305a0f0c69835157b88eca31b1940d7c38d8f61013e79bca2814f4d191cb616f8949b255ab528ec25734ec326266e68e8ef6bb38c177c4c818353f3517be5eb675b67106186295dbcf68f3cebdf1768dded77ca30be00750ca1dc86b48517c0f9e23c17cf832e0518be2f3e5e60d9bf467b489da9e560c60d51676a71063463953ce5e6b3b53cbda377894067e14b23f3e759e6c1540c115ec1bce3b0297a42c1ff9bcd67106353ee0c7739057e5b25e6bef51b337be7de2502833165f18 0x8fab06d038457b07f390c0a5e90b08fe5b2b268c7a7dc190e724afcd1e3657f3467af399c946ef13b3418cf0cc5f1a89c460e60f5164d18f190546cace276f3d9b40d5c0ef7c3d841f11272d95fcce49c5786649c2925f32b9e216821272a6c8f86be483e6279bfef69d41651e368c58c92a51eb1b7bdaa05af92310c27414115ec2bce5b0297a42c2ff9f0ace81954fb832dce615f99027857dee97349d6def42ce92eab3e23c4e828be550c2cc2ea2ce894832a32ea9495ef877a1857dd25f1674f17acf0948b7ba4d5f16fa8cbfac4ce83c62a4a3320506274573d05f9d152fcf0f4786b2f96272db3a25230cf861cf149c366919f12e0d8799ccded7adb2f678e836b1f1c324e2d5f77c3938d76f35eb687f5435f3c3b36ad7cf17692af8778728dce3eb2693f518ff58c9e29393b65eded6beb15d4125fa879edbbeb4f156ad504d69e293952b486bd7cb4f149c9dbef4567876733c402d817f44b40d5a78a4e4edd4bf28d2f3ff28c8f946fc1f4ac64f149c9db9356fa678a76fc3ccd6be95a78a76c0a062d3c4aa072d3c53b66a3fd7c8d2be55a749e52c7c5e9a4e3bb4f5f120cd4a47737b9a4764e4e894929e6ced079f1f36818844f4665914227a9468f3e42dc9a4da4ad5a9392925a1846e94ec34826973388949dad620b939030f2758a2ce8949df276d1248cf0d0aa74765bb393c9594929fd60f697b272c3ca268220ca8141d74f1e7c7cb99624f1f7c8003c85a62241e46d31222af5a1d926569b3d4237c90da562613e4cda114217ad234f9b516eb6936a2b56a7e18a2ed2761a91369cfe11dacedad88aeb7206234fc8a2ce8ed2f6d5dfccad1a01a154e8eda3bf89e4af65bb27b59da519ef0f9cffe65bfc02fc93ca7bd7cf9f20a5d92d294da1a113e466d2312a284cf5a069cb75949b515ab53f0c517683b0d489b467f08edad892eb3206224ed4a2c96eda7bf995833e344aed6f7f12b2b297be4eda3b2cb79b3fe1afa03e42b16528d00d12a5657b4a341fce8919ac2fffca51a0f0e4b73a2fcd635f25abe5ff92d294f22f3e474afa4cd6834a72dca996cda112d32d4c4ec50a2cad9699f81a81a954fcd65a25a65abb6befe28481936c352c8fab12d098457b13f3a8c0a5e90b14fe7f1596b1a74fb8351cea95f9fd4fc57ed87c27ad59fcdb0f85db4f6d61f834a0d372a7e550862962a5165a65ae7e869469d52d7596a9f8efe7b690697ce5f4c86276285167e06a06a553f3596aedafbf8627f3967ca2b3f14285c294135f7cabc0afcb5ae15ab369acfdd0adf2cfa16835ce96ff3973e5342fa9e60c634325e6136cce59675d2be6943544fcb1b50df2e222bd8c79dc6052f4858e7f3fecb9e5e2b3fd1ce388d727dc1b1e770afcbc471afe7f2f3be5e67e7aeddff50b8f98e03a938906d96cb8cfebe6ff5efe58a79dc27))) (branch 12 (branch 10 (branch 9 0xfa5c2a2addb5f5d32f39fcd7eef1346f7f72ef9fd476eff63bcfd0ed7e95f539a7ad2b27fe3b956ebc56be715d58aed0b56f5a562d5cff9df9595ab5f2b23854ad21afacac8e71dfae95eb9e6d605fa2fe8b26284eb4ac8e51deac5feb4b4c77f25df96947ad2d3eff4bebec334f3a564759fa978f9599bc35e1cac9fa03c3958aa19072b27eb9957f2b3083ef806be5bb48176f7df1a2f3b46a39cf06351b7cbaa25eb0d31c28b1ce7875de3c0db8dc2a39f5d63c5678474edef5df334d4d50ccf9a534bb1d0db5a1bbe706dcb1d22876f3c8de16dde936f6b56a3a47d63db793b0df0979cbea3af8c736ef9031ba6f6a2c74ebd75fa3b8db8dd2a3a75e3afb1eabd75ebcf5dcdb4f3e6ab1e6e1a0b1d63b8da8dbaa3bd7aea36bfcedd19772fffc751b5f0d68e9cedd197736dfc38e95f2ffc748ea6da7afb8ed6ba791a1052c7895a346370a8f15ed6d08d0c71439115ec75ceef0297a42c79f97bac7a1ba4fb8377cef55f97d8f75f79e72f9d78ebd07eedcdb1086386395163c8dc8dd2a3d57af1d791b8fe7728cbc97ffe3c0dc7d5d8e9cee51979f5a3a543f38eab5eb474a97d6f5bfcf9ce00a9382763a4783cebcf9dacbef2942fbd0cc4e9117faccb95f000dff690d4be5879b0199a8cd2223e47d8ff340c7825f59818faa2c7b8fb1fe6847811e0951f63f4d1563dc7d8ff341d7cee8795df83780dea7c10cf8e53deda23eb1f31fa8b1f23ece0c7f1bf1e01534158f91f6707afdd7fa0e07deda3eac7943d115ec7dceff0297a42cc07e5feb1f86f93ee0dff3e055f9d0c7fafbcfb9d075f3afc0de1abdf24f9f77b6863f6601459a01e0078154d0d63f75ffba033c9ef6d0c7cc7ea2c7f1bf1e0153415ebf75fd5e1f7b6508a6afbd7dfe5f01bc4fffdbc223fc7c62f6601459a01e00781547f9a1ac7f8f97e87ebbffee80cf5bb784317b1fa8b1fc6fc78054d056fd024efffafe0e63c331f2f2a27fd8fd9805166807801e05534359ffebff740b2bce3bc3ed2a18818bd459ff1af1bf547faf697bff0befc8404310310a8b3c834235ea9ffaf697be4a103fd0860732f002466680f9f83c07956cffebf9d04d02be9583cbd99340067d04968c0acb2d53beb72026694b418acd054de03cfb05e4ac85a98f47d83a49520fb09483c2dbfe5c79ff7c3b486666a0c2f5ee68e6963f8cb8f0aaebd4d1cd2d668a68e3ff6932f5ca5fcf3f0e98f483ec2d286619987517af734b34e3c28f0eaebd4d3d63ff74ddd2d0fc38f5e866168c308af661f9f11814bd216627de7bcea2bd7b9a71e1d3ee0f11cf8a57bcf59d575ea6a2bef69b3a9ee97ba70bcfb0b1e8fb0d7a5b92686615987517af734d34e3c38f10aebd4d34d457ba5ee9e8c2c7a3ec320a84330f4620457b313cf8ac0a5e90b317f9d3675559a69a91e193ee0f13cf8a57e7553535 0xf7b519d5f74fdd33a113e1a02f7d860e3d1f61e9a5d0788779b13d7c5baec89a79a963613a7662a69d45ebdcd3cd50f143c5aa69e6aeb34d34f353d76eeab3e233e3d1f360fae286316619458ed34c3c30f0ea9a7ac76eb8f74df1e8f9892f9b5bb4d0218da8c308af65cf3e1f0297a42cc4fe5c73a7ac7195e3b94fb83c3f3e295f9d54d3d7f2e2f69b3a98e3d76ed7997d513ee97d65aa67c7a3eb0a4f5cf5e113aa57b18b1b28b3aa3b0db0dc2baf51e2b3aa57f5c7aed4fa1960cb9516578ee46c551c6bdeaed7e6b0f5851721c7a3e634a18d90c7025c59868e2a2f5ee38c769a61b61bb575ea38c7bac71ebc75da9f4318b1b28b1d86d86e151e2bd71ebb67bbcb51f1eadd7c64318b1aa8b6ef22d1d46d46d951dabd71ebade9681b1f356a8cba97c2f8e2c63f81d43e6ae9e6d58eb1da86a19d6c3575f6be1fa0ea85f5a7ea179ce935cb0dfe111f3475a1447a7cdab1c46deb1c4b971297eb438cbbabeb1ddfedfc3447a0cd5de58498e31e3ee8f93d27128f0ce8e3e4bb1c73f857861c71612f3e70b4fd2d3f54c9b3f51ea680dbdcbd04f3d2e307833a0cbed7b4fedef7aa3ecd1f2e0fcfb0b4c9b3407d86a7be2af69f34c0f0df26cfd57b4fedebbe7d879367e82af69fdbdce99011213a6b86f8e1351df155afa99f3f3503eb83e6903ef883ce98d42fe0a67ebbfcaf6f6ff8fd1e53f3f55eded0b2bed79f309faaf6f73f933c38f35edefd40f0eaefe05a4d9fa9a036a7bffaf69fdbdef550e64d0ccef92bef307b4f3bcf8ec9b3415ef567c48faa1af0e3df7ff56be4d9fa8f5d76af69fdbdf9267a0dd823b2cea2bda7cea189ff8c326cfd47a9a09472f6877c3afb5bb56455f583309cd1e80f1864d9a09472d43ee8eeb3c6a9a96f5a30c9b1e97069aed657b365ee7b667c9bdacaf6681f26d7e4daf66994198c326cfd00b76b2bd9a6cd7c619367ea3d57b372f4edd8ba1e07d31864dae6f5ab6dba16531da24a5a7b59cc4fd69367ea683ae95ecdefebba0cff80f9367eabd9a78d7d31864d8f4077f3558ef8f55ba147c7e6be30c9b1ea682a5690d7c619367ea3d4d04a3f5c6bd9bdd06694ef8f5341d71a8541f936682a05cc6244b44fc619367ea3d4d04a3d7b37bfa5bcef8f528f577e4d947add0a02f8f85f97f24cf44eafa104bfa10cbf9267513f2fddf97f3d1e8a2c25fc933d183e30c9b3f51ea68251e53f34ff9fa947a26230c7a94794f33e30c9b1ea68253f378268b58c326ca7a3e3081746ba0ed7c619fa8f528ff28ff1840f8c33f51e9540c8c326cfd47a947ff8c3ca3fc84f3bcc8963335880d65f4450d04694ca45c0d2726496803051a63e538332499265a4f2a13697cbc03cc5a634cffd079b4b4b4c768abcf6ec932d31d8db6a1dbe786deb1f099225c72f88a18bcfa3c265f8b6f749bc356ad4b4cd3330) (branch 11 0xd6fa761e204bee74c89265a7ae9dd231a5bde40c769b8a8b24f7ffd7eeea23d8d78d8abaf9dd3471ac932d3dfd75dbae9dff9f25f2154b19d63e65e0d8d0d0db67fbb36f0dbd3cf9ff84a30c879c478801989078a74a8266a8f629f62c0b76fe0f366998ccead07b1ad097c63c455e7c767ead98f34d69b796f79350edf636f49931bc2331c27f425db3ad450d9ed20f1e27ff9d716dee936bd3d4d6ad5f0bcddd44ffb17de90ec3c409d267fe89fab9579bba6eeb3baf6612def2063b4ddaa59faeeafbaeeea23d8db5ba64c3689bf2bafbdd6f7ff1d2bd71eeabaf9dd275d8558932d9810749be1080231ad7ed3944315fd6324f48be5e01e62d31a20f36698ed1579eddb660423b1b8fa1b3e766de31e8971cbda2862f3e0df65f4b6ed49bc256ad4d233096f8761e184be67488b950875d3afcca9b76c818d1371517bffebef74d1d06bc6c55d7bee9238d7bc3d667657bff3d1fe8648b2a54592a3a91af54ffd7bc3d9527d0c91654a8b25475235ea9ffaf787b2ad7947223a95495af7872cc71d77d0c8f648a8b3847223a95495af599de1371ffd63179a473ec59c23a91af54ffd670f656fd3953247dd7d53592be63b5f47d7e709e912a8aa55670b247c58cc37528ac95fafb5f5a2a6aafeb1c664e12e787e332a5a29e33270d7ea2ff69ec8f58723cc241afa189b68ff6c6dd9b7879ebfdf518443dff1e18066201e25d2a099a93d897d8a02dd3f83cd1a662f3aa41ec63425ed8ed1579eddbf07aa3326b0d96b76c9a86cf9ddbf64c6df331825d32f68a1a3cfc3c689a7e7585b76a4d894f515ab56daf5466774d29ec8fb7e3b0c4897ecb31177af57749dd5f75ac276ed9030d26e952f755dd6769f2f4626dc72619a4df55387af9d7beb325ed7bffeea7be1d6ded3cdc7fd2e14722312a94faf786eb72a71d5962fd3573ea5f8ccafd7d7e3fc8646e75d23f08745a93384f097c4c03c59a61a41e46d317a2af7fdd9c32b4da3133aa17be626da31b09f0cb8a282cf3a0dde5d8b7ffa4dbc93aad5a93a8f8c796e8761bd12e997c44e1edef5ed86afff90317a7e152f5b7aedd7d9ff193133a19693a549d75c7af93c2b3864ebb4fed6f6f7ada0e47c8441f092326fc59c449d30d311a8b2b468c6bd53c27feb27529f1b7b7bdad73cf84d27c4c30d0c2cc34a2cbd19a1a354adaca7c6def876f690f07d348a2a084486e1e27e425830c19a214646bf3e089e12f58598694597a334362a8e359ffef876f73c248bf4d2861661a5165e8cd0d7aa7febdf0edefdd3dfced3d5e007f51700cb78ae3b1b4b5affc6daf5b5c29e35e2c6daf5b4be2d3ff83c57270c6d9e19f073e36f931b5542f0c59c31b7c50dc21261b8e0363ebed085b11bbcbb10bc7399efacbef9ccbda23a47b8fb1f98d19845166907841e1951f269ab1ee3e47d8fdd74ee9 0x85a7f33b69f9e06bef4c5f7c6f08bf8601a6620789447b8fb1f98f598a517ba99aa1e2478a5775135558f71f23f4d375f7ba96bd658328dd8de2a3e57af7ccefd70f08dee5f085e11e210cc4b314a2cd50f143c5aa6a26aeb1f63e7753dd560f0c5a457085e3997e63ef14502a2fd34d4571ff88f30330c8fc2fd34c7ea5c305cba10b4733a67e7d4b8e187b0deb8c4f3e29ff8b179b182a805fc691e385cea79b13966528ceb5135535935b352cc5331ea2cd6cd78f1e3c82a6ae6b26c2b35b353dd5775e2ff36272da4a7a47ec22fe297f179d4afe311353354cc4b314a2cd50f143c6aa6926b26b6b357dd4f75576840fe9590c48cc228b3483c20f12a9a9af6d1dd265c41a4a309757978007d8944d4b312cc528b3543c50f16a9abaf753dd510e27dfb154afe2d718c5fc6e755d7ea51356cc53316a2cd58f163c7aa6beb35bdd57756478af0fcfb17d740d0cc6b31ea2cd78f1e3c82a6c2b3576e826eeb7bafcea7d6eba5ba3f9d740789f703e6c5afe35135735acc5b31ea2cd78f1e3c82a6c2b35bdd5f75e438bf45280d0cc6b31ea2cd78f1e3c82a6c2bdd6f75ee78687ec6868663d9905166c07901e45536359adeebfbb0ceaccfb7c7fbaf82d68c5f3634a06598b002e0078ff4675a2e0afe75f35f4641c30ccda26bcaa1e3ebdd790e3f0528a5c3791ffe7c979ec9979f29e59b29b31e4879354d9d66d3bb20fd0cc93326a2cd98f263ca2a6d2bdd977677e945bd0cc93326a2cd98f263ca2a6d2bdd97766efa1992664d459b31e4c79454da57bb2eecfebf9d31ec951935fca0689b466559965166d26d87941e59536d5eed7bb473e94775e866519955166d47951e59536d5eed3bb5eebd98ff750fb28e9ecad66d26d56f745a87f55bdd0794a87f547d5cfafbecafcd79ecb17baf52892a9c2a9451e5d19db566dbd7f2df368ea26be6dd994f21cbac4798333b71699a69b17fe65acec39f3581625a179f3759b79b8eda3bb29ba9bb3ecc7becd609b1c159baeecad910f50fd33634d7bb2413f56be9a6b96421a1f7d9a3269a6c56acdd77656ea8efcd32d5fafe7700dafbecc21c9a65ab371db451981569a60d6afa3d669df21cd2d362d775b59baeec85fab480c135a86be6dbbada8bf56bfe69bbb526b4fb934ce54cfabec6f91e4859a9e7cad66cbb689b521c97cd4d5dfab9f5cec8cffa90e4967fe549757f2c3cd7afe6dd21ce395cef238cd34d8cda17bb9e7ccbdb6afe773e7d965a69a6c6b36ddd367687b2de43995ab1c669ab59b9ee99abedc4ad3f5fa95a47d3ed7af999a69b19b4eebeb3b7dd37763f5ceac0b60448fd69fa87f564d50648716b399d5c719a69b19b4af74dddab31fe4395733b58f735335bef6c8871bff353fe4f8b1efddbf25fd947b91ee6a7ffbb2c1ebe84dbb23c4a238cd34d8cda4dd67744f8b3)) (branch 14 (branch 13 0x622b9f4cd8d2efd336334cd7afe4638cd34da7cda01778891f5516abf927238cd34da191c4872ae001fd2652e10e65c7ece99966194e0ae05a9a5c5832a033305266598486616bcf9e729a5635cff9f680576dbf504fe0f745afbad10e86e6be0b124ac72fe8833aa47a321d2127764dcd7d3ce66943ca1302328107a415c7431571a67fe9c33da8e7d4e50f81d88088188388937a71288a3519403ed489409bd533562503944a28d66500f2287ad1281ca2cb680e3ad1149bd744373e9aad441c4244751aeca18a3d3094009408945651c8880881883ea359aa1280b44640cd4440268c51620220620fa8bea1a2207a61ea15101103d44f51d1115880883884ea1fa8aea18fb41e47a4efe8e24f2a7da6128400f69da66a04a1107b52d33548abc8a76212224dea68d53ed59bd6335a250f945a28d3bc8c1ebb28d2da2a937afad5a88488f66bed18761ec04a3328f44427511d47335168ac819aa4d0ea2c42750dd46f5211143d20f4caea2fa8f886af7f5d44f511d420b7388d7946446a953f55ece0a72ce92d3ae5c8677ce611f06a9f692b3f510877b9577ebf557d64e173385a1513272b411fa90e93f974cb2ce2cbfa7a4e39db6fc6768e4c431ed43ed4807b549a19a66ad07b58d335a8abc8d7621a21ef46f54461bc1d1acca19f6b4deb99af128aca35146ab286791c3d8651e5b4371d68ca4dec6b56afc4f5448b0289435a38ec3d88943094767c48886887ea2fa90669c4a1ad1990335710c9a2945886ea27a8fea4622c7a91ea9510dd46f7c51155886ea23ba3ea1fa8972fb11af28e6c61553c55ef61c7a6fdf8283c1b889e29a36056699458861e987a75443d668fbe2ea1af8371befcb955014186454bf3caaf9e52e7c45a02cf2d680c4670e5fc192fb4c572bf9e0e50d38310caff9d8b768f3b2218b412fae7cae15df3a99d8e55ab96bfaa5a0e393b221ab41f9d95a7974de7da7be886df179cabb687ea093da87da900f6a9a66ad07b58d335a8abc8d3dad887b43c4d4461bd651ae7daf37b066c44a2b28f451aa79203d865225b47526f65cfb3e7da3512546cb29366ce8dae5285c526f24d110f68788eea2fa9066aed1d90335c9a2945887b43c457513d48f52b11c3d48f54a887b43c43751fd4944557a88ea33a8bea241e9fc875047a9ca23bb921d5219ab66b14588c1eb07ae544756226f722088aea2fa8c23d57f7727dabbdcfe17b97daf73b9219ac66b94588e1eb87af5447d6f722088bbdccf47519d4760f73bb9a6f72fb7dee772bdcbec7b57e43ac23d76519ddc9f6bc1ec08f622a22322419b066c94588e8921ec87b35449d623a23e247a90ea485fb9ba2777b4d37bd7d90cceb35ca2c470f5c3d7aa23eb737eceef7a8e0fd0cceb35ca2c470f5c3d7aa23ebddef51d94393f6877f3a8757802fd6f72fb0f3b46b 0x8321d7b9947b91175afd1b0a90ec7c9ab5f5ca40f6c28d9062c45d7a8ba3661d4bee53fee7b8ffda51b517bb988788b9bdf88bcef4988b57f77310f1177b97dbbb9e5db790edd669d23dc0a1e52e6f72ebb12f1306f7546edf6f0def59be451bf793a3e016d3749be0d6ad44c450b38369d3b0f84253b950a225faa066f6d379033769a7d45897ea7baa289b1eec7be57539d50c4f56262267a9aea77a9b5fdc79edcb569986974deea8ddbede1bdeb37c8a37ef2747c02da6e937c1ad5a8a16706d3a761f084a772a147540cdeda6f2066ed34fa8bd4f75451363dd8f7caea73aa189eac4cff535d4ef53643b9a375d6d7eddbf6f03b6d7c9a66f47be4337ece028bd4f4500f7c3e02ba9d8a0adb687226e272db76eea7fa9efeb6862db6be5d6d3dbbf21de52b8ded280171be169444e337ece028b1391403e00f82a8a1ac4ec4f753fd500bf74f38534ad4a19be66fd4589f1efc7c0545056e9fb7753dd4fadefdbe0e94219bf6701458a01f007c15450d627ba9fea81ca37c1d21a19bf6701458a01f007c15450d7a9fea8290d5e517eafb7f537c0f452bfc123e120b1423e08f86a8a3af54394dbae7d2867059c351628c7c31f1151495ea87aa317d0ce0b386a2c518f863e22a292bd50f547d4ff97d5cfc11f0d1950d7e28c7c1f75da698a0ad7e9f8a0a81f5f8a0af540eb5eb45057aa0f2fe0f17e27fe26e282287e26f2a1ff6bc589b02fd174c55470051626c8786038e38d38e90f11fb8ae86b34d3994c608a323dc06b2ce0605381ca4f70fc1f18e0c1f1dcebb380db06b8e4239793832ec0f9475ed1f2011cbcb596caa1114f155156ce40953339914ca2c53453c554560f8e3e62a29a2a62b2b14d1da2aa2afaa8ea9c85b783e35cda9fb8ebfc8ca1a907c94453454338cce428b1503e40f94a8a78a98aaadcdf0baa6eaa2fcd15f480195cf06283e5e301cbc70d0867219c951629a2a47c61f25515359e714fd54754c2f83140f8d7e77946d4d362860a6719458a61f187c75453d7be7d530bfd7e269062af592997ba7c83431f3318a2cf39ac18a1e3153595bdd43575fbbe61d02a9431f3318a2cd60f183e32a29abd7eeeb32ec0df7fbec6150867199c751629c7c71f21515159acea9baa773edf3f00d01a18f19c65162987c61f1d514f5a7af9d5320ac79eb8e31cb52fb8f58a68a717e9a6a873e9a6b471807dc726be8f240a8bf55beab13e0f9158f83e4962a0b58a907c80114862ae392837caf07cbfaf3f30e4060f9ae22d4f977e5587b8eb179f9882c56c538f8e3e6aa2ae2b6b157159d5387f7f9f3d0c52ce3a8b14e3e38f96a8abaf7f3d53e7b2d9d1cfff42192cc9b516760e6c6a553f35eb3f7b05a258e4326d8a5459f91a91f1d514f5ef677f39519e9ba14bee38b82edfe3bee5aff3042110ce6b39ca2c55c570f963) (branch 15 0xe72a29e2babd56f55647cbfa7979a83baa94339cce7a8b15b15e3e68f9ea8afaf55dd568b4734e4339cce7a8b15e3e78fa0a8b0af55dd57aff3bd08eaa50ce7b3a0a2c580fa03e8aa2c6bd57f560e7bf73ed5f7e950ce7b3a0a2c580fa03e8aa2c6bd57f5619456557d54b355efb92e92fb96e9ee7d62a62ae2bc5fa9deed7ebf4725d4135ff7dcbac55d1cb07cff4543cf63ee856228f744bd45294b15594392a28fa55fac57c58f83e7f83e8fe7b222a2c99d2f07d3008fa8d2ff572b4a62a8df58346546b8ebbf7609cacc3cae32aacadab16916bdec8b68b70fe9a6b74c46be9a6b44ad7e8e99d154b13d76a56afbcacef639ff1555cacddf411b68aac1d7cac76ef65f965d9008f8d7c58f5f2ad7e0a7ab0a6a1fd5f36f0e9e7e6562b29f145a93f573ea4dcadf1223a959fb98b0fa1eb650dcbd1e5e9f76ee11e5c5ab514715516455bab6e7eabcacafe56a7dd5faf2f5a2aa2cab16d9f2dd908d7c5557ebf155517f94312e93cfd65b2b68a38aa5ab3cbd55074062498a38aaafd7eb7f846be28e2a96af554edaaeb47ffd72b5cac8f28f2d4e8a3ad68e5c51805ab5742257ea56914f9b0ff5e7eab9147155165d45562d7aaafae5f00b98448d3f50fea2f9d564a50f1cb71ede28e2aa2cab4fd7aac66abdc2568fd1dbde95ff70976e96fecfac4c7e8edd957fa0f216cb00b1ddde399765384fc56451c554594581f3eff7228e2c80f8a3ff70ecac1af172fdf147165ffe05fa224628d544c39dd5fc51c597ff8df52b3bef4afb84f91d4acebf670570e0fb712eb8b1cb1394b3ad38b2d5256717f94e0671c1817b9f3c323e62c2da8fcf68558026d5923f94b5a5bcf5beb47322a39babe7dd715ab6fd455a3aaa21ec356df62e7ecb443da6adb991ca5ccae48fb3d40defdece5d0f50a28555fedb8e85d41d2d077bf7c32b9fcaef9fb81f2f756779fbcd45bc5cc5dc5e33b8257425723ef895d095ce57888ba8b98bd67744add9e08b75162de2ea2e62efabf9f001f7c7e0545bc5d45cf5793e0158b78bb8beeaf7abf21ebf9af68e74e59638e23ee72f75d8ba8bc37de1f7e8f03ef09bf133c687de4fcae9ef810fca5bf80526fc15ab51753e00cf05fc08ec3f309f8167e0088bcefc159e212bab5fe40cefc5d27f045162ea2f3bf03efc1a2fc7dc1f7d5175df80f7e0117f58baeafbbf02eaf1cb73436cfc8fb5491f71f779d3ddf71c58b17517917e3ee0fbea8ba8bfac5f75796ff71bc2fa50c7eced28b1743ed0fb8a8bcaf5ffababed654c17eeb8f9fba7bb558ff174e7d5f3ffa8fb5ee4ed1eee14e465799ed17e76aa5f8ffe8c1f4ced45d6574af9da63ff23ee386fbc85c77f2e6e657d58bc8be8bfbdc5c6f0bead791e63abaacdc3ecc7f3f6ab17477d47daf7165a97239c7f2f57d5afdaaee37e5fdafab91ce3ff7b5502ec9bf 0xa25a271c8e71feb693bf75ee053705fa05fb8b4738ff1746acfcf9fd5ab7fea1d8ff6ff1346f31472df768df719de451df79783f016d5749bf0d6ad47fb7f8969f016786d78761f884af33f01477e00cee5aaf20672d35fa99df8ff6ff115d5f77e051563e58fbca8ff6ff10dd5d77e0317d5eee3abceaacf3ff701110b8cc2ddde11ea0543396ced28b1743ed0fb8a8bcacdc4447557d5d5ea956feef1fb141def3f443350ce5a8b1563e58fb4a8baacd57511d55b969ebe24e7dba7e1dde5251b41e2953555eba2bcae7d6f78fd1b69e7d8acadc8f50088c414f6b1c42c59aa88888c1ea07ac54d544657a8873ef7fa4534a198a66a1458881ea07ac544657baaea205b56dfbacbfbb7c77edfafe3c5787cfa8465102fd5cfaf97fe6a878af0dc769723a56be43a8f5a3a540fab9f5ca21db9cbf6e6c8f86e474af5d2e5afdd797dfe7e8d438088feef23fc749aaf15d8e99d551ac8feafeef23fd346bfbbcbde3f57bc7ebbbc35df79f72c8f9bd4b9bdb862806fb58006a2b625d9dc1f790cf033c2a2c55c56f57d3e023e68fbca8abeaf22fab12f175df80755bcbb7f37cb02d570dad339a3ed219dc677945eaea2f87da1f795d56c5f562adaeaf3aba23e5d1cdea90fbb47ddca6d48fb219de6781459f001f807e154f80d62ea2f3abeefc005fea9171dab5d56e31b523ec867699dc5162f07dc1f79517d5eaebabcc1476baa4a7ed48fb75486fb9e7dde23f07538fb78838b17d3e003f00fc2a8be9f01af7e00e7da7ce949c867799e05167c007e01f8553e035eafbbf00168ef5a7ce8866fd9e05167c007e01f8553e035ea7fbf001effc3e7f0233f0017eae7d7cbff13e3dff86e535a9c7de0fa8befde1acf80e7e00d797f07b5f48717913e1fb917994ffabe9a69f145a37fb2cd0047e0a43396ca5da0c5c043b7a5ac113f4afefd7fc2d014866fc5e7bc62a1fbc82a17fca83de639082967c127c167c187e51f9953e073e093e0d59f03efc148fc7f4a2f7f6210cf233caa2cf828fca3f32a7c1abdf8277e0a2db3cbb2deebbe864b33c8a2cf820fc83f2aa7c16bd67efc11cf7d2d6cf79550c966791459f041f907e554f82d7acfdf8239fd543a8b583ec864b3390a2c540f903f22a7c12bd67eaa05b5f4d8e7e06396f769e7e4232a8fa6916be1b955be9a9df5f0dd2ffd2ec671cb7d4523e434ed2b3b3e055af90f7be95ff1cf81567c0c3f5a7c0aa07d7eb7a1403e7c0aae79d3e047545a30274f81540fafd40f9f02ae57c6fbdf496b3e055ba3cbb7ac117dfe4bc8fc7d58ba6bd1eedd6733f03fcfc0e7c0a33fabc872e1756c1bb3e05967f694aa3aded53eebbe17d1e3d7e7ef20bcfe5a4fbccd1cb65cf04f81dfbfe7dee7cfb5679e47cc680cd1dffe7a4369c597fd075ee7cf0c3701fa7fc5e5f52c81fac237ec1487dbd5c539f85)))) (branch 24 (branch 20 (branch 18 (branch 17 0x7aff60d7d5d5cd39f85202473767b27abb4354f2fa96a43fcfc29f7b8bcfef445ccf8733dccf828b3e1b1713e203f80fe2a9f0b9f0d8b89f11acf8645ccf87f7e1ddf881f767fbeee5f5b82b4cf60fda8be03ccc9d67b945efc367c387ed1fb953e17df864f8756ed9e69f0bef03bf0d5bcdce80436c43eb6a5b33d83f6a19ee67bd45efc367c3c7ed1fbd52da7c2fbf0c9f0face077e1ddf8697c5a90db7acbfeb433d8cf6a8b3e1a3f68fdca9f0b9f0eaf7e19df869dee11fac8fd8867b59ee5167c387ee1fbd53e173e193e1f5efc37bf0e67afc037ec37edcdb567c327c37c56abe778b547d700ae2bfbee167c2cb9f859de2d4b45b77dc2cf85d6fbc51cb4de7debbe064e2a08675fbd995ce780473bcded313d6f775cd8d05fda353e19380cf70fde8bdb3eccf833e2a2cf8677e1f3e223f78fe2a9f0b9f0c9adefc3a7c46b3e173816c07dbbf10efc3c2feee806993a3c6a2f6c2067ad9ec517bad9f0c1e347ec577813e195b60083bf0beeb79a77e94331acf5a8b3e163f58fd8a9f0caf75bdf85e0feeead8167774438d41afafef5c4415fb1c8bdb0819ec67b9459f0e1fb87ef54d74f87d6d8020efc33bf0e33d0cc733d8a2cf860fd83f72a7c3abdd777e1983fbbab6059ddd60f0e9a4314fb1c2b5e677741947ec1fb953e1d5b60083bf0ca7d0c9a67b1459f0c1fb07ee54f8757ac0efc30bf5cfc2cc0b05b688011b4bf52f9f4d0a2d358c0a7c516ae0ae7d2e57daa7eb7b994915c7e9a1420dc700e6f679f7b97fdf7f0eea1a9f0eb5cfeecf80fe2867c99f3517bf119f131fc47f354f875fbbf7efc427c4ebdf8977e22bf4df694f0bbbae5f734cf80fe28bdb11999667c945efc467c487f11fc95df884f8957bb6efc44ef01a66587f0433e2cf928bdf884f890fe03f92bbb69f12af7e23df8872e5bc3433e0cf8a8b3e223f88fe4a9f12af7e21df88da52253caaa9bda7a10828fe03f8aa7c46bdf8853e867c19f15167c447f11fc953e255efc43bf1173eed074bd478d4a198867c1459f101fc07f154f88d7ba8efc433b6b572ff2e20aa58aa1e5919d457e6dbc368beaa8f115fad19637cec1df82c4a4d45fc1dfeefc179b11eb8f82971f11571f2421f7ccab8fa60aa27c4d9f367d5459f151fd47f654f884f8a4f8b567c4bbf13efc556f3ef80a077c0d7e59f873f7b9177af933e6cfa28b3e283fa0feaa9f109f129f0e9f15af7e27df8a1de052867b99f05167c407f01fc953e255efc3bbf103beeb4888bbd0e30d311a8b2b468c7ee54f8757b7bdad0bd0c34c46a2cad1a31fb953e1d5edef6b7be0005eb82d7e10e2861661a5165e8cd0d1aa56d7be1dbd7282cb52861a623516568d18fdca9f0eaf6f7b5ab50680a50c46cf728b3e1c3f70fe0a9f10af6b7bf0e5f4747b908a50cf833e4a2cf890fe43f9aa7c4ebdf8877e 0x24e7bf7c2fe215b8d50cf833e4a2cf890fe43f9aa7c4ebdf8877e24e7db6e914947f01fc953e255efc428f877e017f007ebbf007ff83c24014f8a2ffa3df7cab9f800018055569599e0fc018a701803a87e71d5be52969cf6820abeb60af80604ffaaf5ff9f55017e7e2667cf8007eb393e00e53eb2de63407d3fbb5e6e4543edc00000ab2023902d37b991f7ef02ce04106106b04100138d2d7b9f3c373bf05e7f9d21b41b9cff4a430017ecab8adc07bebf16b3e1243f60ed0420bac125cd792f7ef07322eae0aa00ee5d1060fb1df57507df851ade1c5e6f5054868c08b77b8df9f523ab79f169591713e14cfb89f8b33f13e2ca13f162cf8b45c4f8c0ff027e2c3fccf8b2bbf099f169593e335ead67c5a2e27c2bbf17efc60f91790f61651afa8527b55ae7cf44f8533eecfc28b1713e153e303f50ff0af9f18ac5c5df3cddf8bf7e142de9102a30916a8eadd9d867a9459f0a1fa87f754f8bd7ab8efc287d8f285f55ff57c5acf84dae7cf4756ecfbb3f0a2cf8c0ff03fca859f19af56bdf8bf7e305fb5cc8fd49fa9df16a43f7711d5bb3f0cfca8b3e2f3e323fb8ff2a9f19af56bdf8c77e2f9f852d73bb98cb7c5aa3ab767a99f75167c5c7f71fe153e315efc2bbf17f8b57deaf796f5eadd9f74dbb3f1cff9c0a5e90b3f5f9f8cd67c607f84fb83fcf3fed5f9f8dcf8cd7f3f0acfc6bbf17efc63d7fd48afe7e153e1547de7c2971ea5567c281fa9615460a702542fc5676a43398cfc28b3e303fc0ff2a9f19addf043aacefc61ca2bbb5219cc67e1459f181fe07f954f8cd7aacefc602f43398cfc28b3e303fc0ff2a9f19af559df8c1d7d79bdf2aaaafed56b991f2fd7ed7376feb74e1310d5fc5aafd62a9ee81fabf3f0abeff3d1d5bcebdd23d4c2ece628b1583e60fb2a94e8b9af56b3afda4eab396b3e2d67c257ebc8cbd28eade53995ece628b1583e60fb2aefc265245cd7ab5ed3baac5be2d51d5bb2bd85d4594832e3e62a2b2bda77690bf4d42f8b59f094756ecaf617516520cb8f98aefc262b2bd5af69dda4cf5cef432b195ea2ca70ebc65d5292bdebf69d4563eaf6174dbb399cfd9c0a5e90b3d5f95cd62b07cc4fb83ecf3fe15f9f8c45cd7f34ecfc2bb49d567d7c75ffdd02d5af85f4d4ae18b1c5f01fe5fe2d7ba07253b34eff8b5e5aff8b59f0907801454d908e84cb9bcc199d011f302ce83bb44756f341192dd5f6650b3b2a2cd045645c8fb23f52bbf099f0aaf56b341159d64eae4d687e2d4879818bdda23ab78acb751033b2cf528b3e143f50ff0a9f18ac567573df85197c5b98ddd6fc5a90c2ae31b7ad9a07d8df796f9e2d7ab79c5673136ececf3fab0297a42cfc7e7e1558b91f653ee0fd5cff957e7e333e155fcf173adcfc62717aaceae79a17c871bdda219cc6765458b91f647ea54f85566b7aaceae4904d) (branch 19 0xa52185766945890e34903bb47dccfab3b29b767ab9ff1814bd2167e7f3f18acf850fd49f707f8e7fd2bf3f1a9f18afe75b95667e3335bd5cf7e140f1b473087b2867a99f85167c607f81fe553e3358b9efc2bbf18eed3ac0073409b435f5783fc0a47f9cfc63bb444f8c5ba8819f867e9459f1a1fe87fb54f8dd67c67bf18efc6b9bf177dfb87457219f967e9459f1a1fe87fb54f8dd7bf19efc6b07f75d7ae7fbbae33c5eed116eb631ab31ca2cd70f1c3fcaa7c66bd75eeb8904da2290d5f16bdda169fafd4229ab5f8b59f095fc765800f29747f293457560be4a94756f35d368cd533f352cf8c8ff2275c3fd4d72bbf099ae9479f1aaf56b35d3697307eba8aefc67989790e383eac2943354cfcd4b3e323fc89d70ff535ca9ae9f1aacd75cc049d4577e320f55e2a19f967e9459f1a1fe87fb54f8dd7bf19efc6bab07efc8a6790fe83eac2944f8d33f4cfda8b3e363fd8ff8a9f1cadcc049df8d77e361fad4a1928cfd28b3e343fd0ff6a9f1baf661df8d67aeaf589f150c9465628b3ae3ac1fe953e355ecc3bd7eac1057e9440a18a0eb3e2d487f41ad7d138684d6af8af56f3e356b7fd59fb13f1a67f27c69427e3459f1a9f1c1ff04fc687fd9f1a54f8d4f8ed67c6bbf1befc717ff7f16b7bdf091d5bda4244999d66c1458901ec07d7545bd7bbdea40eb65976b64ea3d7142551c51dda32c95f8b58cbcb43e43761dcb78dd58528bfc1298a199da96e812a6f461c4b28f3b19551966f6b197bf8ed00bc843874a18a199da966f479d13407b09415284485650efe3bbdbb3a02f21b10e94303b1428b3f03503ceaa6f6b2cfb43bf80fee5ae092181d8a1459f81a81e75537b5ed0efe2e5a263caaaff7e297657f3bf14061fe27b98ff7e22f9415125a7e187d99d5166f479d1ec1512159f8ecb777ab7c4f210c3ec50a2cfc0d40f3aa9bdaf65bbf8e53fe86286675459bd1e747b0544857bf8eef42be92b4d965d4eb62b8e59a398af2d3f53be27bfaa14321d940a2c621d00d42a7e2bde93ac417f5428643b281458c43a01a854fc57bd2758afe170f417da88808643b281458c43a01a854fc57bd27588cf4321d940a2c621d00d42a7e2bde93ac5d50a0cf4321d940a2c621d00d42a7e2bde93ac4470fe865031428b3f03503ceaa6f6bd62efe16b91be2572d293ebf41e860161f5164b0cf8d42a7e2bd91ecb1de860161f5164b0cf8d42a7e2bd91ecb669dfdf895fc49feefc4a80282b0ffc5acf8490a830c15f6756cd38cacfc4de9f28f5fcef55f808f60b60acdec482df3e135ba665574d49f0917ef7f504157ebf7fe4cfe3c9faf85f16a060a8bf16b539cf8b5adaa511f16a432a6565305faffd4c4780b0544acf84afcca8329cacd3940180496cf5e4b15555a5346a04d36b29bdfc3e99a879a4edc10b493e18b4d39abb70153a8a 0xba43beff3de5af98b1853765f37f16b3e2a465c5b40892d0a28bb509ae6bc97bf782d6aee034dd410419e51da2f577df519573f3485ea13b4e9492d53f03baba3c0b09a41de26c92915df8aca49eaaf77fdf8aca49f8ed143f9f15bb53ff759e7f6de865d32f1457153d43bc1a25392b2bdf8af68bdf50b7f94551753e2a5e5bcf9bfe6442a18998a145ea12564fc0d10d42a7e2bdb576b16bf4dcc6a28df22a95d958af9bf9585cfa4bf2b2a17cdfa3b6f4328d89945ea125a86986a153f15efa7b6acfa8ebfddcc6651f8afaf2b3d48faabe6fe7a4b9f497e7a6aeac285e75dfd6a06385305089b665cc604b7dfbe22218df9bf9f1523a3b5e893faf48eefe7a594acbc517a849ea1de0c22a5fd7bbfefc567a7b6fefa9cbd9a19451cdfa3bbf652b2f145ea127a8778308a97f5edbfbeaa2966fdf5e30226dd89b9d46052f4858a7de4267f15ea125a86993ee0d473ab57e7f73f15fcfab3f9edff6d43bcfa79c22337e5fa4ef9ea3be6fe2d51ddfb0231328bd424b50d30d42a7e2bddff6ffb6a74bf37f577eb4049bf8b5bd1891f26eefd8a136ec53ceaf0297a42c5def2133fbaf5093f23529f706af9f06afce8e7eebef6ff36acffbbbfefe3bf933e6fe2d5cebd218998a145ea127e06a06a553f35eeffb6aefe337e15f4b731aedf7265853e6fe2d67c55c234d5efc57e972bff577faf53a53be6fe2d67c55f140bdef8ab1423ab59d2b0a5fc562518a53a728bd42769d3f13f2350352aefc567e6bddff7e2bde97bf8352975e82d17337e8628629517a849f91a91ab54fdd7bf8efe685137f3e2a46a50f95b1726dd8eb9f07814bd21664fde4267f39d1d7a849f98f43529f706eb9f06afce8e3d57def8ae7f79d9f7e2bdff77f2e844f580c53f37f3e2ae04157bbf77dc72bf16ae199e967e4d4a7cdfc5acf8a9e5374edb89bd74b3382b82dd3a3a01ab74f2eeed2d9fcaeac91ddfcfccfdcff31589fcb1d4fca8bd42769d3f31e86e878354fccd1d7bbfefc567e67fbbfbebd39f37f16a7cad13f6c56c74a2f5091e86e878354d1d7bbfefefaf4b7a18ad8e9458f43743c1aa68ebdfdf5e9df4315b1d28b1e86e878354d1d7bfbebd2d42b7ce99834dbb31dcf93c0a5e90b33bf9d9d66b878e4fb83c9f3e855f940cd9d7f2f59def747dd779555e675f37f3e2a7b0774efb1ceac91ddfb31ccc9a8bd424d1cd98f263ceaa6f6bdf8acd1f75ddd98bf37e8660d98e517a849ae1e3879354d9d7ba3eeb89b6ae6377e33f37f3e2a4710292fb077a39a07d83eefd98e4dbb327cf9dc0a5e90b343ef2132d677b5ea12353663c9a7dc1e779f44afca0a6f6bef7c572d6747940f7e2b1aeebbbb332eb928889f153d6ee0aef564fb06cc726dd993e7cee052f4859a1fcef6b3663c9a7dc1e779f44afca0a6f6bef7c5735d9d1e503df8acaeeebbbb)) (branch 22 (branch 21 0x3ecc0f4a022c8bf37f16ab2d5eefede6e37fd4533e6fe2d67c5796df3303ce6f9f3bace8eeffab595d1e5954cc1d4bd424ae9a31e0ee8f703878e4d915df8acd757bbfefc5657479ef3dd1b9f37f16a19f552272caa65ba8bd424ae1db8f06a9a3af77fde7b5cb7cdfa1954cb7517a8495c3b71e0d53475ef3daebfdf505f9f15adff2e37f7e2b3e2a0eabe7c55f5b97ace862b62ca967f06b2e8f72647834d915df8acd1d7bf1595ddfdf7f94b84b2dcf2bf9bf9f15bf8ae3e9efd1ddfda03f1a1616faf7264e660d3a727d2aae8f781af9bc14cc77509da777a5b427e33463afba3dc0ebe6e090ea9364aabbf15bf8ae3f39af7e2b7f15c7fbfced3b96abe6fe7c56f55e323bbf657b1628bd425ce48b4fe0c88d62a7f2bdf8af69dd9c17e6fd0caf611517a84938322358a9fcaf69dd9c73d0caf6115164e0c88d62a7f2bda7767075ffcc45199c2f99f29c15cccbb5bd7517f8a075ff37fce0919990febe117e538d6bfe7c579815b2cb35abbcaeb3a192ccbba96d7c4e8ca3bbba3dc991914d915df8ac9caf7e2b267acfd6517d0c9665da8b194776304a9335eb3f595cf43259976a2c651dd8c12a4cd7acfd65579867cf8a91cb0a865db0154b26460ae8f7264645364577e2b272bdf8ac67eb2f666daa3cc2d7b4d6447cdfc5acf8a91cb1c2e043ebb39fe0853c443096af7e2b19e32c9c17e6fcf4b1d736a7d769fc2bbf0aac678cb7f18db8efadf8d3fbf0a73e2d7965ab19fe7c57bf159f153596f3b0135fafb9f5b5323ebbf9f169495efc5bb494fcf7eab7d48c8ff292aca38c97c5acf8ad5c17e345ee83bf9eccf382bb3b81c8a5ca7333f16b3e2ae559621e6d55efc56598bf16af814fddefea8d1e364f7e2b59333c61df965dbcf8122b266ffa81fcb3efc55cfb5ad91a3aa2de865d85fa85f517ceefc54e9f15f70c8d572d32c7e7c6a7ee355efc6bbfb168051aeb02ae51351aaadf5f9f15f44f7f3672723297de5cf75b458cf8a9c89efcfda2521287233e7f71a947a2366fe2d67c267c56779b9645bc402766f77fdefc070a55eb40a8bd2c3bf77f529adda2f4f0ee620a9e6595d70e238cf2d353116e10eef6ff96ed1d9a5bb743b8652ba808535902e075c2432dd65cf81516c18772bdf15ba38a5701b00a63873dbc09a70c2f25a393b1cc14f59a1921d492dd121dda7b7eb600caf2d4d62cb720c3bf74dd960cb96715aa6f73e798e00d1cd3dbf70c396c1803a695aa5fb53e5be71217fbc8d797fef237f3e5bf87c9284e1e9bff6b3d8f75fde433dd0f7efde433ce6f6b9afff790dd4375cfbf0cef5fbfb8cf3ca39bf8de4d9bf8b59f099f159df19cbd93d41f577d67adbed97acc8abef226df6cf7b717acc88c2689e8de6fe7c5677dda7cfaf7e2bdef17e379362d677c67eb0d7adfbdee5d3128958dea8f8deb9a61ada7 0xc6f26c5ac67af5b9df1bd4ebb22e63140f8debd6ed5f8afb315c74cf8de2d633f586bd6f99042b902e632e2cfe37af5bfc6f547c6f5eb7cd91e17c778cfe7acfe379dfd61af5b9df1bd7adc2f8dea5710d7c6f26cefeb0d7adfbdf9b20ef8de4d8cbd61af5b856d95a819d0890be3796eaf5b9973bad40cedec2e637c6f3beb44346f3bea77c6f26cf84cef8cfcf1cb8b3eb397acfd71af7e132766b1df1bc9b37f3bc0eb8d45f8de77d40f8de4deb8d7e379366fe2d677d6a651693771da3cd0142b7c4a0846f37f16b5ad0466be3f1e25f1bc9b37f3bc0a937173183fa9517ed7d99af8de4d9bfeb8d734776ed773183fad1151bcdfc67eb8d4bf1bc9ae84004d22d99731bc11c42f9e49fe71e7beb8f56ae18ecda99f3651cdceb8f56a07cd8f5c5abb137667cddc9875c49f9abeb8ff5c62d4d64be379366fe7c557128b341f5475eb7eeffbf15930a292379bf8b59f09ea8ebddff7e1265f6d28251bc5acf84d6b4159f04365fe379366fe2d67c56bd6fddf87f37f5f8deaedf5ae6307f517e37a81f1bc9b37f5eb7cd2357c4b98c1fd45fa8bf1bd4a63a08a3f9ba94b3e19d51f7e133e1267c6f37f16b3bfbf02af5bf77fd5af7bdcf8de6fe2d67c5677d7ab55aeda5d9af8de2d67c56a1fc5ad49f8de2d67c26bd5ab9f1bc5ad567435be379f099f15af7e2a8f8debe07c6f37f16b5eb7eefc5f8deae7c6f527e68a2ce2c7bf1517e6de75fbf1577e2d27c55df8de4d9bf9f099f152f59ebd6fdf84f7e2ab7c6f3e133e2a057adfbf093aec9976cc3429c101696becc77c6f3e133e2b3bebd6fdf8afc6f50aff52ed7ed417e3ace95176779a9ab98a51151bd5cf8dea50fe7c545b7abf96d21c59c435f1bc9b37f16b3e2b3be33f5aaf5bf77fdf8af7bdcf8de2d66556f8dea499f1bc5ad4bf1bd43faf2c67c6f3e2b3bfad57adfbf15f8dea15f065d82f8de4d9df2dd5eb7ef787f516efeb45b0bf1bc5ad7addcbf8bd68b632d8e5d80be9a0bf1bd5cf8deb26adf1bd66fcbf1bc9b37f16b3e133e2b3be33d7bbfead7bf09efc556a222379f098cfd71ef96aed1271bc9b197ae35ce5cefa83a88c9f0d96477cb9b1cb1df1bcf8ac67ea8fbe5a9e9cf8de6fe5bbaa3ab5f1bf5475cd9371d45b65017cda49877ca00544846f3bfbf02ef96a2fc6fdf8155aa25237efc0ab747a0ca2723cf7ca5f8cc89689e9a894233fbd3a793af271e67f8cc8968cfde1f8cc89689e8cfd4dfc4b44f4d475784fc664d47bb7d571cbfd1f19912d13d351287d11f19face7512319facf9b1d677fc97cee46f26cdfc5acf84cf8acef9e59d9f3b926cf8acef9e5e596f8de2d67c26796760a17cdfc5acec0c5a42b5b217e6fe2d67c243f251f16b44fc6f19a8f8de6fe2d4503e765207cdfcec0e7955f3e125b4b5cc60809d937e17cee49b3e133e2b3cb3b0cf7b) (branch 23 0xe2467cee49b3b3fe4d26d41731be773e7724d9f0932fd09f3b926cf8481f3b926cec6adcae6328c58b2698eb461409f098b533e772379366fe7c5677cec24af4893f3b926cdffbcdae7cee49b37eb3b7ffb98df3b9f3b926cdfcf8a937784a22e7726fe7c551f3b91bc9be05de6e637cee28938b37f3e120e63e772379366fe2d677bae39f1bcdfc5afc5abbf3b937f16a55be7726fe2d67c56779d9679df7f130735f3b91bc9b16b3e133e2b3cae7c6f16b3cab7c5af9df3b91bcf84cf8a857da976b98d005d193fe773e7715f3b926cdfc5acf84cf8acf2d12d26cf2874dd36edfd13f3b926cdfcf2fbca4a28a7724d9bf8b59e500314515c33e7726fc0ff8b5b66d13e127a9cfab29bf82f9f6aaf3c9ba6c8fb8a2d2b2a9b5479ee199f418492fd317d791fb95b8e16aaf3ee9b23fdf8a134df5e47efe0d23f6aaf3ee9b23e2a1ca5ca43e6a93d596a8c9c8ec09169a6f51e7ddd9384d017bcc9d69bc26e9be7b57f07f3c8ec62a1c0a6f0d6cdaaddd93ca6b57d77fc1da80b2c12fdb0474de04558a700283bb76d5193b57f05f3c8c0d0126a6534f06bf47e3765f3e535d6a96afa9ff9f006afaeffdfc0e1d08e616a8a4dee7cbbf2bfe4b575d0ef6caffdd37ce75abbf7fed51e7928bdf79ed5db3fed0a120e68aeca8014e5a9167c4c22557787fefd0ffa9d715ee2d4cb9c25ab657fefd0ffba18a7134def247ce74ea6fe115bd18e76915d6a9b917fdabb37fe534976975aa7e53631cf82904bcee734c07efd33cb4f4bad4636558eb3352231b29d95aa2a7d79651d60eb549d52cb594d4d8d3ebd3e6b33cb4eeb518d9563accd488c6ca7656a8a9f5e5947583ad52754b2d65353634faf4fafccb4ca71d5a1958cad5153aa5947563ad526c72cb594d4fae9d5ec99fa5d7d4f58c677d34d5afaa026bebf50bce76534aa1ccd53a684fd3217ba6e9e8ab7d586eb59608a2c5eb28ed4b75526edab56a5b32daeca761db89b2e6d909de195b75640cab04b35153ea4eba543ab1d8293eba76d3aaa9b1a7654ea3bdd374f455beac375acb045162f59476a5f376d5ab52d996d7653b0edc4d9736c804bc32b6eac8195622cd4504ea04ae950eac760a04eb825b4eaa82318259412a3d4fe8655b2b1459d71d60eb552cb54ea4faf455a19580a6ecade7b0c0a05e9097f3d559651d682bb83b0e7b157e6ce75578974fae9d95af28eb075aa965aa7d7cb1ba185f4bf53b4cac1d6a1960cb15153b2cb31d68ec549f5e59d631a7d49d9696bca3a71d62a75ea9b1d3485e772d3b4cac1d6a1960cb15153b2cb31d68ec549f5e59d631a7d49d95af28e9c758a9d7aa6c6bf4e0282f2b5f494dd67bf56f2d80482fd47620aee0ed79ed95f9b2e6da5965e2bc4ba76613a1d27d5be8658829bb2d79edb02817a425fcdb565e076a0aee0edb9edd5f9ae96d5e 0x25d3b34ef14ac1fa1962cb55165e076a3b654b6aa7669de29f432c596aa2cbc0ed476ca96d54ecd3bc53e8658b2d5459781da8ed952daa9d9a778fc1eaf9d7ffa5639fab0e58207621f80fd6ae3f5b11dbac4776b1b03484896d2458058114597e30830ca9e5acbc4b68ca9c8a77f4f9ada986b6cb2112d996ccbb516328eec6055246b2f09db26cb4fb8476ab2196ccbb516328eec6055246b2f09db26ca77a196acb65165b0ed8776a8cb54ef09db17eb83dc339ad5c5996df4fbebbac65faf12e17d34d7eb4b9ed565b1543b6aa76c152e67d065fb987d4cd7d251db0eed5196a9db1de865b32ed458ca3bb1815491aa76c9b2d2d7ac51db0eed5196a9db1de865b32ed458ca3bb1815491aa76c9b2d3e865b029bb2ef9c0e0502f484bf991ac651c202bb83bbe702afcc8c65af12e9db27214fd0199f4a10c8465b28b2d876c3bb5465aa7214eda90afc24896f4321196ca2cb61db0eed5196a9c853b6a6933ce010c8465b28b2d876c3bb5465aa7214ed82bbdbb84b7a1908cb65165b0ed8776a8cb54e429db2fc272db52679c865db00a8b24460461152fea9b2a72262bca77d697160f07d34d34ffd34e0f38ef382ffa43e5bb40412c118021af7023820dc3c043fa5c01f8238b2e031187590fc233e5e6174a25fced305b0654b2fe5186304ce86364e95275389597f3cb2749f693a353e100be10ee60cb22795819822a593a188137e3172fd52fe76ab2fd3f2a73a0610ef010c0cc10a2c9d0c40c5aa76aa9f9539d2dee218198214593a18818b54ed553f2a73a5781efc1915e25e797e7957019559e5a7dc42f863b984224e982182d459da18b18c54a35679539d27da3bdc71c430330428b274310316a9daaa7e54e7415f9de8b0619c3bc8c42e0567cb4e674fc190652e578979e5f3009e59e52a8e186aa7e5329733674830deb38860860b51676862c631528d54e749f69c58188f30cf716062ed9194a766487f4bf50b888c8ca160c516518630635538954d913a353e121942c18a2ca30c60c6aa712a9b227463bd0ca160c516518630635538954d913a32de8650b0628b28c31831aa9c4aa6c89d1a9f28e84631528d54d90cfa4b5a4373d0ca160c516518630635538954d913a3196c52454ac720a01ba03ea1f7e18e3f0dbb321491231d4f29009011671281a3292f2a9469799d2d509c8cbca7c4a7d6923ca302250808b40d18e94654a34bcd53919464f88b1de5fa8c602bb831bce395f9bcce2578974e8de120bf518c05770707ce355f9e24ee578974e8de5fad25cc8bf419e19e14914306b0728b2f231c328a9d2d53914f889de49f590c1ac1ca2cbc8c70ca2a74b504e2025e4ef710c1ac1ca2cbc8c70ca2a74b504e2025e42f710c1ac1ca2cbc8c70ca2a74b54f889de49b56646b1c7869de46390c28c2ca2cf019619754a4ac))) (branch 28 (branch 26 (branch 25 0xbca7d2a7e05fae0f538b6788e2d9e21c62c118607efc3648918e430a30b28b3c065865d5389292a9c8cbca7d2a7e14fc91e51a860e61451674a32832ca9e154e467113bca7d2e7b94b8487f24415228641b06a8b38831a31ca979aa7237da8c54fb89f129f9220a914320d835459c418d18e54bcd5391bed462a7dc4f88edd398606e52b52185f2448e0d0caf60b51676862c635538954e467713a727da32883922475e860b60d51671063463952f354e465393ed27c4a42bee5c9133e48be832a195ec16a2ced0c58c6aa712a9c8cee274e4fb5499e8641b2bd4594e1d78c5aa76aa9f713a72723f49c88c8ff83f08c9e858ea4c23a15a7a259c918c5f244cf2697248abd52cc90fd69e88c4b53eb4f44625bfe9552b4916be7a259c91a43f58ea4272932939aa4308c7eaf3e16b20077366830975a0026ad964dabf2457eec271c0a81abe38c38e9e89dc3c5398b2d3d0b21a59071c10461f1738a118613ca60270c2332b0671f1a5895f36e1c7044984b87184d072a1acb1d3b8c3aa716203d1b909f3bcf902d4bf214127913e480ab8f256989b36841e4ed31402f5d57bf0eca59e496b369e850f949b54c5626d39fc82aea12bdfa1accfecb7f8a4dadad5a94b3fac5b7fa3b0d709fd67fa89e44ed49ff189aff190314025a48ae6259e44ed09fed3ff4fc7170d0aa52a7f94ffb3c954eb13b5a76a9690683cf909f224312312915cc4d2d3c5c34aa9e49592d354ed12d4b18a33cf90a18898908ae625968e2e1a454f24b4553ac9692f8750c33c87d63e45cc90344b4312b13115cc4f2d5c5c34ca9592d12d554ed32d79a50682f499193e862262422b98965a38b869152d154eb25a4c2fd21d43faf12e1866d178348c4b2d1c5c348a968acb4e7c87925fa71ffaf12e5f0fe79256553a54ed04fcf2553a543bf2b2a9da10d7861cf20750e958358ca5638f51ff32047d588414dd88b9d23fab88ae625fcda36e959c5c345ce915f9a5cda252cacaf12e9f925a49f4310029bb10f3a27f57115cc49f9acdba7938b86879d12bf3593c95e25d3a5968faf12e6d07bf210d88bf3e4dba7938b86879d22bf3689e4af12f2b0f21bb7e3ff5e25cbf3d3296bc4ba7e477e52d78974fc886be7a6bc4bf2d1bbefd4a862062122b988a7938b868552df3c954e9656514a8fab10029bb10f3a27f57115cc49f9acdba7938b86879d12bf3593c95e25d3a596827d0c40c424573114f27170d0aa792a9d2cac5bebc4b95df32bf5e25c977ebc4bf2a06be9a4f90b114f27170d0aa792b2b33e9fa690d0c420a6ec45ce91fd5c457312fe6d1b74ace2e1a2e748afcda256578974fc92d2790dd7f8ff5e25c96bd973c5c344a959595e5faac63477ca5af12e9f909faf12e577e7a6a0e8c5f3eb93fba968d5066590c42c444573124a5959c5c344a95f29656553f2 0x4b466e0f0cf79bb94143432f40cd7d789795f27bd60a57b102b33c0275fc5c0287735faca5f58293d2bc53bcfae5faf5a6201a14311312115cc4a9f925a38b868552be4f274b3c954eb25a4bf4d430ce2fd4c17dfae43390cbd62022b988652f170d02a57ca5aa73d3c99b83c3283b9f5c5ea333c77d4be07caf582a4314beb075faf12e1f9c05219818a9cb1eb917cfaf4fee5fbe3e409d753cb6e6224a4a595cc42c44457312494959c5c3be549e95d252b2953f24b466e3eb7c3eb4ee3bcfaf57ef9127a4a32f597c45732fe4a7170ef95252a9cf4f5ade865eb2f88ae65fc94e2e1df2a4a5539e9eb65ef98fd7d59288fafc9e5c5eaa92f17564f32f7e958e3ebea5717f994ac949ebfa6bc4b85f547ac7d7d59284fc9e5c5f178b9419539e7a7877f54564a7d39ae30093d3d79f4f2db8befd7a7d7c8928cbf62022b98864f4a5e2e1deaa4f564a27eb9e4f3ebd30faf8c47e67b329593d25197a0a6ecbee7bf7f57115cc41f9f5edd2538b877dcf7eafcfae4a578974e7a52fd27d7a0ef81df8084151f9f5d67ad88014dd8879d13fab88ae624fcd66dd3c9c5c343ce895f9ac9e4af12f27a7ad3a596865ef927d7f59ebfaf12e8f26aaf93c06678b7ed20f77301c55fc6d84fa197a0a6ecbfe740feae22b9887f34bb74f5f170eff9d02bf34b3d75e25d39e9e4a453160f0cf997d24910be1861d7897faf12ff5e25c0389a5018a6e1c5f5fbdbaf237bf5f876d9c18300c2127835a4ff170ef5527abf3d71b3370787de4eef7e893997bf9f7b6e9ef7170e279efd5f9f5cf7abc4bc9ef95e4b227deaedb93aee2e1def3dfabf3eb93d5e25e7bc389f5a5785cf7ab2333deb16bf5f95e5fff9ef66bce17ddbafa9d4322597a45732fc3764f7170ef5527aa1a7ef4f585f4be890dd44af432f414dd971cf7efeae22b9803deaecfaf6e4eba37e2e1dbf3dc2bf2de57578979ef273d27c713f4caf3eb7466b8bf2bc377e57fd33dea42beecf58bf5e25cf44df2ca43c3c65f95efaa2bc4bceefd7897faf12e43505f003a67a657ce92a9fb27ef7874cf4875e25c9fa657d53f6751486efd33d33a4aa7ef05f56901b5e1cf4caf0ea17d65786b1d49877ce92bc4ba7ef15df95f50fead7d78972fcf4ce92bc4bfd789709afa94cf9e995f54fd9afaf9c67d5d2fd34caf9d2553f7bebc4b93486717e9a93f52422fd3527ea617ebc4bbbf3a4af12e9fbcd7cafaf12e43134ac74963830830ce3037f2e3825890dfcb963b01c1e6ebb8b149ce87776ac73a8a56a43208a9364b72d519e7d6efd717770cfd7ad4ae65f8c067d6f81f12583c8ae6104e7e4de2e18095ca95c9fae4fd65746f27a71c6c17e974ddb82a4beb8377acbf055d4007a7860c1524d8fad5a93583ee78ec320267b335f5ea7c7c49603049f22b98013f5a6d938f8b877ea4dba7367a) (branch 27 0xea9d749e93f9b9af65bf170ee151bd65717ebf5e25e9f3eb73eb83ebd3ebf6a573000c1be1fc4961022b987d3e38d9c5c306a4e7e71d65746f27a7ae4d92c3b7fe7b8fcb774be5ff596a5695cb2cfd6eb79f5c5b781d74dde82a4bebf360180c157503de9f1900549367eb56a370e4b30fdcf9d86804cfe659f004db3892c2009348ae60f4f8d3a58d9c5c306a4fd69cb4e3ac6e1a73d27e4d5fb833e96997a3bf7c03892c06457307a7eb9c7c5c3bf5273d3d7593f268ef7d717e8cfafc02fc9e3307d37700fe91735df6c101f2db93e477a7d7f4bf007e061be1f27f892c2045730fc6ce2e19054f5c6cac9e9eb93f38e4d92d9e43f21bd21bf6980060df0fe24b08115cc3e9f1c6ce2e1835273f38eb27a7ae4d92c2fbebde24b2fc8ae6009ebe2e1dfaa7aeb27a4fb2f7c302a1fd34d436b07d2b49e518d7acb06e0a4fbf5edc901bebfe24b00115cc0727f8b8601527a993f59eb9c65fa6ae38497e9a92cbdf030578976b07b5279a0e9157ef41dffd2f80712580c8ae60f9c7c5c306a9c7593f26ddc4dc1f4b8e125fa6e480ea1fd7ebc4b99f5e25cbe8b92036003bd7725b50f0c9e606e678dfe3f64ae08384acb666d6ee02dc902ce3936361f03fc324847a773e202d6e4816360ab3a0bae585f5dc96d694e4d5afa8321ebb92dab82b95faf12eefe192e3e3f5b920592d9aecb62dfcc41f8fd636496a5dfaa0ef3e202b9f96caf12e487ee55029debb92dad2e535faf12ff5e25ce77d7725b5a9df5e25c93bf0c92120b229ac6c17d393577df10156c182bc4bc6c5bdf10ac6ca5c3beab1c723e916bce42b1b29589fabbf5e2e0feaefd69591c5cd52b062f29019ff5ddcdae1b8593fce824fddc05afe69733ff5fc372d52ddb989cf97d77736b86e219093ff9b73d3f4ade8be1922f5939f3e9057e1b8593e5b96827ccfac5fa96e6119cd2bc55f9157aeee6d4595d5affd7e916a4d2197d77736a2fd348394f1467c02d4f20578ab8428cf905fa97c0bbbc9ccc0f4a7e1ba4fae10a96a6b3c8b12a14c50ae28930687f0dc517ea4dae32336895f86ee7488cda0b4e6dc5fc37539983b7eac7eeee759294faeee6d4595cbf7954eba7ab36e77d6abf5e66dd486a2dd1f0f4e7e958a84e7d7c92bc5930a4c2dd931f09cff94739ca93d6f95d27e362d486b7ce670fca5f9594abe7327e36796fa30f8d9f83d56cdc2fe90e90d7e2e90c5c070a70a1b977178fa45c38514541c613486294e173c240566fcd5013e7c8a97e4a1dddc31b4c05dc0359f27e24b14115cc533f1c5c350a9699f8acac96996a0e5ae7e4f91790a5214d769e0c853b4c50352f9571258ac8ae62c4ff33f7c5c352a96a96b4ff13f3596996a165ae7ea7f05fbf6d65a6251a67c9f892c50457314a76a9f8e2e1a65276996aaf1ed2d73f34f9f2514f930a7c9c53e502be5 0x3c4962a22b98ae7eb8b86a952d73f13f5596996a9f99fbbf687acd672a2625f0c0a87f573e9a6a760f680696bf612cb4b4afe3db95286b521e7d8ec287a4ef3e4c29f2716ed504376b821698a06a5f2ae24b15915cc589fe67ef8b86a549fe27e6b2d52d7fc7b4fd4fe2d69a9110ed33395ca989f0df93be51c4962922b98aa7e78b86a552d73f359f89fac1e071ecb521ad7c0922a43c1eabb807486e2d7c1019acebbe7c9c53e51483521d21dc901bf2a0c07cac317892c58457316cfccfe7170d62a7e27f2b2d73f21cfd4fdcfee6943fba5977001a7bba0aaeecac07ca3892c524573154fcf170d4aa7e6b7ec0596be3da7e27eafd982fb8f9471258a48ae62a9f9e2e1a954fcd67e27e9cbbe9376577801be5159f83e51f517e9a6b726e8de7f1e022a77cbe5c572ab2f9600338f570befca395482ae06aae52051f5f4fccfd71258ac8ae62c9f89fbe2e1ab54fdd67e27e67ea4a4fe66ec377d789721be2fbe5159f8fa8aaf92806650b74cc3f0dc76145bac95f01f5f578979281b9f547815a4357ca601f52db0f6e0521f2c33be0e5437ebe0df28e24b14915cc553f3c5c352a9f9aca64949f89fabb8a2b521ad7c592274befd0b72407724064d6717ee480ebc4b87f5a216bc4bb9f4d73c5243faf12e297eb724066b0a5f5dc96d43c325ff2b491df1cee69981ff2bb25fea2bb756ee02dc902c9494c9f80fc8655ccd311540ab0bee545f71ca69afd7897faf12eefe1928e595a5a4f81594cfaf12e723c372bcf2b594cf3b8baa73bee578b85a43cfb1f4a97f0c970ddf3fd4576eadc902c949f8f377c8ac9414e68a437c5fc32694e4be517ed04f5b92059f877f0c9a6bf574bf574bebb92dad2e2d517e9a6b48b9a52bbe46a0e693e0578979f8a4e47177e0e5505f5dc96d4906a6b4cfc8bf4d356bea4bbeb556a5af02b48635217aeee6d70dd864e1f6a8738bceaa715dbb80b5fcfeb3ec7cabf0dc4ca673ab94cbb80bf9fde19275dde28bf86ec3270fb4be9285c371d851c77aeee6d70dd87d9d9c0ad7e93d7df87d9c2b5f86e71f95a33fbcca35f86ec326700b9e039f4bb745c7cef5ddcdae1bb0fb12e7d37264896b9064893f6cf1420ff0dd5a8b73370780fab5f864d7cec2913bebf57eb42faeee6d6702a9f01cf5ddcdace054339a2faeee6d70c99c0ab9f570bf5c325d0bf0c9c3ed5ad45fc3270fb4bea6b86e3b0a4bf0fb56702b53bf0fb7ad7e29b9582fc326a76149dc9616e76c58d63bd77736b86ebf6cad3e2d53e297d77736b86e23ba393f69c5f01c59658e0a96b345b90c92fe1bbd77736b86e08efc3779df86e0bd77736b86e9c54f8b9f60d16ccbb85f49c84f8aff840bc33b0dd38138b3f39f60fe5327e70c93b0a57fe52cfc9ce0a1ad9fcfce00e3fe52ce04fcf96e730f27fe70157d3678749ca68515c3aeb32)) (branch 30 (branch 29 0xfbf6189d48ab2c7d2b4db6c3a0a2e6e70e58ebb8bcfe7b1d48ab2cb52ffa2702bbb5920ba8b59e89cf34c3bebbe86d571554e1e8bb80748a73ebee24b01115cc0b2678b8609539933505dd17d005f9293c47d55ebbe86d486f9cc3d04209c7c17892c22457309c9ce2e1915494933272a0bba2fa00b3c51b45fc3d17d1acbebee24b01115cc0b2678b86095266b7d0059293c57ed707afd997ed0de10bebbe86d5cc3d0477cb3e05c4960522b984678b8b861553c5505dd17d0059292664e4b8efbb806fafb892c04457302c99e2e1825499ac949e209fafbd77d0daa0e7c0b892c0a457308cf17170c2aa78aa0bba24cc9cbe887acf217ddc030c57d5450c5af12f39f3809cae2a95994ace4e406b233d01617f9ec9f45217aefa1b55c551f5f0b7cc0fbeaae24b01115cc0b2678b86095266a0bba24a4e678a7b1d6ad9150c3b55ce577d83bbfe94d6a9df5df436b49f5f0af8171258108ae60597fc5c308a97f59292667885f5df436b4bebee24b01115cc092678b86095266b2525f9c72c83ad15245487e7fd1c745f8c07cd7cd7aefd9b5c3ed87a29148c1664a114b025df6572678b8615526678ab7d00597f9f407ebbf66d70fb5dd95be05c4960422b98165ff170c22a5fd64ccf15f432d932b3bdf50f1258088ae604933c5c304a93358c92ffd943f87a0e43e0580f040eb2665f8bf573ea8fab9f5fab88ac64602566ffd364e2e57384185466feb267ce76324f110d0b5f87db0f41e057272b521812efb2b933c5c3ae54beadf40164ccbf6577e1e8c087c0b01e081564ccbf71f02fa8c27a25f1e0a11c8cf8b37c5ba261e5f933e8f97d2ff0c968bf87a2a17d42c2e8d3877be9ee24b2b88ae60297dc5c3ae54beaca2499f3d3c5f556908aa7d5d9a257e5f5c901f34f17c371d0cf572cebf027c12fa32babfc2d5adbab2fa5fcf11f577e0bfd4215f9eb95faf12e2fb9517e9afd78973bc3bf6cac3ad2d7d737cd7b97ed95d5af0ce4e529a9df5091e1baef3d7565f2df4f1755dfa8077d4efa78baaefd78b853b3d0435c5f70d845c05cb266feb2fe788efbf6827ab5e9b2542fafbe095acbf97345fa9a852fba78556798bf4d5d9ed487cc295ebbb9b5c37619387a2b289ce46512e69baee02d7d7bdb3399a207f87a2f8e0faa2db02e0f5ca5ea5f17f0dd4ca2565df86eafd4ef5ddcdae1bb0c9bf6caead7e19387a2b2889ca573e83bd394addcc2db4cfadcee2253a279ac427d12885fcb4f512349d133d04310afc37619387a2324beacbebb80b5fcdf35f864e1e88c92f9364addd19c5beb4677cbf2fcbb0c90b0eaa7b1ac72bf0f4355affd45fafacd17e7b34afc3d0b52a6bf0f4564a54bfe02c6b26af5ddcdae1bb0f4788e8fc37522bb7263e0b791f13d8eb89224fa1ff18679c10586ec3270fb4949449e79e817f0fb46497d1a 0xc3242c2889ec17fe1bb0fb4f449dcf63ad7522ae80d345cf9fe1ba4a0e229fc3267a03bf7e729a33f0c9c3ed2882fe1f697d864858519f87dae4b1573162dcd1df4d2161479d7b6bd7c0062fefb7efb537d03117f7d8573c16bf01f05aa5f6ee59aa431700a7f7076a58707037f3a050af0ed771783a6d313802de6b2fe740ab5f41602a5acfa0c209f9f099673d32ba5283a16bd77ecdaca2e1e8c3454328f8b8748abe1dfe456fa00b3d27d47ebbf66d6515f52712595c45732c65f7170eb952fab22598bf28afa93892cae22b99632fb8b875ca97d5912cefa2e0f5f432fa21af0d145f5dfb36b28b87a1f52712595c45732c65f7170eb957c3bfcbeadf401644b3cdd2ebf661debbf66d5f52712595c45732c65f7170eb957c3bfcbeac89674b85fafd78973bdf52712595c45732c65f7170eb952fab2259dc96054e7d25fa85eb3ea3e24b2908ae65748e2e1d22a4567a65f4f673df51f12594845732ba47170e91522b3d32f96f7d47c49652115ccae91c5c3a4548acf4cbe33cbeae7a31d2233e9afca2848919a29cd7aefd9b5651f170e9154c8acf48bebbf66d5f51f12594845732ba47170e9154c8acf4cbecdc5fa98135ebbf66d5947c5c3a4548acf4986614a4e8c3ee4e8b499ebbf66d50fa8f892ca422b994d238b8748a9159e99ee9d0bf47efa93892ca622b995d3ddc5c3a654f75644be3bdf52712594c45732ba7bb8b874ca9eeac897dd9215fc3a466eeb927c740775b395775e6a32fd3133de8c3d1e7fedc7b5f6c07451e1a298480708a2b4a4e8a5f55dba0f80032c8167d8c5ea2dd172b55571219640b3ec62abebd45cdbbc90c531ee831ee85ee8be8caea0e4307dd175ec37619387a27a73e9ffba2f4abdd0ab6767dd17a55ee8b9dc42af74668a1e0fba2f4b7d0039e9cfa556cf19cbdd02fcf4af740bf745e967a57ba0cc3b69d187d8cfba2f4b87a27a57ba27453776a815fc424673ed838f6be801db0052411d3e2b24657ce04f4512d7d1af498e1a2dfb00d7bdae982920989df18a74925232321dafbf6d7a7b61a2935e277f7edd2cf6af12e77cf6ad3f5e25dd931f9ed868b5e25f89d99f7edd2e1a2d789de7a1cfa6a86bf0d15c3abc4bf13b38cfafe1a2d7897682fbf6e970d16f84535e276e7dfb74b7c229a99f5faf12ed7cf6c34526bc4b8bf5e25ef84536cd1490414f7e7764fce2ca24e9190bf7275e93193b9e85eb8efb93d2ddc035ebbd017dc9e96ee01af5dff27774803bf7852410f3b2364fccf39e9ba70a48236589dc968921992dd19e715fa0cfa1167d0abaa280bae80175d0d3d3b3b03ad3d3b9ef92078b76d116dcf7c56ed3f2136c7116dbd2a13599daebd9b7a56bf2632773dfcfbedbd2beb9f15ab931f3177d0d112dc9dcf7fc915b6dd9d0292eb6f4bc98b6f4ab6f4af98d92bf0a612021b38) (branch 31 0x2f93b01c14e6de952429d0dbd2af4c4215b6de9525670e39c3806de9dfcf7dc41cf4971674532ae80b3afefecdbd2beb9f16b0badbde0f497a76f7a1ee9097166fd05690b36f4920857a55e92f7b3de86de957bd9ee9bd2f2e5dfbf5f4125c1276093104a28274027b025cfed18fd214489a4978a63aa69a38531676cc48c4c141025cb21396e04c1410685041d594871f4b38b18294866c17ce69db0a2fa7801d038203d420e88a8473d19ba4cb21c11382c239ea658e26ab8a7cc04658433750704ed933cfaa72c67041184a9cb07eb8aeab59e991d8d909c4985ccaa17164118d3eb6cf7984800660231a2e6d89cd11d467bb6662f585fb29630d8c4e6b635b7e05c5cd17c17380b0fda3582802f81d01084566bec3f3fc78475042c87d42332361fb948848ccfd911b5cb603219b64ce627e8e0d2cf35f16e05c17b94ea0ebae8f86b96fae7e1ea80085e0e401ca815ca88210028e7476db0d486c53c932d89942945f9c4a1d8ca3d28f5b0d550af3631b16d9da5f9f69f5b6cdb9e6cd2c3f3e1465fe6136ce8c9b2277ea0b212ef01cf5668eddfc26e69061133cee07747ab18b33e64d9d0bb99fb2265ef37733f673a98f96dd8ef2ec4da7e6c6361ef3d0cb266eceede6c7a706bb3fc76ff709bf673be626315fe6c6363ecedf957f073b05c31b22444079965c178a9220e7660239da1b6a1042bce4f38f3b1636317827336c91b01e751073b579d9e721072b29ffc406bee70e1cc46ffde7703e6de17e5c39d800ff6f438b21f4d5c995ae5e0f38bac3867fe980dd5ff3ccfcdb17834b3cb63be0a1e65cd06acedc21eb9980deff96c3f1abe30400a0c22287f9747656f014da3cbf284fe5e787bff43409d690eba835c05b843d3d5af3f68c4626b32e84dca7456742ed9132edd2f3d9766a8becb8e9673ad50832e2f681acbe2650882e079e3479e686197525420e076c899c6b5ead79e1eff9ab1e0a9e6a26b441cf8169d79d6ac6a4ba20e7c13cea20356b1c710f31b9b55bc9d018fb70f33839dcf360c930de12df8e99714ca30b9d0bce23c0de83b42b30025f9db73e79a680a19a1ed268f3cd0fb3a27677b56f1229c0d5912b8e81ed03da479c79b052c1fd84ff7c0d5e8f7676b86c5d882f10192c61b1dff4d1621b576ef65bc9e0f2eb7ef21fedeefea75f041362ec7797faa84b9263fd5137df191a0f0425c84bc817230d4c037a4ee01b9960fec27fd8e5c055e099630d8eff3ae11e711f2cb7db130f2d4fbee94940a18804b967f8987984b07f613ac8ebc0c4427bd78ae1b17620bdeac7658c363be7dadebf470c47c2af8eab77c98d834dc988ae7eabd0e4427fb9f34c7c02fc21aadee1bbf3df7292d59757b8c7657f9aaff59366b130ddf4b07f613734e46b85d6ad4b186c75d3ba0ee8a4a32faebeab76b2f8cec3b9ba4aadf2 0xc13c79947c0658c363b68ebff6ffb4bdefc464926da9bd27a54e7f80bd6cebc7749dfe76b3b5f2c620e493ae4e7139a9ff95db6efffae3dfdf7cfb292c686925e7fd8bf6576614c4e6b635b7e05c5cd17c17380b3fad1ac14037c12815ca3f35f6776ff2011de6a4508cf1d9d7f29309199fb2236b99c064736c99cc5bd1c1a59e6be2fc0b841729d41cd35cb7d73f0f540042f07200e544ae54610801456fc21a90d8461e4999c4ca14a2e6c4a1d8ca3d28f5b0d550afb67739da5cded3eb739b73d39a59d9be1e65fe69b3a326c89dfa82c84bbc073d5ba3b7e74e69462933cee07747ab58b33349b3a17733f644cbd35dccfd9cea63e5bfa7f6cde9ba184d9ddbd38f368d767f8edfee9fb39df3132857db3338396c7839d7816448880f30cffd78a9220e762020db2ae5c17808819984f3b46353178272d9648d80f390839d93ceaf380839584b3c407636da70e6277fef3b81f35a1b05f9fff3af01fedff99c1ab932b5cbc1e7175a70cd9a603757fcf33f36c5e0d2cf2d8ef8287997141ab1bffc3d1835ff43d2d9d99abe30400a1c00dbfb62e432f0983a0b9bda7dbc7696fbd43fdeb8efe5cf2c4f99dfa79026e53ec768a376dda96a86c168f3f330026b72e64dca7456742ed9132edd673d9756a8becba69673ad508b2e8f39b597c4ca1185c0f3c68f3cd0d32e44a841c0ed91338e81ed03cf0f599ab2e0a9ec089d00839f04d3af686acc092e8839f06f684406b818e5887995b6556f2740642dd3cce0e672e12e1bc25bf1d32e49946173a279c8782b73ed0acc3097e76dc79e69a01f31716f7b4943e7b48f3cd187ce8dd9ded5bc48a7035644ae3a67b4cf691e72e6c1ddf6249fef81a13a676ae080cb950a77fd347886ea6ddecb793c1eaebd3f90ff577e753af855d1390bfd556fb6263fe789bef8c8d06aaddac12f205f1c35301de93b806bafbb8927fd8e1c055e09b630a77f9d749fec47d4f7ffb130f5427df7584a050c456c56658d30f505fbb124eb66878194c27bd78aa9787bdcedc053b37ba0ee9e31623ea0bbfaaff7931ba4bf492994773f55e8b2213ddcb1263ea6ba486ab7b86efcf7dca4b56742f40ea2ff355d1326cfa530dcf5f4f124dc53e3adbf64556ad9029d73ee9bbfa94464f5d7d56eb65c1d874374b55be5826334445f0029db475ffbe7dacef771193a9f826f49e953f77017b39d78ee93ac7df4f5927031073a9d726da9b6277caedb76cfae5d95eb17689381a734efe272cf38eb5288ca01d0e589128988c9ee02f5925131073caeb14a26817e25984b4c9e1d02311943c05eb1464c41d02bb448c5a35e5c41cf2a5134c4373de11710740a8c5a2de8c4650701631620e81518b4fc1f8820944a27841a7e8200741e4742b5cb460348c45fa26cd68db422324f4e2328780b3a719310742a8c9a67816299))))) (branch 48 (branch 40 (branch 36 (branch 34 (branch 33 0xf8966128c4650f01632620e8551934b28c4c1ed623620a28441a7e8203d45e05909c8c4e5a3b0cfcd48da2462329380b3d32310748daa7a5b91a658ac527d0e622311947c059e9c41d1aa7a74b28c4101ba3f7106b48b4e991d31d88808b883a79ee5489ee8c7a67a665148bf4d3a6e231194fc058c7883a754f7463d28a6462329f9ea041c05fcf7748c7883a7e7a857e7bb18f427e74f11188ca7e02c63c41d3aa31e962fb8870ec1453e24e04629d39e9e6a8fc49d3d3d51881d4fe24e04f4e9f3813a66ebbe702314e9ffe97daaf4bf63e41642842e6c1a5b0a2e58b3de436e11357401dc85cf7cef30095d886c189b63c11fe2aebbb075f0b13de26b931fe3c9d2820d00f7183233be5b7015782677cb693988f88a61e260a185b3389878bcb6e061f5e2af4b3b3be5b4ae94988f8b89aebf3c98d8a61f12db9a44c7c4ff36cf798d009aeb9b93665930d8f93f5ab52dbad926b005f99d863c4f9e67d13be5777b5df0ed2e232ca5b26dbc0596dd9cecb766cefc41d9277ea96d2bbbc7da4ecfcefd28b234b6f34b7be17a85088c01a83c43c12814682caa341fc0ad0190b62d3783988f393c08293ce5b01b2f41f7522baf5fa65081ebf1a2a119a242d0a4f2a2b482bd48f4e69411754202b4ae068abc5912af7e9ea47aff99573ab3cb2fc39e430b5fe78e5083839d6bde0d16ff311427f3ce59efe0839967e7f66d5cb693f1b40ba4e58a895c789d7806ba5b49f9f9773fbc1739c3693f58942a9fecff4dad345cd2a7e4f2fc3f953dff7cbe8604f025a09ae4ca18c6dd28273f79f0694015efe832dceac0b3951070179d680bc13f9fda380a44178349e188f8b50aea0b21a32d130f33e76967560a18d686d9fed5e72d33e098796f3b2c3c6b86f7fce5ace5516446a2ce444138f818e39dc80bc73ba79dde7877f36d9aeccfe78f2e489fce0291054eb63a2b8153f8a9fcd25b4ae93fd9c9fdc47c468479b6ccfe78da9c7a09fe1b5bcecaf8facc0c69437cdb667f3c7979ab538d13f9a5d664425cf33898f9150cf3c7f9e37bfa371439cd765e9e74b71c9b2e8986d8f3bac3c787f8f9d94b6e9c74e39fc2f3bcc3c625d39debcf6d7e6db33f9e3cff32f458e4a547496d27fbf9eb6c71613a14e6db33f9e3cff32f868c5cbfe9d86ca8759b6ccfe78f2fa5c5c5e7113fdcb6a3f35cf383cecf3ce92bbbffebaf5e31196fceb70f1db9e40204e953ace02fe6db33ef4b3dfb79dde7acff7496d27fb49df0eba75ca57620edf8b09b64fe0c1fe6db33ef79e7f8f56bdf9cd74b693fdbfefebb39d6d95da11db7905ba44011214cc43628f107f917c4d33f41960185c19fe02af04c96c47c7d30f20050c459964c3c8e5ff0314af1cea9efcbb2ba5fcadc47c8ee732636458a44d2e6b531f20fcdfbd3942bcfe9efc9b549d256ad4bfef84fd30 0xb5ce1d865c4ce67c11d6ded677f788c232fd3a5e02cbfecb77f3da4939883229b62a574bfef9f6b7be1273427f1082dd188c09c0597f88308a104ae97fa17c41a188b3191017f11bd3f427f41062735bf9a0434144641d434515a8d8c2232799c46230b4bfe02cbf9e7d6d9e188314a97f1b3b393cf44bddc47c10d8a6104ca08bde6326986cb56ad4f0616bf33b0cb89f3cf823adb88c149ce7017ad9da49e788314aedff7c279e817a46811a60a190462308f0165ff5b24e620c22bbe72ff4c47c13dc752755a78aeab4c1e96890b83db4ace9e5ffb6dd02acfffdbd0d080ad8323e684c84b36685c5353edfb492278623104a4e02ca492d2971067d51b652496d0c7056d2a099017203ed3100d1231188e52496e02ca492ddac95b88344a94925bb4b2b34fcd7584f33cd0ba46881188c45c0594b2b310689529252cacd05f202e4081188c45c0595988344a949296566965188f8bfa4d24a569e68815297473d5a50815a39ed98dab4a112b403db4b46f1307b6d25fa2465b66f0c21f812948037a1886fc2d334962b79e3c1e924159d3ca48d9e959d3e8e785e946c47a4dd9d3e9f1b34485ccb0478ff90232152166d80345429aabc4488d60bccb52494895b3f33f988c47c059fa9fb95b88346a9f99fa9fb9fd95ba384f42b6d92514b99cb0968f712d2846298db6ad1cf31b6d5a5d65f6317f403dc4b4485f73991009360948dfb79e3d1215b7027ca7c5cd852468a8592ce98357f9fd67f6a3344a854db840ad5a1942c715a37ccb7c514f2fedfaa7ff44bd5a7ab44bd5a1207e8097e4fe092cd75b12155a2540456803be969fa36797d0c149496495a0bedb6ad00f6d2c0969fa0467a4de897e98983d49496559d3d0c49559d3e9432b3fff6c525afd1215bcfec570262bf6d2f48593925a7e404924b47106124b7fa50cdb6dbd3f44a86925b4cfe686a42d8292dda4d1df492939dac4b47109348cd259cecfcd83b4b038405f3c783db4ac054ae93925a7e67ecd01fc969fbf33dbb06925a7e744be4b354226ecccb4512049c27dbb0692ba7ef4f03c81bd9994aeb7798dd3e4b2286edd83495d25b44becccb4f95d3f73f7a1a382172db6158fb667dc71b2e67dc6dc70968c15b21005f948df297f207460bef9d9a3c6d66dc25c6f2f446f481f1997e4280f75a420c5004e23e7c9879f82866032fc987b031f3819825e2af689d8f51f23ecd0e23ec09bc1330625f04bfe74298f9ffe5f1ed10f099d1a61bc2c7c289d1d5a8f51f23ecd2b30b7a23b0f0c27459d2a23d47dee83ba4c463a8f89bff0163e75fbba3ee9a3d620dd2a3e47dee87ba58f5a66ccfc06ebcd1e36e103d49a5f7ce223f6231f47de02c7d8fd8837ca8f91f63f6895b6fae67b6684db46231e701636c7cc41bc546d8f9a0be404c81e23118f780b1f7106f551b63e47d) (branch 35 0xd0bfa623e27eb389295a50f0c69b56943d30c56807b69698983db69bfd1b48563efc0da51b406f431003796db15b49cc1edb7674f1b63f7c7efb3ff8fc8f6dbb3a7d3e3f68da4e24e1e7fe698023c082781016333e001840585e6c13692e306ae6c2363c2a268668a69311986e02cd04f09a6c41e0153433c268a6926834f202de418020c0a3f3a0ce8749a09a1c466039f0220e02fe7c33a1d2784d0620f01c5857e741341a65eac2593ed90601188cc0f0166871078154d04d0e82fa311980e02cd0620f00a9a0d2ca0bf89a08311f603cc312d16f31b6d5a51815694608c30c568b7ab4f5680798968e7b6de8da42f9a6133e0dfae0b606db6fdb49cd0830ce0ae18920de1fdbe6c42307362713c1e296078b15059aac41e295351353357355a7b6418815c44d4623311cf89107017f3a9d26a310788e2c2bf3a89a8d32ff611fd988fd1ff89f30c5a6a3d2168c518e13462cc5899a87d88f6fdc31c9a7312bd287bda73ba3f535a51836db6fe69db6c0568951856f9b18daa6b3427d2378cebf24a9acd12f5682fab4cd801df4b46bf46cf3ea31972de3b934ee2b473e69cc569ed7b696807b6625a7e9fa184d18d6f11c4b44bf44a8c736de8efe98983cc6e69dab3a7f9a725ab3a7d28c798d2acffff420c80ae3323edb89606ccf9b08ff34f350ffc8364b7a25edcd437a7e807b6de99d403c97b91ffadba59d0ba8b26cc11b6c899c1fd6d77f03934fdf0c1a7f749a65b5af6ecdd9bd3dbd2ce7513506cb518402dffc3023fb69699d07b760ec83018127127707b7602a3d47f9a79a89b1a32760d23d4d8e84fb760d269e6c7417e3fcd3f817591231fdaf6e3d47f9a8f311422b0691fe69f44becccb4f9b1f9b1d08328479548c152152717871649c5e09156309e6cb519734cc3a4399e7cd1066c5705033b934ccb99dd90e72e5041766f87a9a23be6ce422aee779cb9dcd9ba02079e6a6e26f599813bc1329467cb8ee1edc226ee6f24a4dee2333725380b373379253bbf9bbc41e6553792526f7bb89b9d28cc1a667cd336e1ce1c699d3bcf67e6ef11f6813a437a1e7d160668e8d267768d1328d2bc811e9a8d3e776f20d30dea39f52fb54566aed07c755e45f3eade451bd57e51259bb88252a6ee20e2219a24ecc4eeed02761ea28d4e5165c5057fe80713bb1281ca091f9ddbc87d26efa86c462ee7d0e1df881342f017f3b9ceef3bd7908f227281d26e66ee6f7a83ea227fb106bb8b0afceef3bfca2b3fe9bbea03a829fed17d779a666f73b6bb88fb3a6f3ecd02651a17b7e3d1261bd1d6ad441b3477bf3b0f48277f941a3a82c4667d340f0166e42ea03a849bfc41e655ddef507373a36751996db20ceb4ccf8f408c466866f780b37bd40440e20f40a9bdeefe20347d9df75b51cad2eb72a03db75bd2847a257aead36f9adc4c1ed9 0xd65d22ffd1b14e623f49b9bd00e6f4cef50765d6c87a6dfed7ecf69b9bd95b6e39522863645669f2b656e8418e14235cfd1a017c8742b1a68ac12b6d334625023d20940a2207119a5e02c40c41750910b883d12a207a83882d08f43e69a2b414b09a68ad050cad33463d223119a5e02c4137d42442e20f44aea0e20b45a8d134cd18f488c4669780bd42442e20f48aea0e2134668fdb6f46db6a8d22443a520d31621621b107a55442e9886f4b4698d34fcba83da935d538b1621e223107a75445443e8b51a76d188cd47016223107a8544468dfbed47bb9df8a3d510eace52bd651c9282734a358db62baad08f5be91c71cad28d71cebaad307ad674fa2470adb62acffd7f90ec12ca40ecbc580a885888a36077d834d16f16c1a696e48db5edb911097c447a3fe2145f885d0d192fe97af0a6db16c129cb767db2100e03d8fa46f64e0a03841b3173617f6847b51454199491a6d82cd26527ee1d978e571c9bc7199c50f6e6bb8ced1b596bd31d106f0c9652a9604911271e269b118e225a26380b12d3791311e3106e1512d12f1311e34fe6702821e10ae1a61b2f0699cbe17a8268d36672d609bcded59b64ecc7b7a3725bed403a3f2f19de691e26f31182f9f39874d8526209a6893e02fe74d949bc99cef349a6893ea5e76b1062f8b0afce9b293ca573da9a6893ea5a76b4ced96f34166b866fbfb3456634cce0f668b767cb118db80b3b53f7d49c76c41b654ed4d34fdf7791db43bc10b1e66982c6ad188c6dc05efee3b620d5a9b6fbda9fbd3cd8b62b4ecc6da8c316e6c03a3f4c460fe7ce08380bef69b3bcd3aed26e20c7f1615f9ed666f7f726e85fb343d0245850b0a1629877900b201e8c462be02ced4fde20c5aa4d9dad2cc74bedb7a0486db2fb6125a1c8390904849b08c20162a47340728ff34562dfef71698d878646233393f6df0167edbee9a6f31078654fd85d769a6d335c6edfdc205659fbc41ab54fde8950aef87ba46231b70163b620db2a3b68c6ded85a60fb46e651dbd8da8c339e066bb4091fa36d36e519cb3da6e57476d1b71215c08fce66de9587e21d682f8e106cc504328d411ed7dffb64908893c466cf80b12b12d127883d9aa25625a24f473cd36641b549188cdb701624e25625b107b65449c4ac4b696505fd2cb711f6cffc8f6a71cd24972ed9bfca55491da51b56db15656895e97d7ca548f0bf7b6b14d2b4b474b9f9cd72ebbc8f6e93492a25f4cd9de8900f492d05fd313079ce24d39674eb7d9d3e999bfa24139947307fa477515812c0d37126025812d0c47e8036e23f473d28934b4ff6dc8930b069949d83bfdd060f37804b3a0f6e6942ced2c05449c9b4600268b9da5834d12f23c11ae16f4524f7a5927ce83e24cef6ccb06926e99b3bd7a23d2f6c2ced2c1a6895ef25dbdbf93744b970462d63f9d)) (branch 38 (branch 37 0xda36e150d364185bb053156b04282e52c9d236e1c2b87b1fe69aa5971ae5817ca906d85cd8040cb3b24399471a6dc96f29621db66c5d78a2f6cee7f35cb662e37290f74f244ce6dd9c936b8de1dcdbd6c5480f444544b44dc4ee23355c0589789988ac41eaa259512f12d13513713b115a51aa21db12618166c02047b732c28ac61a6e729634dd0ab652c95f0bd469bb16c7991f94d6913588cdd73ef441c05fca77489ac41eeb8b0afca6729bca6a26626e26b4ca456f34dc90ee8014035ddb7dfca2266ffaf962316f0167f7106b551377ff7ca7f746c6b7fbf902a5f03e7f6c526c438b7ff0e65b013f3e321ead285bdfcc6ce521e68bc1ee5339b76901dd89a6f5b444cc4ddec9f6c4664b80b3ff13b365883c92a7fe26efc1f689d9b2d333962be2de937dd8e897ab44aefee3b8bead3362df32a6dc34085cf81f80cb7a57435d6ca681df2fc08c463ce02c7cc41bc54a13ff1f3473d26f297462303f01650c418754a1a59459697d246269fa08311f07f17360c4b44aff5eb85ead39557a492b4cd9dbea05eb2b4cd267f4078b9b0625a0bfa2407a4015bb076ff54167686abc97fbc0056dbf6ccf4806dbd0d1eae3238052e6805839b244f74add81d00a6f0be979898dac082059afe5dce27e9f5e5ddf6bef7c26bdb3c97af770d6e7349fa581eaa4fb3c90a47bd252c0717ad92bf10773132a89989b9be95fa517283d9e266bcd376e21c34df04e285252be17a9113713d88cdff3f0041c0ce0fbcd994f6541a75b227a27f107bfe2c2bf29bca7e26e27f4cebf977fe69c01456e6bdf70bba84450775f14588ce07017ad9141883e02adf9f68a0d2c57cfbdb89d73ba8d12a37b1377c231569fa7fcd7b37616761a60f4bba88fd1377aaca91e67cd7debf254775f7afc97118fb80b1fb106f951fb4207c2dfee5d89b847d49f13270ba2542b5682fb7dd7b6ad307f75edb9f7a9f18e56983ecba45a37950bff11f35e759ed48f14ef9af468da42e53c7e3313f35e7627bcd9a256e9eb85fa7cd7e983db5bcc3be6a68204fcd4f9883bcc266a7e6a6f568fb13e418a15621c5b89127399d54db448cd7cd2fe754f6d9e48a9c37906fb29d4e7bc91fcea9e48bda5d28be4be6da244d314d777695f0bd4d2bd5d48cd568b7906285cd89affcea8f62bb2c90aa9aad1b27d5a3bead39b157ac43800496f6c1e33d29b69af495a6754019f7da7db46c5fd3bda77c59b6ecb2b4ceb09fecb6867e8700612092c0024b0077b71cb037a65cddf8e4de9fa4bff6fb2cdf284f6c5cd89a577ae49383164f74e2e6c2bba59dad018bb704f695a507e245aee9d5a3be9448b8dab4cf689fd1bf31cee9db33c59b689118b97fd442bbb6ea4676b46c5b4ecbb7fab473e244d022a5fe9f122ad3e2455a7e8481fa2c744882221d016f89127d20a6da2466bcd84ec 0xd482575232ff4f9b6340812a5fe877cdb766ab49af01dbe9c673bf116968d7e8dbbe6811b9b68919af9a5bbfdcd5ddb774ba100416ff72edca2fe6da697b355a5cb51f35fd9ba4d7b5edcffa5a01e9566fe3b4f0c0960d1cf6f10cc1a1a8fbd6dc7268cf49bd3335afd16fc4d1dfd3e6ff433e6fe3b3ae68b7e940fd09bb12444f901f9bf8ed3c2e5a5bcd0b5f8439e8be5bf4fd23b3bf1db4c4c1e97c48cd7cd2b5d44d80af9af4af8fd75bdbb069a5f9a7b4ab069a7e891e06705dda05d7d0096c559c30e2582bdbc181214539c6a6da2466be6966a40ce95c0b3484b61674ee1381271b4aba6752b7b781b9a5ece7e8778200858f368d7821a7821a58a4fa536d34ade96222c4f6fb39a1c832cb98c4d9731ac4049cb18ea0cb2e0f2096a6d8ef202267e6726a7afffa67f362937a4409008ff411ebfe941f49b9b68919a9fd1af6e6dbaffa665ac4febfe983e2626c3afedfff5ff489127db9b69afea4f473db9b69afd2c5fd3e6bf4b151620224fe6dba9377d2166da246697af890ba6527e9448cd4fe817cdb4d4f7f5a65b5af4a6da2452d0efd2247e6da2474b15abb0c9a96bd704ea94db448cd7db6edfa6687287f9af9a9d2c5b9ca2244d48fcdb4d4e8e7cdb69e67cdb6935f4139b66cfca0fa581bc040a5c5b06fe5e48bdaf7fa9f4af4affdebdffe4259ca49b68919af9a59a99e742ae4252448cd7cd2cf3d3f9094935f3533cf43bd2bd2bff2ce6da6966a679d0ae59cd2cf36bd296736d3cdcf48bf2ce85ff2ce6da79d0c123fe19e667a5c84b394935f353a36d5d625123c84a4d0ef9674229668f4a59ca4fa194b357ca402edae6344893e97212926da69679e8da3f90d3ef4affd16c91fc8cd7cd2cf33bf90d2dc2802ddd3f90d1ca00cdb4f3f9af6bd2b4fbff2ce524db448cd7cd4b7ee7a536d123353e15ff65daedba83bd2b4fbff2ce6be6a7e59ca4bffd067cb3b72a11fc84b394936d35f34ba105b0b6db2ec7504f909af9a5d09b719769afbfdd1f2ce6da79cf3d0d1690af042e5b2fbe3cbef6397de8b2fb42e5f7b4cbede72fe506ee522d4d905f25b2f4129b77c5041b8f5368427d62360118e36de5c1cf6fc1035606d8816134f3268220666590b55206cb134371410734c0b872d50eae5b7c93e400085e5ffca79e9820e98b2c73860bcabdd70f3d582b35eb0a837f5733c686609bcf9b6e04ea174106130d87e929c0b6ea660fb0c699a3f8c17e9d8c56dfdfbb52e00741e958634ccd87ac68fe705fae274eed5efdf2b828a2b0c699a3f9e37e373d37cfbfe9977a0f7f3b6ffa3a631bd61e627ba6f78d3299dd7bc6994c954ca65f6974e7b9fa4a599a502de43446701ba705691ff50faa4147e83aa0195c0ec488282f04cb3e07d620a0f195d95f586b3660a0f1c221874178e74cf305d9d39c1e07c72fbb931ba86) (branch 39 0x1d13dbcf04145065eeed187cda9e609b4c097d5ab49f32d4caabee9d875c27bb9e509caa77a9e9f8195009db2219533a69d9a6c14efa77783748a9d34d8d3e0a7cc95d1cf3380dd102b48ffa77d500a3f41d480caa075c4414178265f703eae0507ac57657d619cdf0283c688861c05e39cebdc1765ef03e356c7931ba761c13679bd051458bcc7426cb05ee09b3a09cd6ad272b182ca9b633b0ea84b1e65509f753eda76ae06538259910ca84ef93e0a7cc63e0dd2293e9a77a9caceee80e8bc829d1c0ca82219533bbc1ba4546392ba19e414e8e0654110ca99dde0dd22a31c95d0bede8621b6cf53f905411d48a892bc0ca922195525783748a9dd9ce8e139e9ae417dbd09436dfb718dbd1b3d44b783a74463e0653910ca88c7c1ba454eee8e7a38194e4432a231f06e9153bba17f4595e0125595e2ce995df9d3d0f512ded9ad390d404695289dde0655110cae8c739e0dd22a31ceec9597da514e43508fd381953cf54fe822195df9e7492bc1ba45716e9dd97da39e415069528e0655110cae9cf06e9153bb2565f69fa790d41a54a153bba78a10497ae2a306983db15292b3bbe4a2e47bb48959c70adf956701d451528fd08865573d72ec69416a32c7f37da4e488dd2288add2cf46d6a2abcd2b8547e6fb497dc0caee7b17f4110c03f9b3d25f706e915c5ba48e94572b4a2c74256f470300910c3324783748a9dbd3d1c0c03ce65fd04430d7e7b7a491e0dd22b8b74bdd1cf470300910c3324783748a9dbd3f47162adfa2c8f6c54b44aff92f617b6ad32c407a5a23c0d00f5bff473f4fd0d815bc80ca428a834340ce30ecedce0f06e9152f63074a0cb6dda50ae4669873f4e0dd22b8b74bd9c1d1cf5cc68ec0f30d25c1ba454bdd09f61ae0dd22a5ee9c067901a61c97bc1ba454e0e817b0d706e9152f7447b7a3ada5ee1a1ac0e25a60f6d74225ee8ddb98b5215649d6d76f0d2782f3c208861a05a8c392f488dd22a7074c42b6af29e35eda08861ce73abb1a505a8c4df960e9382446e914456e96ad3133d3e85f6d08d12b7497bbe9c677e8f8e2dfea922a75a4fa7a731df15b4b4f27db9d3d0c705cb05bf4b403c5034f157468ddcf8b56a0e8a90aad0cf568ef8aad284da242b8edf6982acd7e807b773e2d9d377069fa137e1244b3bfa305ade2ce9c919c1d1cf9d3923a13fa19edce9ce0e983e48e924682cddbf8b648ce0e8ef8adce9e8e13899f05c89c16edfc5a97e99e0f8addbf8b648e8d5ce333d334228f6e74e707403e7074091fa747e2d29231729733c8162468cdd21687b0e6f153f91cf8b0367c69111d38198c9fc22198d9fc4dce6b383748a9fc8e935535ba2dfa1b59e40ceefce2f9a5d8874662b83748a8e71d26ab4f7ccfc577f4f145155a39eeab4ff167f239cb1ccb1af48d19b1a706e9151ce3a68efa3818cc8 0x86348e7c1ba45474d3cdb347e9ff1cdf3333c5fd1afbbf38e9fe67a4bdab9fc8e7f1cff94235e40b124885999ccd1b424dbec5257602acc5cfe706e9151ce3a4d54d5e893ad948ac36dbaaa16242a57a918a3818cf9da3fa088662bf2e9a473e0dd22b8b74d568c67edb8ee0d2ec33078ae131cfe39f8bf9b0f0d50cd0f9a70179f1493fa088662fcd3199d5691d383748ae2dd357a31a7b6b6983d088e886346bd6492d3f433d1fa3ad7e8d60f1498e9f1d3ccf7cd0ef50a6363c512d6754afd336258078af6d5a3be2a4669462c5d33aa6fc5d16f4b4c1eba0c6bef8603f44963a891f49c34c534a9aad1df569fa518a52b458e9609f568efab4a31aad1bb76169c4f8aad0e77d5a13fa4b061c701ed3b8343bf4c1fea485255ec6c77e1b0e372fe3a6048c5b47827db034ffc361d71bf8e9a7e1b12ff024668ddcf8b52390b12e80e1829ec821647e886b3b0cba1cb13fa7e84190156fd16fd1aba0c210f6339723fa5ce44af99ee37d3948e0f6dc48597f1d23b7cbf8ecb7fb5f1d3db97f2c13edc748ed763a8f6b07ca497f1d8cfa0bc76fc1e92f6a63a476ffc0d7fc7445d6627cc89fb2536f3493c0d329ee2f6f9c20cb386f2fc581e6c4ed9136dc0ccf910cd2cdb27bb9bfe0dd22a6da6de21746fc53796e2c0f2e8e0666c88667d3dbcddf06e91536d37fa0f2df5e2dde017ecb8ef36da590fe3cb7b6dd78b77805f6db9b6d1c59b6c577c234cb36e1a65c8736439fe5d2e6c0089b69bf885e066588866a66de6db83748a9b79bb9bf885889d1b4945392c1649169fa059da2ded90e511c0ccb110ccbcdb706e91536936fa24723c5d0ef20ca1a6591c0ccb910ccdcda4db4dbf06e91536936d377a23dbd11f6fc69bb634a5a1dedb6ad00fe349a242fa576043c58d0e4ac0ebeb6f5ef03b0f82965396129d71256943e492152692bd28c7d5a2df87c15a0077e9fa79debde0e36ad0577d5a781edb9c693473ef4815e349a7e9f7a40af1a4d38307b6e1c9580abb0c3bd2b069a7e8938db613329ee38dbb2da5b00137a2485bf4cdb2fe5bce6f44bdbd1165c1e3bdb96d7e199b7a0ad7e9d12733b675183c0484186c61f096d36945b0830f84da68b7b620d11ed883445b6b2fc22366d347126db3816039b49239f89cdc1eca7b6d90e591fa70332fcf9b7f4110ccffe777a4dbf06e915c5ba6da6ff4b282ffe8b7e8ccb7b6e376e5aa818347cca8cbb7a2dfa2de76976abebee9d426d307b736936cfd949fe9e068b96c3b92fe8b61de9a65bdb0347d99fbf0b916da4b61adc3e0f7f9edb3692d85d5edce1f048ebd116db6d604d71aa37e5d10134897b86daf160782470331c44332c9e8a6bb83748a8eb36da37e6daf160782470331c44332c9e8a6bb83748a8eb36da7fb7a1de9242e8e0b76361a6205272d0519ce5a0e435b49a7e6b1093))) (branch 44 (branch 42 (branch 41 0x49e9242e895f56d1c06ec1fb0510d3493c198ef4924b449077b77e199e82ba77e8da492d83db1061f09ae5bdbd12733b45fc73f65a21e690bfa3697bf666222783ecdbbe9362ab45bd2d0efd3f4f4519d568e1debde0eab4ffd1b4857307a95467d27567ed0447cd24f0c1edcea9bbf45fefbbc1f87c3dc6e752bf0f87e0fc3e08bfde27a10585ff5d94c58e153b0b3873f2b891ef02561a4e83cdfb705e4b2fe85169718f03344443347103105c1ba45441e99ac5bdb21d090688e4703346443349103107c1ba4544144269842fe8f067b6bc9645a5c63c0cd0910cd1440f06e915105a39e8e0668488668a20783748a882d2c8ceb17cffc1be3c346d30e07a1f6d1c0cd1110cd1c41706e915107a17db3ff0d0c471e0ddf1eab9ee925fd09a344db643a347e9c0cd273e95fd044334df941e50ba441c42706e915c5ba21b4cb6d1a33ff0e3c346ef8f5520d203d2fe1dda3819a62219a7886e0dd22a21f47833d1c0cd3110cd3c43706e91510fa59955f1eab83ecb8efa590ff83dbffd1b70e5857f72c1cac12f21017f480f48d79069924855eacc3588669e21b83748a887d1b4b068638b6781ebd588e0669b9f4efe82219a8fca1f4886e0dd22b8b74446865fbae0f369329bd77e0d4a5a7e1ac4609ee374ded90e98c050fee2f5661acbb1b4334ffa706e915c5ba21f4b283bd1c0cd3f3ea1fd0443353f9446910fc1ba45716e889d11fa334febbf06a707e983e21e561d86bb3628b769e3db669c9f5eb0d5f86679e061b186b165d0de0c0969ebd63f0d8c1fa2de961b02a76343bdfdcd3dfdcd308f690efd0ec3a6f0303c19ebd605c359a39fa7025f86b1bd11fa37f86b0225ad0ef5eb0871b4682dec7a8b184e0fb24ab4c0da4d5d0895c154856d2061f07a490830f8443f8830f8443e8b7b620d00f6d5e67df8334cd660f6c413dd10ed692b0ec3bc7ab9e43e0a2df420c3242fc43e8fee5d672d7638a70c5975416e058258e1426b0397c42fa56fb8902c095fff66215ee349545710501095be6ccfcf26bfade74e564e01a511eb8f207abcf13f6438fce91135fc0cc7910cc8c7d9afe0dd2293fdcd8e99fdadebcf08e063d22198f8fbc1ba454d7e9847827db5e7847031e910cc7c7de0dd22a6bf473d79e11c0c704431ec78e0dd22a3ee9646758a5f6db3fb1a7e9c586d30e77c81c2f564fddfedea47031e910cc7c788fbc1ba4527fb9afd33fb7827d7ab11c0c704431ec78e0dd22a3ee85f6f4cded942bca117f47687040f6d0c295eac9fb470331fcf917f4110cce7e5f73b1d23ecd7f06e915c5ba6f34cfb9bbe3d55b77e7ef0b74703240886534b7706e9153dda3c13e8e0648110ca696ee0dd22a7bb4b32abacdbd7ab3caad17ab1ff21edc2ff7a50830d8c358efb620d33fb39dfbfdc2361b19fdfba4b7f86b3eff715b76193f7 0xa105324bf7011e7a002e05705fd1ed23fb8baacbe94be6852deb6616e402fac95bcecc28495bbe242ac102c1759a53f189a5ef8e48cbf8849d336051ebde094ac8f86249e9ff45bd7bc1295892b4bf061dede877af78244611254bfd05bb0cc1ed99f2b15a0bfe4fa4a495a1dead1dc1f36975989dd8c4ec0579df60d34d1275c8f9ca111ebde12b23e39a3bebde12b23e26f8ad0cfbac82f5684fab4c1f369e6618a293d26c570d9bc1e208f987c30d661fdfe1f0f8f986b0cf1061f0d05fc3fbd32f983c411f30f819e20d34c1f1f30d64bfff330ea30f83d180e33f0f861fdf9a525cb0f98110a6edf72fbe97276c574271c7b48fee38b5ffcfb7ff82b7e293533831d2564913403f3c27edb0896edbe03a128f9e13f6de8b7cf0d3f4cb923dbbe3d5747eb89e73b51da56443c9160af6c4d65d8cea3e490274b3a53bdbbb1d8ce970f8606beec763f763b18f9ff1f1f85cfcf7d3272564a12dd3c73ccd242f8c7d77f97b87180b4690828dfcfebf96e7f21fcf73f9a67f2b30d39fda90f81d01cd05638b04e38080c8a1cf09c04c066c2033e308e2530ad00752e1b36e638080262d64271d99c4015a5f1139638102de626a5f38e1c08388b30be753fb9ffeb3f2f70e06c978739da081f36739dbb840e7bd9cb36e534d2f76037567973c78b952f3d119b043174a5ef1919b27176a5eec7bc78bbe7fef79afcdcf38f387cf131c066f1c4ce665e8e0d2cf35f34e0a1b1d79d319c1cadef3a6d2875979409795e0e401caf55cb8508400a2b6f3fcdb94353ec33690461ec389f3bf3f233e34c7d88b79ef28c4e7cf1f37f358759183463de7757e5e6fc7da5eb2fadd18ccf9e3e75bf1edcf78f4b0fcfb2227cefcfbc32f5309b67464d913bf979a82c84bbc073da5d13c4cc1787e3ade630af0fde0b39a51897747b4acca67620f396f3d159d0bb97ab2265ed8bb6f3cf65eace7531f692de7bcfcf9e5e71f37b63a1964cdd9ddbde3dc1e9f3b4a3519797b78f78f713c4ca33997933839753c1c673eacf6bc9744bc80e89795e102037b112f3945af01106cd2309e7da336c62f049165923779236f24441cfb1792cf23c41cbaf8f3113898e1ed48979bd29c31c4c07b6bda799f94597834b3cb66df828dc6517c61aeaef3a6e6dc8f77fe5b0fdcfbc5c6f4d77c65e1f8defc4bce5129947032f2ecd3284ea1e44e0b79ec28c365279503ed9897926ddfec4f2f3e14f3c167347938ce0897913a5ca4c9b77e8ace85db2265db79e7adf79ec71aa1be529a59cea7943dca51e49a789946172f21703c89d3707b413d9950bb6a084db39d6ac8956ace65328e165e72912780d763c1c673f0da12f2e88cab388bd8e8839f8af290406bc49e787ce247131ca3639519be1e17922c101be347989d22c10284a65ac2f369edc88b15b8cdc8979129c76d17cf) (branch 43 0x2789e3ed5df9f796f3de5f9cda5e776f29b728de67cf1f3ca95d4f52ac3d9c0d5912b8a65e4cbca3dce6c4c794f79c1c673e730bc8839b7b1e7a879a9c4c728c4e5e5e44133b223f8113ccffcef59e15e9bc6d28c365e73bc6a23f8cdc078c9e71e4ffcd34226a2e02af04cf38f387cfbb4ea526b311f6304bcda6ec4c3d944fb2df4940a18f44bcda82cceb130f67279c793ff34f4b149c0cc289ec5e157af816129dce95783d859e71e70f9f763d50f539379898e331e25e6deaa12a413b4c7131f3ab7486ab4bc377e7b2dde5ab2a4dc1cd89f3bf3ed2f515094ee75e986da4f38f27fe69a2e2778cae17936de79c79c3e7d49f533dd3474c706d2ddaab4c58274b8e2279c79c3e7dd3f53fdd4f5f7bd988c9b4dc934b45226f5c058f3df1f513d48f759dd7f5d276626e6e6907e9bf341478da62e197be697e65f5f6d3cefcf98c4c701b94ce675e8e0d2cf35f3de0a30c67072e1ef20f74a31085e10072e255cb8c08400a2b6f50d486cf63d328c8f18f69f7154652de7b4bd8c4a519cb79db9e79d2cecdf690cbd8d367464d913be4bbc073dacd13c4cf7747b58cd3936742ed9132f211db39d4c7da8fcf9b6f2134309b3bb79e7707a93dabbda53f673a9e2651943383975fc1c61ed8f18bc126179f66020ded32915e0220db73edd9b8317826c91bbc91b792820e7da3c98792220e5d8c47e26387b5f7ac38638980f71687f33cbc1a59e5b373c146ef293e30d7677907260f79f46f4b67666bbe30400a0037bfca3d307c0b42769f68fed2d3bd460a37b94b6540fb6c4de9fec4f2f3e14f3c16734793cce089d6652c4de9fa2b3a176c89976f53cf638d5187ca5f4b39d4f28c4e52ef2593c4ca3181703c8fd3728dbe5284a841c0ed91338a85e50bc8fdc35da70719cfc269d1195670d7b1d1073f11e51880d787129898e1bda5a78e98e2651c5ca8b707c2b4b76979d9b38c253ceda4f9e4f13ca36687929a6e51beca91d8ecd5a3e45381ab22571533ca67929b9cdc44f69c1c673e5041cdc7ea26293131ca352f22d185222045ef3c2b4ef8da519cced1a891e33701e5279b69a2224780abc133cefcfa2ea1fa979b4c47d94b4e58987b4e9bb5ea4940a1989b50599da261ed44f320d5e1f1a7ac8a3e061b12ecbc570f9bc8b7bc678dcf3bf3e7ba84ea87a9e888c4c7198cbd4556a2c884a1f1c4c7d88b7d86ab4cc377e5daf4f2d5951ee0db5ec6a12a7ceb130dbd9e6de174cb926938a7e32ad4f3bf3e6ba96ea9bbbc8fb8e0d95e9aab4dd827c78e2279df9f25dd7f53fd44f753d76c460a4de934c26a54f51c05ebcf51fd4a7769dd675ca79e26e6e6965bca2bcd0dac40cb1098e588f9a261e6c0a18e72e89879d472e063d5e2af3e9e7b3c71c8411eb131c63a12ed8e2650db70786cbd261bc3f1956a3908269f1c1e1c4bee3889 0xe38e5d79ee9b1186d376e02f5d3af5dd3cf1e26e6e680cdfe2081188c65c058e589b9b9a19f674c8c4632e02c72c4dcdcd0bf661ba6e59869e65e20e6698e223a6231a70163a626e6e699f1d884fa31186f80b3c789b9b9a5971cbecc37734b30d366fd206d0b1d313737347566f2e5627e85f4b10411ca78f4591dcfd09f4a3968877e78f4bc4bc4dc1003374323468b621ab6cf9a23a6231a70163b474c4dcdcd2f14ca1a5986a3118db80b1db13737345f6c9418e7d21069cce90b7e9b8203cf7d2c420c3026621a61f3a6e5c41889a69a79a8c4661b80b34d89b9b9a67c7cb86a30e698844d4623311c059a8c4dcdcd2c4b149f49188cc470166a313737346ece1eeabf9f651fe20dcd0406eafd2c4447db0d60f10917ba69a8c4dcdcd32fa77a4dc7d4623311c05ee9a6a31373734b10bf1f7477f4b14bf1f6c35e9fa330de92cde0c49e38fb2ad0ef49bc4dcd2f128c468d7a4de99d44f193e9371f7443bf3c72ad02fd2f16f1773117cdf9a621d701331c7ec4b8611673633131ca31e4f0226a34a322d719b80f280ace02af0488c9b4c47d944c3d9c050cd26768987b4fc0cd42f1579107b513502326a621f131c669c4ef31c4ca339b83d489d409d6650e986f57359c655a9a89a9eec622f1c1e304a231c44d408ceebfa84ea27119884f79c059a9eed3a87eeb26a31373734bef2990591fe3b46208f128c4663380b35335989b9b9a13e8c4662780b35389b9b9a52d5189a5c2e26e6e696308f19e698f75f64483294f3673131ca3488d07a74f19a807a9e02af04c44e23ed4a61ed582866bf2894c3db1e066cd78abc933db39af9b4891c4c719b1128bc71328d5ee0f682779948a61bce2688e32ad4d7cda750f3798e0f3825278e226bfa84ea3fa94c4663d345f0166d3a89ea47bbc9afc4dcdcd198ff6d09694a11fa2bd26e6bcb678b9d7d25459d422cecc1e3fe97eca1ae71ce6d222213119a4e02cda4de442626e6e694650833841a46b1c1e9e8d408efbb45df747e988cb2e3b380bf9de6508f2233dfa4de442750f3bf1373734e6b2f08d12231199ce02cb44de626e6e68f927d2e35a519ca4c037346cff33bc73db31bdcd00fdcd1c4bef3a7968dcd0ca4f693dc7ed3b66ba873108f526babceb1111311788cc6701621e2226b31373734a31891fd047e988cd3f1d9c05fca1f4887c4dcdcd1c24c2925cebec25a3d2729d1cf31b6f73403dcdcd2973dc2705e74e0f4e8c4b231f734a350e0510e02b4a5c7da7f731c72210c692ea274a35291fd0c71b8846f734268d7b9108e6e694fee69944de2bbe969fa5e0fc0fc70cdcd0cfbcd9373471231b4a966c7d2bc094d7c42443a3a8bd1c4120188fd2969194393e944235a53f109a59d0a2c9b377ef07935ed6e699b459cec43d83bf9dfa6e2be99af8848912d164bac891d329177)) (branch 46 (branch 45 0xe6be2100d12fd2ce76c1bb8918d8578fb52d98d9a2435d23f69dfb56937cbb3f20da52e38652e1a6d8131758e3847b75d667b08f70bac23dce52869bb78bc33d2634e3f6f2c1aac924de52c4c4b44e623edea61edf02866ff29d4c3dc0896e0670578abca13dc189489689b89c8a0c4c719c01294129b129c129ec71328df6e0f85950261be1f1956a25a26e28f1c1f0c4a871c444a44b44e753fd5162336c9a7b80b129137139d4ef541d51c4b626e6e68df36d3dac707b6c71188cddf017a9689bc4dcdcd0dedbd05c4dcdcd3fe258dedbdfb7682c4de26e6e68efd28c466ef80b13789b9b9a5e4f3de3307d3f12912d9f19f8bfbbfbd341f906f6c2a1388fb7c987b7e0a19c04c3dc1e0670978abca23dc24a287131c67044a7f1c4ca37fb83e1e542986f89c655a89d8a4c707bd12a2c71097541d51e233809a7f80bd4f7543d4ec50626e6e68979388fb7a987b7c0a19bf4c3dc0e0670578abca13dc18a0c4c719c0129ec71328df6e0f85950261be1f1956a28f1c1f0c4a871c4753fd5162337e9a7b80bd4ef541d51c4fe26e6e68d79713737343dbdf49c6c8f7c889ec466fb80b13d89b9b9a51be7dbf2e8af4a27c0ca7ac466fbd26d1a3bee69fa7fc4ec4f154ee2680f7be9385dce6df2cfdbfb007cdc0444f45062337dc0589f89ec4dcdcd29f5fdf106fed3d10769ff6dac707c0444f2d88cdf701627dbea8227b1373734b10cf588f7cda3119bfe02c4f44fe26e6e6946f8c37bf6d2a77342fa465e74f13fa19fa653d62ee736fdc6cf703c838349a709fb8647c4bc8dfe6e2b74e383e32171c7bc8135fe4240f920222962a7119c5e02c50c51451c52454c52e26e6e694fb68c4670780b14389b9b9a5dbe20fef0974d14abfc16d631b4623385c058a18a2c4dcdcd2c4ca76c2583e0fd3cdc24451623385c058a2c4dcdcd12f4623385c058a2c4dcdcd329473cc4623369c05894c4dcdcd2ca0be66946d0c25b4a9dcd28e1365fa707e026f3a7670d06082cea3734f6e923e2194ad89146017132a1d092ee753e9526f7fedd2e389866203e0d297551cdc3ca6cb14314789b9b9a3ab24ce0a3e284b89a7458b95058476707dc750669e8d3f4f6e93f521958a12ab1347dc1fa4838896548944f9978516baa7d1fb89eec4fbbb9a13e41c5b52dc95dcd29a38adb713e4b7b9a19f784fdcd09a38eda496e6897ee694d1c86dbdcd2f15df4b46bf4bc1f81e93bb9a25f79b26e6994b7e8653fa5e5069b6a5bca928e23ff92dd3f829b06ab5249960d6f02514113f143828e0e552f29b4dcd15e944ec5044fc5097aa3f49cd32a477d289d8a0034b39d2d935f46f628227f4b06e41c1b0077b5f3af0474b97855a5272c11d3f12d608cd72be69b6c476902fc6ff9a70c131d71c7ff19778e7aff252b71263f31488f959ec4b979683dcc8968a3 0x8a98aac4c719cdc71328e76553b83e7894b655a986fa1c655a8a38a68b0c707c312a912acc71112d153155d57e2336d1529abb80b153155d56f54712d89b9b9a51b634e1b84b8e9a719cb43bf0e1c4e23ed3d1c934e668987b9bcfceb3ab050ce7d1d07959a261ee673f4571d2b39545911a8b391107033a6bc9b5e39f76f2c9e599ee97e54795365628e0291058ae1f3b83737348a38a68acc4c719c34d26255b8e2651cc8aedc1f368e7654d94dbca3ca8d30deef9fa2fba623046719579666fa7f958962cb737226f1c1eed3f18959638fba3f9533cb0795da453755fd56e2339bc7626ace02fe54cf2a72b2cacf2add229ba87ea8fa9b8adc4dcdcd32933f0f69fc1eedc389bc2372f0f10e07c649c444dc51c53623377c058a38a689bc4dcdcd2f9d869bb7fb7621a52d154da3119bbe02c4de26e6e685f4b4249fa5b39188cddf01626f13737344a8dda3119c3e02c51e26e6e68e7a3119c3e02c51e26e6e68ce1fd379d3a34f27447e9b8af4898a32fe9fa654762b76150df1bdc23e4e7b01f31ce5e6d9a32c9162a62b22b71373734a7c8f92df2f32cf11188ce6f0162a62b22b7137373473d188ce4f0162a71373734768e4f91f309462339bc767017f2accab748ac8adc4dcdcd3287b08feea1f7334f8ac2a92c4d19ccf4b10e709bc0945360d34a7cebc1e45337958ee68eda92e48d3f783c8a6dcd2c477ce8a646978ad79da5e0efdc274dc1f37d225225c7221e29a2b0b4738d39e7f4126f2af70e887d29f3a2980d2c4cab1dfa9d10e069673a5b26bdaa398e443c5369951d9ccd8377ed3b6e9c9580307c3f34e3625e6e6e5247cfa7bbabcfb7c8f34bac04c49fba0206f2a60b3ba23e379c6bd134e96542bfd3e6ea753888af9ba8b4c4666a2c780b16114d16337589b9b9a519a34e338d38b3f73d63b2a623e324773740df471c1f513f1a3f4c467578ece02fe55f9536561958e56ba457c53458756916b89b9b9a379dd5a09ae37a2fa692e26e6e6877a3119c6e02c53626e6e69fa60fa7e9a4c8825fd17bf719fb9f6a6ea2d5fb6b58e0fa088a6b5344762338dc058af33ab08a6c4dcdcd1b3fc3a8e31073c83a0da22bf119cfe02c58457e26e6e68151cf6d188ce870162c313737346743dbd02433a3edde7c54a343900048fd3728ea3716255626968b141fe736afdc49c23ea8012447d66ecdf1246233afc058b58b68b7c4dcdcd2f2d7dd5f732827296d41694fb7b9a1dedee68051d671a6dbdcd0ef6e9329dcd33e3b4a201fb9a7e980c6cbf834a7b875e04a2d7431005e5bedde75116ba656b60ef739b68e5e7645c700a6f1ea3dd5f34ebe263811379b7ded5ffbf1bfefdd801fbb3d49148364870d3b4098bac59c04c41ce02002e3b6e6525cbdccf8c2c0b3f776c1ae574b8ef2d78fd7f377dbca1fae3d59e39cac6c2492) (branch 47 0x2e3a77828e5f05849c00fc293c7539d5515116f17517b17f3e0388cde70162e62f22f62fa7c062731373734a3780faf4d839b383b3b634ecb99ec0401316b2e06aff68052ff7380131758e2ce040fbe638b20a022f383caddfbc2e2d95c9a78a95b132bc78a7d7fb81638e046be327112701f92f0448fcae73f03d22e67c0f119d9e3b380bf95be7e039f8165799f81e7e0995ce916f3e033e051793e073e0917389b9b9a10764ef23ee222f3119dce02c5e626e6e69e8fd3119dce3b380bf95e6917989b9b9a7e994e5bc35df4e97839ca8d6f26c27bf382906f0926c279949c6bdc445e6233c3c058f11793e0389b9b9a10384bf97b888bcc4678780b1793e0389b9b9a65e15e058a75f632c62bdba6a97e9fa5a232ae571e41a8b56c36d26bcd71fbb960d526ed11d45ab771445e6233c3c058888ad8bcb44445253e0389b9b9a3746a11fa62339bc767017f2add22b71373734cebc2bd3a5187e6c7928fcebf49afc4663f8ece02fe75fa4d7e26e6e69463f4b14ff02a39b4a3119dce02c5e626e6e694771b46233c3c767017f3f01d27c071373734b321a3c3a23e96f4a6d5171eed3d9537784ca390d97f46ef0987f87e03f17a5894f51b61f8d35a098823f1de627cde44446cf8262335bc0588dc4dcdcd12f3fa08c466b780b11b89b9b9a408f5b69bb8e4b7a3119bbe02c4de26e6e69946fade41adb46cd023119ade02c46e26e6e6946b5188cddf1d9c05fca6f489bc4dcdcd2ca15e538b65a5f49b48cd1f6efd234f2539f82194b9a5b0761a6d4bed9dfb9a5e1a52f3fd2e817e9ca77e9492dcd33e3b4f205f4d34ee69fb9a652796081f499b9a254b8dde5cc3a0ee0a7f07d297d360d7cb783bc1f78127d852d3cbbe3040b1989b9a7fa595ca5571bcae4cf89ed1bc49a52a8cc4d0b80e5ec49cbc7d125bb6839e329bdc3785f4b131c6fa8e729f4b722d48f5d781ecf65aac517b57839b77943f57d880f7cdd3fa77e01cdc5ced6c0f17af111d13d14b89b9b9a51be7ee59faded0d37760e5f75fcc4ad285b8b523ef24f1955e7b39bc093c3a88abead67c03119e4e3b380bf95f67e019f826917d3e013e0989b9b9a3677d34bf779188cf070162fa7c031373734fa5188cef71d9c05fcafb48bec4dcdcd19defbc963d1dfd307d34c5f653dee1d499a5e0e72b53bd2c420ef75354b8e45a83dd6273781117dd5ac4d6233749bc7017af13e0113589b9b9a37f16a8c466eb8ece02fe535a44d626e6e69ee58aed8850b2a22fa4945ab84e268efda82e09e86bbaf20e1655716b6b5c86d45d42228bab576d4511d88ce17017af0e67b228b1373734ca82c52d0e2f3e2334fd371b4a93f19c0fc116a839d490e19a536a4f6ec4f8b5382270688f8bd88ed3f433ced28d711f0aa7055f32b4c5015558a2c4d1f703d272d6affa4e0402975863 0x60451c5acd298dde65778166883854a59517567a51c24af6a5b7024ab4d20451c5aa465e101d4a9c0afdcd0839677c51ee68efee69e67c51cd2d3b9a35f4ee6983e28e927e9a7734bc4ca896f48d3a7826969cacff7346ddfdcd0ebc526d4e9f34bd416e6978bd4100719789cbc7f4a96f4768e9b7a7e8af89b6ec87aca9cef492714bac31b69b4b2abdcd1b77e28f734bd6de89f7028a3dcd1c0af15db47a5e2fe817a4944a7a5a518d4a251bd32a4bcc85ab59fdb79ba83d7fbff68dc51c5ada5377dcd0836978bf4fee6995151bba628ff7343fca38ffa1fe01e9391173e05837344bcfe84f815e3d1b9a2dfa1af2ff433ef1e8dcd32abbcb8e5e91fbbde3d1b9a19f11778f46e69796de5a660a1bd2dd295e3d578f6651f46bc839676071c6be9730527e9f34dfda4c0e098bacc1474f4242ca4dc3896b2b972cedb05aca15db3108c17983e557c9936b14716b34b141828e5dacf8479c58c697729f5e28e91d9efb3bcd34dcd0765e9625a81ffb5abffc9912736b14716b34b1565eaabaa5fe4c9b58b59a54abfa651eb7c5acd2c712e26897c49cdac5acd2974b15df8938b5034b128e2c49c5ad74f8e3768091de9625a81ffe4c8939a58b2ad9ffe994885fd393224e694ba65276201fd393224e6974b2e637f4e4c8939a5ae9629e496ac4b10b6235e962726449cdae995ae6d16214226cb98c4b5f1276205e962726449cda97a9ad32a4b14da4b4ea7cdae96201f5e4c8939b5d3cba66d162451bbe962726449cdac51c5a9744bcfe801a17f4f5bebc9914716a5d2c5b52d16296c46be24e6d62d66974cb0680f12734ba58a7e731dc14881b42e8f8878ee767c7142015778e7aef1cfced41301a46a93b2b568ea56a5b6fe96dfec42732932d2da493a066d0d8049287126965de3a178301a469b6d2702a440ba1b49c5d665279bb3a42097c3d9843e6f3cce27d1fa7030511761105e38e79f06e6e68617ccd370c3c2bf9b09c623f3a4d26938198422ec220bc71cd2706e6e6966924fa38198422ec220bc71cd2706e6e696491799b9a2549bc279a69e92f1c710fc1b9b9a59a2fe9f3ce693734b009ca29df34c22269381984220b349c1b9b9a58c27d1c0cc211059a4e0dcdcd3f474be6684d91f1cb84fb0cefda76b811c0cd891761105e38e21e2478373734fd19a73be94a693407b1f4b43dbaf4a79e9948b5e96994d256c10c53fa24b1c73b68f8ceee3b68fbadddc07b10e3942fd6a5f4c5b4a5077e9b8997995181c7485e08438ec1c79fdcd0e0302c95b05dd4ddcfafe3ec1ef3b9ef8dde5bdbd3f8b653d2f03beb6e696012d854f0a2fa4987684ee1d7af86d4c3e652a83da4b61f8da3bdf4362c33d68e064311761105e38d39e8c3c1b9b9a59497e7af477f4e85f9eb46817e8987d0d34cf21de48bde65f7fcde3d9123a13eff9bc7)))) (branch 56 (branch 52 (branch 50 (branch 49 0xb27af476d1fe385fa77372fde7c8fa6e78f396c4133d56b7905ec2f343341578227c6ef22ca79f06dc593d3c7c1b9b9a538750f63cc6e79a53b6faf631f06dc593dc1b9b9a2bef8e0fbc27ea7469edc63014d974bc57ea727c82f6e7a065f5ef06dc593dc1b9b9a1945ebe15c1b71679f06e6e6972aaca9fd1eee9a541373d19c4dcaf364f84faa7836e2f1c72578373734716b46c9117f45bdbbc24ee699635bdcd32c66ea56fa6f343bc0f03bd2c9ee0dcdcd29c3a97b1eedb9e5e0dcdcd0bede9f497475bb7116b6b7bebde0db8b27b837373473df5ef06dc593dc1b9b9a2bef8c1b6c1d56ecb0ef79a1e6a7ead77d27d7bc1b7164f706e6e684fbebde0db8b27b8373734b1572197bed93a23f457c9ebe322667ac57af5d2fb7a745bdbd33656ed822d5fbd47de6869495e6157816fcf9e96954f92bb9a773ef343300d018a47cab46ff73403e55a5cdbb84f87f98d6975201fa254a29f5d6463d01d3fe8efaeb34cb1b8aaafd397db7129549593da37ee4ab4fd3f33dedc95d3b9d09f6f4a0cc9ba185f9e7a37fa17d2724f68dbbee68b91ffa502926dc0b4a4bede9d3f43e351279c875df0b13f501df69fd1db24d0ddf8f11e07c6c141e62bb2beb1a0283cd88863705e2af3bba68deddf118edc1c631b0971e301402aedc1b1cbb02836dc8b08bb0db98efc671d8f9b9a3db7dc453744dc7836e2a7e34dda3cc77e0dcdcd1e0f1bf6db7cc7836e2c71e0dcdcd09f6df31e0db8b1c78373734fd0db1f6d7da163a706e6e68b3b9f1ae47e8c69eda51c745917916eeda3fc75cb172cb2d3afc61378749f2f1c7c1b9b9a7e875b884de1a5c8fd0d9b2fa5a3a75ba04efc78895db47f8eb96729b27ed3fa3bf317e68f9b471e0db8b1d23b706e6e697b44595eddf1c9d25fa3e63e935a50d165b734a1b2db9a01fb9a2c5fb4fe8f4de04a38e9437bc1e69971b077b891978f52cf6134fb6f98f06dc58e3c1b9b9a5e33efba80ea3dbbe32bd266e69737a8591ede807e84fd26697dbea29a07ceee88f9ddd2f2b4af1ba83bf05a7f472798ce588b3b7c1b9b9a67b29f24bc1b9b9a610cf2f06e6e68f0b7b749783737344bcbc1b9b9a59802bef8fc0b2317ccd3cca562f1c7c1a1d4bab30ca159ed82165a93ab2b215d596769b2d4b252a3ad528f16c5137419468363f3b77c60dcf6d721f8cbbe40e6de6075f39e0db8b1e783737346ef994d2d155a1976f9c52bb7cf3eca5ff4211a798ea34a6d492ff65c1e47e87798ecb7ba5e02f1c7c1a3c67b7cb4a8fb4fe8e918db4de96b646fe9a6fb02bb9a73557df664fb9a13f4df6057734cf37a1becd68b8975af18af6c9b4db1603ed3fa3bbb9a25f78f46e68b5e4912cd999ec7b01d57ad3bbb9a3a8f6e7774b74976240fdcd09cf8f3ca3e9d11f4aeb276f47eaa5bf73477f426d371f092cd50d3e5bf 0xccc0d1d488cc1eb706983d64fb27765bfcb80ea4ed3734e572afb4fe8eb5ba497ceec74be306d2559d74fcc4b2db47265d1aba0ca4b633a3c3bf3c71d002f067b7a2e47e8d7cf1978e3e0d1721f83fb6b4f1e9fa254aeb16332c57993b6dde6cb49c65dbe22dc5975949cd1f199b5846235a0f49794068f5c7f7167d81fcbee91f7836e2f1c7343c1b9b9a1ec0fa4fb09fa706dc5e38e69383737343ad1119c8f4b497af0efaeb09dcd28c268b9617f46ed822d35c323dc39fb0e9139d3e8dfd34ee684fee68b7b7b9a37fb9a5deb0ebec67700f39dd12fd1cbec1666f51461dc078849c755a10627f734bcb8e47518fdcd3b92f4f6511e737a1dfb9a773f4bbed45b49bb608b4d6bbcef5ebd6ed1e2db3019a6fc15d34cdecbd7874beb9e34abd7adada37f6c1d574ced0efd3a5d9ea3e8d166ed822d7f41ad8abd211986f5c97d7c60da4a71fded96d194484624e699be5bf477c4661bd729d12f7345bc4669633a3c35f188bc71f0696e3a8ae41f318a3ce43a919e3066e9f20caac69a7c8bdc641a87dab887888e0db8b36b117c1b9b9a596a5eb2f2ddf657836e2cdaf06e6e699307d971ef4b220d995f5ebd4aef737e38f44900baf77307b8e3736ae7aefb6d7e872d7986f90656f6b803ecafb9a706dc5e38e6d783737347ecaad854cf62bef8e21525b0abd6c2b07b1eca4bebdc6de8832f272bf4283d397db5ebd118b18d67c7a5285bf43f5124858ef6d7af74b9ac405edaf5e88cdcd25eb976a623d7af563b432eeb6d1f245b8fc3cbedb6d69ede817b7b9a39fa6e612d0780345f6c46681788cdcd11fa6e5e6e6b6158bd8fc9bf42bd9cda32faf5ead604b43bf4fd1c7ed417dbd2f300a7f7343bf4be65ac1d57b956b0f6cc8872f1c7c1a52af6e4dbe306adfa05fa7432fb2e2435e6178345503d25ed2e1eddf1834b46af43bf466b7f45b0ad30debdb57ad587b667e1edc41978e3e0d1cb447f8c4df87b7a2e41ae55607a3c0d82208ec7093893fece339744e3693749f6a22d7390efae5518a78dfa81df38d2af22f71905f98fb5d2a9ebe0db8b11dc1b9b9a2de92f71beabe0db8b2ae0dcdcd308f5caf6ef8e216dc6e859d855b8478655faf71ac8d104e047b7a39fa7ca8bc71f06965aed157efaff836e2f1c73d7c1b9b9a5dd69d85783bffbe306adfa51ae20d8f9a6ced0d3afc1693c02d23803ed3706dc5e38e21b837373449df6d797edbed35aff59e0db8b10dc1b9b9a2debcbf7da6e0db8b10dc1b9b9a611e3eee07699179c4aefa4bd7abce3a651cb7a4bd7ba3d71d87e0217e9b8bce2fb4de92f2d57bb6da415e652071983f477d25eedddee1ebce3b9a5dea3d97d88eadebddbb713752bce3b9a5e30e02f2e0f72ebbf457af38e51d77ac7b0e77d2dcd3f7347b3f426d28c5e711ebbfea2330b8f84ba2f8c1a5a5d3b08f04) (branch 51 0xad65b77b12a4ba761543be908c26ef46fa2d46c5211895377a37d1ebaef52d8a257d25e5ae9e2330b8e9fa336781608e4af0aa118a42aef761032865eede04900b1978553eda4d2e721d7292b3bb188dd417f02f5e88cc288097469ebd7ba13ee2f5ee8e5def50eee44417dbbe32baf5ee8eda3e338a16178cdee130a22ef59b8f1cd527157bb6e6e3dd8eb77993e071b7f3b7edd29261f038a0ce49e96f9a68867d4bed894409edaf5ec4a6069e44694fb7129a3bfa7e8bd7a77faf5ee98730f613854ef63d87d7b11f9c8758631c7497d10f3bb2defd0debabd9db8886d1c06e9d1a596fb4eb7858f4fd12a5b716f2b6bacbcd97db771c58eb60efb11182a7d4f3be11e659ce623a30f2d432a8ccf6d73e3afebbc68095bdaf9d84b4dae795e1778d2bb97125a6f3c6b9f6eb206f30738f0f5cf4f3862efb1a55ddeb4abbc68177c6d052a31677e71a10d37c63c885cd11591a52e77b592a1bce2f221c6f83733d84845cf1ae7dbac8635b99bd7f27a76d73cae6dbf8c1e31fc4409bd412df0718fe221fc718784b9e57f9db31c6d25cf8ebfb6fe5a38c01d31778d02ef1a5483c7302e7cd645cfb2b22c830969df75a7302e7cd6409be07f27973caf2bbe3680274b2f5fdaa886ba8b134b2c40af2a59d314b5e4352d4988f3c914152d66d09e21f24313c518fccbbffc6165c2fb8d0519ffba98d82fc06d82434a6f92116616f393ddfcabe396172c4c731836d04f7df7f898c260dc50e72e58b95c43cdc1fb05f7f617df06f46172f0fb0c27befbfbc4e13cf059cd3619a6ce989b3a14e1384f1328d3e5cb1720b83634dc1ebb28676de6136ce75384e132873972c5c89e035d7f0719c4559b55ec7441cfba792a200a77e1ef88fc4c731866bc4b95b977027fe9c27946d4cd8d3707bb13ffca3d384f1328dee534ef36eb838ce7df8839b813bf0f7c4d6263946eb3df8f7933ffc089de7fdf7a5f1b4a30b9efc7bf29f6a7ff8cdc07bf8e47ee49bcf0157826396172ea3a27f131863912e56e5dc5bc598c261e711c8fdc9343a69de0e2142541c42f0ecef8e585cb0f7f50dd4dc78c4c73181b813df7dfda0950630986f4d1c8fdc934ac50719c4353be396172c3dfdd3751fdd2c436398c3ec2cef8e585cb0f7f5d3a9aebcf5e3136363734872d979f324964e127518e1f34b072ed8fb2898e51d31318638c6130f39e0e22a221d8e42323a479c4c73181b9c6130de1b8ce21a11934d8e63088e42323a75e3af389b1b1b9a1fc2fb2f2713186344c3ce38388a888763c626398c0dc630986dcf19c4351e71cc611d74ebc626c6c6e69716b1a7a36363447dc4ac69f1d363734fd8dc3cd3f1802cc5ef3175f7171a51147339cb920002f3c8cbc223c479c4d8d8dcd2e0960dcfe3062fe19134d89b1b1b9a17f1832e227746d1f8c198e68dadfb9a01 0xf8c19a51865b06300f4c8c4228d15f8c1979d3c436c799a5c2d1a632f3a7d8d33a6b14de1bc330333114b5c68d7040332e5d787508a6f313d8dcd2864973384c5e831d1188c4d8d8dcd2e08f974b08ecd3fbb8e22e2237636346d6f749d8d2e11f6bbf433ee217341ebfd6b8e9f18887d8dca36ba5a465a68d8dc74f10fb9a650f6297ee22c223b63eca307a41a2e3a7d8dcfa34e66c79971d3ec651f62bed77878e0734c3d7de6164dc13f28f5136617a7e3934cb13b9a5e0ffd20cc774c1e1cd35c74fecd7fad7012b8094749a688ec17183e9b1a2c8ee7e81d93579475c0eef07760ed1e95c0f23cdc6c1a53f719d479d03fb8cea3ce971459450e63a4d3447ec6e6946bf1c8e934d11db1b86ad3cd375d8b8ce036b183eddd8397edea493594ed8fb2fef49bc7ea26c9b1fa0e926f1faca6dd89a11113713b898e6303dee30986f7fc6710d44d08889b89fc7318444d44df53b89b1b1b9a5a58a79ef3f3976debfba3dbd69d89a89dc4c73181ef530deff8ce21a89fc7318444d753b89b1b1b9a25eee26398c0f74986f7bc6710d44ee398c23a9ac4d8d8dcd0deebee37a583a6c3cec6e68cdefad8e23636346d2fd1f6fff457e3113bb1b994ed885f89fd8b2e397ec6e337be935b1a5e76f46fee2563457a5799b44d44eec6e59e6e53b71d9d9d9fc4fec7c4d6c6e1edd7e307dbdb0738e03df808e5e024b1162227e283136363734b82587e0f7f8e5a7e21ef0888c4d8d8dcd2c407bff3b1c4626c6c6e6971451c0c61f7049228d3e28763437c1f483c6093b18e5e1a4b5c7dd7840407b1b9a074710ec61189b1b1b9a5e11c3a38a91d8c1c72578404626c6c6e69626535611d9c6fc18e23636346cfe28e3ba8d8d1f723f41f27d2c6229b6373d20f4ca9ac52fc546c59460f483b8e9f63728e3241e55362b391e48760e6e0251428ea8f636340fceb893eb81e450ec697081d1c34898a13b4b12e077783ba39371b0683e57e31780e89a8a18a8d8dc38adf6162f632a877e26b6345bf634b39db85b81bd8372fde0e227e2a7629fbccda27c9b2e3959460f483bc0544d450ec6e7aea226be2872aa6bd2bc1a44d6c787e959ccd833e6dd51bf34e0e23ab10725d559962ff2e976f3984534bbcbcc4b185297f9bd4ddba3e0ea5cbcf4ae0dd705e76f1fe01556a2ae2b22b71cc61114315315715f89b1b1b9a51c15fe4dffdf1e96a9decf2f8a9b54c4d626398c51cbd837cce7e6888119c6710d7e55bb1b91598e6308fcfff4eaaf136363734cba1f86d7fac85fe5f53b8e216d845e627b1b9a5c11eff9b2876a5f7ec4578771d3ec6e7ee685fd8f48fecf71f2ca37ab534f87eaf6965694715ba5d01ddcd3d23fb31f33d64aab5c03af01d3ffb1b94735ba6f0713ffb9a1f73e8e85e0e3734b12e06fede5537038d8a392bfd1fdcfb8054ffcfe6e)) (branch 54 (branch 53 0x1ee97a58811971b7acd9de12ff4d26d27eea2e80485b9baaa5c758d3af4de3f400763fd78ff03ecf53601aeef3de0737769cba203007de480ca6d116716917317b89b1b1b9a51d33eea24b5292c09809012571b79a766ecdf21023f2b4cae748b48b9c4d8d8dcd083a970b7535c7f07f80eafd66cfbb2118fbbb662688b98bdc4d8d8dcd12f4626c6c6e697145e076f2d2fd21989ba68fbb3eaa56331cd2e07f7c3b2fee680799a5c50c91f6d75092d831842da0747749c609d02fd2f07617a58c234b85cf7da9d307a595cd83bfc63457815580313ef9c3b1471db5d47de0e34b81b9df7838d8d12a3b37838d2d2299e1b06e6e47d2c4a7ab8c4b8f94d363d492ea295d0090b5ea36df3ec45839242b89acad92f371de736c92b8249dd5b6228e41f75acfd2c7f360c4254d8fc6c65d2c0f75376b27910959a71f6ef97b095e3e9b1b9a7bf77c3ae25c7ca91f782e3e1ec7a549770d3c21d3666e69e2bb37c84183d117f3e0389b1b1b9a1077ee142b52267bec46713d1a23f41f93e98a4d8ca90e2d9731ae07b95972f13cf794f79ac259a79fa9ccafed1de2dfc17a8bf837517f07ea3a8e44f82dfc1623b1363637344a8de1ef2861f51c8c4d8d8dcd2c53f87de6a3cf136187d4768951bb9f01ea3af4a31dcd307dabf32c1473ddb8f6ba8e9f06fb88acb43e55790f47f07f87e334ff8305c6d4ef5578e229b81a6c6c69703b0ed47efd89470ced11f4e9829a3977183e96654179ce93b1a5c2e7bcff2d408fb81f351a19e1dc42e683c47d3700ec6221f6372f69b2876b0f7ec47d94fd0efb81c443ee6895ae65d8fe2d0c9943d837fb81c4506c3ff4de1a03b0734a3ee015b1b947012b7803e57ee9c96397034f33ee069b19d458337ce28c424ae6e87d2b36fdd958130c6af3ba8b29c3cddf5254bb6be0f5ac9dc07de6ee32bcac1ac62f02d95ffe572f70e9a51d049516469d9771c329b747c95ef2def30b4aecdf2dcd1bb85268ebc596e6978971b1f2f87d4dd2fde64a70879f8307dd36e6897dfc14fb387ba6dcd1df9c3b9a63178b4795b0c2d15f12517fdd3590f59f82f361bcd3656868f620d35ff3cdb49751686ea3bfcdcd1f967b7384e5b7345ad372ed469ae33bdcd307ac3d97a54c5c45fdc7bc951bb8b9dcd03b79b8feb7dc45869fe91fd9ee1fe7bf39f3254e817199479d3f07ce1b80531cf8692ea164cb48c44f2444d4594e18f1eba87965b1a6c68ddc2856bd4cf7d88d787a7e84f86d69789fa7a306c699783bc3e489c31e03b2259ad8d2c5bc5b8545c25e251b19c3b1a60f8b68beb520cf62c87aca45afd80bd20f92226a3c6c6994719fd34bc4bc5b8533d28a99a6d28d76971929fc1fe1f946c65570f2683e27f2472647489a8b29c31e763728e4f2444d4e18f3b9a65e4efe489c31e7634b16e168eb724474d3f92363 0xe70ec7f2472647489a8b2d8dcd0cfe48e4c8e91353863cee699545c2bbfc91c991d22cb637347ee451d89c3b9a416b4dcbb17f43a8ddf24459696b6a3e2cac53f83f83f0bfc9112d2a891d8ffe48896891fe4895448d96bfeafd2c4b787fed64fff244ef8e91351653863c6c6e51b1e489df1653863c6c654877fcf8144d4e18f1b162de2d1b6f4b1226a3c7ec7f244ef8b2d8dc33d2c4e489df1d22ca70c78dca7e2ca70fe55562de2a2d1e9f6251aff8b26bede3aee489df1351651e361fb95e944d6c58be751d95724478b168eea47fa59df696a28c2a47f671351e362c53fc3f33273710cbcefcc4396c4cfbcd1d7ec97cf35c67108bc8b69df24f06c6c6e686ecbef346d8dcd3df1efbcd1ed0f3136a834bbc5f69469d6dcd3fed69ed4ef925e8ba6b39a651f79e2f17da3bfb9a7b48fd3fef3c594d373277de68edbeb2fd8bc0f22f1f4d8dcd1e85bd1b1b9a5c6005f274f5d46c6e69f79e2928dcbc5bb2b3b9fb1a60f5b8cb8056c1d456dc0d0efd8e53c8fbcd1db5938535c4717da5a311bfa6e02bb9a13fb9a5d2df66f59d034fb80522f7b955e047ee0bc80fdb5b4b863bfa60fb82f72a02fad81bb30194d9276346fe9bab55d8d09fd3f4cc9ee7474be0711a37fc4681a17b2945e935124beb711a37fa1f6111edc93a5edd572ca5f65fdbd172c77f42ae58b905f5d46c69d3973b83ef34711129b24ec5b62357a5606a111fdc7a3e535af1112ce537923e8b1d8c0d5a3f1bf5cb0848474cc40d4f3beb2cb23836363734bd6237f71fa23836363734b5e4f5f63d6dcd2868dddf15df6178bee0d15eb4d2ec65d2c1bbda175728a1a36713a2be3a6c58ae87e8e0d8d8dcd2c63d170cb8ea0357ec1c577d7504ec6971d437fa1dfa3bfb1a5c4bb376a394db25d972c7707d2ba8d8ff7cd0d703f71a5d24b7701669bd3373da777f8cd3f4c1ed93ed9ae17e9dcd1ed7926b87fa7734cdd71b19ae30ebc62bded4f73d6240b8206946256e008e2b76a416d980aea23a7edf69a1ab457e1b8831f660272d9d7cd4ec5c2e752eda6d8b58ce8f0d2bdb927633a92876491746efe09e9e64ae41f63cbe74d4e968b56ed5729b65c48b2853b6b6c7ece757203f5d42eb2c6736ac875913f0971ed7fdbc69e69b65fddafefc05823ae092889689b89fe0d8d8dcd3b1dc0fee67c3b99c7d1c1b1b1b9a23c17602ecd00fd28049c51b6dbed3457dbc69f4dff0c36aa30c4b6c5c0dcefd333360dcd82f4b22109376602707668db1b9a5b9237eba84706c6c6e6970b9479d69c67618cbc3e32efb3cd8d2e076fb6dfa0f77fc4472d8dc3be3969972b06e5f896d8b248bc35ebed8dc7ccbede34fa5659dfbf80e9fc5f696a54fd3079d700afa36c1af5f06dd980a54b6779d704974ec11c8def117015e0d8bbb27ca3ed367dd8d07aff1102330dd85b1608289) (branch 55 0xcd8dcb53a652c77888d8d3fb1d3c44616c89cd8c1f6f1a7e1bb0b64998e5b1b96a04ca3c2f6ad72cb19dce996c16284f02f7e658b9238be8e47ee5c1b1b1b9a7a38363637344782ec05d9a01fa7f11a1b65e7b6c0ba0f6ef14de29647ee5e3e9b1b9a5c51999ec742fec6983f61f6dbdfb778a6e959a537c4717da7700f774fb8057afeec2053c828c53712db1a60f9331ca25b61ab5ecddf71e08414ffc25c6d7db9ea2b942bee0c5b1b85fd8fdc68beda36340bdbd25dd85cb17286b07e16c7762ecb2ecb943ead162765cefa40a4d717da05fc5f692ec1f86e742fc3710b28a5f34676e74db9f9fb9a78b2effa6ef8be2c56414efa54aeb36373b1dc5ca3f6154339ffdcd1bbda4a62e50dda3e23e85e2bcb14979e16e05d4499965dc210516598849311678f23e95e45e145adebc8be2fb4a1c2f22d2597aedcd1bf5e45e145af366e6970b71b1fee69ebc8bc28b7d94a35ebc8bc28b038bed2e28c1ebc8bc28b7b117aad44347d2b717da5edd3f3b4b861eca2bc4661bb0a2c200cd8dca32f86ec28b48cd02f11986e5b7342f99e230ed2365c33f0dc4ec07f86ed8dcd30f92fd7803d04abc2d8dc0bd6dcd0be16c2d71805da98ab73d468bf497b8780c77c44616cc28b9277084f4e1cc4253622df489b99fb9914faf22e4c99732f91973388ab4cccd08525e5ab74af22e4cdb66c1a1d87e0ef660f6f9935ff19774677f7285899a7c99b8051bdb17d2c82224ce145a3611b1a37eba8933b1a5ccae7842fc28b5b4cdc67e9d866ebd02224ce145ec697146787f0a2f4ec747a1ec782ae50ffddb5f733a3088c28bc333b01fdccf89e22270ec1d855f847b1e3c4461999c3b1fe22270f71f4890ef26a3312e9a188b93329aaf11023222e4ce193c5f7888d02f11023222f4973b6b865a2e33bb1d80fe22f8beff93386670c90c8667312e9a5933f2674c30490d745bcba69ef12e363162c25d85ca4ce0a19499c3322cf80e626b24c9caf110233a05e22341669a5d2d4661497e199dc7b284c6981f0f887f13863b265d0305c3ef71994d0e9460416d1711724aea0870b1e731094b35311712d420902224cce1c3c242e62933108e911736938485a4aa137b1173d713738652bfb55afdff9a20c73dde0e3373431dbe4fae9200f0c127c856616a4f94f0b7cc271a61eff21be48e4e43089f0ee0bf5bc7e9d53da77a97994ca5c34b898e63cd1886b8cdc078994a7f4bc1c724ca5c34b353898c63c9ec4f0711c72eca59a7c3a7c34b353898e6318f26d04fcf19c43534f874fdd44a5c7318de76373491308d079a290c3e6c3e26398f34621ae33701e27838e499a9c4c631e4f6278388e39767e66a7131cc631e4de2669f8ce21a9f9eea26a71cc6379d8dcd2e2dbcb7994f9a61f10d3101b534f3518e631bcec6e69650af492d8dcfd8fc46c41b9a 0x801e1ff1127a0cb0efbcec6e699fcd8a5f106c694f883734be624f7307b620d8d040cc47e25c687bcec6897e25c687b1b9a3bf89b9a7e9fa5f2a8fc4b8faf79d3f4fd36370789fbe736bcd0e69f79d8dcfbcd0f734cea0cb21c6c5f05f379d87fe33ee332c49f99a7d8dccea4c0ff12c49a7fb8e9e7e6c5d3139b294675dbc2a5f2547ed90b8e06288c708f6d784114048522c6a24a25b1cc6379d8dcd2f70533ecc791ecad246377131cc631e4decb8ce21a892c7318de7637343db2f7379d8dcd3f4f0b40a8db24d6381b7785415ac7318de7637341eee8dedf39b37b1b9fb0ffdffdc665665588dee59e5e537675fa623eddf854e3cdc059496f3a07e963cdc1012d8dcd2de36dc1e153b1a6c2a8702b7b1b9fa7ec51c0c70309bb015bcee6818495e3e4da5601827487821585a6d7b026ef0a80f87e95a65d50ee0bf8c062b82208f737041bdf41c0a1914059a50ff299de763734bdd14c3f09c3296b1cc6379d8dcd2d02d735ee39b1b9a5e6e76333b43f39b35f8c06938286def3b1b9a1f67bc83436818db34d0da060cf79d8dcd05fa6f31cc46dbde763734bca33beb23a707d9956237fa623ecf7a58c5c05bf79d3f7340e8d0e317040d8dcd2ef87ee515d70403379d8dcd2e12f100fb8206e69fa5f346f383d2b8205c74fb1471120ff4d82f878f378129bed8d3ef079b9a07f8f3783c9bed8dcd2e12e0779df583bdcc1e9061a5780ab015bcec53f60d3498e7a5ffb17833d0fb3c95e3e4f4394b7fb890b79b9de3e54b96085bb50dcc33dc1f4b1c241050566177b47fc3c6024820975148bde71e43c180cb813e380057c88b34bd4ca461f6e45ca66f0c41d40de763734b5994e9fc79b810ef3b1b9a5c2bedcf8ba5c309fb88bedcd2e2ef0e5467e3ee2f8405c70802466397016d2e07f6fdb6b977df3dc25e25c4ad81e119b9a5c51b0caef4ae3c21538c0bbc70ef9096317812de74a7dcbe479bce932e220d01fe31783cdcd3299b84be477952d83bfc634dc5785d03485c79c79de7603f4b1e74b84bdbedb9beb06e195cca9771c0290b939b80ebeaef51868fad76eaaea175c86abce269e4e7921d31495c118316e1de694aba50adc3e9bce9e90f2f71b1dc114555c7bbc9cf243aac7379d8dcd1fb73e2b9c9cf240b71117bcec6e680f8b6814bde5cc33fcb895b48577c2e48d8dcd32a50fdc73921cd8dcd3f734ca66f3633fe4fe0ff00a33983922e9741dcd03f4b92379d8dcd3f4b84f15dd2e2dc1fc91379bcee69bce0f0f18e4e7922e015b176db6ff2737034fd8d34d865b78782e249edfa2279239322865f6f3b1a7f266c6e69f143bce99be3fe4fe0fcfe48e4cde7634dc1e73eb7c94ff939e4c8a38a1de763728d0f26450ef3b1b9a53fc99143b9a3bfc9cf266e69695b987627c50e9f143a66d8cfe4e779d05a36bc9cc51))) (branch 60 (branch 58 (branch 57 0xc50ef3a13fa7c509ff27e17f9326eb79d8f9bade6cb5ff9af0ba773923909b48a38a1de763728dcf24721143bcec6e681ff21147143b1a5f2a6f8bfc8451e9e07f21147143a5a92e61e54b7899de19e9639c91c8450ef3a1f713e28e287c5fe422874ca92c5bc5578a4de2451d1c4e48e426d22876343fc3f343eca24bac7a0f715bbc29b6e2eb2e0deba051194b7471f4bc2ab82b749ee43469ca21e588c0ae0e60839786f01e870975c081020e61073c46088bc29b81020baca3a36aadf083a4230445e14ee0a77be82348545c0bef0aabac23cf3ad888a5a20e9e6c67b0824b0d2e1cc30bf373f3d8e641e99bcee69cca55e908e6f351de7629fbcd474cd2f44c5fea4d3cc7bb01e1ff79d8d33d80fabe66f3b1b9a67b1eecb3cb07d6c1e958733fecb09bb1b995ada9233ba3dd96796bf373512263d4af69efc4abe826a643df9796b7e2fbec55f0b358f2d9ea54cb66bfdcca57f0f37b3258ee3bf79a7a5c729e04e6f3b1b9a7711e0bb2f1dad2e07e0782ecdcd363d384f2f1dadcd2f1da7d88fbcd3d25d408e53c55fac2bbce97a347ec1fee68efee681fde69e9e5e10363734b85ce8ef36303ef34f4f37340fd3cde763734b8b779c1e1a79700ad8ffd360bf4bd81a78e37351b1a53eda79b9a4cbc4f6f4cea3a6e60fbcd3d3cde762f4081fa79b1a673b9a5bfe04fcff0ee262d124efe9e168f369a935fc044b4cee5f95983ef3cd4f2d92e63696cbb84b03a15a27658ee279fb0bf7713f2c772e7513bc0be1a26e622f559553eeee6983d5a6c5e918a5f111e258ee7d0e3470bede81fe8017f4fd85fc1c504c963b8ee0f4f174782c1a7732db82ebb2a5cb344f12a5ec6ee3516dfd626062b813d631c5de3af97fb8db02700b8d45778ebb77b416afdbc51c899d5a3d97e30fd0fd0d9160a127016f3b9a0f084fd371a688e483117180a413d633a8de7629f6c472def3b0d7b7b0f4d7b1e1cf6c472bacde42fde4970ade25c5a295bc4cc52e15bc4791b4fb6285a344f8ba7e997fbd7b3a3f9b55f1f1432264fce1f1be36efdf3a48a239092de740fef9f1d2de74c3ab791ef45fac4d7caf79ec60f11c840b19f7bfdb4f6215f4df3a488e44661fc85b1b8572e2d1730dbf916ad4a7db11987f3b9a01fa788cd8cd73c2adcf2a3ccf07b8b9e57ebe74911187f386bb79dcf95dbcfe1aecea09fe3f376233bb9d03fbe7c7de70c3dcbd0f1e220fff2bf8997d2264fccf1beae73e406149a7efdbce9716de5bf224dd3e4dde7411141b90902dfac4449bb1a3dcbd0e7c8de74b816088d87d7eaf913911c88c937796cfe1c6927337c65a558e7c89377927e452af90239118d93fa2a87d3911c88c93779bf5444e7c7d3dee6e4162be408e68b49139111b1b8be6e5b4899dec9f98ff2f88e6d96df304732ba4dde7634cea5ee5e11f32576f3a5f2 0xb62ec5c5a5f992bb4cea4bf325749ba5faa225ee452f88e6576f3b1a6752f08f95dbce9b19865e60f9920440824dde5b71a73f3d867c811020de7427f4b19db04da91973633a7e6ec4677734cea7c41a4d4bc5b4cdc0d2238825b241762eb057f58e059c4e17dfcde48ed2cd24d44f5cec23bf1a0f95d26ef3b19f1fc9ba3c17e576f3b17f9caac5755e2095d9f1bc0b650d0f09f26ef3736dccdf937605f937603488f11684eb5da41607a1c6eb523c5256a8dd97f1737533be29f98e72419ea9eb34b46dfd65c64e2874dd8cc9758190de5e15738e078312d5918cfc1456f887f356fe6a1fc684a0c4e4331c62fc43ca57a1eae7bd4dbf8b2e304c40d2f173caf8f406dbf8b159e53ae58dbf8ab7f356fe6a9ec5dc378b3caa7b54f6ac55cfd559f31c61f5e2cf2bde86dfc5992d14adbf8af59e593d8f585da09a215736ab3f18dbf9bee2173f55677f688a2f0d199cf63c2fe22cc009b1a7741e2af969f9b19dced583b534e2f0677955d454ba8a6028fb1ee2f72bc7365702f72b5d4f70b9d474ee7795eaaf1fc5d55898e63ce3572e62f6affe3cbd8f098bd0d22cdf1d43ecaa8c014e99664cbc2eaa379a30139c148675ebdffb31bbe71b68e7b3ef74ffded5ff4ea74b751f478f33f7904306950d098f6c0c76f0a9eeac09cd9859d7ac7fdecbd7bff75125fb1e76218baab80ebd53fe63a5c0668198bc1062af90fdc07f933923939a4cec77939dc60c6bcc17a7797ec8622a93b11622155d8cebc871f4bd1c9cf254d7254fb2b4668e33939de4b9dd5c69179a476ac79c6aa5ac6a4e100953d175191a43f668ebe7e5bc24f255c9cb57b5205c61749d757c29d5c9572720953d1706321ca996e628079ca6c69ef969cf6748a3838e7a763bcfe5cef7a13e5cee3ce77976b7f0922ce0e238e6f7a13e4392a30f27be0bbd8c5e688b779c731826df44eb76016eaec779f4361adde718c79cb9ec2c7faaec779c79554e4f958ff55d82d4e483b3b7233865ebc517aa146274ee779ed4ff7b7afec2f55d872676abe4677833b067a13c1c736fa17e4ce43b57254efe7559d7e76aba26d779dcd2f5422bd78885b2260e7b7180cc73a58ff5e3fd7cbfdb534662779bdae3628691d8c06763163fd7cbfc61b7b756918c16ea057255dced4d60ed5757e0a30ee97aac2c50c33b923dd3b79b1fe556ea7fae379babc04836f922f3482994e2635676bcd98c1fb1a5c0bef0e6bb86fd778dfaec6ff4ba8eff973cf076adcd01004c04804aa8ce3620118222e370bd879f973bb4fdfb5684fe5cf3aaced73c1de76348e735536b383898c63c9e4b5c2e787838770239110208e7383371c1c471c9cec739aa9af9b59c1969c4c7318c79da9ee5e87b1e17f3aec739b5969c4c7318c79daaf922dc116c22ce0d87bb0f79e0cdc731c01bbabc7b5d6f7757902d) (branch 59 0x9a852286b1ecf4739b5c6312c7e2f1f8de6f0457c88aea11677b2d3753f0b8cfdea88763f1bcae3457af21de3f19b4f368dabf806f6e5c447e77d7c84ae01d9decb4defde43117b7ded571b1b97111f753d1b17816be42d6820f5a09dc8839c1cee36ade763734cfb67c337b9bb360822b0fab098630f20e4b965e7aa1d8f05bc4cde7734fde76344c3e2d7ea85d3a7a9a57ec506b4b3f7e5393d45fd8d37301d3d50fd8ec5d50efa2fe5cee4a7d804bbc7514869621eb53a7aa440be0b70222e351de7634fd3f44782dc6f3a25fa50249de763734c1f756947f638b4ec6e58ccd3fa66c3d62ccab944cf5487ac7f11bcee68af26bbcec077eab8ff9a7d89b572899ea9cc87ac3d782f79ec5d40ddcbfc2f89cbccdbd775578d25e379d8dcd3964a7aa7307af17d6fcf076ae9a265d31fc0727ca967ab3548990edd7bb11b5f79a6b77b5e86e0f3c72622c286c6e694dfa951fa5f3756ff4ee17f634c1e9f37c82b63ff60bed5244377deff8884f0cd8d29f013cdcd245d4bffa7982234dcc1f79a688a93cd8b48278bf79a6a79b1a35e9e69a5cfe04fd2f87d57e0b8490f546ec8e9eacd509ec5f5def1a9d03fd0e9ea2fe874f548edebddef54f43d9cd65ca027ab3548990b42e43746660fbcf2c4549e5d12e637e97c4db2eab67b60a27a5d7199706d54f2cbcf5697b776b9464f566a9132fcd9ca2a7ab3548990ef04b4dfabdbfd371fe37f8aaf3cb4f1758ba379d85caaa794b4f541af5d1a729a9ea7aa3a64f65cb34e638699b71fd42c2bc21fdc058c58ec8bb1dd5de3babb8776e3686ef60575de57d05bf605ba817f6f751e572dbf2e427ab354e644c876f187816c4233d3a8fb8d2404e13803873d2d128ddfa945fbdaf3a9c5c7e5b1b9a76abd6cf487eda71b1b9a672dda1dee363ec6c3d53d0f62172ab611e9c711a76afd1d57caae349c3d6e1cf60bf32468859fce5bbaab57cdab929f9561eb70e7a48b8403e55a5fb2fcab63457cab0f5b60b4ad65b84fc3d6d1e878ba0c57e8fe24f96d67aa732264275b0b13ea06be554dee8e3c546527faadab4cec3ee36f3fd8682e1f561eb5ec21e9ef23d1f2afdcd296be55c557cfddb9a5a1ae397de2b5fdcbfe73ff75028d872f88e78d861d8129f3b1a37e239d2d1d3cbe239d32c5d8fc3b0d8d1e4d3d0f055ca172a8da1c1f2a11c9feab614b5f36d9697e65f2bfb02e1f561a47b978c0b973fca5e7ab354e644c9c08c577c231cebea0f91391102325e0ff5fbcd3f20464bc017171203f90220ff6187acb61f561bc3d53cfcf42df2272f54d9ff3754cbc8ed5de6e60cbaad7fca23e44e4461febe9f90233730f22fc83fbc61c7aa7b362ea5f9cee6781daba72cecf566a9cc8990ed3e75a50c37d4574c902226c25e3634607c1f3244e654230412f1b56f3f3013da6c3e47c817e40834be 0x57f37ddabbcf734cd27c817e408345b07c8dcf7aa7b97b1e2d98cdcc1edbfa1fd63fa8bab27beb2bd1361b1b809ec0ba01763fbd5a0e3f944cf566a9cc884f69b08c5f30413612f1b0e814bfa38842c2b6fee341aec729bcf0033a7aa7309ed360f5e1231fde0c6b098630de3e6c25e343a7aa7309ededa451796827aa44f69b070ab5e1573186ac3b0f49bbcc9e5e343a7ab35430fe26c1ef6f104bc6c689377993bd94872f9ee5e87865772a89eacd53984f6f99361b00be7cc91361f3275a525f36d96f2ac9eacd539990ed89d69e4930942330d24a97f4377564f7ed993775411b77193e45d8e55c6e9ed98fee734a5178ebf8cc6f8c7f198271770d13dd66967b60b9e5785ce2bcb4df0394ae634ab9c5795ce2bc4255377b56c6e699f605482bba6346bb1a45de348bb86917753480ae0bfb073539e0d0e2d0788ea4ab06fd3b9dab5a20677a8285f223e4ce48e4e791aaf6af1067c87cdb12ed75f3f2e62a5b1b8972665ce84f973c5cf5a79d9e737bc9ad6d5bcec6e6939910e543e799a658d1ed4fcdb11ab82e14122dd8e76e673d6b6ade763734be6db2d3cce86cd8aba2f344c6312dad2f79d8dcd05a1f378c625b5a5eb5b56f3b1b9a589650cc47dc347ad6d5bce96d25d49fad69b9462ada92ede7634da8de37dd4cda9ba6dad1b1e6ead2f5adab63734b699973b158cff5adab79d8d2da4ba92e111fa5f371c878ff6f6ade76372da4ba932e7627ef3b183eda92ab6bc4d8dcb6933afb118cfdda705f39d626f3b1a3f63ff13734b7a5b6a5d8f9d7b989b9a3546574cebee255c5fa779d32f570b78a8f769c4de74b6a4892fc4d8d2dab9b22fe9b1b8375f6d66d719b5b41fbcd2f5ade76373f5ad3f5ad32e77cadc2d8bf6d76971da6f3b0ffc7fde66589ad6d5b1b94feb5b56c589fb565eaf95b174c43d97f4b1e400d2b826878c0b79a4152f3bad7198e7255ad6f3b1b9a5a28a67f07ed39e9639c956b5b56f3b1b9a58a439ab7e33d99ddc315fb07ed6304fa58f2b776389fa639c956f3b1b9a5c5b6d5bad17d25b135adab79d03fd6b6adcd05bdadc59b12da5baa55eda1ddd43bf489d6b4dcfb681c29295b437de7634da8dbef6d759e95a61d55d6078c72358c6b5b56c6e6969e299ff27ed39edd38c6b5b56f3b1b9a58a8fb6be6d6b6ad1bfc1f7cfb5b56f36d455de333b73f1991f46c6b5b56f3b1a5b43bba877703bfde7457db40e497b9dab79d8dc0e8cadb438dab634b1245b437ba86f9d8d837f489de7628c8dd40ab6815c8d6c6e333746709ed44aeb0eee72738d5c99bcec687ed7f266e6946741e7bc16ea5e8e4cd8dcd1ca33e73676f3a58b9ded19dbe7dab8f68fe0ff11e4878b5c99bce96d5bfc99b1a7e9b1b83d17ff0d6b5c8d7273c918b5ad6f3b1b87ed1f68fff91ae4e79235ade74b1645b4be481ad682fd7)) (branch 62 (branch 61 0x92316b5ad8dcd2c56af6a9709627e2d69941e7767fc9fc1f85fe46b92316b79d8fe46b16b63ff922cb5ff95f4b131e716974d7235c91c99c86b5b56c6e519be46b92393390d6b637346dcfdab73eda5ceeeda2687fc91c99ad6d5b162817b14b535cc3b13f9335ada9cfe46b90dab417f91ae436ad2ea503f91ae48e434b6939232823fe4fcd08322bbe2b4a222f0917044afaeaa5d66776bd52f66026f379cf9010bcdd576377a2e9acf467b796ccfb1042e1f26130f27a2828ed0ec17edad292b6b4a4cde740ff4a0868e7ef3a65b11f6d6949696d5bfa6e7886b79d8d1303bdd42ed90f567ea14d417f5ade74bab3947eb5a6e05355057ef3b16d66b666bb51a909ad9cc1ef66bad742feb5b56f3b1a215fb56f3b1b97566b666a5fde762c922fd8dc36555e26a10d70d5c6a3b1b9d6bf4fd3f633ecf7b59e19b33fad6d5b967866a8639ce5ef6286e7e9d8ee5b40ddceb46ace3d4e60f7b3dd0f7915de7b1d2da04d8a6a566be7307bb6f39e0ef3d344cb603f06a666df2d4e6443bed7d313bfe2be3421a1109e6d41f888dabddf10d088daaecd9a3f9ee35a68fd96a73221d6cc3d368bf1a11ca707fc1d3ad07e9c6e696ef0ee2fc69383fe0ee6998b16f95b8d7f7292f88e74fd3de69ecfd1fc956511ad4cde65a9cc884e2cf75db09f07cc91391102313a9369bf11962c873e729d5a5d4a078884ead2da976111dabbce89d4fd626b6d37f09c5c1e2213a936b44eac24e7c27b7da0537b39a084c27c3be0982f9d81ec7b8b8c4f76c6e6941c989d5b9a3cd3d0f623e627c5242110231ee2ef3a7e9f33634b6adb8b5fcebbf9d46b5910596a73221d73c3d9d69368d66e6d72d4e61de89ed3a6f34d934a56d6fed607b8afee3fa132f8aa7d14e2591738af8b9b55f0ad89c42ef1a55ccaf2df0d096b92172ce21732b384f6c72d3dee7bb0d2c1639738acebb1be78271a9d5de34791736abe7242e588504f0b9e578c4cf500a15732bee236fe6c781732bc6382e61732be84f6c5e1609eec785db4ed2e657c1406580254df070d09c5cf1a65ccaf20bf6409a973c691731a652e7d55c71173caf26960b1cbb1be78453c191732be2fd99cb9c5675d8df3c2e7645715cfaab8bd04160fe6c7838813d826a138dbf9b1e0e1a12d098853556782b9f55715ccaf19ec5cb31381732be8254b942eea6b1fdac0cf34b3c4c731e71a078ae3413a93e53cba072ba8fb7c9f76a6b3d084daaf39510101ced0b6713f2672472359e83e96ed0c4c731ab1a0abe70b048ba0fbd6f303ba9f7b69f7342a0bf41750bae57541f90f2176813f687273c8d67a1ef23ccef705eb236ade7637349a788c9b281acb79bb34cb2bf901ced0bbcfe2ba8cd907c3b1cc68257793bdf04ef7641df6ade763734bd05b7feb6cb5aa2cdb49ea97555d0d1adad1b18da1b1b9a394 0xec63686d5bcec6e696263c8ce7db525d7f0330ed0d8dcba096d25d49fb1f6d4956e0d0fdd0cdadacdaf9cdae336d8dc4a849b9a7e9f7cf69a5c2fdd0ed361febbeeaccae332bcccb136adc0feeaec2f3b0daac4b6a5db3e4be56c5d311aa19a1d4af928aea852ba2f928f682e9ae4a1c8d639b56c6e6975e533f83fa0bf73f8e6d5bcec6e697b65b148db5de4d7667eafed0d84bf43fa18c0c77db40eba00ee4a1b1b9437b6871a5d01bdb437ba86ff6d0e363eea055b40adc7cebc6fada2a10602dedd55d42e9acbf2575147b417519d02af389be4c1c8d72558f3b4379d2d60533f6885dfafbeb7ee3f686c6e68750fb91ada1b1b9a5d05fd873dbc79de7734bc5cbddc6c783ee8029d6f91ad8b6867750cf4d81bba3015b6777b9287235c9cf246356c6e5a04a6fd87fc6adcd12bb416eec98ce3a89ce46b734ba9485251885b91ae48dcd2c5ba0ae7e356e6962816ee99b41fc7f250e48d87fa4f4b131cc79c6ac685bdbff6f4ffaea87250e4ab939e48e4cda1b56f3b87ed1fd0a7c5e4a1c9cf246d0de743bf1e779b696fc145f5b92ae48e4cdaac5fc736ab697f6a5bc2e4e7686978ae7ed0d312da5c6865ecff93fc3f34da19a2e6b328bcfe73c52085c2cf84c35b85b4dcb735d4b223ac15f1a1140435b1fa7e9b40facedda176c87aba1e273139c187ec6e69e9f3b864f246483cceaec5d004dd1d79a5a7fa32c2e8ffae0ef3d34da021806e6b9a8639e684e668a1da2a3e551a94043422ae39da1ad69d685b7e5b43c3be0fd8fd8d2dc3aac1f2a8d08e4446d0bd9a53f1a11ced0d0ef8d5deaf888d2e5b02a70d7dd90b84c3ae7a85dfbd8f507a1ece6b3979cd09cc3adb45cae9a5d55b9cd751ea7965966e6301f56abe44e6551a11c888e2ad6a9bb257b17cda1abe72222f9b6e3637fce23e44e6342204607f39119b9872e363f90f34f3975aed0cd97a0eb79aee6833424ea7309c5945ba512ed00fe66d0d6b734c24e70b03f705e6093519a109c5bd264784c3ce1a0b61d3e1a2e1e2e1787aa7a280d2250da1b1cc225a334268e7fe2021d678c0964e1f5bf962507f69227e509d4692ddeab9c12f5ae487ba88672f5848ef46398c5bed78c7aa904eaba84b75191eb25e67deada1bcec6e692d32a91321cd2df284ea349cef575a5d43dd57649ef93ab7ab79d8dcd2e7edbaadb8b6f2db2dc144e5b5995c665c9d5b429a2fee3b0da1a589f6d761a6d07c03e751a0eb4bbabd69eeafcde779e46b686b5bce96a2299fd34fea3f68ffa8ef9d5c8d6b5bcec6e6970b78a07df53d1ad6e697cdb755b6d5bbce0fb681574015c8d6b5b1740676d0ceea19fe9b0c99f9d582e3d7b82e69c9d5c956d0d6b6343f68fe839e7639607f5adcd2f16c5fb8f6bf93ab1ab634ccf9f9b8ff1df284eae46b939e48dead6b79d8b4c94cfda3fea0fe7572) (branch 63 0x73c91ad6f3b1a58afc46fd65fb333bbb33ba94ffabf91adeade4ef942757273ad6c6978ab7ca1b07f9a61f566639fde5c735d9eb678a410b859f098730c61ab0f7bfe4c9964ca24aa1ad7db5d86d475ce436d90f5a08a6039593f9ea94695489976f10839694d9e72a9132186dec97c1f3244aa75088deaeb5dea73e64ab7aaf16e82fceaee60f954eaff110f34f40399979cf54e24aa643bd6973f920c69fda4ddf8d4a13aa581793390bb5886da10de9843c8d7250e4eadb1bd5b435ade763734942352a9cc8990072ff1a942756d8deada1bcec6e69742db6adbe6db8b6f2db2d2d1391a942756f56d0d6b4b69974197619b9ad3e9ef8d4ea96393ab7ab5adab4b94299fc1fd47ed1fd80be7572756d5b1b9a5f2b70b78a7f600f8d72756f56e69716df36dd56ec327fe509d52c7250db1b435adab79d0ff93fa8fda3fa07f602f942756b5bce97cadc2de2d8b83e509d5f9a21f9f3ab9286b5a6e0e97e353aa58e46b7ab5ade762d52533f623fa07f7ebf41f1a9d52c7235bd5bce970b629df1a9635ad8d2f95b85b172c59989f9b5667797cca2333399b9d867b79e29042e1bb098730c61e70b586815d964c6a732265d8edee876f6d76fb8219a7a2e513362352a9cc8997221d647512f3244e655286d8deada1b56f3a659b44e489cef56d0de747ac3cd8f34f54f738645e3e44a1bd5a6e1e9e96f942352a9cc886161953fb4335f2a8d4a13aa75b7adbd5b435adab637348c92846a7322640b44fca13aa75b7adad6d5b1a1fc1fd47ed1fdb1ff5be75b7ada5141284ea9d6deb6b5b56c6e68ffa1f9546a754eb6f5b7ab686c6e5a44a67ed1fd03fea3fb077caa756f5b686c5f2b78b62fcab632c47e67d19903294cc9cde33eecb033c56429b98931cf5a508d4e644c860f91399437adbd5b43ad77abb63f7adb41eb25eb379a7aa7a3e50deb6f3a1b9a8c59eb4b22508d4e6440dce46495f2846a7332138afed3e8f9ccaa35ac3bd6db1bd5ad6d5bce93ad2c4ea8d4aa27244ca28255ac3bd6db1ad6f3b1a3fe87e731ad61deb6d8deadab62ff4533fa8fda3fa07fd47f63f587634d3633d2e78f3c39d4e693345cd332cd208bc2c58730c61b561ab0b586c61eb3e918c51a954e76047bcfa26324b13aa352a9a199de17f2dd21fda40bf2273b31d61deb6d8deada1b56f3b1a4f44ba5892b1a954e644c87c8d61deb6d8deade7634dcccbe5be67b3a5cf8f3c0cf4f2cf99de78b966d104229d237adb637ab686c5d38c3a4c7f68557cc91b6ed61deb6d8deada1ad6f3b1b918675a32ca129f2a9cc88322fe648d61deb6d8deada1bcec5b0db7d56dd0b6ff16dd56df36d96e7a4cb1e5e72ff96667af9b2e689960665c820b0b3709879c3561bec3430f970b0bfb43e0fde2edbb663ac3bd6db1bd5b435adab79d8dc9318c32c4ea942352a9ccc (0x86190e7dfcf6b2e99d5e7f99eccceb34dcd939f7b32f005a5b05a2438e6318d4b9faab3e3404ec44ee04ed04b044ff77a4cf733e9cf773e2ccc33ed9eacd8cf5b331cdbb3d20 <<< 7632)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4119ccb493d008ea7c3cd20f076a39f68c74a2d12866b0c9b685410a5005e739f8427c770a830146f9e81412719e4ecd4060581010640380e74709cce0d2949b8466d359a0381f33994c4d07206cc25e63314b90a16969851c8841a3e588937212568a952311b2943ca10c8b93a40d9260bc952b2491c8a42129024e3e918f475251c09c6e35194b46031171845a2b1489c4a231087c3a1b0c8598215098441e0d058240e0501, 0xc0853061b323357e6253e3b221745605a442702584a2b1221e5044c5b1c4d34240f2ce4482e1814514b391d0d471e1303e30a0e5c19e209e1e049dfde5531dddc1adb2fda5442d910d8432d59d7d63530d53836d4d35f56d2d13f3cd05041cf015e283d40ce524f15cd3a20261f05cccbcac9c8c7c6c5c4c3c2c1c0bf62be11bd61bcbbba46b9b84eb7b6b55db437b3b2b1b0af6367aeadacab29aaa916a8a7a62aa5a4a3a2a1a09f079e9d9c9b9a999897969594939291908f650b8e8d8c23648b8a8988878666858483008281, 0x130b0c8f03048e050607128d8c8b0d028a890e880001871186851084830f8281, 0x0, 0x100028603850484058307828106, 0x1d124f11911d08117d2250d5⟩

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
