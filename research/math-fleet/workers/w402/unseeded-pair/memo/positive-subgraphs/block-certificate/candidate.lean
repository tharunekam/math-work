import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.Tactic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

namespace W402.GrowthProgram

structure Board where
  size : Nat
  bits : Nat

def adjacent (board : Board) (x y : Nat) : Bool :=
  board.bits.testBit (22*x+y)

def addEdge (board : Board) (x y : Nat) : Board :=
  ⟨max board.size (y+1), board.bits ||| (2^(22*x+y)) ||| (2^(22*y+x))⟩

def required (x : Nat) : Nat := if x < 2 then 2 else 3

def count (flag : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => count flag k + if flag k then 1 else 0

inductive Instruction where
  | invalid
  | high (x y : Nat)
  | shortage (x : Nat)
  | forced (x y next : Nat)
  | fresh (x next : Nat)
  | named (x : Nat) (next : Nat → Nat)
  | branch (x : Nat) (next : Nat → Nat)

abbrev Allow := Board → Nat → Nat → Bool

def check (bound : Nat) (minimal : Bool) (allow : Allow) (program : Nat → Instruction) :
    Nat → Board → Nat → Bool
  | 0, _, _ => false
  | fuel+1, b, pc =>
    match program pc with
    | .invalid => false
    | .high x y => minimal && decide (x < b.size ∧ y < b.size) && adjacent b x y &&
        decide (4 ≤ count (adjacent b x) b.size ∧ 4 ≤ count (adjacent b y) b.size)
    | .shortage x => decide (x < b.size ∧ count (allow b x) b.size + (bound-b.size) < required x)
    | .forced x y next =>
        decide (x < b.size ∧ y < b.size ∧
          count (fun z => allow b x z && decide (z ≠ y)) b.size + (bound-b.size) < required x) &&
        check bound minimal allow program fuel (addEdge b x y) next
    | .fresh x next =>
        decide (x < b.size ∧ count (allow b x) b.size < required x) &&
        check bound minimal allow program fuel (addEdge b x b.size) next
    | .named x next =>
        decide (x < b.size ∧ count (adjacent b x) b.size + (bound-b.size) < required x) &&
        (List.range b.size).all (fun y => !allow b x y || adjacent b x y ||
          check bound minimal allow program fuel (addEdge b x y) (next y))
    | .branch x next =>
        decide (x < b.size ∧ count (adjacent b x) b.size < required x) &&
        (List.range b.size).all (fun y => !allow b x y || adjacent b x y ||
          check bound minimal allow program fuel (addEdge b x y) (next y)) &&
        (!decide (b.size < bound) ||
          check bound minimal allow program fuel (addEdge b x b.size) (next b.size))

structure RealizationRules (bound : Nat) (minimal : Bool) (allow : Allow) (realizes : Board → Prop) : Prop where
  high : ∀ b x y, realizes b → minimal = true → x < b.size → y < b.size → adjacent b x y = true →
    4 ≤ count (adjacent b x) b.size → 4 ≤ count (adjacent b y) b.size → False
  shortage : ∀ b x, realizes b → x < b.size → count (allow b x) b.size + (bound-b.size) < required x → False
  forced : ∀ b x y, realizes b → x < b.size → y < b.size →
    count (fun z => allow b x z && decide (z ≠ y)) b.size + (bound-b.size) < required x →
    realizes (addEdge b x y)
  fresh : ∀ b x, realizes b → x < b.size → count (allow b x) b.size < required x →
    realizes (addEdge b x b.size)
  named : ∀ b x, realizes b → x < b.size → count (adjacent b x) b.size + (bound-b.size) < required x →
    ∃ y, y < b.size ∧ allow b x y = true ∧ adjacent b x y = false ∧ realizes (addEdge b x y)
  branch : ∀ b x, realizes b → x < b.size → count (adjacent b x) b.size < required x →
    (∃ y, y < b.size ∧ allow b x y = true ∧ adjacent b x y = false ∧ realizes (addEdge b x y)) ∨
    (b.size < bound ∧ realizes (addEdge b x b.size))

end W402.GrowthProgram

namespace W402.GrowthProgram

theorem coordinates {a b c d : Nat} (hb : b < 22) (hd : d < 22) :
    22*a+b = 22*c+d ↔ a=c ∧ b=d := by omega

theorem adjacent_add (g : Board) {x y u v : Nat} (hx : x < 22) (hy : y < 22) (hv : v < 22) :
    adjacent (addEdge g x y) u v = true ↔
      adjacent g u v = true ∨ (x=u ∧ y=v) ∨ (y=u ∧ x=v) := by
  simp only [adjacent, addEdge, Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow, decide_eq_true_eq]
  rw [coordinates hy hv, coordinates hx hv, or_assoc]

structure Placement {V : Type u} (edge : V → V → Prop) (a b : V) (board : Board) where
  name : Nat → V
  injective : ∀ i j, i < board.size → j < board.size → name i = name j → i=j
  first : name 0 = a
  second : name 1 = b
  large : 2 ≤ board.size
  small : board.size ≤ 21
  holds : ∀ u v, u < 22 → v < 22 → adjacent board u v = true →
    u < board.size ∧ v < board.size ∧ edge (name u) (name v)

def Placement.named {V : Type u} {edge : V → V → Prop} {a b : V} {g : Board}
    (p : Placement edge a b g) (symm : ∀ u v, edge u v → edge v u) {x y : Nat}
    (xx : x < g.size) (yy : y < g.size) (added : edge (p.name x) (p.name y)) :
    Placement edge a b (addEdge g x y) := by
  have size : (addEdge g x y).size = g.size := by
    change max g.size (y+1)=g.size
    omega
  have small := p.small
  refine ⟨p.name, ?_, p.first, p.second, size.symm ▸ p.large, size.symm ▸ p.small, ?_⟩
  · intro i j hi hj
    exact p.injective i j (size ▸ hi) (size ▸ hj)
  · intro u v hu hv bit
    rw [size]
    rcases (adjacent_add g (by omega : x<22) (by omega : y<22) hv).mp bit with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact p.holds u v hu hv old
    · exact ⟨xx,yy,added⟩
    · exact ⟨yy,xx,symm _ _ added⟩

def Placement.fresh {V : Type u} {edge : V → V → Prop} {a b : V} {g : Board}
    (p : Placement edge a b g) (symm : ∀ u v, edge u v → edge v u) {x : Nat}
    (xx : x < g.size) (room : g.size < 21) (w : V)
    (unused : ∀ i, i < g.size → p.name i ≠ w) (added : edge (p.name x) w) :
    Placement edge a b (addEdge g x g.size) := by
  let next (i : Nat) := if i = g.size then w else p.name i
  have prior (i : Nat) (hi : i < g.size) : next i = p.name i := if_neg (by omega)
  have newest : next g.size = w := if_pos rfl
  have size : (addEdge g x g.size).size = g.size+1 := by
    change max g.size (g.size+1)=g.size+1
    omega
  have large := p.large
  refine ⟨next, ?_, (prior 0 (by omega)).trans p.first, (prior 1 (by omega)).trans p.second,
    by omega, by omega, ?_⟩
  · intro i j hi hj equal
    rw [size] at hi hj
    by_cases il : i < g.size
    · by_cases jl : j < g.size
      · exact p.injective _ _ il jl ((prior i il).symm.trans (equal.trans (prior j jl)))
      · have jn : j = g.size := by omega
        have newj : next j = w := jn ▸ newest
        exact (unused i il ((prior i il).symm.trans (equal.trans newj))).elim
    · have inew : i = g.size := by omega
      by_cases jl : j < g.size
      · have newi : next i = w := inew ▸ newest
        exact (unused j jl ((prior j jl).symm.trans (equal.symm.trans newi))).elim
      · omega
  · intro u v hu hv bit
    rw [size]
    rcases (adjacent_add g (by omega : x<22) (by omega : g.size<22) hv).mp bit with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨aU,aV,atEdge⟩ := p.holds u v hu hv old
      exact ⟨by omega,by omega,by simpa only [prior u aU,prior v aV] using atEdge⟩
    · exact ⟨by omega,by omega,by simpa only [prior x xx,newest] using added⟩
    · exact ⟨by omega,by omega,by simpa only [prior x xx,newest] using symm _ _ added⟩

end W402.GrowthProgram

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

namespace W402.EndpointCapacity

open SimpleGraph

theorem named_neighbor_bound {A V : Type*} [Fintype A] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x : A) (allowed : Finset A)
    (covers : ∀ y, G.Adj (f x) (f y) → y ∈ allowed) :
    G.degree (f x) ≤ allowed.card + (Fintype.card V - Fintype.card A) := by
  classical
  let named : Finset V := Finset.univ.map f
  have inclusion : G.neighborFinset (f x) ⊆ allowed.map f ∪ namedᶜ := by
    intro z hz
    by_cases inside : z ∈ named
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp inside
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨y, covers y ((G.mem_neighborFinset _ _).mp hz), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr inside)
  calc
    G.degree (f x) = (G.neighborFinset (f x)).card := rfl
    _ ≤ (allowed.map f ∪ namedᶜ).card := Finset.card_le_card inclusion
    _ ≤ (allowed.map f).card + (namedᶜ).card := Finset.card_union_le _ _
    _ = _ := by simp only [Finset.card_compl, Finset.card_map, named, Finset.card_univ]

def flagCount (allowed : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => flagCount allowed n + if allowed n then 1 else 0

private theorem flagCount_range (allowed : Nat → Bool) (n : Nat) :
    flagCount allowed n = ((Finset.range n).filter fun i => allowed i).card := by
  induction n with
  | zero => simp [flagCount]
  | succ n ih =>
    cases h : allowed n <;> simp [flagCount, ih, Finset.range_add_one, Finset.filter_insert, h]

theorem flagCount_eq_card (allowed : Nat → Bool) (n : Nat) :
    flagCount allowed n = ((Finset.univ : Finset (Fin n)).filter (fun i => allowed i.val)).card := by
  let embed : Fin n ↪ Nat := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  have exactSet : ((Finset.univ : Finset (Fin n)).filter (fun i => allowed i.val)).map embed =
      (Finset.range n).filter (fun i => allowed i) := by
    ext k
    constructor
    · intro member
      obtain ⟨i, selected, rfl⟩ := Finset.mem_map.mp member
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp selected).2⟩
    · intro member
      obtain ⟨bounded, selected⟩ := Finset.mem_filter.mp member
      let i : Fin n := ⟨k, Finset.mem_range.mp bounded⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, selected⟩, rfl⟩
  rw [flagCount_range, ← exactSet, Finset.card_map]

theorem degree_le_flags {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (x : Fin n) (allowed : Nat → Bool)
    (covers : ∀ y : Fin n, G.Adj (names x) (names y) → allowed y.val = true) :
    G.degree (names x) ≤ flagCount allowed n + (Fintype.card V - n) := by
  let possible := (Finset.univ : Finset (Fin n)).filter (fun i => allowed i.val)
  have bound := named_neighbor_bound G names x possible
    (fun y edge => Finset.mem_filter.mpr ⟨Finset.mem_univ y, covers y edge⟩)
  rw [flagCount_eq_card]
  simpa only [Fintype.card_fin] using bound

theorem forced_of_erased_flags {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (x target : Fin n) (allowed : Nat → Bool)
    (covers : ∀ y : Fin n, G.Adj (names x) (names y) → allowed y.val = true)
    (short : flagCount (fun j => allowed j && decide (j ≠ target.val)) n +
      (Fintype.card V - n) < G.degree (names x)) : G.Adj (names x) (names target) := by
  by_contra missing
  refine (Nat.not_le_of_lt short) (degree_le_flags G names x
    (fun j => allowed j && decide (j ≠ target.val)) ?_)
  intro y edge
  refine Bool.and_eq_true_iff.mpr ⟨covers y edge, decide_eq_true ?_⟩
  intro equal
  exact missing ((Fin.ext equal) ▸ edge)

theorem fresh_of_flags {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (x : Fin n) (allowed : Nat → Bool)
    (covers : ∀ y : Fin n, G.Adj (names x) (names y) → allowed y.val = true)
    (short : flagCount allowed n < G.degree (names x)) :
    ∃ w, G.Adj (names x) w ∧ ∀ y, names y ≠ w := by
  classical
  by_contra! represented
  let possible := (Finset.univ : Finset (Fin n)).filter (fun y => allowed y.val)
  have subset : G.neighborFinset (names x) ⊆ possible.map names := by
    intro w member
    have edge := (G.mem_neighborFinset _ _).mp member
    obtain ⟨y, equal⟩ := represented w edge
    have hit := covers y (equal.symm ▸ edge)
    exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hit⟩, equal⟩
  have bound := Finset.card_le_card subset
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at bound
  rw [flagCount_eq_card] at short
  exact (Nat.not_le_of_lt short) bound

private theorem covered_of_no_missing {V : Type*} {n : Nat} (G : SimpleGraph V)
    (names : Fin n ↪ V) (x : Fin n) (known : Nat → Bool)
    (full : ¬ ∃ y : Fin n, G.Adj (names x) (names y) ∧ known y.val = false) :
    ∀ y : Fin n, G.Adj (names x) (names y) → known y.val = true := by
  intro y edge
  cases h : known y.val with
  | true => rfl
  | false => exact (full ⟨y, edge, h⟩).elim

theorem missing_named_of_flags {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (x : Fin n) (known : Nat → Bool)
    (short : flagCount known n + (Fintype.card V - n) < G.degree (names x)) :
    ∃ y : Fin n, G.Adj (names x) (names y) ∧ known y.val = false := by
  by_contra full
  exact (Nat.not_le_of_lt short) (degree_le_flags G names x known (covered_of_no_missing G names x known full))

theorem missing_named_or_fresh {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (x : Fin n) (known : Nat → Bool)
    (short : flagCount known n < G.degree (names x)) :
    (∃ y : Fin n, G.Adj (names x) (names y) ∧ known y.val = false) ∨
    (∃ w, G.Adj (names x) w ∧ ∀ y, names y ≠ w) := by
  by_cases h : ∃ y : Fin n, G.Adj (names x) (names y) ∧ known y.val = false
  · exact Or.inl h
  · exact Or.inr (fresh_of_flags G names x known (covered_of_no_missing G names x known h) short)

private theorem known_subset {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (x : Fin n) (known : Nat → Bool)
    (sound : ∀ y : Fin n, known y.val = true → G.Adj (names x) (names y)) :
    ((Finset.univ : Finset (Fin n)).filter (fun y => known y.val)).map names ⊆ G.neighborFinset (names x) := by
  intro v member
  obtain ⟨y, selected, rfl⟩ := Finset.mem_map.mp member
  exact (G.mem_neighborFinset _ _).mpr (sound y (Finset.mem_filter.mp selected).2)

theorem flags_le_degree {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (x : Fin n) (known : Nat → Bool)
    (sound : ∀ y : Fin n, known y.val = true → G.Adj (names x) (names y)) :
    flagCount known n ≤ G.degree (names x) := by
  have bound := Finset.card_le_card (known_subset G names x known sound)
  rw [flagCount_eq_card]
  simpa only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] using bound

theorem saturated_flags_cover {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (x : Fin n) (known : Nat → Bool)
    (sound : ∀ y : Fin n, known y.val = true → G.Adj (names x) (names y))
    (full : G.degree (names x) ≤ flagCount known n) :
    ∀ y : Fin n, G.Adj (names x) (names y) → known y.val = true := by
  let selected := (Finset.univ : Finset (Fin n)).filter (fun y => known y.val)
  have upper : (G.neighborFinset (names x)).card ≤ (selected.map names).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_map]
    exact (flagCount_eq_card known n) ▸ full
  have same : selected.map names = G.neighborFinset (names x) :=
    Finset.eq_of_subset_of_card_le (known_subset G names x known sound) upper
  intro y edge
  have member := (G.mem_neighborFinset _ _).mpr edge
  rw [← same] at member
  obtain ⟨z, hz, equal⟩ := Finset.mem_map.mp member
  exact (names.injective equal) ▸ (Finset.mem_filter.mp hz).2

end W402.EndpointCapacity

namespace W402.EndpointCapacity

open SimpleGraph
open W402.EndpointMasks

def namedNeighbors (size : Nat) (known : Nat → Nat) (u : Nat) : List Nat :=
  if u < size then (List.range size).filter (fun v => (known u).testBit v) else []

private theorem neighbor_member {size u v : Nat} {known : Nat → Nat} :
    v ∈ namedNeighbors size known u ↔ u < size ∧ v < size ∧ (known u).testBit v = true := by
  by_cases inside : u < size
  · simp [namedNeighbors, inside]
  · simp [namedNeighbors, inside]

def allowedAt (known : Nat → Nat) (saturated : Nat → Bool) (x forbidden y : Nat) : Bool :=
  decide (y ≠ x) && ((known x).testBit y || (known y).testBit x ||
    (!saturated y && !forbidden.testBit y))

theorem allowedAt_of_open {V : Type*} {n : Nat} (G : SimpleGraph V)
    (names : Fin n ↪ V) (known : Nat → Nat) (saturated : Nat → Bool) (x y : Fin n)
    (full : ∀ z : Fin n, saturated y.val = true → G.Adj (names y) (names z) →
      (known y.val).testBit z.val = true)
    (forbidden : Nat) (openEnd : forbidden.testBit y.val = false)
    (adjacent : G.Adj (names x) (names y)) :
    allowedAt known saturated x.val forbidden y.val = true := by
  have different : y.val ≠ x.val := by
    intro same
    exact adjacent.ne (congrArg names (Fin.ext same).symm)
  cases sy : saturated y.val with
  | false => simp [allowedAt, different, sy, openEnd]
  | true =>
    have knownEdge := full x sy adjacent.symm
    simp [allowedAt, different, knownEdge]

theorem all_neighbors_allowed {V : Type*} {n : Nat} (G : SimpleGraph V)
    (names : Fin n ↪ V) (known : Nat → Nat) (saturated : Nat → Bool) (x : Fin n)
    (sound : ∀ u v : Fin n, (known u.val).testBit v.val = true → G.Adj (names u) (names v))
    (full : ∀ y : Fin n, saturated y.val = true → ∀ z : Fin n, G.Adj (names y) (names z) →
      (known y.val).testBit z.val = true)
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ y : Fin n, G.Adj (names x) (names y) →
      allowedAt known saturated x.val (forbiddenEndpoints (namedNeighbors n known) x.val) y.val = true := by
  let label (v : Nat) := if h : v < n then names ⟨v,h⟩ else names x
  have bounds (u v : Nat) (h : v ∈ namedNeighbors n known u) : v < n :=
    (neighbor_member.mp h).2.1
  have inj (u v : Nat) (hu : u < n) (hv : v < n) (same : label u = label v) : u = v := by
    have eq : names ⟨u,hu⟩ = names ⟨v,hv⟩ := by simpa [label, hu, hv] using same
    exact congrArg Fin.val (names.injective eq)
  have real (u v : Nat) (h : v ∈ namedNeighbors n known u) : G.Adj (label u) (label v) := by
    obtain ⟨hu,hv,bit⟩ := neighbor_member.mp h
    simpa [label, hu, hv] using sound ⟨u,hu⟩ ⟨v,hv⟩ bit
  intro y adjacent
  have openEnd : (forbiddenEndpoints (namedNeighbors n known) x.val).testBit y.val = false := by
    cases h : (forbiddenEndpoints (namedNeighbors n known) x.val).testBit y.val with
    | false => rfl
    | true =>
      have blocked := forbiddenEndpoints_sound G (namedNeighbors n known) label n x.val y.val
        bounds inj real x.isLt free h
      have reverse : G.Adj (label y.val) (label x.val) := by
        simpa [label, y.isLt, x.isLt] using adjacent.symm
      exact (blocked reverse).elim
  exact allowedAt_of_open G names known saturated x y
    (fun z sy => full y sy z) _ openEnd adjacent

end W402.EndpointCapacity

namespace W402.EndpointCapacity

open SimpleGraph
open W402.EndpointMasks

def visibleDegree (n : Nat) (known : Nat → Nat) (v : Nat) : Nat :=
  flagCount (fun u => (known v).testBit u) n

def highOrMarked (n : Nat) (known : Nat → Nat) (minimal : Bool) (u : Nat) : Bool :=
  decide (u < 2) || (minimal && decide (4 ≤ visibleDegree n known u))

def saturatedAt (n : Nat) (known : Nat → Nat) (minimal : Bool) (v : Nat) : Bool :=
  (decide (v < 2) && decide (2 ≤ visibleDegree n known v)) ||
    (decide (3 ≤ visibleDegree n known v) && (List.range n).any (fun u =>
      (known v).testBit u && highOrMarked n known minimal u))

theorem visibleDegree_le {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (known : Nat → Nat)
    (sound : ∀ u v : Fin n, (known u.val).testBit v.val = true → G.Adj (names u) (names v))
    (u : Fin n) : visibleDegree n known u.val ≤ G.degree (names u) :=
  flags_le_degree G names u _ (sound u)

theorem saturatedAt_sound {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (known : Nat → Nat) (minimal : Bool)
    (sound : ∀ u v : Fin n, (known u.val).testBit v.val = true → G.Adj (names u) (names v))
    (mark : ∀ m : Fin n, m.val < 2 → G.degree (names m) ≤ 2)
    (near : ∀ m v : Fin n, m.val < 2 → G.Adj (names m) (names v) → G.degree (names v) ≤ 3)
    (independent : minimal = true → ∀ u v : Fin n, 4 ≤ G.degree (names u) →
      4 ≤ G.degree (names v) → ¬ G.Adj (names u) (names v))
    (v : Fin n) (saturated : saturatedAt n known minimal v.val = true) :
    ∀ z : Fin n, G.Adj (names v) (names z) → (known v.val).testBit z.val = true := by
  apply saturated_flags_cover G names v _ (sound v)
  change G.degree (names v) ≤ visibleDegree n known v.val
  rcases Bool.or_eq_true_iff.mp saturated with marked | neighbor
  · obtain ⟨m, enough⟩ := Bool.and_eq_true_iff.mp marked
    exact (mark v (of_decide_eq_true m)).trans (of_decide_eq_true enough)
  · obtain ⟨threeFlag, witness⟩ := Bool.and_eq_true_iff.mp neighbor
    have three : 3 ≤ visibleDegree n known v.val := of_decide_eq_true threeFlag
    obtain ⟨u, member, ok⟩ := List.any_eq_true.mp witness
    let t : Fin n := ⟨u, List.mem_range.mp member⟩
    obtain ⟨bit, tag⟩ := Bool.and_eq_true_iff.mp ok
    have edge : G.Adj (names v) (names t) := sound v t bit
    rcases Bool.or_eq_true_iff.mp tag with small | high
    · exact (near t v (of_decide_eq_true small) edge.symm).trans three
    · obtain ⟨enabled, fourFlag⟩ := Bool.and_eq_true_iff.mp high
      have four : 4 ≤ visibleDegree n known t.val := of_decide_eq_true fourFlag
      have heavy := four.trans (visibleDegree_le G names known sound t)
      have atMost : ¬ 4 ≤ G.degree (names v) := fun hv => independent enabled v t hv heavy edge
      omega

def permitted (n : Nat) (known : Nat → Nat) (minimal : Bool) (x : Nat) : Nat → Bool :=
  allowedAt known (saturatedAt n known minimal) x (forbiddenEndpoints (namedNeighbors n known) x)

theorem permitted_sound {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (known : Nat → Nat) (minimal : Bool) (x : Fin n)
    (sound : ∀ u v : Fin n, (known u.val).testBit v.val = true → G.Adj (names u) (names v))
    (mark : ∀ m : Fin n, m.val < 2 → G.degree (names m) ≤ 2)
    (near : ∀ m v : Fin n, m.val < 2 → G.Adj (names m) (names v) → G.degree (names v) ≤ 3)
    (independent : minimal = true → ∀ u v : Fin n, 4 ≤ G.degree (names u) →
      4 ≤ G.degree (names v) → ¬ G.Adj (names u) (names v))
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ y : Fin n, G.Adj (names x) (names y) → permitted n known minimal x.val y.val = true :=
  all_neighbors_allowed G names known _ x sound
    (saturatedAt_sound G names known minimal sound mark near independent) free

end W402.EndpointCapacity

namespace W402.GrowthProgram
open SimpleGraph W402.EndpointCapacity

def matrixRow (g : Board) (i : Nat) : Nat := g.bits >>> (22*i)

def allowed (minimal : Bool) (g : Board) : Nat → Nat → Bool :=
  permitted g.size (matrixRow g) minimal

private theorem row_bit (g : Board) (i j : Nat) :
    (matrixRow g i).testBit j = adjacent g i j := by
  exact Nat.testBit_shiftRight _

private theorem count_eq (flag : Nat → Bool) (n : Nat) : count flag n = flagCount flag n := by
  induction n with
  | zero => rfl
  | succ n ih => change count flag n + _ = flagCount flag n + _; rw [ih]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

private def names {g : Board} (p : Placement G.Adj a b g) : Fin g.size ↪ V :=
  ⟨fun i => p.name i.val, fun i j equal => Fin.ext (p.injective _ _ i.isLt j.isLt equal)⟩

private theorem known_sound {g : Board} (p : Placement G.Adj a b g) (u v : Fin g.size)
    (bit : (matrixRow g u.val).testBit v.val = true) : G.Adj (names p u) (names p v) := by
  have small := p.small
  exact (p.holds _ _ (by omega) (by omega) ((row_bit _ _ _).symm.trans bit)).2.2

private theorem mark_choice {g : Board} (p : Placement G.Adj a b g) (m : Fin g.size)
    (low : m.val < 2) : names p m = a ∨ names p m = b := by
  rcases (by omega : m.val = 0 ∨ m.val = 1) with hz | ho
  · exact Or.inl ((congrArg p.name hz).trans p.first)
  · exact Or.inr ((congrArg p.name ho).trans p.second)

structure World (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (minimal : Bool) : Prop where
  cap : Fintype.card V ≤ 21
  floor : ∀ v, 2 ≤ G.degree v
  ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v
  atA : G.degree a ≤ 2
  atB : G.degree b ≤ 2
  near : ∀ v, G.Adj a v ∨ G.Adj b v → G.degree v ≤ 3
  independent : minimal = true → ∀ u v, 4 ≤ G.degree u → 4 ≤ G.degree v → ¬ G.Adj u v
  free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G

private theorem required_le {g : Board} {minimal : Bool} (w : World G a b minimal)
    (p : Placement G.Adj a b g) (x : Fin g.size) : required x.val ≤ G.degree (names p x) := by
  by_cases marked : x.val < 2
  · simpa only [required, if_pos marked] using w.floor (names p x)
  · rw [required, if_neg marked]
    have large := p.large
    apply w.ordinary
    · intro eq
      have := p.injective x.val 0 x.isLt (by omega) (eq.trans p.first.symm)
      omega
    · intro eq
      have := p.injective x.val 1 x.isLt (by omega) (eq.trans p.second.symm)
      omega

private theorem mark_degree {g : Board} {minimal : Bool} (w : World G a b minimal)
    (p : Placement G.Adj a b g) (m : Fin g.size) (lo : m.val < 2) : G.degree (names p m) ≤ 2 := by
  rcases mark_choice p m lo with ha | hb
  · rw [ha]; exact w.atA
  · rw [hb]; exact w.atB

private theorem neighbor_degree {g : Board} {minimal : Bool} (w : World G a b minimal)
    (p : Placement G.Adj a b g) (m v : Fin g.size) (lo : m.val < 2)
    (edge : G.Adj (names p m) (names p v)) : G.degree (names p v) ≤ 3 := by
  apply w.near
  rcases mark_choice p m lo with ha | hb
  · exact Or.inl (ha ▸ edge)
  · exact Or.inr (hb ▸ edge)

theorem saturation_covers {g : Board} {minimal : Bool} (w : World G a b minimal)
    (p : Placement G.Adj a b g) (x : Fin g.size)
    (sat : saturatedAt g.size (matrixRow g) minimal x.val = true) (y : Fin g.size)
    (edge : G.Adj (p.name x.val) (p.name y.val)) : (matrixRow g x.val).testBit y.val = true :=
  saturatedAt_sound G (names p) (matrixRow g) minimal (known_sound p)
    (mark_degree w p) (neighbor_degree w p) (fun enabled i j => w.independent enabled _ _) x sat y edge

private theorem allow_covers {g : Board} {minimal : Bool} (w : World G a b minimal)
    (p : Placement G.Adj a b g) (x y : Fin g.size) (edge : G.Adj (names p x) (names p y)) :
    allowed minimal g x.val y.val = true :=
  permitted_sound G (names p) (matrixRow g) minimal x (known_sound p)
    (mark_degree w p) (neighbor_degree w p) (fun enabled i j => w.independent enabled _ _) w.free y edge

private theorem known_degree {g : Board} (p : Placement G.Adj a b g) (x : Fin g.size) :
    count (adjacent g x.val) g.size ≤ G.degree (names p x) := by
  rw [count_eq]
  apply flags_le_degree G (names p) x
  intro y hit
  exact known_sound p x y ((row_bit _ _ _).trans hit)

private theorem realize_fresh {g : Board} {minimal : Bool} (w : World G a b minimal)
    (p : Placement G.Adj a b g) (x : Fin g.size)
    (fresh : ∃ v, G.Adj (names p x) v ∧ ∀ y, names p y ≠ v) :
    g.size < 21 ∧ Nonempty (Placement G.Adj a b (addEdge g x.val g.size)) := by
  obtain ⟨v, edge, unused⟩ := fresh
  have outside : v ∉ Set.range (names p) := fun ⟨y, hy⟩ => unused y hy
  have smaller := Fintype.card_lt_of_injective_of_notMem (names p) (names p).injective outside
  rw [Fintype.card_fin] at smaller
  have room := lt_of_lt_of_le smaller w.cap
  exact ⟨room, ⟨p.fresh (fun _ _ h => h.symm) x.isLt room v (fun i hi => unused ⟨i,hi⟩) edge⟩⟩

private theorem realize_named {g : Board} (allow : Allow)
    (p : Placement G.Adj a b g) (x : Fin g.size)
    (covers : ∀ y : Fin g.size, G.Adj (names p x) (names p y) → allow g x.val y.val = true)
    (found : ∃ y : Fin g.size, G.Adj (names p x) (names p y) ∧ adjacent g x.val y.val = false) :
    ∃ y, y < g.size ∧ allow g x.val y = true ∧ adjacent g x.val y = false ∧
      Nonempty (Placement G.Adj a b (addEdge g x.val y)) := by
  obtain ⟨y, edge, unknown⟩ := found
  exact ⟨y.val, y.isLt, covers y edge, unknown,
    ⟨p.named (fun _ _ h => h.symm) x.isLt y.isLt edge⟩⟩

theorem world_rules_for {minimal : Bool} (w : World G a b minimal) (allow : Allow)
    (covers : ∀ {g : Board} (p : Placement G.Adj a b g) (x y : Fin g.size),
      G.Adj (p.name x.val) (p.name y.val) → allow g x.val y.val = true) :
    RealizationRules 21 minimal allow (fun g => Nonempty (Placement G.Adj a b g)) := by
  have cap := w.cap
  constructor
  · rintro g x y ⟨p⟩ enabled hx hy bit fourX fourY
    let i : Fin g.size := ⟨x,hx⟩
    let j : Fin g.size := ⟨y,hy⟩
    exact w.independent enabled _ _ (fourX.trans (known_degree p i)) (fourY.trans (known_degree p j))
      (known_sound p i j ((row_bit _ _ _).trans bit))
  · rintro g x ⟨p⟩ hx few
    let i : Fin g.size := ⟨x,hx⟩
    have lower := required_le w p i
    have upper := degree_le_flags G (names p) i (allow g x) (covers p i)
    change required x ≤ G.degree (names p i) at lower
    rw [count_eq] at few
    omega
  · rintro g x y ⟨p⟩ hx hy few
    let i : Fin g.size := ⟨x,hx⟩
    let j : Fin g.size := ⟨y,hy⟩
    have lower := required_le w p i
    change required x ≤ G.degree (names p i) at lower
    rw [count_eq] at few
    have edge := forced_of_erased_flags G (names p) i j (allow g x) (covers p i) (by
      change flagCount (fun z => allow g x z && decide (z ≠ y)) g.size +
        (Fintype.card V - g.size) < G.degree (names p i)
      omega)
    exact ⟨p.named (fun _ _ h => h.symm) hx hy edge⟩
  · rintro g x ⟨p⟩ hx few
    let i : Fin g.size := ⟨x,hx⟩
    rw [count_eq] at few
    have hit := fresh_of_flags G (names p) i (allow g x) (covers p i)
      (lt_of_lt_of_le few (required_le w p i))
    exact (realize_fresh w p i hit).2
  · rintro g x ⟨p⟩ hx few
    let i : Fin g.size := ⟨x,hx⟩
    have lower := required_le w p i
    change required x ≤ G.degree (names p i) at lower
    rw [count_eq] at few
    apply realize_named allow p i (covers p i)
    exact missing_named_of_flags G (names p) i (adjacent g x) (by omega)
  · rintro g x ⟨p⟩ hx few
    let i : Fin g.size := ⟨x,hx⟩
    rw [count_eq] at few
    rcases missing_named_or_fresh G (names p) i (adjacent g x)
        (lt_of_lt_of_le few (required_le w p i)) with found | newSite
    · exact Or.inl (realize_named allow p i (covers p i) found)
    · exact Or.inr (realize_fresh w p i newSite)

theorem world_rules {minimal : Bool} (w : World G a b minimal) :
    RealizationRules 21 minimal (allowed minimal) (fun g => Nonempty (Placement G.Adj a b g)) :=
  world_rules_for w (allowed minimal) (fun p x y edge => allow_covers w p x y edge)

end W402.GrowthProgram

namespace W402.QuotaBundle

theorem choose {V : Type*} [Fintype V] {n quota bound : Nat}
    (names : Fin n ↪ V) (neighbors : Finset V) (known : Finset (Fin n))
    (covered : known.map names ⊆ neighbors) (enough : quota ≤ neighbors.card)
    (bounded : Fintype.card V ≤ bound) :
    ∃ old : Finset (Fin n), ∃ fresh : Finset V,
      old.card + fresh.card = quota - known.card ∧ fresh.card ≤ bound - n ∧
      (∀ j ∈ old, j ∉ known ∧ names j ∈ neighbors) ∧
      (∀ v ∈ fresh, v ∈ neighbors ∧ ∀ j, names j ≠ v) := by
  classical
  have gap : quota - known.card ≤ (neighbors \ known.map names).card := by
    rw [Finset.card_sdiff_of_subset covered, Finset.card_map]
    omega
  obtain ⟨picked, subset, total⟩ := Finset.exists_subset_card_eq gap
  let represented := (Finset.univ : Finset (Fin n)).map names
  let old := (Finset.univ : Finset (Fin n)).filter fun j => names j ∈ picked
  let fresh := picked \ represented
  have image : old.map names = picked ∩ represented := by
    ext v
    constructor
    · intro member
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp member
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
        Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    · intro member
      obtain ⟨hv, named⟩ := Finset.mem_inter.mp member
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp named
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have union : old.map names ∪ fresh = picked := by
    rw [image]
    ext v
    by_cases h : v ∈ represented <;> simp [fresh, h]
  have disjoint : Disjoint (old.map names) fresh := by
    rw [image]
    apply Finset.disjoint_left.mpr
    intro v left right
    exact (Finset.mem_sdiff.mp right).2 (Finset.mem_inter.mp left).2
  have count : old.card + fresh.card = quota - known.card := by
    calc
      old.card + fresh.card = (old.map names).card + fresh.card := by rw [Finset.card_map]
      _ = (old.map names ∪ fresh).card := (Finset.card_union_of_disjoint disjoint).symm
      _ = picked.card := congrArg Finset.card union
      _ = quota - known.card := total
  have exterior : fresh ⊆ (Finset.univ : Finset V) \ represented := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
  have boundFresh := Finset.card_le_card exterior
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at boundFresh
  have countNames : represented.card = n := by
    simp only [represented, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨old, fresh, count, by omega, ?_, ?_⟩
  · intro j hj
    have pickedMember := (Finset.mem_filter.mp hj).2
    obtain ⟨isNeighbor, new⟩ := Finset.mem_sdiff.mp (subset pickedMember)
    exact ⟨fun oldKnown => new (Finset.mem_map.mpr ⟨j, oldKnown, rfl⟩), isNeighbor⟩
  · intro v hv
    obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp hv
    refine ⟨(Finset.mem_sdiff.mp (subset member)).1, ?_⟩
    intro j same
    exact outside (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, same⟩)

end W402.QuotaBundle

namespace W402.RankedAdvice

def transpose (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

theorem transpose_twice (a b x : Nat) : transpose a b (transpose a b x) = x := by
  by_cases ab : a = b
  · subst b
    by_cases xa : x = a
    · subst x
      simp [transpose]
    · simp [transpose, xa]
  · have ba : b ≠ a := Ne.symm ab
    by_cases xa : x = a
    · subst x
      simp [transpose, ba]
    · by_cases xb : x = b
      · subst x
        simp [transpose, ba]
      · simp [transpose, xa, xb]

theorem transpose_inside {a b n x : Nat} (ha : a < n) (hb : b < n) :
    transpose a b x < n ↔ x < n := by
  by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all [transpose]

theorem transpose_fixed {a b x : Nat} (xa : x ≠ a) (xb : x ≠ b) :
    transpose a b x = x := by
  simp [transpose, xa, xb]

theorem transpose_edges {edge : Nat → Nat → Prop} {a b : Nat}
    (symmetric : ∀ i j, edge i j → edge j i)
    (rows : ∀ z, edge a z ↔ edge b z) (i j : Nat) :
    edge (transpose a b i) (transpose a b j) ↔ edge i j := by
  have left (x y : Nat) : edge (transpose a b x) y ↔ edge x y := by
    by_cases xa : x = a
    · subst x
      simpa [transpose] using (rows y).symm
    · by_cases xb : x = b
      · subst x
        simpa [transpose, xa] using rows y
      · rw [transpose_fixed xa xb]
  have flip (x y : Nat) : edge x y ↔ edge y x :=
    ⟨symmetric x y, symmetric y x⟩
  exact (left i (transpose a b j)).trans
    ((flip i (transpose a b j)).trans ((left j i).trans (flip j i)))

structure Placement (V : Type u) (adj : V → V → Prop) (edge : Nat → Nat → Prop)
    (order : Nat) where
  label : Nat → V
  distinct : ∀ i j, i < order → j < order → label i = label j → i = j
  edges : ∀ i j, i < order → j < order → edge i j → adj (label i) (label j)

end W402.RankedAdvice

namespace W402.GrowthProgram

open W402.RankedAdvice (transpose transpose_inside transpose_twice transpose_fixed transpose_edges)

def Placement.swapTwins {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} (p : Placement edge a b board) {r s : Nat}
    (rOld : r < board.size) (sOld : s < board.size) (rOrdinary : 2 ≤ r)
    (sOrdinary : 2 ≤ s)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (rows : ∀ z, z < 22 → adjacent board r z = adjacent board s z) :
    Placement edge a b board := by
  let E (i j : Nat) : Prop := i < 22 ∧ j < 22 ∧ adjacent board i j = true
  have cap := p.small
  have sym (i j : Nat) (h : E i j) : E j i :=
    ⟨h.2.1, h.1, symmetric i j h.1 h.2.1 h.2.2⟩
  have twins (z : Nat) : E r z ↔ E s z := by
    constructor
    · intro h
      exact ⟨by omega, h.2.1, (rows z h.2.1).symm.trans h.2.2⟩
    · intro h
      exact ⟨by omega, h.2.1, (rows z h.2.1).trans h.2.2⟩
  refine ⟨fun i => p.name (transpose r s i), ?_, ?_, ?_, p.large, p.small, ?_⟩
  · intro i j hi hj same
    have equality := p.injective _ _ ((transpose_inside rOld sOld).2 hi)
      ((transpose_inside rOld sOld).2 hj) same
    have backwards := congrArg (transpose r s) equality
    simpa only [transpose_twice] using backwards
  · rw [transpose_fixed (by omega : 0 ≠ r) (by omega : 0 ≠ s)]
    exact p.first
  · rw [transpose_fixed (by omega : 1 ≠ r) (by omega : 1 ≠ s)]
    exact p.second
  · intro i j hi hj bit
    have original := p.holds i j hi hj bit
    have translated := (transpose_edges sym twins i j).2 ⟨hi, hj, bit⟩
    exact ⟨original.1, original.2.1, (p.holds _ _ translated.1 translated.2.1 translated.2.2).2.2⟩

end W402.GrowthProgram

namespace W402.RankedAdvice

inductive Shuffles (group : List Nat) : (Nat → Nat) → Prop
  | identity : Shuffles group (fun i => i)
  | swap {r s : Nat} {prior : Nat → Nat} (hr : r ∈ group) (hs : s ∈ group)
      (previous : Shuffles group prior) :
      Shuffles group (fun i => transpose r s (prior i))

theorem Shuffles.widen {small large : List Nat} {rename : Nat → Nat}
    (p : Shuffles small rename) (subset : ∀ i ∈ small, i ∈ large) : Shuffles large rename := by
  induction p with
  | identity => exact .identity
  | swap hr hs _ ih => exact .swap (subset _ hr) (subset _ hs) ih

theorem Shuffles.fixed {group : List Nat} {rename : Nat → Nat} (p : Shuffles group rename)
    (i : Nat) (outside : i ∉ group) : rename i = i := by
  induction p with
  | identity => rfl
  | @swap r s prior hr hs _ ih =>
    change transpose r s (prior i) = i
    rw [ih]
    exact transpose_fixed (fun e => outside (e.symm ▸ hr)) (fun e => outside (e.symm ▸ hs))

private theorem transpose_injective (a b : Nat) {u v : Nat}
    (equal : transpose a b u = transpose a b v) : u = v := by
  have h := congrArg (transpose a b) equal
  simpa only [transpose_twice] using h

theorem prefix_covers (group targets : List Nat) (distinct : group.Nodup)
    (unique : targets.Nodup) (subset : ∀ i ∈ targets, i ∈ group) :
    ∃ rename : Nat → Nat, Shuffles group rename ∧
      (group.take targets.length).map rename = targets := by
  induction group generalizing targets with
  | nil =>
    cases targets with
    | nil => exact ⟨_, .identity, rfl⟩
    | cons y ys => exact (List.not_mem_nil (subset y List.mem_cons_self)).elim
  | cons x xs ih =>
    cases targets with
    | nil => exact ⟨_, .identity, rfl⟩
    | cons y ys =>
      let swap := transpose x y
      have yIn := subset y List.mem_cons_self
      have noY := (List.nodup_cons.mp unique).1
      have noX := (List.nodup_cons.mp distinct).1
      have mappedDistinct : (ys.map swap).Nodup :=
        List.pairwise_map.mpr ((List.nodup_cons.mp unique).2.imp
          (fun unequal equal => unequal (transpose_injective x y equal)))
      have mappedInside : ∀ v ∈ ys.map swap, v ∈ xs := by
        intro v member
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp member
        have uy : u ≠ y := fun h => noY (h ▸ hu)
        by_cases ux : u = x
        · subst u
          have xy : x ≠ y := uy
          have yTail := (List.mem_cons.mp yIn).resolve_left (Ne.symm xy)
          simpa [swap, transpose] using yTail
        · have tail := (List.mem_cons.mp (subset u (List.mem_cons_of_mem y hu))).resolve_left ux
          rw [show swap u = u from transpose_fixed ux uy]
          exact tail
      obtain ⟨prior, p, chosen⟩ := ih (ys.map swap) (List.nodup_cons.mp distinct).2
        mappedDistinct mappedInside
      have widen := p.widen (fun i hi => List.mem_cons_of_mem x hi)
      refine ⟨fun i => swap (prior i), .swap List.mem_cons_self yIn widen, ?_⟩
      have onX := p.fixed x noX
      have first : swap (prior x) = y := by rw [onX]; simp [swap, transpose]
      have rest : (xs.take ys.length).map (fun i => swap (prior i)) = ys := by
        have double : (ys.map swap).map swap = ys := by
          simp only [List.map_map, Function.comp_def, swap, transpose_twice, List.map_id']
        change (xs.take ys.length).map (swap ∘ prior) = ys
        rw [← List.map_map]
        have same : (xs.take ys.length).map prior = ys.map swap := by
          simpa only [List.length_map] using chosen
        rw [same, double]
      simp only [List.length_cons, List.take_succ_cons, List.map_cons, first, rest]

end W402.RankedAdvice

namespace W402.GrowthProgram

open W402.RankedAdvice (Shuffles transpose prefix_covers)

theorem Placement.of_shuffles {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} {group : List Nat} {rename : Nat → Nat}
    (p : Placement edge a b board) (shuffle : Shuffles group rename)
    (valid : ∀ i ∈ group, i < board.size ∧ 2 ≤ i)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (rows : ∀ i ∈ group, ∀ j ∈ group, ∀ z, z < 22 → adjacent board i z = adjacent board j z) :
    ∃ q : Placement edge a b board, ∀ i, q.name i = p.name (rename i) := by
  induction shuffle generalizing p with
  | identity => exact ⟨p, fun _ => rfl⟩
  | @swap r s prior hr hs _ ih =>
    let changed := p.swapTwins (valid r hr).1 (valid s hs).1
      (valid r hr).2 (valid s hs).2 symmetric (rows r hr s hs)
    obtain ⟨q, agrees⟩ := ih changed
    exact ⟨q, fun i => agrees i⟩

end W402.GrowthProgram

theorem W402.RankedAdvice.Shuffles.bounded {group : List Nat} {rename : Nat → Nat}
    (shuffle : W402.RankedAdvice.Shuffles group rename) {bound i : Nat}
    (valid : ∀ j ∈ group, j < bound) (inside : i < bound) : rename i < bound := by
  induction shuffle with
  | identity => exact inside
  | @swap r s prior hr hs _ ih =>
    exact (W402.RankedAdvice.transpose_inside (valid r hr) (valid s hs)).mpr ih

namespace W402.GrowthProgram
open W402.RankedAdvice

theorem Placement.prefix_with_image {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} (p : Placement edge a b board) (group targets : List Nat)
    (distinct : group.Nodup) (unique : targets.Nodup) (subset : targets ⊆ group)
    (valid : ∀ i ∈ group, i < board.size ∧ 2 ≤ i)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (rows : ∀ i ∈ group, ∀ j ∈ group, ∀ z, z < 22 → adjacent board i z = adjacent board j z)
    (pivot : Nat) (away : pivot ∉ group) (chosen : ∀ j ∈ targets, edge (p.name pivot) (p.name j)) :
    ∃ q : Placement edge a b board,
      (∀ i, i < board.size → ∃ j, j < board.size ∧ q.name i = p.name j) ∧
      (∀ i, i ∉ group → q.name i = p.name i) ∧
      ∀ j ∈ group.take targets.length, edge (q.name pivot) (q.name j) := by
  obtain ⟨rename,shuffle,mapped⟩ := prefix_covers group targets distinct unique subset
  obtain ⟨q,agrees⟩ := p.of_shuffles shuffle valid symmetric rows
  have fixed (i : Nat) (hi : i ∉ group) : q.name i = p.name i :=
    (agrees i).trans (congrArg p.name (shuffle.fixed i hi))
  refine ⟨q,?_,fixed,?_⟩
  · intro i inside
    exact ⟨rename i,shuffle.bounded (fun j hj => (valid j hj).1) inside,agrees i⟩
  · intro j member
    rw [fixed pivot away,agrees j]
    apply chosen
    rw [← mapped]
    exact List.mem_map_of_mem member

def selectedPrefixes : List (List Nat × List Nat) → List Nat
  | [] => []
  | (group,chosen) :: tail => group.take chosen.length ++ selectedPrefixes tail

theorem Placement.realize_classes {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} (p : Placement edge a b board) (classes : List (List Nat × List Nat))
    (pivot : Nat) (symmetric : ∀ i j, i < 22 → j < 22 →
      adjacent board i j = true → adjacent board j i = true)
    (groups : ∀ pair ∈ classes, pair.1.Nodup ∧ pair.2.Nodup ∧ pair.2 ⊆ pair.1)
    (valid : ∀ pair ∈ classes, ∀ i ∈ pair.1, i < board.size ∧ 2 ≤ i)
    (rows : ∀ pair ∈ classes, ∀ i ∈ pair.1, ∀ j ∈ pair.1, ∀ z, z < 22 →
      adjacent board i z = adjacent board j z)
    (disjoint : classes.Pairwise (fun x y => ∀ i ∈ x.1, i ∉ y.1))
    (away : ∀ pair ∈ classes, pivot ∉ pair.1)
    (chosen : ∀ pair ∈ classes, ∀ j ∈ pair.2, edge (p.name pivot) (p.name j)) :
    ∃ q : Placement edge a b board,
      (∀ i, i < board.size → ∃ j, j < board.size ∧ q.name i = p.name j) ∧
      (∀ i, (∀ pair ∈ classes, i ∉ pair.1) → q.name i = p.name i) ∧
      ∀ j ∈ selectedPrefixes classes, edge (q.name pivot) (q.name j) := by
  induction classes generalizing p with
  | nil => exact ⟨p,fun i hi => ⟨i,hi,rfl⟩,fun _ _ => rfl,fun _ member => (List.not_mem_nil member).elim⟩
  | cons head tail ih =>
    obtain ⟨headDistinct,chosenDistinct,subset⟩ := groups head List.mem_cons_self
    obtain ⟨separated,tailSeparate⟩ := List.pairwise_cons.mp disjoint
    obtain ⟨first,headImage,unchanged,headEdges⟩ := p.prefix_with_image head.1 head.2 headDistinct chosenDistinct subset
      (valid head List.mem_cons_self) symmetric (rows head List.mem_cons_self) pivot
      (away head List.mem_cons_self) (chosen head List.mem_cons_self)
    have before (pair : List Nat × List Nat) (member : pair ∈ tail)
        (j : Nat) (target : j ∈ pair.2) : edge (first.name pivot) (first.name j) := by
      have inGroup := (groups pair (List.mem_cons_of_mem head member)).2.2 target
      have outside : j ∉ head.1 := fun h => separated pair member j h inGroup
      rw [unchanged pivot (away head List.mem_cons_self),unchanged j outside]
      exact chosen pair (List.mem_cons_of_mem head member) j target
    obtain ⟨last,tailImage,tailFixed,tailEdges⟩ := ih first
      (fun pair member => groups pair (List.mem_cons_of_mem head member))
      (fun pair member => valid pair (List.mem_cons_of_mem head member))
      (fun pair member => rows pair (List.mem_cons_of_mem head member)) tailSeparate
      (fun pair member => away pair (List.mem_cons_of_mem head member)) before
    refine ⟨last,?_,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,firstEqual⟩ := tailImage i hi
      obtain ⟨k,hk,lastEqual⟩ := headImage j hj
      exact ⟨k,hk,firstEqual.trans lastEqual⟩
    · intro i outside
      exact (tailFixed i (fun pair member => outside pair (List.mem_cons_of_mem head member))).trans
        (unchanged i (outside head List.mem_cons_self))
    · intro j member
      rcases List.mem_append.mp member with early | later
      · have inHead := List.mem_of_mem_take early
        rw [tailFixed pivot (fun pair member => away pair (List.mem_cons_of_mem head member)),
          tailFixed j (fun pair member => separated pair member j inHead)]
        exact headEdges j early
      · exact tailEdges j later

end W402.GrowthProgram

namespace W402.GrowthProgram.NeighborBundles

def bundles : List (List Nat) → Nat → Nat → List (List Nat × Nat)
  | [], capacity, needed =>
      if needed ≤ capacity then [([], needed)] else []
  | group :: groups, capacity, needed =>
      (List.range (min group.length needed + 1)).flatMap fun chosen =>
        (bundles groups capacity (needed - chosen)).map fun pair =>
          (group.take chosen ++ pair.1, pair.2)

inductive Choice : List (List Nat) → Nat → List Nat → Nat → Prop where
  | finish (fresh : Nat) : Choice [] fresh [] fresh
  | add {groups : List (List Nat)} {needed fresh : Nat} {old : List Nat}
      (group : List Nat) (chosen : Nat) (available : chosen ≤ group.length)
      (rest : Choice groups needed old fresh) :
      Choice (group :: groups) (chosen + needed) (group.take chosen ++ old) fresh

theorem Choice.mem {groups : List (List Nat)} {needed fresh capacity : Nat} {old : List Nat}
    (choice : Choice groups needed old fresh) (room : fresh ≤ capacity) :
    (old, fresh) ∈ bundles groups capacity needed := by
  induction choice with
  | finish fresh => simp [bundles, room]
  | @add groups needed fresh old group chosen available rest ih =>
    change _ ∈ (List.range _).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨chosen, List.mem_range.mpr (by omega), ?_⟩
    change _ ∈ (bundles groups capacity (chosen + needed - chosen)).map _
    rw [show chosen + needed - chosen = needed by omega]
    exact List.mem_map.mpr ⟨(old, fresh), ih room, rfl⟩

theorem covers {groups : List (List Nat)} {needed capacity : Nat}
    {admissible : List Nat × Nat → Prop}
    (existsChoice : ∃ old fresh, Choice groups needed old fresh ∧
      fresh ≤ capacity ∧ admissible (old, fresh))
    (closed : ∀ pair ∈ bundles groups capacity needed, ¬ admissible pair) : False := by
  obtain ⟨old, fresh, choice, room, actual⟩ := existsChoice
  exact closed _ (choice.mem room) actual

def addNamed (board : Board) (pivot : Nat) : List Nat → Board
  | [] => board
  | target :: rest => addNamed (addEdge board pivot target) pivot rest

theorem place_named {V : Type u} {edge : V → V → Prop} {a b : V}
    (symmetric : ∀ x y, edge x y → edge y x) {pivot : Nat} (targets : List Nat)
    {board : Board} (p : Placement edge a b board) (inside : pivot < board.size)
    (real : ∀ y ∈ targets, y < board.size ∧ edge (p.name pivot) (p.name y)) :
    ∃ q : Placement edge a b (addNamed board pivot targets), q.name = p.name := by
  induction targets generalizing board with
  | nil => exact ⟨p, rfl⟩
  | cons y rest ih =>
    obtain ⟨valid, next⟩ := real y List.mem_cons_self
    have size : (addEdge board pivot y).size = board.size := by
      change max board.size (y+1) = board.size
      omega
    let step := p.named symmetric inside valid next
    have labels : step.name = p.name := rfl
    have remaining (j : Nat) (hj : j ∈ rest) :
        j < (addEdge board pivot y).size ∧ edge (step.name pivot) (step.name j) := by
      rw [size, labels]
      exact real j (List.mem_cons_of_mem y hj)
    obtain ⟨q, same⟩ := ih step (size.symm ▸ inside) remaining
    exact ⟨q, same.trans labels⟩

end W402.GrowthProgram.NeighborBundles

namespace W402.GrowthProgram.NeighborBundles

def addFresh (board : Board) (pivot : Nat) : Nat → Board
  | 0 => board
  | count + 1 => addFresh (addEdge board pivot board.size) pivot count

theorem addNamed_size (board : Board) (pivot : Nat) (old : List Nat)
    (inside : ∀ j ∈ old, j < board.size) : (addNamed board pivot old).size = board.size := by
  induction old generalizing board with
  | nil => rfl
  | cons y rest ih =>
    have valid := inside y List.mem_cons_self
    have same : (addEdge board pivot y).size = board.size := by
      change max board.size (y+1) = board.size
      omega
    change (addNamed (addEdge board pivot y) pivot rest).size = _
    rw [ih, same]
    intro j member
    rw [same]
    exact inside j (List.mem_cons_of_mem y member)

theorem place_fresh_list {V : Type u} {edge : V → V → Prop} {a b : V}
    (symmetric : ∀ x y, edge x y → edge y x) {pivot : Nat} (vertices : List V)
    {board : Board} (p : Placement edge a b board) (inside : pivot < board.size)
    (room : board.size + vertices.length ≤ 21) (distinct : vertices.Nodup)
    (fresh : ∀ w ∈ vertices, ∀ i, i < board.size → p.name i ≠ w)
    (real : ∀ w ∈ vertices, edge (p.name pivot) w) :
    ∃ q : Placement edge a b (addFresh board pivot vertices.length),
      ∀ i, i < board.size → q.name i = p.name i := by
  induction vertices generalizing board with
  | nil => exact ⟨p, fun _ _ => rfl⟩
  | cons v rest ih =>
    have room' : board.size + (rest.length+1) ≤ 21 := room
    have size : (addEdge board pivot board.size).size = board.size+1 := by
      change max board.size (board.size+1) = board.size+1
      omega
    let next := p.fresh symmetric inside (by omega) v
      (fresh v List.mem_cons_self) (real v List.mem_cons_self)
    have prior (i : Nat) (hi : i < board.size) : next.name i = p.name i := by
      change (if i = board.size then v else p.name i) = p.name i
      exact if_neg (Nat.ne_of_lt hi)
    have newest : next.name board.size = v := by
      change (if board.size = board.size then v else p.name board.size) = v
      exact if_pos rfl
    have noRepeat := (List.nodup_cons.mp distinct).1
    have unused (w : V) (hw : w ∈ rest) (i : Nat) (hi : i < (addEdge board pivot board.size).size) :
        next.name i ≠ w := by
      rw [size] at hi
      by_cases old : i < board.size
      · rw [prior i old]
        exact fresh w (List.mem_cons_of_mem v hw) i old
      · have last : i = board.size := by omega
        rw [last, newest]
        intro same
        exact noRepeat (same.symm ▸ hw)
    have adjacent (w : V) (hw : w ∈ rest) : edge (next.name pivot) w := by
      rw [prior pivot inside]
      exact real w (List.mem_cons_of_mem v hw)
    obtain ⟨q, unchanged⟩ := ih next (by omega) (by omega) (List.nodup_cons.mp distinct).2 unused adjacent
    exact ⟨q, fun i hi => (unchanged i (by omega)).trans (prior i hi)⟩

theorem place_bundle {V : Type u} {edge : V → V → Prop} {a b : V}
    (symmetric : ∀ x y, edge x y → edge y x) {pivot : Nat} (old : List Nat) (vertices : List V)
    {board : Board} (p : Placement edge a b board) (inside : pivot < board.size)
    (known : ∀ j ∈ old, j < board.size ∧ edge (p.name pivot) (p.name j))
    (room : board.size + vertices.length ≤ 21) (distinct : vertices.Nodup)
    (fresh : ∀ w ∈ vertices, ∀ i, i < board.size → p.name i ≠ w)
    (real : ∀ w ∈ vertices, edge (p.name pivot) w) :
    ∃ q : Placement edge a b (addFresh (addNamed board pivot old) pivot vertices.length),
      ∀ i, i < board.size → q.name i = p.name i := by
  obtain ⟨named, labels⟩ := place_named symmetric old p inside known
  have size := addNamed_size board pivot old (fun j hj => (known j hj).1)
  obtain ⟨q, unchanged⟩ := place_fresh_list symmetric vertices named (size.symm ▸ inside)
    (size.symm ▸ room) distinct (by simpa only [size, labels] using fresh)
    (by simpa only [labels] using real)
  exact ⟨q, fun i hi => (unchanged i (size.symm ▸ hi)).trans (congrFun labels i)⟩

end W402.GrowthProgram.NeighborBundles

namespace W402.GrowthProgram
open NeighborBundles

def chosenCount : List (List Nat × List Nat) → Nat
  | [] => 0
  | pair :: tail => pair.2.length + chosenCount tail

theorem prefix_choice (classes : List (List Nat × List Nat)) (fresh : Nat)
    (valid : ∀ pair ∈ classes, pair.2.length ≤ pair.1.length) :
    Choice (classes.map Prod.fst) (chosenCount classes + fresh) (selectedPrefixes classes) fresh := by
  induction classes with
  | nil => simpa only [List.map_nil,chosenCount,selectedPrefixes,Nat.zero_add] using Choice.finish fresh
  | cons pair tail ih =>
    simpa only [List.map_cons,chosenCount,selectedPrefixes,Nat.add_assoc] using
      Choice.add pair.1 pair.2.length (valid pair List.mem_cons_self)
        (ih (fun p member => valid p (List.mem_cons_of_mem pair member)))

theorem selected_mem {classes : List (List Nat × List Nat)} {j : Nat}
    (member : j ∈ selectedPrefixes classes) : ∃ pair ∈ classes, j ∈ pair.1 := by
  induction classes with
  | nil => exact (List.not_mem_nil member).elim
  | cons pair tail ih =>
    rcases List.mem_append.mp member with head | rest
    · exact ⟨pair,List.mem_cons_self,List.mem_of_mem_take head⟩
    · obtain ⟨p,hp,selected⟩ := ih rest
      exact ⟨p,List.mem_cons_of_mem pair hp,selected⟩

theorem Placement.canonical_bundle {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} (p : Placement edge a b board) (classes : List (List Nat × List Nat))
    (pivot : Nat) (physicalSymmetric : ∀ u v, edge u v → edge v u)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (inside : pivot < board.size)
    (groups : ∀ pair ∈ classes, pair.1.Nodup ∧ pair.2.Nodup ∧ pair.2 ⊆ pair.1)
    (valid : ∀ pair ∈ classes, ∀ i ∈ pair.1, i < board.size ∧ 2 ≤ i)
    (rows : ∀ pair ∈ classes, ∀ i ∈ pair.1, ∀ j ∈ pair.1, ∀ z, z < 22 →
      adjacent board i z = adjacent board j z)
    (disjoint : classes.Pairwise (fun x y => ∀ i ∈ x.1, i ∉ y.1))
    (away : ∀ pair ∈ classes, pivot ∉ pair.1)
    (chosen : ∀ pair ∈ classes, ∀ j ∈ pair.2, edge (p.name pivot) (p.name j))
    (fresh : List V) (distinct : fresh.Nodup) (room : board.size + fresh.length ≤ 21)
    (unused : ∀ w ∈ fresh, ∀ i, i < board.size → p.name i ≠ w)
    (edges : ∀ w ∈ fresh, edge (p.name pivot) w) :
    Nonempty (Placement edge a b
      (addFresh (addNamed board pivot (selectedPrefixes classes)) pivot fresh.length)) := by
  obtain ⟨q,image,unchanged,actual⟩ := p.realize_classes classes pivot symmetric groups valid rows disjoint away chosen
  have pivotImage : q.name pivot = p.name pivot := unchanged pivot away
  have old (j : Nat) (member : j ∈ selectedPrefixes classes) :
      j < board.size ∧ edge (q.name pivot) (q.name j) := by
    obtain ⟨pair,chosenPair,contained⟩ := selected_mem member
    exact ⟨(valid pair chosenPair j contained).1,actual j member⟩
  have outside (w : V) (member : w ∈ fresh) (i : Nat) (bound : i < board.size) : q.name i ≠ w := by
    obtain ⟨j,within,same⟩ := image i bound
    rw [same]
    exact unused w member j within
  obtain ⟨result,_⟩ := place_bundle physicalSymmetric (selectedPrefixes classes) fresh q inside old room
    distinct outside (by simpa only [pivotImage] using edges)
  exact ⟨result⟩

end W402.GrowthProgram

namespace W402.GrowthProgram
open NeighborBundles

def selectedClasses (groups : List (List Nat)) (selected : List Nat) :
    List (List Nat × List Nat) :=
  groups.map fun group => (group, group.filter fun i => decide (i ∈ selected))

theorem selected_count (groups : List (List Nat)) (selected : List Nat)
    (partition : groups.flatten.Nodup) (unique : selected.Nodup)
    (covered : selected ⊆ groups.flatten) :
    chosenCount (selectedClasses groups selected) = selected.length := by
  have length_formula :
      chosenCount (selectedClasses groups selected) =
        (groups.flatten.filter fun i => decide (i ∈ selected)).length := by
    clear partition unique covered
    induction groups with
    | nil => rfl
    | cons group tail ih =>
      simpa only [selectedClasses,List.map_cons,chosenCount,List.flatten_cons,
        List.filter_append,List.length_append] using
        congrArg (fun n => (group.filter fun i => decide (i ∈ selected)).length+n) ih
  rw [length_formula]
  have same : (groups.flatten.filter fun i => decide (i ∈ selected)).Perm selected := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ partition) unique).mpr
    intro i
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun member => ⟨covered member,member⟩⟩
  exact same.length_eq

theorem selected_classes_shape (groups : List (List Nat)) (selected : List Nat)
    (partition : groups.flatten.Nodup) :
    (∀ pair ∈ selectedClasses groups selected,
      pair.1.Nodup ∧ pair.2.Nodup ∧ pair.2 ⊆ pair.1) ∧
    (selectedClasses groups selected).Pairwise (fun x y => ∀ i ∈ x.1, i ∉ y.1) := by
  obtain ⟨within,between⟩ := List.pairwise_flatten.mp partition
  constructor
  · intro pair member
    obtain ⟨group,inGroups,rfl⟩ := List.mem_map.mp member
    exact ⟨within group inGroups,List.Pairwise.filter _ (within group inGroups),
      fun _ selectedMember => (List.mem_filter.mp selectedMember).1⟩
  · apply List.pairwise_map.mpr
    exact between.imp (fun apart i hi other => apart i hi i other rfl)

theorem Placement.canonical_children_cover {V : Type u} {edge : V → V → Prop}
    {a b : V} {board : Board} (p : Placement edge a b board)
    (groups : List (List Nat)) (pivot needed : Nat) (selected : List Nat)
    (fresh : List V) (partition : groups.flatten.Nodup) (unique : selected.Nodup)
    (covered : selected ⊆ groups.flatten) (total : selected.length + fresh.length = needed)
    (physicalSymmetric : ∀ u v, edge u v → edge v u)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (inside : pivot < board.size)
    (valid : ∀ group ∈ groups, ∀ i ∈ group, i < board.size ∧ 2 ≤ i)
    (rows : ∀ group ∈ groups, ∀ i ∈ group, ∀ j ∈ group, ∀ z, z < 22 →
      adjacent board i z = adjacent board j z)
    (away : ∀ group ∈ groups, pivot ∉ group)
    (oldEdges : ∀ j ∈ selected, edge (p.name pivot) (p.name j))
    (distinct : fresh.Nodup) (room : board.size + fresh.length ≤ 21)
    (unused : ∀ w ∈ fresh, ∀ i, i < board.size → p.name i ≠ w)
    (newEdges : ∀ w ∈ fresh, edge (p.name pivot) w) :
    ∃ pair ∈ bundles groups (21-board.size) needed,
      Nonempty (Placement edge a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let classes := selectedClasses groups selected
  have shape := selected_classes_shape groups selected partition
  have labels : classes.map Prod.fst = groups := by
    simp only [classes,selectedClasses,List.map_map,Function.comp_def,List.map_id']
  have sizes : ∀ pair ∈ classes, pair.2.length ≤ pair.1.length := by
    intro pair member
    exact (shape.1 pair member).2.1.length_le_of_subset (shape.1 pair member).2.2
  have count : chosenCount classes + fresh.length = needed := by
    rw [selected_count groups selected partition unique covered]
    exact total
  have choice : Choice groups needed (selectedPrefixes classes) fresh.length := by
    simpa only [labels,count] using prefix_choice classes fresh.length sizes
  refine ⟨(selectedPrefixes classes,fresh.length),choice.mem (by omega),?_⟩
  refine p.canonical_bundle classes pivot physicalSymmetric symmetric inside shape.1 ?_ ?_ shape.2 ?_ ?_
    fresh distinct room unused newEdges
  · intro pair member i hi
    obtain ⟨group,inGroups,rfl⟩ := List.mem_map.mp member
    exact valid group inGroups i hi
  · intro pair member i hi j hj z hz
    obtain ⟨group,inGroups,rfl⟩ := List.mem_map.mp member
    exact rows group inGroups i hi j hj z hz
  · intro pair member
    obtain ⟨group,inGroups,rfl⟩ := List.mem_map.mp member
    exact away group inGroups
  · intro pair member j hj
    obtain ⟨group,_,rfl⟩ := List.mem_map.mp member
    exact oldEdges j (of_decide_eq_true (List.mem_filter.mp hj).2)

end W402.GrowthProgram

namespace W402.GrowthProgram
open SimpleGraph NeighborBundles

theorem count_named_flags (flag : Nat → Bool) (n : Nat) :
    count flag n = ((Finset.univ : Finset (Fin n)).filter fun i => flag i.val).card := by
  have same : count flag n = W402.EndpointCapacity.flagCount flag n := by
    induction n with
    | zero => rfl
    | succ n ih => change count flag n + _ = W402.EndpointCapacity.flagCount flag n + _; rw [ih]
  exact same.trans (W402.EndpointCapacity.flagCount_eq_card flag n)

theorem Placement.choose_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {board : Board} (p : Placement G.Adj a b board)
    (pivot quota : Nat) (inside : pivot < board.size)
    (enough : quota ≤ G.degree (p.name pivot)) (bounded : Fintype.card V ≤ 21) :
    ∃ old : List Nat, ∃ fresh : List V,
      old.Nodup ∧ fresh.Nodup ∧
      old.length + fresh.length = quota - count (adjacent board pivot) board.size ∧
      board.size + fresh.length ≤ 21 ∧
      (∀ j ∈ old, j < board.size ∧ adjacent board pivot j = false ∧
        G.Adj (p.name pivot) (p.name j)) ∧
      (∀ w ∈ fresh, G.Adj (p.name pivot) w ∧
        ∀ i, i < board.size → p.name i ≠ w) := by
  classical
  let names : Fin board.size ↪ V :=
    ⟨fun i => p.name i.val,fun i j same => Fin.ext (p.injective _ _ i.isLt j.isLt same)⟩
  let known := (Finset.univ : Finset (Fin board.size)).filter fun i => adjacent board pivot i.val
  have covered : known.map names ⊆ G.neighborFinset (p.name pivot) := by
    intro v member
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp member
    have small := p.small
    exact (G.mem_neighborFinset _ _).mpr
      (p.holds pivot i.val (by omega) (by omega) (Finset.mem_filter.mp hi).2).2.2
  obtain ⟨selected,unused,total,capacity,oldProperties,newProperties⟩ :=
    W402.QuotaBundle.choose names (G.neighborFinset (p.name pivot)) known covered enough bounded
  have countKnown : known.card = count (adjacent board pivot) board.size :=
    (count_named_flags _ _).symm
  let old := selected.toList.map Fin.val
  let fresh := unused.toList
  have oldUnique : old.Nodup := by
    apply List.pairwise_map.mpr
    exact selected.nodup_toList.imp (fun different same => different (Fin.ext same))
  have oldLength : old.length = selected.card := by
    simp only [old,List.length_map,Finset.length_toList]
  have freshLength : fresh.length = unused.card := Finset.length_toList _
  refine ⟨old,fresh,oldUnique,unused.nodup_toList,?_,?_,?_,?_⟩
  · rw [oldLength,freshLength,← countKnown]
    exact total
  · have small := p.small
    rw [freshLength]
    omega
  · intro j member
    obtain ⟨i,chosen,rfl⟩ := List.mem_map.mp member
    obtain ⟨unknown,neighbor⟩ := oldProperties i (Finset.mem_toList.mp chosen)
    refine ⟨i.isLt,?_,(G.mem_neighborFinset _ _).mp neighbor⟩
    cases bit : adjacent board pivot i.val with
    | false => rfl
    | true => exact (unknown (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩)).elim
  · intro v member
    obtain ⟨neighbor,outside⟩ := newProperties v (Finset.mem_toList.mp member)
    exact ⟨(G.mem_neighborFinset _ _).mp neighbor,fun i hi => outside ⟨i,hi⟩⟩

theorem Placement.batch_children_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {board : Board} (p : Placement G.Adj a b board)
    (groups : List (List Nat)) (pivot quota : Nat)
    (partition : groups.flatten.Nodup) (inside : pivot < board.size)
    (enough : quota ≤ G.degree (p.name pivot)) (bounded : Fintype.card V ≤ 21)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (valid : ∀ group ∈ groups, ∀ i ∈ group, i < board.size ∧ 2 ≤ i)
    (rows : ∀ group ∈ groups, ∀ i ∈ group, ∀ j ∈ group, ∀ z, z < 22 →
      adjacent board i z = adjacent board j z)
    (away : ∀ group ∈ groups, pivot ∉ group)
    (covers : ∀ j, j < board.size → adjacent board pivot j = false →
      G.Adj (p.name pivot) (p.name j) → j ∈ groups.flatten) :
    ∃ pair ∈ bundles groups (21-board.size) (quota-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  obtain ⟨old,fresh,oldUnique,freshUnique,total,room,oldProperties,newProperties⟩ :=
    p.choose_neighbors pivot quota inside enough bounded
  exact p.canonical_children_cover groups pivot _ old fresh partition oldUnique
    (fun j member => covers j (oldProperties j member).1 (oldProperties j member).2.1
      (oldProperties j member).2.2) total (fun _ _ edge => edge.symm) symmetric inside valid rows away
    (fun j member => (oldProperties j member).2.2) freshUnique room
    (fun w member => (newProperties w member).2)
    (fun w member => (newProperties w member).1)

end W402.GrowthProgram

namespace W402.RowClasses
open W402.GrowthProgram

def cluster (key : Nat → Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, head :: tail =>
      (head :: tail.filter (fun i => decide (key i = key head))) ::
        cluster key fuel (tail.filter fun i => !decide (key i = key head))

theorem cluster_perm (key : Nat → Nat) (fuel : Nat) (labels : List Nat)
    (enough : labels.length ≤ fuel) : (cluster key fuel labels).flatten.Perm labels := by
  induction fuel generalizing labels with
  | zero =>
    have empty : labels = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst labels
    rfl
  | succ fuel ih =>
    cases labels with
    | nil => rfl
    | cons head tail =>
      let pred := fun i => decide (key i = key head)
      have shorter := List.length_filter_le (fun i => !pred i) tail
      have rest := ih (tail.filter fun i => !pred i) (by simp only [List.length_cons] at enough; omega)
      have merged := (rest.append_left (tail.filter pred)).trans (List.filter_append_perm pred tail)
      exact merged.cons head

theorem cluster_keys (key : Nat → Nat) (fuel : Nat) (labels : List Nat) :
    ∀ group ∈ cluster key fuel labels, ∀ i ∈ group, ∀ j ∈ group, key i = key j := by
  induction fuel generalizing labels with
  | zero => intro group member; exact (List.not_mem_nil member).elim
  | succ fuel ih =>
    cases labels with
    | nil => intro group member; exact (List.not_mem_nil member).elim
    | cons head tail =>
      intro group member
      rcases List.mem_cons.mp member with rfl | later
      · have one (i : Nat) (member : i ∈ head :: tail.filter (fun z => decide (key z = key head))) :
            key i = key head := by
          rcases List.mem_cons.mp member with rfl | inTail
          · rfl
          · exact of_decide_eq_true (List.mem_filter.mp inTail).2
        intro i hi j hj
        exact (one i hi).trans (one j hj).symm
      · exact ih _ group later

def rowKey (board : Board) (i : Nat) : Nat :=
  (board.bits >>> (22*i)) &&& (2^22-1)

theorem rowKey_bit (board : Board) (i j : Nat) (bound : j < 22) :
    (rowKey board i).testBit j = adjacent board i j := by
  simp only [rowKey,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    decide_eq_true bound,Bool.and_true,Nat.testBit_shiftRight,adjacent]

def groups (board : Board) (labels : List Nat) : List (List Nat) :=
  cluster (rowKey board) labels.length labels

theorem groups_perm (board : Board) (labels : List Nat) :
    (groups board labels).flatten.Perm labels := cluster_perm _ _ _ (Nat.le_refl _)

theorem groups_nodup (board : Board) (labels : List Nat) (unique : labels.Nodup) :
    (groups board labels).flatten.Nodup := (groups_perm board labels).symm.nodup unique

theorem groups_rows (board : Board) (labels : List Nat) :
    ∀ group ∈ groups board labels, ∀ i ∈ group, ∀ j ∈ group, ∀ z, z < 22 →
      adjacent board i z = adjacent board j z := by
  intro group member i hi j hj z hz
  have same := cluster_keys (rowKey board) labels.length labels group member i hi j hj
  have bits := congrArg (fun mask => mask.testBit z) same
  simpa only [rowKey_bit board i z hz,rowKey_bit board j z hz] using bits

end W402.RowClasses

namespace W402.GrowthProgram
open NeighborBundles

def Symmetric (board : Board) : Prop :=
  ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true

def Extends (before after : Board) : Prop :=
  before.size ≤ after.size ∧
    ∀ i j, i < 22 → j < 22 → adjacent before i j = true → adjacent after i j = true

theorem Extends.trans {a b c : Board} (ab : Extends a b) (bc : Extends b c) : Extends a c :=
  ⟨Nat.le_trans ab.1 bc.1,fun i j hi hj edge => bc.2 i j hi hj (ab.2 i j hi hj edge)⟩

theorem addEdge_extends (board : Board) {x y : Nat} (hx : x < 22) (hy : y < 22) :
    Extends board (addEdge board x y) := by
  refine ⟨Nat.le_max_left _ _,?_⟩
  intro i j _ hj edge
  exact (adjacent_add board hx hy hj).mpr (Or.inl edge)

theorem addEdge_symmetric {board : Board} (symmetric : Symmetric board)
    {x y : Nat} (hx : x < 22) (hy : y < 22) : Symmetric (addEdge board x y) := by
  intro i j hi hj edge
  apply (adjacent_add board hx hy hi).mpr
  rcases (adjacent_add board hx hy hj).mp edge with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (symmetric i j hi hj old)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem addNamed_extends (board : Board) (pivot : Nat) (old : List Nat)
    (hp : pivot < 22) (inside : ∀ j ∈ old, j < 22) :
    Extends board (addNamed board pivot old) := by
  induction old generalizing board with
  | nil => exact ⟨Nat.le_refl _,fun _ _ _ _ edge => edge⟩
  | cons y rest ih =>
    exact (addEdge_extends board hp (inside y List.mem_cons_self)).trans
      (ih (addEdge board pivot y) (fun j member => inside j (List.mem_cons_of_mem y member)))

theorem addNamed_symmetric {board : Board} (symmetric : Symmetric board)
    (pivot : Nat) (old : List Nat) (hp : pivot < 22) (inside : ∀ j ∈ old, j < 22) :
    Symmetric (addNamed board pivot old) := by
  induction old generalizing board with
  | nil => exact symmetric
  | cons y rest ih =>
    exact ih (addEdge_symmetric symmetric hp (inside y List.mem_cons_self))
      (fun j member => inside j (List.mem_cons_of_mem y member))

theorem addFresh_size (board : Board) (pivot fresh : Nat) :
    (addFresh board pivot fresh).size = board.size + fresh := by
  induction fresh generalizing board with
  | zero => simp [addFresh]
  | succ n ih =>
    change (addFresh (addEdge board pivot board.size) pivot n).size = _
    rw [ih]
    change max board.size (board.size+1)+n = board.size+(n+1)
    omega

theorem addFresh_extends (board : Board) (pivot fresh : Nat)
    (hp : pivot < 22) (room : board.size + fresh ≤ 21) :
    Extends board (addFresh board pivot fresh) := by
  induction fresh generalizing board with
  | zero => exact ⟨Nat.le_refl _,fun _ _ _ _ edge => edge⟩
  | succ n ih =>
    have size : (addEdge board pivot board.size).size = board.size+1 := by
      change max board.size (board.size+1)=board.size+1
      omega
    exact (addEdge_extends board hp (by omega)).trans
      (ih (addEdge board pivot board.size) (by rw [size]; omega))

theorem addFresh_symmetric {board : Board} (symmetric : Symmetric board)
    (pivot fresh : Nat) (hp : pivot < 22) (room : board.size+fresh ≤ 21) :
    Symmetric (addFresh board pivot fresh) := by
  induction fresh generalizing board with
  | zero => exact symmetric
  | succ n ih =>
    have size : (addEdge board pivot board.size).size = board.size+1 := by
      change max board.size (board.size+1)=board.size+1
      omega
    exact ih (addEdge_symmetric symmetric hp (by omega)) (by rw [size]; omega)

theorem bundles_members (groups : List (List Nat)) (capacity needed : Nat)
    (old : List Nat) (fresh : Nat) (member : (old,fresh) ∈ bundles groups capacity needed) :
    fresh ≤ capacity ∧ ∀ j ∈ old, j ∈ groups.flatten := by
  induction groups generalizing needed old fresh with
  | nil =>
    by_cases room : needed ≤ capacity
    · have equal : (old,fresh) = ([],needed) := by simpa [bundles,room] using member
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      exact ⟨room,fun _ absent => (List.not_mem_nil absent).elim⟩
    · simp [bundles,room] at member
  | cons group groups ih =>
    obtain ⟨chosen,_,mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨pair,remaining,equal⟩ := List.mem_map.mp mapped
    obtain ⟨tail,amount⟩ := pair
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    obtain ⟨room,inside⟩ := ih (needed-chosen) tail amount remaining
    refine ⟨room,?_⟩
    intro j present
    rcases List.mem_append.mp present with initial | later
    · exact List.mem_flatten.mpr ⟨group,List.mem_cons_self,List.mem_of_mem_take initial⟩
    · obtain ⟨g,hg,hj⟩ := List.mem_flatten.mp (inside j later)
      exact List.mem_flatten.mpr ⟨g,List.mem_cons_of_mem group hg,hj⟩

theorem bundles_preserve (board : Board) (groups : List (List Nat))
    (pivot needed : Nat) (symmetric : Symmetric board) (small : board.size ≤ 21)
    (hp : pivot < board.size) (inside : ∀ j ∈ groups.flatten, j < board.size)
    (pair : List Nat × Nat) (member : pair ∈ bundles groups (21-board.size) needed) :
    let next := addFresh (addNamed board pivot pair.1) pivot pair.2
    next.size ≤ 21 ∧ Symmetric next ∧ Extends board next := by
  obtain ⟨room,labels⟩ := bundles_members groups (21-board.size) needed pair.1 pair.2 member
  have oldInside : ∀ j ∈ pair.1, j < board.size := fun j present => inside j (labels j present)
  have same := addNamed_size board pivot pair.1 oldInside
  have bounded : ∀ j ∈ pair.1, j < 22 := fun j present => by have := oldInside j present; omega
  have pivotBound : pivot < 22 := by omega
  have finalRoom : (addNamed board pivot pair.1).size+pair.2 ≤ 21 := by rw [same]; omega
  refine ⟨?_,?_,?_⟩
  · rw [addFresh_size]
    exact finalRoom
  · exact addFresh_symmetric (addNamed_symmetric symmetric pivot pair.1 pivotBound bounded)
      pivot pair.2 pivotBound finalRoom
  · exact (addNamed_extends board pivot pair.1 pivotBound bounded).trans
      (addFresh_extends _ pivot pair.2 pivotBound finalRoom)

end W402.GrowthProgram

namespace W402.GrowthProgram
open SimpleGraph NeighborBundles W402.EndpointCapacity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem Placement.unknown_ordinary {board : Board} {minimal : Bool}
    (p : Placement G.Adj a b board) (world : World G a b minimal)
    (symmetric : Symmetric board)
    (fullMarks : ∀ j, j < 2 → 2 ≤ count (adjacent board j) board.size)
    {pivot j : Nat} (inside : pivot < board.size) (named : j < board.size)
    (unknown : adjacent board pivot j = false)
    (edge : G.Adj (p.name pivot) (p.name j)) : 2 ≤ j := by
  by_contra low
  have marked : j < 2 := by omega
  have counts : visibleDegree board.size (matrixRow board) j =
      count (adjacent board j) board.size := by
    change flagCount (fun i => (matrixRow board j).testBit i) board.size = _
    have flags : (fun i => (matrixRow board j).testBit i) = adjacent board j := by
      funext i
      exact Nat.testBit_shiftRight _
    rw [flags]
    exact (flagCount_eq_card _ _).trans (count_named_flags _ _).symm
  have saturated : saturatedAt board.size (matrixRow board) minimal j = true := by
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true marked,decide_eq_true ?_⟩
    rw [counts]
    exact fullMarks j marked
  have known := saturation_covers world p ⟨j,named⟩ saturated ⟨pivot,inside⟩ edge.symm
  have positive : adjacent board j pivot = true := by
    simpa only [matrixRow,adjacent,Nat.testBit_shiftRight] using known
  have small := p.small
  have opposite := symmetric j pivot (by omega) (by omega) positive
  rw [unknown] at opposite
  cases opposite

theorem Placement.required_degree {board : Board} {minimal : Bool}
    (p : Placement G.Adj a b board) (world : World G a b minimal)
    {pivot : Nat} (inside : pivot < board.size) : required pivot ≤ G.degree (p.name pivot) := by
  by_cases marked : pivot < 2
  · simpa only [required,if_pos marked] using world.floor (p.name pivot)
  · rw [required,if_neg marked]
    have large := p.large
    apply world.ordinary
    · intro equal
      have same := p.injective pivot 0 inside (by omega) (equal.trans p.first.symm)
      omega
    · intro equal
      have same := p.injective pivot 1 inside (by omega) (equal.trans p.second.symm)
      omega

end W402.GrowthProgram

namespace W402.EndpointMasks

def eraseTarget (targets vertex : Nat) : Nat :=
  if targets.testBit vertex then targets ^^^ 2^vertex else targets

theorem eraseTarget_bit (targets vertex other : Nat) :
    (eraseTarget targets vertex).testBit other =
      (targets.testBit other && decide (other ≠ vertex)) := by
  by_cases same : other = vertex
  · subst other
    cases bit : targets.testBit vertex <;>
      simp [eraseTarget,bit,Nat.testBit_xor]
  · cases bit : targets.testBit vertex <;>
      simp [eraseTarget,bit,Nat.testBit_xor,same,Ne.symm same]

theorem eraseTarget_keeps (targets vertex other : Nat)
    (kept : (eraseTarget targets vertex).testBit other = true) : targets.testBit other = true := by
  rw [eraseTarget_bit] at kept
  exact (Bool.and_eq_true_iff.mp kept).1

theorem eraseTarget_removed (targets vertex other : Nat)
    (present : targets.testBit other = true)
    (removed : (eraseTarget targets vertex).testBit other = false) : other = vertex := by
  rw [eraseTarget_bit,present,Bool.true_and] at removed
  by_cases same : other = vertex
  · exact same
  · rw [decide_eq_true same] at removed
    cases removed

end W402.EndpointMasks

namespace W402.EndpointMasks

def withoutBits (bits excluded : Nat) : Nat := bits ^^^ (bits &&& excluded)

theorem withoutBits_bit (bits excluded vertex : Nat) :
    (withoutBits bits excluded).testBit vertex = (bits.testBit vertex && !excluded.testBit vertex) := by
  simp only [withoutBits, Nat.testBit_xor, Nat.testBit_and]
  cases bits.testBit vertex <;> cases excluded.testBit vertex <;> rfl

def scanRow (step : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, targets => targets
  | fuel+1, row, targets =>
    if row = 0 ∨ targets = 0 then targets else
      scanRow step fuel (eraseTarget row row.log2) (step row.log2 targets)

theorem scanRow_removed (step : Nat → Nat → Nat) (last : Nat)
    (closed : Nat → Prop) (one : ∀ vertex targets, targets.testBit last = true →
      (step vertex targets).testBit last = false → closed vertex)
    (fuel row targets : Nat) (present : targets.testBit last = true)
    (removed : (scanRow step fuel row targets).testBit last = false) :
    ∃ vertex, row.testBit vertex = true ∧ closed vertex := by
  induction fuel generalizing row targets with
  | zero =>
    change targets.testBit last = false at removed
    rw [present] at removed
    cases removed
  | succ fuel ih =>
    by_cases stopped : row = 0 ∨ targets = 0
    · have gone : targets.testBit last = false := by simpa only [scanRow, if_pos stopped] using removed
      rw [present] at gone
      cases gone
    · have tail : (scanRow step fuel (eraseTarget row row.log2) (step row.log2 targets)).testBit last =
          false := by simpa only [scanRow, if_neg stopped] using removed
      cases after : (step row.log2 targets).testBit last with
      | false =>
        exact ⟨row.log2, Nat.testBit_log2 (fun z => stopped (Or.inl z)), one _ _ present after⟩
      | true =>
        obtain ⟨v, hit, proof⟩ := ih _ _ after tail
        exact ⟨v, eraseTarget_keeps row row.log2 v hit, proof⟩

def pruneRows (rows : Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, targets => eraseTarget targets v
  | depth+1, v, used, targets =>
    let choices := withoutBits (rows v) used
    if depth = 0 then withoutBits targets choices else
      scanRow (fun w pending => pruneRows rows depth w (used ||| 2^w) pending) 22 choices targets

theorem pruneRows_removed (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (depth start used targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneRows rows depth start used targets).testBit last = false) :
    (endpoints neighbors depth start used).testBit last = true := by
  induction depth generalizing start used targets with
  | zero =>
    have same := eraseTarget_removed targets start last present removed
    subst last
    exact Nat.testBit_two_pow_self
  | succ depth ih =>
    let choices := withoutBits (rows start) used
    have available (w : Nat) (hit : choices.testBit w = true) :
        w ∈ neighbors start ∧ used.testBit w = false := by
      change (withoutBits (rows start) used).testBit w = true at hit
      rw [withoutBits_bit] at hit
      have pair := Bool.and_eq_true_iff.mp hit
      have fresh : used.testBit w = false := by
        cases bit : used.testBit w with
        | false => rfl
        | true =>
          have no := pair.2
          rw [bit] at no
          cases no
      exact ⟨edge start w pair.1, fresh⟩
    apply (member_unionMasks _ last).mpr
    by_cases terminal : depth = 0
    · subst depth
      have lost : (withoutBits targets choices).testBit last = false := by
        simpa only [pruneRows, if_pos rfl, choices] using removed
      rw [withoutBits_bit, present, Bool.true_and] at lost
      have hit : choices.testBit last = true := by
        cases bit : choices.testBit last
        · rw [bit] at lost
          cases lost
        · rfl
      obtain ⟨mem, free⟩ := available last hit
      refine ⟨_, List.mem_map.mpr ⟨last, mem, rfl⟩, ?_⟩
      simpa only [free, Bool.false_eq_true, if_false, endpoints] using (Nat.testBit_two_pow_self (n := last))
    · let step := fun w pending => pruneRows rows depth w (used ||| 2^w) pending
      have gone : (scanRow step 22 choices targets).testBit last = false := by
        simpa only [pruneRows, if_neg terminal, step, choices] using removed
      let closed := fun w => (endpoints neighbors depth w (used ||| 2^w)).testBit last = true
      have one (w pending : Nat) (before : pending.testBit last = true)
          (after : (step w pending).testBit last = false) : closed w :=
        ih w (used ||| 2^w) pending before after
      obtain ⟨w, hit, found⟩ := scanRow_removed step last closed one 22 choices targets present gone
      obtain ⟨mem, free⟩ := available w hit
      refine ⟨_, List.mem_map.mpr ⟨w, mem, rfl⟩, ?_⟩
      simpa only [free, Bool.false_eq_true, if_false] using found

def pruneRowCycles (long : Bool) (rows : Nat → Nat) (start targets : Nat) : Nat :=
  let used := 2^start
  let middle := pruneRows rows 7 start used (pruneRows rows 3 start used targets)
  if long then pruneRows rows 15 start used middle else middle

theorem pruneRowCycles_removed (long : Bool) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (start targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneRowCycles long rows start targets).testBit last = false) :
    (endpoints neighbors 3 start (2^start)).testBit last = true ∨
    (endpoints neighbors 7 start (2^start)).testBit last = true ∨
    (endpoints neighbors 15 start (2^start)).testBit last = true := by
  let used := 2^start
  let first := pruneRows rows 3 start used targets
  let middle := pruneRows rows 7 start used first
  cases one : first.testBit last with
  | false => exact Or.inl (pruneRows_removed rows neighbors edge 3 start used targets last present one)
  | true =>
    cases two : middle.testBit last with
    | false => exact Or.inr (Or.inl (pruneRows_removed rows neighbors edge 7 start used first last one two))
    | true =>
      cases long with
      | false =>
        change middle.testBit last = false at removed
        rw [two] at removed
        cases removed
      | true => exact Or.inr (Or.inr (pruneRows_removed rows neighbors edge 15 start used middle last two removed))

end W402.EndpointMasks

namespace W402.GrowthProgram

open SimpleGraph NeighborBundles W402.EndpointCapacity W402.EndpointMasks

def initialLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  (List.range board.size).filter fun target =>
    decide (2 ≤ target ∧ target ≠ pivot) && !adjacent board pivot target &&
      !saturatedAt board.size (matrixRow board) minimal target

def initialMask (minimal : Bool) (board : Board) (pivot : Nat) : Nat :=
  unionMasks ((initialLabels minimal board pivot).map fun target => 2^target)

def namedRowBits (board : Board) (u : Nat) : Nat :=
  if u < board.size then (matrixRow board u) &&& (2^board.size-1) else 0

theorem namedRowBits_subset (board : Board) (u v : Nat) (hit : (namedRowBits board u).testBit v = true) :
    v ∈ namedNeighbors board.size (matrixRow board) u := by
  by_cases inside : u < board.size
  · rw [namedRowBits, if_pos inside, Nat.testBit_and] at hit
    have both := Bool.and_eq_true_iff.mp hit
    have bound : v < board.size := by
      simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using both.2
    simp only [namedNeighbors, if_pos inside, List.mem_filter, List.mem_range]
    exact ⟨bound, both.1⟩
  · simp [namedRowBits, inside] at hit

def prunedLabels (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool := true) : List Nat :=
  let remaining := pruneRowCycles long (namedRowBits board)
    pivot (initialMask minimal board pivot)
  (initialLabels minimal board pivot).filter fun target => remaining.testBit target

theorem mem_initialLabels {minimal : Bool} {board : Board} {pivot target : Nat} :
    target ∈ initialLabels minimal board pivot ↔
      target < board.size ∧ 2 ≤ target ∧ target ≠ pivot ∧
      adjacent board pivot target = false ∧
      saturatedAt board.size (matrixRow board) minimal target = false := by
  simp [initialLabels, Bool.and_eq_true_iff, and_assoc]

theorem initialMask_member {minimal : Bool} {board : Board} {pivot target : Nat} :
    (initialMask minimal board pivot).testBit target = true ↔
      target ∈ initialLabels minimal board pivot := by
  rw [initialMask, member_unionMasks]
  constructor
  · rintro ⟨mask, member, hit⟩
    obtain ⟨label, inside, rfl⟩ := List.mem_map.mp member
    rw [Nat.testBit_two_pow] at hit
    have same := of_decide_eq_true hit
    subst target
    exact inside
  · intro member
    exact ⟨2^target, List.mem_map.mpr ⟨target, member, rfl⟩, Nat.testBit_two_pow_self⟩

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem Placement.prune_using {board : Board}
    (placement : Placement G.Adj a b board)
    (free : ∀ exponent : Nat, 2 ≤ exponent → ¬ cycleGraph (2^exponent) ⊑ G)
    (long : Bool) (rows : Nat → Nat)
    (included : ∀ u v, (rows u).testBit v = true → v ∈ namedNeighbors board.size (matrixRow board) u)
    {pivot target targets : Nat} (inside : pivot < board.size)
    (present : targets.testBit target = true)
    (edge : G.Adj (placement.name pivot) (placement.name target)) :
    (pruneRowCycles long rows pivot targets).testBit target = true := by
  cases kept : (pruneRowCycles long rows pivot targets).testBit target with
  | true => rfl
  | false =>
    have shape (u v : Nat) (member : v ∈ namedNeighbors board.size (matrixRow board) u) :
        u < board.size ∧ v < board.size ∧ adjacent board u v = true := by
      by_cases valid : u < board.size
      · have pair : v < board.size ∧ (matrixRow board u).testBit v = true := by
          simpa only [namedNeighbors, if_pos valid, List.mem_filter, List.mem_range] using member
        exact ⟨valid, pair.1, (Nat.testBit_shiftRight _).symm.trans pair.2⟩
      · simp only [namedNeighbors, if_neg valid, List.not_mem_nil] at member
    let neighbors := namedNeighbors board.size (matrixRow board)
    have hit := pruneRowCycles_removed long rows neighbors included pivot targets target present kept
    have forbidden : (forbiddenEndpoints neighbors pivot).testBit target = true := by
      simp only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
      rcases hit with four | eight | sixteen
      · exact Or.inl (Or.inl four)
      · exact Or.inl (Or.inr eight)
      · exact Or.inr sixteen
    have blocked := forbiddenEndpoints_sound G neighbors
      placement.name board.size pivot target
      (fun u v member => (shape u v member).2.1)
      placement.injective (fun u v member => by
        obtain ⟨hu, hv, positive⟩ := shape u v member
        have small := placement.small
        exact (placement.holds u v (by omega) (by omega) positive).2.2)
      inside free forbidden
    exact (blocked edge.symm).elim

theorem Placement.prune_actual {board : Board}
    (placement : Placement G.Adj a b board)
    (free : ∀ exponent : Nat, 2 ≤ exponent → ¬ cycleGraph (2^exponent) ⊑ G)
    {pivot target targets : Nat} (inside : pivot < board.size)
    (present : targets.testBit target = true)
    (edge : G.Adj (placement.name pivot) (placement.name target)) (long : Bool := true) :
    (pruneRowCycles long (namedRowBits board) pivot targets).testBit target = true :=
  placement.prune_using free long _ (namedRowBits_subset board) inside present edge

theorem Placement.unsaturated_unknown {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (symmetric : Symmetric board) {pivot target : Nat}
    (inside : pivot < board.size) (named : target < board.size)
    (unknown : adjacent board pivot target = false)
    (edge : G.Adj (placement.name pivot) (placement.name target)) :
    saturatedAt board.size (matrixRow board) minimal target = false := by
  cases status : saturatedAt board.size (matrixRow board) minimal target with
  | false => rfl
  | true =>
    have reverse := saturation_covers world placement ⟨target, named⟩ status ⟨pivot, inside⟩ edge.symm
    have positive : adjacent board target pivot = true := (Nat.testBit_shiftRight _).symm.trans reverse
    have small := placement.small
    have forward := symmetric target pivot (by omega) (by omega) positive
    rw [unknown] at forward
    cases forward

theorem Placement.ordinary_neighbor_of_marked {board : Board}
    (placement : Placement G.Adj a b board) (apart : ¬ G.Adj a b)
    {pivot target : Nat} (marked : pivot < 2)
    (edge : G.Adj (placement.name pivot) (placement.name target)) : 2 ≤ target := by
  by_contra low
  have targetSmall : target = 0 ∨ target = 1 := by omega
  have pivotSmall : pivot = 0 ∨ pivot = 1 := by omega
  rcases pivotSmall with rfl | rfl <;> rcases targetSmall with rfl | rfl
  · exact edge.ne rfl
  · exact apart (by simpa only [placement.first, placement.second] using edge)
  · exact apart (by simpa only [placement.first, placement.second] using edge.symm)
  · exact edge.ne rfl

theorem Placement.pruned_bundles {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (symmetric : Symmetric board) (pivot : Nat) (inside : pivot < board.size)
    (ordinary : ∀ target, target < board.size → adjacent board pivot target = false →
      G.Adj (placement.name pivot) (placement.name target) → 2 ≤ target) (long : Bool := true) :
    ∃ pair ∈ bundles (RowClasses.groups board (prunedLabels minimal board pivot long))
        (21-board.size) (required pivot-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let labels := prunedLabels minimal board pivot long
  let groups := RowClasses.groups board labels
  have initial {target : Nat} (member : target ∈ groups.flatten) :
      target ∈ initialLabels minimal board pivot := by
    have selected := (RowClasses.groups_perm board labels).mem_iff.mp member
    exact (List.mem_filter.mp selected).1
  have partition : groups.flatten.Nodup := RowClasses.groups_nodup board labels
    (((List.nodup_range board.size).filter _).filter _)
  apply placement.batch_children_cover groups pivot (required pivot) partition inside
    (placement.required_degree world inside) world.cap symmetric
  · intro group member target selected
    have shape := mem_initialLabels.mp (initial (List.mem_flatten.mpr ⟨group, member, selected⟩))
    exact ⟨shape.1, shape.2.1⟩
  · exact RowClasses.groups_rows board labels
  · intro group member chosen
    exact (mem_initialLabels.mp (initial (List.mem_flatten.mpr ⟨group, member, chosen⟩))).2.2.1 rfl
  · intro target named unknown edge
    apply (RowClasses.groups_perm board labels).mem_iff.mpr
    have candidate : target ∈ initialLabels minimal board pivot := by
      apply mem_initialLabels.mpr
      refine ⟨named, ordinary target named unknown edge, ?_, unknown,
        placement.unsaturated_unknown world symmetric inside named unknown edge⟩
      intro same
      subst target
      exact edge.ne rfl
    apply List.mem_filter.mpr
    exact ⟨candidate, placement.prune_actual world.free inside (initialMask_member.mpr candidate) edge long⟩

end W402.GrowthProgram

namespace W402.GrowthProgram

def Bounded (board : Board) : Prop :=
  ∀ i j, i < 22 → j < 22 → adjacent board i j = true →
    i < board.size ∧ j < board.size

theorem Placement.bounded {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} (placement : Placement edge a b board) : Bounded board := by
  intro i j hi hj bit
  have real := placement.holds i j hi hj bit
  exact ⟨real.1, real.2.1⟩

theorem addEdge_bounded {board : Board} (bounded : Bounded board)
    {pivot target : Nat} (inside : pivot < board.size)
    (pivotBound : pivot < 22) (targetBound : target < 22) :
    Bounded (addEdge board pivot target) := by
  intro i j hi hj edge
  change i < max board.size (target + 1) ∧ j < max board.size (target + 1)
  rcases (adjacent_add board pivotBound targetBound hj).mp edge with
    old | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have prior := bounded i j hi hj old
    exact ⟨Nat.lt_of_lt_of_le prior.1 (Nat.le_max_left _ _),
      Nat.lt_of_lt_of_le prior.2 (Nat.le_max_left _ _)⟩
  · exact ⟨Nat.lt_of_lt_of_le inside (Nat.le_max_left _ _),
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩
  · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _),
      Nat.lt_of_lt_of_le inside (Nat.le_max_left _ _)⟩

def Placement.restrict {V : Type u} {edge : V → V → Prop} {a b : V}
    {before after : Board} (placement : Placement edge a b after)
    (bounded : Bounded before) (large : 2 ≤ before.size) (extension : Extends before after) :
    Placement edge a b before where
  name := placement.name
  injective := fun i j hi hj => placement.injective i j
    (Nat.lt_of_lt_of_le hi extension.1) (Nat.lt_of_lt_of_le hj extension.1)
  first := placement.first
  second := placement.second
  large := large
  small := Nat.le_trans extension.1 placement.small
  holds := by
    intro i j hi hj edge
    have limits := bounded i j hi hj edge
    have real := placement.holds i j hi hj (extension.2 i j hi hj edge)
    exact ⟨limits.1, limits.2, real.2.2⟩

end W402.GrowthProgram

namespace W402.GrowthProgram

open SimpleGraph NeighborBundles W402.EndpointCapacity W402.EndpointMasks

def pastRows (board : Board) (pivot : Nat) (past : List Nat) (u : Nat) : Nat :=
  let row := namedRowBits board u
  if u = pivot then row &&& unionMasks (past.map fun v => 2^v) else row

theorem pastRows_subset (board : Board) (pivot : Nat) (past : List Nat) (u v : Nat)
    (hit : (pastRows board pivot past u).testBit v = true) :
    v ∈ namedNeighbors board.size (matrixRow board) u := by
  apply namedRowBits_subset board u v
  by_cases first : u = pivot
  · have both : ((namedRowBits board u).testBit v &&
        (unionMasks (past.map fun n => 2^n)).testBit v) = true := by
      simpa only [pastRows, if_pos first, Nat.testBit_and] using hit
    exact (Bool.and_eq_true_iff.mp both).1
  · simpa only [pastRows, if_neg first] using hit

def guardNamed (long : Bool) : Board → Nat → List Nat → List Nat → Bool
  | _, _, _, [] => true
  | board, pivot, past, target :: rest =>
      (past.isEmpty || (pruneRowCycles long (pastRows board pivot past) pivot (2^target)).testBit target) &&
        guardNamed long (addEdge board pivot target) pivot (target :: past) rest

def guardedChildren (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool := true) : List Board :=
  let groups := RowClasses.groups board (prunedLabels minimal board pivot long)
  let choices := bundles groups (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => guardNamed long board pivot [] pair.1).map fun pair =>
    addFresh (addNamed board pivot pair.1) pivot pair.2

def marksReady (board : Board) : Bool :=
  decide (2 ≤ count (adjacent board 0) board.size ∧ 2 ≤ count (adjacent board 1) board.size)

theorem marksReady_all {board : Board} (ready : marksReady board = true) :
    ∀ mark, mark < 2 → 2 ≤ count (adjacent board mark) board.size := by
  have counts := of_decide_eq_true ready
  intro mark bound
  rcases (show mark = 0 ∨ mark = 1 by omega) with rfl | rfl
  · exact counts.1
  · exact counts.2

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem guardNamed_of_real (long : Bool) {minimal : Bool} (world : World G a b minimal)
    {board : Board} (bounded : Bounded board) (large : 2 ≤ board.size)
    (pivot : Nat) (inside : pivot < board.size) (old : List Nat)
    (oldInside : ∀ target ∈ old, target < board.size) (fresh : Nat)
    (room : board.size + fresh ≤ 21)
    (placement : Placement G.Adj a b (addFresh (addNamed board pivot old) pivot fresh))
    (past : List Nat) : guardNamed long board pivot past old = true := by
  induction old generalizing board past with
  | nil => rfl
  | cons target rest ih =>
    have targetInside := oldInside target List.mem_cons_self
    have pivotBound : pivot < 22 := by omega
    have targetBound : target < 22 := by omega
    have same : (addEdge board pivot target).size = board.size := by
      change max board.size (target + 1) = board.size
      omega
    have remainingInside : ∀ vertex ∈ rest, vertex < (addEdge board pivot target).size := by
      intro vertex member
      rw [same]
      exact oldInside vertex (List.mem_cons_of_mem target member)
    have remainingBounds : ∀ vertex ∈ rest, vertex < 22 := by
      intro vertex member
      have bound := oldInside vertex (List.mem_cons_of_mem target member)
      omega
    have namedSize := addNamed_size (addEdge board pivot target) pivot rest remainingInside
    have finalRoom : (addNamed (addEdge board pivot target) pivot rest).size + fresh ≤ 21 := by
      rw [namedSize, same]
      exact room
    have tailExtension : Extends (addEdge board pivot target)
        (addFresh (addNamed (addEdge board pivot target) pivot rest) pivot fresh) :=
      (addNamed_extends _ pivot rest pivotBound remainingBounds).trans
        (addFresh_extends _ pivot fresh pivotBound finalRoom)
    let before := placement.restrict bounded large
      ((addEdge_extends board pivotBound targetBound).trans tailExtension)
    have inserted : adjacent (addEdge board pivot target) pivot target = true :=
      (adjacent_add board pivotBound targetBound targetBound).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have edge := (placement.holds pivot target pivotBound targetBound
      (tailExtension.2 pivot target pivotBound targetBound inserted)).2.2
    have kept := before.prune_using world.free long (pastRows board pivot past)
      (pastRows_subset board pivot past) inside Nat.testBit_two_pow_self edge
    have tail : guardNamed long (addEdge board pivot target) pivot (target :: past) rest = true :=
      ih (board := addEdge board pivot target) (past := target :: past)
        (addEdge_bounded bounded inside pivotBound targetBound)
        (by rw [same]; exact large) (by rw [same]; exact inside) remainingInside
        (by rw [same]; exact room) placement
    exact Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (Or.inr kept), tail⟩

theorem Placement.guarded_children {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (apart : ¬ G.Adj a b) (symmetric : Symmetric board)
    (pivot : Nat) (inside : pivot < board.size)
    (ready : pivot < 2 ∨ marksReady board = true) (long : Bool := true) :
    ∃ child ∈ guardedChildren minimal board pivot long, Nonempty (Placement G.Adj a b child) := by
  have ordinary (target : Nat) (named : target < board.size)
      (unknown : adjacent board pivot target = false)
      (edge : G.Adj (placement.name pivot) (placement.name target)) : 2 ≤ target := by
    rcases ready with marked | full
    · exact placement.ordinary_neighbor_of_marked apart marked edge
    · exact placement.unknown_ordinary world symmetric (marksReady_all full) inside named unknown edge
  obtain ⟨pair, member, actual⟩ := placement.pruned_bundles world symmetric pivot inside ordinary long
  obtain ⟨childPlacement⟩ := actual
  obtain ⟨capacity, labels⟩ := bundles_members
    (RowClasses.groups board (prunedLabels minimal board pivot long)) (21-board.size)
    (required pivot-count (adjacent board pivot) board.size) pair.1 pair.2 member
  have oldInside : ∀ target ∈ pair.1, target < board.size := by
    intro target selected
    have grouped := labels target selected
    have pruned := (RowClasses.groups_perm board (prunedLabels minimal board pivot long)).mem_iff.mp grouped
    exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1
  have small := placement.small
  have checked := guardNamed_of_real long world placement.bounded placement.large
    pivot inside pair.1 oldInside pair.2 (by omega) childPlacement []
  refine ⟨_, ?_, ⟨childPlacement⟩⟩
  apply List.mem_map.mpr
  exact ⟨pair, List.mem_filter.mpr ⟨member, checked⟩, rfl⟩

theorem guardedChildren_preserve {long : Bool} {board : Board} {minimal : Bool} {pivot : Nat}
    (symmetric : Symmetric board) (small : board.size ≤ 21) (inside : pivot < board.size)
    {child : Board} (member : child ∈ guardedChildren minimal board pivot long) :
    child.size ≤ 21 ∧ Symmetric child ∧ Extends board child := by
  obtain ⟨pair, filtered, rfl⟩ := List.mem_map.mp member
  have chosen := (List.mem_filter.mp filtered).1
  apply bundles_preserve board (RowClasses.groups board (prunedLabels minimal board pivot long))
    pivot (required pivot-count (adjacent board pivot) board.size) symmetric small inside _ pair chosen
  intro target grouped
  have pruned := (RowClasses.groups_perm board (prunedLabels minimal board pivot long)).mem_iff.mp grouped
  exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1

end W402.GrowthProgram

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

def forest (walk : α → State α → Option (State α)) : List α → State α → Option (State α)
  | [], s => some s
  | head :: rest, s => match walk head s with
    | some next => forest walk rest next
    | none => none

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

end W402.MemoProof

namespace W402.GrowthProgram

end W402.GrowthProgram

namespace W402.MemoProof

private theorem seal_safe_on (p : Program α witness) (real : α → Prop)
    (start : Nat) (x : α) (s : State α) (closed : ¬ real x)
    (safe : Cache.Safe real s.cache) : Cache.Safe real (p.seal start x s).cache := by
  cases keep : p.retain start with
  | false => simpa only [Program.seal,keep,Bool.false_eq_true,if_false] using safe
  | true => simpa only [Program.seal,keep,if_true] using Cache.put_safe real p.depth start x s.cache closed safe

private theorem forest_sound_on (real invariant : α → Prop)
    (walk : α → State α → Option (State α))
    (one : ∀ x s t, invariant x → Cache.Safe real s.cache → walk x s = some t →
      Cache.Safe real t.cache ∧ ¬ real x) (xs : List α) (s t : State α)
    (valid : ∀ x ∈ xs, invariant x) (safe : Cache.Safe real s.cache)
    (result : forest walk xs s = some t) :
    Cache.Safe real t.cache ∧ ∀ x ∈ xs, ¬ real x := by
  induction xs generalizing s with
  | nil =>
    have equal : s = t := Option.some.inj result
    exact ⟨equal ▸ safe,fun _ absent => (List.not_mem_nil absent).elim⟩
  | cons x xs ih =>
    cases hx : walk x s with
    | none => simp [forest,hx] at result
    | some next =>
      have head := one x s next (valid x List.mem_cons_self) safe hx
      have tail := ih next (fun y member => valid y (List.mem_cons_of_mem _ member))
        head.1 (by simpa only [forest,hx] using result)
      refine ⟨tail.1,?_⟩
      intro y member
      rcases List.mem_cons.mp member with rfl | other
      · exact head.2
      · exact tail.2 y other

theorem Program.visit_sound_on (p : Program α witness) (real invariant : α → Prop)
    (preserved : ∀ x i b ys after, invariant x →
      p.decode x i b = some (.split ys,after) → ∀ y ∈ ys, invariant y)
    (children_cover : ∀ x i b ys after, invariant x →
      p.decode x i b = some (.split ys,after) → real x → ∃ y ∈ ys, real y)
    (copy_sound : ∀ old x image, p.embeds old x image = true → real x → real old)
    (fuel : Nat) (x : α) (s t : State α) (valid : invariant x)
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
          have childrenValid := preserved x s.position s.offset ys after valid h
          have cert := forest_sound_on real invariant (p.visit n) ih ys advanced done
            childrenValid safe out
          have closed : ¬ real x := by
            intro live
            obtain ⟨y,member,existsY⟩ := children_cover x s.position s.offset ys after valid h live
            exact cert.2 y member existsY
          rw [out] at ok
          have equal : p.seal s.position x done = t := Option.some.inj ok
          exact ⟨equal ▸ seal_safe_on p real s.position x done closed cert.1,closed⟩
      | reuse source image =>
        cases old : Cache.get p.depth source s.cache with
        | none => simp [Program.visit,h,old] at ok
        | some previous =>
          cases accepted : p.embeds previous x image with
          | false => simp [Program.visit,h,old,accepted] at ok
          | true =>
            have closed : ¬ real x := fun live =>
              Cache.get_safe real p.depth source s.cache previous safe old
                (copy_sound previous x image accepted live)
            have equal : p.seal s.position x advanced = t := Option.some.inj (by
              simpa only [Program.visit,h,old,accepted,if_true] using ok)
            exact ⟨equal ▸ seal_safe_on p real s.position x advanced closed safe,closed⟩

end W402.MemoProof

namespace W402.MemoProof

def Program.check (program : Program α witness) (fuel : Nat) (root : α)
    (nodes finalOffset : Nat) : Bool :=
  match program.visit fuel root ⟨0, 0, .empty⟩ with
  | none => false
  | some result => decide (result.position = nodes ∧ result.offset = finalOffset)

theorem Program.check_sound_on (program : Program α witness) (real invariant : α → Prop)
    (preserved : ∀ x i offset children after, invariant x →
      program.decode x i offset = some (.split children, after) →
      ∀ child ∈ children, invariant child)
    (covered : ∀ x i offset children after, invariant x →
      program.decode x i offset = some (.split children, after) →
      real x → ∃ child ∈ children, real child)
    (copied : ∀ old next image, program.embeds old next image = true → real next → real old)
    (fuel : Nat) (root : α) (nodes finalOffset : Nat) (valid : invariant root)
    (checked : program.check fuel root nodes finalOffset = true) : ¬ real root := by
  cases result : program.visit fuel root ⟨0, 0, .empty⟩ with
  | none => simp only [Program.check, result, Bool.false_eq_true] at checked
  | some final =>
    exact (program.visit_sound_on real invariant preserved covered copied
      fuel root ⟨0, 0, .empty⟩ final valid trivial result).2

end W402.MemoProof

namespace W402.PackedMemo

def byte (word : Nat → Nat) (position : Nat) : Nat :=
  (word (position / 1024) >>> (8 * (position % 1024))) &&& 255

def varint (word : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, position =>
      let digit := byte word position
      if digit < 128 then some (digit, position + 1)
      else (varint word fuel (position + 1)).map fun next =>
        (digit % 128 + 128 * next.1, next.2)

def factorial : Nat → Nat
  | 0 => 1
  | count + 1 => (count + 1) * factorial count

def unrank : Nat → List Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _, _, packed => some packed
  | fuel + 1, available, rank, scale, shift, packed =>
      let divisor := scale / (fuel + 1)
      let chosen := rank / divisor
      match available[chosen]? with
      | none => none
      | some vertex =>
          unrank fuel (available.eraseIdx chosen) (rank % divisor) divisor
            (shift + 5) (packed + (vertex <<< shift))

def permutation (size rank : Nat) : Option Nat :=
  let count := size - 2
  unrank count ((List.range count).map (fun vertex => vertex + 2))
    rank (factorial count) 10 32

def image (packed vertex : Nat) : Nat :=
  (packed >>> (5 * vertex)) &&& 31

end W402.PackedMemo

namespace W402.ConcreteMemo
open SimpleGraph W402.GrowthProgram W402.MemoProof W402.PackedMemo
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

def Stable (board : Board) : Prop :=
  board.size ≤ 21 ∧ Symmetric board

def highPair (board : Board) : Bool :=
  let high := (List.range board.size).filter fun vertex =>
    decide (4 ≤ count (adjacent board vertex) board.size)
  high.any fun first => high.any fun second => adjacent board first second

theorem highPair_impossible (world : World G a b true) {board : Board}
    (closed : highPair board = true) : ¬ Nonempty (Placement G.Adj a b board) := by
  let high := (List.range board.size).filter fun vertex =>
    decide (4 ≤ count (adjacent board vertex) board.size)
  change high.any (fun first => high.any fun second => adjacent board first second) = true at closed
  obtain ⟨first, firstMember, rest⟩ := List.any_eq_true.mp closed
  obtain ⟨second, secondMember, edge⟩ := List.any_eq_true.mp rest
  obtain ⟨firstRange, firstHigh⟩ := List.mem_filter.mp firstMember
  obtain ⟨secondRange, secondHigh⟩ := List.mem_filter.mp secondMember
  intro actual
  exact (world_rules world).high board first second actual rfl
    (List.mem_range.mp firstRange) (List.mem_range.mp secondRange) edge
    (of_decide_eq_true firstHigh) (of_decide_eq_true secondHigh)

end W402.ConcreteMemo

namespace W402.GrowthProgram

def copyShape (small large : Board) (image : Nat → Nat) : Bool :=
  decide (2 ≤ small.size ∧ small.size ≤ large.size ∧
    (∀ i : Fin 22, i.val < small.size → image i.val < large.size) ∧
    (∀ i j : Fin 22, i.val < small.size → j.val < small.size →
      image i.val = image j.val → i.val = j.val) ∧
    (∀ i j : Fin 22, adjacent small i.val j.val = true →
      i.val < small.size ∧ j.val < small.size ∧ adjacent large (image i.val) (image j.val) = true))

def validEither (small large : Board) (image : Nat → Nat) : Bool :=
  copyShape small large image &&
    decide ((image 0 = 0 ∧ image 1 = 1) ∨ (image 0 = 1 ∧ image 1 = 0))

end W402.GrowthProgram

namespace W402.GrowthProgram
open W402.EndpointMasks W402.RowClasses

def allSetBits (accept : Nat → Bool) : Nat → Nat → Bool
  | 0, row => row == 0
  | fuel + 1, row =>
    if row = 0 then true else
      let vertex := row.log2
      accept vertex && allSetBits accept fuel (eraseTarget row vertex)

theorem allSetBits_sound (accept : Nat → Bool) (fuel row vertex : Nat)
    (checked : allSetBits accept fuel row = true) (present : row.testBit vertex = true) :
    accept vertex = true := by
  induction fuel generalizing row with
  | zero =>
    have empty : row = 0 := by simpa [allSetBits] using checked
    simp [empty] at present
  | succ fuel ih =>
    by_cases empty : row = 0
    · simp [empty] at present
    · have scanned : (accept row.log2 && allSetBits accept fuel (eraseTarget row row.log2)) = true := by
        simpa only [allSetBits, if_neg empty] using checked
      have both := Bool.and_eq_true_iff.mp scanned
      by_cases top : vertex = row.log2
      · simpa only [top] using both.1
      · apply ih _ both.2
        simp only [eraseTarget_bit, present, decide_eq_true top, Bool.and_true]

def sparseEdges (small large : Board) (image : Nat → Nat) : Bool :=
  (List.range 22).all fun i =>
    allSetBits (fun j => decide (i < small.size ∧ j < small.size) &&
      adjacent large (image i) (image j)) 22 (rowKey small i)

theorem sparseEdges_sound (small large : Board) (image : Nat → Nat)
    (checked : sparseEdges small large image = true) (i j : Fin 22)
    (present : adjacent small i.val j.val = true) :
    i.val < small.size ∧ j.val < small.size ∧ adjacent large (image i.val) (image j.val) = true := by
  have inspected := (List.all_eq_true.mp checked) i.val (List.mem_range.mpr i.isLt)
  have bit : (rowKey small i.val).testBit j.val = true := (rowKey_bit small i.val j.val j.isLt).trans present
  have selected := allSetBits_sound _ _ _ j.val inspected bit
  have pair := Bool.and_eq_true_iff.mp selected
  exact ⟨(of_decide_eq_true pair.1).1, (of_decide_eq_true pair.1).2, pair.2⟩

end W402.GrowthProgram

namespace W402.GrowthProgram

def imageBits (image : Nat → Nat) (limit : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 =>
    match imageBits image limit n with
    | none => none
    | some prior =>
      if image n < limit ∧ prior.testBit (image n) = false then
        some (prior ||| 2^(image n))
      else none

theorem imageBits_sound (image : Nat → Nat) (limit n mask : Nat)
    (checked : imageBits image limit n = some mask) :
    (∀ i < n, image i < limit ∧ mask.testBit (image i) = true) ∧
    (∀ i < n, ∀ j < n, image i = image j → i = j) := by
  induction n generalizing mask with
  | zero =>
    constructor
    · intro i impossible
      omega
    · intro i impossible
      omega
  | succ n ih =>
    cases old : imageBits image limit n with
    | none => simp only [imageBits, old, reduceCtorEq] at checked
    | some prior =>
      by_cases fresh : image n < limit ∧ prior.testBit (image n) = false
      · have joined : prior ||| 2^(image n) = mask := by
          simpa only [imageBits, old, if_pos fresh, Option.some.injEq] using checked
        obtain ⟨seen, injective⟩ := ih prior old
        constructor
        · intro i inside
          rw [← joined, Nat.testBit_or]
          by_cases last : i = n
          · subst i
            exact ⟨fresh.1, by rw [Nat.testBit_two_pow_self, Bool.or_true]⟩
          · obtain ⟨bound, present⟩ := seen i (by omega)
            exact ⟨bound, by rw [present, Bool.true_or]⟩
        · intro i insideI j insideJ same
          by_cases lastI : i = n
          · by_cases lastJ : j = n
            · exact lastI.trans lastJ.symm
            · have present := (seen j (by omega)).2
              rw [← same, lastI, fresh.2] at present
              contradiction
          · by_cases lastJ : j = n
            · have present := (seen i (by omega)).2
              rw [same, lastJ, fresh.2] at present
              contradiction
            · exact injective i (by omega) j (by omega) same
      · simp only [imageBits, old, if_neg fresh, reduceCtorEq] at checked

def sparseEither (small large : Board) (image : Nat → Nat) : Bool :=
  decide (2 ≤ small.size ∧ small.size ≤ large.size) &&
    (imageBits image large.size small.size).isSome &&
    sparseEdges small large image &&
    decide ((image 0 = 0 ∧ image 1 = 1) ∨ (image 0 = 1 ∧ image 1 = 0))

theorem sparseEither_sound (small large : Board) (image : Nat → Nat)
    (checked : sparseEither small large image = true) : validEither small large image = true := by
  obtain ⟨prior, marks⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨tested, edgeCheck⟩ := Bool.and_eq_true_iff.mp prior
  obtain ⟨sizes, names⟩ := Bool.and_eq_true_iff.mp tested
  have bounds := of_decide_eq_true sizes
  cases imageCheck : imageBits image large.size small.size with
  | none => simp [imageCheck] at names
  | some mask =>
    obtain ⟨inside, injective⟩ := imageBits_sound image large.size small.size mask imageCheck
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, marks⟩
    apply decide_eq_true
    exact ⟨bounds.1, bounds.2, fun i hi => (inside i.val hi).1,
      fun i j hi hj same => injective i.val hi j.val hj same,
      sparseEdges_sound small large image edgeCheck⟩

end W402.GrowthProgram

namespace W402.OrientedMemo
open SimpleGraph W402.GrowthProgram W402.MemoProof W402.PackedMemo
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem exchange_world (world : World G a b true) : World G b a true := {
  cap := world.cap
  floor := world.floor
  ordinary := fun v hb ha => world.ordinary v ha hb
  atA := world.atB
  atB := world.atA
  near := fun v e => world.near v e.symm
  independent := world.independent
  free := world.free
}

end W402.OrientedMemo

namespace W402.ConcreteMemo
open W402.GrowthProgram

def initialBoard : Board := ⟨2, 0⟩

end W402.ConcreteMemo


namespace W402.BlockMemo
open W402.GrowthProgram W402.MemoProof
open W402.ConcreteMemo (Stable highPair)

inductive Advice where
  | expand (pivot : Nat) (long : Bool)
  | high
  | identical (prior : Nat)
  | exterior (prior : Nat) (image : Nat → Nat)
  | localCopy (source : Nat) (image : Nat → Nat)

def action (root : Nat → Board) (index : Nat) (board : Board) :
    Advice → Option (Action Board (Nat → Nat))
  | .expand pivot long =>
    if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
      some (.split (guardedChildren true board pivot long))
    else none
  | .high => if highPair board then some (.split []) else none
  | .identical prior =>
    if prior < index ∧ board.size = (root prior).size ∧ board.bits = (root prior).bits then
      some (.split [])
    else none
  | .exterior prior image =>
    if prior < index ∧ sparseEither (root prior) board image = true then some (.split []) else none
  | .localCopy source image => some (.reuse source image)

abbrev Reader := Nat → Nat → Nat → Nat → Option (Advice × Nat)

def program (root : Nat → Board) (read : Reader) (retain : Nat → Nat → Bool) (index : Nat) :
    Program Board (Nat → Nat) where
  depth := 12
  retain := retain index
  decode board position offset := do
    let (instruction, after) ← read index position offset board.size
    let step ← action root index board instruction
    return (step, after)
  embeds := sparseEither

private theorem instruction_of_split (root : Nat → Board) (read : Reader) (retain : Nat → Nat → Bool)
    (index : Nat) (board : Board) (position offset : Nat) (children : List Board) (next : Nat)
    (checked : (program root read retain index).decode board position offset = some (.split children, next)) :
    ∃ instruction, action root index board instruction = some (.split children) := by
  cases input : read index position offset board.size with
  | none => simp [program, input] at checked
  | some pair =>
    obtain ⟨instruction, after⟩ := pair
    cases found : action root index board instruction with
    | none => simp [program, input, found] at checked
    | some step =>
      have eq : (step, after) = (.split children, next) := Option.some.inj (by
        simpa [program, input, found] using checked)
      exact ⟨instruction, found.trans (congrArg some (congrArg Prod.fst eq))⟩

private theorem board_eq {x y : Board} (size : x.size = y.size) (bits : x.bits = y.bits) : x = y := by
  cases x
  cases y
  cases size
  cases bits
  rfl

private theorem impossible_empty (real : Board → Prop) (board : Board) (closed : ¬ real board) :
    (∀ child ∈ ([] : List Board), Stable child) ∧
    (real board → ∃ child ∈ ([] : List Board), real child) :=
  ⟨fun _ member => (List.not_mem_nil member).elim, fun live => (closed live).elim⟩

private theorem action_sound (real : Board → Prop) (root : Nat → Board) (index : Nat)
    (earlier : ∀ j < index, ¬ real (root j))
    (covered : ∀ board pivot long, Stable board → pivot < board.size →
      (pivot < 2 ∨ marksReady board = true) → real board →
      ∃ child ∈ guardedChildren true board pivot long, real child)
    (highClosed : ∀ board, highPair board = true → ¬ real board)
    (copied : ∀ small large image, sparseEither small large image = true → real large → real small)
    (board : Board) (stable : Stable board) (children : List Board) (instruction : Advice)
    (checked : action root index board instruction = some (.split children)) :
    (∀ child ∈ children, Stable child) ∧ (real board → ∃ child ∈ children, real child) := by
  cases instruction with
  | expand pivot long =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      refine ⟨?_, covered board pivot long stable ok.1 ok.2⟩
      intro child member
      have h := guardedChildren_preserve stable.2 stable.1 ok.1 member
      exact ⟨h.1, h.2.1⟩
    next => cases checked
  | high =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      exact impossible_empty real board (highClosed board ok)
    next => cases checked
  | identical prior =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      have same := board_eq ok.2.1 ok.2.2
      exact impossible_empty real board (fun live => earlier prior ok.1 (same ▸ live))
    next => cases checked
  | exterior prior image =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      exact impossible_empty real board (fun live => earlier prior ok.1 (copied _ _ _ ok.2 live))
    next => cases checked
  | localCopy source image => cases checked

theorem verified_units (real : Board → Prop) (root : Nat → Board) (read : Reader) (retain : Nat → Nat → Bool)
    (count : Nat) (nodes length : Nat → Nat) (fuel : Nat)
    (stable : ∀ i < count, Stable (root i))
    (covered : ∀ board pivot long, Stable board → pivot < board.size →
      (pivot < 2 ∨ marksReady board = true) → real board →
      ∃ child ∈ guardedChildren true board pivot long, real child)
    (highClosed : ∀ board, highPair board = true → ¬ real board)
    (copied : ∀ small large image, sparseEither small large image = true → real large → real small)
    (checked : ∀ i < count, (program root read retain i).check fuel (root i) (nodes i) (length i) = true) :
    ∀ i < count, ¬ real (root i) := by
  intro index
  induction index using Nat.strong_induction_on with
  | h index ih =>
    intro within
    have earlier (j : Nat) (lt : j < index) : ¬ real (root j) := ih j lt (Nat.lt_trans lt within)
    have splitSound (board : Board) (position offset : Nat) (children : List Board) (next : Nat)
        (valid : Stable board)
        (accepted : (program root read retain index).decode board position offset = some (.split children, next)) :
        (∀ child ∈ children, Stable child) ∧ (real board → ∃ child ∈ children, real child) := by
      obtain ⟨instruction, step⟩ := instruction_of_split root read retain index board position offset children next accepted
      exact action_sound real root index earlier covered highClosed copied board valid children instruction step
    exact (program root read retain index).check_sound_on real Stable
      (fun b p o cs n valid cert => (splitSound b p o cs n valid cert).1)
      (fun b p o cs n valid cert => (splitSound b p o cs n valid cert).2)
      copied fuel (root index) (nodes index) (length index) (stable index within) (checked index within)

end W402.BlockMemo


namespace W402.BlockData
open W402.GrowthProgram W402.PackedMemo W402.BlockMemo W402.ConcreteMemo

structure Bytes where
  instructions : Nat → Nat
  header : Nat → Nat
  shapes : Nat → Nat
  kept : Nat → Nat

def field (words : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => field words start n + (byte words (start+n) <<< (8*n))

def headerAt (data : Bytes) (unit : Nat) := field data.header (6*unit) 6
def start (data : Bytes) (unit : Nat) := (headerAt data unit) &&& 131071
def shape (data : Bytes) (unit : Nat) := ((headerAt data unit) >>> 17) &&& 16383
def cursor (data : Bytes) (unit : Nat) := (headerAt data unit) >>> 31
def nodes (data : Bytes) (unit : Nat) := cursor data (unit+1) - cursor data unit
def length (data : Bytes) (unit : Nat) := start data (unit+1) - start data unit

def addBits (words : Nat → Nat) (start : Nat) : Nat → Nat → Nat
  | 0, bits => bits
  | n+1, bits =>
    let a := byte words (start+2*n)
    let b := byte words (start+2*n+1)
    addBits words start n (bits ||| (1 <<< (22*a+b)) ||| (1 <<< (22*b+a)))

def shapeBits (data : Bytes) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, i =>
    let pos := shape data i
    match varint data.shapes 10 (pos+1) with
    | none => 0
    | some (delta, after) =>
      let old := if delta = 0 then 0 else shapeBits data fuel (i+delta)
      addBits data.shapes (after+1) (byte data.shapes after) old

def root (data : Bytes) (i : Nat) : Board :=
  ⟨byte data.shapes (shape data i), shapeBits data 11 i⟩

def retained (data : Bytes) (unit i : Nat) : Bool :=
  let j := cursor data unit + i
  (byte data.kept (j/8)).testBit (j%8)

def read (data : Bytes) (unit position offset size : Nat) : Option (Advice × Nat) := do
  let base := start data unit
  let atByte := base + offset
  let tag := byte data.instructions atByte
  if tag = 22 then return (.high, offset+1)
  if tag = 23 then
    let (delta, after) ← varint data.instructions 10 (atByte+1)
    return (.identical (unit-delta), after-base)
  if tag = 24 ∨ tag = 25 then
    let (delta, after) ← varint data.instructions 10 (atByte+1)
    let (rank, done) ← varint data.instructions 10 after
    let packed ← permutation size (rank/2)
    let mapped := image (if rank%2=1 then packed-31 else packed)
    if tag = 24 then return (.localCopy (position-delta) mapped, done-base)
    else return (.exterior (unit-delta) mapped, done-base)
  return (.expand (tag%32) (decide (32≤tag)), offset+1)

def stableTest (board : Board) : Bool :=
  decide (board.size ≤ 21 ∧ ∀ i j : Fin 22,
    adjacent board i.val j.val = true → adjacent board j.val i.val = true)

theorem stable_of_test {board : Board} (checked : stableTest board = true) : Stable board := by
  have cert : board.size ≤ 21 ∧ ∀ i j : Fin 22, adjacent board i.val j.val = true →
      adjacent board j.val i.val = true := of_decide_eq_true checked
  exact ⟨cert.1, fun i j hi hj edge => cert.2 ⟨i, hi⟩ ⟨j, hj⟩ edge⟩

def test (data : Bytes) (i : Nat) : Bool :=
  stableTest (root data i) &&
    (program (root data) (read data) (retained data) i).check
      16 (root data i) (nodes data i) (length data i)

def scan (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, count+1 => f start && scan f (start+1) count

def Covered (f : Nat → Bool) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → f i = true

theorem scan_sound (f : Nat → Bool) (start count : Nat) (ok : scan f start count = true) :
    Covered f start (start+count) := by
  induction count generalizing start with
  | zero =>
    intro i lower upper
    omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp ok
    intro i lower upper
    by_cases same : i = start
    · simpa only [same] using both.1
    · exact ih (start+1) both.2 i (by omega) (by omega)

theorem join {f : Nat → Bool} {start middle stop : Nat}
    (left : Covered f start middle) (right : Covered f middle stop) : Covered f start stop := by
  intro i lower upper
  by_cases side : i < middle
  · exact left i lower side
  · exact right i (by omega) upper

end W402.BlockData


namespace W402.BlockData
open SimpleGraph W402.GrowthProgram W402.BlockMemo W402.ConcreteMemo

theorem bounded_root {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) (data : Bytes) (count : Nat)
    (all : Covered (test data) 0 count) (index : Fin count) :
    ¬ Nonempty (Placement G.Adj a b (root data index.val)) := by
  let real (board : Board) := Nonempty (Placement G.Adj a b board) ∨ Nonempty (Placement G.Adj b a board)
  have allTests (i : Nat) (inside : i < count) := Bool.and_eq_true_iff.mp (all i (Nat.zero_le _) inside)
  have covered (board : Board) (pivot : Nat) (long : Bool) (stable : Stable board)
      (inside : pivot < board.size) (ready : pivot < 2 ∨ marksReady board = true)
      (live : real board) : ∃ child ∈ guardedChildren true board pivot long, real child := by
    rcases live with ⟨placed⟩ | ⟨placed⟩
    · obtain ⟨child, member, next⟩ := placed.guarded_children world apart stable.2 pivot inside ready long
      exact ⟨child, member, Or.inl next⟩
    · obtain ⟨child, member, next⟩ := placed.guarded_children (W402.OrientedMemo.exchange_world world)
        (fun edge => apart edge.symm) stable.2 pivot inside ready long
      exact ⟨child, member, Or.inr next⟩
  have highClosed (board : Board) (high : highPair board = true) : ¬ real board := by
    rintro (first | second)
    · exact highPair_impossible world high first
    · exact highPair_impossible (W402.OrientedMemo.exchange_world world) high second
  have copied (old next : Board) (image : Nat → Nat) (ok : sparseEither old next image = true)
      (actual : real next) : real old := by
    have original := sparseEither_sound old next image ok
    rcases actual with ⟨placement⟩ | ⟨placement⟩
    · exact placement.eitherCopy image original
    · exact (placement.eitherCopy image original).symm
  have closed := verified_units real (root data) (read data) (retained data) count
    (nodes data) (length data) 16 (fun i hi => stable_of_test (allTests i hi).1)
    covered highClosed copied (fun i hi => (allTests i hi).2) index.val index.isLt
  exact fun placed => closed (Or.inl placed)

end W402.BlockData


namespace W402.BlockNumbers
open W402.BlockData

noncomputable def instructions (i : Nat) : Nat :=
  if i < 125 then
    if i < 62 then
      if i < 31 then
        if i < 15 then
          if i < 7 then
            if i < 3 then
              if i < 1 then
                0x1433120700091802170d2727333231130d12330d270d2d130b0317270b330d29071314270900041900041933110a0d312712068a0e192b2b12132b330b11040f19341312000f1914341311011702170704170617071711312833072b2d14131101a01218000b191310081734070728143114300917072a08141410140a1713120005191430282d11313001170006191400071913282b0d4c8ef89de6e00819270d0b2733340d0117270d0b2b07100d0d13130d140d0b0a0927282d2d30282d1414070117102d142b070914130d068e02193033280931312b292734070b46ebd3d5cf9aeeed01191311071334132813100002192814132b3428130714140b0707071413162d0b272d0b0a2714270b0b340b090117090808072927273114342d330d130a0a140b07330b332b0a0a341027313334340a0d10130b0a31143407141114100713101414141413140d273113100d101412140811293330332b2913140d4c8ef89d9880161800121802900118333434310c980118330d342b029002183332340a31340d2d140c2d2a2b14094c8ef89d988009182b0a0d0d0c142b14090914084c8ef89d98800f181408140931140b140a09090914140d09c1f2c7e2b480081803c8e7f08007180909c1eefefac48001180909c1eefefac480051831340d0c090c0b0909c1eefefac480011809084c8ef89d98803b18342b340a34140d02900a18342b340a31303414340d2b0c1409006b180c090c9801182929140d02900218340d0c140a340d1414090290051813121214090290051801172b0c14120916160d140809c1eefefac4800318002e182a2d33301409c1eefefac48006180c980218330c2c31140c9803183330140909c1eefefac4800a180c2b0a0c0c9802182c090c09140c9804181209c1eefefac480011814090c98071802170909c1eefefac48003182929131209c1eefefac48008182d0a092b2a090d0c140809c1eefefac4800c180d02900218140d0d1402900218140d1428140d0c9801180d0b4c8ef89d9a901b184c8ef89d98801a1809c1eefefac4803e18029018181014310b0d12141209280a0d28090b0d120b0a0d091214130b1416162c0a2b0c980118090c980118120c980118130c9803180c98011812122b140a0c9807183032290a0a0a0b0c9803181212140c98031809130c0d4c8ef89d9880021809c1eefefad0980b18130c98021813280c980918134c8ef89d9880031809c1eefefac480051809c1eefefad0980318132828131413110c98281809c1eefefac4800118281309c1eefefac4800118330909c1eefefac4800518140c2b0c1309c1eefefac48002183134292809c1eefefac4800118341309c1eefefac48006183028280928141309c1eefefac4800318280c1309c1eefefac480011830090828131412070b0d0914
              else
                if i < 2 then
                  0x832130b273208081709170b13100a170b17120c17080808142b12341214130d131211311213070b32130d310d17112b33270b0d0e17100f170c32080d0d143227320809271310320d070b132932130d068a1218340b130d2b11290b0d0d0d29280d0b0d131207163133332712130d01170d0d340d3413340b132d3413302d270b102b120928133308333032282d3214130727110831131010082727301414130b28321133330b0b0b282b1332141311272b0001192712121209c1eefefac59c02191311101407000319312d2d09c1eefefac4842018141431132d2d0d31140b0b0d0b102b31311333140b000319332b27140d102b27282b14102d2b130117102d2d0b132d140003190003192b3031072d312d2d2d130b1627290d1412143413011701a03a190030192b0d13002c190d0d0b1105170d1407124c8ef89de6e0381906170b071707070d090b081707321029130d0927333331120b09170d160a170b170c170d172b2b13070a0e170f171209113131090727120a2727110911311310271334090b1017092a09140b1129070b0d0b1609111727091208121713174c8ef89d988005180d320d3213320d0b13001f182912112b1109271133291108002a19290732320b0d11330713123212272b141311003e18163d184c3c1827341310071409068e3a19191709140d4c8ef89de6e02c19140b002c19292929292727281028072b11071416270b343309280b14002c192827340d33340b1033100b14002c19002c1911332b1014120a1a17132b2a2809122ca6803018120b3428300914043a191b171312121412003a19121413071c17071d17091e17081f170733002c193333333220173029293429330821170b001e18221714130a231709122a122a33120c2519291211068e3a19091412161414122b270834293227140a291027120908121432320a0b0a14141212141424171412130d25172c1738170c0117340d0714281314132914113410031734131413120117110d112b16300914293230131430320909142b13140d132d0912300b1811110c031811270909071111091110271334092709091214331632340d000119000119342727341432134c8ef89de6e0261909120b342d330734341309011729141308021703170d04170b330018190d290018192733323300171933290017192733320002192727320001191301172728273227281413290732312734083031131214142b332b273434132712141332332931293234272729292728273227273227313213272727321214111311121311101401170217061703f8f1b3b7dd9c9b131903f8f1b3b7dd9c9b131923f81319292a32343427092b331412133214320d03f8f1b3b7dd9ca7131946ebd3d5cf9accfd13191313141110068a12190b1307132a1413112b093201170b292b
                else
                  0x3332130001190001190589c3e4b4e02d190734334c8ef89de6e02d192d330b00141829293100101829130d29272929322929073127340117130b3232090b1209342d2d1309120731074c8ef89d9880021833310711090589c3e4a9c014183232272727272c092727272927272707271609114c8ef89d98800218330916dfc68993d7b8cc0218093101a1e0c1e3c8c49a0f1816dfc68993d7b8cc021912094c8ef89d988004184c8ef89d9880051809c1eefefac480081811092932292909323109c1eefefac48001183109011709c1eefefac480011832130710011709312b2d33313010311011313131302b2d334c8ef89d988001190117300709c1eefefac4800118320900591909c1eefefac48001182909c1eefefac48001182909c1eefefac480031809290709c1eefefac48002182734100909c1eefefac480031809c1eefefac4800418072907291204174c8ef89d988008184c8ef89d9880591909c1eefefac48027181229122a090700591931312729271111300b18300f18111131113107112731270a313111323004181111122d31311009c1eefefac4800118091209c1eefefac480011832070059191332140c142c011732021732140d143427342c341234143130340d31303434292d144c8ef89d988002180a271409142914074c8ef89d98800318293427292734144c8ef89d98800218292709c1eefefac48001182927144c8ef89d9880031809c1eefefac48005180a0d4c8ef89d9880061809c1eefefac4800818342b2b27292c272b10311201170057182eb2c7e48003190589c3e4a9c00a190c0217031713333207333312090589c3e4a9c022184c8ef89d988238180d08123307342d1309270927131229121308133032073330120927294c8ef89d98801b1809292712080589c3e4a9c015180d271209c1eefefac4861f180d34293429343434292729282d3128271213121408142928271327131214140d0b041705170589c3e4a9c00e190c061708170a2eb2c7e48003190589c3e4a9c008190c2eb2c7e48003192eb2c7e48001192eb2c7e48004190589c3e4a9c009190c342c2c2d1209132d2d0c12083333320d2c342d0d1207133032073330120927290015180929271208342934293334342927272828343133120d32333311082eb2c7e48003190c0d12100d09c1eefefac48811190c081334341334132714080589c3e4a9c00f194c8ef89d988010191314142d13120b2d333408292712292727132713120b311210130907120d019e021913131211132d0b1332110727132d330b32140b110014190701172b0c12112b2d093206880219292d272b342b3213340b1213132d121110330117021703173313080d13130d332705173232130d0d13321332130b061732322b09090913080717120b2b130731333130293213
            else
              if i < 5 then
                if i < 4 then
                  0xf8a5a4bfc084912d1912111de38bc19e8aad421903f8f1b3b7dd9c9b43191030091407004719142b333009290b0b2b2d29102929130929293307000180191413140d2b092b2a29292b29290d0729292d0709342907004719131314120c082d313130072b1212070d1634332a12320d07330a3327121313120d01a2acff8eac89a245191316dfcb92d7b0eeb80b1912132b2a040518132b13133413120912313433272d292c0911312933121230141116dfc68993d7d0a402191229272b111409c1eefefac48001182a130909311309011709070589c3e4a9c00a184c8ef89d988019182a33342711111110292b312b31302b140909091429291429074c8ef89d98800718112a29341134134c8ef89d98800118331413114c8ef89d9880021902170317133309c1eefefac48001183114101409c1eefefac480021809c1eefefac4800318140c1413120589c3e4a9c00b180589c3e4a9ea3a1901a075190002f51800081909c1eefefac4820b1910090009193009124c8ef89d98805218005118000a19004f18068e76190202d518124c8ef89d9880031809c1eefefac480051830133309c1eefefac48202bc1812301309070589c3e4a9c01818340a000f1834342d2a2a2d32332b2b330a34130d2a332b33320c041709c1eefefac48003182b2a3213070589c3e4a9c00d1805172706171427311431072d3307120717131333074c8ef89d9880031809c1eefefac480061834270b170b132709c1eefefac480011813330712090589c3e4a9c001d7180c17121312132d0731313112341212090d1727130d0d0b0e17322d0d2b11290d2b3129322934320b311000018418313232270b122b2b07273214000186180001a01829342b2731270b0731300d0d0b27112b14130a27131214121309323327333329333333322729292729313229130b0727292900231832130a1027271309140274190474192a131210173114090074190909140a342b27292714007419007419072914130d1117004919140901d0201908843a19001c19292929273429293229112b2b340d001f19140d0a01a1e0f0968ef1d0201934271614092d092914272b31313229272a2b34121111073127110a112d32112d27113110303107073127140d1412130c12170589c3e4a9c007182b340a2b3315170916174c8ef89d988017191717181709191709c1eefefac4801a191a1709070589c3e4a9c014180b2d07163307133327343427343013310d1007094c8ef89d988003182b13071633071331303313074c8ef89d9880031809c1eefefac480071830133333333307341309121b17081031291109c1eefefac48001182b30313233340589c3e4a9c00318011702171203171110124c8ef89d988003183030321409c1eefefac48001183213072d333309c1eefefac48001183312
                else
                  0x2eb2c7e480141832112c270712090a2707093606181127290912091110301118110589c3e4a9c006184c8ef89d98800718090d0c0c06181109114c8ef89d988002183213321311091110080e172e172eb2c7e48023180589c3e4a9c04819041218110e071836171811323432090836151811342833292d331247171346ebd3d5cf9ae3c57f191211280a142b0d0d2b14111048170589c3e4a9c003184eec2718304018110589c3e4a9c41a180419180c2e18110c071809c1eefefac4b22218322118112809c1eefefac48001181412303518110589c3e4a9c012184c8ef89d98801b183329282eb2c6b6e40182191229281433120728120d0c0c161811280d2812281412281211281209c1eefefac48002182812134c8ef89d98800418281227131409c1eefefac480011814131109c1eefefac480031807281209c1eefefac4800118071211100182170f3333120d3333120b0021183112100117130909291312070a292733320b1333120a131313120d019e1d181dde81fdb9e0ed2d192d341409112d0a46e291e6d0a0a0a53a19323213093309312a0a130932133229290d3312070c29320b130b33120a3429112a1210091333120b333329120c0d0003df182d33292ca68001c81814342d34342d340b311410143414302913120730320d2c3330120b332c2b2b2c2b120a2d2b332a342c342b2b2a33120746e291e6d0a09ff53c19322a12070c31340a273232273332270a0c342c270c07120d11072d272c2a273213110c1dde81fdb9e0ef2d193332072a070711102688d5a20d192c2c1313341327340a14142713120904f6802d1914122c143312142c271012090b29333332072b2b1110004218292729340c30272b33340b120d002f1932333207000f182ca6802d192929320b0002192d3314000a18020e18142d120b1dde81fdb9e0ed2d191dde81fdb9e0ef2d1903f8a5a4bfc084992d19102d312b3327132d0b124c8f9ea6bae2391914091227092733272d1413292d1412140b0c0a021703170417090d13332b1209330709090201e91804028318342b272b3214130d0c2c0911051707333332271dde81fdb9e19f2d1914272716073409112b2b2b2d290933292929072929273346ebd3d5cf9ae3c52d191203f8a5a4bfc086892d192d271211102d091407290716dfc68993d7d0a41d18122d33061709292b0a2927141329140d16dfc68993d7d0a42118122a0907131407141413132907123407333130340931302a34070047192930142914071234130d34130b002d19160717130d31130d31332ca6802d190729120b2912160817290d3216072d12140d140d3234130b0a091732330b14130a11131111100a17342929110b1711131029290714040c191413121650b247191229120c171212270a0b3412141414130d068a3e18071203
              else
                if i < 6 then
                  0xa4bfc08691091912123312110a273233323231322733323231293429291132130b001318123114130a1312121101c009191432323108141414130d04091903f8a5a4bfc08691091927272b0a160d12122b28122b121108031912112a121108031912112d120e501927141112121212122d121612110807190cb80619121146ebd3d5cf9aef95018719130c1003c8e7f0fa0219000819092d342a09081134290a29340834322b340b07112eb2c7e48019182eb2c6b6c406193211000b1828111112140c0b03c8e7f1ae50190589c3e4a9f401c51801fc04191103c8e7f1ae06191103c8e7f1ae06192eb2c6b6f406190589c3e4a9f401be184c8ef89d99fe01bd1801fc04190bd6041911070589c3e4a9c00c180019180017182eb2c6b4c40619142811040619130589c3d9baac511928111203c8e7f0fa06190589c3e4a9c004182eb2c6b4c406194c8ef89d99fe01a8180bd60419114cbdaae3ccc406192eb2c6b4c406190589c3d9baac061901fc081809c1eefefacfd801a1180bd801a01811122eb2c6b5a80619072928132812149c8ba8acd9af06191dde81fdb9e1af061901fc0519110589c3e4a9c001921828120a131dde81fdb9e0fb0619006e181214280d03f8a5a4bfc084c506190bd60419113203f8a5a4bfc084c50619270bd6041911163203f8a5a4bfc084c506190bd6041931313132000a183231330d28161246e291e6d0a08aad061933110b2d2b01fc04190bd604191111270117122814161246e291e6d0a08aad06190bd20419110a021712000a182a33070006183231082a14132b2711093303f8a5a4bfc084c506190bd604193133292909292832323129283232330b2934313234130a141111122728282833293333273346e291e6d0a08aad061933110d28131201fc04190317111dde81fdb9e0fb06192b2d13130bd604191113113334292828331403f8a5a4bfc084c50619331414111203f8a5a4bfc085a906190c041710343311124c8ef89d988013182b2a03c8e7f08005180903c8e7f080051809273427140934092b090909090809c1eefefac4800318270c090909c1eefefac4800118090801174c8ef89d98800a1809c1eefefac480191803f8a5a4bfc087a502190802192b2d08021934019e0e183413131346e291e6d0a099f502191346e291e6d0a098850219132d2a13131327130c1412121409c1eefefac480031809c1eefefac480031809c1eefefac480051812142b0cec021914180219131109c1eefefac4801118340d270d333332290d29292809c1eefefac48007180d2714140d34340d0d0b2eb2c7e480011901172eb2c7e4800d18320b32320a120d1333303332094c8ef89d988001182b333131304c8ef89d988008182b343333333134321109c1eefefac480021809c1eefefac48002183211100907
                else
                  0xb340d320b0a1de38bc19e8ad37e191114141203f8a5a4bfc085f1101946e291e6d0a0939510191113120b290b2a141046e291e6d0a0939510191112331107073132101313123214131128331227103011093032323131130b33332b2b111dde81fdb9e09d02192b2b131103f8a5a4bfc080ed02191433330b03f8a5a4bfc080ed021946e291e6d09ff49102192b110a330a33130b03f8a5a4bfc085f1101946e291e6d0a093951019112b0b1103f8a5d2f286b49910191003f8a5d2f286b88902192b111dde85c6a1d1d102191dde85c6a1d1d5021903f8a5d2f286b89502191203f8a5a4bfc080ed02190280101903f8a5d2f286b9f11019321310322b1303f8a5a4bfc080ed021903f8a5a4bfc080ed021946e291e6d09ff4910219028010191203f8a5a4bfc085f1101946e291e6d0a092e5101946e291e6d0a093951019110d000219367d1902900190190f2b0d1203c8e88aa00119011702170703c8e88aa00319031704170803c8e88aa00519051708170f313031303031313131300d180d19322d302d3030333216dfcb92d7b0e8e40d1931090589c3e4a9c002182d2b321131333332300589c3e4a9c00f182d2b2b331331142a3233312d313330313133324c8ef89d9880051809c1eefefac4800718332a33323131321114100913271233333209c1fa9df4f8a40b190a0732342d000b193407141109271427130a2b32312b31320701a1e0f0968ef1c00b190b0d113133070910323332290589c3e4a9c00418292d290701a1e0c1e3c8c6a00a19110589c3e4a9c02d1832340701a1e0c1e3c8c6a00a1916dfc68993d7c5840a1911110a1331270a312a070d2a2701a1e0f0968ef1c00a192a2a071209312a3433322701a1e0f0968ef1c00a1912091de38bc19e8aa901191dde81fdb9e0fb0a19312b3327310a03f8a5a4bfc084f904191203f8a5a4bfc085a90a190c4c8ef89d988004182d32321109c1eefefac4800118341411141131113431074c8ef89d9880041809c1eefefac4800a182a3107112a113132310716dfcb92d7b0c9b00a190910011729290928110009191313121103c8e7f0fa03191103c8e7f18609190703c8e7f18609192732292929282b3328320a24091901900919272b2a33132811320d3329282814120a2eb2c6b4c80319132eb2c6b4f401831928281412000919130589c3d9bc9c0184192d12110c0002191dde85c6a1d18709190d021701eec28ec6848503191dde85c6a1d18709190d122712273333123311131212111dde85c6a1d08d031903f8a5d2f286b5a509190d0c00791833340b007518330b0d13121211006d1828280d0069180d122811006418121211140d0712331212111627273233320927313233323231000b183434130d293428123134130b1207121211004118271211121212161203f8a5
          else
            if i < 11 then
              if i < 9 then
                if i < 8 then
                  0x8f19112eb2c7e48012190589c3e4a9c2121936018d190290018e190f072eb2c7e5f007193328270f34272813310f0d0b293231000119292727330cd4018e190f32333231293131130f3300051927273313140f11070d27110f0117110f113133272f31310f0d31040219310f120589c3e4b4e202192831000419270d27272711320d31140d0f0b131de38bc19e89dd03ed1803f8a5a4bfc085f1101911001d1830320d2b3109072b302a102b322d312b2a3332072688d5a201cf182727302b2b07120927322d27343410290b1de38bc19e89dd0289181103f8f1b3b7dd98ef03c11803f8f1b3dde5ecef03c01803f8a5a4bfc080ed021912110a27331007090d46ebd3d5cf9ab89903b51846ebd3d5cf9ad68501801911093133090709c1f6d58d88ee1019100210190002db18303330292b293046ebd3d5cf9ab89903a218140d341104101909c1f6d58d89d4021901a1e0c1e3c8c894021901a1e0c1e3c8c890101916dfc68993d7d0a41019120800021901eef09b85948b039e182d1032142b3410092d33122b2b2b30072d090727130b27330a0b0b09270d081de38bc19e8ad37f19112d111109149c8ba8acd9df101902d6c4e2dbf7c99510190a3007340727291dde81fdb9e1e9021903f8a5a4bfc087c9101929291310342729291309131112000e18322d2d0a293303f8a5a4bfc085f1101946e291e6d0a093951019112d093009120002c7180002c6182d11292911112913072b2a2d3332333030312a310d303031130701171dde81fdb9e1e9021903f8a5a4bfc087c9101930330733322731272727272b120d002618142d0b070712303430130a071027131010071230113003c8e7f884011830112b2b32322b2734272a1127341309101407333333322b2b323316dfcb92d7b0f5941019120d0d2b092d30342d13093431130d2d292929331234292d34342d3430130b2b271033102b072b272b07092b2910333046ebd3d5cf9ab8950218073210110001b11829102d2911142b0d2934301027112b102b34130a071232072727123032120727321410322b100931291309123032093213100b27331029323434100a0001e918312a09313103f8a5a4bfc088dd021946e291e6d0a09da5101914120d32330709322b3313340b3610190d3346e291e6d0a0939510191101a1e0c1e3c8c4981019102b272a30102a312b2d310929330d292927110b110927270b092d29292d2d340b110a09c1f6d58d89d4021901a1e0c1e3c8c8940219122d292d32293402801019322946e291e6d0a092e51019341108101901a1e0c1e3c8c3d40219140729302b292d292b321229291108101901a1e0c1e3c8c3d402190b10322d272729272d30300d2d303227111401a1e0c1e3c8c3d4021916dfc68993d7b3f0021916dfc68993d7db94101913080002192710
                else
                  0xf09058d8ccca5da23190b2f34110d0589c3e4b4e01a194cbdaae49bd823190b07001a19082f2d2f2f332f13120b03c8e7f0fa331903c8e7f18425192eb2c6b5a83319070023192f332f110d2f092d2d2704231927133082d0e780a2a2953319120b2b072929072729292f2f07122b290b1209c1f6d58d88e8251909c1f6d58d88ee331909c1f6d58d88fa331901a1e0c1e3c8c5a8331908001a192f122729292f32312f3333120d149c8ef194c8e9251902d6c5918ebdf5a933190b1dde81fdb9e0e9251931142f312d32312f160931142731342f2734322f14080025193231322f0f092f2f3108142f3231140d3214310ca433192f0d0d310d141609c1eefeffbaa423193082d0e780a2908933190b1001170803c8e7f0f8241904321933320ca40195190f1133133312021701a1e0c1e3c8c490321916dfc68993d7bffc32190811122928131212110317090417141413082ca68005190f0f0a0b0f121211003219141312110f0f160f14130710363119029031190f340f2a0f33110f001f1902900191190f07001f1902900192190f09011708021707362d190f00131830302f3107031727310f270f2f320005192730340f1109000419322f332900041902840195192f27273410322f310804170b05170a000419292711001e1902900192190f001d1902900192192f34000319001b1916e987f89691fae40118343227273030273331000319001b1902900192190f000919000219001a19343430000219001a190cd40192190f0009190117110b10301327320b100f0117028207196818192a29060919111201eec1e8bdb09b18191dde81fdb9e0e918191dde85c6a1d1a118191312116c0719141403f8a5d2f286b68d1819141411100f0117302b2a332a33323107303327031711090417051708011710332a3332312711092727104c8fcac2809c2119100c8e2b1909c1f6d58d88ee20191dde81fdb9e0e91219291414111033320bda0f1902901f190f132713270f11081a1119681119322f07140f0900061913330f1203c8e7f18411192eb2c6b5a81f190701171134292928290729331dde85c6a1d1ed111903f8a5d2f286b8f11f1927271327272727110f121dde81fdb9e0e91119031713130417121dde85c6a1d1a1111902841f190f05170f1312041f1929270f601f19141211041f1927290ca41f190f0211180416181346e296f093f9cead1f1946e296f093f9ced11119110f1303f8a5d2f286b8e11f1903f8a5d2f286b8e9111903f8a5d2f286b8f11f1946e296f093f9c3d51f19041f190c1f193413310f132a31141314143113121033332701170cd4018a190f272927332a0117021703170f270f3104081933320d0417051706170d0b07170a01eec1e8bdb09b0b191003c8e7f1ae181911332eb2c6b4c00a190589c3d9c6f401
              else
                if i < 10 then
                  0xc4b04719300b30270012182729293230110a1801192730123439192a292916e987f892d1fdf0011910110d01eef09b85948935190c01171a38190589c3e4b4e2361911140d0b01eec1e8bdb09b381933330f0d0589c3e4b4e06b181333330f0d290f0b100417072eb2c7e5f036190809192a130cd40194190f0b020a1932121102900195190f07290b0d0933290b0d070f0f090b0007190007192b30300902900196190f070517312731100d2732101de38bc4d985dd37192f342f10110b0b30310702900197190f0d1609130cd40198190f2b110cd40199190f302929110290019a190cd4019b190f000b19142f300d14120f11070a061707170b17080c1714171917201727170d2d1736170c1408333214120f112688d4a0371903c8e7f1864519071dde85c6a1d0f937192727340f290b340f0a110c1b18120409180e0a180e0d181228270c14181203f8a5d2f286b7a145190d2d07120407181213131201170ca40191190f343413120d330d02170f1211101433331a34196834190029192f0d0a342b0d13310a0d121dde81fdb9e0e934190cd4018f192f03f8a5d2f286b9a142190d2f13122a340f330d604219141211132eb2c6b8f042190589c3d9d3d442190f132eb2c6bae04219040918130f130442191313142814131210322f122b2a2f092f2d091013340909100707322a10341107090d01170f01170b021710091c031906a4301901a1e0c1e3c8c6a430192932322a2929321111090909142d09100909110710092a301111092b092b2f0b1211072b1411072b2b2f11092f092b11070a0cd40193190f092b2d310734332f072f0f0712110f340f2f290b2729314c8ef89de6e82b19110934070b2b12292b29120d149c8ba8acd8e92d19149c8ba8acd8fb3b1902d6c4e2dbf7c5a93b190a27330f120f310f330f0f1209140ca40194190f27140f11130f070d272f0b140d140f322734120f162f0701a1e0f0968ef4943b1931271416dfcb92d7b0e0883b190910002c193009111016dfc68993d7d0a43a191208292933103414100b3131102b0d09291208040719363a19112b341433160d292b1207002c19360194190f0117312934343027002c19360197190f04170d05170b2eb2c7e4800a180d000c184c8ef89d988612180d100f082f10110f1212110d342f2f102f103013070d0b07170a000e182f2d30102f11072f3200061930100f11090117021708312934343027002a19360194190f3012302f0900021934001e192934101100281900021933273000011927331100281902900194190f30332727342929292734101100271901173434303027333014273311273227323027290733101100271902900194190f303233271209090f2f132f2b2f090f120f081434340907682519312732310cd40194192f33323332322b3232
                else
                  0xf6d58d94b0111901a1e0c1e3c994d4111901a1e0c1e3c8c0ec49190280571916dfc68993d7c394571911332b34330a273112332733142707110d00111938111909c1f6d58d8990031901a1e0c1e3c8c5f411191101a1e0c1e3c8c5d0031901a1e0c1e3c994b003192716e987f892d287a011193401a1e0c1e3c994b0111933140bdc5719110c09c783e1d9a2ac111909c1fa9df4f8ec111901a1e0f0968ef49857191009c783e1d9a38c0b1909c1fa9df4f9cc0b1901a1e0f0968ef89449191201a1e0c1e3c8c5d0031901a2acd0dbe5ddd00b1901a2acd0dbe5ddd0111901a2acd0dbe5ddf4111916e987f892d287a0111901a1e0c1e3c8c5d00b1901a1e0c1e3c8c5d0111901a1e0c1e3c8c5f4111916dfc68993d7c3a0111916dfc68993d7a490491916dfc68993d7c284781916dfc68993d7c394571911090c09192eb2c7e48c0b192eb2c7e48e11190589c3e4a9f811190c0b190e111938111900491936771902900180190f09c78098f1b2d8101901a1e0c1e3c8c5f05619111033074c8ef89d988004182b30300716dfc68993d7c29008191112000919011700071914a194ec918df90e191de38bc19e95f90e1929321409c1eefefac4800118321230110703c8e88aa00418021730310d333332110701a2b29dfbb099541901eec1e8bdb09954191212331211104c8ef89d9880011832270317100589c3e4a9c005180406182703f8a5d2f28785c1081933324c8ef89d9880011813134c8ef89d9880021809c1eefefac48002182b27273412110903c8e88aa0041903c8e88aa02d1804173112300b0a31272b29292911100c30340a11343130313131300a0729320a3127273027273007272732110c0d2eb2c7e4800218312b01a1e0f0968ef78446193231094c8fcac2809e4619100617080008190c0182190f01a2b29dfbb099531901eec1e8bdb09953194c8ef89d988001181233121211102b1201171107292927310d292d0d07110b74421909c1f6d58d88f4421929272b2709330d27322932310709100a292d0208194c8fcac280964019011704081909c1f6d58d88cc401901a1e0c1e3c8c6a27b19113330330589c3e4a9c004180589c3e4a9c006184c8ef89d988007182d2a4c8ef89d98800518322727322b333033332901170ffd9082a9a334190c0443190f011702170703170417080c041909c1fa9df4f9803c1901a1e0f0968ef4e04a19303330320b113331300d1de38bc19e89e535190c0900021932311de38bc19e89cd3319332b3332303309c783e1d9ae9c03192d32333331323201a1e0f0968ef7843b1932311de38bc19e89cd351903f8f1b3b7dd99c736190c0931292b2929330b2909130a070d0ffd9082a9a331190c2d0a0a110933313112074cbdfd89e49e011909c1f6d58d88f2471910300927293101a1e0c1e3c8
            else
              if i < 13 then
                if i < 12 then
                  0x170317110260192b290a0460190a270b12120709c1f6d58d88e451191dde85c6a1d0f95119121213102f1004091813131601a1e0c1e3c8c7e05e19131346e296f093f9b8c150191314141312011709040d190e1f190f2b2d31113033101016dfcb92d7b0e4d4631911074c8ff0cad4a0021909c1fa9df4f98402190902880f19684d190002192f2a07142a2f2901eef0c18dea8d15191de38f8a8685e515190d0a2a32322a322d3229120903c8e7f0fa5b192eb2c6b5a85b19074c8fcac282880f1909c1f6d58d88e84d194c8ff0cad68c15194c8ff0cad690151909c1fa9df584a41519093232071109c1fa9df4f9865b19092f322f31122709c1fa9df4f8ee5b1909c1fa9df4f8fa5b1901a1e0f0968ef5a85b190901eec28ec684850f191dde85c6a1d1875b190d3232320f2f2f130b292b32162b0b34342b130a025b19045b19141313112709121dde85c6a1d08d0f191dde85c6a1d0ef5b191dde85c6a1d1854d1903f8a5d2f286b5a95b190d045b190007182b0b0d121413120117113434273427072712273103f8a5a4bfc0d1b10719341431311407004d19273303c8e7fca4041909340b32322d14320701f0071950d007194c8ef89d9a88151909c1eefefad0e01519028815190ce0151950d00f190582e01519004d190ca45b190f10045a1927330c5a19141203c8e88aa0011901170589c3e4b59813190bd81319367d1902900180192f0589c3e4a9c007180bd005194c8ef89d9a9413190bd4131950f4131902847e190cd40181192f01f005194c8ef89d99fc131909c1eefefad0e0131901fc13190ce013190bf47f190f0907058d948feea812190589cba7e48812194c8fcac2809a4f19102f2b2f322f0a2d2b333332313004194c8ef89d9a941219029412190cd47b190f092eb2c7e4803b180117320c3416dfc68993d7c2e8018219311001a2acd0dbe5ddf4111916dfc68993d7c398018319110709c78098f1b2d8111901a1e0c1e3c8c5f057191130322b0727112b102b32132b32310d0c031909c78098f1b2d811191101a2acd0dbe5ddf4111934111901a2acd0dbe6acd411191301fc111932110a09c78098f1b2d8111934111901a1e0c1e3c8c5f05719111dde81fdb9ebf503190c4c8ff0cad68c111909c1fa9df4f8ee5d191009c1fa9df584ec111909c1fa9df4f8d40b1909c1fa9df584f4111901a1e0f0968fc6f4111904571901a1e0f0968ef3800b1901a1e0f0968ef890571916dfcb92d7b0f0a4571912090049192eb2c7e48003184c8fcac28294111909c1f6d58d899257191103bafcb63c180902170589c3e4a9c003183231103109c1eefefac480011833100709c1f6d58d8990031901a2acd0dbe5ddf4111901a1e0c1e3c8c5f4111916dfc68993d7c3945719110589c3e4a9c0271801a1e0c1e3c8c5f4111909c1
                else
                  0x8dccbbc3acb901e1194c8ef89de8dc2a19340bf40183192f07330f2f140c0d2b130a2b1413140b09c1f2cb9dbce045192f340b140d322f0117140c0b1133310f072f03c8e88aa0161801eec1e8bdb28119193427193232273333311001170b000219333332110a02170d0ff9c79a9fb7191901eec1e8bdb28519190c0008182688d5fc1918112eb2c7e48005180589c3e4a9c00b182a333227000e1809c1f2c7e2bfd4011832072703c8e7fbd61218110589c3e4a9c0021812273209c1eefefac48001183207113234074c8ef89d9880021809c1eefefac480041827322b07320711100f273031272730011711072b2710134c8ef89d988001183111122f121102d6c4e2dbf89591151903f8a5a4bfc0d59115191409c1eefefac48001181411070589c3e4a9c0211850f423190cd40182190f50d0151909c1eefefad0e02319310f32312b330d2b130a2f2f33112f03f8a5a4bfc0d3a501a71934322f3434312f46e291e6d0a580ad01a8192f46e291e6d0a08aad691911074c8ef89d98800218320f2f09c1eefefac480011832070ba818190f0f1409c1eefefac48001182f074c8ef89d9880061809c1eefefac48009182f2f2f2c270f2f3207271411100117111230103332070e2219360183190f1212110d310f0f0d0b0027182f332900171827340909142f10110d03c8ecf2d4141907058d8ccca6941c194cbdaae49e9422190729272f292729273312272d272732270930090ca40185192f110b3307070f0d112f3333290cd468192f072eb2c7e5f022192f290f11120f11029068190f0a845a192f14291312321212292f1307160589c3e4b4e20d1931273011120d2eb2f3ade01419072929292d2f29292d132934292d3113122eb2c7e5f02219006418323227333031072929291312312907272930111127142731120d149c8ef194c8a5141902d6c5918eea9f811419040d19330702d791a086dbdfed221902d791a086dbdfe11c19308c92d5ffa1e08122191601a2acd0dbe6aea0221913040d190c0d19291402d6c5918ebdf98d5a193082d0e780a2a59568193082d0e780a2a6815a19120b0a0217041709005a19366819029068192f073668192f303033293333333027342f2934272f2f30110b2b102b2f29000819092734000f1909140f320b10110a4c8ff0cad69037190906171007170d0028190b170d170c0589c3e4a9f8211902900181190f2f11102f34111009c1fa9df4f8fa67191004845919311301a1e0c1e3c8c484591901a1e0f0968ef4c86719332b32310f1009011711102f0700031900641901171130100f1dde85c6a1d0f9541904621934073427342f07143414091102907f192f09c1fa9df584d40d1909006119020a19140901a1e0c1e3c8c7e0611907101203c8e7f18661190727292b1210011700611900611902
              else
                if i < 14 then
                  0x8e13190f03bafd98021909c783e1d9a2f431193333332b07121003f8f1e1eaa3caa1311910140f1103c8e88aa433190433190e70190f011703c8e88aa01e18001419000719000719300f1103bafcba24190f2688d69824190589c3e4a9f02f1910100cd47b190f0934292f310b000319333332110a03170d04170c051707071703c8e88aa01319131722172417080589c3e4a9c002182c2b09c1eefefac4800118320f11090f09114c8ef89d988001182b33110909c1eefefac4800118330cd40189190f3231310f09072eb2c7e4803d183329320d29273333320b340911320d110d0b01c026194c8ef89d9fe4341903f8a5a4bfc084f57a19342729160f120a01170f07120f112f2931292733320b2f333333120a2b33272f27290f120d01eec1e8bdb09d7a1901eec1e8bdb0a16c191dde81fdb9e1877a190c0589c3e4a9c00b1802847a19310f3302847a19312f130bf47a192f0c320f09c1eefefac48001182f13090589c3e4a9c01518132f11093131090a323150f4341929090f3231111331090c09c1eefefac48001182f0f0909c1eefefac48003182f2d09130589c3e4a9c00b182f2f310b2d130c2f3113090f0909c1eefefac48001182f133113323109c1eefefac48001182a2f11094c8ef89d98800a180b0a2b2d2b0c14140c131409c6f8c2d4a5d02e190589c3d9e1d02e1913071012133312300f3010340911000319000319313002d6c5918ebec29123190b4c8f9ea5ee940f190f0a302b0f0d0a6469190484691901a1e0c1e3c8c4846919330a2a321001a2acff8eac9094311916dfcb92d7b0f0a477191216dfcb92d7b0f484771912132f131301a2acff8eac91802b1916e98d81d6abba803119133412094cbdfd89e48a20194c8fcac2808a201909c1f6d58d889c211901170589c3e4a9c02b182a2913123210102f2b323213094ee00e190017182f3433001218300a2b290d332b34330a162901a1e0c1e3c99890221914342914130d1de38bc19e968530191de38bc19e969130191de38bc19e96952a1903f8f1b3b7ddee9530190c4c8ef89d9880021900021900021900021933323233104c8ef89d988009184c8ef89d98800b1809c1eefefac4800e182d2d0c0d0c140f2f2f30323332300f141214091109c1eefefac48611180d0589c3e4a9c00b180d1303f8a5a4e5c8dcf501190d122f130d12333233320d1414333234140d0b03c8e88aa02118132d320b2b2b2f31022818332f2d2a0581b222192f120c0117332b2b332a342f330d081518142f130c1000071902900186190f0589c3e4a9c00a182c2b2c3204f68e03192f322b2f100217110703c8e88aa00318041705171007170b1709332d2b34332d34332b342b2b330a33333209c1eefefac480031801172f32102d330cd40184190f312f120b2688d5fc081914308c
                else
                  0x911321211092d2f13142b102b110907111212112f29110b0d320f3409290f111009c1f6d8c88598111914a194ec918e9146193414142b292b321011072f2f2d302b2b320f110708170d2ca68e11190f0917111003bafd981119149c8ba8ace4d14619142b0582e04619320f1109292f1107001c1829301207141410110d0ba0381933292f332f12111dde81fdb9e08d3819292732112f2d2f1411100b1312091313290b2b09290b10074c8fcac2808a0a181609c1f6d58d889c10180f1107291131120d1609c1f6d8c88590111901a1e0c289d199f4111909c1f6d58d8990018c1901a1e0c1e3c8c5d8018c1901a1e0c1e3c8c5e401941916dfc68993d7c3940195191133120d16dfc68993d7a4900118271316dfc68993d7a49001182730131209c1f6d58d88a0461901a1e0c1e3c8c0ec0318084619310d16dfc68993d7a490011827133316dfc68993d7a490011827331204f680381901a1e0c1e3c8c0f8461902d791a086dbdfe1401916dfc68993d7a490031818461902d6c5918ebec7e14019131603f8a5a4bfc0819138191314133082d0e780a2a6817e19120b080a0040190290018c192f3127312f2716dfc68993d7ceb4019619320814a198b4f8fe8940190a17149c8ef194d4c9401932323332272f31100b000d190b17100a0c170d170d0ff9c79a9f8338190c2688d8c003182688d8c24219047f190f1017072688d8c005180589cee2e0863419090e4419040181190f0589cba7e482331908111738172688d8c0401903c8e88aa04619401746177e17018c170e04f68410190c018b190f2ca68e101901fe451936018b190f070589cba7e48202190830302d112f2d2a32100b102b2b300d2b132b330d0d10090001190589cba7e48203194c8fcac2808804190804f6840e193443190c018c190f32018c190292018d190f2ca68e2b190f09c1f6d8c884e80b1910302f2f312d310290018619302f3232312b3130130a2b2f132a3231333101a1e0c1e3c992cc401901a1e0c1e3c992d8401916dfc68993dcae80401914143310070039192688d6940a1950f43f190039190cd40185190f120b0f2b07110f2f07320035192688d69406190001190035190cd40181190f345b190f028a391927320f11120f120f111009c1f6d8c8859804192f29300a293414101107302f0b000d182b2b2f110a302f332f0f343211070117021709149c8babe7d58d04190a2688d6940419110f100589cba7e4b85e194c8fcac2828a5f1910028c3319028a39190c8839194c8fcac2828839194c8fcac28290331909c1f6d58d948839194c8fcac2808a021809c1f6d58d8996018b191107d47f1901a1e0c1e3c8c7d47f190b1209c1f6d58d889c0418183919090f1201a1e0c1e3c8c0ec03181616dfc68993d7a49003181316131318391913141210082ca6
        else
          if i < 23 then
            if i < 19 then
              if i < 17 then
                if i < 16 then
                  0xc6a1d08d09191346ebd8df92f8ce91011813131210070ff9cad59b83091901eef0c18de88b53190d03170e01eec28ec684a108190d32112f0b2f3332110a1dde85c6a1d18508190d1de38bc19e89f102192d341409112f130931090d14090a13323114092d0a3131090589c3d9e1d0081907102b32093214123110000193192eb2c7e48001c1190001db1931313332302727331230342d120a01a1e0f0968ef980061909149c8ba8acd8d506190a2688d490061903c8e7f0d40619072688d49c018a1903c8e7f0d4061907131313131203c8e7f0bc061903c8e7f0d406192eb2c6b3b00619074c8fcac28090061909c1f6d58d88d40619082d2801171209280733320d03f8a5a4e5c8dbf10619162d09120b02171013270907120d149c8ba8acd8d506190a290d10120b0317141207090d04170d29290707120b12122d0b1609130a01a1e0f0968ef1c00619070909c1f6d58d888001e81909c1f6d58d88bc061901a1e0c1e3c8c3b00619082688d490061903c8e7f184061907149c8ba8acd8d506190a03f8f1b3b7dd9ff1061946ebd3d5cf9aee91061933121100791834280d31007418270d121c3118111202d790f1d494dbbf38190a100d122d32073232130929071205172914141308323130343231130d03f8a5a4bfc083b1061927273246e291e6d0a082e10619130b2eb2c6b9800619072b2b112b081413141310141331130d0d0d0b12282b0b1231270b1202d6c4e2dbf7c3b106192712120b1414130d14a194ec9181c101b119149c8ba8acd8d5061902d6c4e2dbf7c3b106190a1de38bc19e89f30818110d13000e18330b0a121de38bc19e89f30918332b0d1101c0061907c006191113122929141103f8f1b3b7dd9a91771846ebd3d5cf9abfad0318147518291146ebd3d5cf9abfad721800711813103332140a1409140803f8f1b3b7dd9a914b181346ebd3d5cf9ac0994f180d0b141309092d090908140a3416dfcb92d7b0c9b006190931313130301411303409001c18142d2a2b2d3234143032140909340d0b140b0a0910090d11100910320914080d131246ebd3d5cf9ac09d0c182846ebd3d5cf9ac09916180d111111111134141110083082d0e780a284d106190b320b0a100808110589c3d9e1d00619101346ebd3d5cf9ac0990218280b46ebd3d5cf9ac099011812140d2eb2c6b2a006192eb2c6b38006190589c3d9b4d006192eb2c6b4f006190589c3d9bff006190589c3d9d6b00619070f27273329321113320b09272d2688d8c0029c1801174c8fcac28088171808322b0f2f0b0d00031909c1f6d58d88a41c180809021707031704170d090290018c192f2b312f0a2d0d0b330d2d130b2b140f2f130a07051706170908001018292732333331100d29272827333332110717100b0038190cd4018e192f2b2b140f11090f
                else
                  0x182b33332a292934072a002f1829342b132a1211100ff9cad59b870c1901eec28ec684950c190d01eef09b85948103181de38bc19e89c108181dde85c6a1d1850c190d46ebd8df92f3f3f10c192d0589c3d9cb900c19073614181136131811019454192dd401e4193346ebd3d5cf9ab481021803f8f1b3b7dd999554193346ebd3d5cf9ae1d501e419121103f8f1b3b7dd9881031846ebd3d5cf9ab4810618070d29082d071409b055193246ebd3d5cf9abdb155191411100f0e3130293329100f01a2b2c48484a10b190b4cbdfd89e680011901a2e0d0efba8f1b1909c78098f1beb8011928332827073428272907100f01a2b2c48484a10a190b4c8fcac2808409191de38bc19e89f305190f332b0f46e296f093f9d1d109190d1007149c8ba8acd8a509192a322f332f3110070aeffbf2bb8309190a149c8ba8acd8a509190a03f8f1b3b7dd9a9501f91802d790f1d494d8a5461946ebd3d5cf9ac0d504190f100b0409192b0b330f0d149c8ba8acd8810919149c8ba8acd899091902d6c4e2dbf7c1c109190a10090589cba7e4820919080192abcd808109190ffd93bda5d3018b18070ff9cad59b8309190d0117007f180d2d2f16dfcb92d7b181d0091909100409190c091909c1f6d58d888c091901a1e0c1e3c8c0e009192a2929311dde85c6a1d185091903f8a5d2f286b5a109190d01a1e0c1e3c8c0e0091914292b29330f09331433121110072b2a0f313233113333312f2f34111007132b46e296f093f9d1d109190d10312f3431100d09c1f6d58d88980919323027272710110b00391803f8f1b3b7dd9a9108192f2b072f071003f8a5d2f286b5a109190d271310143430103007110a2a110f1003c8e7f1b409190733322eb2c6b9800919071809191809196009192f34273307112a3312310589c3d9e1d009190760091960091903e0091933272a2d0d07341110090589cba7e48038190589cba7e48209194c8fcac2808a3a19080192d1d5d8c10a1901a2e0d0efba890d190a070ffd93bda5a30b190d1dde85c6a1d1b509190d0010181de38bc19e89f9421802d6c5918ebdf3b109190b03f8f1b3b7dd9a9107190f0703c8e7f1b409190702d6c4e2dbf7c0813a180b341301a1e0f0968ef1c009190d09101dde85c6a1d18509192d09c1fa9df4f984091909149c8ba8acd89d06181de38bc19e89f93d1803f8f1b3b7dd9a953c183303f8f1b3b7dd9a91031946ebd3d5cf9ac0d503190f2f1127271127272f160d16dfcb92d7b0dff00919091008330f091002170701a1e0f0968ef98009190903c8e7f18409192eb2c6b5a009190703f8f1b3b7dd9a951e1802d6c4e2dbf7c08109193146ebd3d5cf9ac0d506190f270914311111140f100d0af3c4dac5a1561901a2e0d0c3948b5a190a0ffd9082a9a150190589c3e99fcc09191dde85
              else
                if i < 18 then
                  0x2e10124c8ff0cad484201909c1fa9df4f8a4201909c1fa9df4f984201901a1e0f0968ef980201909011702170a170d0589cba7e4824419082eb2c780d012190589c3dea2d411180f100589cba7e4821e194c8fcac2808a46190800121900121901a1e0c289d1e69045190803c8e7fbd01219130f1009c1f6d58d88d41e19080b091209c1f6d58d88d41e1901a1e0c289d1e6b44719082688d5fc121903c8e7fbd0121910122eb2c780f00118331408140b142eb2c780d00119000119140589c3dea29801180b0a0f0e070117041705170f0b06170a01170217094cbdfd89e5fc101909c78098f6b39607180f001019323233322909c78098f1bd901019340929322934292929293129270f0e08000f19000119313131302f0e07000e19303200031934163432270f0e000d19323131302eb2c6b980191927000d1918191960191901a2acd0dc92d2e8028d19282727330e06183230343332333034333230092827310e000c192418190190181909c1f6d58d88a4181924031927333328270190031914273332000c19111034293130340812283431292829283428130828142eb2c6b4f018190589c3d9bff018190589c3d9d6b01819070e000b190b33103310270e0589cba7e48617194cbdfd8ab2f66c190800061901170f000a19149c8ba8acd8bd16190c07181132312702d6c4e2dbf7c2a116192b272927331127271110000a1902d6c4e2dbf7c2a116192727083007181134271111273411100e01a2b29dfbb09515190a094cbea392b8a80c190901a2e0d0efbc871d190a0803bafc861519072ca68e091903bafc8615190701170b302e311031100e0910092931100931100e0803bafcb409192688d4941519070417051707170f01170e081313110e10011711124c8fcac280a01119080b0e03c8e7f0d411192eb2c6b98011190702d6c5918ebdf98111190b149c8ba8acd8d511190a32342e2b1102d6c4e2dbf7c3b111190a000519308c8dd084ab99932f190a3114310e3113272e1432133082d0e780a2b1d111190b10011746e296f093f9a8b1101914103103c8e7f1b41019074c8fcac280883a1908180719342934081434140589c3deab80019c190711101dde85c6a1d0bd101913071260101904fa840198190738031911100e4fc02219123333111000021907121111101332110701eec28ec684910e191212111009c1f6d58d88a83b1908130709122914141412071603f8a5d2f286b3810e19101316071209c1f6d58d88a40e1901a1e0c1e3c8c1e43c1908000219000219011711100713111110180e19600e192a1412101211300e1916300e191111070908141108081403f8a5d2f286b2a10e1946e296f093f99d910e19141114100e120baaa5c5f908180aefffadb7870c190b01170702170d649eacf0c10f190a0ffd9082a9a115
                else
                  0x1909c1fa9df4f984331901a1e0f0968ef9803319090f0002192d2d302e00011902d6c5918ebdf98131192b308c8dccbbc39ec97c192a160d3231333131302eb2c6b2a03119112b2d31323431100e011702170e01eec28ec684a12f190d322a332b140a32330d0f10322d2a2d32330a2d310f4c8fcac280a40119082d332e2b34140e10011702170703bafc862c19070589cee2e0822c19090589cee2e0822c190909c78098f1b1f603190f4c8ff0cad4882c19090aefffadb7832c190b09c1fa9df4f8a42c1901a1e0f0968ef9802c19090d01a2b2c48484892c190b332716dfcb92d7b181d02c19092eb2c6b3b02c190b2707130f1003c8e7f0d42c1907270911111003172eb2c6b3b02c19072eb2c6b9802c19072eb2c6b3b02c19310b070712090d1614291129140589c3d9b4d02c190589c3d9bff02c19070f0e084c8ff0cad4882b1909120b1110140b090f0e0d2d2b2913100f0001191333333214000219143330330b0f0e13131201170d02170b000219001b1930310e07001b192727300e090589cba7e48627194c8fcac28094271908000319001b191dde85c6a1d0bd27192927312703f8a5d2f286b2a1271933292710001b191313121429340589c3d9d6b02719070e0f0117001a193230333232310e0589cba7e48626194cbdfd89e68601861908021701eec28ec6849526190d001a19149c8ef194c8bd26190c071811322d2702d6c5918ebdf2a126190927331127271110001a1902d6c5918ebdf2a1261927270830061811342711113411100e0f0019191331300e07001919323332310e090589cba7e4862519082e2e2907293427314c8fcac280a0241909c1f6d58d8984241908001819272732310018192928270e10001a192ca68e18190ff9cad59b8723190d102b2e24021910320e1109011703170803bafcb417192688d6861c190d03bafc8623192688d4942319070ffd9082a9a51b192b27340e113328131313090e03c8e7fbd017192eb2c788c01a1907100ff9cad59b87231901eef0c18de89738190d1dde85c6a1d185231903f8a5d2f286b98123190d2eb2c7e5f017190589c3e4b5841a192e2e11102927290e3331320e01a2acd0dbe6b1d01a1934340e12080d01a1e0f0968ef98023190909c78098f1bea01a19082712120e149c8ef194c9c10419132eb2c6b5a02319120709c78098f1bde41a1909c78098f1bea0171901a2acd0dbe6b1d01a1908272e330e120d2e2e2e1203f8a5d2f286b981231946e296f093f9d1d123190d13131313122713141314120e0d0004191dde85c6a1d1852319272e33270e1208273330082e272e1312019023190e03f8a5d2f286b981231927270e14120d149c8ef194c8a5231902d6c5918ebdf98123190b0f00161901171209c1fa9df4f984221901a1e0f0968ef9802219090e102b
            else
              if i < 21 then
                if i < 20 then
                  0x800818320f0701a2acff8eac8dd00c1901a1e0f0968fc4b00c1901a1e0f0968ef0e0411916dfcb92d7b0eb9041190909c1eefefac480011834070f16e98d81d6aba5e00c1916dfcb92d7b0e1e00c1916dfcb92d7b0c3e041190901a2acd0dbe6a8d00c1901a2acd0dbe6a8d00c193316e987f892d6e5a00c1929342f0d3082d0e780a7a9c10c19292709c1eefefac4800c180d2d33270d2d1433271414340d0d330b4c8ef89d98800b1809c1eefefac4801f18132f2713132713131312270b46e291e6d0a09b9141190c292946e291e6d0a09b9141190b2b0c290b2a2b46ebd3d5cf9adf9101c81946e291e6d0a09b9141190c0c27331409c1eefefac48001183227092709c1eefefac4800118272909c1eefefac4800118321411100e00011933272f00011930273333321109c1fa9df4f9b43f1929303f19331210303332303f19143246e291e6d09ff1f13f191011302f303d19143246e291e6d09ff1f13d191003bafcf804190d0baaa5c5f9071901eef09b8594a507190c090ff9c79a9fb1031901eef09b8594a507190c0803bafc823c19070192d1d5d8c1071901170e0217031763f8d0be813c190b2eb2c7e4a401190002191dde85c6a1d1b53b190d0aeffbf2bb89011907332f330e1009058d948feea80519080ff9cad59b873a190d649eacf0c307190a01170192d1d5d8c10a1931302eb2c6b98039190701a2e0d0c3948d04190589c3e4a9f621180f0ffd9082a9a10b194c8ef89d9a9003182f3233320f09308c8dccbbc3d7c11a192a331208330f122a292929332f283428312f280f122eb2c6b9803919070e0d0001191333310f10070117092eb3a8e8803819058d948ff9f2018c190802170e4c8fcac28080371901a2b2c48484813719330731302f01a2e0d0c394a505190a01a2b2c4848481361932311002d6c5918ebdf0b13619332827100f33323433283333331333323103c8e7f1b436190701a2e0d0c394a505190a011709c1eefefac5f602181027100f2710100f0e0d0aefffadb78735190b09170d1712170a161729172c170c31303033312d0e313331301334130d0e09c1fa9df4f8bc341932112a2b0e1009c1f6d58d89cc4318080f093231310f100e330d1313100b0e0589cba7e48601194c8fcac280ac0119080589cee2e08234194c8ff0cad4a0341909011700041930312e0d02170b0aeffbf2bb87341901a2b29dfbb09534190a03170f04174c8ef89de8a02b190e0b1007170434190c341931322e0d2b2d0015192e14340d100015193034192e2e141000151903f8a5d2f286b1c1341946e296f093f9d1d134190d0f0903bafc863419072e1316dfcb92d7b181d0331909102910310b3011149c8ef194c985331902d6c5918ebdf98133190b0a01eec28ec6849533190d30120e130a132d131209c1fa9df4f8a433
                else
                  0x4119149c8ef194c98541192b09c1fa9df4f9844119091de38bc19e89dd071801eec1e8bdb0854119273132149c8ef194c88d411902d6c5918ebdf5a141190b1dde81fdb9e08d411903f8f1b3b7dd98ed041803f8f1b3b7dd98ed051846ebd3d5cf9ab8910518270b3433330c03a81803f8f1b3b7dd98ed031846ebd3d5cf9ab89103182f33331613161412100a09c1fa9df4f98441190901a2acff8eac91b00c192f0903c8e7fba0051903c8e7fcb00c192eb2c788900c1907100317074cbea392ba940c19090441190c411932311dde81fdb9e08d41192f2927342f3411100b304119332f10001b180417110a0001aa1902d6c4e3828097b14a190a2a121114130f10161841194c8fcac28094411909c1f6d58d88c8411924411901904119292f2733272710122441190190411903f8a5d2f286b6e14119141329272f12100041194cbdaae3c9f00c193007300589c3d9b4d041190710343032140a100f110d0ff9c79a9f83411901eef09b85948b019a190c0441192eb2c7e48441190441190c41192eb2c7e48003180ba401a5180c01e918110589c3e4a9c003184c8ef89d988e01a1183602b618113209c1eefefac48001182f110709c783e1d9a2a00c1909c1fa9df4f8e00c1909c1fa9df4f88c411901a1e0f0968ef5a0411909084119184119333207332929270f0008180c01f218112eb2c7e48005180589c3e4a9c00186181dde81fdb9e18541190c04019d18111de38bc19e95c10c1932073232360292181109c78098f1b1f00c19330709c1fa9df9f9a0051901a2acff8eace0900c190933312f312f34330d2f3231312f342f330b2b292732323601f41811330d02d6c5918ebec8910c1927333082d0e780a2b1d141190b6041196041193203e041192b332729272f320727092b292f007c183601d918110a0ba00c1909c1f6d58d93d00c19310701a2acff8eac91b00c19093231004119312f32313127330b2b2b310026182f342f130a1841190041192a09122f2913072903f8a5a4bfc084f1411946e291e6d0a08c9141196852182b2a1414121160411960411903e0411903f8a5d2f286b791411934092f2f03f8a5d2f286b791411946e296f093f9b9a1411900411800401836019d18110d1dde81fdb9e08d41191dde81fdb9e0bd41191dde81fdb9e185411903f8a5a4bfc085a141190c0589c3e4a9c0191803f8a5d2f286b98141192d332f273303f8a5d2f286b98141192d2901a1e0c1e3c8c3b041192d2b2b2a133300411946e291e6d0a093d102821933293333130f124c8ef89d98800318342f333309c1eefefac4800118330909c1eefefac4800118343309292909c1eefefac4b40a1834091834134c8ef89d9880041809c1eefefac4800618273433272f33331412116041194c8ef89d98e0411960411903e041194c8ef89d98
              else
                if i < 22 then
                  0x343231300f0d32333232313001170f0b03bff28607190903bafc8648190763f8a4988307190a0589cba7e480021803c8e7f1b4481927149c8ef194c8bd4819333231343431300f0b00041902170f0a03170d0192abcd808148190c06170e09c1f6d58d88800518293229303203c8e7f18447192eb2c6b98047192709c1f6d58d888002183127149c8ba8acd8bd461933323116dfc68993d7a080011827343431303401ad190589cba7e4b401ad19011702170f123233323231101dde85c6a1d0bd43190401190c011918011916dfc68993d7a08001183314121114600119141411100589cba7e4800c180909c1fa9df4f9b44219092eb2c7e4800218312b3232333331102688d4a042190703c8e88aa04018000e18322710310d09c1f6d58d8880021829271032322710310b149c8ba8acd8c3019b181001a2b29dfbb0a901190a3033190589cba7e4b033190589cba7e480021803c8e7f1b4421927322710310b1dde81fdb9e0bd42190e018c1816dfc68993d7a0800118273411100a1dde81fdb9e0bd4219040184180e018318141312131312112a2b3413271213121311100d0ff9c79a9f8142190ff9c79a9f87421901eec1e8bdb09542190c042418000c180c6818112eb2c7e48005182eb2c7e48008180589c3e4a9c019180ba40a180c6218111dde81fdb9e18542190c0430181133293327003a182b340909092b3432070e1018002e18364c1811334c8ef89d988001183333274c8ef89d988007182a293429293427363d18110589c3e4a9c00d1807d401de1901a1e0c1e3c8c7d401de192b2b2a132a29092c2927124c8ef89d99904219019042192dd401df1901a2acd0dbe5d990421901a1e0c1e3c8c190421916dfc68993d7cdd401df19342929342709c1eefefac48002181433121101a2acd0dbe5d880111801a1e0c1e3c8c08010183114094c8ef89d9880021816e98d81d6abc7c00d190916dfcb92d7b0c0800619094c8ef89d98800d182b342b2a2c34312d2b2b0a140931142eb2c6b080061909c6f8c2d4a7c00d190589c3d9e3c00d1907100f2ed9b1c0c041192eb3a8e88041190589cba7e48053192688d8c004182ed9dde6c00c190192abcd808d37190589cee2e082411909058d97caeaa00c190589cee2e0800c190589cee2e08251194c8ff0cad48a571909007a1903bafc8641192688d496581907058d948feed401a7180589cba7e4b401a6184c8fcac2808c03e7180f03c8e88aa001a318000c190ff9c79a9fb10c1903bafcb0051903cca386a41f192ed8d0b8a621190701170d02170b31310f0d149c8ef194c9b541190b0ffd9082a9a1061802d6c5918ebec8910c192713330b100589c3e4a9cc41191dde81fdb9e08d41190403cb1813131246ebd3d5cf9ab48101181413121311100f2eb2c7e48441190589c3e4a9cc
                else
                  0xb191dde81fdb9e0a553190c01a2e0d0c394810c1901eef09b85948147191dde81fdb9e0a553190c14a194ec9181e55a190a0f03c8e88aa03418001e190ffd9082a9d1061902170d313231303131102f0b0aeffbf2bb810b1901eef09b85948b14190a121231110f1031302f09c1fa9df4f8c8531934272f310b149c8babe7d5910b19149c8babe7d593531802d6c4e3828099f15218110a0317041732323330305319141432100f0d0ff9c79a9f83531901eef09b85948b01aa190c2eb2c7e4800519051703cca2ecb00b19058d8ccc99f01e1903c8e7f0b01e192ed8cf87d46d190701a2b29dfbb1fd471903c8e7fce01e19073330322d3131333132300b01a2b29dfbb1fd0d19149c8babe7d4d512190d149c8ba8ace3f55e190a0589c3e4a9c010181dde81fdb9ebd1471901a1e0f0968ef380531903f8a5a4bfc0838153193012149c8ba8acd8b10b1903f8a5a4bfc0d2b516190a01a1e0f0968ef380531903f8a5a4bfc0838153192730121dde81fdb9e0d5531903f8a5a4bfc0d2b501b8190c4c8ef89d98b0531930531901f053193214114c8ef89d9880051809c1eefefac48007180d0c30071811320d1109c1eefefac48002182a1411100f0e2eb2c7e4800218312b323332323110313234312f2b342a3030133111103226b4fa8c06192ed8d0b9fc191903c8e7f0d44e190726b4fa8c061903c8e7f0d44e19071dde81fdb9e0d54e190c0019190ba6eac9b11319011703c8f2f9c011190aefffb2ad85051902170f0d0aefffb2ad85051901eec28ec684954d190d03170f0b01a1e0f0968ef4c04d192d2b2e332b0e1110094c8ff0cad4844d1909c1fa9df4f9844d190929122e292929122e29292929332929121110649eacf0cf18190aeffbf2bb854e1803bff288051926b4faa00c19091603cca386a818190ff9c79aaaa111192688d4a04d19070a2ed8fdaee60f190903bafc864d192ed8d188e601ae190709c1f6d58d8880181932302729322733272733132933322e0f0b0aeffbf7b185051904170f0a2eb3a8e88018190589cba7e48018190589cee2e0824d194c8ff0cad48a61190901a1e0f0968fc29001a91909149c8ba8acd8c94d1902d6c4e2dbf7c3b14d190a2a130f1009c1fa9df4f8d44d190909c1fa9df583f401ab190901904d190712149c8ba8acd8d54d190a3307273312070912161301a1e0c1e3c8c7c0181913131413120f0e0d0192abcd80832a190c0589cba7e4801719058d8ccc99f01719111111100f0e0904f680101926b4fec222190709c1f6d58d888016193133273029293134300e040b181102d6c5918ebdf2d14a19000818360a1811149c8ef194c8bd4a19292d2e1132292e343434111009c1f6d58d8880141931333127302b29292931293129300e03bafcf82e18000f181dde85c6a1d0bd48193231
          else
            if i < 27 then
              if i < 25 then
                if i < 24 then
                  0xe0c1e3c8c1f0231916dfc68993d7e3c0231901a1e0c1e3c8c080581916dfc68cdcbf99b0581916dfc68993d7b4d05819080f0e072ca6a05f180581a00319070baaa5c5f91c1901a2b29dfbb0a501190a26b4fa80101903cca2eca47119070f001c1901eec28ef2aaa501190d2f32302f3030272f310b01a2e0d0c394a50e190a0e03c8e7f1b458192730323027273131302e0f0b63f8a4e6e301190a03bafc8658190733330e2eb2c782a201b51907104c8fcac2809801191232333232311030320b149c8ba8acd8a558190a03cca2ec8010192eb2c6b1c05819073430330b149c8ba8acd8a5581902d6c4e2dbf7c1c158190a11101416058d8cc1d3c001191414070e0f0d0192d1d5d8c332190c09001c1904f6842d19070ba6efbf810c190d07ddf7cfc12c190a799499811c1903c8f2f9c00b190801171c1703bafcf823192317581706011703bafcf80319031704170903bafcf80a190a170f1716170803bafcf8011901172688d8c00e19000e19000e1900041926b4fa8c29180f03c8e88aa01a1800211903cca2ecb00e192ed8cf869047182f0d01eef09b85948b05190b0aeffbf2bb810e1901eef09b85948b16190a342f312b01a2b29ea7d6a503190a00061900071932302ed8cf869035180f0d0ff9c79a9f83561901eef09b85948b01ac190c2eb2c7e480081900081903cca2ecb00e190c56190589c3e4a9c002182c2b3231333332300589c3e4a9c00f181de38bc1a38b914a190c5619313133333031333131301dde81fdb9e0d5561903f8a5a4bfc083b156190c4c8ef89d98b0561930561901f056193214114c8ef89d9880051809c1eefefac48007180d0c1411320d111114100f0e070ba6eac9b51919000d1903bafc801919149c8ef4cfc5910d1930302f310d2f3230302f310b01a2e0d0c3e4f50a190a0e000d193131302e2f0b649eadbfaf01190a4c8ff0f6fa9808191302d791a0ace4b491011933310b10000d19000d1933320b149c8ba8acd8a5551902d6c4e2dbf7c1c155190a0190551933343130103434320e0f0d0192d1d5dabf2e190c000c19303203f8a5d2f286b98154190d058d8ccca6a01f19270f0ff9cada918901190d0ff9c79aaad11d190c54190711300d01eec1e8bdb2951f190c0b63f8a4988154190af3c4dac5a301a7190a0ff9c79aaad11e190589cee2e08018190054193132303434302f0d005419313230302d34342d302f0b01a2b29dfbb2950b190a2ed8d0ba941f19072731302f005419149c8ef194c8c954193132303210312f0b302b30332b332f149c8babe7d5910c1927302f103030273034302f110a1813192b2b0a27272f3200541910302733273227122713272b2a102710330f110d01eec1e8bdb2953e190c0e2688d8c00b19000b19000b19011701a2e0d0c39481471901a2b29dfbb081
                else
                  0x2ef1833312f30058d948feed423194cbdfd89e6942319082f30330929283403f8a5a4bfc080b15819143410110b01a2b29ea7d6a501190a2eb2c7e48458190589c3e4a9cc581901eec1e8bdb08558191dde81fdb9e08d58191de38bc19e89dd03181dde85c6a1d19701f11803f8a5d2f286b5e501f01811093234313412081403f8a5a4bfc0808158192eb2c6b380581914120a28141346e291e6d09ff08158192eb2c6b1f401dd18120589c3d9aca401db180f100d0ffd9082a9a101be190ff9c79a9f83581901eef09b85948b01c5190c2eb2c7e480121801eec1e8bdb08d01193333322b149c8babe7d5c101190a2eb2c786d0581901a1e0c289d1eaf401c2190a343346e296f097b4bca51718120d01eec1e8bdb09158191dde81fdb9e0d558190c03c8e7f0b0011909c78098f1b1f0231909c1f6d58d88b0231909c1f6d8c8848001f91901a1e0c1e3c8c3b058190801a2e0d0c395fd4c1901eec28ef2aa81029b181dde85c9dccdc101190d03f8a5d3988fd2e1029818342c2c0d03f8f1b3dde6c2f57a19300d120b01a2e0d0c395fd151901a2b29ea7d68d011901a2b29dfbb081581901a2b29dfbb0915819149c8ba8acd8d558190a2eb2c7e48020180589c3e4a9c04b1801eec1e8e9d68d011901eec1e8bdb09158191de38bc19e95b901c6190c01eef09b85968d01dd192eb2c6b3805819292846ebd3d5cf9fbf8101ca190c2b2a2d121100741860581903e0581903f8f1b3b7dde9bd01c81928141411103318006b1803e0581909c1eefefac89001d61946ebd3d5cf9fb9b101c9191112101de38bc19e95914c191dde81fdb9e0b101190ba02319149c8babe7d48101e4183333333233092928322928282928130b02d6c4e382809db101190a2eb2c6b3b058190589c3d9b2e05819282832082a1409281414111412130d1de38bc19e94e102cf191dde81fdb9e0bd58191dde81fdb9e0d5581903f8a5a4bfc083b158190c0589c3e4a9c0111818581960581903c8e7f0b21f18131214001b1814122eb2c6b1f4181828130589c3d9b0f058190c13121103c8e7f0b210180589c3e4a9c008182929282814281311141309c1eefefac4800218281311126058191409c1eefefac4800118281214114cbdaae3c9f42e184c8ef89d98802d1809c1eefefac48008182eb2c6b1f42b18002a181203e05819282812110589c3d9abac2318002218131000011901a2acd0dbe5d88001811801a1e0c1e3c8c080018018160001192eb2c6b1f0011901a2acd181eeac807c1801a1e0c289d194807b18160589c3d9aba001194c8ef89d988006182688d48001192ed8cf85f001190d0c14090589c3d9ac98011830091401a1e0c1e3c8c0801c1901a2acd181eeac80231901a2acd0dbe5d9f0231916e987f892d2a7c0231901a1e0c289d19480231901a1
              else
                if i < 26 then
                  0x2ca6a00e180baaa5c5f93d190c07ddfcc5c104a8180b07ddf7cff53c190a03c8f7fae02d180903c8f384e00419080baaa5c5f93a190c04f68001e9180703bafcf825180192abcdceed04fb1804f6801018323103bafcb80c183231302f0aefffb2ad8901190b0ff9cad59bb901db180d0ff9c79aaad93f190c0ff9c79a9fb104ec183231101431100f0589c7a4a6f801e41930302f312b0aeffbf7b185011901a2b29ea7d6a501190a01eec28ec6869501c6180d01eec1e8be80f540190c0e058d97cfe0d40e180589cee7d6b40d184c8ff0f6fa8c1b180f03c8e88aa00a180023190ff9c79a9f8101192b313009c1faa1aff4b61d180f0ff9c79a9f83581901eef09b85948b01bb190c2eb2c7e48458190458190c58190589c3e4a9c0021803f8a5a4bfecf89162192c3332313133333432300589c3e4a9c00c181dde81fdbee1d14c191dde81fdb9e0b1011901a1e0f0968ef380581903f8a5a4bfc0838158192a2a3430121dde81fdb9e0d5581903f8a5a4bfc083b158190c4c8ef89d98b0581930581901f058193214114c8ef89d9880061809c1eefefac480081833340c3006181103e05819341109c1eefefac48001183411100f0e0903ccae81d804891803c8f384e00488182eb3a9b6e205190803bafcf87b180ba6efbf8101190192abf9a68158190d000119058d948feed023194c8fcac280887419080001194cbdfd89e48023194c8fcaeea680231909c1f6d58d88a47519080f0c23190192abf9a681011903c8e7f0e045191de38bc19e95c145190049183346ebd8df92f8ca8101183312110589c3d9c1e8461946ebd3d5cf9fcbe94619384018291411100f0ffd93bda5a301b2190d0ff9c79aaaa11d190ffd9082a9d103ed18149c8babe7d591011930302f11094cbdfd89e6942319080058193005181016303433342929302f2832331016c0581933301210040f18130f00581900581903f8f1b3b7dde8d1231914341033323410163428121432140f110b01a2b29ea7d6a501190a1211101411100f0bb802c61934342b2a0b1200581903f8f1b3b7dde8d123190b0a2814100b1003f8f1b3b7dde8d123191012140f110d0ffd9082a9d5481901eef09b8596954a190c0e2688d8c00b180192abcd808101194c8fcaeea68e781903c8e7f0b660182f0b0aeffbf7b18901190a0ff9c79a9f8312180d0ff9c79a9f8358190c0589cba7e4801019058d948feea023190589cba7e48023190589cba7e48077194c8fcac2808a7b19082688d8c023190192abf9f4e10381180ff9cada918901190d0aeffbf2bb8101190ff9c79a9f8158190ffd9082a9a3661901eef09b85948967190c0b649eacf0c1131963f8a4e6e10119649eacf0c164190af3c4dac5a365190a03c8e88aa03d180023190ff9c79a9f81011903bafcb444190aeffbf7b181
                else
                  0x7190c120c111411141114130a0b0c1334312f01170f130f0b322f3334100c072a0f0c07102c310f10312b30342b3230310a2a310f112a3312310f102b312a0b140f0706021704840419000d1813311412100f0c2732241c1810110f02d6c4e28cab9c8908190c0a1226131212110f27262b1312110a04880e19261212112726111227262634121312070706110f10020719040c190317122b0a0f1241b404190f1202d6c4e28cab9c970d190c019c0a190b0c10141001a6f00b19320b070b1413140f110e1368021912121111100f0f332e32140b01170c070c03be18112e333802a21827112711120603c8e7f0840518072b3333120589c3d9a0b4031813132c1312070602028c180202db18040a1911360492181112120b333332321231130a332c332f34333412112a320e11343213072f111214132f13131132130702171212111312343113071427130c3307342713123234140003d1181234130b2e2c2b0e01e4180e02d0180b1111142b340b1234323427310b07272731130a311333071107120e01e018000a193603aa18110f11070c2f2b110c322b2f130a323212072474181111130e3602af181127330c342714130b073427272b1414130a27273113121411161112111127110a0c0002ef181418631834271434320e12142e30401812140e2f27113232071114140727141306120f0f0e321227112c273336028018110613120f03172f0c3233340f27320b0a04170612110f0611120f130001b318311307072711120e0517333107272712062f2f2e2e120b0f06320f1313130e0a149c8ba18aba8326180c271306000a192e27142b0714062b2a2e07142a07260707019201c4182b2727272e3082cbd684f09d9301c2181427141304111813000a193601c0181106170e120f0f0e13130f0e0c040a19110c0a130f0e1a0a190b13130f1112040a19113326332b2b2c120a26070a130f11120e2c333333071113133211061a0a19260f071712081713130c2611160c2c2b112c2b2b130a13110f09170c273327263314121132110611130f2b2f112c2631131203c07e1814007c182614130e0a17332e34070c07140613063413140a0613141412070c0b330a0706322b072f0607072f07260b3313122f140f0c0e2c272714060f0f2b0f140c0b0a060f140f1412140e1313121313131313130a04021813141312140e0f0f0e0e0c14260f2c0a140e2a0706140b170c0a0f0c2726140f270c12140e1312160a141110321111130711110712310c0a131212110f1204051911111211331432322f2612360319111313112726130f130e3608181311160c131413131411342b130a1300071814132b260b0c13140a13141114272b0a1413120c2c0f26b6aea004b618268a888004b51803c8f2f9c00219082cf5800e184ee00d1804f6807c1807
            else
              if i < 29 then
                if i < 28 then
                  0xcbd684f09c8101183312110f885a18271411100f0aeffbe880a153180c2b3312110025181326111210331134141333341114132b130f0e0a1313130f121114006218140f0e14331414100607000b19272631100f2f333232310b332f260f32270634140f0b0a262a10110f149c8ba18aba850919149c8ba18abb9d68180f02d6c4e28cab9c8109190f261410110e12110f0b060f0e2a27261212110f01f00919072602d6c4e28cab9c8104183082cbd684f09c8104183082cbd684f09c81041802d6c4e28cab9df109192b0b1412140f110e162613040a182f1312273082cbd684f09c8101182b2f131213131313121110132b0f0e2e3332072b2e322b12070633071227332b0712331111072b27271413121313040d192e070714120601a2b29d9dee9b091901a2b29d9dee810d19149c8ba18aba810d1911120e1c1718132b13123312060f12000919130e131313060713160406181313131314141312100c09170d17090001ca18000c192c0b0a04081812340b34342c2c13131211102f2c34332f2c330b100001af182f2e342e11100c0001f7183032142f2e2f10110b003a18132c2b2e0b10142c2c2b2c2b2b3210110a0f2b2c0f130f0f0f132b0f0e10132c2a2a3432102b2a121013322c2f2b2f2c2e2a3214342a2b2b331014332e2c33343213342e122a2a2f321011070aeffbe880a103190117110b02170a01a2b29d9dee8306190c2a120f0f0e0c0f130f0f0e072b2a12101013320f2a1313130f0701a2b29d9dee830619149c8ba18aba890619149c8ba18aba870c1902d6c4e28cab9ca10c190c0a0028182b2f330710110e331233122c340b34342c12072b0712130a130727340a040618130734131334131211101212100727120c07120b103013140b13070a160b121434120b1207040e19149c8ba18aba89061902d6c4e28cab9ca5061902d6c4e28cab9ca10c19120c0a1012042a180008182c122c34273034331230130e1d18100b0b2734272c120a10121303bafc8409181313131314272e30302c1327273013121106073210101227121411100b149c8ba18aba8709190c12103082cbd684f09dc105190c07000b1826110e120c3082cbd684f09dc106190c140e0f13121202d6c4e28cab9ca5051902d6c4e28cab9ca109193082cbd684f09db509190c0a0b0f131233120f161012061310120c10322c3212100f100c060c13070c130c1310120a3333331006260c1213120614131214131214121011260f0714330f30330f01f00e180f302f1301f009180f0806192c2c2f2c302c130f14130730330f0e071011101306333310332633331011141213321313100c01f001190f01170f0f0e0710063030131014132c341314100f2f0c0f070f0e0e072c272e1107341106061214161402d6c4e28caba5c902193082cbd684f09dbb
                else
                  0x12302712300e310e102713063026071331100e0b06d402192e270b32272b33342b111009320e34340e0b34140e330e2e110b1029332e2714140e110b332b29062730140b110e29292b2e292e33333211101802190002a6183029062734102e3306141427140e1409141414333234330b110c0002190b09142b0907340c0c33340c2c2b07132c270b1209320b29290c072c12091229300c070631070612120711132c2709110729271111072729130610111006102906121634061229343206341026311207291211102613060c120b029402192b120c102b2b130c091307c00219261134132c2b1214131214332d8002192726131209332b2b1209270b120c060c3131142b0c060c123134060c31120c092c26272c33270c120b302c060c302c06102c122c302c270c12060c102c302c060c2c120b2c0c2b34342b27270b1232a002192c3429070c091107c00219273332072b07c002191311112611131232281518321212019c131813100190021907c00219041d181302151804211813293031130190021905d002192631071410041518130934132b34103130040c1813092614303130132b14143413120e0f0a272726311326100b0f123134110f1413100f0b09361618103332312c31311312110b102706130c34103013100b0f0e149c8ee9f2aa8901190c2f332f2f2e0b330b02d6c4e28cab9ca501c91802d6c590bef1cca50119122c112f2b2f2e0024182b2b31120a2ca6840a180c1918120e08181233332c040c18123334000c182c14122c2a2c2b132b2a13122a2c2a2c121110071312070b0a040c1812140b342e2f0c130b34342c3413120e0c111006300f0f2c330f0e0b0a310b0a02d6c4e28cab9ca502190c320b0f1613130b0a100701a2b29d9dee8307190c0a27332c070b100e149c8ba18aba870d190c149c8ba18aba89091902d6c4e28cab9ca10d190c0701a2b29d9dee8303190c01a2b29d9dee8309190c3007110e0007190c07112c272c3312112c1212130b0b121607071427132712130b100a06011704170c0a11112f332f110f1107060aeffbe880a1091901a2b29d9dee810d190c01a2b29d9dee81091901a2b29d9dee811219149c8ba18aba830d190c05173082cbd684f09dc10c190c1112110f061711001218260c11120e0c0a1812120a130e121413120f121110149c8ba18aba830318332e313082cbd684f09c8d0118312f131002d6c4e28cab9ca102183082cbd684f09cf903180f0f0f0f0e0701a2b29d9dee81111801a2b29d9dee814218149c8ba18aba8961180c0b07172b322a12060f180919038001fe180f06120e071a0186182b27149c8ba18aba81061802d6c4e28cab9c81091827262a040a1832000818263332273082cbd684f09c810118341413273082cbd684f09c810118261211103c6118333082
              else
                if i < 30 then
                  0x29a18132f0b1313130c133311130b133211130f32111307100900031941a00519073230342f0b112c132c0b2c0b0709005c18331212110b2b2911102b0b322b1011090f130c110047180046183129330c123114103430090b0712110c090c120914292927111607131307090b04ff800319142907113330110f2cdcb003190912331212110b292933333432110c0bbc031901170f50ac031904ff8003190c1213131312110b3110090b30110f0712091309000187180b121313131312110c1313130b100190031927273333321110149c8ba18abab539180236186e27183082cbd684f0a7d7031831149c8ba18abac12618140831180498221811100f240319273210100f1309133207300f13071313320f271313300f13130b240319019003192912100f101210100f149c8ba18abba50718149c8ba18abba50a1804a80519149c8ba18abba50b18048839182912102733300b2b320c149c8ba18abba505183029273312103082cbd684f0c0b1011830130f140934322b09090f1414290c143014091414290b3409091429293314340b141614163307110a0e0117113427340c63f8a2f19106fd1811120b0406181205d002191312600219332913123312110e070e0b0b07100f01a2b29d9dee810e18000d180e100f0c110b140b0713070b0e090001a3180001a2182f2e2f13130e072b272f2b07110e08f402192727272f1110004f181802192f143410110c2b132e272b27130c3232312e342c2e342711100f3212070b2c2e2b2c12072e0b132c2e0b27130b2e071201a01c182e3327132e33270b1211272b2e27112b2b2e27112b271114342711100f090601172e272731100f2e0e3114340e0706182a18120f14140e110c0b2711102712060ce0021913110e0c029402190002b31807c00a191331130f1230120f14060627140f0f14140c0e0b09332f3114310f0e070631313027270616291231333130112932111134100e0f0c322f3134290f0c072c29292c272f33110c0706330c120f27330c291313261326130f1027322c110f10323231101310141414100f09040219041018116002190e0818001218361818110c0219272c340f3614181112122f29292c2c1211600219122f27262c0f0f272c140f11100e0b2e2b3107121034110e06111212102b110e090001da18112e290e1106132e0912071227131227141306332e27302e2e1326101212121127092709090bd002191414100e0b0f0c3130273333300f27322f26263231343431300b09273334062709122729261334120b0f0c2c2b31070b1210320b0c0632320b0b1210310b0c09312b07061209300912063312120b0933312b132b0912019003a418070609120b120404181313133013120c0f0e000219110e130e0b07090b110e1133312b290e3214142b34340e070631100e
                else
                  0x1133333233322733132633322d8004891814272607260e272632340f141110090d0b0002a41801f609182f3131302f01f607182f333031302b330bc001182b302f2e0701f00a180f2b270ba20318140f332f271327332f272f31272f2e100600261801f009180f0ba20318130f332f323231072b332f312f2e1027100b2f272f3327332e2e2713272e2733343211102b2731343127272727273112005d18332e272e312d8001192e005518272b2b3327321110060aeffbe880c5038618312b2b330b32063023180f33312731333102bb8002f6182f3105d002f31821e002f218273131332f322b10337ca22618120ba625180f33263333342727270b32332727332b3126263331120f3333343427270b323334322b2714322731140f0e090d0a1e121933322b2a03c8e7f08005180733333332331401902018302b33331207332b302b333131300589c3d9a0860b1807303333320a2a2a142b3407060f0e01a41619332a27322a312727262b27060f100e01891801a4161906a416190c01f81808881619332726272f2b331412112d80011902cfd0161904ba01951827262b1411100e0933100f3110340f0b140f13330f0b090e312b2b1110070015182b272f0f272b1106332f2f3132131012302f14110b093312093212090727272f092927120626130733070734071314132f14130f26271209061314131213312f0912332f102f0714062f340734062f2f141414090b0e0a362a180f093643180f3645180f019001192613070734131414131109149c8ba18ac0a50f191433271114062a3411141109100f11272a3410261110120930322a12070014183211330606272a34101202d6c4e28cabd9c10e1927262b06122a1212130913121209142a341207130612061306131012090b0b0a0714060290061831301407340614029002181312141616140c98011814090f0e0d0c30302f312c01a2b29d9deea519180b0aeffbe880a1021901a2b29d9deea503190a0e0963f8a2f19706193609181001a2b29d9dee8f041905d0031929323110321302d6c4e28caba085051929293309100f0e070117021733322f29292f0c0e0b2f0c2e2c2e0910149c8ba18fb3b10619000619323232090f3082cbd688acf9810619090c090f0e0b0731100f291234090f0e0b0707ddf7b79103190a63f8a2efa303190a3311100912090c0b0aeffbe880a903190a0703170607ddf7b7910619061708170d538a8cf1011907ddf7b79102190a2f2f2e311330310c0e0b070001193131300e0f0c0e0c1234140c070f0b63f8a2efa301190a090003192732113411100f322c32333231100731100c2c121332072b2710120a0f31100c2c2b112b11100701a2b29d9dee8f02b9180f04fd90031907272c100a0b2b2727312f2f2f33133307100c2c3233323231100f180319
      else
        if i < 46 then
          if i < 38 then
            if i < 34 then
              if i < 32 then
                0x2b111210291338a004190c0c0b122c2c290b0003193429302e090c2c0b2c2e322b3233302e122e33110b2e2c1209090b0b0003191429290b3134292e2b140c0f0706000b1931303331100f0e30302f31270010183333323106273231004b182632303226312f0929262729003e183326100f29261010340f110e0b0002a118261330090b0e0217322929312e2732260e31100b00028d18341333320b3333322b13090294028118271327120b34092633321429100b0e0f0c029001ee182f12272713060cd461180f271310130bc45318130f0c090b0424180f0e0e18004418360188180f36018a180f0c27120613142c1011360189180f36019d180f262c310b33310733310c273132130910333126290bd61218110b13133201fe0a1801fc0d180bd610181109b004192b3138a00419290c1229140b2b27290b0c090c323311100f33312731140c29070611113014091412140c0b110b2712110b11103213073233070606130c0b27313333261110130626333307142726141013123130320c2b0614121309300b0b120c29070633071413120c2912072b070629321431130b27263227120b1214130c2913111033311134273000031934140c09090b0c1200031909340706029002182b070614000319140290031826140b1416160b0c980118140c0f0e0d130f0c0e0907273126103209333310310e100f0e0d110d1310130d0e0906332a3231332a0e0d1031302a3333100e2d312b31320a2b2d1100301833312b2d320b0e1418110a000618332d122b331231122b130a332d1233121133312b312b2d13311312100f333231360818102b323211102a0e0a2b0d100f2f312e0d32122e3232310b04f68004831838a006ba18312d2f122d8001192e0d2d142f2e2d2e33110b0a332e31342e100d05d006a1182b0d3234142d11100f0bd20b1811100d2e111003e0069018302d11123111331210100d100e10110f060907000f180e11321114340e300f0912332e313001a2b29d9defc105ec181010332e09323131293016332e12149c8ba18ac3b105dd18333130132e2e3332090f07312930271803941806d401d2183606183133323127073431300f0e302e07333027002418342e302e2731090001b7182913333233303227313329303401aa18029401a918273233340730273434273427292e0f0631302f2e2f2e312f2f332f2f2e30070aeffbe880c502ca1806332e2732273333333231312f26332e3226272f31007218322626323213323332143331100aeffbe880c504df18001e180c4b18312e3226042d18310041182f2f2e2d8004d2183336461831019004ce1805d004cd183227272727260f27260f0e2218310e2731272612323131263113121232331232310e273207c004aa18122707272603c20e18123432130e2627260f1314143312
              else
                if i < 33 then
                  0x713120e09121312101313040618131313132e1413120d0f0801170f3331322a100b0b070b0a0e0a090e0e340e140d34140e27132e333233142e1412103030292e092b273029302b27302e113233322b2e2b272d342e33273332271010301407290e34293430271014140927141027141430102e0e331214101014131414120b07cef9c5011907cef9c50519011705170617083616180f3614180f2c2b31300f312b360818312b333332312b343431300e0d0900049d1800049c1831332c0f0b0e0d33342c11100b36081811323234320b11140c0b11100d090763f8a2efa10419333082cbd684f4b88108180b10090d0004192d2d09120c0f0aeffbe880a104190e0d1101a2b29d9dee8104190005190e2c13130e0d090b071233121211100003db180003da18322e0d130d141211131313120b0c0907360618113605181132110e343211100f071012111110070f0e006618130b12331231100e330e0e1310123414120e070f09000219110b1410100b09000419000419292900051834321100038e18331212112e27341434130b10311012092b2b130e120938a00519332b2f340e2b2b292b1012330f2f2b2b330e0f09300c181134091121e00119111433323004181134142911321410070c0d0600019e1863f8a2efa10419333332312f332f2e0601f008180f0ba20318332f332f2733312f2e100aeffbe880a104192e3226040b18110010182f2f2e27360f1811132732162614163312112627272e16141110090d0c110e072e2e27300f33302f322f27302e2e340f1106090013181331100f09000d183331302f0701b001ed181233123231300f08c401e518273031149c8ba18aba8104193230292927002f182731300f06312906040d181000121832323231000d183616181027342631272726333231102727293402d6c4e28cab9c81041933332727292634333082cbd684f09c8104192629100f0e20031901a2b29d9dee810419262e31332e062e06332e12149c8ba18aba8104192e103226272727322630310e090f0c63f8a2efa10419002318312f3131320701f00a180f0ba20318130f332f2c2c34332c2f2e10000419343210110c2c27273333321110272731331233332e312733121231130c162e34272e321110060aeffbe880a10419312c2c33333206302c180f00151807d232182f122c0f072c322727322731102f272f2f27131227140f0f2f1206337ca21f18120ba61e180f333334272626162c32272727332c0389e0011933120f000419263434302c272c142714272726140f0e090d0b01170a538a8cf10519121131070c0b18711833131333120c140c272c14270b11090e01171430130b09330912140b09110c0e01a2b29d9ebe8503a518149c8ba18fb6a503a4181029132c2b290b0c0f0e2f2b2b0f0e130b0f0b0f0e09
                else
                  0x8fcac2829407190d2d2d293c091809323231104c8fcac286d410190f2407193210100f3333122b292b09122b13092b090d2d09120b29130d292d100f2b13122b2d1413070190071909c1f6d58dc5c0071901a1e0c1e3cc8bb0131911080e0a07170c000719312b2b2a31100f3808192b2a0712300b0a1402900218141214029002182b0a0a31100c98011812070f0e0d12272f2e110901a1e0c1e3cc8bb00b191108360718112dda8003190f340e112e0f0e11100d0d10300f300f0b090709c1f6d58dbe800b19100800251830142f0b11073030302f110727120f270711320f100f142f110b092b3030333029302f01a1e0c1e3cc8bb00c1911080e0d01f01b180b4ee644180b001b18271211381618141110272e2e270927342e2d2d03bb838401182907120b0f361d18101211333211323101fc011831132ca6fa1d181134041803bb80f81a183103bb82f4181812092d01fc01182d29070b1013330b292b2b32312b130907320b100f0a14090e0d130d090001811800018018333309007c18140d09110a0b0002b0182e2e2e10110d360d181132110a1309291112331211140a09141411100f07120e0a120e102e0a2e3012120e1210131313120d0f07302e070f0d0003f21827111034311010070f0b131313122ca68001a1182d332d332b142e2d342e2d0b070f0a01170e03170d0b070b0b070b2d0b070b0a1036081811019003c1181433331211142d1411100f093110100f0b091312120d121013131312090f0733120730320733322e07163407333012131207320d332733122e0d071216040418131313341312090f0b3211091211132d11090b070b120913130b09100001ca18040e18110e051800111836181811331236151811332b073312292d332b12112d3429070d34270b14271411100f0a0b0713120d0f2d2b0a0a2f130f0710090b0a13131209073333090b3231302727110b0a27293327091201a1e0c1e3c995e4021816dfc68993dcbec002180b0b0b16dfc68993dcbec001180b0a110d0e13130e0d10070e110d1213121211100417121211100517110909111013330d090b0d09110d11291310091409100b0a0617110d14140d0911100d1209c1f6d58db2b001ad18140a1414140a14120a140d121010120911073310090b0734290b2b090b07100a0e07130e0d070b0912102912310914100b07271110071713100b2b110d10100b0730121130270e1430070b090e2d3232332733100817110b09170d0a170b1711103029292b2727272b12006e180c17110a2912290d11070e130e0e0d100ba05d180e2b120e070e120a0ba21618120e0e12070ba23a180e0709122b342a1434330912131312072909120707120a1407270e123112090709c1f6d58db0c01f1810131007120712122e13091434132b14342e113434310e1212
            else
              if i < 36 then
                if i < 35 then
                  0x8001190589cba7e48001190589cba7e4b001192e2e0b4eec031804f6b6031811330b1814182a2a3311100d03e0011916c0011921e00119333333120f01a1e0c1e3c98ee0011916dfc68993e0c1e00319300f0d0e0c090703bb96a00119082832113411100e092d8001192d2d2c302830281012090f03d8c001192c32321309342d310c980118332c0290021828130c9801183214090f0e070b4ee604182e322e30322e2d0f2e2d0f10072d31102d100f13121133321133121107094ee606182e3131302e30302e2d0f2d31102d100f09c1f6d58da9e0011932111010110f09072eb3a8e8a40119080c0b03c8f2f9c80119082dbac0051933302d03c4a6b006192c0c2d0e0f31310e100e100f0589cba7e48001190589cba7e4b001194c8fcac289b00119080907000d181233323110302c2c08101109321111102c2e0c12094c8fcac2808001194c8fcac287c0011909c1f6d58dcbc0011908070d0804192eb3a8e88001192e2d32340f1132121107131212110f133013140f1312331107093230102e2d303234300f11071333121107142e2e2d2d14140711090589cba7e48001190589cba7e4b001194c8fcac289b00119080c0b0a01170601a1e0c1e3caa180048f1816dfc68993e5a8800b190e10070e0e100f0d080001193030302f310b09c1f6d58dc9d003fd18333332110a09c1f6d58dc9d003f71801a1e0c1e3cc8bb00c1911080e0701172f2e2831272e282813132f1307100d321211073232272e14142807111113132e13122f11070d0b0a2a3332112f1108333308121211070e0d00071912110d0d12021711072b0d110a13131211070b0a0b13070d2d3333272f3432110b3112141434110b0a0589cba7e4b0038f184c8fcac2829407190d09c1f6d58dadc0038c1801a1e0c1e3cacc900d190f1011120a131211120a1312111232120d0a12110d120a33120f0d11120d14120f131313131207080e090e0908100f11070d03170b041705170e0f33123333320f0b1210100f2d1112081033100f000c18310d142e330d080b09070f0d0b0930302d110b132f0d0b102d120071182f10320d0b09072d110b082e2d2d2d2d130b322e0b13310f2d2d1332142d0b08100907001318330f0f0d0907132f2d100730310f33100f0d092dda8606180f10310f273033300f0d083029300f2912111431090d07302f2f310d073312272d30322f0d1109132d2f09072d303033302d302f01a1e0c1e3cc8bb00f1911080e0b061700071913310731073407090d29273427290d323332312d2d3333130d070d090b00731833292b32142d340b3332303234091107332b302d2b2f2d34142d3034322d2b110733273312332b332b2d30340b0b320b3032320d11090b09132913320d0b07333211273231310d09330d09332d340f300d110b333107310b094c
                else
                  0x834273406270814000119132d292d2909260926270e2d272d27060e0d0f2d130927290e2f13340d2d1408120423180233180434180015181301a1e0c1e3c8c080061801a1e0c1e3c8c0800a1801a1e0c1e3c8c080111816dfc68993d7a0801a1803c8e7f08411180430181300281803c8e7f08411180417180025181303c8e7f0840218090f0908021c18042e18133411312634090f09041318131416dfc68993d7a0800118141301a1e0c1e3c8c0800b182e2e31342629063404f7861518110d04181813111416dfc68993d7a080031816dfc68993d7a0800d182611000a181316dfc68993d7a0800818312631312729111416dfc68993d7a08002182f34340f0d1312011703bb96a0161916173d170503c8f2f9c001e31803c8f2f9c005b9182eb3a8e8a40119080c092caac005b41803c8f2f9c005b3182eb3a8e8a40119080c0a268a88800219360c180e0003ce180589cba7e48005aa180589cba7e48009194c8fcac289b00119080e0003c8180589cba7e48005a4180589cba7e4800b194c8fcac289b00119080d0c0703bb96a0028d180903c8f2f9c6039b18090002a4180e3f182e0b0058183331302f0b0e3d180e0a001a18684e18333331302f0e00121868461830323333312f0b0190039d18132e2e33112e2b300f00019918323134342f2b2b330e2b2e342b188026182b2b332f100a1331302f2b31302b31302f0a2b310bd60318302b3301a1e0c1e3c8c08004ca182b342a32323232323231300f0e3801c618102f312b30302f310a3210302f3130000f183333310b302f0f32302b38a002c3180f2b32312f2b2f2b003f182b2b31320a3101f6071810333133323031102f2ca6b0091801f0271830330a301318302b32330016183101f204182b30322b01f21018100c98141831300718302a33333253ae0c18313231331034333231343330332b2b2b2a100f0e0d4001a9184c8fcac281f0011909c1f6d58d93a00119332e0b001d182b120a02b0019918000f180ba02b182e0dce0197180014183303be93ae2818320010184ee626182e312e2a09c1f6d58db0c0151810332a33342e332e33120dce01821832303131313033324ee614182e5ca8791801a1e0c1e3c9ddc00119142a13322a2a312b333230312a142a30340e0d0f090c313031300b0bd605182f3233300b32333231313132313231313434302f0e0d30101801f2111801f22d180ba638180f13320b0a301c182f323134342f2b0b330012183332000f180ba624182f0c98161830300a182f312a2b332f332f33122f2a312f333430302f322a332b2f2a33312f2f3334120e0d0c32303332303032110d32300b32303034110d0c0e09c1f6d58dc0a001191301fc091832320a0b340c0d0a0b2a3211100b140d0b0b0d130b029001180b02900118340b0a100f0e2eb3a8e8
              else
                if i < 37 then
                  0x121831320d292733540f19332733038010193332011702170d4c8ef7e9898007190f110f09c1f6d58d8880061809c1f6d58d8880071801a1e0c1e3c8c08009183332323109c1eefaf6fcf407192f26310f0582d405190f16dfc68993d7a080011831134ef4071904f7b407190d1027263301170d01a1e0c1e3c8c08002183311110d312d33324c8ef7e9898004190f09c1f6d58d88802e1833320d32083232323327272932323203170f0f34332d332632340d332f2d260f323227340f0f272626342f0d4c8ef7e8ba8c0d1809c1eefaf285f6121811140f0f33342f0d01a1e0c1e3c8c080031816dfc68993d7a0800818342d0f29260f332d123316dfc68993d7a080021832330d11100117123334020719040b19040d19001f180c1019114c8fcac2808006184c8fcac2808008184c8fcac280801a1809c1f6d58d888001d21803bafc8401d1180c10191103bafc8401ce180c101911333232270f2f2e32340e320e14340d0908040f19110f130f0e323131343133090f330f0e3231320f3131130e313432143233070003191a0e190e271112330d07340d0932340e2711340d27130d110f4f800e19142727130909090712000319332d01a1e0c289d194800319340727070e142911000319000319680e192727112d1412060004190005191a0e194f800e1904f6f80e190010192734132d130e142e340a192e1112011711270003191a0e19270e11122f27110f2932320f1127262f34130e02170d03172e063433340e29311434342731333107290d312907093413062727310f29140e1114110d2611113314110933132e11680e1933331114120806170a170d170e1710171007062613114f800d19142913062e111200011929070001191a0c19680c192611141231292d33273331091107330e0719332d1131342e29343434070601170217120f11330f0e131313000a191314110d2626130009192f340d2614132614130c01190e05193805190e081938081914360b1911011709c1f6d58d88801018330d021703170f320d0d0f0d330f330d0f0e0c0a19110f0d320f0d0f0e330633011701a1e0c1e3c8c0800918021716dfc68993ebd3fe0118270e2d291314b4d60619123606191101a1e0c1e3cb88c4011902c8c4011914b4d6051912273413130e16dfc68993d7a08001180e112e3316dfc68993d7a08001180916dfc68993d7a080011827110d01a1e0c1e3c8c08016180f0d0e2733340827290e2d260d2e2d33290f260d2d110d0f2d2d0e16dfc68993d7a08001182e111209c1f6d58d88800119011716dfc68993d7a0b40918340818340b181301a1e0c1e3c8c080041816dfc68993d7a080071816dfc68993d7a0b4051804f7ae021913342927131416dfc68993dc96fa021904f6fa021913121127262706272f340927260726142d3329
                else
                  0x291310302d33270d293029100907162933330f07160913330e343334071209272713142933290733272933143314090f0f0e144c8ef7e9d7c0021902bdb8051913e6d005194c8ef7e9d7d80c1909c1eefafbf3800c1927141006041519043d18132f13120ba40c190ba614194ef616190d09340e142907342614340714273233090606291426140d130f0d090d0f0e2727261327261209262609144c8ef7e9d7c0021902bdb8051913e6d005194c8ef7e9d7d80c1909c1eefafbf3800c192633121214101108142eb3a8e88008181332300ba612190d03c8e7fccc0a192eb2c7859012190f03c8e7fc980b190e01170589cba7e48015184c8fcac280802818310f072712120f0809120f072731100f08062eb2c783ae09190e01f20919333207060589c3debbc802190f0bd40919313134341050dc091909c1eefaf6fcf411190f0ba409190589c3deb0a802194c8ef7e8baa011190e01f209190ba611190d2eb2c783ae08192eb2c783a201190589c3deb0a610190e0589cba7e48001190117041706170d001018330f2e1109001818142e2f2e340046182f13121101172732272632110912122712111312121102171133006018113412090800401812003e18003d18000e19043b180e13130612270c34181211330f0e2f332e340f2e3307310e27310f27342e2714341306131212112f2e3445ec1e1903e6801e19140f1309040e19000718272912142f131233141211330f312929343333330f0f0ba00a180f0f06330ba006180f0f063314140f0e08102727262612112e1212110589c3deb0a602190f0589c3deb0a60b190e4c8fcac280800e183107063001190f3128313209c1eefaf6fcf40b190f01174c8ef7e8baa00b190e09c1eefaf6fcf40b190f09c1f6d58d8880061801a1e0c1e3c8c080081831090801f007180f26310f01a1e0c1e3c8c0800218311309c1eefaf286f402190f09c1eefaf286f40b190e10330f333209c1f6d58d93a40d180ba40c184eec42181109c1f6d58d88801d1827272e33040919260f2e1208273434040919340409191334121313130409191434124eec251804f6b624181101f01b180ba01b18140f01a1e0c1e3c8c080041801a1e0c1e3c8c0800c1816dfc68993d7a0800e18310f2734330f07260ba008180f310f0f3101a1e0c1e3c8c080031827333131140f310f3416dfc68993d7a080011834110e100589cba7e4804e1832310729333207312f2d131633070611324c8ef7e9898008190f33070611332d0f092726330d320d50fc04190d320d3131334c8ef7e98980081909c1eefaf6fcf408190f0804f7b408190d33262633070804f6d408190d33323150f401190d31080d140d2d2832263132313431341309c1eefaf6fcf408190f10011704170e0bda03190d0589c3debbc607190f4c8fcac28080
          else
            if i < 42 then
              if i < 40 then
                if i < 39 then
                  0x190d0003a3182eb2c7878002192dc405190589c3dec6e80c191313313131131210092eb2c7859e0c190589c3debbc614190f005e182f2f0d31092eb2c7859205190f4cbdfdb5a9a27a180e000389182eb2c7878002192dc405190589c3dec6e80c192d2d0e342e3401a2acd181bbc5c001b8180e321110072eb2c787820c1901a1e0c1e3c8c0800318092d132d130914092d0907100002eb1831311112090004e11832321211073129311209c1f6d8c8848002db182d29333312070002d4182eb2c7878002192dc405190589c3dec6e80c192727312927040f1813130c1419113413040a18132713040818131327342f0d2927131210062eb2c783ae0c192eb2c783a205190589c3deb0a614190e2eb2c7859205190f0002ad1809c1faa1b0a1c405193409c1eefb80e98005192d11100e0589c3deb48805190e323212103032144c8ef7e9d7c0021914341011072eb2c7859205190f0005190bd80c194f8014190d0e00028f182eb2c7878002192dc405190589c3dec6e80c19070042182d0e143211100603c8e7fc9c02192eb2c783ae0c190e0001ff180001fe182eb2c7878002192dc405190589c3dec6e80c1903c8ece6b001d5181112162689a2f003f218131311111312100d0001ed182eb2c78780021907d205192dc405192eb2c787820c190589c3dec6e80c19181419000718273312142613126014191412111814191313040b181311130414190c14190406181311131314311312100901170f0d070726122f0f0d0d130d1312110c0d18121204051812091234091309123309091211100f0e0d072d271211094c8fcac28080019b181209273227291227271211060d1211130014192e1311090ba002194f8403190ba40c194f840c194ef4141904f7b414190d102e310d32333231272f110e2f330f0d072d310e31333232323133333131333207090589c3deb0a614192e3333333327322712090f2727333250f40c1904f7b414190d0d270e07162d07140e2d27340911063327262727264c8ef7e8ba9805194c8ef7e8baa01419340e041418070726124ef014190416182726272f2e29121413260ba412181304111813131303daf80c1903db8014191dd294141927262933142f2e040b18130d0d0d2f130d13142d34131211100014192732090601f20c190ba614190d33323030302d33090d090f0e3029290e1210290910124c8ef7e9898405190f323ad00518330e2932320e340932130745f4051944840c1903db8014192713102713300d09273429272d073333091233301213270d0f00321814144c8ef7e9d7c0021914271327100912102d291007103330270f000c19322d4c8ef7e9d7e40c190f102d33270589c3debbc805194c8ef7e9898405190f3313333401a2acd0dbb0fcca4c18343334331333100e332709271332330927
                else
                  0xd58d8880021829320fb0141900021916dfc68993d7a08001182712310f09c1f6d58d88801118323232072716e987f88ebeeb9401182916e987f88ec888b4161904f68016192f283326133209c1eefae7cb960d181116dfc68993d7a080011833332f333216dfc68993d7a080051833272f2f3211100e323130332f320909c1f6d58d888041180801a1e0c1e3c8c0803f180f330f12070f80021900021931340909313432070f27320f330f310f12090f32070f120909c1f6d58d88801f1808320f29310f090709c1f6d58d888016180800731833271414270f006c1831311111312f30112731113012064c8fcac2808015184c8fcac280801f1809c1f6d58d88805b183333313327262631303427340634143008090f04061811360618112933120708111000291814d00219130600251801878002190190021934341312001e18130190021914141312060711101226131312332f2727090f0933140f062f341312290f34132727130901878002191414508017193033091405d00219120801a1e0c1e3c8c08001183133123001a1e0c1e3c8c0800a1826313026301409113012292716dfc68993d7a08002183130120f300d181109c1f6d58d8880041801a1e0c1e3c8c0800518000219322f12113316dfc68993d7a0800118331212111009c1eefaf0ecd817190598900f19141101a2acd0dbb0e490171901a1e0c1e3c992cc0f1901a1e0c1e3c8c080071816dfc68993d7a0800a184c8ef7e8a490171952cc0f190908300a181109c1f2c3d8dcd8171903c8ed88900f19091109c1eefaf0eae81719058cf00f1916dfc68993d7a0800218261411100e0d330c01af180c0319300519002918300d1901f015190d2eb3a8e88008182eb3a8e88024182eb3a8e88073180589cba7e48001194eec711804f6b00119300d1901f015190d3211264eec06193303c8ece6b60d18112ca680081903bafc820919330e2f261227262f2f2e4eec06191414111009080c0183183007190d004e182f2d342d1110094cbdfdb5a9a2121807062688d690031903c8e7fc980d190e2688d690031903c8e7fc980d190e09c78098ebb8a413183230273027342710110903bb87a801190bd80d190ba615194f8015190d1029091210291333312929101209c1f6d8c884881d18312d331129313130333332290d290d29112f293129141007060bd80d194f8015190d0903c8e7fc9803192eb2c783a20d190e0801172eb3a8e8802f1803c8e7fc9806192eb2c783a015190e332f2e300700141832333232311006272f2e112eb2c6ff9403191326310f4c8ef7e8baa406190f0e10092eb2c7859206190f1031070589c3debbc806190f062929104c8ef7e9898015190f2eb2c783a206190589c3deb0a615190e08300a190d0317041706170d1715170c00051901fe0c190ba614
              else
                if i < 41 then
                  0x18051918031913019001aa1813342f2f13341211090801a0180f800519331030342965a005190005193327330f1801931865a00519272601f0071810272610101034100f11080d09c1f6d58d8880021828273608183109c1eefb85de941a1909c1eefae7d0b20419323116dfc68993d7a080011827343431300f0589cba7e4803c1830322907313031293031293132100262183031293327291208290630323332262931321032323127261310323131093233323231341310083b1827311413080f09c1f6d58d88800218282711a611190589c3dec79a161932313333323009c1f6d58d8880131828270589c3deacce10190589c3deb29214193231131133283270c005194c8ef7e8c5a41519113329323330040f18141301a1e0c1e3c8c080041801a1e0c1e3c8c080071816dfc68993d7a080091803c8e7f084061813090804081813300913301316dfc68993d7a08001181413120f0d0e03170c33121203c8e7fbac028b18002c182eb2c6ff9003c9180e2eb3a8e88009182eb3a8e88028180589cba7e48001fb184cbdfd88ff9201fa180589c3de97f603cf180e09c78098eb9ff801f7184c8ef7e791c003d5180e0f001c18141110074cbdfd88ff920a18080912110f29092911100709c78098eb9ff0021900021909c78098eb9ff40218121130091129070f080603c8e7fbac02aa180e0589c3de97f801f0180002d2180589c3de97f604ba184c8ef7e791c004b9180e090589c3de97f604b6180e0e333232293210142e1410110733310f0933090f072e330e071032310589c3de97f801cc180002ae184c8ef7e791c00496180e0f0002aa183370c0021912100589c3de97f801c2180002a4184c8ef7e791c0048c180e0609c783e58e8bf002190002193131300f0e0802191802192f32142e2e103107002118323232101414141011061212314c8ef7e791c4019e18110e100048180380021910f002190c0219323313122e262f3214140e10092612070e1132123109c1eefae7cc9402e9180e100607100589c3de97f602e0180e32310965a00219332e2f072e2e270932332e270f090914340f110665a0021933122f3309c1eefae7cc9402d2182e262f342f14140e11103029323130310f33321210060001a8183333322930113370c002191210091229131112272730113133121030271334302727133411060589c3de97f82118000183184c8ef7e791c002a9180e0801a1e0c1e3c8c080031828062701171132312f104c8fcac2808010182926293327333127292f2734140811100589c3de97f602a3180e0589cba7e48037183332072732263113312f0709025418330452183334342f26262f32082927271367900f19133226330f0fb00f193367900f194ee00f193231332f67900f1929290633069ee00f19143234140f081009c1f6
                else
                  0x130c27100f132d2f07100f10102c100f13273310342d33300f2f2c0c0712060809192d300c321210322c3333320733272710120f1648181647184c461833332710300f3206142e132f02172d071203170401c7180c0c2f0712001d180401c0182d07120c0919300919322c0f2c33342e2733121210330c2f133333072d1413122e1314330727340e019c1834273307271414120609bc0419320e07063643180c121001a016182610120f330706330f33330f06340627060c141314130f141330300f1314302f2d13120809191809192613100f045f182d13302726130f0c1027102d0e01f009190d261030130f124ee042182734140d0004190589c3de96800418270589c3de9680031827342f070627340d0589c3de96800a18344f902f182f272e340d14143004f680041904f6800419320d1614140d0e0d0004190004190004190d262e2e30270e0f2e2e2e0f0d32322e0d2e2e142f0d342d0f0e320e140d0d140c11122f302f27131203c8f2f9c002ce18000f180589c3de97f004df1833320e14340e0d0f092e332e2d1036051811293211143411100f070d100f09100f1113100f09072eb2c6ff9225180e090004b6184c8ef7e791c061180e0e320f073332112e0910110004a8180013184c8ef7e791c4251809c1eefae7cc9432180e0703c8e7fbac04a21803c8e7fbac0d180e2f110e273309330f0f130e102e0e2710290727270e11101834180033182730300e110f07100f0931313130071329130f12070003f11830120f13101227120713121212130f1409144c8ef7e791c002181409341609c1eefae7cbd8021816140f070e0d062688d5f403d118263031333331100f0e2f2f2e310700181814340e11061309c1eefae7d3e008180e100003b8180003b7183212112f124c8ef7e792dc021832061409c1eefae7d1d8011812110e090d03bafcb21b18310f0f09100e0117111313131109320911021711340613121211090e0d2688d5f4038b1803c8e7fbac13180e000388180021180589c3de97f64b180e03c8e7fbac0384182726340f113326263333330f10261129290626093309c1eefae7cb96051811311229321411100e0002e418302f072f320f07062f260f1209001218131301878005191334272f30122f2f2710130f1413122727062f12123213090002ba1810092f2f2f09132f33121411292732060706141129071111300519111106e2a0051901f00519140f11142914100e0d0803bafcb202921803c8f2f9c0018d1831300f0014182f3130060730312f071027310f047a182f3427101106090c01f6182f3110090c01f1182f293110072927092710310f3329110c01e118270f11100608000b183333323109333233333231073231093331090700321832322729293030342f1106333332312700131833333231062732
            else
              if i < 44 then
                if i < 43 then
                  0xc00291932130c0a17111013111110181419330d1112161814191403dab02919141313130190181913120e0f312c330d34310c070e0627342c340e110c0e0613342e323334130c14332c342c33310e16dfcb92d7b0c98026192c0e060710332726040a18330d2c262c2d2c3333342d133212038bd02419341438051911011726300d02172d1233060c121111101233312f273414130c2c32111110141032272f272626101026300d260e021914121304081813101301171013130f1312132d2e312c31310e360918102e323332312c0d0e0c0c0e100f302e2d0002fc18122d2d2d300e0c0e69182e322e2c3434323431100f2f2e2d330e320c007518333330102f33302c332d32330e0002d31814340c0d2d2c2f0c342f34320e11072e0e110d4ee603180d130e0e0d0c130f0e0f0c0f140e110d0c0d0c13130f0e072e332e2d2732333231272e32123133313331333207102d312c0117323110333111102e312c3232322d3130123133322e2c342c112e3332141110070f00141932272d272c2d2f07300d2e2c343327322e34272710271332332e100f3030122713132c13271313272d2e2f270c1404051813142e302f131211060217120d0d0c0f130d0c340f140d0c110d110f0c051706170c0d0d0c110c12111313110d0c0f3406130f14132d130f141312110f111313141310110f070f0d0c0e071701f604183032102d302f332c1130343333302f070b170c44180c17100f3313332732102d2d2c2c101034100f11060d170d27100f0d0c00111932332d26263312038023183412330c0589c3d9a08002180734272c0707342611101c1a18002b18041119132d2c0406181326301314301312110f1309c1eefaf2d4d01c192626300f17262630120f14101713040818142f1312300f121313131312110e1117083233302e101233340294081802841d181011040c1810130c0732361a181011320c01170e12110c121111130c110e102e1427330c07c809180e0217130c0290011814029001180c13110e100f330c1112142d110f1212110117100e0d100f000a19120d13131312110733132f0d0e0700551831300e0c6a182731100d13131211100413190c13190c5e18332d33124ee00e192e2734272e2d100f08501807320e0e07120d33120f0ba00e190e2e3333270f2d006e18041c182733143312272d2732100f2d140e0e2d2d140e2d0e2e0d0f2e3434071106000e1910100e072d310d2d0e0706322e26110d10301012122e142e2e2e110d0f01f00e1901f00e190ba00e19132f30120e333312310611123127111214130e01901319060e12312f27273106310f141312100f141603170f14140f140e0d0c01171112102d32342c272731333201171132272d011710100f131313120734140e0707320e2e32100c1312100c0919300919132c
                else
                  0x122117102217110e082417093233102f000819333033320f0e0d30300e0f2f11300e2f122f12018004190fbd8002192f0e0d32323201172d3232332d00081913121132110d301232333232310e33320d0d0c131201170c303301a580301927301201900719330c12019007191403dab03019131307c0071913120e0f313130273032342f100d340f0d0c13121211100002ff18332f100c0002fa1833132c100f002e192d130c1007cc2e1912110c3319162f2f12110002e6180002e5180d0f100e120d04f68602180d0e0d0c0f310f100d100d0c0e043319130d0d0d0c1008120c0d0d0c0e0f0e312f100c320d300c0d0e01a1e0c289d194b00519332e13100f0801170f00049e1813332e0f100d0002a61800051911303208003d1802c8c02718282833100f0c0002981800029718323131112d2e100811102810313212301132322810110e2eb2c6b08c2b1933323102171331130c01a0091814133232322d323114313131142e141413100f074c8fcac28086191907270f100d100f0d332f33122f300f2f0d070e002e190008182f100e07272f310e2e32272e2f310e30080d0017182f30123131100e0713270e100e1007300f302f302d110e2f101218331914341011080c3130312f332f33300d00018e183233333130323114310c3134113131343134302f070f110d100d0c07110f13070d130d0c10082f2d2f2f2d10073111112f272f2f271110080c2f12110732122f27121108332712282f2c122f1233271211100e031704170c068c02a818320e270e0d0c1112120c1407110e32312c312812312e2d3334320732270c13183212273228320728272c27273227273332270727273231100f312e0e2d2f3113130e0c0001831813330c130f130d0f0e102c0e10330d0d0c0f100d31100e0d0e0c0e100f0001c7183030122e340c2c1432300c2e300f1107000519001919140e110433191227272713121211101313070e103331100f131332100f0053180c33190f332d2f33321007002e19272f0e2727270f11100712103001a1e0f0bc97c4b801811810070714070e10110c2f2c0d2f07103331310f0d0f0d0c120f13131312110e0d110c0c110f340c132d0c070e023319041618003a182c072714272d3314330f11100e0710083319270f270f12100f130426180710120c2f0c331932320f10302f100f1209bc2e19272f0f12102f071312121018331927330c07122f13103310140f1313340f040818132f140405181327132f30131211080603c8e7f080201932110589c3d9a0b82119323130311127331333100e0d30270d1130110d332d10333310070e0117002919273030102d110c021712031711100e171926330417110517100e11100d0d0c11121013131206170c342d102c110730131880291901a58029191311101209170d3132
              else
                if i < 45 then
                  0x310732310933310907004e1832322f27292930342f110630302f31270014183333323106332732272630301233333012342f110911322733320633112f2607c003a31827302f32263307b884201911120627311031272631261027272631261026310f09080e0d000b1802170f0932312d33332d2e103232302d0d9008190041193030320d0e0f07330e11092f130e09070d0001d11831272927323114272f270f2e100002d0183333322727320e29320e31120e0731604119113311123130273214130041191312330e0f0d06031704170f0700131805170f062d30302d070e06310e5a8008190041190706310e1000411906170e1018b01e1900211900411926101207273210100d0e0f0926121126302f1112090717113406132612272613090e0d0d9008190041193131300e0f093312120e1214340e090f07130e0f10092f133109100401cf18333333332e10120f0933090d9008190041193332292f332933320e07062e272727111009300e090730303007340e29301106121110331310120d9008190041193211102930131334120e0f0d0041190f2f2d11072d2d27302712111132273034310f312f270d06312d262d11122d13120d310f2f262711303332332f330f11322f131231112727310fb1ba361901f0411914261032260f0d093c0819004119140914072f13321110270f2713101206292629140589c3dcb7ae2618291201f041192632270626120f270910292f1310290f12293229293412343229120f65a0081901f04119333333323306292931120693c008191433320f0d0e080c5ac00a19332f2e30073233323231100633333231332e3206003f18333205d2421905d206193332323331100711061312121110333227263015180f2f333326342607d21218262f120da038190040193334271027272632333433120f26302727343226340695e839191426140f0e090d0d900619003f19312d31300e34342e31100d900519003e193131302e0d0d900419003d192d3333322e18b00d19003c19313127112731300e261332011702170c03172d2d2c0f331212111032312d312f300c333217a039193332303301a1a0391933300f041019003919342f330c103304170d0c330d0d0d0c051707170d08173312323434130c3010193202bcf039193131111411341232141331100f0e070917060b1710171b1710323232270c1c17332732103a192633120c0f3334331212120f0e0d27310d0d0c2d2c273111070f13070d0d07330d0c1009c1f6d58d88a02419070043182714110f101d17272f1007321e17271010270f11060039191f17110c040d180017183407342c0707342611102017121013040d1826101233272727262612103013132d2c0406181316301316301312110f02241904241909bc391907330f1012183e19330f
                else
                  0x88d401b01809c1f6d58d898404931801a1e0c1e3c8c98601b918090e063333302f0d33322f2d038c48180047182f2f33332f2d100c01f004180d302f313332312d302d310f0ba209184ee616180d1803eb18302f2f342d31161803e3186003e21833320d323232332f2f2d312c2f110d2d110f100f0d0c1030102f310c18511833321330131211060e4c8fcac2808e041809c1f6d58d88b60d180f302d313009c1f6d58d88b617180f34018d1831333131302d332d3209c1f6d58d88d403a81801a1e0c1e3c8c7c80f182d333332322d2816dfc68993d7b2e0019118330601a1e0c1e3c8c290171801a1e0c1e3c8c2901a1814082d01f00397182c0c0d0d0c332c343332342d2c30333133323234302d3013122d131628323214060f0e093333321134112f342c000219320c0d130e14330f330c2f33310f2f0e081033312d302c31300bd404182d3030322c303012063612180f312d2c2c322c3331300f330c2d2d3333320d060001191434310c980118342c0f0e3108322f080f2e2d32332f2e2c2f2f2e1101f012180f0ba206180f1233323131310f2826123132342f130f0e102f2f2f2e1101a1e0c1e3c8c4c01618332c0408181216dfc68993d7bc921018332e34122c33062c33123312111009c1f6d58d88f801811833120f140f0e4c8fcac280a07a1809c1f6d58d88f879183015180f31300d01f214180f0c0f0d0c07d2161833300c0c2f1209c1f6d58d88fc661803e88003183332330d30320c0ba40218332c3333120f01a1e0c1e3c8c4cc5618142d13322d340c113032140f0e32112f2812112f1110600919311216dfc68993d7c5c057183312111434141110000119140f2d2d2f2d120e312f0c281833282d11104ee001192f3328313028320e2f302f120d0c180919332f120e33331211006e18311301a1e0c1e3c8c4c04718106a1833282d11121033322c2d323232130f320f0e130f300f0f0e111311111000091901f003180f33122c130f2f13123413120f0e00011932332d0f112d2d2d1310132e33340d0c102d192c130f2f131013121416dfc68993d7bbbc08180f14130e07c00919140e141014131403d8c001192d2c140e2f11102c2f14140e14312c142e1412080609070001fb180015183333320f0d070001192d100e604b180d112712112e2e0d100f0809268a88800119330f0d100713070f10083130070001192d272d2d07110f0427182f30300d110809001e1832322d2929320d11070001193333092d10270d090913091207121614322d0911080e0601171431300f00141831312f3006072f31262f330733270f08d3981f193413061009000b1830300f1109000f18387e182929102f0712e00819019003fc183427342709310f12332910f0081960411927199ce008190f11100608000b1830302f31092f3230302f
        else
          if i < 54 then
            if i < 50 then
              if i < 48 then
                if i < 47 then
                  0x73333322b2b332b32072b330589c3d9a0860818070b33322b34303407060f0e1c2a180068180402190c0219600219360e18111802193327262733331412116002190e1427260b1411100f0d04021909c1eefb8ddda046192b322b310ba009192727260727060e100d1802192d072d272d2607141409c1eefb88e7a047190b11041a18180219121327260b13122b1211102b2b34110b0e2b14130e0d100c151811361318111211019002191305d002191412110d270d1127341109c1eefb8f86800719140b100f0c02170810302e3032060d070117112c113206102e262d34342d1011072e2c1110260c130e33102e142e130d07120e0e0d1312070e27311432070c0e2e2d120c0727120e270c0e0d0e0d0e0d130e0e0c12060f1212331211100c019007192c12122c2d322c332c12111006130d10070c07110d2e0d1311071027272710110c0007192712312e2e27110c0d01c0071930270c1207c007192710100e0d14300c11060f34341216c007192d2c2f272d2f27270f2d272e2727271427272f0c11270f110c320f11062e340c2f0d2c11000d18000c18132f3311062c2f2c262f121114134c8ef7e9ee8007192c262f110731070f270f120c120f0d0f2e0f120632322f26272734262f11332f262632272f262e32110c16c007192d2c0f33112f2e130d332c112f16c00719019dc00719330f072c2c1327110f271327130d0d070c4c8ef7e994800719342d270d2d070f0e270e0f0d130c03e0071916c007194c8ef7e9948007192d3433000719270c2c0d0f0404181212273327131212114c8ef7e9948007190d34330d3316c00719019dc0071909c1eefaf7caa00719272727330f06100217031704170f06172688d5f8071903c8e7fbc4071903c8e7fcd43c192eb2c787e046190b0c0c0d11060e2711062e0d2d130631302e2d1406070c04031907060c100e2711063310110c0d180219060c110d120612110c0c110d122713120117111012110e070589c3dec5ac02182c3109c1eefafbaff001182c11070d0e0d32071109c1eefafbaff00118271312110c110727120e13270c0e0d1213110e0d2d2c11070e0d0e0d07130d2d1411120612111411072eb2c786e004180707261126261111120e0e12110589c3dec8b82b1803c02a18139c29184c8ef7e9cec00118130e11120d261010070e0610074c8ef7e9cec0041809c1eefafbaff2081833103309c1eefafbaff012181006073413104c8ef7e9cec00818101414133210141307070e0e100c0f0117268a8880021903c8f2f9c00a1902170a17431748170b03c8f2f9c07c180909c1f6d58d89c027180001c21801a1e0c1e3c8c98002b718090f4c8fcac280a422180001bd1809c1f6d58d89b402c618090e000119321211332932293429110e0c0d130f091030120f13301209c1f6d58d
                else
                  0x1211273311102d2733123333301312062eb2c783a030190589c3deb5f00a190589c3dec1900a194c8ef7eba28036190b0f0c08312c0005f918133210300c0f0e0005f118132396b0031834130b130c0e0d0e0185180005e6180005e51813332f322b3234302b312f2c0e0d6e01ae18333232310e029a01b51832300e0d0e081836111811040818113331110c322d2c142c2c331211340b2c0c2b1411100f07120c0e0e0d0f110f0c0e0f0e0e0c0d0700038a1827272d31100c311131333130331111102e2d11111134100c0f0b2b300f0e2eb2c780a009190b2f323416342f2b110c01c0091907c00919322f2c300c2b2c302f110e074c8ef7eba28038192b2c2c100f0e1110302b100f0e332b0e102f2c2c2b31100e2c2b3312312b300f120f0b320f65b227182c112c2c34100e070d0002192b313007120d0d312c3130070e0ba60e180e104f800c180e07070e102707110e2b10140710070e0d27342b33070b0d0e100c2d18110e091812110c28181136261811040a181112120b113338a00919270b12133327142c132c12112b2b07160e14272b4ee005180e111107110e0e0d100f06322e2e2d33312f0e332c2f0c0e0e0d100730072710110f0d2d070f0c2e2e2d2c34140e342e272d2d272d110c100f2eb2c785c009194ee204180e0ba007180e340e2f27340c0c0e0e0d10062688d5f8091903c8e7fcd439190b1301170c0f0e13300f0c98011832130c0e0d0014182c3211380f183411100f0003190c02192c32112c3411100f1211100e0d100f2f11320d2d302f0e00021910332d100f0c101033100f0e0d100f330e0d12332d302e2e0e0e0e2e0d110c0f0c110e2c2e110f2f2e0002be182e342e110c0d2d110e300f0e2d0d320d12110002ab180002aa18323232332d2d112e2e340f142e02bb800919142e32110c06072688d69a04192eb2c784ec0293180589c3deba8657180f0d0589c3deba80028f184c8ef7e8ffd053180f0589c3deba80028c184c8ef7e8ffb0028b184c8ef7e8ffd41b1809c1eefaf6b9b44e180f102688d69a051903c8e7fcc006192eb2c784ee18180f0d0589c3deba800281181313130f1034262e11102eb2c784ec01f61833120589c3deba8001f318000d184c8ef7e8ffd036180f0d310e100d09c1eefaf6b8b60218112d11100f0c2818310bae1318362518110d041118110589c3deba8001dc181313110d110f0190091905d009192eb2c787b03c190589c3dec8d03d19262f122d12331211132726040818132713131313262f1312100c0b3332110e2f3031300b0f0e0d070c5c180589c3dedbe002190589c3de9fb009190589c3deccb042194c8ef7eba28043190b0e0d0054182b0707310e07270b0e0d4ee609180e004718142b1432070e0b072b070e0d0f062688d5f809190b00021903c8e7f0800418
              else
                if i < 49 then
                  0xdeccb00d190b0589c3deccb00d190b322e312e313332313331333332100703c8e7fbc40d190b131231071802831813111208141113074c8ef7ebbae070180b2f110707140b14141308100c03c8e7fca40d190b360d180f2eb2c785f00d190b2827272b31100f130c070c140c070f0e007518132396b0031834130b130c102396b0031834130b130c100026183310322c2c10110b342b2f30110e0001b618301216c0041921e00d19122c101107000119006418046318320001a81812333332072c323110272f110c003a1827110c0f0035182f110f1030070c0e003518142f0c11101616003d186004192d800d190589c3decac00d19131307132e2f2e132f1312100b2f0b07102eb2c780a00d190b34271330110e301212342710110c240d190589c3deccb00d190b3413330e070c045618001a18001d182b120e04051813131313141312111016120b33342727310c07120e2b132712111c1c18130e2b1413130e14131260041901900d1905d00d192b1307c00d192d800d19272712112c34272733121333040518131313132e2e33040a1833332b342e040618333433342b3413121008060d0589c3de9fb00c190b07c00319332b27320c0f0117100f0f0c1109c1f6d58d918003190709c7809ca6e0f003190b2b13121330311213302f11320c140b14340b0f11140c07060e2709c1eefb8ddda028190b1033333201a2acd0dbb3e280021933274c8ef7eba28029190b0f0e0c03193027310589c3dec1900c190b273009c1eefb8ddda02a190b0f3327320f2f3033330f01a2acd0dbb3e280021916e987f88edffc800319070589c3dec1900c194c8ef7eba2802b190b0e0c000319000319040c19040c190c0c19600c193627180f180c1934110c0b11121413110c140b1411110c100f0c0319300319600c19600c1903e00c1906270b124c8ef7e7cda014190b273209c1eefb8dddd830190b1234130c130b13141226120c140b0290021813121402900218340b140b1616070b0c980118140c0f0e0d100f0c100f100f0c0733310e300f102f113010100f0e0d0589cba7e4a00119058d948fe0a0011931302d01a2acd0dbb1d48064182d100e4cbdfd8989c401190b0589c3dec1900a194c8ef7eba2800a190b0e4c8ef7eba28831192b132b0b0e09c1eefb8dddc032192b0d302b2b120e160b14142b0e11060704131800271836071811272b33121114261411100f0e2709c1eefb8ddda034190b100e2726140b11041018260613121211102726274c8ef7ead3a00a1909c1eefb8ddda00a190b100c11181136101811360f18112b3333142e331412112b322e2e1432260e11100f0d020119040119080a19180a190589c3deb0a02f194c8ef7e9b5e033190b102b0d11102727260d104c8ef7eba28035190b0e1212070e270d1206000e18272e120d
                else
                  0x2b071203c08ca401881804f6840187182ca68c0f190b03bb96a001841803bafcb619192688d6841a190b03c8e7fbc40e190b130589c3dea3900e194c8ef7e898a00e194c8ef7e8e7800e1909c1eefb8ddda00e190b1003c8e7fbb4131903c8e7fbc40e192eb2c780c414190b2eb2c783d00e190589c3deb5f61d190b3301f21e180ba622180f300e180f38a064184c8ef7e8dbf01f1907d212182f124c8ef7eba2800e192b09c1eefafa85dc20192b30312b3209c1eefb8ddda00e192b342b2b2b320f0589c3debdb00e194c8ef7e9b5e00e193109c1eefb8ddda00e192b11342b2b34302b2b3432342b2b34302b140f0e0c0d0700021903c8e7fbc40e190b07270b1212111003c8e7fbc40e192eb2c780c415190b01f20b180ba619180f300e180f2f31113331313033342b162732332b2b332733120f3401a2acffb480c1c0011911340b3234272b140f0e0c0d060117021704170517090e170a2688d690251903c8e7fca426190b36081830332b2b31302b3333332b2b2b2c302f321132110c0b2c3030302f110700021900059e18330732100734100f0b32332f31072eb2c780a00d190b1414072714270b110c000584183127300581182701f61118100004fd18312734270389e004192b3210072c072c1434110f080e2688d69a5e180b0589c3de9fb00d190b2b320c2f1010102e0f2e302e2e2b110f0c07084c8ff0f6fb8004d3180f2e2e0f10300419333232320e0f0c03c8e7fca40d192b03c8e7fc980d192eb2c784800d190b082f312831322f3303e00d19332c33332f300e0c0419180d19600d192e313031282828310c2c28322c2e2e12302e2c2e3230322b333332162b2b33310f0706312f2e0c20182e2e31100c0b0800011931300e2e310c0811331110082b2830120e323228300e0c0f0703c8e7fbc40d190b272b112b110f12120733121211100e0004192b28282b322b3211070004192f272f142f0710302f281330342f2f10282f132f2810070e0c0603c8e7fbc40d190b0b1212111003c8e7fbc40d192ed8cfd4c411190b01900d1905d00d19360a1811162b2b2b12112d800d191434160b11100c03c8e7fcf22f180b2eb2c6fff00d192eb2c780a00d190589c3de9fb00d190b01a1e0c289d1b5e0011933312b0f0e100c0833121110300f0e0004190ba605180f320f0589c3d9ad80051930320f0e0c004b1812110c09c7809ca6cec0011901a2acd181bb82800119124c8ef7e9ee800d192c332c1211100b03c8e7fbc40d192eb2c787e023190b09c1eefb8dde8024192b2f0f2b2b2f2e110001192e322c342c111802cf18331132080c1e18120407180e09180e0d181233331208041318122e1412040e18123413122c342c2b342c281212132e082e2b121110070589cba7e49404194c8fcac281b40419072b302f12110589c3
            else
              if i < 52 then
                if i < 51 then
                  0x322c2d2d2c0f13310c300d0b073130019118333111100f072f072b270b2b07110d07120734110d0c2f0d11007718130b0c0c0b110c0c2f34272c2c13121132310f0d1006323333363f1802903f183033340d02843b18101102942218102d0c31110d0c0e2018100b1a2a18340d112c263210110d302d12112d120c340d6817180d110b112d0c3233120d0b2c2d0b12121327130b121110273132133333330d140c0b142d132d0b1414130702900118130b02900118130290011813320d100f0e07170907112f110117130b12130c122d0b2d121110011702170d11120b1313120c028e180f36028e180f2c312c2c11070b3212073212070b2c2f340f07110d0603bafc8408180730110c330c100d0c110b03c8e7f0b40818110b1132312b3132342b34340d300706046f180f2c320b3331120d070001c218120c0b330c0b2688d48038180e37180c0c3203c8e7f0803318343218312b3431340c1403f801ad18142b27313433100d0e21180001a2183602fd180f0458180f1a019e1827320ce0019a180f1133070cd40380180f0f0c2733120c0b0f1212113427000187180cd402f5180f0d100c2d07310d2b3133270d1206342b07113307132c2b270d33333107140c0d2c2d140b0d0706103327260c1410110b01dc191808ac1b181012004f18131212070610110d122d14110c0d11120b320c0c0b1313120d130bd623181114131313141312322c32332c13110bd216181126113316110d0b261311120b142c27272626142c2c2d27272c142b062c0b0bd201182c0d11100f3333331211113131313007271233270b0c3332073ad001c618272733120d063430333207122b121107111030322b313007322b07071127133233111006312c31300002b718313434330b0d333007321212070117130d0c122d2d2d1307302d1110330d0c2c1127270c0d11133234111010272c0d0b330c0b13320c0b32132c33333327331110007318143214132c2b2c3231313414070d07112d33273231272732133333332727273210340b130b300733270c2d16341333330712130c272d1633070b070b34132d2b2d272d343107270c0b30072727130731343027330b3427272734120627260c2c120b09f218183ad018181313120d01a0018d181307260c112610130d1213260c130b330706130d2727261414131410102d0b072613132c11112d111414131012140c029002182c062602900518029003180c9804182627131231260c98021816340d02900318110c0d1406062ca68035182c0c980118300c9801182c2d14140c0c02900218140c0c029010182d072d2d1406262d2d13122d2612140c0c9801182d0c9804180c9801182d2d122d0c1402900318331412142d1406270606063414140c0c980a182d2d27062d271432130c0b0f0e07310d2731142b070b10
                else
                  0x101632091312131231313216141414101431141409070f062732310bd6041830273231333132270609300f0e3307130634061306132713090e0d03e0031970c0031933320f021710071306e2a00319070f10060028183332271314abc00519310f310f32332e3143c00319140e0d31130710180319303027343210110f1333330f070714340f111014340f070f12330f2e0f11162d80031933073331160f34142f11100627071106120f121211100f12070e0f11071331130f07061306e2a00319130707060f1000031903c8e7f1f00518073306e2a00319332f0601f031180e0013182e3127333131300693c00319003018120e2e272e32333310112e34342f122f0e0e038c941d18332e12060003195a800319312734342f3334312727272f3231272f2631263331120e0ba0031927343406e2a0031914322f2f2f344ee0031936928003193131140e0d090b0c000c1832313808183231302d12090f3231102d100f100f1113121133121109071306e2a001192d330f31320b100c130805182f2f320c3233322c0f12343432320c0b0d322f2c310b08800b182b33323332113332113312121213123213110d0e070e1618363b1810381418100c12121313112d3130312b120c131313120d120c131313122d2b31310731330b03e690041834131314130d10332c2b33070713330b1313101314130d0f0e06110c0b130c0c0b0d0e072b110701170b12123312110d0e06302707310d0c2d27320d31320d2c102c1007120c1107310c0d0b0c0710120b1309f209183ad012181313122c320b0b07333ad00a1833330712333312131313131313120d0f040719312c0d2c312c330c0c0d0734272f11132c110d330c0b130b14130d32120f122b3232323333310c2d3212311431342f07100602170c0b320c0c0b1312110b1212121313110d2f112d30340d1130333333302f0c2f310c2f0c0b302c302f110b2f12131312110d0c0b0c0b0d2f120b132f12330c2d0b0d0c0c0c0b0007192d2c2c2d2d33102d2f102c2d0b1434103210340f110730340711302f070730272f27130b0c0001861801d23a1801d23c1808803e1832100f100f0f12120f13131312110d2f110c0b2f27120c0c0b0c140b11071212121313110d120d07120d0c1332100f27130f120b320c0c0b07120f1313120d13330c0c0b130f14132d100f0f13131312180819130c27140c2c27330d2c342f331233142b0c162b070c0b140b140c0b2c2b0c0b270b0b27340f13122714131214140f120d11060e3312310f0d0e0c01f604180c11100d0712131313120d0c0b10120b071210131313120d130b14132c122d2b30330b102d2d1207060f04041910000319360c18100317130b14130d140b110d13140b142d13072d070589c3d9a080031807070b0706100f0e1212331211100733100f
              else
                if i < 53 then
                  0x2c342f34343430110e0ba0031955e40519322f2f2e13122f32322f2e1634332e332f2e322f33322e22c7c81c182e33333234342f332e22c7c814182f333334162f333216301b183134312f310597e006191431312f2f2f2e2e31300c183132312e313433323005183134343234312f2e300c0b0d070003d1180e511836018d180f3130313014bfba50181130070c0b0456180f001e182f2f31302f2f312c07313031303332270f3027270f30270f2f2f0f30310c367f182f2f2f0c2727342c311032310f2f332f313232323132320cd471182f2f302f088da001a4182f3430312c0b31302731103130272c0189b02718002618272730272c310b0bd613183127322b27333332312b27272727322727322b272b2734273434323331100f30300c33333101cbf40118302c27322c322730322c2733320b312c33332c0731313127273133333031322c13302c0c3332332733323032342c0b3327332727332b272733273330302c3027120290031831313031312b2b2b34302c140b2b14029003182b332c340c32323033310c9806182b2b2b2b3233070f0e0d0601170c2688d480081807332e2dda8001182f3332110589c3d9a08c0718320590a004180f333332333211072eb2c6b0860b180733121132312dda80011834131413322dda8002182dda8002183032341107060c0b332f320c3333121112100f2c0f110b2c332b33332b102b34332b100f0733120b13131213303112332c113131312c2f2b30302f2c2c2f322d8006192d800619142b2c30302f342b0c2b2f30302f1107060e362f180f01940b1905dc0c1913342732320c01fc08180bd60a18112d800619142726330c27270c2703b1d84c18019228183326330bd2021827331211100f13262c1313341011072b07061205d0061911132c332c3312121133142c33273326341202bb80091911100589c3d9a0800a18070589c3d9a0800918070290011833340b0589c3d9a0800718071414340c9801182c0b070589c3d9a0800918070716070b3416070b07060f0e0d0901170d2cf596041831322f342f3130330750f0031833302f2f072cf9a001182f3314130582980318323113332cf9a001182f07060e2f332f2f2e3007323332323110063333323133312e320601f00a180f0ba003a518332f0003a2182727342f33312f2e1007110613121211102e11072f2e27132e120613131311102e3226040b1811000f182f2f2e27360e18113327322613133312112627272e26141110090d00091832313805183231300f3231102d100f2f110e0d2f1210100f1107090117333333321107322711100054180e27342727273011090002b21831090e0729313231300e27112733100e038c391800381814092929340929292927110d3312090e09130938a00319332d09333331091229290e131312
                else
                  0x11100f0b2401192d2b2d2d0b10071310072730272730110d272e2b2e2d1110303012003818143314073207341427342d101106240119019001193333322714061112110d121227131212111012110607c001192d2b061207c00119121107c001192d800119120d121113131312100f080c0901170217051708170800019b180e22183636180f33312c302b33312f30312f312f2c101130302f31313130322f310f2f31302c0b302c312b313234323331300f2c3330310b313130322c322b302c330b2c0b07c80f18163332333430322b31300d1831332b312c340b313005183133322b3332313331300f0e0d0933302f0c33322f2c302f32312f3033302f0c0b302c310b040d18100e0818361b1810302c3131322b2c2b3132a0361832313008c401901832a0018f180c0818323330323233303332312f0e18038c183233300c2c0004192c332c30312b140004190c320c342c320c0c2c31342b2e0f09163233320c2f332c2b320c0b2f0c0b2b34333432312c2f332b332e2b32332e33332e3234332c2b2e121110000119000119322f332b332e2b322b2f34332f2b323110019002b01833312c312f01f00b182f3233312c3331320c2b0f332f2f2e1005d0029918360818112c3333121114342b141110090d07000519302929310e0730302729272710310e65a001f818292732110e10038c2718002618340929340e2907110d0001192d13333407332e33071200011927132710071238a001d41813142d342730273412090f0b0c10100f1112131212110d0e090ba625180c302e3130092d292e2d34292e2ca8900118292d300f0c3332312c2e1211090e090c0c0e330c0c090d0b00011933100f3233300c111111100f0d0e000183182e2e30110d16c004190007192b0e122e12120c0e0d0f0960041900071932302c10310f0e112f2f32322f2f112e1030101200591801f9d4191834101109131212110c30142ca69403180c112913090f0e0c0b112f111112090e2418363018110e2118362e18112b292f33320e2218110e13312f0b3229312b0912113211112f2f29332f2f34320e3332322f33333312112f140914342f2f0e2f2e34291411100d07063801e0180019181332312e029401da1800131811313131302e2f0c1331302f03e003c1183333322f2c0e0e332e300f2fa24d180ba06d18323330312f72b001b8184f907e182e3dc001b618333334322f0c0b00031900031901f00d180c31302f2e01f012180c01f00319332f2f2e3006b04c181331102f07c0038e1830302f312e161313322ca6b6061831322ca6b60418311634340f2e31300c0bae30184ee647182c0e0ba22c184ee649180c3af20a182f33332c301332304ee671180c31300c2ca7b63b182c3231300f2c2f333332311007c002d518005e18145d1804f6945c182c485a18
          else
            if i < 58 then
              if i < 56 then
                if i < 55 then
                  0x340218132b340418340618132d2b340318132d2b1312112a0734140005191414040a19130a0e130e130712272d2b2d2b2d000f19130002192b2b33272a0d0e0b122b2a2a12330a271312011734041019130d02170c14271433130d272b13272f2f2a272f2e13272b132f01170d2b46ebd3d1c1efe1a3111934121401170e0e0d2e2a0b03f8f1b38bc1849d081946ebd3d1c1efe0ef0819122e12140c02170317072f2b070f070a0417140e2f2e2e2713051713120617070707170a071408172b14340d09170e0a172d2b2b2b0b1713131314122b0b2a340a0c1712140d12332a12132b140c0d0c0d170e1707272b332e2b0f1733140a2f27142b132d1227270b1411140e0f0a0e072f2a13122f14072e2e12070f140f33142c0d0f0a2727140f27140e3312142a0d120c1434142a0a0f132b0001ea182f2f310e0d302f120e0e0e0d11080c0b070001d8180004e3182e0b10073107100b0711038bd00a1932110b111107100d0c0806363b180d0004192711603d18313427300bd607182f0e361831313333301801ac18068810183233303231313001a418313102bb8004af181402bb80011902bb80011931323301f0019a1832313231323434302f0e0d332e33332e1234332e1211103805193005182f0ba604182f3332312f2e333231312f33333204a7a00119313433332f2f2e1013320706301d182f300d1800151801f043182f002a1831313001f207180025180ba63f182f0ae8a23e1832333201f220180ba63a180f0c982b1830300c182f3303d8c001192633320cf822185782211833303332333331333314311357b0141805a6e8131831120f32333332313234303333263333320ba621182f31313130311427323326273234272634313410062626101030143032303430310f0e0d0c0b300f0d2f0d2f0d110b32312b2b312b142b110d070e060f0e0f0f0e0d070f0d10302e2f2e100d07060b302f0e00018a1816c00119302f113010322f0e0d07300f34340e110d070402ca1800751816c0011927322d313432070e0f060b0801191801193327312d1031100731100d6002af18005918273333321134143411100f2b33330d332f30122d1107110d0b31130f0d07100d100f0d070d0d073332272d142d2d27110b12270b330b0f1227110d019001192727272d110f09b0011938a00119019001e9182d12143314073307341427142b273427330d11060e08312e333131302e332e2e2e2d332e322e2e322e30342e2e342d2b0f07070e27120e0e270e0e2e070d0f0b3032100b0f21e001190b33330f1008501821e001190d320b0f07062688d4800518071313121130323211072eb2c6b0860918071312113013121211300d07060b2f32310e0d110e110e320e0e0e110d060700521807c00119270e100d3607181136061811271211141414
                else
                  0x719072eb2f2d6a462180589c3d9a1b40719070589c7949dc05f182eb2c6b1f004190589c3d9ace004190b070a100e272b0b122b0712142eb2c6b08c04190589c3d9a1c00419320711130f0ba205180f140f0b130f07130f0e0d1313130f0e0e130b2713111414130d1de38bbd95cb85051903f8f1b38bc184a506190c01f00419130d130d132b0d0f14140c140d0c14330f0e2f14340d0b111412342eb2c6b08c04192b1227112b12142b111114130a10041707170601171033112eb2c6b29401190589c3d9a1b4041907101407341334071313070f102ca6860a180b270d0d110b2f2d33070d132d100b0a3230302f31123107342f100b0a2f0b0b132f0b130b0a01170217110c03c8e7f0b4071811000a180589c3d9abd60e18113333322b333412112a33322b2a2a141110070380061933122eb2c6b0a00319070a14130589c3d9a1b40319073327272d121310110f2f0a130f2a13122a0f2c2b2b332d340f2eb2c6b0a003190589c3d9a1b4031927140a140f141214140f2f12142a140589c3d9a18403190711100003192804190d1233120f2eb2c6b094031907280519019c07193330342a1407302b130f302a0712320f102f100b0a140f10340b2f100b300f34122a1432100589c3d9a0d4031907110e331212132b0a0a2b122d330589c3d9a1b40219270b070b03bafc8004180b03bafc8003180b142d0b0b2b14140a0c12191103bafc8605180b33120b11140b0a2e3113110b0a1de38bbd95cb8329180c0117021704170e040c19111a0b190e05191336171911072eb2c6b4aa69180589c3d9b7cc6818071334361819110a1113340a13110a0e0b0589c3d9b994581807122a13132f07120c191911270d110a03f8f1b38bf796850f180c1119361119110c073412361a19110e321413361b19111de38f85fdbb870a190d1de38bbd95cb8309190c040d1911051746ebd3d1c1efe0ed11191427112d342f141131272b272d0b27072d0a2f2a272a14112a2f132a2f3333140e2f112f33112b072c33312f272727110e120b171117100404190e04190c1219361319110701170f1413332f12070a13133436111911273411120b070b0b2d130b120a2f272f2e11272f310e110b27331212130d27130e1414130b33140d140e140d13330e142734112d0b0a320e3113110b0b0a2b32272b130a011702170d031703f8f1b38bc1848b07186806192f110b2d130746ebd3d1c1efe09d051846ebd3d1c1efe0e9061946ebd8db85c980ef0c19272f11120c68081903f8f1b38bc1849b051913341312111a04191300011927311346ebd3d1c1efe0e904192a27141312011703f8f1b38bc1849b07191201172d132f2e131300021946ebd3d1c1f4d68d071936161911072f00011936141911011702170589c3d9a1ae0619340918130589c3d9a0fa0619
              else
                if i < 57 then
                  0x7072b1427272b33070a330727272e271412112d271327272e070b33070d1327272e320117021703172d2a2e122e14322e2e1414070c322a27273201172a2e122e142b2a2e2e1414072e2e2a0e2a2a34322e0732322b0714112e2714088cf00119272733121114261411100b2b100e0f0601170b31110e0613140607120f0e0b0a0e320e12060a0e0b3401c00419061430132a2a100e0c0f03c8ece68008182ca68012180b262b27260e122e120b061303bafc8609180b2e06111034142e140b0a0f32111033331207331034130b0a11330b0a27063113060b0a120e0f000419047b180e7e181007330b0a1313130e070e0181181006330b0a1313130e10001d18330b0a133113130e0732121130110e323027273011323330322730110e0b2a0a0e2a27273032272a3227130e2a2e3033120c111012301111131007341411330b0b0a13141307110e06000419302b31273230110e063032100e2b341011310e310e120a2a3211130423181112073307122a11330b0a13132a110e061312062e331401fc061812141413062a1211100c041933113413072b2a14072a13060b07130b340b0b140b34310b2b340b0a300419272e2e0a3314061134141306029001182e0b029002182e060b0b02900218270b0a100f0d011702170e0f3210102ca6800f1803bafc8047180701eef09ad0b68302d6180c01170f03f8f1b38bedaaa502d2180c0d0c140b0a0f0e03bafc803f180703bafc8410180f2b140f111de38bbd9ac18101e91803f8f1b38bedaaa502c0180c1312112b14130f100e03bafc8046180732310a2a0b320ba607180f310a0f122a110f0e33140c0a2b130a2d132d0f141314132d0f0e10330f130f0f0e100ffd8ffcb08101b11801eef09ad0b6830288180c2b34102b300a122a1312131214333412322a14341210110e01eef09ad1d3c10196181de38bbd9fb78901ed180c341313130589c3d9a0b4141811121de38bbd95cb810419332b320b2a2b330a341313110d1de38bbd95cb810d191de38bbd95cb83071903f8f1b38bc1848b0e190c33341333321214342f2f332f2a2f2e0f2b0f0f0f340e0589c3d9a0b201182f0f0f0f2f0b2a0f0e1110072688d4800719072688d482041903c8e7f0860719070a03170e1407111de38bbd95cb85041903f8f1b38bc1849507190c2eb2c6b0980419141307111de38bbd95cb85041903f8f1b38bc1849507190c040e1812000c180a04f68e01182f07000718122eb2c6b08017182eb2c6b0a41e1813140589c3d9a1b40719072a2e0712111003bb87a00184182688d48007190733130a0e0f1003bafc807b182688d4800719070f0f140e112688d482731803c8e7f0860719072688d48c041903c8e7f08207190733343407113303c8e7f0b004192eb2c6b29404192eb2c6b08807190589c3d9a1b4
                else
                  0x31110c3333323111130b099da0091927332b313108270b122814260b272c07270b0627140b28322834270b11100f33302c2f2b2f320733272b3312060b07060b070f2b2f12132c0f12132c330f12130f32001f18002a1813132f333312072b272b272b270f122b2f2b07132c2b3203f8f0d2dcaab0b5231846ebc98ffb92cbc9221831320f10332c2b072b07072b072b2b13120029180028180027181227142b272f270b2f32272f2b0c061613120c133312130c14130c140f0b2b3334262b0f2b0f121de38485ba8da1091903f8f0d2df91a4811c19080e0d0a302e2d069fa00919322e4ee604182e04c4f1c80a1932302e2d0f072e332e332d0f03e001192e3130342e322e2d0f0701172f270f0d0e0611a01d1902173130310317100d0f40cd841e1904173305170f04f18bc01f19140f0d0e0b322726272632320d310b0b32001718331118cedca020180b34110d0a01172b2b312f302f0b2a2b0b302a110d13131211302a3312111214340a341214142f110d0c0e07120b0b0a0d070001d9182d0b332d2b322a30342a2f333412112d120b0b0a2ca68003180b2d132c130b0d0b0d0b0a070e06320b0a100f0c2688d4801b1933323211102eb2c6b0b81c192d132d0a100f0e0001a21811303411302c2b31312b33100a32323333312b142b2b2b2b130a3230133210313103171310132b310d311431100c0e0073183330120a30121312332d801a191414120a2c1314131201901a19132a1314130a131414120e0f0710110f122eb2c6b0e0211913131212110e072f0b110c2b3134110f102f1111301014110b0e09aae0781809aae077184fbbf076182d332d33332e0c2d2d2d2d2e331232130c13121414130e2e2e10160d1034310c2e311314120f0b070a04170517120617070f0e041d1912120d0b2b2b330b270a332d2a0e27270e110c2e1211311414133313111212122a2e1107100e1b18361419110ba404180d13272b07071708170e0d0c040f191109170a172e12000e1912110b170c17120d170c0e171317100f0633110f2e272e272c070b1006151712260b121211100a0d0baaa5b78522180baaa5b7852e1800161912122e0b2613122732320e0b03f8f1b38ae3c2812018302e0e34132626120b1413121414140b0d0f0c2c14320b070589c3d9a0860318070b0b07060f0e0ffd8ffcb0811a19139c1a19361018113303f8f1b38ae3c281031846ebd3d1bacdc28107180c0d33140b46ebd3d1bacdc28103180d26141211143246ebd3d1bacdc28101180d321411100f0a16171a17080117312f3114101333100b33342c03bafc8003180b0c340b300b0a322733312e27130b11272e142e310b0a0b2b2727332b2b2727132733332b2a2a07331127112e2e130711142d2e2a31342e312e141111073427310e6801191201172e27330733
            else
              if i < 60 then
                if i < 59 then
                  0x26273427140d0d1412140b0f0e0a3632180f2a27111206332d332d3201fe081801fc0c180bd61118110627131112331406272d0d2b342d2a071427260d11100f312d2d34301307270a2b0d122713062d3311142d342d101331332d2d341310120d140b0b06070b03bafc8005180b0d0b0b140b3114140a0f0e0c0833303106120f01170d0e310f270b112f3211332b2b2727272b1206120613131211120608dbd001192613124ac480011913122b13110d0e333306333ad0061833122b131213261314131313120d0f03bafc8605180b30120b110b0a3307070b06070b120a070b06070b130601170b13060b0a0d0e13002b1800019d180d100f0e06e2a009190ba608180f0ba607180f33120f0d0d14140f0e0c0b08000187181de38485ababa10186182727131203f8f0d2dcaac1c104a51806330f340e38a0049f18300e1203f8f0d2df91a4810f19080c0d0b01170217060b031708330e1003f8f0d2df91a5810d19080f302f2e0014180f2e46ebd2f4d38bb8e10118140e31080016183858180294571803f8f0d2dcdbd2a103fc182f2830300834282f0e0746ebc9909afb9a810c192807c003ef18302f2f08110e1de38485c3aac1091903f8f0d2de82c68109193ffe8009193327100f183b182e272e10282727342e0f11060b272e120603f8f0d2dcaefb853d180807082e08130610332e3411332e341146ebc9909afba1850e1908100409181149ea80091913360c181107ffe009192708123312111312262e141411100b0d0c2c10122f3046ebc99084e89a81091914100b070ffd88da88d1091901eeefcb83d9e109190806342f2c2b110733332c0b072b122c1332120b112c11310b07062c0589c3d9a08c01182c13110b07130b0b070601eeefcb83d9e10919080e4809192eb2c6b1fc0118130c123046ebc9909afb9a81101928300589c3d9abd001182c46ebc99097c09e811119280b070604019e180f33122c2b32300f112b322f2f2f0b111de38485cde5a11319083602c8180f3012311de38485cde5a1091903f8f0d2df91a4810919080b029002bf180f1de38485cde5a11419082f310b070c332f2c110b2b0b1203f8f0d2df91a48115190810132b0b12070589c3d9acd601b9180f072b2b1211072f33121312142c2b122b13072b2b33272b27103201eeefcb83d9e109191de38485ba8da109191de38485cde5a1121903f8f0d2df91a481161908061233121102d60280180fa001ff18103601fd180f00141833333231082b2811102b12282c2b322b2b2b11300703f8f0d2df91a4811a19283003f8f0d2dee4fe81191946ebc9909afb9a811b1928072c2807282810070c1210130456180708123112302c3311122c2810270c0707072c110b0634201834291801fc2c181128073128112c0c271333262c310b01fc251831271228
                else
                  0x4f68016180b333232322c082d2e2c3428333428342c3033280c12332d34333333120b13131333122d2e0834322813331203bafc8623180b140e1234130d122d14082c0e0d2e0d0834342c1433132d28332813122d32143231140b0a0f06330e0d0c2c2c2e112c3032060f101310100f0c0003cf180003ce183310100f101001f00218103410100f0c060b0706edc005ba18272733120f04f18a8005b41826140f0e0d0c0b2f2e0707060d0c0bb27a182cabd404ae1836e0e005a318130d03bb9ed804bb1814140d110c0e000599180fb0059818142f332c1207160c070c0700038f1807070c060d0b0a03bbcb96041831322f3426313004f890031833302f142f0703bbcfa001182f332cb298031832311303bbcfa001182f07060e0d0b2d8202ed18130589c3d9a08c0818322cc0a00518340d2e30322e321107142d2f2e03bcb08001183413300589c3d9a0a00118340589c3d9a0a0011834320d07060b0a3233100706320f2e2f333206072f33302f33332f2f331006073312111030272608d9e002a918262610310f32272f27273126101446182727333000411848401845c2e002941826262610110e3131302f2e03c8e7f08007180745c2e43e1831332f3330142f2e31302f2f3112072eb2c6b0801918070589c3d9a0861b180733322f2f2e1233320589c3d9a086131807342f31340e2e2e2f142e31302e2e2f142e3407060b0d0a2b332b2a100f2688d480071807069ee003c718322b302b2a0b3031312f330b310b0b0a0703c8e7f0802818073332312eb2c6b0862718072a070007182a3427113332112a072a07332a273027110f0b332b2a0b33310b0b0a33300b30342a0b0b0a34340f330589c3d9a0a002180589c3d9a0a002180b2b300a07060e3637180f019401bf18336e1018321301fc0c180bd60e183105dc01bb182626132726312b2d8002e718333327321427262b332a2603b1d85b180bd2021826331211100f3333332726263326303101cbf401182b01cbf401182601cbf401182b0a1209b001a41833311134273038a0019f1814262b3133272b262626263410120b0290051827272734262b270c9801182b06029001180b0b02900418131203bafc8004180b0c98021826140b02900418270603bafc840d180b0c9801180603bafc8004180b3026100b0c9804182726120b0a0f0e0d0c01170b1207120713060707060d0b0a0b07061311073312112b07111206110b120613121313110d0e0a0a07061207131213060a1213061313120d0f040f1810001f18362a18102a1207311206310613120d13060e02183112130714131406133401181232110d101307130606130d1434320d13123231070d142b1306029001180b029001180b02900218130b0b0a100f0e03170a04172d272726262d130d2d26132d14130b340d3107
              else
                if i < 61 then
                  0x2d2d2c322c2e2f0589c3e4a9c003180589c3e4a9c001182c2c2c1411100b070602d0071930313127300f2730300f0c0e3332112e3211272731270e12063b89c00819271306110e0c0d0b32333231102e322731102732333231073132272fae3018072727311006333227263013180f0018183126313001f205180011180ba617180f33320ba614180f33133bf063183332272714039fa85f1833120f2731313026343406140f0e0c0d0b019c091932302f100b07273130302f31272f100b0e1434270b1110004e182f2e27100b30342707103430270b11063312310f303107060f2e2627070f2e10110b30323207062e272e27121410101107062f2f2f2e332f2e13122f300706121305f186800b19273130342f3413263413120b0c0d0a0806170c171517050f0e0f0f0e0c0b0e0e0c0b0a0801170a130c100f3311100b0b0a0f080b110c0b08140b1102170b340b0b0c111308130c08080b0a0e06041707320c0c0b0e1de2f5debbfd9103190c0e0e0c0b081312011711122a2a2f110e0d2b302a2f110e311231121034100f0e0d0c0001d31832310f1031100c0b04f68001ca182ca6a009180b130d2b0e0d31130f2f310b3413102ca68001b91803bafc8001b81814340b0c0a08120b0b0a0f0b0a110d1211100e0d130c0d100f08313331303131300b0f0e320b100f4fbbf0019918332f3214142c0f0b0e0d3333321110088da001931812312e2d2e0f100c2d2c3110088da003bd180c112e0c100f121110331111102f2e323233120e1ea0a2711813102e1411102e0d14110f0c0b081de2f5deb8a3f103991803f8ef98ebb4a4f1039818080d28081246ebb4e688c5e6b3018a1808110f33333211102e100f100f1de2f5deb3aed103841803f8ef98ebb4a8d1038318080c33320e0d0e2e2d34280e0d1211102e14100c2c280e33280e3228280e0d11342810110c111011100e0d2e310e2828110e0d110c0f0b0a12332c11100e0b0c10330b0b330b0b0a0e0d12310b2b121113132d0b120a32310e34112e313133100e0d2e0d2d2d1313312b140a2a130e160e2e0d100c08332a122b31340c100e332a33120c312a2c3131140e10080d11120e110e0d0d132a2a0c110803bafc820b180b2ca68004180b2828132c2c130b31130b330b0a104ee008180b30122e322d0811132c1312110b2ca68607180b300e0d0e33080e0e280d0b0a2e082e2e08110b33300e28321130140e0b0a0e01a518001c18333208130e100c2a2b3108100e019718000e18142811100e2b28282e32140e111011ac0187182812110e0e018218282e0e12330a3434313413312b110811a07218140b0b0a2a08081400691811100d0b12300b0e2ca6823c182ca680401803bafc8643180b082ca6822f1803bafc8646180b04f6800d180b0022182ca6822d1803bafc8644180b
                else
                  0x900618311428131005282b0590a001182813121bd7e08005190590a00218281412052f2b53a00218302b0590a003180590a001182f10330b12052b05120802900a183332080b05132e0512100c98041834310b05130553a0021814130b1413121208141214080805340b2b1408050b08122f2f2f2b0513322b0b110f0e0c9818182b13052e2b2b051228280b2528122b13050b0b280e11121022ba80051908130553a002180590a40f1813041018130590a405180404181302b68a80051953a00218281304091813140590a00218101328342b0513120a0d0c072f01172f08250f332e31120d0c0e0f0b13130e0b0a082f0e310d0e1131312e0d0c3311100f2e0d0c330d0d0c0e122e122f2d0d0f100e11080b0a303033312d2f312d332d302d312d2c2d2c31322d343431300f0e0b2d2c30302d100e0f1333332d0f03bafcf8711804f1e4807918340f0e0b0a30121313120e0f0d130a0e0f113030110f0e2f0f1233120f141412130f0e0d0c0c2f12110b2ca68603180b140f0c0f0b0a6e4518020818322b11100d31322f2f110d103112102b32101133333331103014110d0c1303bafc8618180b04f6800a180b2ca6801a180b2ca682101803bafc8618180b0f0c0f12312f33120b3403bafc860f180b0b120c0f0d12120f140f140c0f2d140b0a0e080607011700048218300481186002ab182688d5f40a18333331302f03bafcb204182b33302f60029f1803e0029e180589c3de97f60618302b323134342b302f0e2688d690081803c8e8aaa84b182e32303333323101f0028918029a42180ba0028718322f3230302f322f33322f162f32332e03c8e7fc98071803c8e882e001f5182eb2c9c5f84b1832332f2e312eb2c783a001183105f1868006190f2e2eb2c783a006182eb2c783a003182eb2c783a006180589c3deb0a006182f313031302e0589c3deb0a001183434320b0d0c070d0d2c313232333331300ba007182d31302f2f333204f68605182d2f04f68603182d302f2d2c0e03e00390183230320f2d30342d2c3100038518333130332f3230320f330d312d342f2d2d2c0e0b2eb2c7e48602182f33312f2d2688d8c0101833322d2d2c0e3111342d2d2d2d2d2c2f2f33322f31332d33114ee008182d2eb2caf9920f182eb2caedf20718312f312e3304f68018182d2d2f312f31312d4ee4081804f68010182d04f68206182d333234322e2e2d3133322f2f2e0d0c1007ffe006190589c3e4a9c602182f342f2d2688d8c0081803c8e88aa020182d2d2c0f0e04231811332d2f2d2d2c1112112c332f331131332c2f332c3432312f0e03c8e88aa00818330e2c2f33162f122eb2c7e48005182eb2c7e48002180589c3e4a9c00518332f2e2c332d0589c3e4a9c001182f121105c4e08006192f2d2eb2c7e48005180589c3e4a9c008182d
    else
      if i < 93 then
        if i < 77 then
          if i < 69 then
            if i < 65 then
              if i < 63 then
                0x519050e130e0e0e0d100833100f080e0a30250f0801170a0e0a120f0e48261828052e080e0f13330e0a100d2e2d32120a111412121105121103f8f3deeeb984810519054ee007180e0e0a0e0a0e100e0d080b0c0ffd8a8b82d1051901eeefdca8f081051905000699182f2f25120e4ee604180e0f0f340e0d0a0b0ffd8a8b8a91051901eeefdca99d810519050006871801f00d180e0ba00684180015184ee61e180e2f0f0b33302f0b3233312b33250b0b142f120e142f2b0b2534322525140f322f0b0e0d0a080c2e320f12120f050d123125110d0e1111110e2e0e1214140e0d0b08110d0b0532312b2b310d100d12320d1005320d11100d11310d100b1de390c4b9ada10519051de390c4b9ada1051903f8f1f6f48aa881051905120f2513121313120b1134111111141111142514100d080c0a0c05190e5e180d0b360581180d019dc005192401c61857e002dc180d0f0e6802ac18050d102f32100a130a19a88004ef18250f100809ec800519529004e91805b7d004e8180d10019dc00519000297180bf402df1857e602f3180d0e0b03173010312f302e0a0502c8c00287180284d004d41833320f14b3f0028218000281182a32310f0e14250f2e10332f0f05102f3219f6e866182e302f01e7f984631810110a14b3f001e71833120f251314b3f001e118108ae004ae18120f1414140f0e080b01fe7f180f1de393c0f7a7a10519300a03f8f29acccaa4810519080b0513130a101de3939aeed3a10519080b122b12281128100a0f01fc01bc180f2f2b28122b121434110a101de393e6fffba105190830122b32112b1228331208281312112b280f3434100a05019003e51828252850f42518110f100b2a331105302510120a252512110f120806bc03cc1825f003cb182a28333332102f2833140f130f100b2814b28003ba180582d46a180f2a2825321134130f28282814321114140f0b1033332b051208332f0b08122b332833333433081214281205312b0f0b2b2b333205252b252f120825080b0812340b3333310b0f332f05121432130b2b253333120825080b2b280b0b082825080b08251434000519080b0f0a0e0d03e005192e112511083ad001b1182a280f130f0f0f130f0e100b01a002b8182a2531310a2808310417112828130a0b08053234251414140a11130a0a0f33140a082f0a081096b802931825080f2832333333080f143213a0181832130e2a131212111408323114340514081211140814140a0b10132b111208050034183246ebcaf897db8a81051908111dc48005190811052f2b322e302b30333211052b142b2b2b0511081205040318131334131211253232302b2b140525100b05301408110ba017180f01f00e180f080f0ba013180f01f009180f140f341328303313342834130f080b080f0e0a1413080502
              else
                if i < 64 then
                  0xa05b7d001a31832312d110c101de2ffec9ab0990b182d1300121811322e33312d313003f8f09ceaf3bba111182d03f8f09ceaf3bba3071803f8f09ceaf3bba1131846ebc3a5baffe0a714182d03dce7a0018a182d33112e0f1412322e302f2e2f0f33312f2e2f2f0f2e0d0c0a0709060b8ede916d182706322627130632110e2727141306270f0e0d0a13330d130d131113100f270726130e31310e2727070e30330e120ba002ac184ee002ab1813340e0d0002a6180ba003180e272616330e310e142631260e0d0589c3d9a0800d18072e2e2e2e2e2d312d320589c3d9a080081807143030343132340707140707340589c3d9a0b004183107343407072d2d14060f0a090c3601ec180d1de2ffec9aa4810f1803b1d801e918310a310581ac011826330a310a2a2a3413090bd209181de2ffec9aa48102180a312a2746ebc3a5bafad08101183311122a2703f8f09ceaf2e881031803f8f09ceaf2e881051846ebc3a5bafad081061832333409333270401803e001c418271226141110140750f00b182a312934122a303134120705829801182a05829801182a07058298031805829801182933141650f00118070750f00118070705829802183407060f0e0d028441180cd441180f0d0e021801d6e401911811183d18028c3c181413121de2ffec9aa481021833312746ebc3a5bafad081011831131001fc05182a2746ebc3a5bafad08101180a1346ebc3a5bafad08103182746ebc3a5bafad081031809133110120c9a7418103409182a2746ebc3a5bafad0810118330590c46d18101255d46a181103f8f09ceaf2e88105180a0703f8f09ceaf2e881071846ebc3a5bafad08107180a131312310a0a54885c180592b45b1813100d0f1312120d1310131214130a0746ebc3a5bafad081011831101312132714131105b2fa3218131027141305ab94391813121012141414130d0290081827111027141314120c9803180c98011810121210142646ebc3a5bafad08101182911140a0703f8f09ceaf2e881021846ebc3a5bafad0810218330a26132613110c980e1826131426301446ebc3a5bafad08103180746ebc3a5bafad08103180a140a13120d0f0e0c0b011702170e0f0d360f1810332b1ebbfa05193211100e0513051313100b0f0c300b0b31100d0b10120b1414300b0d0c0a08050baa8c8d9505190192cff1e9e10519080a0504f6e407190002a4181de2f9cd96aae1051903f8efcae4acaa810519081003f8efcae6b68e81051946ebba9e93c5a68105190803f8efcae4cee48105192e2e080d1003c8eb90a00819040a181111081311122d130d08143232141408110589c5ecf08809192d080b140811100a0c051de397d5e98ea1051905360a181012111012252a1212110f0c0b082f0e322f110a2e2d2a0d0a2f100501eef1c0dca4c1
                else
                  0x2f2e273227132e072e270f0e342e12273110272f2e332e300001df180001de18332f2f3027273434273427342f33301106312f2731322f2e262f2f2f2f262f2e076cb386041831322e342e312f3326312f2f2600071831262f332f31333331312f2f3326263134330e103007182f270ba605182f01eca004d518333231272f2e38a004ce1833323131312f1333333229cc8001821831343326332f2f2e1003c8e7f0b00f1802bb8004b81801f052182f133207063029182f301418001f1801f050182f30320032183131313013d88004a41801f20b18002b180ba649182f21e0049f1821e0049e1801eca0049d180ae8a248183233263202bb800497181301f221180ba642180f0c982a1830300f182f3326313026333202bb800487180cf81e1857821d1833303332333133311357b0131805a6e8121833120f263233333231323430333333320ba626182f2733323131313130272731333030303213d88003d71813d88003d61801b1988003d5183226342726343134102626303014263130340f0e0d0c0b0a2eb2c6b0b822180589c3d9a2902618302e312e121232313003c8e7f08c3818102e33332d1132321032303233110c302c01f99026182c312d2c313132302e332e2d323112112d2c332c2c2c2c2e185218333331320589c3d9a29001182e310589c3d9a29003180589c3d9a290011832342c300f07302e0c14181001f6141810302e2d2e2c2d2c01f60d1810332c312c333033322e310e31100f03c8e7f0a003182e2e32332d342eb2c6b0f801183333300589c3d9a4c00118322d2e32323332302eb2c6b0f8051830303431122e33303033303234300f0c07060b0001190e5c183601a0180f02945a182f2d27302d270e5d180f063232333231300e60180f0c302f2d00291831312f2d30302d313000721802900289182f0730122d006b183031270067180290018d180f06322f2d330cd40188182f323126330f50e41e1834330f0d10313230360192180f260d3010120d004718333231313333333230003d183678180290018a180f0c302d27302d312d30302d270630302d2734272634302d110c0bd6141831272731320627273201fe091801fc0c180bd60e18112731262631122c2627272d260734323311100f260d13263333312d01b78b940118300612302d272d322d2706272d26262d120c332d2d2d272d323434272d330633323130323432130d31312d2d32312d2d2d3310072d2733330d122d33332d330d260d34262d120c1113111027270627132c1306270d0c12140702900218322c34029002183007140c980118322d02900d18322c2d2c313130312c2c3130072d0c980118300c9801182c0c9801182d0c9803180c980118323031140290011807072714302d312d070c9803182d1407060f0e0b0a090ffd84c082b70818
            else
              if i < 67 then
                if i < 66 then
                  0x61834342e2e320f11100616162688d4800718072d03c685c001182e121110000b182eb2c6b0840a183303c685c002183233113311100712102eb2c6b0861618071211101334131034122dda8002182c0f141303c685c001182f03c685c001180f2d14100589c3d9a0a003180589c3d9a0a001181214121007060c9848182f2e2c2e12071127310d0c01170e2f2e2c1207112c27311107002e182c312f2e07120612322d0d2c3232130c1a1832120c0d040d181202170f0e0b18120e27000b181313123adc02181334130e1413122d0d130e12111053a0021803c8e7f0840618070590a004182d2f2f322dda8005182dda8003182dda80051803c685c005182d2f2f2e2e2d03c685c001182f34320706045618112d03c685c001182e33320e3418367518112d03c685c001182e120e2f18366e18110590a00a18004c18323334342f0e2818004518366318110590a004182f2e365e18113338211811120039182dda8002182f2e341303c685c001182e03c685c001182e2d03c685c001182e120e0f1838111800291836471811062d120713072dda800218330e120714131406363118110590a00518143427071213332703c685c00218072f120603c685f404183403181303c685c0021826131211132dda80031803c685c00318342e13341203c685c0011833271303c685c00118132d03c685c0021803c685c002182f2f271203c685c001180f270d1403c685c001181312141110082c1111072613040196180e01a0180d070001dd180bd001dc183131302f2e070e01a6180d06003e1803bafce801d11803c8e7fbd03c18259001cf183131302f2e0d5001c8180d0cd401ed180d31302e0cd401ec182d2688dbd82b180e31162e8403f1180c03f01832312d333332302f0757e001f1182d27102d11100001a91805b7d001ec182d07313027163f8c01a11803c1c403d6182e8403d5180731323127333332300f0e0003c9183227310484018f18323327312e2d2d27272d273205b7d001e1180d2733019003b4182d3203f87b1818807a18273231322d2d2d32322d3134332d3130272e0f06312f36d3d001cf182e30069cc001cf182e0632322f65f401c418069cc001d0180e073601f1180d360418113211143231300f0e33102f05d006bd1803e002fc180002fb183131300f0e07003d18302e27303201eca006ae18302727273333322e0f0627116001ce18313427302d80069c180bd608182f05d00699180e01c518313133333002bb800692181802d11806880e1832332726313002ca1831311aded002c718343131323301f002c11832313231323434302f0e0d33310f100e1332111233121110073127331333272f2e100610310f102f2e33312f30161212333032302e3212248002881812323031073427312f001818068e01fd182f2f27300e
                else
                  0x1190289e480011903c0a7e81018300f181144ffa0011918ce800119112cfe800a1803c0a7b814182706332f26131230071811073403c0a7b803182632141131273114100d080c0b01170a0117000f1832333333310f332d302d142c10110f3232113131303432110f060012180026183132332d2c3333320f044018272732142d07314ee00e182d04f68010182d2d33324ee007182d27041733332732322d2d312d2c0f312d312f272705170d0c2c32120f342f270d2c111334330f322f2c32332c2f2c2c2f07103013322c12072c07272d273107311312333231342d2d3432131227332730313133272c27120f060e2eb2c6fee0051807302f3013060e01f017180d2eb2c6fee40218332730330e4ee637180d061707172732091711262f30313113120e0ba204183327111214141333271326300a17114ee404182734301326123030110e0d2727130b17272f2f26272727340e04f6a004182f0f2f072f320e0d0c080c170b3133313011333332323211100e0f0732312f33110e10312f130d0d0f1003c8e7f09666182d2f140d2d320f100e084e182c320d0c1110111130111031302c1130300e0f07060d30313232302d312d31302f2d0589c3d9a1f0041830333031300f0e0701172eb2c6b0f801182d02172c32300589c3d9a4c001182d330589c3d9a4c001182d300589c3d9a4c0011832130e0706312d2c313230110e070e31103113131007302e2e272e27300d0c313113103102943b181410070e333227342727270e11102e272c3001900c1900018118072c07301327323027322727330e11063210070d11102d160c122d1310070616311406061413112d0c1110073133312730273026130d2731312d0d30131201900b1901900b193033302d120c2d310c07c00d19131127273113123112141310140733330d0c34300c071407072d302714160589c3d9a0800a18070589c3d9a08010180727140c071407310589c3d9a08008180716073014072c30070714060e0f080d322c332c2d313234110e2d332f30331211011712112712302f3033141302901b18332d2c110f34330f0e10071431070d2c13130f0c0c2f34110710060c980e1800471800039f18332c342f342e2f332c1211100039182d12110c038e18312dda80031803c685c00418342e2e13341210072d122f2f2d070590a00b1833120e14b3d01d180733330e2d272f2dda800518342d2c340f03c685c0031803c685c001182d2f321433333203c685c005182c2c2c2d340711101333072dda8005182c3131310703c685c00118313307120590a006180002c9182e342f2f11332d2c2dda8001182f03c685c001182c33110002ba182c3303c685c002182e2f1107130201ef182d03c685c001182f110d11070002a8182d2dda8001182d2d3303c685c0011833333203c685c0
              else
                if i < 68 then
                  0x302c0589c59fc4800118312c14120e0ee28001192b33120f1058361830313013332c2b332b2f2b324ee628180e0184f28001192eb2dcdda01218332eb2dcdda002180589c59fc48002182c2c3334320589c59fc4801c18300f301334343013120589c59fc48004180589c59fc48002180589c59fc48003182f30322c140c312b302b0f302c2c31340e0d08070a060117093602190b001e180040182eb2f3aa8c4f182d32312d2d3231300f31320e0e2e3206330d2d2d130ba00119332d112d0e100f0021182e2d30333134311000181803c0b7f003180589c7999bb001a1182d2e2d100f0703c0968607181103e0071916c20819303332142da1e0011903d49ba4091934110e50d802d3180582da0393180d0800018518323233323110007e1832333231100078182f2e332e3332100d006f1832323332311000681800671838a001190389e001192f323311332d33321007005a182f27333332300d50e601b0180d0050182d272731300f2f27301150e601a3180581f801a2180582dc7b182cfdf80188180d0e312f3332070d32312d2d31272f2d312f330f322d31112f070e322e070d0f2f272e0f2e2703c0b4d00c182d2f27272733322703de88c20519040b18332d322f32272f2e3432133234332d1110312f2f2711302f3133331132312e312f1110302f323031343130272f130727332f2f3134310389e0011918ce8001192f2f01a0051827132727073330333233302f2f27330e2733273012141622bee0061902101830040f1813112cfe8002d0180002cf180002ce182727302cfe8007182cfe80031803c0a7b808182f2733341216271403c0a7b80318272730110d06312f3133312f38a001190389e0011932312f131312100582dc07182eb2c6b0801318073230312eb2c6b0800e18072e072cfbd805182cfbd8021803c09a9004182f2f2e2e03c09a9002182730132cfbd80518141314141303c09a900318332e3007060d13332711103114313030070f1112343127303233321012270f331110312f2f2f2f130727120f103233323327272731273016142714342713060e333311303231103003c3cac001192e1307120f0f0f0e2f3327270f2716270f32322733112f32322f071110333027330f270f0e14141413123127301603dd820c1909c25f18273127321431130613111033303433072f3331300581ca04182f270f12312f3127261b18273003bff88c011834142713060581ca1f183231322f0389e0011927322f03bff88c0118261311313131141310302730270f33310f2734310f1216fc0a1927123126272703bff88c04181216fc0b19019dc001192612261233313016301430340f0e2cfe8011182cfe800218322734262cfe8c1c180c1b18302218112f330589c3d9a0b009182f2734271103c0a7b8031806342705c5aee0
                else
                  0x8c8001182d13331210110f0590a003182dda8411180c2f181103c685ce0e180e0d18362b18112dda800a182e140b2e2d330f2f111226eb8cb404183403181326eb8c8002182c1312111111130f131103c685c0071826eb8c800818340d342e3411141326eb8c800118343426eb8c8001182f11121008060a09070117052688dfa017180c320f102f2e03c8e8bee615180c03e0019618313001de9a9a019f1831300f03c8e8bee613182c30323333320f33322f2f2e3001821816fc3418323314b3f6018a18300f007b182f332f2f312f2e2f3313d88004b5180f0e2f323132312e0f0e0f0e312e32342e302c0b0d313033324ee602182e302e2d03c8e8bf800318332f322eb2cba6f80118322f330e2eb2cba6f804180f302f0e0e0d0c0b04f68c1e18302e2d3130301332312f312e02c89201d5182e333330323114b28801cf182e2e2d323134100f0b0c2e2d300f03c8e8bee61b180c2dbe01b1182d80011934342e2eb2cba6880c180589c485c7ba0d180c0f02bda801af1803c8e8e0c003d51802bb8001192d2d3431312e2d2e2e2d31320c0f0b080a074ee01a180c04f6861b180c31100e0ba004180c31302f32303033320f2e310c333004f68608180c0f300f0f0e34300f2e300c0b1001a818268996d00d180589c5d0e3e602183134312c03c8ebb6d836182c2c2b1110300a180f03c8ebb6d80818042d180c2c182b33331612312eb2e2a2e005182eb2e2a2e007182eb2e2a2e004180589c5d0e3e0071831302c31302c2b2eb2e2a2e0011831141beafff005192c0589c5d0e3e0011831120f0c2c2b0f303233120f2b332f10332b320f310dc869182eb2e2a2e00718312c0589c5d0e3e011182c2c2c2b0c2c0c2c342c2c2c2b32302b310f0e070d3231304ee4021830322e312d100f0c2e2d2ca6f802180e2d0f0c0b300f2e04f6aa11183330332d100f0c0b04f68608180c3111100c2d2d332ca6a001182d31100c0b0f130c0b2e3233110f3d8404190c0c0b322e2e34312e2e2b110f10084eec0618322eb2dcdda00318330f302c32110e304f800118344f8001182c2c0b0e0d03bb85a075182d1110330e0d0c332e2c302e0c03c8eadcce6618302e30302e0c0d03c8eadcce28183232310e0e2d2d0e14110c0b32123332310e2d0c0b330e0d122c0b131313131211102b312e0c2c123232323331331209aaf02d1831313434330b2e0c132b0e0d322b110e0c0b0c0c0b2c0b31131258cc8001192c2b4ee009180e2e2c2b2c2e4ee003180e31340e0e0e2e0d100f019dc00119268989b80e1801eca00119000c180ba04d180e03c8eadcc041182c2b2b2c11100f01f010180e03c8eadcc00e180cc002180f33100f2b3333303130310f122eb2dcdda006182eb2dcdda003182eb2dcdda006180589c59fc4800818334fcc4b18302f332f2b13
          else
            if i < 73 then
              if i < 71 then
                if i < 70 then
                  0xf0f2833342534100f0e0a53a002183213130a0055183405132f120a53a00318333205140590a0021825140a080d0c0b0715170a0001ba180f4ef438182e2d2d130b10132f110b2b0b250b11100d2d250b0b2f2d0b2b130e1003f8f19a8cb3e681181905130b330e0b250b122b2f122b120e4f8002180e050e05051404f6f80118140e0b0d0c0a070833332f302e302f312e0396b41b1931322e342e31300c33312c302f2c311004f6a015180c0397ae2b182f322f2c312f312f2c100e2f322e22ba801819332e32330e2f333333322f04f6a0051804f6a0071804f6a004182ca6f8061833322f333232342f2ca6f8021816342e0c0b0d0192d2869081471908050ffd93e3df911d1908050ffd948fe3b11d1901eef0c7d0b6811d1908054ee01d1901b6c2c81c1928280f0c0e0b361b180f3619180f0389e018190389e01d1914140c252b11100f001d193232140f080c0c0f080f0f0c0b0e0d0a071817061d170904333232311003d8c004c7181dc48004c618606d182c32323132332c300d0b0ba609180e03bff2b001182f32110e30302f26b4fbf001182f134f80011830100f0e0d0581a610180c1333123089e004a21801eca004a1181010300d2e3232100f11320e0e0d30122e0d2e2d32312d3231302d8004861831112d313133123006330e0d2cf58005180d131212110e130d2cf58009182dad8003ef182e302f322f2f1311141626b4fec0021816142d30302f26b4fec001181413060c0b080a33321101800918333332310e0d362a180f300d0e0318312d103232300c112d1001fc02182d10302d0c0b0c313331100d310d333133312d3110060f342d0d1233330c0c2d12110d122d0c0b3334120d300d343130120631143333310c98021812330d0f0e0802901a182c313333302c0c332c332b2c2c3331321112312b3434300e0f0d00019f1853a00f18332b312e33312c32310e2b2e0e0d10360a1811360918112c26eb8c8001182e12113214142b1411100f0802906f1807fe02bc18303231333310162b120c160c0c0c300c140c0b080f1212323332310c120c0c0b330c0b13123012302b07fc071830330f143013302f302f2f1434121108332f110b30302b30330b2c2b302f0833323211103208100f120b0c110c2c0b120c0f0b111313131313342b313013311312080d0e0c9807180e14330e0f100d33121211100f132f133412110590a003180e0f111233332f1212111053a010180d312c2c2c140d2f001c182e2c332e2c0f100b0c98131853a04518130b0c3231300e2c312e2e0e342e31100f0d2f2b320b2e0f11122f11142f13332f123411121233110e102c0f2e2b332c2e2e132b2e2c0b2e100f320e2f2b2e0f2f2e10110d53a00e18185218300c130b12110e4f8001180b32100e0d1210300d0b2dda8004183033120d26eb
                else
                  0x14320932090b0a2b32311209310d290a2b2930341208133082baffc9c7cea51018120d01a06118283013291329083334111030130d121133111034101430112d13342834283013312d2d2d342d13101203c8e7f0801618090290021803cca2ec8022180903cca2f898191803cca2ec801818090a03c8e7fc98171803c8e7f0801618090290021803cca2ec8003180b0c9801182d0b0a03c8e7f0800618090a140c980118340a0903cca2ec800e180902900618340b0b03cca2ec800a1803c8e7fc981318090c9801182d0b0a14340c9801181403c8e7fc98041803c8e7f080031809029002182b09090c9803180a2d09080f0e01174f8001c1182689a4f42d180b070600291803bb87d60180180b40291801f004180e332f320dce2118324ee606180e5ca81e18342f34340e0d070609c1f2c3dfdc800118342e09c1f2c3dfdc8001183112070589c799bac002180589c3d9a0860618072d1409c1f2c3dfdc8002182d3407060f0b0c3312110d102e0f0d0c070604f68607180d04f68606180d33320d1434340d0c0e07302d313210342d313130270f0e006618131231330e34140e0d0e0d323110332c120e2d0d33332c32133110301330130fbdc04618330e0d0d0d0d0d34342e2e0d2e0c070f061012110d060d0c0e0ba62b180d060ba628180d06134ef42418270d11322e330d06100ba61a180d0ba618180d18161826263311100d360b181134031833330d1333331211140d1411100c0b0a09080ba005180504f6f80318751776170a018717054ee00284190504f6f8031862bd9102841904f68602991905028317040301170284e503a918108c9703a81805108c9d131913171417080500039d1810100f1100029c181309ec8018190e0d080a0c0003901810120002911814140f080a00038718000386180003851831302e0f0d0c980b180d30281128300d2812110f53a002180c101812040c181202b68a801d1913121dc4801d190590a0021808122e2dda80011828132dda800118282d0812110a0c0b070baa9c999d2a190192d18691812b19050ba610180d0ba614180d03f8f2a5a4aea6912e1946ebf9d8f2c3d0f92f192525323331100d3146ebd989ad85f68d2d1905123330312e051246ebe0a9a085b0bd3019252e2e25122f46ebcc8390f48a811d1903f8f1b6d39a96811d1904f6f8021803f8f1e585e0c6811d193246ebe0a9a085b0bd3119050d0c0a0b08362f180d363d180d1de3859dd2f1a11d1903f8f0e182b0e4811d1908101de385c3dbc5a11d19103203f8f0e4cb98d4811d1908053232283350d005180581a606180f01ecc4191914282528343025280f0e0a0d323308111308110511140808100a323003f8f0e4cb98d4811d1908053227c2f8161933330830038fd2c017193308110a303008111308110501f00a180f0f
              else
                if i < 72 then
                  0xd0d09081304f6a004182ca6f80518090e0d0d13130d13080b0a0c01171033110f12092e331008112e32111028132e13029001180e08100f0c0b2edaf08fc40189180c2f09100b058da2f192bc0183184cbf9fabb2b00182180c0d082b080b100f0c28110b090b1102bbd6a003190b1212110c0e3331300f33300c0908332e01a2ae94d6d0f5e044180c09331210332e3316e99da5c7b8a3cc55182c090019180018184292aca05018004f183230331101a2ae94d6d0f5e036180c08322e320c0909082c3309090909081016130903c8e7f08004180913092e090810320f1212120f0e111311111031323232330f2f13121401a2ae93baf3afcc0a1816e99d938f9fee980a182f130e14091401a2ae94d6fd8480021912293410291409293309142914080c0b0d0a0e63f78a9a8d02190d0aeff085a5f302190d01a2b19d938e95011901a2b19d938df90219149bffae8480d502190d0e0a01a2b19d938e8502190d149bffae8480e10119149bffae83fff5021902d6c3c8cdfea7e102190d0f040718100010183617181001a2b19d938e890119149bffae8480a502190d320a32132b282d29321110149bffae848081011902d6c3c8cdfea48102190d14283428132829142d132d0b029001180b02900218280b0b0a100f0e320e1101a2b19d938e950119149bffae8480d502190d0b0a4ee613180b102d14101113100913100d0f0b02d6c3c8cdfe9ee1021914140d111313149bffb1befba10219149bffae83ffb9021913149bffae83ffe902192ca6f8011813130d0b0a011702170c09c78fe3fff9a80f182d32322f110b30302b121133322b0d0945cda8ac471813310b2f1230142b2d2b1109082d300930302d09082d2d33320929131206c9abacac28180421181308333332143413113333102908292914140d0f03c8e7f0800218091409340911302d122d09141214142d14080b0a0e0c0189180f36019c180f292f31149bffae84808d02a118149bffae8480996a1802d6c3c8cdfea485029f180d0a149bffae84808d029c18149bffae848099651802d6c3c8cdfea485029a180d08332a092d0294231802840292180cd40291180f0284028f18290f33320d31140ce017180bf6019d180f08100aeff085a5f307180d130cd401a4180f1001a2b19d938e8b131810684418149bffae84808943183082baffc9c7c085019e18112a09110bf4019c180f100d333082baffc9c7c385018e1811141411100d113228332b32110a0908290d01fe111801fc15180bd61818113328330bd615181129340bd61218312b3334111202d6c3c8cdfea3a501c918320d2b2d08162b2d282829142a08080d11100f2b2a292b2a09102a322a32090d322b322b0a112a0d09082b312b2d09330a313409311313131314091332090813093229130b293310322d3209
                else
                  0x2172ca8a00d192ca9800d1903bb90d00d192caaf00d1903bb9bf00d1903bbb2b00d19268cf0800d19035387f3a301190504f6b204183133100f60721803e0711803c8ece7f60618102b3231143431100f0e120b0a3303c8ed80a001183133320b03c8ed80a0011831130b0a149bffae84b7c10119050d0c0963f78a9aa501190532333332310b3031120b0a01a2b19d9395b10119050e4ee08001191c86f5c005193411120f0c100b0a302f302f2d0e0c04f6f8081810312d3431300f0e07ffe0011903bb96a00418360b18312e122d03c8f2f9c001182f121105c7e7c0081903c8f2f9c002182c142c1411100b03bb96a00518322f330f0e14268a8880021803c8f2f9c00218123134130a100b63f78a9bf1011963f78a9a9901190aeff085a781011905090801170b2a0a100f0d12110b0e110d0e0d0f0b0a0c09312f34310c100b04f68607180b2f0c1232130c1403bafcf80118140c0b0a0d092b2a2f0a0d11300d0b0b0b0a0c0e01eeeefecfaaf109191de2fcf19be0c10a190c0d0aeff085bdf106192d11100a2a10110e0d11122a11100d1212112f0d11100e360d18110e0418360b18112a1236081811333312111414141411100c0908061707ced0991c182e310933071709080d0b12110903bafc800c18094fd804183009110f122e13121211080b0a3645180f01fc101831149bffae83f4810818332b33283201fc0c180bd61018310b292a29342802d6c3c8cdfdd08103183082baffc9c2a8810718332b282808290b3082baffc9c2a881021801923d18333082baffc9c2a8810218283303b1d80183180bd2021828331211100f2902d6c3c8cdfdd081031802d6c3c8cdfdd08104183082baffc9c2a881041833282b3328132834112a2901cbf402182a292b01cbf40218293001cbf4031829292b081230171831149bffae83f481061802d6c3c8cdfdd08108182833282b32313132133102d6c3c8cdfdd08102183082baffc9c2a88102182b33283082baffc9c2a88101182834123211103082baffccfda4b1181803bafcb01718301c1829000c183035183102d6c3c8cdfdd081091802d6c3c8cdfdd0810f183082baffc9c2a881141829290b0a0c1718302418112b3112029013182b0cc81f183329290b2b2b31343082baffc9c2a8810118341102d6c3c8cdfdd081031832282b02d6c3c8cdfdd08101182b3082baffc9c2a88101182b1312300c18113082baffc9c2a88105180b2928330a3082baffc9c2a88101183428341211293082baffc9c2a88103183082baffc9c2a881031829282b3082baffc9c2a88101182b1311100f0e0d0c0817050117090e0b0f03170b0b0a09080d2e092ca7b43e180b0b322b0b090d322e2e2b2d2d0b0b09080f1211092f03c8e7f0a00318090d130d0f09080b1409090e0d09090d11120804170912
            else
              if i < 75 then
                if i < 74 then
                  0x5a180ba65c180f100f0d0d33120c3023180f120d0d0c04f6f82f18100d0c1201f2101801f244180ba655180f330f310f320f0c0f0c32160f0d04f6f81d1810300a180f0d130d0c03bb98c2121812112caace161810311301a2aca5a6a9a5a2029c1816e98392ab81cfa8029c182caed023182c31120f0f2f31121313120f122f1213112d2caac001182d332d2d2c0f0f1313132caad028182f132f12100d0d0c0d100d0c0d0d0c0d0c3134100c2c14160c0d141114100d0d0d0c142c142c100f0e0b0a09080711142eb699c29609180b0f0d121012100f0c1110131003c997dcd801181013130f0b0e2cb1ca131801a2ad96cfc3ba803618310f4cbeb6f0f8c002e7180e12332f310d312e3201a2ad9e86f5988002dd183234110d1016fc5a18019dc002d61803c994ba8013181003c994ba8207182eb683a5b611181009c785b8b395a002d0182e2690d3e002ce183232322eb683a5b60e1810332e3203c9ace48002c5182ec7d5fbb64e181332322f2e342e32100d0c03bbd480081809c785b8ae9fa002b71833333231303015180f268dffb813182c32312d028c081834111316e98f82e79be5f40118131132333131333132103303c99782c0051803c99782c002182eb697d9a005182d303130332eb697d9a00318303331120f09c785b8b88ba0028c1801a2ad938797ac80028b180e0b090a08312e2d112e123231100f4ee40718322d2d0f3210111313102d32312d333410120d110f0c0b323232302ca6f80918122e2d0e303212343303bb80c0011833340e0d0c0b0a09000b180c3518102cc0a0081803bcb0801e1813140d1410110c362a18102b12100a131432101112121011001b182d13110d10120c13131312110b122693ddc0031803c9caa8800418120c1312121312103213110f0e019c8ea6f21d18322d2d0a312a2eba94ffd814182d112b2693ddc0121833120c01c29881f025182b2a0a2a2b2a113433310c2b110d2d2d2a2a2b03c9caa88004182eba94f480061833342d2c2a0d2eba94f48001182c2eba94f48003180bd201182c2d0bd20118331211100f301718112693ddc0061803c9caa8800718330d0c0c0f181112112b1303c9caa88002182eba94f48004182d0c2a0d2eba94f48001182c34123211100c98011814140b02900118330c980118330d0c2ca8900c182ca6800b1803bafc800e180b029008182c0b12302b3116e98fb19df0a4d8091813340c980118340c0c98041816e98fb19ab59cf0181816e98fb19ab5a8dc0a1834120b029007182b2d322d2d34130c9801182c0d0c980118300c98011833310b132b132b34110c980518320c13330b0a0f0e090807034ef40e1904f7b40e190304f6d40e1904f7b40e192caf800e1903050662ba91011907ced09903190562ba91011962ba93011907ced0990819050117
                else
                  0x5149bffa6e2a4e102194ee0021912100e149bffa6e2ffd902181310133082baf892c7d0a101181313120c0d0b0a080061185387ef93291807dde6809128180a02d6c3c7feb1fbd90118322f0e01a2af979de8ec8002190f1413030d0c0b0ba611180c0e333082baf892ccb58106182d0f0c0e0c2c310e0e330e0c0d0b058dacc4b7a002194cc08acedc8002190f030a0b89c1f10f197991d5810f190507dde6809137180a268bd2c00f1903361b180f31131603f8a3a29efac0810f1903f8a3ff8487a0810f193105149bffc2e5dc81021905d002b1182c2c2b0c2b1634143105100f0b140505120c0b18111111112533141423341211100c0b161414050f0e0d0a0ba6efd9a10f19050802190589ccd8fc800f190589d789f0800f194c91a4c584800f19030e03b002190ba6d6c7e925190192ac80aa810f190512e002191802190e511836018e180f0454180f2cb1d60518112312110a1411100c0e54180f0b250c10007118360191180f09c287a8f1e8800f1901a1e29f85f0e0800f19034ee0021923321134130f0f0f14130c1004f89028180c02900196180f10110f2312110f0c0cd4018f180f0c23120cd4018f180f684b1814030c03230c2f2f0334140314160c0f2311140a100b310c250c0a10050a252510121011310a100c0b01fc1418110a131201fe06180bd61018110c0b140a1313120bd60a18110c0b140a250b322314030b0c0b0a11100f050c1313110a0305123211111011110c110c100b2c0501a1e1c2a0e480800f1903050c0c3082baf8928d8ab103180c2c2c120a25232311140c34030a100c12050a110c0c0c0c2c121005130c120c130c230323130c161011120b300a18111111332a2a1312111211102c0c2b0c9801182b0a2b0a032b1431140c9803182a2a121403161646e1f5e2e0b2f0810f1916031446e299a5baa3d0810f19050f0e0d0809021707060465a005a21803cca7ee9820180c2ed8fbfdae44180c058d9081b2e8421809c6fcddeaa880059c1800401804f6b03f1813320d01a2ac9bbdd8a580028e180c0e0b11100f0f121010100f110b50e42b180583842a1804f6d401fd182caf8001fc180b0d0e50f024180d4f8059180b0e2ed8fbfdb001f3182fae01f218058d90819ca001f11831312f1004f7b401ec180b4cbdd8dd9a8004f21809c6fce1a5a48004f11811340b0f67a83e18300f0b01878001e01813133333320f0f0b09c6fc87b88be401d71801a2ac9bbe84cb8c4e180d0e0c3b9e8401ec1832110f2e33330d100c0d0d2d0d2c110d0d330d0c100d312f2f058f9012180f332f332e1009c6fc87b8dbd42a180d459bb08004b7182f2d3030302d0f110e12110f0f2f0f2f0e0d1058c8211805b0a823180d2d30120001941813140d0d0d33342e2d16121310110c0f140c0d30131801f2151801f2
              else
                if i < 76 then
                  0x140a291403f8a2f7b59c8081161903f8a3828fd3d08116191403f8a3b0c29a808116191414140502902e1802d6c685cb93a08116192b252514001b1813140018182b14001518130b0a2a1409342434252934250b25160a250a141330301425342b140425252913120b03bafc8018182b0c98011805290c980218052b160b0b0c9801180b0c9801180b0c9801182b0c98061805291313120b10290b0a0b090504140b050b0b140a02901e180b2b29291111291111102425313411100b2a2a031734041709091413130a111814120c98021829100c980518310a1025330c9806180c98021831102910122a1231140290111809c1eefae6fc800a18342b3325340409c1eefae6fc800418292b09290b1414140a050b040b0c9801180b0925090b0b040c98021803bafc840a182b0b14090b0c9802180b120c980218250b310b0a2904050c980418252525133125310b091431343133311434253431252b252911143413342b25051725130c9802181329132b250906172a131133122525333312253311100c983218310504242513312910251111142b1414131113112a13143014000c18142514253404290b13292a09251331253310312b111314120d140a142b1425132a13011725fb04ec18050bda04ea1850f004e918050ba60f194f800f19030607cecff504e21807ced0a504e1185387f7e104e018070804f7b40f19034ef00f1904f6d40f19030aeff08791e10319312d31312b100f02d6c3c8dbe9c08103192d332c2d0f3082bb80e1e4f88103192c140f0b0e0a090801a2b19d9cf89106193032110e02d6c3c8d8aec6a90719301330080e0d0c0a01eeefe3d68cc511180c03f8f0f399b1f2813d182688d5f0031803c8e7fba604180f2d2c0d322c330f0e0a0904f6861b18090d30110c02d6c3c8e2dfb8810919122c131212110a2f3413300d0c330d0c322c10110a2ca6a0041803bafcf80818320d0c0d0c2f0c120d120c13131313120a09080b0504f6bc0f1904f6d40f192ca9b00f1903018ee5910f190507cecfaf1f180a080aefeffaeca103e41801a2b19cb68bd103e3180a0d0803018edee10f190b89eb910f190501f2011825250310100f0d100f0f0d0c0e63f788f2d501c2180a0b03bb8cf00f19268bd2c00f19032525233130341425030f0e0c362e180f362c180f09c287cefabc800f1923149bffa6e1d68102182332149bffa6e2a4e102194ee0021925231001fc02182523231312313082baf891e9f4810118313082baf891e9f48101181423100c0f09c287cefabc800f1923149bffa6e1d681041825232312149bffa6e2a4e102194ee0021923120f141430140f0c0e0d0b0f80021907dde5fff503881803e002193003861809c287cefabc800f190301a2b19cb5e2d10318149bffa6e2ffd904181dde83acc7fc810f190513
                else
                  0x29290b0b090525142513330b14130b091434340b1413120d31170f290b09120b090b0a0117123030310a2a25130d011702170d2a1330130a1301170b2903bafc8204180b130b330b290b0a3312121312120d3102170d292d130b34140b12140026190b34130a03170b130b0a14141334341331302b3031120d0717081705149bfe8e92e0813c19149c88e8cab0813c19149c8cb1b2a0813c19149c93c38280813c19149c978be9f0813c19149c9ec3c2a4813c19149c9f8fd3cc813c1902d6c6e5f987f0813c1904132a12313034133410131029303031130d1233093312011711291434313431301234121400231912291034130d01170217120b290a2a292b332b311331292b2d09291112312d292d0b2a3411123233292d32320d0b292a343311100b09130b340b0a141133141033081e191412101210021e191114092b2b2a301310121133331433143331311616330a30130d2ca68007180b03bafc8202180b120b14130b0a1325131313110fdf940d181202d6c685cb93a08133193082ddafadfef081331931313014141411342510124c8ef7e78680091803bafc800d180b2ca6800a180b02d6c4fdfca880813319040b3132320b3113310b0a09c1eefae6fc8006180b050403bafc8005180b120b0b140b0a132b13103125251310132a14111113123325102525112514302514120d0009190b0a1434333414140d000919000e1901a01c19141301170217132b050d05340a133034340d1231050d2d2d34320d2512110b252b0b0d0b120b111301a0151903c8f8ecd80f191203c8f8ecda191912068e15191218cedec415191ccab5a7980f19112b2a120d0117110002190d13250d0d1314068e151912102b2a12330a0d0117021703170d051712132a333333330d2b2a143414330d05149c8691fcbc812819149c97fe83ec81281902d6c7f190db8081281904302b2a343305149c84d3d198812719149c97fe83ec81271902d6c68993fb908127190445f20619000419011703e690071900021913312a30011702170317041705170d06170d0717132a052a250d2b0b2a342502d6c4fdfca8808122193082fcc5a9a390812219042524240d342a3130143425140117131314141313140d02170317141304170d0517068e0619250d251330313131141202d6c685cb93a0811b191434141314140d330d3334333333340d05343434310380c3bcac0319100d110d0d11131413132513130d1401170217090b0a14090a140502d6c5f7a7f3e081161902d6c5faf0dbd081161902d6c5feb9c3c081161902d6c685cb93a08116193082de8c938bd081161904140b140a090b0a029003181333320a16140502d6c5f7a7f3e081161902d6c5faf0dbd081161902d6c5feb9c3c081161902d6c685cb93a08116193082de8c938bd0811619040b0a140929
        else
          if i < 85 then
            if i < 81 then
              if i < 79 then
                if i < 78 then
                  0x1414130d1110132a2d110d1211121313120d332b2a32310b140a0d332b2a14123113028ea9cfac1019120d01173225149c97fe83ec814b190431011705a89425191234343131323401170a0b0d021703170d10120a291134100d310a0d2d0a2d13132d330d120501a2b28499dc81471901a2b3ec88d0814719149c9f8fd3cc8147190401a2b28499dc81471905170d02d6c5faf0dbd081471934251434310a2a140d0b149c9f8fd3cc8147190402bbdd9e0b1902b0f8ae9201bd181106171103bbafd61419268bb5d61419268bb5d43119268bb5d603c9181112100717320a120d2d130b0b130a33322d10110b0a0a13141433120a17330d05149c88e8cab0814719149c93c38280814719149c978be9f081471902d6c6e5f987f081471904090b09120b090b0a10120a291134100d2d120b02e882b01318092b120a2d2931122d0a2d0a312d2d331210130a2d1333332d3434132d2d2a131010330d120501a2b191ffe081471901a2b28499dc81471901a2b2aaa2b081471901a2b39cbcac814719149c9f8fd3cc814719040b171417332a0d120501a2b0fd9df881471901a2b1a3a6cc81471901a2b1fda3e4814719149c89dae4ac81471904322d332d2d2d330a100a100a140d0b04f284e202c918132a12268afcb00c18121fc4d4b002c3181434141204f284e202be1834a888e002bd183213251312142414130d0915172d342d2d05330d120d0b181719170b1a171b1710300d0d2d2d25130d0b0a1c171e172b1709330a09323333091205149c96e5e19c81471902d6c68993fb90814719043329323333331205149c96e5e19c814719149c97b1f2c4814719149c97fe83ec81471902d6c68993fb9081471904149c97b1f2c4814719331429253211332931332502d6c68993fb908147190402d6c685cb93a081471902d6c685cb93a0814719112b000186181210149c97fe83ec81471933042b0a25130930040001bd18340925142934331245f201901845f201b31812342512313425122514113425341302d6c48be2ac8081471902d6c4ba94f2b081471902d6c5f7a7f3e081471902d6c5feb9c3c081471902d6c685cb93a081471902d6c68993fb908147193082de8c938bd081471904330513040b292b2a2a1309090a12122b2933120502d6c794abcea081471904121310332a34330502d6c7f190db80814719042a091312091232141413292b2a0b290a1213111010131213242513251125102410101309131329142514123346e2b7ded0bb908147192525111033253153d431190592b6311910123425242b003f181425123425132534091109c1eef7ac8080121832130925121114132b132525140592b631191210001c18243014342510252500131813343434052a0b2a14092a29112534100914131309021e182b0a14121304251413
                else
                  0x50192ca69809192d2d0912110d1111250d1134090b3402b6180cce091901fc038c181134481801fe0187182d01fe02db1801fc0387180bd60495183101fe0181182b3101fe7e182931343b1801fe7a182d2d3101fc36182ca7fc4f180bd874182d33310a130a09090a3331112a2912130a112d090b0a33332d333201fc181801fc31180bd8561801fc6b180bd8019618332b330bd202d5181105149bfeb49bb4815019149c81fd83a4815019149c85c5eb94815019149c8cd7baf4815019149c97b1f2c4815019149c9afadab4815019149ca2b2b2e8815019149ca2d8bbbc81501902d6c794abcea08150190402170317041709292d0b130d2b05149c8da3cc9c8150190433112b310909140b0d31092d11090d120a13131202b4b3df941418332a121c89f6b80919332502d6c68993fb908150190402d6c68993fb90815019340411131411131112131113141232131c89f6b8091902b4b3df90091925131425180919130d149c97fe83ec81501904252b0a051703bbb39c0f1909130001cc1857a01f1905a894201912312b310b0a0717268bd6d22619090d310b0a25112d330bd602af18113331313334160596880919110d2b0bd602a6181134130d2b2a0911310a0d2a253334110b312a0001981811160d123309003f18292d253329003818131131292511242d2d292b2b11292b2b11090b0d292b0bd602b018113331292d2d292d29293231293305149c8fd491bc815019149c90ecb48c81501902d6c5acaeeeb0815019040809192d092d31292d3118091925250d31130b09c1f2c7e2e9c60919149c90ecb48c81501902d6c5a8e686c081501934092d31141325112d0b33042501fc01fd181129292925292d01c0091902840919292b3134292d07c0091914131201a1e08cf2bcd3e409190a2a323329331132330590ac09191105149c84d3d198815019149c978be9f0815019149c97b1f2c4815019149c97d7fb9881501902d6c68993fb908150190411d984b4091914120bd601d318110c9a09190b2934292553a43f190bd601aa181103c08ea805182a3353a40919332525130590ae40191112548809190d02d6c68282abb0815019143404051414140d02d6c68282abb081501914292512006518006418120d1434092d293409140b02d6c68282abb08150190a29340514042a0953a409193412252416140d2d33342d2d2d46e284ffabbed081501933252d3432242d142a2b0a2a0a0d0d0d0d050a0b16160d092a0914140d29290b2b0d140a14141425041420b9aef4d009190d34040a253425140414092b14093412142b0a14090d2d2432252d250d2d12142d34092d2509340412333409140b24090504251629292a0b25092b2924250bf40919290a0bf409190bf40919140a0933050bd20118250432332b0a0925253309090a251314
              else
                if i < 80 then
                  0xd252d0f0b110a01172cabaa231803bb9a9c0d1903bb9b922619268aa4b252191000131903bb9a9c0e1903bb9a9c1319268aa4b253191003bb9a9c131903f8a6eecfd2b0816d192d46e2a7e5a0a2d0816d191fc4d4a026191fc4d4a0261913312d34343203bb9a9c0d18268a9fae0f19268a9fac1319268aa498261903c8f4ba985419100b1724ea0c192a0d268a9fae111903c8f4ba98551910110c17001319364219029051190f0924ea0b1901fdb0251911001c193644190f0117041710011702f204190011192fae061953a82319059cf44619110ffc0519022219029045190f0d0117001f193643190f01fdb02219112512021819029045190f029046190f2a03c8f5b8d20d19130818190cd447190f011702170d32320cd44a192f122a12120f05252a1312120f0d0417051711029047190f01170cd447190f123425320cd447190f2b2a2a14140d00091934322432160d03c8f687b00619142413190f101214100d01170217031704171205170d1111110d268aa4981a1903c8f4ba984a191031120d0fdf941819122a0d1434121101171213011704170a170f03bafca006180b0912110b1409090d0b0a1211102a0b2a291211100d100929302d110b08dc90511800091934093434342b110a31292d0b01170a0b2d0a0b330b0a322d2d2d33333332111013121313121011d984b41219101301c29b99e012190a1012310912103232130910113031021731301112323060121933101231140a09300012192a293003e01219001219110d050aefefa1d08159190aeff9d2c48159190aeffd8dc08159190af087beb481591901a2b3efc3cc815919043209292d31290d0b3304b4f601192396bc0319250d0b149c89dae4ac81561924332d32250b2b333232251109c1f2c7e2ebb60f190a149c889cb98881561913130405141313141313050d100117031709028ea9cbba0319102d32028ea9cbba0419102d02d6c5a8e686c08155192d300d10320a18cede9802190d10011725130d028ea9cbb40219100a0b141025100d40dfa00519312b132b2a05149c97fe83ec815319042cad940319303225149c97fe83ec8153190431110b34041231252a2b2a12111040dfa0061904f282bc07193131101110122cad94031903bba5ac031933253005aa840c19121312343131140b2a00031911011702170a0b251225312a0b100d3131121113120d01170501a2b195badc81501901a2b1bbc3b081501901a2b39ff7a881501901a2b3c5fffc815019149ca2d8bbbc815019040d0b320b290b02d6c6f9d4c4829109190b0d0a2929330001ce180a1329110d0501a2b1e1cc8481501901a2b39ff7a8815019149ca2d8bbbc81501904149c90a0a2e481501931320903bba8960919052d293234641801fe01a3182d0bd6038f183133120902d6c790e2e6b081
                else
                  0x9bc6ebdc817b19040009193202940819000919029034190cd434190f0a0b363b190f11100b0a0a100d3082e086f2a6c7c10e19000e192d30110b149c99ceedc4e10319342d110b0a0317050aeff9a69e817b190af083d792817b190af087928e817b1901a2b3c9baf8817b19040963f8b092817b190af08ba5d6817b1904020a190422190f0417081709170e17211734170e0f3234312f0b02940d190cd434192f0b4fbca016182f120a0d040d190c35190f0117100d03c8e7f08405190f311202d792bcc489cfad031910340d1902940d19028433190cd433190f0d0502940c190cd436190f04f68003180b333203bafc8602180b2f0b0a180b19300f122b2b312a1203bbadb40b191031028431190cd43b190f2f0f33123101f005190ce0051900061900061931340f0d363c190f2ca6860b180b0901a2b3acaaa585071812110b2d0911100d0902d6c691fda7bcf102180910090d0b0a011711101411100c9a30191034340f0f100d0b100d3082e0888af68eb50c1802d6c69cd786c2b1051930000a1910303229110b320909120d322d090b1001a2b3b6da9dd93019149c99d094e7b930192d2d0f12149c99d0a3d4dd3a1802d6c69cd795b3b105193082e0888bfbd0e11d19312f0d0b0a0e0a19363e190f02170b09120b090b0a4c8ef7bae1fc01181329293130124c8ef7bae1fc0118330a09c1eef7ac8bd001180a0912141303171205ac8004194c8ef7bbb7f80a1958840a1957e00519134c8ef7bbb7f81d1909c1eef7ac8bd0021858841d191305ac801d19120d0f3804190c05190e0a19380a19001d19001d19364219029043190f050aefeef5aa8177190aeff9a69e8177190aeffce19a8177190af083d7928177190af087928e8177190af08ba5d681771901a2b3c9baf8817719040a0911102a0b291211100d312917d61d193004aa111919962c1910149c9ec3c2a48173191998061919962c1901ace02c19100e06193640190f0117041c190f02d6c6e5f987f0817119041111100b0d141334132b0d100a0117021703170a40dd80171904f1f5ac171910122caaf4171903bb989c171931120b0a30323414110d050aefefa1d08171190aeffd8dc081711901a2b3efc3cc817119040912110b100d0b0a301030302d110b04f1f5ac141903bb989c141911300b2d0aeff9d2c4816d1901a2b28499dc816d1901a2b28b8fd4816d19149c89b4dbd8816d19007a1801fdb0261911001319363b190f08dc907a182d2d2f110b0001192d0b31100f0d2d2f0d140f0b050aeffd8dc0816d1901a2b2b198a8816d19040013190d2d3000131902903e190f0013190d2d2d14100013190cd43f190f0b1dde8e86ffcc816d19053640190f2b2d001118300d300b332d001319028426190cd426190f2d252d2d0b028441190f2f0d2d342d2f2d050f0d
            else
              if i < 83 then
                if i < 82 then
                  0x3202d6c6cbb6e48ba103ba18293402d6c6cbb7eae3b30e183082e595efe5ac9d0f1829332b0a0b2a290a2a2912092b2b140a34322a32340b2951e001193432313082e88cf3ba97f901183130058a9408193229341305149bfe8e92e0817c19149c88e8cab0817c19149c8cb1b2a0817c19149c978be9f0817c19149c9ad4d1e0817c19149c9ec3c2a4817c19149c9f8fd3cc817c1902d6c6e5f987f0817c19040036183405343300311851e00119342b3334330512243234143230122b3012120b2b130a03bb96ac011903bba48418193331332b33333134312a34313005149c8691fcbc817c1902d6c7f190db80817c190445c03519252434141312268b8790191909330581ac1b18320bd277183324323232240bd27018333329253234322b322918011960011950d4631801a1e08fccc69de0011925251329332429252512111bddccd801192b0581ac171812333346e2b7ded0bb90817c19252b0581ae081834122b2a268bd7800119092b252b12092525343325252b12112b313305130402d6c4cfc9e1d0817c190431130b322b2a2a600119323234311413310b1331132525110581ac01180a0b090bd216183404252a2a2911340a29332a09112a132a1325131112130586f001190581ac1d1834126001190581ac131812341424250581ac04182525122512342551e00119251412092525131260011903e0011914122533331411104c8ef7e78680171809c1eefae6fc803118140b09c1eefae6fc802f18140b50f001183309c1eefae6fc802c180b50f0031829292b1603bffe98481803bafc8047180582980118332b053082ceefc7fff0817c190402d6c4ec90a0d0817c1902d6c4efd988c0817c1902d6c4f3a1f0b0817c1902d6c4fab3c090817c193082ceefc7fff0817c19042ca68036182cf6f062182ca680611803bafc8075180b50f00e1833290068182909c1eefae6fc8015183400641800631825312929250b34140934340505829801182904340582980118291603bafc800c181403bffe981a1803bafc80191803bffe98221803bafc8021180582985a180059180b16058298011830090b50f002183229093405140403bafc8042180b50f0061834042530140b058298011813090b50f00518303330140b2509040b1450f0211833293324300925293102d6c5acaeeeb0817c1931301413252516301412343325292503bafc840318132534131203bafc8012180b0582980118291005829803180582980118313334140582980718253329332532140b0582980b182b252529290b2b25120b140a0f0e011763f883ec817b190af08ba5d6817b190463f883ec817b19300cd439190f0d01a2b280dee0817b1901a2b3c5fffc817b19149c9bc6ebdc817b1904000919029034190f01a2b2f2f8dc817b1901a2b39981b0817b19149c
                else
                  0x3bbb3840a1909000219000219112b09c1f2c7e2e0880a190a02800a19310901a1e08fa381f5a00a19132911120f2b133109342929292b1651800a192a091429130a2a130a2a112a090f100d02840a190cd40a190d0563f8b0928101851963f9b5848101851963f9e6a0810185190af08ba5d6810185190402170e0b110a03bbb1f40919101313130b0a092ca68608180b3131090b093433090b0a4c8f9f848bf008194c8f9f848bf0081909c1f2cf8aaddc08192ca68029182b2ca6b2171803bafc8627180b0901a1e08dbefdb3e008192ca682191803bafc8629180b09c1f2c88efcb408190f04f68005180b09c1f2cede87dc081909c1f2cbc9f89c081901a1e08d9bff8fd008190f333301a1e08cf5f8a6e008192914120b1329322f322930331433333203bafc860e180b01a1e08dbefdb3e008190930140905052f14140930090b0a028408190cd408190d011706170d2f110b0a320b0b0a110b11120a0a12121313131311090e01170b04f7860619290189ac01831833332932312b100a021703170b04170b2396a042183334292932290b110a0e300b294c8f9ea5f3800519104c8f9ea5f3b006190a320b0b0a2b320a0b3333122a131231120b330a01a1e08edaab83c006192a11142b2a3431313430090f0e2f102b302f2b310a2caaf80519102caba80619096c3c1901a1e08cf2bdd1b006192b120a2a132933292a1204903d19320b32320b290b29331229342913120a0589c3d9a0804919111046ebe3b7e7a7e4e1271932340a112a101110142a2b342a163411102b11090f0e0507ddf3c2c101811963f9b9fa810181190403bb96c404190f0589c794bbfc1419092f11091033100f333333293434291104f7ae121901fc5d180f01a2b3c2c580817c1901fe391801fc76180bd601ce180f0aeff9d2c4817c1901a2b28499dc817c192caac401190bd601d7180f149c90a0a2e4817c192f313050f001db182f02d6c5a8e686c0817c19252f300f320a0021182f001f1830011932240f10100582d401ca180f302f2f252f130a0b04f6fa11192cacf415190bd601d5180f2caac413193324322efc0f1903c8fd88d401d2181103bba484161950f001d1180f102caba81419093332313431302caac401193333333332292a0b29333429332b342903c8fdb69032193082e7dcc7de87f501183430120501a2b28499dc817c1901a2b39cbcac817c19149c9f8fd3cc817c1904120929120b09c1f2c7e2eba8011909090b0a2932312a33323129312911320501a2b2aaa2b0817c1901a2b39cbcac817c1901a2b3ec88d0817c1901a2b3efc3cc817c19149c9f8fd3cc817c190402d6c6c0dcedc3b110182ca68009180b29131010291429133082e48ad2f491dd03181209340b130b0a300b293012331129133110313029130b340582c803bd1833
              else
                if i < 84 then
                  0x141305149bfca9dee881019919149bfff2c6d881019919149c87f6b0b481019919149c889cb98881019919149c898ed38481019919149c89dae4ac8101991902d6c4cfc9e1d08101991904061709c1f2c7e2dcc00a190b4c8efaa2d4e01e192e313316dfc0aaced7adb01e191c88fc801e192e0d0d141216dfc0ae91e0f9a00d190b32320e0501a2b2ccf08881019919149c90ecb48c810199190409c1f2c7e2dcc00b190b081703bb90d00d19268cf0800d19090f243332131313303312302d122d33321116dfc0aac8e398800319313316dfc0aac8e3988404190b2b2b32332e01171205149c90ecb48c810193190433011712332e2d143133341205149c8fae88e881019119149c8ffa9a908101911902d6c5acaeeeb08101911904021703172e16e98299c08f98840b1814132e2534101314042e30142e13253125141013141114120b143334041325131233311331251301171232122e3232320e0d2525120d3125141310253103bafc8401190c11190d0c11190d03bafc8401190d0c11193611190d0507de82f3a1018c190407de82f3a1018c1904040b190d01170517061707170a1711170c1c111901170a03bb9cd64b19090f021703bb96a00919268ab5b0101909100b3110332f2933100b0a00101934142d2f0010192d302d0d130f0b0d0d2d302b110a04f6f809192caba41319090530041902940519029406190009190cd410190d34061902940619028410190cd410190d2d293334321102d6c5bef8e4d6d109192d268a888009192d302d091112110d0903170d01a1e08d98c5efb0091912112930333333300f142d29290d2d130a0b4c8f9ea6848004190a320b0b0a13121103bbbdd0041912121313110903c19ab006190909c1f2c8bb898005190b3409090b0a09c1eef7b181d60418312932142911100f0589c3d9d8c4121913332f123410142b292914101010340f110d4c8f9fabdbac06190cd410190d0cd410190d303409310b0ce0051900091957e010190d0a03c8e7f0b40719028410190d2d0b294cbdd0eca5a033190a4c8fa0e0f5d0101909c1f2dfffdb841019322d2d2d333332111001f004190ce005192eb2c6b28408190ce006190009190bf4101957e010190d0f01f0041901fc05190ce0051901fc0619029406190ce006190009190009190bf410190cd4101957e010190d050e07ddedfde1018b1907ddf2f3e1018b1907de82f3a1018b1963f98dd481018b1904312d0b38041902900e190d110589c79fa7d00219090589c79ff4c001190b09c1f2cb9e87e002190902d6c4ba94f2b08101871925250e1413050e090b0a0c0c190d0af087928e8101861914b4d60b1901b6ec800b190e360b190d02900a190d360a1902900a190d02900a190d02840a190cd40a190d0a01170f0b3409110f2d87c80a192caf8c0319
                else
                  0x2a32142534250b110e10301219268acfa02518102cace0121903bba0b014181003bba3b01219268ae2801219268acfa2081800171803c8f7b7a622181030121901f0121914311203c8f7b7a620181034243425313203bba3b0121913253325131210268ae2801219341c89ccf0018b1902b4b1c498018c190b312514113402b4b1b880231931268ae280121903c8f8bea012192511142514100e0d253114102cf9f474180e0b4f801019097992f2c1019c190ba6e0f7a1019c19052cfbe46c180f092eb2f4d98010190b2cfbe65f180f0909c1f2c7e2d3c005190e2caf8010190963f7fa8081019c190ff9bdd88a81019c190509c6fc8efbf0fa53180f4c8f9ea5f19406190e0581d859180d18571803c0a880561810090589c7a49cf410190b0a13902119149c8ba2c3d3d1101909c1f2cb9dd7b01019333211322d29100f0b310f09c1f2cb9df1d010190b0e0ff9c6c7a6a510190d0010190ff9ca82fc95031901eec28887cde503190e0d03c0a8880219100903bbbdd01019092f120d0e26b5d2f00319130e130e0d100589c7a49cf410194c8f9ed29b8010190b0507ddf8b8c1019c1963f8b58881019c190433300f0e330e0f0d050aeff9feea81019c19040b0589c7a49cf410190b4c8f9ed29b8010190b0117050af080f4e281019c1904330e0e0d01a1e08d98f1c88404191003c09d8403190f0b4ef4101904f7b410190903170a0c149c90aba1e9c502191001170f13121101eec1cedbdc810199190516e9829d8cbdada42f1803ccba9aa8561830110b2caf800d19090117110b021701a1e08d98c6c0800d190b01eec1cedbdc81019919052e33323025300d32320e110b01a2b2d0ab84810199191dddffe3e08c8101991905031731110e0d02d6c6dee7b8908101991903ccbfdef40c19111002018d180e240e13040188183030303311120b2ca9b00d1903bbbdd00d19094c8f9ea5f298131809c1f2c7e2d8b215180b0501a2b28b8fd48101991904001d1802d6c4c8b891f08101991902d6ffd3c00d1949ea800d1930323100151801a1e08d98c6c0800d190b1333321133131105149c90ecb48c810199190401a1e08cf2bbde800d192e2e2d302d2e12110b03bbbdd00d190909c6fc8bbbfcc03a1801a1e08d98c6c0800d190b01a2ac9becdbf7e00d1901a1e08cf2bbe3d00919310417120501a2b1f9e8e88101991901a2b287d4d881019919149c89dae4ac810199190401a2b1fda3e48101991902fd8a97f044192b120e042b3138a00d190e3210003a1801a2ac9be9f6c3d2201800381801a1e08d98c5a2c00d1916dfc0ae91e0f9a00d192b0d1dddf2bad9def10d1902d790c5e49ee581231901a1e08d98c5a2c00d1916dfc0ae91e0f9a00d190b01a1e08cf38dc7e00d190b0b43c00d1946ebf68885ebc3f55f192d3205172d3232
          else
            if i < 89 then
              if i < 87 then
                if i < 86 then
                  0xbc8101a419149c8098cfac8101a419149c8be5a0f88101a419149c8cd7baf48101a419149c8da3cc9c8101a41902d6c4fdfca8808101a4190413268ae7d0011831142d331205149c90ecb48c8101a4190404f68030180b0514131302d6c3d69e95f08101a41902d6c5acaeeeb08101a419140416dfc0ae91e0f9a018190b1dde81d0c1a7c1181903bba4c007181dde8cafb8e5c118192d2d310d311203bba4c002182d310e2d03c8f8e080011830331203c8f8e080021830141205149c8fae88e88101a419149c90a0a2e48101a41902d6c5acaeeeb08101a419043401a1e08cf2bdec80181934040218131424141312268ae7d005182503bafc84051803ccb3dc84071903bafc840a181303c8f8e08001183103ccb3dc84071803bafc8406181303c8f8e080071807172d2531251413120b01a1e08cf2bdec8018190a0f0932332d31100f101212110f63f9b9fa8101a11901a2b3dc80b6a115192a149c9ef68eeda1151902d6c6dff1bddfa11519310501a2b3efc3cc8101a119040e0af08cc9d881051901a2b3dcfb94a1261909c1f2cb9df1d015190b01f01519149c9f839083e10519303312313002d6c6e0fee38b8105191002d6c6e0feecf78105193034110e050aeff9d2c48101a1190af087beb48101a1190af08af9b08101a11901a2b3efc3cc8101a119040d4ee011180b04f6820918003e1801a1e08d98c6c08014190b4ee010180b1dddebed9c908101a0191dddffe3e08c8101a01903f8a58a9bdab08101a0190501a1e08d98c6c08014190b01a2b3dfc4f391231901eec1cba0e08101a0191dddffe3e08c8101a01905322d3001171102d6c6dee7b8908101a01903f8a7cbb4df908101a01903bafc8c211832149c9ec3c2a48101a0191dde91a9dee88101a0193434333003f8a79d8298e08101a01903f8a79d8298e08101a01946e2aceee3fbf08101a01903bafc8e0e1816e9829d8986e3c815183201a1e08cf2bd9da014192e2e01a1e08cf2bd9da0141916dfc0aac8eecec014193432342d322e3316e98299c099f2a8071801a1e08cf2bda6ac021916dfc0aac8edf1b6031916dfc0aac8edf2a0021916dfc0ae91dc82f0021932303016e98299c09b9cf801182d302e16dfc0aac8ef9cf0021932110b09c1f2c7e2f5d014190a30333333320af085a4f8bd2e190af086a9d3fd2f1901a2b390ccd3af30190a30121901f012192cac98451803bba0b04418123110323114003d18143134100e050aefeec98481019e190aeffcb4f481019e190af086e5e881019e190af087beb481019e1901a2b3a3b2a481019e190404f7a430183331343301a1e08cf2bd9da012190b0a33312b2a3434343305149c85c5eb9481019e19149c8cd7baf481019e1902d6c794abcea081019e19040e132534332a2b252432112d80121925342b342a33
                else
                  0xdccc998519193082c2a9dcf8bf891a190a2a290d322a0932121229332b1202d6c48da1ad8881221902d6c48da1d9ae8122193082c2a9ed9fd58122190d01a1e08cc9faf2800819140901a1e08cf3bec2800819140a0290021813120a140b03c8f18da022190902d6c48da28f9ea1121902d6c48da2bbc4a112193082c2a9d1c2b0a1221902d6c48da29494a1121902d6c48da2c0baa1121914161629143082c2a9dbf6ae8112193082c2a9dfb1aa8112190d0f0e0c0507cec5f101ae1907ced19101ae1907cee3f101ae195389818101ae1904071708172689a7ae12190a0ba4121903c8ed80a809192eb2f48aa022190a01f212190ba62219090917121722170803c8ed8bc621190b2689ab8006192dc4071903c8ed96e8101931313332343231300f0e0d0aeff4a4ccc107190aeff4a1efe110192b322b019c8ee88004190d31100f4c8f9fabace0061911d99aa0071909c1f2d298e1c01019120f1414140f0d0e0c330b342a03bb889802192689a7a01b190a30021909340a1901f01a190903bb88980a190a0ba6dbb2c101a5190ba008180b09c1f2cb9df1d019190b0589c79fa6b401192e4c8f9ea5f494011909c1f2c7e2ea800119300589c79fa6c419194c8f9ea5f58019190a63f7cdda8101a5190af084afde8101a519040d058d908796cc09184c8f9ea5f19401190e0b2eb2f48aa019190a63f988de8101a5194efe041904f78005190e0901170c01eec1debde9cd01e2181dde818f87ffe501e1180f0e0ff9c69af58518190d0018192395fc291902bbdab029190c01d91801a1e08cf2bbde80181903bbcb960d183102d6c4c1f3d4ebf10918313082c885bbc8e2fb0b182f2b14332a2b312b3231310f100e01f01819028fa8e0181915938480181916c018192b31303082c8859fbf8cc102182b303202daba8c8029193082c8889299e5b1291930120f1593d2e0018f1901e8a09080019019019dc018194fd8011833344fd801182a0b0f0e0d0507ddf3c2c101a41963f888e28101a4190401f001190ba202190b0563f8b5888101a419040018191c89cae0291912110e0ba018191413050f0e0d4c8f9ed29b8018190b01170217050af080f4e28101a41904149c9ec3c2a48101a41909c1f2cb9de6a4018a1801a1e08d98c5a28405191009c1f2c7e2df840187180f0b0589c79fa6f418190a03170417061701a1e08d98c6c080181916dfc0ae91e0f9a018190b1dddffe3e08c8101a41903f8a7cefdc7808101a4190501a2b2a3acb88101a41901a2b2adddac8101a419149c8da3cc9c8101a419044ee02c1804f68052180b02e38cb02018268ae7d0011831133303c8f8e08001183133320b1dde81aabbdda1181903bba4c005181dde8c89b39ba118192ca6822818006118320b2ca6801a181203bafc8822183214340b05149bfccfe7
              else
                if i < 88 then
                  0x50f149c87f6b0b48101b819149c939cf9ac8101b819149c93c382808101b81902d6c5dae1b4e08101b819040e0d12149c91e8d2d6810a1904ec94800a193232122f111101a1e08ca2f098c034183234100d33332d311409ec800a19144ee02818004b18144ee2018b1804f688018a18340d05149c87f6b0b48101b819149c8f8880948101b819149c939cf9ac8101b819149c94b59bfc8101b81902d6c5dae1b4e08101b8190404bfee800a194ee00a19149c9bc6ebdc8101b819240bd00b180f0ba029180d312f251213312512311325131114120f4ee21e180d0e03f8a7cefdc7808101b819250f2f2f313034330e3113310e333082dddde0c5a08101b819041256e00518331224332f33330f120e04f684031813131413120d33f4c4800a1909ec800a1932052f121312300504f68667180d149c8fd491bc8101b819149c939cf9ac8101b819149c96e5e19c8101b819149c9afadab48101b81902d6c6b7c6c1c08101b819043325132514302d2530340d12130f0f0d13252f130d1233250f34250f3333140d2d3314312d0f0f0d1ea0ae3718250d14140d120e33f4c4800a1909ec800a19131313131231312f3111112f253125341031313131252f252e311004e18ac0800a1958cc800a1913131231140e12143131312e342511100d0c0a0b011731322f3332110f33321133332d25342c0404250f130f2501172d132d0f0217122d0f250f01f2121901f022190ba62219090562b8b101ae1962baa101ae1907cee3f101ae190430071930091901f20919090507cee3f101ae190404f6b001190903bb8898081903bb889812192689a7a212190a0507cee3f101ae190401170217092689ab80081907d209192dc409192689ab82121903c8ed96e812190ba412192689a2f42519090589c79fa6d009190589c79fa6f422194c8f9ea5f39022190a2ca68007192ca680081903bbbfc001a4181dde84b1e6f0e1071901a2b1d8fb94a1081903bbbfc01219149c84e58caae10819268cf0802219090f0e6022190aeff5d7fec1081902b6e7e0121918a2c8d022193303170417290057182688d48007192688d4800819268b8f8001901803c98fa080018f18142689a2e01219268b8f801219051746e295b085cdba81121903c8ffefa02219090f0e0d0422190c2219040e180f04f6e0121904f78422192caba022190902d6c48da29494a112193082c2a9dbf6ae8112190d30363c180f04f79012192cad9022190902e885d0091902e38fd012191c89f6ba5f1938a022192d120b293202d6c48da285d4812219092b3082c2a9ed9fd58122192d061709310b29313331313082c2a9d4fdaca12219310d100f60221903e02219149c84e586bed1221902d6c48da3e3ec8122190d268af8c0221901a03d182b0d12313131300035183134343333303082c2a9
                else
                  0x8101b91902d6c5acaeeeb08101b919040498c0a02a1909c1f2c7e7bc802a19323025112f31323112100e09c1f2c0c0a2980918310431333112321310141301a1e08ca2edffa0051830251314040504141316dfc0a390ff84a001180404141316dfc0a390ff84a001181414120b0d0c0a01170902d00a1901fc2c1907e1b6dfc92d1963f8cfade5041833320f0d02d6c590c694cfa704180f01170f3033300f0d0c01f003190d031701a2b2c3b183c104190f0ba204194ee60b180d04170c061812121233123312110c0e63f8cfaf910a190a02d791ade788b4854b190f1233121211102c2c0f1105170d0d0d0c1004bfee800a194ee00a190ba004180d0190048d1833122e132e120d0d0d0d121111300318110d0d11100c0a0507ddedaf8101b81907ddfcdfe101b81907ddfdfda101b81963f8e1ae8101b819040f800a19000a191213120d2f46ebe798fcac998102182f2c2e11149c8cdf848b953d19100563f8b0928101b8190aeffdb9e68101b8190401a2b2ae95ede10a19149c8cdbf59da10a19100563f8b0928101b8190aeffdb9e68101b819040ffd8be5beb11c1905f186800a194c8fa0afd0800a1909c1f2dcc49c800a1932322c2f113132310f1231322d32130e2c13121232040a181311161dc4800a190289e4800a193346e2aab4bcaff181301902d79186a5c7d6e10d19308c8fd9b285b7dd0e19331214308c8fd9bff1a8990f191110050aefedc4928101b8190aeff0ff8e8101b8190aeffce19a8101b8190aeffdb9e68101b81901a2b2b198a88101b819040af08ba5d68101b8192c25110f01a2b3fb96f6810a192f0f320501a2b3c5fffc8101b81901a2b3ec88d08101b819149ca2d8bbbc8101b819040e01a2b3fba0e2810a1902d6c7929ca1f6e10181192c34133082ecdd95a488d5018219120501a2b3c5fffc8101b81901a2b495cca08101b819149ca2d8bbbc8101b81904320d33322d2f2d2c0501a2b3c5fffc8101b819149c9bc6ebdc8101b819042d2c111212110f0617071711002d182f2c2f2c110027180f2c11120e4c8ef7bae084101801f411180c1c181202d6c7c2de94d08101b8190404131812322f2d342e342e2d0c2d2c33330c12341413141312252c131211102c2f25250f110e01a2b495cca08101b819044ee00b182d04f6860a182d1313120d0f2d0e0f0e0e0d0c2c2f2d2c340f11340f320f110e02d6c5d3cfe5808101b8193333121103f8a695b3adc08101b819050d130e2f0e0f0d32140d2e1413040f2d140e0f0d0c103b88800a190ba00a19149c94b59bfc8101b8190401f069180ba07a180d01a2b2f2f8dc8101b81901a2b2f6b3d88101b819149c94b59bfc8101b819040589c3d9aba047180d312d32322d05149c94b59bfc8101b8190414b3d03d183225333230252d25120d2d34252d322d30
            else
              if i < 91 then
                if i < 90 then
                  0x1f192e2e2d311001a2b285fc84e101190f019001ed1805d001ec18360a18112f2f2f2f12112d8001e31814342e0f11100c0507dde2a5c101ba1907dde79bc101ba1907ddf2f3e101ba1963f888e28101ba19040b01a024183b88800c190ba00c19149c90d6b7ede10c1902d6c5a6cbfbd0810c193433322f32110d34a1eda016191302d6c5addde8f4810c193434132f3233303234110d0c0e07ddf79b8101ba1907ddfdfda101ba1963f8e1ae8101ba190403c8e7f0842b180f3601b0180f050af08ba5d68101ba19040af08ba5d68101ba19040449180f06e2a00c1901f009180d382318006118029001a2180f3b88800c190ba00c190290019e182f32253232310d04ec94800c1909c1eef7ac8cda0187182f34330f33f4c4800c1909ec800c1931253330250f0d0c149c9ec3c2a48101ba1901fa960185180fc08001841810360182180f2d2d2d2c3101a2b3efc3cc8101ba19149c9f8fd3cc8101ba19044c8fa0afd7902e193ad4081904bfee800c19332d30b9c8800c1933332532252d3433112d32322d3324252d2c102ce0c02e193ac0021902d6c78d99fec08101ba19131ea3a00a1901fc0a180bd60d181109c1f2dcc4c8a866190397c409191dc4800c191e9e800219333433253433252c14028fc8d00b193434251846183311100f3b88800c190ba00c19149c94b59bfc8101ba19240ba023180d03daf22818313325112d0f2d33250f12149c87f6b0b48101ba19149c93e98ad48101ba19149c94b59bfc8101ba1902d6c5dae1b4e08101ba190404bfee800c194ee00c192433342f340f3425253082de8c938bd08101ba192424252f3204f684031833332533120d33f4c4800c1909ec800c192504343425322f25340f04e18ac0800c19142532140d0c0e0b090a0117080c1707062689a39001190a03bb87ac2e180a2689a39221180001a71803c8ece7f601190a01eec1baec80b1391901eec1baf5ecb13a191dddfde3aefbc13b190b0b3211312b2b12102f3230320e2f2e320f2f0e0b050d63f8ab9c8101b9190aeffdb9e68101b919040c03c8ece7f601190a649eb5eed11d190d0aeffcbbb2d10b1901a2b2a4bac1f13e190d0c05538a9ec101b919040ff9caebae8101b91931100b1dde86a99ec48101b91914340b100f0493c8800b19000b190f12120f1412140f0b0e0589c794eb961a180d0af086feaa8d35190493c8800b19000b19310f330e310e120f0f300f34140e0b050aeffcb4f48101b9190aefffeff08101b9190af087928e8101b9190af087eada8101b91901a2b3a3b2a48101b919044c8f9e9c83a426192ca6bc26194c8f9dc8ac900818149c90ecb48c8101b919040431253112100183b006192f343430342f342f2e05149c8487bff08101b91914a198cbd9b48101b919149c8fae88e88101b919149c90ecb48c
                else
                  0x342934029001180902900118090902900518029002180c980518293432293230290c9802181634280f0e0d0005ce1830302f2e32300e323232310e0d300e33320e320e0e0e0e330d2d31333211123111313113104c8f9dd088802e190e0e2e2e0002ad180e4ee002180e140e320e34140d0f0908312929333132090928300f0e0005891809029002183331333003c8e7f0800a18090c98041833312f091353a00118313009080e0d0192d1908fb104f318331211092930112e0e0d09080aeff1be90a104e61801986e180e0a18361b18112e293332322e0d2e0010182e2d2e33322e360f181132322e2933331211142d2e282d34281411100f0a0c79bfb8a5461879bfb8a510180baa9dc6b174180004b8183312110d2d30310f0f0e0d0c0809302d092ca68004a618149c80c6b1d6f730192f32332d3202d6c3d7e7f6fa81049f182f322f2d090e0c080baa9dc6b16f180380501810f04f181132322f3333323032303328323208292813303332343433302812110e0d0c303230083104f7f803181009322934280913083333320804f89001180804f8900118310e100f0d14e6de8003d918090904fac0011809081332323004fac002183132131404fac0011832130e0d0c07dde8ece103c41809280d149c80d192c08103c01801a2ac9bf0eb83f27b1909343328320d3408280910120d0916e9829a8c95a0887c1931090913120d0e0f0c2ed8ff998003a6180ffd8ae9f6e10d1863f7a0bdf103a41805d00c1913292832283213028423180cd422180f102946ebcce491c3d481021846ebcce491c3d4810218342d181a181311100f360e181103f8f0f399d4ac810c1922ba800c1902b68a800c1902e2b0800c193404183346ebcce491c3d481011833291312111446ebcce491c3d48101182f290f1411100e0a0b018ee78101ba190b8a81d101ba190507d3d8b30d1907cee2870d195388eae10e190b050b94ed01ba190b89fd01ba1962bda101ba190404f6b202e61803c8ece7f0131900141903f8a5ccb49cf1a12e192cb2d403182f3030323309ec8002193082ccaef7a596810c192d344c8ef7c59b9c05194c8ef7c4cfa4051958cc80021902d6c4e8f2c1a0810c192cb2980118322d2f0e0c06e2a0151901f00c1901f609180f069dac800c1930331033312f33102d0f2e30081801f2081801f228180ba629180f300e182f04fcb0361831320017180ba626182f4fd81d18303009182f33333233323104face13183031332d2d04fed00d182cd6e80c182d320f330589c3dac8f606190589c3dac9c4031909ec800219149c8be99efbe10c19312f3082ccaef7a596810c192d30340d333231323458cc8002192d3432302d3009c1eef889dae80419312d0f0e0c0b05538a9ec101ba1904092eb2f3f7a017190589c79e9ec218190589c79ff4a2
              else
                if i < 92 then
                  0xf801f418121210110004b018101313110077180ba602d4184f8002ee180d090c980189180e3030180d091312110001c7181312121110000291181312121110059bc60492180f161112130f0e18048a180e131312100913111009059bf6028a180f27d9b0c003fd181109059db003fa180911100f53ae64180e160e11094eec3918111609111312121211092ea98003e4180f02bbe7cc03e218110f0e11094eec26181103e08adeb003ae1812094eec2118111609111109131257b0741805a6e8731816110f0e1312160913131602e5f4c4671811111313130c03bb181311131412100d2fa803b318059bc671180f0ba603b0180d0d0d0f1002c8b403aa180019182ea98003a8180f0910121012111110090d0ba6039c180d04f7b402ab180d101209090d0d10110f11090ba6038d180d0f0f0d090ba60387180d0f0d1109160d120f4bfef003180f0d0d0d13131211100f12101106ae8602ef180590a410180f5402ec18038002eb181309111213131313130f0f10090ba602dd184f8002dc180d0e36041811121114111002c8ba30181410090f11090909120f131113131311100e1311101212111614121301f1fabe8a7b1816c6d7e0e802b31812110e1110111013111014131612100e130909110911320618110f11131112110f1112111311111312111111131012111110120f0e1fc4d4b06018130e120913120f0e02c8ba261813121111100f13111313131110093ad001e7181013100e120018180f0f130e0f1213130f0e1312130f0e100f130e1614141312130f04978eedc7c46c18130e0f16140397ae01c018130f0e0e0f12090f11100910120910120f0908801d1809120e161009130f091609101313090f0e0f0e130913100f13131409130e13091313140e16101611101010131213120e14b3d07c1813111012111109111009111216121213110e0e131103cb87e006180e1013121011090910120e0f4f8003181313124f8002181312140f140e4f8004181210141316160e04f6f80118120e04f6f801180f144f8003181414130f140e11140f1211104f8006184f800b184f80071804f6f80e180e13121014111214131611140f104f8006180f0e0f0f0e131404f6f801181304f6f80118130e140f10130e1410131104f6f80a1816121211141212121413090d0c0b0a08070604f6b209182ca89003e11807051aa101ba191aa301ba1901b48901ba19040b8ee6a90293180a018ee78101ba1905382c180f09333129302831300f03bafcba1d1802906e182f0930300f09312f312f29101130302f32323231322f302f2f34312908000196181130093029312801fc0818312832281205d0039d180908342834292831300f11300929322833293308290838a003861829343332386b18130908331333290928320005ec1814029004181130
                else
                  0xce1801f007cd183011180d05829823180e2cf9ae21182cf9a2151803c08ca648180e0f130f0f0e10130f0e1002b68a8007ba1803c2fbe007b9180e14121311100d22ba8007b1182dad8007b018130d0d13140e03ccb2ecf42b180f101620ac96c007a51820d996c007a41802eb96bfa007a31822ba8007a21802b68a8007a118162dad80079f1803c2fbe0079e180c1a18111bd7e080079b1826d2be80079a18361718111bd7e0800797183615181102e2b08007941803c3cac0079318131312111624d8cfd480078d1824ff89c480078c180e0d0d1628c6ede005ef18120d0f0e14141411100c0b0a09028477180cd4019a180b0901cabfebb606180e01efb8e006f218121128b4988006ef1810090bd610180d53a406ea180bd61e180d16e6b9dbe60a181002a1f2d001b11816b6a19001c21828e0be8006e318110588e006e118121303e3e1bfa006de18110905a9b202db182f889406d8183006d9184b8b8802af182fbb8801c11812110f0586f006d318130f132d96c006cf1803d4dea49404d6180f100e18019e1805d001a7182cf5960918102d96c006c6181410110586f006c2182eeca8019f180913131109100f08a880c006b91808d58be006b8182cf9a001181314131250f003180f0e11130f0e2cf9a00118131413122ddab006a6182de68006a5182dfcc006a41803c9938006a3182eb78006a2182ecdf006a11803ce988006a0180582980418112dad80069d180e122cf9a0011813131638a006961803c08ca00318162dad80069318131303c08ca00118131412090d0c0b100f0f0f100d018cac8212180e0b8eb3c7a604181112111412110d13120d04f68603180d14100d0c130d0d1313101311110d0d1311130d14130c0e09029ac1eb8609180f11100f12110f11100953d405cf180592b602a2180f1212111003cbd3dc029b1814140f0d0c300f1801f020180d091209c20a18120938e2191813121105929c05b61826fef8a005b518110901f284b4ca05b1180ba21c184ee620180d0911100f01f009180d0390f28005a8180912091213121112100f3ad01818101212101313121116caecc8e00593181010100f141314090f0f04f6a001180f0f090d0c0e0c1d183067180d30081801f002bd180d01f20b1812cf8ca802ba180ba602d7180d0ae8a204f718100912110ae8a40298185fffc004f11810300f1801f2471801f20293180ba602e4180d0001b6180f130f0e1009305f180d0fdea204e11810003c1801f002f5180d07d201a81857820281180f0f2ddaa401a4180f0e100001a9180ba604d3180d2de6b81a1803c6da88191800019b180ba604ce184f8004cd180d0e53a20196180590a604c9180e0ba602f6180d53a004c5180e161202bec8f0041804f7b402f3180d05b28604be180d0d13131211100001821801f1faba
      else
        if i < 109 then
          if i < 101 then
            if i < 97 then
              if i < 95 then
                if i < 94 then
                  0x80021803c8f2f9c006183301ebdc9f800194182e0ba029182e2f01920192183303c8f2f9c001183303c8f2f9c001182f03bafcb20118331211100b268a888001182d333231104ee001b5180b04f6f829180c1211123110322c100e0f302f31312f24883b18143110028fb69402f91823d82618112f4802f51806822618300f0f322c30102c300f110e01eeeec794a191018c1804f68601e0180b2caac0261832113130322d2c111210331310320f312f2c2f2d2d2c300c181132332f2d2c2f132c312c3211100e03bb96a0081803bb96a00418268a88800d18332e2d332c2f2e2d342d2d2d2c2f2f2f2d268a88800a18130e3333300e3434342f03c8f2f9c0051803c8f2f9c0031803c8f2f9c0041803c8f2f9c004182e2f2e313103c8f2f9c0031803c8f2f9c003180e2f2f1334101230120f3313322f2d11d8e0d27e1803bb96a005180f03c8f2f9c608180f301232131212140f0d03bb96a01a180e34112f2f0f2f2d3001c29881f06618130f2e2f32322f0f13132f322f2f0e2d0c03bb96a054181de2f7e989c9c511181de2f7e989c9c52b18321002bbdcaa4e181de2f7ecc4b1d527182f32122f2f33332c2d2f1031330d0d0c0d0d2f112f2f2f1310160380c3f1ea08180f0d0c0f2f2f140f142f1312331201e8a0e8cc01a918313031301012323111301030103232140c310c0d2c0d333231160c2c3014113112330f0e2ca6a0051803f8efb5d8dfb991471804f6802b1804f680611804f68477180d03bff2f8141803bafcf8041803bff2f8181804f680111804f68016183303bff2f8501804f6804f1804f68065180d2ca6a009182ca6a00e182ca6a01a182ca6a0121803bafcf81f1803f8efb5d8b1a9810a182e343332142f03bff2f812180581a04d1803bff2f85f182d312cf5820b1803bff2f80e1804f680481803bff2fc5a182d2e0d0d2d322d133430312e03bff2f82d1804f68043180d342ca6a004182ca6a0051803bafcf80518320e320d320581a0301834342f2ca6a0071814122d3434343316162f03bafcf80118322f03bafcf801182d03bafcf8031803bafcf8041803bafcf802182f323203bafcf801182d2d142ca6a007183413302f2f04f68421182d03bafcf801182f03bafcf8041803bafcf8041803bafcf8051803bafcf8031830342e330f3403bafcf801182e04f68007182d3103bafcf80118112f312f0d03bafcf8091834132f30342e342e0d0c0b0a09080706053607f6180903b1d807f4180bd2071803f1ca07ef18131312110e0d6007eb1803e007ea1803bff3f60a180e03c1dea007e718130e102d96c007e31803c1dea007e218158ee9c001da18120f1012160388aedef0ac06f81801e7f4c29001d4180fb2a0321803ccb2ed8031180f0e0d0c1aded007d3183013180d1af5c007d01801f0d89007cf183007
                else
                  0xa1dfe5cacd888101182b13120d0713011704cf01ae190403170301170ffcfcc6b5c106c61804f6b208182ca89014180d0192cfd9ed8106c2180ffcfccbacf506c1180b46ebb88bb4bdfce10618102f01eeeec7c0cb8106bc180b03bb8ee006ba182e320f2f162f2f2f2e1101eeeec7c0cb8106af181de2f7ecc4d1d106ae180b0ffcfcda8dfd06ac1803f8efb5b2a5fae16318310b0ffcfcc6c0ed06a8180ffcfcc6b5fd06a71801eeeec794a1a106a6180a04f6b2081801eeeec8f1ddb106a31831bc1b1832323333312f01eeeec8f6d081069b1801eeeec8f1dcd1069a1801eeeec8f1dd810699181de2f7fab094d1069818600697186001911803e00695181de2f7e989bf910694182a32303232302a32301030163031333034322f0e2ca890021804f6800f180b2ca89009182ca98005fb182f332f2f2e3004f6800f180b03bb88980318312e1203bb8898091801f005ed182f332f2f2f312f2e16399801911803c8ed80a00318162689db80018e182e332689a7a005182689a7a0021803c8ed80a004182f31302e03c8ed80a0011831120b01eeeec7949c8105d21801eeeec794eb9105d11801eeeec794ebf105d0181de2f7e98e93b105cf1801eeeec7949ea105ce1801eeeec7949f8105cd181de2f7e989a8d105cc181de2f7e98ea9f105cb181de2f7e989cab105ca1803f8efb5b2a8cc8105c9180a0d0c092c312f322f3333311001eeeec7c0c98102d9180a01eeeec7c0cb8502af181de2f7ecc4c4cd02b11801eeeec7c0cb9102aa181de2f7ecc4c5c502eb182a087f18187e1831331203f8efb5d8afeea302a61804f68604180d46ebb88bb184b89902a4180f140d0c0b321032302f0b1de2f7e98997a5059f180b08dc9042182f0f2b110a50d004180ba047182d313033302f0ba237184ee643180d300f2b01f40518102b2b2a312f01f00e180d2a321034100f320f2f33333230310a300a18103011100a32311031310a312a2a1310311111100f0d30302b323232314ee614182d30302b3010302f30300b342b0b0b0b0b332b2a0b3004f6a001182f0b04f6a001182b320a0d0c0e4f800c1804f68604182d322d34322d2c0f0e0ba036180b04f6f83418330014182d2f30312d2c131332111004f6ee0a183312322c1431100f2c312f2d2c0f2c323112323101c4019c182f2f2f331234160ba873182d2d2d3134310f100e2caac009182caac0031803bb96a011182ca68c33183104f68c03ea182c2c112f2f2e2d2d2c04f68410182ca68e10182ca68c2c1803bafcb62f181111d8e0d21c1803c8f2f9c603182f31312f2d03bb96a015182c122c2f32322d130c33342c2d132c3333322ca68c191803bafcb61d1831268a88800718268a88800418268a88800a1803c8f2f9c00d182f2e2c2f2d33342d2c24886f18162c2e2f2f2d268a88
              else
                if i < 96 then
                  0x8881011830130e09183606190f0434180f12121001fdb0071911000219360a190f2eb2d1b9c115182a29112d29321108011711160380c3bcb00219121227caec98ac021933122d30110b0589ffd891a102193b9cb9a0021905b188f8bc02194c8eff89a48104180603192910122688db94021903c8e899ac021910121316132eb2c8ce9405191314120d0702170f05170e292d29100589c4bbd881061831301110120a0e021819a7cd8484031911180c19028c0c1901a1dfe5cacd888101182b10120589c4bbd88f0d180589c4bbd8810c184c8eff89a4812c180e0a1829102a322833011710071104031902800319081012333001fc0218073007101234071802171230620e19071211180d190bd00218028c0d19102734100bd002182730120a14134c8eff89a48104182928282701a1dfe5cacd8881011833071001fc031801a1dfe5cacd88810118330701a1dfe5cacd88810118071301a1dfe5cacd888101180710120c9a031910340c183ad00d1857d20a1900071805aa880b191201a1dfe5cacd8881011833059bfe1719101255d403191101fc0318131311019010190cbc101913180f19028c0f19040d18131314181219181319601519028c1219028c13190c8c15195880031905abc4031905abf4031910019014190cbc141913120d30301201170589c4bbd8810418041707120a13124c8eff89a481041829300712131313120d05174c8eff89a481031832130a091710131214134c8eff89a48109184c8eff89a4810c1809c1efcab3a08115180a170a270b170712103333071227271012273114070a1301a1dfe5cacd88810118311013120c170f17101712171003e690081811121214141314141414141414130d13170f011709c1efcab3a081041801a1dfe5cacd88810418282b0714140d01a1dfe5cadce795031801a1dfe5cacd888102180fdf9401182b0d1201170d141413142903e69004180117130d140d14141301a00e190410181309c1efcab3a08104182929140b021703171305ad880919140d01a1dfe5cacd888101180a13141301a1dfe5cacd8881021801a1dfe5cacd8881031830130a140d121401a1dfe5cacd88810118271101a1dfe5cacd88810118271413271311270117021713141113011713141105b2fa03191309c1efcab3a0810b1802900518290814290b0708080b0a029006181110141314120c9803180c9801181012071409c1efcab3a291161809c1efcab3a081151801a1dfe5cacd88811b180290131827113311140a07272b140a070b33102b130a120c9804180c980118322813271407140009180c980c181209c1efcab3a081021801a1dfe5cacd888102183327011713111401a1dfe5cacd88810118281112100c980e181402171401a1dfe5cacd8881011830131401a1dfe5cacd888101182b1401
                else
                  0x1905d003191301fe018e18333601ca18110e04018f18112eb2c9a3a003191a01c018091411132f111227320f33071209272f292727110b0807c003192d80031901fe6d183601da18110e0475181107c003192d8003190e65183601b818113404180f3333120e047c18111ccaac82f00319290729113329332b2f293429330589c48081a003190734072b131313340b27290832320700761812112f312b272f310b12271236019d18112b340f11331112312827272b16312f27112f1113122d8003192d80031912320f142b131212290f0046182b3413282b2727320f367018110e04ad88c4f9a00319291203c8e882e003192eb2c9fda003190727272b070b121cf0b4f8840d1929072908272b0f1233322f1207290f272f130e04ad88c1d980031904dbbb8894a0031907291304ad88c2f6c003193cf69fa3dba003193308340818131407271307270716131607271412112d80031902bb80031907140e282728091429070b14291429140b2932320b07290b29272734140f0e0e0e162f2b2728270e14070e08070e27290b11100c0d2b30311303bb80c103183606190d0a3606190d2688eea176180589c4bbd9ff73180f320b070b090833120b07340b092cfbe40a182cfbe85418140b11028406190cd406190d0117021707130710270b094c8eff89afd90c180f2b302f3230271229271211081307130903172931122b2b0909093213310729272f271109c1efcab3f7a9121801a1dfe5cad2b48f111812270b31140b0f0b27110f0b1427271409080581d805180f122712110b130b0b1113113004170727140b0b27271411120bf4061957e006190d0a0e2688d8c406190bd60c180f03e49c0e191351e0061901a1dfe5cacd88810118110589c3ea9ec4111901a1dfe5cacd888102182928101223dbfbeed806194c8eff89a481031809c1efcab3a08104183327273201a1dfe5cacd88810118271301a1dfe5cacd888101182712114c8eff89a4811a18273307313107283113130b2712110581ac01182713080581ac011827130b1414130a0bd208184c8eff89a481031829271101a1dfe5cacd8881011833111209c1efcab3a0810218140a131409c1efcab3a081031801a1dfe5cacd888105183113080a1413071009c1efcab3a0810218140a50f003180517141201a1dfe5cacd8881011832101409c1efcab3f0f1071809c1efcab3a081061809c1efcab3f0f10c1809c1efcab3a0810b1801a1dfe5cacd8881111850f00218131250f006183008300b140a0b0b08140b140a2eb2c7e4b0061950f004182eb2c886c0061905829803182eb2c8c18006191312058298011814070f0e0d06170c09c1efcab3f58102190808292b1112110b0cd405190d29312913093129081229133103c0a88c02190b120cd4041957e004190d303401a1dfe5cacd
            else
              if i < 99 then
                if i < 98 then
                  0x1901a2a1e5b18fba8101192727341303c8e7f0a00118070e03c8e7f0a002182e2f320d09080b0c2689a4f010180d08291102800d1829283428300f0e0d33111008330f0f0e1001f0051903c8e7fd90051929120f1414140f0e0d0c0719a7d1d7c011180e083127100f0e3131130e10270e0e100f0c0589eac4b5bf03190727313007342727310f080e0589eac4b5b102190727330f0e0f290f0f0f290f0e1008312f270f100e05d00519040e18112eb2c9a3a005191a141811122f2e361718113212292eb2ca85840c19072732270f0f320f0e111432292e0714270e340e11100c0d0b310f300f0b0e092eb68cb6c501190813100905d001190f0e0b2f32340b1009140b0e2b122b2b331432342911100589eac4b581011908331212111030302f342e11082689abe001190b03bafd8404192688dd800419070d0c0003190b0b29100f0f2b11090f29110b0b11310f310f0b09080c03bafcd804190701170f2c320c142c2c2b112eb2c7abe0031933110f0380c3bbf005c418122eb2c7abe00319331227caec968005bf18331213121109330c302c342c13080903c8e882e0031903c8ecf9e80286182eb2f3daec028e18110b2688d7c20519070e09c489ecb6a7d7051830301313070f0e3409140711322b0709290711021707141313342b27070b091008102828100f03c8e8b1d00319070e3233112eb2cacc800319070913141314080589c48081a0031907100b1593e0940319330910302903c8e8a6b003192eb2cacc800319070f0e07c0031927270b110f0f121076183c75182727273214341114140b100e082e300b0913130b112b0b1111300b090709c4e6d1c4a59702180b33070b09092711102b3230292eb2cacc800319070f2f1011312b133229302932312eb2cacc800319070e33120b0e3113271309110b1307142733073331312b272733070707272b2914073314121209140729071407071427141227141429140b10082f0804ad88c1efc003192f2f1313122f3312312eb2cacc8003190713091311091309141314080814132eb2c9fda003190589c48081a0031907103329273012312711100f2f1227271213122f28282f122f07100e0b31122f248284a8ac3518248284a8ac351803d3ec9d98a03518120808141211100733292727130f1033271202dc321827271411100e2f082eb2cacc800319272711120e13270f2e2e0711312927310f27270f1214083314072807140e142f28272714280e2711100b120b302b2eb2cacc80031907092b2b3207110b311009082d800319001b182d800319142b11100f271327332b27122827188002bb1833f00818070f29141414140b1110019003192d8003192b2b272711070b1213310831272700029f1807112b2b27273133122b27271313120f08071428291414111414140b100e019003
                else
                  0x1a1dfde92f5a7a102182c2b1314140b14130589c6e4b8e0011834102b120589c6e4b8e004180589c6e4b8e004182c3234340f070e0d0a3027320c2707272730270c114c8ef7e78f8101ac180a0e0b0be84d1855f056180e31270e120bd01518320be8491852904b1855f04f180e0a0f130f0a103650180e331213120a029057180e073030132c50d00818302eb2e7e7d80518310b2c32302c300f072f14071107100f110c0b28141407112f2c2f07110b0e0218122f120b071212110a0e3310271307130727330a340f14140a111312120b12110a3232310f3413330b130b130f130a07142b2f2c0589c6b39cd80118341107071207122c120b131313120a53a0011832342c53a001182c0b0713029003182f131153a001181413130290031807110b130b0b07110f0c9802181311130a0e0d090604f6a177184c92c7f1a0e904182d33302e30302f2f342f2e0d0b0920b99bdc80061913100f130f122e3301a1e4ef8eb9a6ab0a182f2e2e2d102d342e2e2d0f0b0908313003c8ecf1d607180f29290f8412183333303129313129283428300f0e0d4ee604180e320e310e0d32333332323110332e293332090ba216180e08322eb2f4e9d20c18312eb2f4e9d21018313029324ee610180e33124ee60d180e33301233120e281312303414140e0d0f0b2ca6a45d18070c0a2688eea11a182ca680019f18102929140b0e0d00071927caec8cd00d193da4d1dbb6d40f191433120e4ee606180e1404df83efcdb416191429140e0d0f0a03bafda407181401a1dfe5cacd88810218282b13100e30071901f007190589c3e8e7a609181003c8e897b0071901a1dfe5cacd888101183312102eb2c991900c19141414100e0d03bafc800a18092688d48019180903c8e7f0861818094c8eff89a48167184c92c7f1b5e16618140a122eb2c8c3d0011813130589c3ea908002182a1312092eb2c8c3d001180b0b0a03c8e7f0860a18090b0a0b0a0589c3ea908001180a0b0a0b09080f070c2ca6f94618011733322f2d2d2f0c0e0b2f3209c29dfcfaa7e10e180b0e0c2f0c2e2c2e0d10340c2c31100d4cabc9bac9f1041901f0071932320c0f0f0f0c0e0b090703cba580b9021803bb88d404190b03bafdb40719072eb68cb78d04192f2c33332c0b4c92c7f6b781041909c29dfda8f4c10419091003bb88e0041903bb88e003192689abe004190b2688dd800719070d080217031704170a0717062ca894021903bb89840319072ca680081809001a182688d4862018090589eac4fcd101190589eac580b101194c92c7f6cdc10119074cb6a3ecf1a101194cb6a3ed87e1011909c5eea0b2c3a101192e33273327322d272d10272d27271211094c92c7f695a101194c92c7f6abe1011909c29dfdaa9da1011907142d1309c6cb85e8bfc1011909c6cb85e9dd8101
              else
                if i < 100 then
                  0x2812070f56d0018c18290f1230122da06d18120f1355fd80d080021913131313131309ba9196a480021913120a0e0d6cb38602181127110f271312132f12270f121313120a01cbf405182f2e071112142e076ccbb00118141314130cade00118136ccbb001181414130a1029322a342a091108072f2e110a1414140a1113270a2e270a122a272a0712112a27271208340e14340f0a09330f0e142e07113127070f0e142e07072711120a2f130e13282f2e130714131413270f0e130713141414130a1002902a1829270827310f2712120f0e33332709000a18271208132e2e272907121133322e27343228271427132f0711100c980d180c98061853a01218142927270f332f2e271110331127113411103133312f53a00418313107130590a001181427081312029021183232332e092933293328293432093429292f32092e332831122f311213323107100c980418312911120c981118132e292e313329282831292828283331302834131253a002180813140590a00218291312070c98181810131211312f293134310f070c980b1810133310102f32312912070e0c983f1855fd80d08002192f2e332f2e3313310712332f31270712332733120e2827091213121106efaeae800219132931281107272711131255fd80d080021913310e11311314270727341127111309271311121053a003181403c8e7f0b025180903c8ed80a0071803c8e7f080061803c8e7f0801c180903c8e7f08014180953a00418071003c8e7f0b01b18090590a00118091453a006183327111003c8e7f0800918090590a001183434070590a00318273314090e1414090590a0041814341409080a0d0c0b01f0018b18072eb2c6fee71e180a2d2d2d01a1dfde92f4e09901182d2c0f0e0a33122c1213120a0f13130a141431100c980118120a0f0e092ca7a40e18132a2a2a2909c1eefae6fc8103183131302930120f0d3002ce1801f002cd182eb2d5f7a60f180f2688fbb002ca183209c1eefae6fc8101182912110f03c8e9fe8002c3182eb2d6fea002c218143101a1dfde92f4d481011831132901a1dfde92f4d4810118291309100f0d0c4c8ef7e7868126180a01a1dfde92f4d4a331180a0809c1eefae6fc872a180a2eb2d7a0800218333212110a110a00411803c8e9dca0401801a1dfde92f4d4a11f180a03c8ea83d004182eb2d7a0800818332c3033332c2f30320d2c0589c4eee0a001182c330589c4eee0a001182c12112eb2d7a08003180589c4eee0a005182f3230303112130a3213130589c4eee0a0011832140589c4eee0a0011831140a08090e070b0c100f0a100f112e0d13130c0a090b4ee601e418072eb2c6ff8101e1180a0703c8e7fba701de180a03c8e7fba533182eb2c6ff8532182eb2c6fef501da180589c3de97b501d9180a0d330c0b2c2b
                else
                  0xc9a5da8003192f2e0d132f122e0d2e322e0f113230300f2e110f04f68c0c1832332f312ca6b00e1803bafdf00e18142e2d2e1310302f123232312e14130d2d142e2e2d0d2e30340f08070b132e0d13322e13112f0e2ca7bc02180e31342e2e3003bb82f804182f0e310e0d0b0d342e0d2d142e0d2e28321303bb85a00218323403bb85a0021830340d0b070a0c06090003d6180002c518058cc3f4d1f10519058cc3f4d5d105194cb2f6aba3c10519310c0ab1f01f182e31312c110d4ba2c980800319313113310e0d2d2c0f52b498e080031952b498e080031908ddac89c48003192d2c0d332f0f2d0d03c8e7f0b201182d2c11100903bafc80029d184cba87ffc1a105194cba87ffd7e1051909c69fa686f5a105192e0c5d80f00818340c0d2c140e0f34330d130d0d31300c1204f6800b180d2688d4a00418131204f68004180d03c8e7f0f802180f2e0d2e310d03c8e7f0f80218130d0c09080a0b07322e0d2d2e0a0f0c0736051811322a112a2a11100f0e2c10100a0f0d2f2f0a10330001cc1833322f140ca0019818342c0f0a0e0732300e300e0a0f0d302d2d2d122a0aafc001b218301313332d0701a6f001ab183312122713122a343134312a070d0f0e00019a1848019918120d072e2d2d33120d34300e07072733070e342d07300e0a0f0c2f2d31100c072d332d2f2c2f2d2e2d2e2d2d2e342d342d2c11102f1211321114383818111007132f27142f332f070d102727332d142d2d2d07111006a39d86800319113112268e900c182d272e0712142f0e2e141407100c131312120f0e0f130f0f0e2f12111011121111102e3131121034132e131252b498e08003190c120c1211131313130c132c130c13141312070a090b081dc4800119342829321110142913290c100f0e0c7d183607181132320f110f340f11100e09312d2d2d31333330323231311131312d2c32113410090f0e0057183ed6d480031905d78bde8003193329332c0912332c32092d332d332d2c12332d3033101209313234340d2c0d3013120d2c32090e0f084fba80031905f6cae0031913290cd426180f09332c2c0f081028323311100f361018111655fd80d0800319098bdecff48003192f2f2f28292829333312111416292d291411100e070b0a0117063acc03193601c7180d2f2a272a293333292f090a1008290582d47d180f100a1300561813133331070a100bd60180180f18049d18272f2a342a2a071109130a32071232340a090f01fc6a180f2a290bd81a180bd833180bd2641850f063182f100bd82e180f019003fd181327273312302f3209019003f3183112340f272f090a08142807100bd61e180f1312313029113410070f0cbc019a1828291430070f110a33111050f007180f14280707120f019003c51856d001901827131229282f121312071332
          else
            if i < 105 then
              if i < 103 then
                if i < 102 then
                  0x589c485c6810318111209268ae2b002a9181312074c8efaf5dc810218313001a1dfe1b5d3f08101182810074c8efaf5dc8105184c8efaf5dc81061809c1ef9db4d481081813100f3109142813100f100f0f130f1413070d1303daee281801a1dfe1b5d3f081011828301209c1ef9db4d481021809281413074ee60f180d1429081309c1ef9db4d481041809c1ef9db4d481041801a1dfe1b5d3f0810418300930141414070f07100f04f6a0021809072f2704f6a001182709080d0c0e160589c485c6815e18090589c485c68339184c8efaf5dc877718090589c485c68336184c8efaf5dc877f18093103c685c4011831090e0c0753a010182c2f292c112c32320911292c0911070e0590a00d18131329290f0c130f2c0f01a1dfe1b5d3f0d76b18090e1603c685c001180f2d03c685c001182f1412121101a1dfe1b5d3f0d773180907101653a00d18322d0c332d2d2c0f3308800a180f120e0590a007180590a003182dda8008182d0c2d2c0e2c2c130e2d0c2dda800218130e1312070590a00418111311101103c685c00118111110113331302dda8008182c132c2f130d301203c685c001180f2d12070c0218111332131114111311100590a012183330302d2d3213120f2d2d2c2c0f310f120e03c685c001182d132dda80071803c685c009183334112c33102c2f0e03c685c0011833111410120701a1dfe1b5d3f0f901182e2f0d1409c1ef9de2aea10a1809c1ef9db4d4a1091801a1dfe1b5d3f0f90d182dda8007183414132e2e130f1303c685c00118131012300f09c1ef9db4d4a101182f300f3101a1dfe1b5d3f0f901182f0d03c685c00b180c0f142d2c1401a1dfe1b5d3f0f901182c110f0e0709080b0a2f332d2d2c2d2c19e281f1d2a001182c1301170217041705170412112ca89027182f0401bb1812112d03bb88d423180f102405182f300d19a7c786800319313018d41f18120418300d0f312f302d3b9bd880031905b1838a8003192f30322f303031302f0d0c30132ca98035182c1205b1838a80031915dee4d1f00d18323331300d058afab68003192d332d332c2ca89001183306f5afa9d48003192ca8900218320d34300d2ca89005182ca890021803bb889804182d322d3003bb88980118342c2f0e0b1312131211322d320c2c2d2f342e31130f0ba20f180f33312d312f332c320d0c3134332c2c2f2f2e10058afab68003194f8007182f2f2e11100ba00a180d04f6f8081833102f2e331631122caac005182caac0021803bb96a005182f31302f2e2f03bb96a0011831120d05b1838a8003192f124ee01e180d04f6f80d184490f9a0800319333211322e301333333204f68616180d07a3e1f0848003192caac004182f2f2f2e03bb96a0031803bb96a001182e2e2f1431312f03bb96a0051810323033310d0c0b0a0706
                else
                  0x50f001181427300f0e03c8f18da00b192eb5d090800b190703c8f18da00b192eb5d090800b19070c0c0b2eb39a86800b190589e5fad2800b19070e0d08031709c29dd1e78ba1071901a1e4eb8de1a7b107192f100803bbbdd00b190707170d090a0b170601170d09c29dd1c4c2d1031901a1e4eb8aa4f3d108190e0c04f68606180c01a1e4eb88f3d68104190e09c29dd1c1abe9021901a1e4eb889ab3e907190e2ca6a00118310e0c0b0117100c7dd0041902171134031711100f31323201172c30300f110e2b101213130403181313341312110803bb90d00419268cf0800419070117110b1202171212111032133601f0180b2caac404c1180bd619180d03d8c004be1809c1ef9db4d481031801a1dfe1b5d3f0810318292828519001e718340e1156d0028d184c8efaf5dc8106182f2e0828130903c8f2fbb004ac1803c8f8cf9004ab1803c987e2a001dc182eb3f3cde004a918071050d4021809c1ef9db4d4870119292cf5900119011701a1dfe1b5d3f0a1031801a1dfe1b5d3f0a101181030100f09081312112eb2cba68105180589c485c6810e18282f11092f2f1203bff3f00118141128111209268bd7800486180389e004851803c2fbe00484181207c00482182d800481180588e00480182da1e003ff1812130589ded2efa003fc1811071650f00418121111102cf9a001181313120750f0111829070929071131091313120738a003e118290712101309c1ef9de1cda3221809c1ef9db4d483211801a1dfe1b5d3f08730180950f003184c8efaf5dc810c1809c1ef9db4d48130180909c1ef9db4d483091801a1dfe1b5d3f08731180903c08ca001182e3403c08ca0011831131205829810183403c3cac003c718291333273310292e2e2929290712162cf9a00218111014072cf9a005182f310e110703c08ca001181007142cf9a0031807141103c08ca001183413121403c08ca0031812301409080d0c0b12968b8d8617180f09c1ef9db4d48101182712100f0c000f1809c1ef9db4d4810218092814070f01ebf0bdadc009180f09c1ef9db4d4810218282701a1dfe1b5d3f08101182807120f01a1dfe1b5d3f0810118271301a1dfe1b5d3f0810118271301a1dfe1b5d3f081011827100f0c0d4c8efaf5dc810c18094c8efaf5dc83061809c1ef9db4d4871018091201a1dfe1b5d3f0950f18091112968ba5b00219021703170701ebf0bed680021812111119e281f1d2a001182c0711141301a1f9c3b7c5c2c1031801a1dfe1b5d3f0a1021819e281f1d2a001182c0709080e0d130d0d0c10268a93d002cb1803c8f3d1dc02ca1803c8f8c09002c91801a1dfe1b5d3f081011833120d140d0c0f01f01a180d0ba23b184ee646180d2eb2cba68103180928274c8efaf5dc810218313001a1dfe1b5d3f08101182811070f01f010180d
              else
                if i < 104 then
                  0xdc9803193334122f0f2c3311102f3311341131342f101604b0d1aaadea0d180f0d0c0f0f312f143110102f0f14311330331202f78790b4cc01192d2d30323114101211320d14120c2c10331012340d140c320d0c0c332d32311031120c160d3014113011142c330d33120f2ca6a005184ee2341804f680351804f680018a1804f68401ab180d03bff2f81a1803bafcf8041803bff2f81f1804f680171804f6801d181303bff2f8721804f680711804f6800197180d2ca6a00f182ca6a015182ca6a023182ca6a01a1803bafcf829180f2e2e11342d2d13311312141103bff2f816182cf6f05d180581a0711803bff2f8018c180d322cf5820d1803bff2f811182cf582571804f6806b1803bff2fc0186180d2e0d0d0d30122d13341232111303bff2f8471804f6806b180d2ca6a003180e33322ca6a002180581a005180f2ca6a001183303bafcf801183203bafcf80118330f0e2cf58019184ee0181803bafcf802180581a01b181403bafcf801183203bafcf80118340f03bafcf80118340e0d2ca6a00b183414122e0d34302d34341303bafcf80218320d03bafcf801180e2f03bafcf801182e16162f03bafcf8031803bafcf8041803bafcf8021832323303bafcf801182f2e0d142ca6a00e181413132f30332f34122e330581a0191804f6842f180d03bafcf801183303bafcf8051803bafcf8061803bafcf8071803bafcf805182e300f32313303bafcf801183203bafcf801182e0f03bafcf80318302f0e03bafcf801183304f68009180d1403bafcf801181131140e31310d03bafcf80c18341313132e14330e1213340d0c2eb2cba68716180902fd89d0a001b51823dc9db28001b41832312d0e13121006a3a7b3d00d1902daba99b00d1920b997c0f80e192eb2f69cd802182c13140589c7b08ee001182c13100b03c8eceff21f184c8efaf5dcf9161823dc84e480019e18000b182d2f2f2d312d333333332e0589c797b3ac06182e2d2e2d132e31104c8efaf5dcf90218312d2f01a1dfe1b5d48aa10118330d1209ec800b1958cc800b1909c1ef9db4d8c10118322f122f09c1ef9db4d8c1041801a1dfe1b5d48aa105182eb395ebd80c193412333201a1dfe1b5d48aa1031801a1dfe1b5d48aa101182f2e2e140d0c09c4e6a59886816a1809c4e2de8dd48169180f2eb2f6f6e015182eb2f6f6e023180589c7b5d3d82f1809c29dd0abcfa1211809c1ef9db4d8c120180589c7b5d3d803182c34340f102c301218312d30122c2d30120f0589c7b5d3d80118302c0589c7b5d3d803180589c7b5d3d801182d2c14331031310bd00a180ba40d182f0589c7b5d3d801182c0589c7b5d3d804180589c7b5d3d804182c3431340f3114312f0e0b09080a074ee52f180117073614180e03c8f18da00b192eb5d090800b19272c2718171833333132
                else
                  0x310c13040194181367eedba40119120c121111320f01d01019113302f78790ccf015190f12332c121104018018131103bb888c7618113204f6861a192ca6a01b190b1019a7ccd4d21918302f30102f2d1cf0b4c7c001192d32300d2d2c302d302d132d64b3ded001182c2c2c330f111102f7ebc49ea4051967eedba4051912101cf0b4c7c00119300d2d130c302d332d322d142d31133467eedaf4061932302d2c3033120f2d2d2c2c100f01cc0a1907f20e19300f31143030302f1030300f1204f6b624180f028fb6a80119312d130f0d0c2d32330c0f3112110f1134320c1431132d2d2c2d13130c0c31310f1004f68619192ca6a01c190b0e01170a01172688d8c02e182d2c32120c112c1110091711120a170c120f110b170c1711100c1119301319112f2c320d17300e18110e17320818110f170c101911101711171217131113173211100e03c8e88aa00b1803c8e88aa006182eb2c7e48015183313111110332d100f2d33342d2d342e2d2e2d2d0c2f2f2f332f2d2eb2c7e4801018130e0e342d1013300e2e332d3434340f0589c3e4a9c005180589c3e4a9c003180589c3e4a9c004180589c3e4a9c004182e0f2e2e110589c3e4a9c003180589c3e4a9c0031814172f311616130589c3e4a9c001182e341012151703c8e88aa0161916171c170b011703c8e88aa006182eb2c7e48002191cf0b4c7d22918332c112f02172eb2c7e48007182eb2c7e48005182eb2c7e48006182eb2c7e48007180589c3e4a9c007182f2e2f132f2e2e2f2f2d2eb2c7e48004182eb2c7e48005180589c3e4a9c008182c132e2f0e2e132f0589c3e4a9c003180589c3e4a9c001182d2e2d131616341167eedba40519051767eedba40d1867eedba4101867eedba416180d67eedba4121867eedba4031867eedba403182d0e2d2f67eedba40418300d2d3467eedba404180d2d2d0e06170d07170d0c1202c8d4c9f1f20119330f2e300f2f2f0c3130300f0d110117130e2dd9d3ffade0031933340c2c2c2d342c1402170e0f11312e04f680011904f68202190d31341132323414320119320519112c2c2f1132313213132c320e001818301213133313322f19a7ccd4d2011903c8e88aa005180f0589c3e4a9c608180f301214131212140f0d03c8e88aa02f180e112d0001192d12112f0f0e0f2f112d1002c8d4c9f1f00119130f310f130e120e12342f102f142f32130f132f2f331313322f3331320e0d0c0f2d0d1201170f323232130d2d31004218112f0f0d12322f23f4ff93aaf005192f32320f12333033340d0c121111111032330d2396b009182d130c120c02190c12112d0c141602e88dd6071812121110122d1214130f02170f0d0d0d0c0f0c0f100f0d031704171205170e3333322c31110f2d0d310d320d2c110f33332f122f2f2f1311322f2f3218ce
            else
              if i < 107 then
                if i < 106 then
                  0x4f1804f68271182ca6860190180b4ee016180b1332311004f68210180b0f333232130b332c3332320f140b112d2d2d0b110c0d0b3148121810120c0f0b3232130c2d2d2d0b100f140c1112120b121014120b110f2c0b12130b0f0b1213121312120b112c2b10110d0d143314332b110c300b2b3312110b3207fe1018130b130b2b13068c211830068c20182d12110f0c18181233120f0e081812130c141812040a1812331414121212130b1313122c0b0f332b0f1312110a0e0ba001e9182689a7a204ae184ee204ad1804f68602190b2ca6a0121804f68608182d30322d04f6b4021804f68605182d343403bb87d00118302d2c0f0e0ba04e180b03bafcf84c184efc05180e2d2c0f31310c2d03bb94bc01182d2c0f0e3002f818330f2d340d342d2d2c3102c8d4c9f1f230182cf4e001c518330f2f33332c2c2f0d000b193332311312112d3131180d192d130f0210192f1811192f13162f1214160bcc03a0182c33332c311212110c1411330f0e102688d8c009182688d8c0041803c8e88aa0121804f68420182ca68c42181104f684051804f6841e182ca68c4118110f32320f340e04f68417182ca68e18182ca68c3d1803bafcb641181119a7ccd4d2291803c8e88ad003b418322f112f312c2f03bafcb80e18112d03c8e88aa01d18322c2c122c2f2c320f2f2f2d130c07a3e99db5de4e18342c2c2d340bc602e11803bb87f402e0182d2c340f2ca68c251803bafcb62b18112eb2c7e4800a182eb2c7e48006182eb2c7e4800e180589c3e4a9c012180f2f2c2e22900c192d0f068c12191624801319342c2e24881419162d2d0e2f2c2f2f2c2d2eb2c7e48006180589c3e4a9c00c1833130bc402b918342f02f78acbeb8015192e2c142e2c0f161614320589c3e4a9c005180589c3e4a9c006180589c3e4a9c004180589c3e4a9c005180589c3e4a9c005182e2d2f2e2e0589c3e4a9c001182f1801192d0589c3e4a9c00118343311100b26969fb201d8180dc6f201d718769dd203191002c8d4c9f1e002c518130f310f2f0c32312c0f0d104ee016190b03bafcf802b6180f130f0d10313031102ca6a018190b0f0f111ea0ae01190001ae182b2f2b11100d112b2b0f0d120b0d1ea0ae011900019e18322b2b312f000198182b0f23f4ff93aae0028c18160f310f2b142b322f0d100c1ea0ae011900018718000186182c12142ca7fc018218141211100b4801192b2b10110d13a0341800331834100d0b110c006e1804f68601190b0b0b12111313131103e69001191ea0ae011900611804f6b46018130b2b13120b0b12121311110d0d162eb2c7e48001c7180d04f68004180d04f68003180d14140d0d0d140d0c100f11110f0d4ee602180d130f0d0c13130d0f123332310d03c8e88ad201a4182f312f2f310f0b0d0c7b93d201191102019818
                else
                  0xa003180589c3deb0a00318161313332eb2c783a006182eb2c783a002180589c3deb0a006182f05cab2dc01d118303130330589c3deb0a004180e2e3133120b122b0f2f2b102b0f0e2688d69026182688d690121803c8e7fc98371830021912103130300b0f102b12102b2b120f0e120f03bafc860191182b2b0f0e27caebbc80021938a002193103bafc86018d180b33312b2b311210311031313013123232310e2f323431102ca6822d1803bafc867b180b03c8e7fc982a1803c8e880f002193312120b33332e3312110b31312b332f2eb2c7b780021902e882b06f18000b18312e2b1209b01319312b3134131238a2141913112e31331c89d8ae5c18143312102eb2c783a00f182f140f0e2f1312322f0f0e2e2f1411120589c3deb0a004180589c3deb0a002180589c3deb0a003182f312e0589c3deb0a0011831142eb2c783a0051831301334122eb2c783a00b18162e1331132f2e33333432160589c3deb0a00218162f2e0589c3deb0a003180589c3deb0a001182f31142f2f2f2e2eb2c783a00f182eb2c783a005180589c3deb0a012183130342f0f0f0e323131311410160e2e2e140589c3deb0a00718113030113031140b0a0d0c0704f686161907331212110e0b0a0c1c180d50d404182f32310b2cf59001182f131212110e01f6018c180d01170f021703170f0f2a32113411100e3206182f320b04170a100bac0f1805170a110f061701f409182b2a110bac0a192a110f0a17100f0b0a040e1812100f0e0b181230122f1212330f100f332f332a100f12122a100f110e0d312f0d172e2f0e2e302e120b000d18312b2b2b120f079e84ac13190e170f170b0e1110130f10172b13320e102b11170e0f2b13320e0f2b130f2b2b1217330e1109aaf013194fbcac1319302b111131132b2b2b2e2b162b2b2b0e120a13170d0c15171617071313110b1013130f101110000219110f1001f40219104f980319102b01170f011702172b161212163231100b0a1111330a01170217162a12112a0f2b333031133332310b12130bc00518079e84b201191311120b144fd8011832143004fac002182b3213321211323233304fd8011901170a04fac001182a0a04fac002180a320b0a140a14130e0b12120b0a0a120a2b2b1230322a12163433322f33320f31100b0f2d2d2d0f0d0b100c5d80e001e81802d7cf90071813120b079e83f001e318130c0b100f332c2c0b1104018418120389b9f401d6181eb7ae9801d518131221edb49801d2180b2b13120f1211100a0f2d2d2d0f0d0b100a2f3233320f31100d1fc4d4c0011902c8d4c9f1b001b618130a0d100f038c01b0180001af180380c3bda40119248284ad90011912131227caec9ce001190a0d13120f1211100c4581cc4c182ca686019d180b104581dc4818340b0b10110f4ee0411804f682
              else
                if i < 108 then
                  0x13122c0589c4bbd88002180589c4bbd8800218121410110f0a0706081709170a1706092688dfd601190e100f11140e1331100f011712100f0e0e0f0c020c1803bafcb205a7182688d6900184180d0b01a7ac01eb180389b99805a21812332e323110088cf001d11803c8e7fbd00218312e2e2e323105caa4e801c8180589c3dea1a001182e3431300b0d2ca68c27180d03bafcb81a1803bafcb23b182688d6900192180d0e5d80b0058418333333332b0f0e01f0021910102b3313100e0f2ca68c04f31803bafcb204f21803bafcb668182688d69001a3180d0a5d80ec02af18331211111111100b0f11300b03c8e880f0021931310b100a0f302f332f3332110b2b3312110f18031930302b110f6002192284061912112b3312113214310b0f0a0e03c8e882e002192f332f0f2f2e0f0ba002192f162f2f300f2f30342f2f2e110b31312b0f01f603180f132b100f0e0c04190069180c01d5183001d418312b3116112b300f0e0b110f0b0f0e01f002190001c3180001c218310f313132019f8607192b2b340f0e10310f019401b3183232131311105d80ec01d618162d8810190f2e2e321102bbdca202e118019401a318320003de180003dd18331332111602bba4111918cedbf802d7182ca68c03c018300e302ca68c03be1803bafcb003c0180f2e110b0a32310b34310b0a2688d5f40218112f03e002193003c8e7fbac3d1830301316330f0b30302f310b03bafcb20718112b332b2b100f07c2121903c8e882e6121908dc906918006818229ed188671833332f3432110a03bafcb21c18330b0b0a0f123332310f310b320a1132312b341634340a3234110f1060051960091922840c1932320b0a2eb2c6ff903a1810120b2b2a2eb2c8f7e00d192eb2c6ff9213180589c3de97f63218102eb2c6ff90301810310a0a312b03c8e880f002192eb2c8f7e00e192eb2c6ff9208180013180589c3de97f6251810320a2a12320589c3de97f61e18101631040418330a313110333203fed5fce8a0011903d3ec97c680021916120b10342a100002c81834100002c5182b2a320f8002c1180002c018110f0e2688d6902a1803c8ecf29801e21804f68401e1182ca68002b8180b312b0b312f04f68401d9180b120f0f0e1338a61619133312111638a21519310b49f7d6018b183331340b49f7d60186182b3105c5bcbc0183182f333131312b121004f680531803c8ecf298791803c8ecf29865182eb2f3a9a201871804f680631804f68075182ca6820184182eb2f3a9a201b1182ca68201b01803bafc8601c9180b2688d690021804f68014180b2688d69008182688d7800219331039182e323004f6801e180b03c8e7fc9809181330312f0f0f2f2e1203c8e7fc981218162eb2c7b8800f192ca69c021830333130303431330e160e0e133132162eb2c783
                else
                  0xc03dae801ba1806c8f9b48001190d2c140c0c131412114ee008180d1304f6800d180d0f0d0f0e160e130d0d0d130f0d0c1032113211100d32112e11100f0f130f0e0d0c162d33122c33321104f68605180d12310d0e0d0c04f68006180d0d0d330d130d0c1003dae87418160191d987b06e181313130d101582a86c182f111012110f0e1313100d110f130f0f0e1006c8f9b4800119331210132e2f1230110d100f13100f0d06c8f9b48001192f2d3030302d0f110e161313110e110f0f0f2f0f2f0e0d1006c8f9b480011902e2b080011958c8461805b0a84a180d2d30120001e3181413140d14e7b69025180e332d342e2d16121310110c16305a180f30281801f001cc180f4f80531804f6f86e181030111801f2211801f24a180ba60196180f3001891801f00196180f0f1213120d01f001ba180f0d120c0ba6018d182f130d4ee005180d0d141313130d2f2f130d0c100f0d0d0f0d2f120c302b180f34601801f07d180f04f6f83f18100d121201f2161801f257180ba67a180f160c12330f30310f320f130c0f0c320c160f0d04f6f8271810300e180f131206ef828880011955f9c5d480011911131204f7d836182caea23518331033123113101313132caed02a182c1031120f0f0f120f2f31121313120f122f1213110c113131131131330ba645182f0f0f1313132caad03e182f1313121016131211131312111311120d0d0c320d0d0d0c0d0d140c310c1013120c113134100c2c1416160c0d1331131334122c2c3110140c111010140f0e0b0a090706011702171013100f0e0d2ca6b612180c30310e33100e0d4ee605180e2a120e10140e0d0f130f0e100f0f0e110e11100a0f0e110a0380c2e08001f4180a100f110ba809180e0a2eb2cbc0a80c180f0a13120a110a1312110e110a2a0a110f0380c2e08001da182481fed68001d918120a0e122a1212130e0a12110d0c0b07028fb69a5d182688eea61b180e110e0d0e1110130e100f03171112110e2e11101848180e130e12110d0b0c2ca6f83f1815dee4d1e02618120e0c0f04170c00071913132c110e100b001718110f100e11100c05170b0e028ea9bfcc591802dabaecf0091803d3ec9fbd905618380518110e19a7ccd4c056181312110e100f00018018042d18110f07170c0f0f120b0380c3c3947618248284d1d87518120f120f0e13120f1211100d000d180c66181003bb80c00a182688eea02d180433181013140e02942f1810110d123100311836561810131136521810365018102c12100b131211101211100e12121011003e18131310110e10120d2688eea009180e121313121111120d13121e88f48031181211100419181212101010141303849ba025181e88f480241803c8e9a4800318120e101013122eb2d1b9c001180c0c102eb2d1b9c0031813131213131014
        else
          if i < 117 then
            if i < 113 then
              if i < 111 then
                if i < 110 then
                  0x1212100c980a1814130f131113140c111253a001180c0b53a001180c1453a0041853a0021853a003181112110b0b1053a002180c12130a0e0d0a120c0a13120c0a131312110117121113130c1314248806e0180035180e1110130e100f0c01f9d406d618002b1819fac02a1801e3a2d006d3180ba608180f1c849ae004ac1813120f15c0c7c0221801e8a9b0c401d41814140f0e0c0d0b08d9e0011904f18a80011910310f33100f0e3ed1de8001191cf084ffe606190ba608180f03bead9203b21813120f4b9f8e848001192e87ddfde2bc071914140f0e0b0d0c019c02821804711840cce0011911d8888001190fbdc001ef1813122f2e133210141312323113100c12c7f401ee180b8edec01e18130f0e10310f0e2e1213131312111007ffe0068418110f1211310e03bdd8e002e7180c12183012180e11100c121111100fbd9001bf18018fb7c403c51855f9c5dee4041911313013120f1410113213111012121211160f141105c4e08005da181144f48005d8180598ba8005d7181621e005d5181111112f0e0e0e1114100c0b0d0a72b0011906edc001193042180b1312111411100e34a0ea8001194ef405b91804f7b405b8180b0d0c0c06180d01f60d180d01e383c002190bd8029a180b34a0ea80011904f7b405ac180b0d34a0ea80011950dc02931850f40292180582e00291180b13141304fac00118140b04fac0011812100b0e0d0c11100f1012111111100f0e0d0c3023180b130f110d0f0d0c0e27e201eb18100f1133100f0e0d06a2a3f805191312310d36eca0018718300d102d132d13120e0f0c1603bb87d60318110c04e3181403bb9e842618111004f6b623180f12110c111004f6b61c180f0620184eec01bf180bbb9dd001be180f0d0ba008180d0ef6a4f001b91804f68611180d0001b61804f6b001b518131216331333320d16320d30310f0c0e0b2a8e121813120d50f40e180582d4019d180d04f7b40286180b0e1312111411100e0ba60289180b11100f1012111111100f0e0b04f7b40499180b05fce88c8001192caf800281180b14f5e002891803bbbdd801ff180b03bbbdd20282182b12111403bb9bf601fc180b0f0e0d06a2a280011904f7b40486180b12110d12110b3606181132110d0b143211100f0e0003f21813132b11100f100f04f7b403e9180b0d2fae03e618428cdaa408192b11100d1303bbbdd60281180b0f04f7b403dc180b31312f100b02bbfaac3e1802b68a8001192f2b2f2f2f2b11100d0f120b2caf8003c7180b01b6e69003c5180f120b330f0b110f12320f0b12300f0b2f1301878003b218131333333233330b122f0f0b142b01e4b3f880011965a003a2180b0003a0183134161011322b0f0d0e0c40cce0011904f18a8001190f0e100d0f0e0d0c45c7d68001190f0e0f0e310f131112110d10
                else
                  0xc0e04c4e48051191313322ca68c031803bafcb60418112f2d2c2f2d2f2c11100b2f140b2e2b2e0b2d06c6d6dad080511911322d1403bafcd613180b0c1004e4c5bc8051193331342f30332f3410122f2d122d34120c0d2ca6a0041803bafcf8051803bff2f803180581a00b180d340d2f2e04f68002180d340d03bafcf80118322e0d0c0b0a070908064f9208181213121211100d0c268dcbf609180d1311100f0d100f11100f112eb68b9ae83418058cf02a181310100f0d0c0b3008180c2cb29816180d01f21e180ba62a180c01170f1c84868003190ba003180e0e13100e100d0f0c120c2eb691acf410180e0f4296dbc8091920b5afc48003190e0c0e0e0c100f0d02170f0589eaf1a88811180e110d4ee604180e120e0f0e0d12110e110e0d14110e27cacdc1d009190f11120d1616130e0e04f6f80218130e0e130e0e130d0c0b0a09120e0e0d0f110e0f0e0d01f269180ba606190a4fd836180b3006180a01170d0c04face3b180b1f9ba1cc5d184ee05c182cf6d05b182ebdd0b1d006190c0f4ee057182cf6d056182ebdd0b1d006190c02d7968080531804f6b2031814111060061911111312100f11f0f3c7e0471811f1a0c0a046182689a7a00118130c004218160040182ca7f03f181603bb87a03d181303c9caa88006192eba99f3b006192eba9588d00619130b0e0d0a00031902170d0a0003190a13121112131212110e0d0c03172cc0a006190006192693ddf60a180e00071903c9caab800619140f0c1104f6d406192ca9b006190a0ecec1b180061904bf9fd8d0061939bad9c1900619130c14130c120c140c132ca980061903bb90d0061903bbb2b00619268cf08006190a0e0d0b06170907101310100f0e0581d001191013100f0e01170d04c699c0021905f890f0011904f7b402190a01170e30f180f001192693ddc008180c110c100f140c112caf8001190a029421180e0c2693dde41b180b382c180e0a004d181312110f140b110bd40218110f0bd402182cacf401ef18100581d001181203bbb2803d1812110a003818360186180e13110f0c100f100f0c100f0c100c0f0f058a96e3de805c18120b0a1103a5c9d7c7de0818110a0bd60918102caac401ca180bd60b18100a0a1212110c0c0c0c0b1801bd18068808181314120a0a121212121211100f0e10100f0c13130c0a160a12110a120a12110c011713100f0f120a02170a0f1113120a13110417120c100c0a140c0a0c12100f13120c160a12130c110c0a0072180c0c0c0c140c14110c130a006618058a96e3dea401180c058a96e3dea401180a11120b12100f120a13130b120c0c140c0c14140c0b110290061810131010100f140c9805180c98021853a0041810100f0f0f1053a001180b13051706170b0c0c140c14140c0b0717120f0b140c53a002180b0c1312
              else
                if i < 112 then
                  0xc0c3313132d0c13111118cedca42418028ea9c0942518110d11130c0c0d0d0d141216141614131212132fa8761812100f0e53a00e180f110d1236018e18110f11111316110f0e0590a421180590a414182dda8e3f18041218041d180e3c18043d182dda8e50180e4f18360183181153a0161853a0091853a01c180590a033180ba604180f120f340f0e3ea5b8800119130c327c18110f16130f0f120e05d3a4bc800119112d120f07fcfeebb2800c190f0e1605d3a4bc80011947b09dc08001190ba012180f0f3313132d133216140d112d13130f16120f0e120c0590a00218120d000c180c62181153a009180590a01e180c120e13120e04221811120e0e12120e00281812120f130f120e12140f001d1828b2f8a04418001b18365418110590a00318130e120590a00618130e13131312162dda800118130987f290c48013192dda800118131416161303c685c001181312112dda80031814120f03c685c0031803c685c001180d0e0c142dda800c182dda8005182dda800d1803c685c01118140c0d0f2c0f16140e0f0f0e140d14160c1314140f140c0f330d2dda80041803c685c01018320e0f0e07fcffcd97840f190e130e0e162d12120e330f1603c685c001180c03c685c00118121616141110090b0a080117021707051706131714170852170406edd0521901b6e6cc2c18313018d40b1831300d04f6b609182f332c0e9dd1f00e18323331300d1801a41805d0301832332d2c312ca89001183304f68006182d2ca8900218320d34300d2ca89005182ca890021803bb889804182d322d3003bb88980118302c2f0e0b04f18ca85319312d0ba604182f3132312f2e33312d312f332c322d320c330f2c2f2f2e100ba030182cf9a24e184ee24d1804f6864e180d4f8007182f2f2e11100ba00d180d04f6f80b18322f323331312e04f79c0c183133103da4b59cea805c192caac0011831142caac005182caac0021803bb96a005182f31302f2e2f03bb96a0011831120d19aa9a2518323134312d2f04f6f81e182f2f2f2d2f2f2e0d120d323331313311313304f68624180d331232332e2d342d311032342caac004182f2f2f2e2f2f2f2f2f342f2e31312f03bb96a0051810323033310d0c0b0a09080703c99e84b954193232332e2f2e14320f0e110d311032102d310f0e01f607181001f60618102d3210143434100f0c092eb6da8a8159192d0f0e2e2d130c10360e1811360d18110e360c18112e1236091811331211140f0e1414141110090b0a070fb051192d34342e03bafe9001182d0e100f0b03bb858013182b2b2d2b300b0e0f0c333201f40118321110100f2e2d0e110c340d03bb80c001182f0d03bb80c001182d33140c3234340f0e0b0a4ee61b180d4ee619180d0a0d32110a12110d0d30110f0e031812120d12162a2b13121211
                else
                  0x183615181102e2b08005e21803c3f2b802b7181313121116528ad590800119528ad5908001193898d68fcaec101902dcd1f9fc01f6180e160d120d0f0e14141411100c0b0a09028479180cd401a5180b091607ffe80a1950f014180d2f93a005be181016c005bc1828818fe005bb181310100f0e0953a402b8180bd61e180d1605c4e3b00b1903d2ccb005af180e03dcc3d005ad181028b2abe005ab180f0e0e100905a8de02a1182f889402fb183005a318331312110f069fb5e4800119130f132d96c005991803d4d0dfd40296180f100e18059418600593182cf5960918102d96c00590181410110586f0058c182d96c0058b180913131109100f2cfff59c04192d80b9d404190494f99880011950f003180f0e11130f0e2cf9a0011813161413122ddab004f3182de68004f2182dfcc004f11803c9938004f0182eb78004ef182ecdf004ee1803ce988004ed180582980418112dad8004ea180e122cf9a0011813131638a004e31803c08ca00318162dad8004e018131303c08ca0011813161412090d0c0b2eea94a20381180f0f0f100d018cac8215180e0b8eb3c7a604181112111412110d04f68607180d13120d04f68604180d3414100d0c120f0d130f13130d0d130d101311110d0d1311130d14130c0e09164ee08001192881d180049b18100f0c12111111100f0953d40490180592b60198180f1212111003cbd3dc01911814140f0d0c0493c88001190493f5a005192cfecc80011905929c0480182de6e403ff180c0d11100c26fef8a003f9181113121106ebc78c80011913130189ac311813120c0d0c110f120d04f68602180d0f0d0c12101010140f111605f9ad908001194af985b0800119160d1013101011100c10130c13130c1014130c0c121210110f090e369280011936928001190493c8800119110f0d110f0d0014180e0e0d110c53a00e1812110e02c8b81d18121113122d141412110f1606c5beb880011906c5beb880011906c5c2d4801119528af6fba0121914132d13122dda8002181213121312121311100c982d180e00061853a22a180e0d23fa5a180590a604180f18d7b001ab1813121111100f0d0d0d0f1026f0a49602181033310f100d2deaa401981831321001f9900194180fbacc01931803c6f0f801921813121011111010140f0d0e0c0c980185183030110d0f03da9fa852181028aaaea47c18100d02bbdcae02d01800371803dba6cc771800351828aaaea47518100c069daf8808190d0c110d0d130d0c101606c5beb8800119121c89daac031812101010131312110f0f110d0f0d0c110f0d140f110c16121ea4f00518120f0f120f0f13131211101641e0b480011905f9dacf800c19131228aab58001e218101802901831121002028c1804028b1813300c30121212111002c8b40281181613110c10120d
            else
              if i < 115 then
                if i < 114 then
                  0x2c2b26eb8c804f1803d0b6b4800218004d182d4c8ef7bafaa24518120f26eb8c8002182c0f03d0b6b48001182c322b0f26eb8c80071826eb8c80041826eb8c80061803d0b6b48007182c2b2d2c322a2c2a2d2b26eb8c80031803d0b6b48006182a322d2a2c1232131103c685c00618331111330ba601da180f03c685c00e182b2a0c312d33332d2a112a330ba601d1180f1326eb8c80041826eb8c80041803d0b6b48005182a112d2a1326eb8c8001182d34112b11340f122d2d2b26eb8c80091826eb8c800c1826eb8c800f1803d0b6b4801418312a3334341232342c2d019c8eb28e01af1834312d322c31310c2d26eb8c8002182a124c8ef7bafaa41118111203d0b6b480021803d0b6b48002182d2d4c8ef7bb85c2019b181103d0b6b48002182c2d03d0b6b480031803d0b6b48001182b2c2b1332110ba6018e180f102d340d2c0d2d2d14342d0b26eb8c801a1826eb8c80291803d0b6b48037182b33320d0d0b0a2a30333214122b140d3411323012340d0c0c142a31310c2b31310a0a14332c330d310c310b0a3233320a342c330c330d26eb8c800718342b2b2b342c0d26eb8c80041834340c2d03d0b6b480031803d0b6b48001182b2c2b141103d0b6b5d20e1801d20d1803d0b6b480031803d0b6b48001182c2d2b141003d0b6b48003182b300c03d0b6b4800118111003d0b6b480041803d0b6b480021803d0b6b48003182c0d112a2b03d0b6b48002182a311403d0b6b48001182d03d0b6b4800118111003d0b6b480061803d0b6b480031803d0b6b480061803d0b6b48006182c2a0d2c11102b03d0b6b480031803d0b6b48003182a0d2d140f0e062c3316161203d0b6b48001182c33302e180f0590a004182dda800b1801f62a180f0c0f0d32110d0d0f0c0c05180f2b121110331212110f111201f612180f120f0e0418120405181214141213301312101312110e3c03191806d01805d006cf182cf59618180e2d96c006cc18300c120e0f158fc2800819100f1126b697d0761850d04c1813100f0e03bff49007180e03e6a4038218131312110e2d96c006b41803c1dea006b3181c84e1c001df1812110f12161402b485ea9001d918199ea0351803ccbcd9803418110e0c0d1644f480011944f480011944f48001190598ba800119302a1801f052180d01f227180ba64f180d3006991801f0069818300c180d05829820180e2cf9ae1e182cf9a2101803c08ca645180e05c5af980719130f0e1002b68a80068a1803c2fbe00689181414121311100d22ba800681182dad800680181cee87d3f00e1903c1dea005fe18130d0f140f2d130e1016459bb0800119459bb0800119069fb5e480011922ba8005f01802b68a8005ef18162dad8005ed1803c2fbe005ec180c1a18111bd7e08005e91826d2be8005e818361718111bd7e08005e5
                else
                  0x2b03d0b6b48001182d1303d0b6b480041803d0b6b480021803d0b6b48003182c2d123303d0b6b48001181211100f75fd84b21b18300d2c302d3030302d2b26eb8c801018130c1433300a323012330a1432320c0d0d0b03d0b6bfc0031803d0b6b48002180bc001182d03d0b6b48001182a32100f0e03170c01a1180012183003f01801f003fa180f2dda800e182dda80241803c685c00186183cc001a51803a2ce01ac182a0002a6183334320d0c0c0189183001bc180f2f0d2d312b2dda800e182f2d2d2f2d2d310b0a007e18007d183403cd1801f004d8180f03c8e7f0a079182eb2c6b0f802a91810322f0d31333134310f0b0d330d0b2d2b3101f203b6180ba604c1180f312d2b2b01f05e180001ed1801f203ad182b0ba604b7180f0a320ba603e0182f30322f0b2b342f0a3133002218333034320f50d215180581aa2318330001d1180001d018320ba8038f180ba603ce180f0d343a180001c91801f203891801fe0388180ba60493180f0001c418332d3314330581a613180d302c180001bb1801f202fb180ba60486180f0001b718312d0581a606180d2b0a1332301030320d01f019180001a8180ba802e8180ba603f3180f0c2dda800c182d322b32322d2b0a2eb2c6b1a84c18112eb2c6b0f801c218102dda8002182eb2c6b1ac01c518112eb2c6b0f801d618103055180f03c685c02c182eb2c6b1e402cf180589c3d9a8a202ce182b2a2b2b2a2a0d122b13333213120589c3d9a8d002bf1833341433120d330589c3d9a6be01da184c8ef7bb85c603c21811019c8ea6f0721832331632141233121433101210330d0c03c685c00c182eb2c6b1d802a2180589c3d9a8d201a6182b2a0c342d2d0c16111203c685c007180e9dd1f215183233322a322d26eb8c8001182d4c8ef7bafcc27e1826eb8c80051826eb8c80021803d0b6b48005182b2d2c2a2c2b03d0b6b48001182d12110589c3d9a4ce01a0181026eb8c8006180589c3d9aacc01fb182d2b03d0b6bfa427182c130589c3d9a8d001f5184c8ef7bb90e801f41826eb8c800a1826eb8c80061826eb8c800b1803d0b6b4800f180d2d2a2c2c340d2c2c11332b34340c2b2b03d0b6bfa413180ba412182b1326eb8c80081803d0b6b48010182b2a332c2d2d312b312a2d2a2d2b2c132b03d0b6b480021803d0b6b48002182d2c11120f03c685c020180062182b2f0589c3d9a6b002c8184c8ef7bb85c602c71831005c1832005a180589c3d9a6b002c2184c8ef7bb85c602c1181133112d1133110f004f182d114ee00f18332f004918322d0046184c8ef7bb85c202ae18110c03c685c008180e9dd1f240182f2f332f2f122d03c685c005180e9dd1f21618332a122d26eb8c8001182d3326eb8c80051826eb8c8003180589eac4b0c0301803d0b6b48004182b2d0589c3d9a4c02c18
              else
                if i < 116 then
                  0x2b2b30330a4c8ef7baf2e007192b342b1214130d0e9dd1e201a4182b31302a0a0a2a300d04019a182a2d2d040196180c0195182d2d3311330b0b0a2b2b0d33111014160380e4f48a05180d2b2a2d0d14131211101312019c8ea6ec01f01832340a2a2a2b342a141032330d0c03c685c00818312a310d31330d0c03c685c01f182b0589c3d9a1f40118311212110d3333312d121232312eb2c6b0b203182d2a112d32320d2a1233333233110c2eb2c6b0b2121803c685c002182c1103c685c003182b331126eb8c80041826eb8c80021803d0b6b48003182b2d2c2b03d0b6b48001182d111226eb8ce0071960071960091903e0071926eb8c80081826eb8c80051826eb8c80071826eb8c80081803d0b6b48009182d2c2d2c122d2c2a2c2d2d2b26eb8c80041826eb8c80051803d0b6b4800a182a122c2d0c2c32162c2d03d0b6b480031803d0b6b48001182a2c2b1216163411100589c3d9a29008180589c485c890411803bafc8048182ca6805d182ca682621803bafc8067184c8efaf5e898691803bafc8469180b4c8efaf5e898351803bafc8034184c8efaf5e898381803bafc80371803bafc804d184c8efaf5e89859184c8efaf5e898521803bafc80511803bafc8056180b340589eaf1a2f02c18279880e02b184c8ef7baec980118322c0589eaf0d4900c182797b2800b1803d3f1b08013182797b28040184c8ef7baec9801180c2d0589c3d9a29005180c333203bafc8012180b0589c3d9a29007180c2d0589c3d9a3800719343203bafc800f180b344c8ef7baec980118344c8ef7baec980118340c4c8ef7baec9802182c144c8ef7baec980418162c32340b0589c3d9a29003183403bff28014180b0589c3d9a29007182d342d2d4c8efaf5e8982d1803bafc842d182b4c8ef7baec9801182d4c8ef7baec9801182c2d4c8ef7baec980118304c8ef7baec9801182d4c8ef7baec9801183403bafc8007184c8efaf5e89813184c8efaf5e8980c1803bafc800b1803bafc8010182b10300b0589c3d9a2900d180589c3d9a29006184c8ef7baec980e1831312d03bafc8012180b3433333303bafc840d180b30140b4c8ef7baec98091831342d342c2c31340b0a0f0e062688d4860a19060717050901172cb1d60218103331100f0e301206123206050f0d31320614320d1001170f260d330d101026306c180f0590a009182dda801518319c1a183310310d0c0c26180f142a3350d40218332d0a0a31331001f666180f2dda8017183b8004180c2d103233103234302d1233323332141312322d101101f40a18121103c685f2071803c685c0061826eb8c800c183204180e9dd1f21d183301172d2b01f41818132b330bac14181103c685c00218131203c685c00218122d02171101f40a1826eb8c80041826eb8c80021803d0b6b48003182b2d2c
                else
                  0xc00c18301a18304318110bd01818304118110c2918302b1811343e18111126b6ae80081826b6ae800c1803ccadf5c0121826c3dc800119342e0c1d183024181103ccadf5f00718330bd0071833312d342f342f2f110d2c26b6ae80041826b6ae80051803ccadf5c005182f2e2f2e2e03ccadf5c001182e324c8ef7bae1a80e183303ccadf5c002182e1403ccadf5c004182e162e3403ccadf5c001183303ccadf5c00118333412112c03ccadf5c0051803ccadf5c0031803ccadf5c0041803ccadf5c004182d2f2c3403ccadf5c001183303ccadf5c001182e33311006050b0a0901f402190e01170d01f40c180d302f064f920319330f110d0503170e382318102d310e0d060e241810050e310e11100d2d2e2d262d12113306110e100e2630120d05112e2d11062e3131320d052e2d2d060d111013100e1310140e131011100d0f0c0b31102526302502c8ba3e183130303332310e4fd8361831300517311206002e1806171205110505312e262533320e3133120d1405061112121110253332102612121011003618103310333100301811313310120f04fac0071812323030301305041c181412061413051406321314131405262e252e122cc0a00418302510131412141314321213110c0b0a268de4a44f182688d4844e1803c8e7f08c01f5180f0590a001dd1831300d139c04b318333332310b0ae1ceec018f182f2d2b2b0b0f102d2b322b3333311014b3d0049d1801b6e6cc049c180027183032002418302b163032320f0d0a31300b08dc901618001518342421184c8ef7baeca401de182f110a003c186007192b340b0589eac4ae886018142a0a2b310223182eb2c6b0b201b8180589c3d9a29001d6180f0d018aadf22b18312d0e9dd1e003f01833302d2b01b6e6cc029918313002e882b00b1830120a2b0045182b2b0b31302b0a2a132b16303312300589c3d9a1fc01183030302b33304c8ef7baebd001183034320d0f03c8e7f08e6b182eb2c6b0b601be180f310b332f2f0b0d03c8e7f08c03bc180f2eb2c6b0c80719161202e8b7ea0b181233330d2a320d322d130d1333040918331213320a1432140f111000039d183232130f111001b6e6cc0396182f300b02e882b0101833120a311130302b2b2a322b4c8ef7baecd4019b182f019007192b0a2a132b312b30100f12340002f618323431324c8ef7baecd4018c182f320b312a2b2a4c8ef7bba3f002e9182a140b2a2b302b2a310589c3d9a1f002df184c8ef7baebc402de184c8ef7baebf402dd180f0d0c0ae1cef2761803c685c00c180d26eb8c8205183303d0b6b4860e180d323203d0b6b48606180d3330323234333234320d0b2dda800d1803c685c05f1801b6e6d201c7183332600719600719228408192b303414112d0e9dd1f002b418001518330013182a2b330d322b
          else
            if i < 121 then
              if i < 119 then
                if i < 118 then
                  0xd9182c1216312c3133313332100f0e2688d48059180605829857182f2d0c110f332d2d0d0c10102f1010302f2d30110d100d0c2d2d2c11100402ce1802e2b080011903d8c0011912321430110f2f2d2c1332310d0c0d0c310d0c0f26c8d2800119310c2d2f2c32113131324ee001192d332d332c2d160ba0028d182d142d31312c2d2d4c8ef9c4c5c006193131310f100e2eb686bca427182eb2c6b08426180589c3d9a08c4518112cf9a010182cf9a0071803c08ca01e184c8ef7bae0b64518314c8ef7bae0b80c184c92c3e8d5f82018312d2eb2c6b0b401f018322e340e14312f2e2d2f3232320c32140e0589ea8fce8e0e182eb2c6b08411180589c3d9a08e11180589c3d9a08c31184c8ef7bae0b638181103c08ca01e182f0e2d0c2c2f0d2c2f12122f322d2c3209ec8001190f2c34342d130f2f13320589c3d9a08c1e184c8ef7bae0b62318310d2d2d0c26b6ae80081826b6ae80041826b6ae80091803ccadf5c010182e2d342c2f2d2d2c2d34160c2c2c2d0e26b6ae80031803ccadf5c008182e2f2c142e03cdd4848001192c2f03ccadf5c001182c03ccadf5c001183303ccadf5c001182f4c8ef7bae0b20118331211100650f0021803c8e7f080028218062eb2c6b086028a18060582980186182f2d2f333203c3cac0011903c499a001193333007b18331233322f122f2d340589c3d9a1fc7118322f2f4c8ef7bae18401fe182611312d3411a401b81832342c3331334c8ef7bae1b401f618060e13060d062d26140d2633332f06262d2c0f0633062f062c26312f263326332d2c32080f181431130613260c2c323312323213113231341414321432330f2d2c140c2c33331134130589c3d9a09402a4184c8ef7bae1b402a3180634262f03b0029e182f2f26341602e2b1c0071903b00297182f06263403b002921812e0029118260d2c130e102cf9a03718320d04f68604182d2d2f102f0d0c102f100c2f2d120d0d0c31121013131333120f1622ba8001195a50182c2f2d2d2c5a4a1803904918312f2f31100d2d0d160d2d312d0c120e3032181103c08ca0081803c08ca0041803c08ca0081826b6ae800918302f183101fc1018302d18110c261811320c181103c08ca0071826b6ae800c1803c1dea001192f332e0c1c1811342f343233311326b6ae80071826b6ae80031826b6ae80071803ccadf5c0081813132f0e2f2e0c1303ccadf5c00318160c3303ccadf5c001182c34323303ccadf5c0031803ccadf5c001182d3211102cf9a006182c0f112c0f100c021811331311131133111003c08ca03118312f2f2c2f33102f3403cf859c8001190f142f132d0c2f340e312f040e182f2f31342f2f332f30302f2f2e2f162d2f2d2e2e142e2f0f3433123046181126b6ae800a1826b6ae80061826b6ae800b1826b6ae800c1803ccadf5
                else
                  0x9bf0019c18292ea8e802f618332f160d290e292914092d1308100c9844180e3012180d0590a202e3180e130f0e1311090810059de002d9183211100f53ae39180e4eec0f181113124eee091804f6b60b181157b06f1805a6e86e18333232112f0e2f122fd3b06518142f323311100d09084f8001db180d2f090909083329292804f7b401d5180d102fae02a91800341802c8c007183411100d2fae02a218002d18320d323411100f0bd63c180f0ba601d3180d2f2d0382fcc4ec0718291208090837c7c0028d1809080908094bfef0081804f7b401c7180d292904f7b401c4182d2d13132d2d28292d333432111053a001f318059bc201f2180f2dda8e091803c685f60c181153b001ed182fae01ec180590a001eb180401ea182ea8e401e91831320001e618140d0d02d001e2180f8001e1180001e0183211100e1111100903c8e7f0800818090931130912090e09080f0f0e091009091309131208120903c8e7f0860218090e0908120909082eaaf00187182f1309292810282f090928281309282f120e2688d480021809133013090e09130e03c8e7f08205180e090f090e0909091309091208160380c3bcb00c1834341332083228130834131414130910120f08800b182833120e102f29302e13130e141334332f0e09300e08120909282f2f1609081233111031121313120f0f331333331213080f11101611102f1312140f140f2f13130f132f1334120e4f800118090e09092688d480041803c8e7f0800718090f0e03c8e7f0800418091014140916162688d5f00c180e14090e094f80021803c8ece6f80f18094f80011829140e0904f6f80118292e144f80031804f6f80418340932091614080d0c0b0a01170217080581ac031831102d16c00119019dc001192cf590591803bff3f058183012102e2e162e332e33320d0f062cf5904918130f0e0d060001b7180e0818361118312cf5900218312d2e2d2d2d360c183103bff3f00218312d019001a71826323426b585a001182d2d3203cca3bae001182d3431300f050bd224182eb2c6bfb401c91832104c8ef7c1cdf801c51832302f06181a182f342611050d2d80011932323333310f313133333002bb80011933333333320f0d0e2cf5904a180e31102f060586f001192cf59239180e050f8005e818332f101612e005e3180f300f0f2f2f2e31062e262e0f263110005218333033260f03cda7de800119142f0e11056002192284041903c2fbe0011931252f1003bff3f632180e0e2625312f2f32323333311032113231301130101205302f062f32053111333330263312342613052d96c0011903cfac9005192631301326120f262f301226b585a00588180005871805341403cca3bbd80118340f0e0d0c50f01b182eb2c6b0b804180f0d31300d0002ea180002e9181001dc180c313c01
              else
                if i < 120 then
                  0xa680071809131312140911161612112688d4860f18090c98051833142f0911122dda800118292913121211080c0b4f940119090e0d2e0d2d2d12090f301213120903bbabcc011912111412111009160f2d0f2d132f0f0910113131300f0e0d330e0d104ee606180e4ee605180e120e1414120e0d0f09029401a2180b0c08113131300f0e0d330e0d1003bafcc001e21805858801dd18120e03c8e8cca801dd1803c6878001d818120e0d0f0b57e801e2180b05b7f001e3180b0b31100d121132112b2b12110e0d320b100f090c50fc56180b0582f8541857e00292180b090c03c0078e18139c078d1800078c1801a580019a180aafc001991803cca9c19026182f03cca9c19025182f15c0c7c001db1801ebe0828001db1830100f0c0e09028401e4180b00018a180c110f2c110f0e092f1410110f0e132f13100c2f0e1314321210110c102c2c110f0e131312111006a2f0e006d31807c006d21805aac006d118300c12101410101334130c11090052180bf406c21857e002ba180b0d08322f0e09332e10090931100e05d048183211292912110f0e3209100c0d0811100f3209090850e428180582d427180d0e03bafc8623180938a00695180389e00694182d2f33112e2f332d100903bafc8615180903bafc861318090e9d8c800685180e0903e0068218323233292f1403c0a7b801182e1403c0a7b802180f0e090d080c0b330f0934110912110d32110f1212131212110c0e08100f0d0c12110d4ee602180d130f0d0c0e3231103331100e3607181136061811320e110e340e11100f0912110e130f0e0d09113030300d291114092e11ddcef401a0182e32121229160e2e2e2e090d0f0c1311100f121110331110110d120d0c03c7a38201fd18111013131313120f090e04b6d801af1823a1a801bb182c290c29310d0c0d0d0c2e2d0c0d2c2e2c2c0e09100004e518121110130c120901f9d404dd181313320c0932112912123211301409333029312911103029312c0c2d2c0932333131332933300c11312d32131111131231342c141413100d0d2c608bd8e2e004a2180d0d0d0d0c33340d0c0d0c0c312d0c320d2c0d103332122c1332090e0f08281210330908120d12101108100d0c0f2688d486091809303211092688d4860918093213301330302c13300c09080e4f8003dd180d312d129d99c4f828180d12080930221801f22a1801f201f6180ba60284180d0ba801f3184f800284180d0904f6d40283180d092d092d122d3309121110083063180d0f0d10090f0d09080c980189180e11100908311209090801f2401801f201cb180ba6029b180d2d0911082e2d2d11090d092e09120853ac01b91853a05a1853a00393180590a20392180e2e2d1231131309121231294ef4038518090d132f2e0e09334f8401a01804f7b402fb180d2d05
                else
                  0xa1812160f121312120f120c12130e13130e121413120e14140e13111001ddbe80081910110f100f0e11100f1410110e16028abfc070181eef9c0518121010121010131312110d03cbcbd447180d03cb889645180d0397ae039c180018181111140d11120f100e0517160d12121c8cc4f003180e0d0d0d13131211100e0d110f131313130f0e028ae1d0711812110d1dd1b441181613110e0d1213132f0e13110d0f0e142fc0d002a4182fc0d002a51803d4bac002a6180d0f0e0002dd18161411100c18d2f7b40f19189ce4800819189ce4800819028abccc8008190ba601fc180f130f0ba81e180c0f0d0c39180c4e18300195180f30191830018b1801f001f7180f01f21818302c1801f2391801f20185180ba601f6180f1313120d01f002b8180f131226eb8d98181803d0b6bb841c180d0c120d0c12130e9e88a401d01812301418301b1801f2261830381801f26b1801f201c9180ba601e4180f0f0d100f0f110d100f12100d0c07170d0d0c3060180f0c1201f001da180f0d10140c120c0d0d0d0c01f246180ba601d3180f0d120c13120c304f180f01e4b3f88008192caac26d18100c1014110d0f130f1216130f101213111016140d0f130f12121211132d13110f0f0d2f0f0d0d0d131216130d0d140d0d14132dc43018130d140f120c04f6f83818103015180f131312130c122d0c113013130d1204f7d84c182caea24b181310131216101313131613130d0c13132caed03a1803bbace839181614120f110f0f12120c112f2f0f0d1313120f1212121311130ba672180f110ba672180f130ba670180f160f310c0d0f131216131313160f111313132caad060182fae5f18131312101cf3bdf3b010191cc6bf808008191cc6bf8080081902f394b380800819140c0d0c13120d0d0d0c1416100d0c140c0d0d140d0d0d0c0d0d1116140c0d0d0c0d10120c0c100c111114340c0d343110340d160c0c0d0c0d0c0d0c1413131013131412160c1116100c1110141611101611111010140f0e0b0a01170ba604190b2ea98004190d0d0d011726eb97e00219130f0e0d1312111201170b09120d100d0c0f2cb2ec0b192f110d13130f0d0c0e0b090009190217031704170b0c0809170a0f170607360a1810331211100e0e33100d0f0c322d1231131332300956c7bac00219120e67c3909cb80319120e0d0f302e2e0d100f090117100d100f079e83b4081903172e0d2d1312110389e00519330d0d13330d1234130d1211090117110d1013302f01171113131201170217083628180c30120582d405180e0f10100f110bd20318341110604b181111333211100f03c8e7f08205180913093333091309080e0d0c03170f04170517080e130e0d1003c8e7f0860418093209143209080f0290021803bafc8020180903bafc820e182688d4861d18092c
            else
              if i < 123 then
                if i < 122 then
                  0xf2f80318320d0e0d2f2e04f68004180d0e14340d03bafcf801182d0d2e31140c0b0a090806052317070403011721e012191fe0840c190c16bca5b2800a190f0c02170e0e120c0f4f9205180e01beaba48012190e100c0c110e1312111013100e0e130e100c0f0d0b14eaa6141911a6ec80121911100e03170e000e180f0f0e110d4fd808181d9ddab00a190417051714111007170f09170c0b0a0a17091e9408181213121211100d0b08a7f5a609180d1311100f0d100f11100f1108aafc9ae845182cbcf030181310100f0d0b0a01f006180b120e0e0d0f1dd4eb8a800919110ba003180e0e13100e100d0f0b0cade009180d0ba213184ee62a180b120b08abb2abb41d180e0f08abb2abb828180e6b979d8b8c27180e0e0b0e0e0b100f0d0f110e0f0e0d12110e110e0d0f6b979dd8880b180e110d4ee604180e120e0f0e0d14110e130e0f11120d1616130e0e2ca6f80218130e0e130e0e130d0b0a0c10121110100d0d110e011710121113100002190117121304fac0021810121312120e122cc0a00218131212131212131121e0081921e0081901eca0081902cbfe121914eaa0151901f201a4180ba601cb180b0c9850180c300c180b02ca880919059db0029e1802d3b8029c181111100f0e0d53ae59180c2ea98005c8180d120d26eb958005c4180c04f6b60f180f57b0018a1805a6e8018918148588018818000187180590a005bc182dda8805bb180c2797bb8005b9180d04f6b00181180d1303d0b6f5d005b4180c2fd3b07c1803d4f4a07b1832122cf6d07818100d1805ab1812121310121111ec87b080081901e7fcdff08008190199d3ebe06c18019a80e4a06b180d0069181603bb889803182ca7f06618160d1426eb8c8005981803bb889801180d0c0f0e0b0389e008192fde01dc1800341818dbb4058e180581d032181111100f0e0b0ba601d2180b04f7b401d9180b13110e1003dce823181dd29404fd1803cafbfc04fc180b0b12110b140b0b0e100f0d0117161303bbbdd001dc180b1037c7c004e9184bfef00b1804f7b401dc180b049edaf004e51803c685c005180d100d10122caf8001d8180b0f0e53a004da18110d04f7b401dd180b53b004d5182fae04d4180590a004d31802d004d2180004d11803c685f618180f03170417120f049edafc04ca180f0f120d0f2797bb8004c418130d0f8004c1181212130d120f04f6d404ba182caf8001de180b0e0c13d880081914c8c60b1901bab5c00c193023180f13131001f61e180f0c03180f0afaec940918101312110f121001f612180f120f0e05180e061812120f0f12131212130f1012110e0f130f0e100d21ea95bee00486181108801418121213121211100c110d0c120d110d0c0f0f0e110c03f2ee9ffa9203dc18120e121312110e0d110d120f0e2d110e120c160c120e
                else
                  0x162dadfa061903c380a808190c1a18111bd7e080011926d2d8c40a19361718111bd7e08001193615181102e2b080011903c3cf840719131312111624d8cfd480011924ff89c48001190e0d0d160d03ceae85c009190d0f0e14141411100c0b0a0901170807061317052e2e112d1eef9802184ee605182d2e1315c087e001182e04f6a00118102e2d2c23e5982b182396b801d71802bbdcf404ba1832312e2c2e2e323111d8e28001cd182c31310e300f0b33102f0d1593e7c0571833122f1593e1f24b1801e8a1a2e253182e302f0d0b0c3311101111100b0f0e2d0380c3dad60392182c132c312e2d0e100f10100f0d100d0f0c320f2d2d2d2c1110088cf003f51812312ca6f202ab1803bb809002db18140d11100e07be9003a8184ee002180d32130d0d0d0c04f6b002d8180d0d04f68002180d320d0d0c0f0b0a1033102f0d33122f2e10322e2f0d0b0a2e2e112b1ea2a802182ca68605182b2e131594b0c001182e03bafca00118102e2b2a04f68006180b162e1333321203bafc8609182b2b2e3131301634302e2b2a0f0d03d8c0231932300d0b03bafc8603180b0d0d0b0a0f0e0e300b0b0a2ca68002180b30130b0b0b0a0d480384180003831804f68005180b2d332d120debf08023191232300d0b2ca682051803bafc860c180b2d120d03bafc8608180b0e320d0e0d0d0d0b0a0f0c0ba020180b04f68401cb182ca6a401ca182d03bafdb402dd180b100c2ca89401c41803bafdb401ce180b100e4ee201bf1804f68601d2180b12111231300f0e0ba019180b0001b4183333323231102d2c31332d2d2c102f2d2c2f322f10110e162d2c2c2d1203bafcb60818112e3203bafcb6051811162d1432322c3311100b0581a837182ca6a00299182b0f0e300f0b0d2d2d0b3c2b182d2b2b0f100e0c04f68471182ca6a470182d03bafdb40283180b1004f6860280180b2f2d2f2b300b2b2b0d110e162b110d2b3233111614342d2d2b11100c0d0d0c104eee091804f6b647180f04f6860190180b33321004f6860194180b30320d0d0c04f6860194180b2ca6a00194180b321131130b0d03bafdb4018f182b2b312b2b2b130f102b322f2f2b2b2b333332111002e2b08023191401ae181401ad184801ac180001ab182f30122d2d03bafdb40182182b122b340f1593e094019f180c0b2f142b342b10110e321111100e32320d0c2f13120e23949266182c13132e0c123604181132112c11102d2f10120e160c0418111111133213111611102d320e2e2d330e2d320c0e32320d332e32300d330e0e320d0c1111332c102d2c2c0f2c2f2d2f12320d32330d0d0c2d2c31100d0f122f12112f13102f2f13121403c0271803c026181414142d130e0ab0f48023197299fc8023192ca6a00218320d04f68011180d140e142ca6a0041803bafcf8051803bf
              else
                if i < 124 then
                  0x120b1112141214100f0e0d301d180c559002f2180e01f209180ba6019c180c53ae78180d121312111001f271180ba601a8180c0c983d180d3012180c006c181312113867181411100f059de002d6181311100f0e53ae34180d57b0591805a6e8581802e5ffcc57183050ac4118100e112fd3b0511803d4f4a050180e0e2e131802c018131314120e2ca89001180e2ca8900218160e160e0d100f0c0ba602af180c2fae02ad18001e1818dbb401a7181311100f0c2fae02a51800161804f6d4019f180c0c130c13100f0e37c7c0029a184bfef0091804f7b40186180c0e130e0e132caf800181180c100f53b0028d182fae028c180590a0028b1837c7c4028a18101104f7b67b180c02d00285180f8002841800028318121311110e0e0e0e0e140c100f0d1211100d100f03cafea8091813100f0e2eaada781803cb889c77180e0d120e0e0d13131203dae8701830131213300f0e2d14121130141810141112100c041810131312131210101310131314120f10100f110e0880081813131312110d0f120d1313120e0e121613100f131313140f0f13141211028ae1d04b18120e0d03dae834182f2f0e0f0e122cfb925d1814120d140f122e100f10140f16140e0e100e120f2f0f0e30de90691830de90691810140d11305e1801f05e181001f05d18102e01f05b181013101413130d130e0e300e1801f21218130e01f24918100d10140d100e302018101301f0471810130e0d1310130d301818103232120e140e0d07d21a18300e0e14141304f6f8251811300a18101334130d0e04f7d81c1814141316140d12111310161210122d102e2d111211111416140d1113132d2e0e0e120d130d0e0d0e0d1211100f0c0b0a090831170701f133190432172ca6b72118091313070d0b0a3617180e2b12110bd6051810132b10070f0e131211110b120e120e11070d0c2c2b0d0d2c0b0f0e070f122f2d302c310f070e0b132b33271401a1dfe1bda2c09901182b070f0e0c0d0d0c1107132d320e0710132d112727072711100c131204f6f802180c12120c1203bb96a001180d0d0c070b0a09080ba10194194ee7019519040193170305023602190905d0131902bb80131903b1de0c190bd2071803d8c80419131312110e0d60011903e0011903bff3f60a180e03cfa4e20319130e102d96c0011903c1dea00119158fa2a00e19120f1012161401e7f89cfc0f190fb2a0321803ccb2ed8031180f0e0d0c1aded001193013180d1af5c0011901f0d890011930011901f001193011180d05829823180e2cf9ae21182cf9a2151803c08ca648180e0f130f0f0e10130f0e1002b68a80011903c2fbe001190e14121311100d22ba8001192dadfa0519130d0d13140e03ccb2ecf42b180f101620ac96c0011920d996c0011902eb96bfa0011922ba80011902b68a800119
                else
                  0x1173001c219037902f0190401c11702ef1702fe170201000301190117130f0e100582d40b180c0d0ba004a5181111100e10100e0d0f0bd2051803d8f0581813120f0e6004951821e004941803bff3f609180f03cfa4e25418140f112d96c0048d180284fa3218158fa2900294181013100f0e0d3004841801f0048318300a180e05829812180f2cf9ae15182cf9a20a1803c08ca62c180f100f11131312110e0586f003f21811100ba616180e101212110f16c003e818019dc003e71813100f11100f10100f10100f1310140f4f800118101616100f0e0d0c0b0a0b1110130b100f0e33130f0c100b130f0f0c100c0f1110101211111011120f0f100c0b0c10110b1112140b11100f13120b13130b1307c811180b101312130b120b11141112110b11140c140b13
  else 0

noncomputable def units (i : Nat) : Nat :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        0x8cf0218509c30ce6216e09c20cdc216b09be0cce216309bc8cb8216009bb8cae215709b78ca4213c09830c96204c09800c842041097f8c762040097e8c58203e097e0c3a203d097d8c1c203c09738c122017096d8c081fe309670bfa1fd009658bdc1fcd09620bc21fc0095d8ba81fb709598b8e1fad09458b801f7909450b661f7808120b5c1ab208108b421aaf080a8b341a8b07ff0b221a6907e98b101a2107d60b0219e707aa0af4190b072b0aea177407268ad8176307200ac6175606b58abc153506b48a9e153306b40a80153206b38a66153106910a58147a06850a4a145206240a3a12b505060a2c0fa205058a060fa104f089fc0f6304ef89e60f6104ee09d00f5e04eb89be0f5904eb09a00f5804e989860f5504e9096c0f5404e8894a0f5304e689340f4604e4891e0f4204e409000f41040488f20c4b040408d00c4a040388b60c490402889c0c47040008820c3a03ff88640c3903ff08460c3803f688380c0e03f608220c0d03f5880c0c0c03f387fe0c0003f307e00bff03f207ca0bfd03ed07b80be103e207a60bc603e187940bc503e107760bc403db87680bb903bd875e0b2603bc874c0b2303bc073e0b2203ba87240b1f03b9870a0b1d03b886f00b1b03b786d60b1903b586bc0b1503b406a20b12038c86980a50037e068a0a31037d86740a30037d06660a2f0368865809cb0338864a092a03370640091a0334863608fc0309062c08870301861e087802fd8610087002e48606083502e405ec083402b405e207c602ab85d807b5029f05ce0799029085c4077b028f85b20779028f059407780282858a075f02820568075e0281854e075d02810534075c027f85220759027d05100754027c84f60753027b04e80750027684da073d025204d006e3025184be06e20250849c06e001b2848e054301a88484052d01a78472052a01a70464052901a6844e052801a6042c052701a48412052401a20400051f01a003ea051b019e03d40517019d83ba0516019c83a00514019b83860512019b036c05110194035e04ff0190035004f7018f833604f6018f031804f50186830a04d9017d82fc04c3017982ee04b7017582e004ab017282d204a1016e02c80497016a82ba0490016a029c048f0168828a048c0168026c048b0166824e04880164023404830162021e047f01608200047c016001e2047b015701cc0469015501b20465015081a4045c0150018a045b014181800414013d017604080126816c03d20126015603d10125814003d00120013603c2011b812c03b501078122038001048114037801010106036c00ff80f8036900f380ee034900f280d8034700f180be034500f100a4034400ef808e034100ef0078034000ed0066033b00ec805c033a00ad005202ac00a7004402a00002003400040000801e0001000000000000
      else
        if i < 2 then
          0x574d151e992c57461517191e571e14b89914550a13ba990a4ee313b518ec4ed413ad98d24eb013ac98ac4eae13aa188a4e9e13a0987c4e54139e98664e40139798584e171382184a4db2137b18404d921376982a4d721369981c4d39135e980e4d0d133018044c44132097f64bea131e17d44be3131297ba4bb2131117a84bad1310179e4ba3130497944b851300977a4b7d12e0976c4ac312da975e4ab012d097504a9812cf17324a9512cd17244a8f12ba17164a3712a2970c49cb129b16fe49b1129016ec4988124a16de481d124696c84802124616ae48011241969847d8123f968e47d11229168447361225967a472b1217166c46f31212965e46e6120d165046d711fd163a469d11e79624464811e0961a462711cf960c45e311bb9602458811b795f0457f11b695de457c11b615d0457b11a495c24517119495b444c5119195a644bc116c15984426116b957e44251149157443461144955e4335113c154c430510b295423fd5109e15303f8d109a15163f850fee95083c810fed14e63c7e0feb94cc3c7b0feb14ae3c7a0fe994943c770fe894723c750f4e946439c50f49945239a30f3c143c39780f3a142a396b0f38940c39610f3793f2395b0f2613d839110f2313b638fb0f20139438f50f1e936a38f20f1e133c38f10f1b131a38dc0f1a130438d80ef092ee38020eef92e037fc0ee892d237d80ee692bc37ca0ed292ae37720e7892a4360b0e781282360a0e73126c36000e60925a358c0e38924c34ca0e2c123e34990e0f123434340e08121a34260e04120434150e0391ee34140dfc11dc33e70dec91ca33bf0dec11b033be0dcd91a6331c0dcc118c33190dc9917a33130dc7916c330f0da0916232410d2e115830a40d22114e30640d20913c30600d1f912a305e0d1d911830550d1c110a30520d1510f8303a0d0890ea2ffc0d0410dc2fef0d0010ce2fd70cf890c02fb40cf610b62faa0cf090a82f960caa109e2e1f0ca7108c2e150c9910822d940c9010742d730c42906a2a980c4110582a840c3b90462a690c01903829680bfd102629480bfc8ff829470bfc0fd229460bec0fc0291b0beb0fa629190be78f9428f50bde0f8628c60bdb8f7828b70bd88f6e28ad0bd08f6028820bc40f52283d0bbc8f4828270ba60f3e27cb0b688f3026f30b4c0f26268c0b4b0f08268a0b4a8ee626890b318ed826230b310eae26220b290ea026120b238e9226060b158e8825da0b148e7225d80b120e6425d30adb0e56252b0ab10e4c24ab0aa78e3e24920aa30e3424840a9d0e2a24740a970e18245c0a838e0a242c0a818df424280a2c0dea22ef0a110ddc22910a0f8dca22890a0e8db022870a0d8d9622850a0c0d80228209f08d72222c09ed0d64221d09eb8d4e221409eb0d24221309e30d1621ee09dc8d0c21d009d80cfe21c709cc
        else
          0x2feba83caf7e2eac282eac732ea8a814ac5f2ea827eeac5e2ea427dcac562e9ca7caac472e7327bcabd42e5ea7aeaba22e5e2788aba12e56276aab8f2e55a748ab8e2e53272eab832e4fa714ab7a2e4f26feab792e4ea6e8ab782e4c26d2ab732e4ba6b0ab722e47a68eab6a2e452670ab652e442646ab632e43a61cab622e3ea5faab582e3e25ccab572e3ca5aaab522e36a58cab432e36257aab422d6a256ca9692d69a546a9682d4ea53ca91d2d4ca526a9192d4c2508a9182d4aa4f2a9152d4924dca9122cee24d2a8342ced24b4a8312ceca4a6a8302cec2488a82f2ceb246aa82d2ce8a44ca8282ce6a432a8232ce62424a8222ce5a3faa8212ce523d4a8202c5023caa69c2c4fa3a8a69b2c4f238aa69a2c4ca378a6952b1aa36aa2a42b19a344a2a22b19231aa2a129e323109da729e2a2e29da62987a2d49c0a283522c6973a2834a29c9739282f228e97132818228096a128162272968a2813a264967b27d0225a95cd27cd224495c727cb222e95c327b7a224954027b5a20e953c2792a204949b2769a1f694142752a1ec93922751a1d29390275121b8938f2726a1ae92f62725a19492f32725218692f22724a16492f126b3a156919e26ad2144918e26a8212e917c269aa11c915d26942112914e2689a108912b267fa0fa910a267c20ec9103267b20d29101267aa0b89100267420aa90d92672209c90c42670a08690c1265a20789067264fa06a90102632a0608fd4260ba0528efc2609203a8eef24aaa02c8a4723a1a022879e23912010877023909fe2876f23861fc8874b23859f92874a23851f5c8749236b9f4a870322281f3c83e722271f2283e422249f1483df22219efe83d922209ed483d7221d9eb283d1221c1e9083ce221b1e6a83cc22169e4883c3220f1e2e83b4220d1e0c83b022081dea83a621f51dcc838021f21dbe836d20d51db480591fee1daa7e1a1feb1d987e141fe59d7a7e091e121d7079511de19d66788c1de01d54787e1dd11d4278581d1f9d3076651d1e9d1676621d1c9d08765e1b5d1cfa72511b469cf072221a4c9ce26e9b19be9cd46d1319bd1cb66d1019b91ca46d0819ab9c966cb619ab1c706cb519a89c526cb019589c446bf219579c2a6bf019139c1c6b3b19131bfa6b3a190f9bec6b31190f1bce6b3017f29bc0687d17f19ba2687b17ee1b90687417ea1b7e686c17e99b60686b17e89b4e686717e79b3c686517e71b22686417e29b10685917e11afa685617cc1aec682817ca9ad26825167d9ac45ebb16789ab65ea1164e1aa85d9516319a9e5d0815f79a905c1e15b51a825a4215b09a6c5a3315ae1a4e5a2e15ac1a305a2a15a91a125a2415a499fc59f7156519f2588c155f19e45869155999c65856155019ac582c154819925814152f998857a2152b196a57851524994c575f1522193a
    else
      if i < 5 then
        if i < 4 then
          0x398b1d4c5475397d1b0d540c395d19b35336394f169d520db945138350da393b0f6f4fa6392d0bb54f33b91f0a994ea5391109294e9fb8f7091e4e9f38cd091d4e9eb897091c4e9e3865091b4e9c383b09174e9b381109144e9ab80309134e99b7d509114e97b7a7090d4e96b779090b4db7376b05e94db5374d05e54db4372305e34bc7b70d00084afd36f6fce34af1b6ccfcc44af0b6aafcc24af03688fcc1490eb672f726490cb644f721490bb636f71f490a3600f71c4909b5caf71b479ab5b8f2da477fb5aaf2a14779b594f28d4777b56ef28847773560f287465bb552efa244eb3544eb8544e6b526eb7b44e5b510eb7944d434faeb4e44ba34e8eb1144b9b4c6eb104397b4b8e7264390349ae70b4387b47ce6f7437a346ae6cb4379b440e6ca43793416e6c94378b3ece6c8437833bee6c743773398e6c54296338ae46142953358e45e4294b34ae45d42943314e45c4292b2e6e4594291b2b8e457428bb292e446428b325ce445428ab226e4444283b200e436427c31dae427427a31b0e4234277b186e41e426d3160e4074260b13ee3ed4250b134e3ca42503122e3c9424f3110e3c7424e30fee3c5423fb0dce3a7423e30cee3a4423830b4e394419cb0a6e22b419ab08ce2254199b076e22341993060e22240eab052df4a40e9b034df4740e8b026df4540e6b014df34408a3006de2c4083aff0de18407c2fdaddff40362fccdd1240332fbadd04402eafa8dcfa402e2f92dcf9402a2f80dcef40002f72dc723ffcaf64dc603ff6af56dc473ff52f4cdc3a3fef2f42dc203fed2f38dc183fe2af2adbe93fdaaf20dbd53fc9af16dbab3fc92f00dbaa3fbc2ef6db863fbbaee4db853f88aed6dafe3f85aec8daf83f83aeb2daf43f82ae9cdaf23f822e82daf13f81ae68daf03f80ae4edaee3f802e34daed3f782e26dadd3f76ae14dada3f742e06dad53f73ade8dad43f732dcedad33f71adb4dad03f712d9adacf3f70ad7cdace3e34ad5ad78e3e322d38d7853d1d2d2ed4e63bc22d24d1173bc12d0ed1143bb1ad00d0e23ad1acf6ceb23ac3ace0ce923ac12cb6ce893949acaccb3d3948ac86cb3b3947ac54cb3939412c36cb2b393fac2ccb26393e2c22cb23393cac18cb2037ff2c0ac80a37f8abf0c7fd37b32bd4c6a536522bbec2593601aba8c12135fd2b8ec11835a4ab78bfcd3425ab62bb3534252b30bb34337b2b26b9733378ab0cb96e33702afab95d33692ae8b94d335f2ad6b936335eaac0b93533242ab2b87133202aa4b85932032a96b4d630c32a88b1bb3097aa7eb14b30942a5cb13f308e2a3ab12e308aaa18b1223085a9fab1133084a9d4b111308429aab1103017a99caff43011a982afe630092968afce3008a936afcd30082904afcc3006a8daafc8300628ccafc73005289eafc53004a868afc42feea856af84
        else
          0x5af7635bc7955a9d635b475b5a9c635ac7215a9b635a46e75a9a6359c6a15a99635746935a886354c6855a796345c67759f362d3c66956c162d0c64b56bb62ce462d56b662bcc61b5615629a460954c26297c5ef54bd625645dd5365625445af5361621945a151fa6217457b51ed6215c56d51ea61b9c55b4f4b61b845394f4861b5451b4f4261b1c5014f3b61af44db4f2461adc4b54f2161aa449b4f1061a9c4854f0f6193c46f4ebb6192c4594eb9618fc44f4eb3618344454e99618244334e97617644254e57610d44174c88610bc3f14c85610a43db4c7d6109c3b14c7c610043a34c4760fd43954c2e60d7c3874b8560d243694b7560ae435b4ab260acc34d4aad605b434349ae60594321499e6057c2ff499b6055c2dd49976051c2bf498f5f21c2b544585efe42a7436e5eed429543235eebc27f431a5ed9426542d55e96c25741715e95c235416f5e91422341665e8f4201415f5e89c1f341385e8841e541325e73c1db40d55e7041c940ce5e6cc1b340c75e69c19d40b75e26c18f3f575e2241853f415e1c417b3f1d5e1a41713f145e1941633f0e5e0741593ed05e0641473ecb5e04c1353ec45e0441273ec35e01c1193ebb5df9410b3ea05df6c0f53e9b5defc0e33e7d5dee40d53e7a5ded40c73e745deac0b93e6f5dea409f3e6e5de9408d3e6b5de8c07f3e6a5de6c0713e635dab40673da75da740513d9f5da6c02b3d9e5d9440213d575d87c0173d1d5d8540053d185d643ffb3ca45d63bfd93ca35d633fb73ca25c303fad37fa5c2d3f9737f45c2a3f8537ee5c25bf7337e55c20bf6137d55c1e3f4b37c75c1dbf3537c65c1c3f1f37be5c1abf1137bb5b173f0333e55b16bedd33e45b133ec333dd5b123ea933da5b11be9b33d95b103e7933d65b0e3e5f33d25b0cbe4533cd5b0bbe3733cb5b0abe2933c95b09be0733c75ae8bdf933385ae03deb33275adfbdd133265ad3bdc3330b5ad23db933065ad13dab33045acfbd9d33015abdbd8f32dd5aa6bd8132ab5a7a3d73320d5a6b3d6131e45a6abd4b31e35a6a3d3531e25a67bd1731dd5a663cf931da5a633cdf31d45a613cc531d05a533cb331915a503ca5318b5a4d3c9331815a43bc8931555a3ebc7b31325a3bbc6d31205a3a3c5f311d5a353c55310c5a32bc4731075a2ebc3930ed5a2c3c2b30e85a2abc1930e55a2a3c0730e45a29bbf130e35a28bbe330e15a1b3bd130be5a173bc330ad5a123bb530a35a0c3ba730915a0b3b95308f5a083b87308959593b792e4459583b5f2e425957bb452e4159573b272e405956bb092e3f5955baef2e3d5954bad52e3b581d3ab5294d56c6baab241f56be3a9123d65680ba8322d955e6ba75204955bf3a6b1fe555be3a491fe255bd3a3b1fe055bcba091fdf55bc39df1fde556c39d51ed8556bb9a31ed75537b9991dc2550a
      else
        if i < 6 then
          0x8024da07ccd38020d9e1ccc6801cd9d7ccbe8017d9b1ccb3801559a3ccae8014d961ccad8014592bccac7e8e5915c5a47e8d58ebc5a27e8a58c5c5967e7258b7c5507cc8d891be2b7cc3d877be1b7bf4586dbb767bbcd853baba7bbad829bab67bb7d803bab07b8157edb9917b7e57c3b98b7b7b5799b9817b7a577fb97e7b775775b9697b715767b94f7aeed751b7c77ae8d737b7bb7ae7d715b7b87ae75707b7b77ae6d6e1b7b67ae5d6bfb7b47ae5569db7b37ae4d677b7b27932d669b1ca789fd65bafdd789ed629afd6789d55efafd3789c55b1afd1789a557fafcd78995545afca7898d537afc978965501afc47740d4ebaa46773fd4d5aa4076ebd4bfa95d76e95499a95876e75477a95476e65451a95276e4d427a94d76e453f5a94c76e0d3d3a93e76dbd3c9a93276da53bfa92f76d9d3ada92e76d5d387a92476d4d379a92276d3d36ba92076d2d33da91e76d2530fa91d76d1d2e1a91c76d0d2b7a91a76cfd28da91876cf525fa91776bc5241a8d676b35233a8c47635d225a747751cd217a30374dfd209a21b74bad1fba14d74b3d1eda13874ab51dfa11e74aad1c9a11d74aa51b7a11c74a851a1a11074a7d183a10f74a75165a10e74a6514ba10c74a5d129a10b74a55107a10a74a4d0e5a10974a350cba10274a2d0a9a10174a1d08ba0ff749f5071a0fa749ed04fa0f9749e502da0f8749dd00ba0f7749d4fe5a0f674794fd7a08a74504fc9a01f744ecfb3a01c743ccfa99ff374384f9b9fea742f4f8d9fd17414cf839f9573b6cf759db07359cf6b9b9c7358cf459b997350cf379b56734b4f099b45734aceef9b44734a4ed59b437349ceb79b42733e4e959b1e7339ce839b1373394e699b127338ce4f9b1172164e41958e7215ce07958d7213cdd5958972114da3957d720ecd8795747178cd799371708c4d6b90c56f6c4d618d9b6eabcd538acb6e1e4d45888d6e014d3387d96dc04d21871d6da3cd0f86c56c2cccfd82706c2b4cd7826d6c2acca9826c6baccc9b803b6ba74c7d80256b9e4c5f80086b9dcc2d80076b9d4bfb80066b9bcbcd7ffa6b7dcbbf7f6f6b7bcb997f6b6b3bcb877e1f6b3b4b6d7e1e6b3a4b577e1c6b11cb497d886b0a4b3b7d516b07cb2d7d4b6b074b1b7d4a6b06caf57d496af4cae77cf26af44acd7cf16af2cab77ce56af14aa17cd96af0ca877cd86aef4a697cd56aeeca477cd46aed4a2d7ccf6aecca1f7cce6aec4a117ccd6aebc9f77ccc6aeac9dd7cc96aea49d37cc86ae8c9b97cc16abc49ab7bf36abbc9917bf26abb49777bf16ab8c9577be66912c94974886715c93f6cb26568493565716510491b638d63e9c90d5e1e63e8c8db5e1b63e848cd5e1a63e648a35e1663e448795e1263e3c8475e1163df48215e0863da47fb5dfc63d947ed5dfa63d847df5df8636ec7c95aff636dc7af
        else
          0x8a6a5e7ff1288a64de79f1108912de63ecf187a5de59e7d587855e2fe76387485e21e6a287475defe6a087465dbde69e8743dd93e6998742dd69e6968741dd5fe694873f5d35e68c873edd27e68b87365d01e67285c5dcf3e12185c45cdde11a85c35ccfe11485c2dca1e11385c25c73e11285bf5c55e10685bddc47e10385bd5c19e10285acdc03e0d585a65bd5e0c685a1dba3e0bd859a5b71e0a3858cdb3fe07d858bdb25e07a858b5b17e07985885b09e0728586dafbe06f85575adddfd285565ac3dfcd8551daa9dfc4854f5a87dfbf854b5a6ddfb285465a53dfa88355da3dd99183545a23d98c81a95a15d31f
  else 0

noncomputable def roots (i : Nat) : Nat :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        if i < 1 then
          0x14121409130c12070a08090708060b150913080c070c0609040c140a0c080c070a030d130a0c080c0a0b030e13131410130b130301150d130a1309130c0d080c07090610140c0e080c0211130810011213071410130710030115090c090a0201150914091308120712070c051515081207120710090c090a0516130913081207120710090c05171409140913081207120710051815071308120712090c090a0519140914071308120712090c051a150813011b140c13071302011412141012090d0709040115091407090202150c130a130204140c0f0a0f022e12060a010112080a0102120a0b0103120a0d060c0204120a0d080c0205120a1001061212141213111210110a0c0501150a12010813060c010113070c010213080c0103130d13090f090d030114121412130b0d080d0a0c0a0b0605150b0c0106130b1412130b1310120c0d070d070a0707150b130d100a100c0d080b0508140b140b130d100a100c0d0509150e120d120c0d030a1312130d120c0d030b1408140e130d1308130c0d050c1510110c10020d1310130c10020e140c13010f14101410120e12030115111310120c120a1210110e0f0c0f0747140f120c0f024813060c010113101207120710030113111411130201151314121310131012040315131412140d14121307130a0d070c0705150b140b13080c070a07080506150713080c07080307140713080c080a070a0408140d130a0d080c080a04091407140a13080c080a0708050a1507140a13080c080a070a050b150a130710080c070c080a050c1407140a13080c070c080a050d15080e080c020e13080f080c020f13091408130d120912080c051015121408131012090d080c06090611150a0c070a0212130a0c0a0b021313080d080b0201130b0d080d0202130d130b0d0203140b130104140d13081302011409140a13081207120a0c090b0619150c0d070d0607031a1313141213101307120c0d070d061b1507130c0d0a0d080a08090709061c1409130c0d0a0d080a0809051d1408130c0d0a0d080a041e1407130c0d0a0d0a0b080b0708061f14101308100c0d0a0d0a0b080b0620140b130c0d0a0d0a0b04211413140a1308130c0d0a0d0522150d0e0c0d022313131412130d1308120c0d0524150c1001251307100101130a100102130b140b130710070a0401150d140d130a0b080b0402150a0c01031310110106130c12012c130712071002011307130712020214131408130201150a120104130b140b130a0d080d0401151113101207120a1107100506141114111310120712071005071512130e13071307120408141314121307130712040915131412131013030a1510120101150c130138140d1208120201140f130f120201821408120612070c0708040114071408120612090c090a0708060215
        else
          if i < 2 then
            0x90a0215101410131112091106110f10080f08090803150f10080f080c0304111113111207110a0b070b05011408110f10080f030612111207110201130e0f0c0e024010080f010110070a070802011007100708020211080d01031008100104110e100c0e024611060c0101111113111210120f121011080f06011411141113111210120f121011080f0702150711070c0204121114111310120d1109100b0d080c0a0b080a090515080e080c020611080f080c0207110f110101120b130b12070a0708040114071207080202130811080c020b120a0c010c110a0b080b020111080d01011108110102120d110b0d0a0b0304120b110a0b0205120f120d110911080f0401130a110107120c0d070d021411081108100710030112111311121011081007080502140913101210110809070805031410121011081007080404130c0d0a0d0219110811080a02011207110a0b080b07080402120714111311120f11090f070c0a0b080b08090903150b110a0b0204120a11010512111311120201140d0f0c0d022011080f0101110608010111101210110201131113111209110809040314081001041108110105120d110c0d0227121112101108100301130f130d0f02011412131012071210110f11080f06031412141213101210110f11080f0604151314121308131112101210110605150c10012d1107100101110a10070a0202110f120b110a100d0f0a0d080b0603130b120b110a100a0d080d0504130b120b110a100d0f0a0d0505130d130b120b110a100a0d0506140a110a1002071211130b120d110a0d080b0501140c110136120f12080f090a060a08090501130e100e0f027e11080f070c07080301110711080f0708030212080f080c0203110811080f0204120c0f01051110110710070c03011210110d100c0d0302120f110108121214121310120a110c100a0c0601151214121310120c100c0d060d0602151114111310120c100c0e050315101310120204140c110a110201140e110e1002018c120c0f080f02011213140b1309130a120a0c070906080607080115080c0102120d120910080d090c04031309130d12080d090c04041407120810071003051309141213081207120910070c0606150b1308120a100a0c060b0507140b140a1308120a0c060b05081513140b13071308120c0d0a0d0a0b07091508120d1006100c0d040a1308120d100a100c0d040b13121412130d13081308120c0d060c150f12080f020e13071407130c120a12091007090608070115121310130c1310120608050214131412131013101206080503150c130a130713080907090504140714071310120a12090c0809060515071412130a12090c08090708060615090e080902071312130a12070c070804011412141213070c0708040215071307080203
          else
            0x7080201100b110f100a0f070f0a0b080907090702120f110f10070f08090709050312070f090e07090304100a0e0101100e100102110f110910080f070f07090507120a0c080a02090f070d070802010f070f07080202100f120e110e10080f070f07080603130a0c0a0b020d0f0d0f0b0d0201100b0f0102100d0f080f0201100f100d0f0b0d0302110a0f0a0c0212100f10070f080e07080401111214121309120e11080905011508110f10070f07080403120c0d01160f070d01010f0a0d01020f0a0b080b02010f0809070902010f090f08090202100f100b0f080f0a0b0404110f110f100b0f0a0b0405120a0f0106100f110f100201120d0f010a100f10070f06070301110e1210110e10030113111411130201150f100a0f0204110f100e0f020511080e06080201110f110f100207121114111310120e100e0f0501150c0e01290f070f0a0e0a0d070d0401100d0f0a0e0a0d0302100c0f012c100e10080e060803011107110e100a0e0a0d070d0502120e110e100203121214121309120a0f080f0a0b090b07011510120d100a0f080f0a0d050213121407130f120a12080f07080603150d130f12080f0a0d080a0504141213081307130f120a0f0a0b080b070514060f060e0258100c0e080e060c03011007100c0e080e070c0402110c0e080e080c0303100d1109100c0e080e080d090c0604120810090f0c0e080e090c050511091108100c0e080e090c050612101210110b100c0e080e0a0c0a0b0707130d110a100c0e080e090d0a0c08090708121113111210110a1009100c0e080e0a0c080909091411131012101107110b100c0e080e0c0d0a0d0a0b0a0a14101210110a100c0e080e0c0d0a0d070b130d0f0c0e080e0c0d040c100d100c0e080e0c0d040d11090f08090201110911080902021207100e0f080e07080410110e10080e02111106080101110f13111210110f110c100c0d060d0701140d110c0d070c07080403120c11070c0708030412071107080205120c110a110201120809010711101210110a0c070c0709050113111311120711070904021410140d1207120c1004011510110a10090c03041210121011090c03051310140c140b140713070a050115090f0107110b110c0f0c0d0a0d0a0b0501120d110c0f0c0d030212111311120201140911010b12080c011311070c01011109100c0d090d03021111131112101103011409110c0d090d0304121113111202011410110d100c0d0306120d110c0d02071211120a1102011311121011020213111311120203140c0f010b110911090f0201120c11010d1211131012101103011408100122110710070c02011108110124120c0f090f06090301120f12090f06090302130c0e0a0e0238100f10080f06080301111014111311120d110f100a10080f070d080907
      else
        if i < 4 then
          0xe100e0f090e0c0d090c06080a02150b0f0b0e0c0d0a0c060a0503100e130f120f110e100b10090f070e0c0d0a0c060b070a08090c04140e140e130f120f110b10090f070e0c0d0a0c060b070a08090c05150c0d0a0d0a0c03060e0c0e0c0d02070f0e100d0f0d0e090c08090501110f120f110201130d100d0f090c0809040311121411131112101210110f10080f070f07080904151113111209110f10080f070f0709070514111311120d110f10080f070f070d07061410130b120b110f1009100a0f080f080a080714111311120b110f100a0f080f0a0b0708140d110f100a0f080f0a0d0509121112101109110f100a100a0f080f070a131113111210110f100a100a0f080f070b14111311120a110f100a0f080f060c14050c050802160d080a01010d0a0d01010e0d0e060d060a03010f0f100c0f0b0f0d0e0c0d0a0b060211080c01050d080d01060e0a0d060d060803010e0a0d060d060903020e060e0a0d060d03030f0f110e100e0f0b0f0a0b050112111311120201140d0e0a0d02060f080a01010f0d0f0d0e02081009100609020111111311120b110a0c060c0a0b0601140a110a0c060c030212090a08090204101113111210110e100c1009100c0e0809080514111210110e110e10091008090606130910090a0207110e130b120b110e0f0a0d0501140910090e0209110f140f1307120711060e080c060c0701150c0e090c0202111214121311120e110c11080c06031509110910020d120c14071307120d100610060c0601151012061006090302130e100c10090e03031206130f120e100c10060f0c0e06041410110c10080c0305120e120e100d100306131214121310120e10080e05071510120e10090e0308130c1310120e100c0e04091410121011020a131114101310120e11090e050b15050d050c023d0e060e060802010f0809070902010f070c01010f090c080902030f090f08090204100f10070f0c0e0a0e0401110d110e100c0e0b0d0a0c0a0b0602120d110e100a0f070f0c0e0c0d0603120f120d110e10070f0c0e0c0d0604130e110e100c0f070f040512080c010a0f0a0c070a02010f0f110f100d0f0b0d0a0c0a0b0602120f110f100b0f0a0c0a0b0503120f110f100a0f0c0d0a0d050412080e010f0f0f110f100b0f0c0e0a0c0a0b0601120f110f100a0f0c0e0c0d0a0d0602120d0f0c0e0c0d0303100f100a0f0201110f110f100202120e0f010610080f0116100d110e100c0e0b0d0a0c0a0b0601120b110e100c0e0a0c0a0b05021207110e100c0e0c0d0a0d0a0b090b0709080312111311120a110e100c0e0c0d0a0d070414060c060a021c0e0e100e0f0b0e0a0b0401110b0e0b0c02020f0b0e0b0d02030f0c0d01010f09100e0f080e08090401110e100e0f020211060e060c02230f080c01010f070f
        else
          if i < 5 then
            0x810071006070802150c0f060f0c0d0303100c100c0f060f030411090f08090210100f10060f020111121412131112101108110f100e100e0f0802151113111210110f100e100e0f0603141114111310120e110f100e100e0f070415101310120e110f100e0f0505140c120f110f100c0e0a0e0506130d1412130612060d04011512141213080d060d0402150f110f100e0f0c0e0409121114111310120f110f100e100e0f070a15101210110d10090f0d0e090e080c071b130d110d10090f0d0e090e080c061c12071307121011081106110810090f090e060e091d14071407131112101106110810090f090e060e091e15111311120c110810090f0c0e090e071f1412141213101210110f11081108100e0f090f090e0a20151013111210110e110810090f090e072114111311120e110810090f090e062214101410120e120301150910090f022411111310120f110e110710060f0608060708011408090102110e120f110f100e10040113131410130e130f120f110e100602150e110c0f0c0e080a0405120c120e110c0e080a040613080c01071110120f110f10060c07090607060113111411130201150f140d130d120c110e0f0a0e06031510120f110c10060f080e060e060b13101310120f11060f080e060e060c140d120c110a0e080e0c0d050d13111411130201151214121310130f120f110e1109110610080e090f15131412130c13111209120e110911080e081015081101111210130f120a1106110f10070906070701141214121311120611070b06070602151112061106080303130b0e0b0c02430f11120e1109110d100d0f090e080c080b08011311130e120e1109110d100d0f080c080b06090902140c0f01031012140f131112101210110f110d10080e060e0c0d0a01150b0f0b0e0248100c10080c0201110d14121311120e12101109110910090d080a0901150c0e0b0c0203100c100b0c020411080d060d0201110c100c0d020611080d010111101108110910090c040112081210110910090c0402130b0d0104110e12101108100e0f0401130d110106120c100c0e020d110a0e0101110f12101108100d0f060d0501130d130f12101108100d0f0502140e110104120d12081006100d0f0a0f050113121412130201150f1411131012061108100d0f0b0d0703150c110c1002151210120810080c0301130d1310120810080d0402141012081208100303130d1201011312130102140b100a1002061208110611020112111208110e0f070f060e0502130f13111208110e0f060e05031410120a10020a1308110611020113111308120612081104021410120b10020d1310121011020e13081101011310131012021014040b040a030903080402830c0508050602010c060c01010d0c0d090c080903010e1114111307120711
          else
            0x110c110c0e040113111311120c110c0e040214061106100207120e100810070e0301120e1008100a0e0302120f130a12070f07080401140e120e10081003041310120c100205130d110c0d0201130d130c0d0202140c120103130712010113070e01011310121011020b1308110101130c1101021313140d1306130c0d0401150c1301021412140d120d10030115101310120211140911081102011407120e110811070e04021407140e110811070e04031512140e1409140e110811050415121412130c13101108110505151114081407140712081105061511140a1408140a1208110507150c1109110208140e140e11091103091511140911020a15131412130a1210110c110a0c060b1512140d1210110c110c0d050c1511140c1407140c11070e050d1511140c14071407120c11050e15121411140c1412130a130c11060f150a0b090a040a030905080308040507750c0a0c0a0b040a030905080308040507760d060801010d080901020d0c0e0b0d0b0c090a04010f0d100d0f020111080b01050d0c0e0c0d060b060804010f1012101107100b0f0c0e0c0d080906090607090213080d01080e0b120d110e100e0f060e0b0d090a06090801130c130c120b110e100e0f090e0b0d0a0d0609070806070b02140f110f100e100e0f090e08090603120d100101120b0d0101120d12010213090f090e0207100f120e110e10060f0609050113050b040a0309030804050501870c090d0a0c080a060904010e090d0a0c080a080904020e0e100e0f0d0e060d0609050111090d0a0c090c080a04040e090e090d0a0c080a04050f0c140c130f120f110e100d0f0d0e080b060b070906070b0115080f0102100f10070f080b060b07090501110b0f060f080b0302100d0f0b0f080b0303100f100b0f080b03041111141113101210110401150b10080b0206110a0d0a0c020e0e080b060b02010e0b0c080b02020e080c01010e0f110f10090f0c0e0709060806070702120f100d0f070f0c0e0809060906070703110f110f10070f0c0e0809060906070704120f110f10060f0c0e080906090605120e13101210110f100e0f090f0c0e080908061411130e120e1109110d100d0f0c0e080c06090907140b0e080b020a0f0c0d070c08090609060705010f0c0f070c0809060906070502100d130c120f110f10070f0a0e080e0c0d0809060906070b03140d140d130c120e110e100c0f0a0f070f0809060906070b04150f120e110e100c0f070f070c0809060906070905130d140d130201150d130f120e110e100c0f070f0c0d0809060906070a07141314121310130f120c120e110e100c0f070f0809060906070c0815060f080906090309100c120f110f100c0e0a0e050113090f0609020b100f110f10080c070c0607050112131410130e130f120f11
    else
      if i < 9 then
        if i < 7 then
          0x130e120e110c110810080f0b0e0c0d060d0a0b0a091411130e120d120e110c110810080f0b0e0c0d0a0b0a0a140e140d130c120c110810080f0b0e060e060d0a0b0a0b150b0f0b0e020c100e12101108100610060e080b0601130f140e13111210120f1210110e110810080b090215050a08090509040804130b080b050a0509040804140c0a0e0a0d070c080b090a060904090608060709150f0e130f120f110d100c0f050e0c0d0701140e140e130f120f110d100c0f0c0d070215060b090a0609040904180c0a120a110e100b0f0d0e0c0e0c0d0b0d070c06070a0113081306080201141012101105100b0f0c0e0c0d0b0d070d070c080a060a05080c0313111411130b1210110d100a100c0f0c0e0b0d070d070c060a0c0415090b090a0409031d0c050c050602010d0a0e070d060a070904010f0b120a110e100e0f060e070d0a0b070908021311141113020115070e070d02040f050c050802060d0b0f0a0e080d090c080c0a0b0601100d130d120e110e100401140a0e080d0a0c090c04030f0c0e080d090c03040f0b140a130d120d110e100e0f0a0b070115050c050a020c0d0b0e0b0d0a0c080c0608060706010f060f0b0e0b0d0a0c080c0608060210080d0a0c080c03030e0f140f130d120e110e10060f0b0e070d060b09011510130d120f110e1006100e0f0b0f0b0e060d09021410140d1310120d120f110e100e0f0b0f0b0e09031513140f1306130d120e110e100e0f0b0f0b0e060d0a04150f140f130d120e110e100b0f0b0e060d080515050d050c02150e0b120a110e100e0f070e0c0d090d080c0a0b060806070b011311141113020115131410130d130e120e110f100c100c0f070f080e060806070c031512130c1207120f110f100e0f080e060e060806070a04141214121307120f110f100e0f080e060e060806070a0515071307120f110f100e0f080e060e06080806140e140d130c1210110f110d110f100c10060f080e070e06080c07150e140d130c1210110f110d110f100c10060f0a0e080e06080c081510120f110f100c10060f080e0a0c060808091310120f110f100c10060f080e0c0d0608080a1310120c1207120f110f100c10060f080e0608090b13121310120c120f110f100c10060f080e0608090c140c1310120f110f100c10060f080e0608080d14101210110f110f10060f080e0608070e130c110101130d130c0e0a0d0301140d130d120c0e0302140d140d130c0e030315101310120f110f10060f080e0608071314111406110201150d0f0d0e0a0c080c080a051510080e080c02160f0b100a0f0c0d090d0a0b0501110e130f120f11060e0401140e140e130f120f11040215080f080e021a100f110e100e0f060907080607060112101310120201140e10060e06080303110610060e020411111210
        else
          if i < 8 then
            0x103120b140d130d120a100610040b050a0701150b140d130d120a100610040b060a0702150f11010a1205120610041004050401130910061004090302120910061007090303120912091006100304130d100910090e040d04051212141213051204050401150d120d100910090e040713121304120201140e110e100234120b140d130d12080f040f0a0b050a0405080115080f040f070d050d04050502120d12080f040f050d0405050313121412130201150d140d130b12090f040f080b090a070515111210110910090f040f0506130912090f040f050604050507130d13070d0201140d140d130202150d1405130912090f040f0c0d0405070a150f12040f020b13050604050201130d140d13080a050a0405050215050d04050203130c0d01011312130a120201141214121302021505100405020713051304050208140f12080f0214130f12090f0409031513121310130d130d12040114131412130d130d120402150b130f12090f040b090a060a0618140b140b130f12090f090a060a0619150f120a100410090f090a051a1310130f120a10090f090a051b140f120910090f031c13111310110201140f120912090f031e1304120101130d12040d0202130d130d12020314131404130201151213010514081304130201140d130413020214131404130203150d130813040d0304140d140d13081303051513140813070d040d04061513140d1302071509130f12090f032b14091204120201140d120412020214121404120203150d140d120912030415121409120205150f130f12023114060d040d090a050904050501140914060d040d05090405050215121304130d12090f060d090a0603140914121304130d12090f060d06041510120d120c1104110d10050514111410120d120c110d100506150206010502040104000300020602ef070405010107070b070a06090608040705020c030a030502010c030c030502020d050601010d091108100d0f0d0e0c0d070c0809070112101310120201140a1409130912081108100d0f0d0e0b0e0c0d070c0a0b0b0315091308120b110a100a0f0c0e0c0d0a0b0809090414050a01060d09140913081208110d100d0f0b0e0a0d070c050c0a0b0b0715050d01080e0c0e0a0c02010f0c0f0c0e0202100207020601050104000300020602fe08030803040201090405010109050901010a090b090a02010c0a0d0a0c02010e0b0e080b02010f07110610060f0809060705011213140e130c13071207110610060f0c0e080909021512140c130f120d120e110e10080f060f0b0e0c0d0a0b06080c04150d140d130c120e110e100c100610080f0b0e0a0b06080b05150e110c110810080f0b0e060e0c0d060d0a0b0906120e120c110810080f0b0e060e0c0d060d0a0b0907131214121302011511
          else
            0x807131213041202011412141213020215070b070a06090608040c0c080c090a05090408040505010d090d080c05090408040505020e09130f120e110e100d0f0a0f0c0e0c0d050d080c090b040804050d0314091409130f120e110e100d0f0a0f0c0e0c0d050d080c040804050d041509140f130f120e110e100d0f0c0e0c0d050d080c090a040804050d051511141013111210120f110e100e0f0c0f0c0e090d060d050d080c0709040804051006150809070802070c080a070802080c080c080902090d0c0e0c0d02010f0a0f050f0a0b040b0709040506011005100a0f0a0b040b070904050602110d0f090f040f0303100f10090f040f030411111311120a110a0b060b0501140f100d0f090f03061112140d130b13041310120a120f110f10090f0a0b0a0715080c080a02120d0510090f0c0e0c0d090b040b060a04050801110f120f110201130a0f0c0e0c0d030310111311120b110f10040f090b07090701140b1209110f10040f050b070906021309110f10040f090b060b0503121214121305120f110f10090b0409040508041513140b13051309120f110f10040904050805150f110f10090b040b0709050612121412130512040504011509120f110f10090b04081312130512040b0405040114060b0102130b10010313121412130410030115080d080c02220e0c0e040c02010f0a120f110f100e0f090e090a050604050801130e0f090e050904050402100d140d130b120b110e100e0f080a050a0405090315070c060c02050e0c0e060c02060f0c0e070c02070f0f100e0f0d0f040e050d04050601110e100e0f0202110c0e0c0d020a0f040d01010f0b110b100e0f090e080a050a04050701120b110e100e0f090b080a050a04050702120b120b110e100e0f080a050a04050703130b110e100e0f0a0b050a04050604120d0f0106100c0f0c0e021110080e040e0405030110101210110d10050d04011305110910090e040e04050503120e10040e0204111113111210110d10070d05080405070114080f050f0405030211121412130d120f11050f0c0d04050703150e10080e0208110e0f090e020910040f01011009100507040503011109100a0b050a04050402110a110910050a04050403120e10090e020e1109100101110d10010111040d0101110f11080f02011210110104120d110811040d0301120d120d1108110302130f13040f02011411120d11020413111311120205140f1109110411080f040b120f120911080f030c13091004100201130d10041002021310130410020314121412130d100910040d0504150d130d100910030514121404120201150e100e0f022111040f0101110a110a10051004050401121114121310120d120c1105110c0d0405080215090f010411090a0101110b120b11060a0301130911
      else
        if i < 10 then
          0x1210110f110e10050f0a0b0814150b0e0b0c0215120b120b0e0216130f130d0f0c0e0c0d0401140e1001021310120e1202031312130e120204140e130105140b130b12021c14040901520a070e080d0a0c0a0b060a06090509070808010f0d100d0f020111070f0d0e0b0d090d0a0c0a0b060a0609070805080a0310101310120c110f100c0f0501141113101210110f110f1005021411141013101210110f110f100603150d0f0d0e090d0a0c0a0b060a0609070710071007080508030111111411130b1210110b1005011512141113111210121011050215060b060a020b0c0913081208110d1009100c0f0d0e0c0e070e0b0d0a0c0a0b06070d0114081208110e100e0f070f0b0e0a0d0a0c050b070905090b02130713081208110e100e0f0b0e0a0d0a0c050b070905090b0314030903080507050602050501930a0408040602010a040a040602020b060b01010c040a040802040b040b040a02050c060c060a050a03010d060c0a0b060a03020d0a0c060c060a03030d0a0d060c060a03040e0f110e100e0f090f0d0e070d0809070808011207131012101108100d0f0d0e080c050c070905090a0214060d060c02070e0e100e0f070f0c0e0a0c070a06011107110e100e0f0c0e0a0c070a06021212130f120d120a110e100e0f070f0c0e080d0a0c07080b03140714121311120d120a110e100e0f0c0e0b0d0a0c070b0b04150f130f120e1207120e110e100d0f0c0e0c0d06070a05140c0f0c0e020610111311120b110e100e0f070f0a0b070a0801140f110e100e0f030212071311120d11070f0a0d0501140d120a1105110a0d0402130e110e100205120f12060f020113121307120201140d140d130713030115121412130a120e0f070f0a0d050d07080804150f12070f020513131412130d130d120712050115121310130d130d12040214131412130d130d1204031510130f120d100e0f050d0509140a130f1210110d100e0f0a0d060a14121410130f120a120d100e0f0a0d070b150d130f120d1007100e0f050c1413140613020115131412130202150d130f1210110d100e0f050f1410130d130f120d100e0f051014131401011510140d130f120d100e0f0512150f130f12021314111410120d120c110d10050115121411140d1410120d120502150206010501040203000300020601c1070405030402010705060101070307010308080b070a06090708060805010c090d090c02010e0f120d110c100e0f0d0f0c0e0b0e040b080a050a04050b0113111411130201150c110e100e0f0b0e0c0d040b080a050a04050903120c110e100e0f0c0f0b0e040b080a050a04050904120d140c13101210110a10050f0b0e0c0d040b090a04050b051510110e1104110e100a100b0f0b0e080a080612111210110e110e100a100b0f0b0e080a
        else
          if i < 11 then
            0xa06090508040804050b0d100d0f0c0e090d0b0c070c0a0b070b090a0901110d100d0f0a0e090d0b0c0a0c070c090b070b0902110b0d090d070c090b070b05030e0d0e01010f0e100e0f020111090e090d070c070b04060f0e110d100d0f0b0e090b0501120a120e110d100d0f0b0e0b0c0a0c07021312141213020115121412130c120e110d100d0f0b0e0b0c0804150e120e110d100d0f0b0c0a0b090a0705130b130e120e110d100d0f0a0b090a07061413140b130a130e120e110d100d0f0a0b080715060804080213090809040802140a0d0f0c0e0b0d0a0d0a0c070c0a0b060b090a050906070b01100e110d100d0f0c0e0a0e0b0d0a0c070c0a0b060b090a050906070d0212111311120b110c100c0f070e0b0d0a0d070d060c0a0b060b090a05090e03140c100a0f070e0b0d0a0d070d0b0c060c060b090a05090b04110b120e110e100d0f0b0f0a0f070e0a0d070d060c060b090a05090d05131214121302011510110d100b100a0f070e0b0d0a0d070d060c060b090a05090c0712060c090b090a060704080d060c090b090a060804090d060d060c090b090a040a0e0f100e0f0c0f0a0e070e0c0d0a0d06070801110e100c0f0a0e070e0c0d0a0d06070702110f110e100e0f0c0f070e0c0d0a0d06070803120a1210110e100d100c0f0a0e070e0c0d060709041311140f130f120e110a110d100c0f0a0e070e0c0d06070b05150e100d100e0f0c0f070e0c0d06070706110f1101011209100101120b130b120a1003021410120e110e100d100c0f070e0c0d0607080a131113091102011411130a110202140e130e120d110c100c0f0b0f070e0a0d0a0b06070a0d140b130e120d110c100c0f0a0e070e0a0d0a0b06070a0e140b140b130e120d110c100c0f0a0e070e0a0d06070a0f150e120d110c100e0f0c0f0a0f070e0a0d06070910130e120e110d110a110c100c0f070e0a0d06070911130e1311120e110d110a110c100c0f070e0a0d06070a12140d120d110c100c0f070e06070613130e130e11020114070e070802150f070f070e0216100a110a100201120b12080b0201130e120c1202011312130e120202140e1410130f13050f0401150f140f130e10030215121412130c13050c040515121412130d130c120c10050d06061512140d1412130c130c12050d060715101207100e0f0b0e0a0b0509131113101210110e0f0c0f0b0e0a0b070a1411141013101207110e0f0b0e0a0b070b151114101310120f110e0f0b0e0a0b070c1510130e1207100b0e0a0b050d14111410130e1207110f100b0e0a0b070e1510120e12101107110b0e0a0b060f1310130e1210110b0e0a0b051014101310120e120f1107110b0e0a0b0711141114101310120e1207110b0e0a0b071215101410130e120f1107110b0e0a0b071315121412130b
          else
            0x201040003010200020401050204010105080b080a070907080607050603060405030509010c090c060902010d0e120f110f100d0f0c0e0b0e0c0d0a0d090c0a0b08090b02130e120e110b100d0f0c0f0b0f0a0e0c0d0a0d090c08090b03130c110b100d0f0c0f0b0f0a0e0a0d090c08090904120c110f100b100c0f0b0f0a0e0a0d090c080909051210120101130f120c110b100c0f0b0f0a0e0a0d090c0809090713121412130201150c120c110b100b0f0a0e0a0d090c0809080913090d090c020a0e0c0e0a0e060e0a0c04010f0b0f0a0b02011012130f120c120e110e100c0f0b0f0a0e0a0c070b0a0314121412130f120e110e100c0f0b0f0a0e0a0c070b0a04150c100b1006100a0f0a0e0b0c0605110d110c0d0201120d130c120b110b100e0f0a0f060f0a0e090e0c0d0a071405070306040503050413080b0e0b0d090c0a0b080a060a08090709070805060a010f0b0f0c0e0c0d080c0a0b080b080a060a0709070805060b02100b0f0c0e0c0d080c0a0b090b080a060a0709070805060b03100b100b0f0c0e0c0d080c0a0b080a060a0709070805060b041110120f110f10090b05090501131114111302011509110809020312111311120201140a0c0a0b060a07090708050606090d0c0e0b0d090c080b080a05010f080f0c0e0b0d090c080b0502100f110f100c0f0b0e0b0d080c05080703120c0f0b0e0b0d080c080a05041008100c0f0b0e0b0d080c050511060b060a07090708040f0c0709070804070306030505230a080a080902010b080b080a02020c0d0f0c0e0b0e0c0d0a0d090c0a0b0809080110050e0101100e100c0f0c0e0b0e0a0d090c0a0b08090803110f120f1102011312141213111206120f110c110b100c0f0b0f050f0a0e0a0d090c080905060f05151214121305120c110b100c0f0b0f050f0a0e0a0d090c08090c0615050f050e090d090c0407100d140d1310120f120e110c1006100e0f0506090115111310120f1210110e1106100e0f0506080214061006070203110709070805070506040603060205030408310a030805070506020503040532090406010109070a060905080408060705020b0f110f100b0f0a0e0a0d0b0c0a0c090c090b0901120b100b0f0a0e0a0d0b0c0a0c090c090b08021106
  else 0

noncomputable def retained (i : Nat) : Nat :=
  if i < 9 then
    if i < 4 then
      if i < 2 then
        if i < 1 then
          0x2082280400000000080020000080000000000000000000000000000400000202120288040000000001101000000000000000000000000000000000000002000008045000000000000002005010800000000000000002002200000282001102000800000000000000000000000c2000048800008800000000040014200000200000000000000000201224a490000100400000000490202200000000000020020000000000000000000000000000000000000000100000000000000000000000000100000000000000000000000000001000000000000000080000000000000000000001081200000000000440000000004002010002014600000000000024000800000000000009600000000000000000000000000008000000000000000000000000000001000000000a210c000000000000040000000000000000000000000000000000000000000000000000000000011020000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000020800000000000000000000000000000000000000020000000000000000000000000000000020000000000000000480020000000000000042000000000000000000000000080000000000000000003008000000000000000000000000010000000000080000100480000000000008000000000008500040800000000000000000000000000000000000400000000000000180400000000000000000010040020818800000000004000000080000000000080000002000500890008008832000012000050008c000014029100008040428400c000822486120b00000000000400000800000000000000000000000000000000000000000000000021080000300000000000000000000000004000040000000000000000000000000000001000000600000000010000000400004000405004140010024000008210001008a2000000000000000000000000000000000010000000100020000006010000080222010880804048100000000200004000004900a34400000045120a0040000421290000000008020504890000000000000800001000500000000000000000800000000000000000000000000000000000000000000000000000000000080000000000000000000000000000010000000000000000000000000000000000400000000400000000000000080000000000000400000100000000000000000000084000000000000000000000000000000000000000000000000200000000000000000001000000000000000000000000000000000000000000000000004208480010000211420000201040010411024402460611021260000002015300223241f090244042820
        else
          0x4041600000000000000000100200001200000000000000020000000400000000040000000000040000000000000000000020000100200c8080018004500120000880000008000000000000000001000000c160040000002080000000000001000000100000000000000001000000080080000018800000088260000020200000000000000000000000000000000000000000000000000000000000000000000000000020000000000800000001c00712090000000007000040000002000000000000000000000000060000000000000030000000000000000000000004208120000000000000000000000000000000000000001080000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000028041039800000000008000000003008a2000020000000000000000000000000000000016282800004008948100001000000010000000001c004070002208000000000010000009100008000000000000000000000200000000000000000000000440000000000100000040c00000008000000000000000000001000000000000000000000000000000000000001000000800000000000000000022000000000000000000000000000000000000000000000000000000000000020000018000000008004004000100000000000000004080020000001000004450000000004000000000000800100000000440001800010002080401200128040000100000008000000200c00000004004000800000000040000008400100004000000000200000000002000080214400110000a001a40000000000000000000100200000000000040820002002440000000000000000000000000000000000000000000000000000000000008000000000100124880000000000000000000000000000000000000100000000090000000008008000202082000008000820020802010000000401110004a020002000e0200820c020000000010100001058600000000000000004000000101120000008000000000000000000000000000000820000008920016200140000001100100000a12c0000000000000000000020000004000000000000080000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000080002000000000000000000000000000000000000000000000000000000040100400000800000000000001000000000000000000080000400000000000000000000000000000000000000000000000000004000011040408c1000000000000000000000000000000000000000000000000001810000040080000000008040800000000000000000000000000000000000000000000000000000100000000010040220000000000000001000
      else
        if i < 3 then
          0x40000000000000000000000004008020000000400000001000000000000000000000000000000000000001040000000000000000000000000000000000100000010080000000042000660000000000000000000000000000000000000000008000000000000000800008000000000000000004000000000002000000040000000000002000000000000000002000000000000010000089020010c00008080020960000000000000000000000000000408000004000000000002000000000000000000000000000000000000020001000000010000000000801800080000000010200000104000000000000080001000400000848000000044a0000000800004001200000000804000000000400000100000000008000000000040010011901800000000000000048000000808d938000100010409000000000000000000000000040000000000000200000000000011040002800000000000009100200a00b000000000000000000c0040302a00000480028000340010a052800088480002000040100000020080000000013000000020000a0000000000000100000000000000a900000000100000000000040000cc000002100000000000000000000000000000000100808180880000000010000000000000000000008000000000000001000000000000000180100000080000800000040010000000000001000008800003200000008049000002000020100933140000000000000000000400000100a440020000000000000400821000012000040000000000000000000000000000000000000000000002000000000000000000000000002000104002140000020400370000000000000000002121446800544009200000001000000000002000001020400100000001000020020404460c1c00000080400805810801000300005000020080085b0000010005080300000b000000008a004000000020000000000000008000000000000000000800000000000000000000000000000000000000000000000000000010000000000000000040800000000000100000000000000000000000000000000010020000000200000884000020000000000000400000089810110200300000000008000000000000000000000104000000000000100000000810406080000000000c80000080000000000000000000000200000000000000000000002000002000082002e00000000000000000000000000000001200000040001000000000000c000000000000200000000000005040000900001022000000000001000000008100406000000000042000080000000000000400002010060500000000000000000000000000000020000000400000000000000004000000002000020000151041010000000000000220080000200
        else
          0x2330000000000000000000000000000000000000000000000000000000000000000000000002000080000081800000000140841000a000811c00009400000000000000000000000000000000000000000000180000000000000000800100000000180010000000000000800002c000000000100000800000406000000000048001500000000100000000000000000040008400000000000000020000000400001000000000000000000401000000000201180380000008000000001002006000014000000080000082800002800068600000000000100000000104004000040080480000001004000004000400150090300123000000000000000000000000120100008000400866004a020110240000000020000000000822000600000000000000000000000000020080000000000000000002000000000000000200000400000040100003000c0000000400000020000000180002000040000000000000000401400000000000000000000000000000000000000000000000000000001240000000000000000200080000000000002002000000000000000000000000000000104003c000094400000000000000040040000000000000000000100000000040000200120000000009002600500000000000000000000000000000000000000000000000000040008480c0000000838420501000052810100030000000000000040421000000000041008004100040000000000000000080000000000000000000000020000000010000000000000000000400000001000020000000090800c10000000000000000008008100000000004000010000000000804004400440000001020014e0000000000000000000000000000000010008808000000000000000001004000028000e040000000000800000020000000001204000000000000000000000800000000000002001800000202000004800000000000010800010000018000000000000000000000004000000001224000014000b0000000000100020001000001010002000000000100001600000000000000000000000000000000000000000000000000800000000000000000000000000200000000000000000000000a008000000000040010000840092000000000000400000400010004000001840100010800011000c000801000400000404100000200810008130000001911000000000000000000000200000060000000020040000028000008000000000000001c0000008004010000010000000000040000000003400400000000000000000000000400000000000000000000000000000000020000000000000000000000000000000100180000000000000001080020000000000000000000000000000000000000000000000000002004200880000000000000000
    else
      if i < 6 then
        if i < 5 then
          0x40002010002020010010008800220010510a00000800000020004500000000100000000000408000108001000010800000000000000000000102092000020008000000000000004000000000000000000406100000000000000200040140000104c00d00a008501020220100482080011498000000000000000e28c8436402020004202290072d008286862231298000000000000000000004000000000000000042004000200008000400c0000000008800002400800080148082000100080c00000000040009008102009001202114000b00000000042000011a000001504220010010000000000000000040000038020020000192080280000014000081001000004480012a62002900400401010a000000000000000020000010400802010088a09400001518910020260c5008410c068040000000260818080af80000200000000000010000000200000000000000000001200020000080100400000000000000000000002000000000000000000000002000000000000000000060000008800010000000000000000000007000000000010000000800004000000000100002000182900220813000021080000000000000204061a9c000000000000000000000000000000000001000400000000802872600008040020000005015a0000020c000010001000010000502018281002000001008a900226080000000000000000001020c188000000000000000000140000024000000000000000000000000000008000000000000000000000000000000000000000000000008020080000000000100000000021000200080000000000002000000000000001000202022211022000b000000020000000000000000810850003008a000000004000000000040000000045400220000001000001100c0000034008000aa0000001120905086b200000000000000008c2011141002900020001000000042080001000000008080000000000000200040000000000c00000080000800080200000000000004085000040000040008080000000000000000000000000000020000000000800000004011008080008000000000000800800040000025001000000000000000000001001000000000040000000000000000000000000000000000000000000000030000000000040000440000000000000100880429200000080000000000000000000000000000000000000000000000000000008011000000000000000000001000000000000000002200080021000000000044200000040000800040000204000000800000080000080000000010080002020000010000080000000000000001000000008000000000842000000000000000000000000000000000c001000000000000200002000000000000008000000000000000000000000104
        else
          0x5000400040010060000045800000010000008080000000080000040002010400041088000003a220018844a828000002011478080060000000000000000000000000080900000000003100000000400000001024000800400000000000000000000000000000000000000000020000000000001840000000000000000000000000000000004000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000020000020008000020000000000200000000000000018000000002000000001020000020000340000000000000000248000000020020000200000000000000000000000000000000000000000000400000000000000002000000000800000000000000000000000000000000000000000002000000028000001020000009000000000800000000000000000000000000000000000000000000000120000080118048000000000000000000000000000000000000000000000000000000000000000000000020000000000000010008442a0600000000001208b00018410081600400000002000000000000008008000000000000000002804000001084010000020000800004041400801000a024002000010201000000010010070000008000000000000000030400400201480804000014000002420001020020019800000001000000000c000000000020100000c00240240002021000c8880012000400038000822000010010061011002410a88000205000000050000200300400a04000000140129a80142562280013180d284021800000002010042000000000000824300230040000000048000000000000207000000209000822124402c0111402432400008186854014a344000000000010000000a100000100000000000000000000101000002081800a000000400808048000000040400000800000000000008020c000000000004008100000002116020000040000200000001008650000000080282c29450c780008041210878000c00000000000000004000000000104608808000000000000240268000000820020000000500000400040000820011000000000000004122000000000002001b0a0000000000022200000414800004000000008004208800108020000010000000200000004000204600000000000001000000000000000808400800000400002000000000000400880280200043000152e80000008408000000001050100000000200000282800a0004a008020106a84000040200100400820430a0000000078a0000000000000000400000000000c3800088010a91000000832008e0018800000000800100101000100000000000000000000000001008220000000000402000800f2280000082cc1100000000000000080000000
      else
        if i < 7 then
          0x100010104080500000000042000081100000020000000000000001101280a8a1a40080000480108080640004001084a259481000080001010180000400000020030000002010948040010200022050402302000000080020005000000010430080000110902100028881a42000000200008000004001000010201100000280000000100000000000010080800000000000000000000000000000000010000000000000000000000000200000000000000000000100000000000000040200000000001c0004000000000028000000000000000000000001000000000000000000000004104000040001011000004000001c0200000010000200000000008102000501142a400008821520904500408106800000000100200000101000800122000200801105028690012a80001000408020002200a00010003040010010145048000004204c00000254064c044a00004402000020000100401100410b400200000008000020004000400200240a2002244081000002800000084200840c00041422084541004f008000010800221032090200043c78000210000000c000080000110000000006082000c3081d20b001091d1450f9292c7e000400200000002201002000000003900020001800040040204200050240310802800010020000000808020021012000820022000000004100011004000020802000000000000000a03000400600000800000089400006000000080100030000c0040000844800180000020044000000010006112010908000b2102500000fc0020000000000440010000000000250a8500000000000040000c100980000002000184080002000000000000500800a010111000000040008c000c50b000010010001000c0108040284004000000100000000000080004000010400000002000220080000000008908002a800000000040080000000000040080000000008082108010800005000000080010000100000000000020000000000000000000000a0424000018000000000000000000000000000000080008010000491090000000000000000400000000000500000000000000000000000000000002000000000000020000080002000020000000000000000800040000015000801200000000000000110040005028020122104110503290000000000000020840000004050800000000000000000000800040404104200000000000000000000000000002808000000000000020000004802c00000000000000200000110000000000000002000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000808100c0a00000000000000000000000000002000000000000400000000000000000000a0000008100000008011400000
        else
          if i < 8 then
            0x80102481cc720008000414000002000024000000000000000004080a408004880080800000400202854c81004908001828d800000004120b0d0b2805a045a100020d60800444120c268400800000100012042021301814384a0ac340202020800090200000018000000000201000800000000e4000000080000100100108000a04803108015000000800000000000002100000001004001010008200b099000004000000004000900820000100000000001841500001400404000015200110020440920aa6816484021000943c000000a010a16a008008000040048748040000000a10000d00000000c00000036000800020812000000080802800000000080e12000080200001080100442a0400080000000800100200002002000400002000000010000094090001002210043000000000000040000a40000010b1000008000a4382c00000000004000001040000000000004006000000000000808042400000040080010800000200304800800000000002001000000000000000000001c0001000000404000000008040101080631000000000008000000c4a008121000000004508200044400000100248004100000f000000440000000820000000000002000000001500000100040200000059d0400108300da1000000008810000000040080000100000000002010001000010000000001602008004000000000200000000c0240000e0000000000c001008020800430942804000040000800091800000100200021d82002230016d840780002800008100010000600000000080000000000200000000000000001210008800000000000100000000000000000000000002000000201800100000000240081173000320810800000000000000141140200055200008090420010200fa28200040000000000000000000000000000302020000000080000081000220000000020600000000008980000000000920220020000043c30800080ec05130400c54a8000000000000000000422000000000008000000000000801000040000000000000002000000000000000820000306080b489540a90004a40e85c0282ea14a12c0c0001240008149440530001000a341431800001020080020005000000008000000c0041218004210000280000402128000440545420101015a4800449a114820004a0112a0a4000a4021c811200080000400124040008590484800149010000a804a440012884012600800001020000a0802205a0000200010004022a40000209841200000000206000000201000090000000000140002000250800004000000000000000000000000000000000000000004100800000000240000040000000000000000000000000020640000000000000000000020000008030000020002100000842880000000000006004002
          else
            0x81001000042108001884001080000000000000800000080008080000240004010014200003800200008010060008000000510100002400200025000000a88100007b2014000001000a000000400000010800000100080000000880400800000000e400022800000000001000000000080102030008a00801000400400100101880000000400020006000000000000000800200040000000000070060210008000000008040a40000a10070643800000100000000010002008000104000400400085630020000000404000000200000800000440008000020000a8000000014001010140c00000020000000080000030090000010c50040000000c000000401490004288830820010000000000001024041000040208000000002100840350104000000804c700000000000000040000000000000000001080020020081002202428000000000000600000000000000000000000000c000000008000002000000000045a02000cc40900c000060002000001000000000000000000000000000000c00000082000004002001808000000080000000400102000b0100010242000400200400220c00294004000000400202000800020004200004300014046002a41c701000000024115400000000030000000000000000802000000400b020000080000c000000000000000080040600049230000886480882aa24000000000000000000000080000000000602000400000002025407904a8acd024080021000040020092c021ea05a485643d460000200000000202000000000000000000000060200000110800000000000000000301080202409800000100140000004000000000c021450804002018000008002000428044400400444728016a028260402000408101a884ac2a540e3aeb67f00200000000010408200
  else 0

noncomputable def current : Bytes := ⟨instructions, units, roots, retained⟩



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Covered (test current) 0 60 :=
  scan_sound _ 0 60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Covered (test current) 60 100 :=
  scan_sound _ 60 40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Covered (test current) 100 131 :=
  scan_sound _ 100 31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Covered (test current) 131 141 :=
  scan_sound _ 131 10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Covered (test current) 141 150 :=
  scan_sound _ 141 9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Covered (test current) 150 202 :=
  scan_sound _ 150 52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p6 : Covered (test current) 202 236 :=
  scan_sound _ 202 34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p7 : Covered (test current) 236 272 :=
  scan_sound _ 236 36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p8 : Covered (test current) 272 286 :=
  scan_sound _ 272 14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p9 : Covered (test current) 286 329 :=
  scan_sound _ 286 43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p10 : Covered (test current) 329 350 :=
  scan_sound _ 329 21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p11 : Covered (test current) 350 361 :=
  scan_sound _ 350 11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p12 : Covered (test current) 361 384 :=
  scan_sound _ 361 23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p13 : Covered (test current) 384 387 :=
  scan_sound _ 384 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p14 : Covered (test current) 387 390 :=
  scan_sound _ 387 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p15 : Covered (test current) 390 394 :=
  scan_sound _ 390 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p16 : Covered (test current) 394 397 :=
  scan_sound _ 394 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p17 : Covered (test current) 397 403 :=
  scan_sound _ 397 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p18 : Covered (test current) 403 419 :=
  scan_sound _ 403 16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p19 : Covered (test current) 419 420 :=
  scan_sound _ 419 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p20 : Covered (test current) 420 438 :=
  scan_sound _ 420 18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p21 : Covered (test current) 438 458 :=
  scan_sound _ 438 20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p22 : Covered (test current) 458 461 :=
  scan_sound _ 458 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p23 : Covered (test current) 461 464 :=
  scan_sound _ 461 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p24 : Covered (test current) 464 478 :=
  scan_sound _ 464 14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p25 : Covered (test current) 478 510 :=
  scan_sound _ 478 32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p26 : Covered (test current) 510 529 :=
  scan_sound _ 510 19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p27 : Covered (test current) 529 530 :=
  scan_sound _ 529 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p28 : Covered (test current) 530 540 :=
  scan_sound _ 530 10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p29 : Covered (test current) 540 543 :=
  scan_sound _ 540 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p30 : Covered (test current) 543 547 :=
  scan_sound _ 543 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p31 : Covered (test current) 547 554 :=
  scan_sound _ 547 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p32 : Covered (test current) 554 557 :=
  scan_sound _ 554 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p33 : Covered (test current) 557 560 :=
  scan_sound _ 557 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p34 : Covered (test current) 560 561 :=
  scan_sound _ 560 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p35 : Covered (test current) 561 563 :=
  scan_sound _ 561 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p36 : Covered (test current) 563 596 :=
  scan_sound _ 563 33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p37 : Covered (test current) 596 614 :=
  scan_sound _ 596 18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p38 : Covered (test current) 614 638 :=
  scan_sound _ 614 24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p39 : Covered (test current) 638 644 :=
  scan_sound _ 638 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p40 : Covered (test current) 644 645 :=
  scan_sound _ 644 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p41 : Covered (test current) 645 650 :=
  scan_sound _ 645 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p42 : Covered (test current) 650 655 :=
  scan_sound _ 650 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p43 : Covered (test current) 655 659 :=
  scan_sound _ 655 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p44 : Covered (test current) 659 660 :=
  scan_sound _ 659 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p45 : Covered (test current) 660 663 :=
  scan_sound _ 660 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p46 : Covered (test current) 663 676 :=
  scan_sound _ 663 13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p47 : Covered (test current) 676 677 :=
  scan_sound _ 676 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p48 : Covered (test current) 677 678 :=
  scan_sound _ 677 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p49 : Covered (test current) 678 680 :=
  scan_sound _ 678 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p50 : Covered (test current) 680 691 :=
  scan_sound _ 680 11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p51 : Covered (test current) 691 694 :=
  scan_sound _ 691 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p52 : Covered (test current) 694 695 :=
  scan_sound _ 694 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p53 : Covered (test current) 695 719 :=
  scan_sound _ 695 24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p54 : Covered (test current) 719 760 :=
  scan_sound _ 719 41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p55 : Covered (test current) 760 789 :=
  scan_sound _ 760 29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p56 : Covered (test current) 789 804 :=
  scan_sound _ 789 15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p57 : Covered (test current) 804 819 :=
  scan_sound _ 804 15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p58 : Covered (test current) 819 844 :=
  scan_sound _ 819 25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p59 : Covered (test current) 844 864 :=
  scan_sound _ 844 20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p60 : Covered (test current) 864 866 :=
  scan_sound _ 864 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p61 : Covered (test current) 866 867 :=
  scan_sound _ 866 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p62 : Covered (test current) 867 868 :=
  scan_sound _ 867 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p63 : Covered (test current) 868 891 :=
  scan_sound _ 868 23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p64 : Covered (test current) 891 905 :=
  scan_sound _ 891 14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p65 : Covered (test current) 905 909 :=
  scan_sound _ 905 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p66 : Covered (test current) 909 911 :=
  scan_sound _ 909 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p67 : Covered (test current) 911 913 :=
  scan_sound _ 911 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p68 : Covered (test current) 913 929 :=
  scan_sound _ 913 16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p69 : Covered (test current) 929 959 :=
  scan_sound _ 929 30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p70 : Covered (test current) 959 983 :=
  scan_sound _ 959 24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p71 : Covered (test current) 983 992 :=
  scan_sound _ 983 9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p72 : Covered (test current) 992 1000 :=
  scan_sound _ 992 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p73 : Covered (test current) 1000 1012 :=
  scan_sound _ 1000 12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p74 : Covered (test current) 1012 1016 :=
  scan_sound _ 1012 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p75 : Covered (test current) 1016 1023 :=
  scan_sound _ 1016 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p76 : Covered (test current) 1023 1024 :=
  scan_sound _ 1023 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p77 : Covered (test current) 1024 1026 :=
  scan_sound _ 1024 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p78 : Covered (test current) 1026 1032 :=
  scan_sound _ 1026 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p79 : Covered (test current) 1032 1058 :=
  scan_sound _ 1032 26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p80 : Covered (test current) 1058 1061 :=
  scan_sound _ 1058 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p81 : Covered (test current) 1061 1063 :=
  scan_sound _ 1061 2 (by decide +kernel)

theorem all_checked : Covered (test current) 0 1063 :=
  (join (join (join (join (join (join p0 p1) (join p2 (join p3 p4))) (join (join p5 p6) (join p7 (join p8 p9)))) (join (join (join p10 p11) (join p12 (join p13 p14))) (join (join p15 p16) (join p17 (join p18 p19))))) (join (join (join (join p20 p21) (join p22 (join p23 p24))) (join (join p25 p26) (join p27 (join p28 p29)))) (join (join (join p30 p31) (join p32 (join p33 p34))) (join (join p35 (join p36 p37)) (join p38 (join p39 p40)))))) (join (join (join (join (join p41 p42) (join p43 (join p44 p45))) (join (join p46 p47) (join p48 (join p49 p50)))) (join (join (join p51 p52) (join p53 (join p54 p55))) (join (join p56 p57) (join p58 (join p59 p60))))) (join (join (join (join p61 p62) (join p63 (join p64 p65))) (join (join p66 p67) (join p68 (join p69 p70)))) (join (join (join p71 p72) (join p73 (join p74 p75))) (join (join p76 (join p77 p78)) (join p79 (join p80 p81)))))))

end W402.BlockNumbers


namespace W402.ConcreteMemo
open SimpleGraph W402.GrowthProgram

private theorem last_block_root : W402.BlockData.root W402.BlockNumbers.current 1062 = initialBoard := by
  rfl

theorem bounded_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b initialBoard) := by
  have closed := W402.BlockData.bounded_root world apart W402.BlockNumbers.current 1063
    W402.BlockNumbers.all_checked ⟨1062, by decide⟩
  simpa only [last_block_root] using closed

end W402.ConcreteMemo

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

namespace W402.ConcreteMemo

open SimpleGraph W402.GrowthProgram

theorem initial_realizable {V : Type*} (edge : V → V → Prop) {a b : V}
    (distinct : a ≠ b) : Nonempty (Placement edge a b initialBoard) := by
  let name (index : Nat) := if index = 0 then a else b
  refine ⟨⟨name, ?_, rfl, rfl, by decide, by decide, ?_⟩⟩
  · intro i j hi hj same
    change i < 2 at hi
    change j < 2 at hj
    by_cases first : i = 0
    · by_cases second : j = 0
      · omega
      · exact (distinct (by simpa only [name, if_pos first, if_neg second] using same)).elim
    · by_cases second : j = 0
      · exact (distinct (by simpa only [name, if_pos second, if_neg first] using same.symm)).elim
      · omega
  · intro i j _ _ present
    simp [initialBoard, adjacent] at present

theorem bounded_two_defects :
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
  have world : World K a b true := {
    cap := capH
    floor := floorK
    ordinary := ordinaryK
    atA := (SimpleGraph.degree_le_of_le (v := a) sub).trans atA.le
    atB := (SimpleGraph.degree_le_of_le (v := b) sub).trans atB.le
    near := by
      intro vertex incident
      have original : H.Adj a vertex ∨ H.Adj b vertex :=
        incident.imp (fun edge => sub edge) (fun edge => sub edge)
      exact (SimpleGraph.degree_le_of_le (v := vertex) sub).trans (nearH vertex original).le
    independent := by
      intro _ first second highFirst highSecond edge
      exact independent first second edge
        (by simpa only [count_degree] using highFirst)
        (by simpa only [count_degree] using highSecond)
    free := by
      intro exponent lower contained
      exact absent ⟨exponent, lower, contained.trans (IsContained.of_le sub)⟩
  }
  exact bounded_unrealizable world (fun edge => apart (sub edge)) (initial_realizable K.Adj distinct)

end W402.ConcreteMemo

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := W402.ConcreteMemo.bounded_two_defects

