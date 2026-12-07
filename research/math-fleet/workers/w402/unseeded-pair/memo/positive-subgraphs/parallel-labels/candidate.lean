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


/-! Count all named graph neighborhoods in parallel. Each row uses one base-2²² digit. -/
namespace W402.ParallelDegrees

def slot (value index : Nat) : Nat := (value >>> (22*index)) % 2^22

private theorem slot_zero (x : Nat) : slot x 0 = x % 4194304 := by rfl

private theorem slot_succ (x i : Nat) : slot x (i+1) = slot (x/4194304) i := by
  simp only [slot, Nat.mul_succ, Nat.add_comm (22*i) 22, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 22]

private theorem slot_add (x y i : Nat)
    (small : ∀ j, j ≤ i → slot x j + slot y j < 4194304) :
    slot (x+y) i = slot x i + slot y i := by
  induction i generalizing x y with
  | zero =>
    have head := small 0 (by omega)
    simp only [slot_zero] at head ⊢
    omega
  | succ i ih =>
    have head := small 0 (by omega)
    simp only [slot_zero] at head
    have advance : (x+y)/4194304 = x/4194304 + y/4194304 := by omega
    rw [slot_succ (x+y), slot_succ x, slot_succ y, advance]
    apply ih
    intro j hj
    rw [← slot_succ, ← slot_succ]
    exact small (j+1) (by omega)

def units : Nat := 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001

private theorem units_checked : ∀ i : Fin 21, slot units i.val = 1 := by
  decide +kernel

def column (bits index : Nat) : Nat := (bits >>> index) &&& units

private theorem column_slot (bits index row : Nat) (bound : row < 21) :
    slot (column bits index) row = if bits.testBit (22*row+index) then 1 else 0 := by
  have marker := units_checked ⟨row, bound⟩
  change (units >>> (22*row)) % 2^22 = 1 at marker
  unfold slot column
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, marker, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^22), ← Nat.shiftRight_add, Nat.add_comm index (22*row)]
  let value := bits >>> (22*row+index)
  have atZero : value.testBit 0 = bits.testBit (22*row+index) := by
    rw [Nat.testBit_shiftRight, Nat.add_zero]
  cases h : bits.testBit (22*row+index) with
  | false =>
    exact Nat.mod_two_eq_zero_iff_testBit_zero.mpr (atZero.trans h)
  | true =>
    exact Nat.mod_two_eq_one_iff_testBit_zero.mpr (atZero.trans h)

def count (bits start : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => count bits start k + if bits.testBit (start+k) then 1 else 0

private theorem count_le (bits start width : Nat) : count bits start width ≤ width := by
  induction width with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change count bits start k + (if bits.testBit (start+k) then 1 else 0) ≤ k+1
    split <;> omega

def counts (bits : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => counts bits k + column bits k

theorem counts_slot (bits width : Nat) (narrow : width ≤ 21) (row : Nat) (inside : row < 21) :
    slot (counts bits width) row = count bits (22*row) width := by
  induction width generalizing row with
  | zero => simp [counts,slot,count]
  | succ k ih =>
    have prior : k ≤ 21 := by omega
    have safe (j : Nat) (le : j ≤ row) : slot (counts bits k) j + slot (column bits k) j < 4194304 := by
      have bounded : j < 21 := by omega
      rw [ih prior j bounded, column_slot bits k j bounded]
      have low := count_le bits (22*j) k
      split <;> omega
    change slot (counts bits k + column bits k) row =
      count bits (22*row) k + (if bits.testBit (22*row+k) then 1 else 0)
    rw [slot_add _ _ _ safe, ih prior row inside, column_slot bits k row inside]

end W402.ParallelDegrees

namespace W402.GrowthProgram.FastDegrees
open W402.EndpointMasks

def flagsMask (width : Nat) (test : Nat → Bool) : Nat :=
  unionMasks (((List.range width).filter test).map fun index => 2^index)

theorem flagsMask_member (width : Nat) (test : Nat → Bool) (index : Nat) :
    (flagsMask width test).testBit index = true ↔ index < width ∧ test index = true := by
  rw [flagsMask, member_unionMasks]
  constructor
  · rintro ⟨mask, member, hit⟩
    obtain ⟨i, chosen, rfl⟩ := List.mem_map.mp member
    rw [Nat.testBit_two_pow] at hit
    have equal := of_decide_eq_true hit
    subst index
    obtain ⟨bound, property⟩ := List.mem_filter.mp chosen
    exact ⟨List.mem_range.mp bound, property⟩
  · intro selected
    refine ⟨2^index, List.mem_map.mpr ⟨index, ?_, rfl⟩, Nat.testBit_two_pow_self⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr selected.1, selected.2⟩

private theorem same_bool (a b : Bool) (equiv : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem intersects_flags (row width : Nat) (test : Nat → Bool) :
    decide (row &&& flagsMask width test ≠ 0) =
      (List.range width).any (fun i => row.testBit i && test i) := by
  apply same_bool
  rw [decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro nonzero
    let i := (row &&& flagsMask width test).log2
    have present : (row &&& flagsMask width test).testBit i = true := Nat.testBit_log2 nonzero
    rw [Nat.testBit_and] at present
    obtain ⟨edge, chosen⟩ := Bool.and_eq_true_iff.mp present
    obtain ⟨bounded, enabled⟩ := (flagsMask_member width test i).mp chosen
    exact ⟨i, List.mem_range.mpr bounded, Bool.and_eq_true_iff.mpr ⟨edge, enabled⟩⟩
  · rintro ⟨i, inside, both⟩ zero
    obtain ⟨edge, enabled⟩ := Bool.and_eq_true_iff.mp both
    have chosen := (flagsMask_member width test i).mpr ⟨List.mem_range.mp inside, enabled⟩
    have positive : (row &&& flagsMask width test).testBit i = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨edge, chosen⟩
    simpa [zero] using positive

/-- The same high-vertex mask may serve every candidate in the current board. -/

end W402.GrowthProgram.FastDegrees

namespace W402.GrowthProgram.ParallelLabels
open W402.EndpointCapacity W402.EndpointMasks NeighborBundles

private theorem count_flags (bits offset width : Nat) :
    W402.ParallelDegrees.count bits offset width =
      flagCount (fun i => bits.testBit (offset+i)) width := by
  induction width with
  | zero => rfl
  | succ n ih => simp only [W402.ParallelDegrees.count, flagCount, ih]

def degree (board : Board) (packed v : Nat) : Nat :=
  if board.size ≤ 21 ∧ v < 21 then W402.ParallelDegrees.slot packed v
  else visibleDegree board.size (matrixRow board) v

theorem degree_eq (board : Board) (v : Nat) :
    degree board (W402.ParallelDegrees.counts board.bits board.size) v =
      visibleDegree board.size (matrixRow board) v := by
  unfold degree
  split
  next bounded =>
    rw [W402.ParallelDegrees.counts_slot _ _ bounded.1 _ bounded.2]
    simpa only [visibleDegree, matrixRow, Nat.testBit_shiftRight] using
      count_flags board.bits (22*v) board.size
  next => rfl

def labels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  let packed := W402.ParallelDegrees.counts board.bits board.size
  let degrees := degree board packed
  let high := FastDegrees.flagsMask board.size (fun v =>
    decide (v < 2) || (minimal && decide (4 ≤ degrees v)))
  (List.range board.size).filter fun v =>
    decide (2 ≤ v ∧ v ≠ pivot) && !adjacent board pivot v &&
      !((decide (v < 2) && decide (2 ≤ degrees v)) ||
        (decide (3 ≤ degrees v) && decide ((matrixRow board v) &&& high ≠ 0)))

theorem labels_eq (minimal : Bool) (board : Board) (pivot : Nat) :
    labels minimal board pivot = initialLabels minimal board pivot := by
  simp only [labels, initialLabels, degree_eq, FastDegrees.intersects_flags, saturatedAt, highOrMarked]

def pruned (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool) : List Nat :=
  let candidates := labels minimal board pivot
  let remaining := pruneRowCycles long (namedRowBits board) pivot
    (unionMasks (candidates.map fun target => 2^target))
  candidates.filter fun target => remaining.testBit target

theorem pruned_eq (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool) :
    pruned minimal board pivot long = prunedLabels minimal board pivot long := by
  simp only [pruned, prunedLabels, initialMask, labels_eq]

def children (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool) : List Board :=
  let classes := W402.RowClasses.groups board (pruned minimal board pivot long)
  let choices := bundles classes (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => guardNamed long board pivot [] pair.1).map fun pair =>
    addFresh (addNamed board pivot pair.1) pivot pair.2

theorem children_eq (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool) :
    children minimal board pivot long = guardedChildren minimal board pivot long := by
  simp only [children, guardedChildren, pruned_eq]

end W402.GrowthProgram.ParallelLabels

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
      some (.split (ParallelLabels.children true board pivot long))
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
    simp only [action, ParallelLabels.children_eq] at checked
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
  tags : Nat → Nat
  entries : Nat → Nat
  first : Nat → Nat
  middle : Nat → Nat
  last : Nat → Nat

def field (words : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => field words start n + (byte words (start+n) <<< (8*n))

def headerAt (data : Bytes) (unit : Nat) := field data.header (6*unit) 6
def start (data : Bytes) (unit : Nat) := (headerAt data unit) &&& 131071
def shape (data : Bytes) (unit : Nat) := ((headerAt data unit) >>> 17) &&& 16383
def cursor (data : Bytes) (unit : Nat) := (headerAt data unit) >>> 31
def nodes (data : Bytes) (unit : Nat) := cursor data (unit+1) - cursor data unit
def length (data : Bytes) (unit : Nat) := start data (unit+1) - start data unit

def pairBits (old a b : Nat) : Nat :=
  (addEdge ⟨0, old⟩ (a % 22) (b % 22)).bits

def SymmetricBits (bits : Nat) : Prop := Symmetric ⟨0, bits⟩

theorem pair_symmetric {old : Nat} (symmetric : SymmetricBits old) (a b : Nat) :
    SymmetricBits (pairBits old a b) :=
  addEdge_symmetric (board := ⟨0, old⟩) (x := a % 22) (y := b % 22) symmetric
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

def addWords (words : Nat → Nat) (base : Nat) : Nat → Nat → Nat
  | 0, bits => bits
  | n+1, bits => addWords words base n
      (pairBits bits (byte words (base+2*n)) (byte words (base+2*n+1)))

theorem words_symmetric (words : Nat → Nat) (base n bits : Nat)
    (valid : SymmetricBits bits) : SymmetricBits (addWords words base n bits) := by
  induction n generalizing bits with
  | zero => exact valid
  | succ n ih => exact ih _ (pair_symmetric valid _ _)

theorem empty_symmetric : SymmetricBits 0 := by
  intro i j _ _ present
  simp [adjacent] at present

def dictionary (data : Bytes) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, i =>
    let offset := shape data i
    match varint data.shapes 10 (offset+1) with
    | none => 0
    | some (distance, after) =>
      let base := if distance=0 then 0 else dictionary data fuel (i+distance)
      addWords data.shapes (after+1) (byte data.shapes after) base

theorem dictionary_symmetric (data : Bytes) (fuel i : Nat) : SymmetricBits (dictionary data fuel i) := by
  induction fuel generalizing i with
  | zero => exact empty_symmetric
  | succ fuel ih =>
    cases entry : varint data.shapes 10 (shape data i + 1) with
    | none => simpa only [dictionary, entry] using empty_symmetric
    | some pair =>
      obtain ⟨distance, after⟩ := pair
      simp only [dictionary, entry]
      apply words_symmetric
      by_cases zero : distance=0
      · simpa only [if_pos zero] using empty_symmetric
      · simpa only [if_neg zero] using ih (i+distance)

def root (data : Bytes) (i : Nat) : Board :=
  ⟨min 21 (byte data.shapes (shape data i)), dictionary data 11 i⟩

theorem root_stable (data : Bytes) (i : Nat) : Stable (root data i) :=
  ⟨min_le_left _ _, dictionary_symmetric data 11 i⟩

def retained (data : Bytes) (unit i : Nat) : Bool :=
  let j := cursor data unit + i
  (byte data.kept (j/8)).testBit (j%8)

def bitsAt (words : Nat → Nat) (position width : Nat) : Nat :=
  let limb := position / 8192
  let offset := position % 8192
  let low := words limb >>> offset
  let value := if offset + width ≤ 8192 then low else low ||| (words (limb+1) <<< (8192-offset))
  value &&& ((1 <<< width)-1)

def embeddingBits (data : Bytes) (number : Nat) : Nat :=
  let entry := bitsAt data.entries (30*number) 30
  let first := bitsAt data.first (50*(entry &&& 511)) 50
  let middle := bitsAt data.middle (25*((entry >>> 9) &&& 2047)) 25
  let last := bitsAt data.last (30*(entry >>> 20)) 30
  first ||| (middle <<< 50) ||| (last <<< 75)

def read (data : Bytes) (unit position offset _size : Nat) : Option (Advice × Nat) := do
  let base := start data unit
  let index := bitsAt data.tags (5*(cursor data unit+position)) 5
  let raw := base+offset
  let tag := if index=31 then byte data.instructions raw else
    (0x2a188b0a5eea6b309b47c34bce9cb50dc723d0cd14d2658 >>> (6*index)) &&& 63
  let atByte := if index=31 then raw+1 else raw
  if tag = 22 then return (.high, atByte-base)
  if tag = 23 then
    let (delta, after) ← varint data.instructions 10 atByte
    return (.identical (unit-delta), after-base)
  if tag = 24 ∨ tag = 25 then
    let (delta, after) ← varint data.instructions 10 atByte
    let (number, done) ← varint data.instructions 10 after
    let changes := embeddingBits data number
    let mapped := fun vertex => vertex ^^^ ((changes >>> (5*vertex)) &&& 31)
    if tag = 24 then return (.localCopy (position-delta) mapped, done-base)
    else return (.exterior (unit-delta) mapped, done-base)
  return (.expand (tag%32) (decide (32≤tag)), atByte-base)

def test (data : Bytes) (i : Nat) : Bool :=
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
    (nodes data) (length data) 16 (fun i _ => root_stable data i)
    covered highClosed copied (fun i hi => all i (Nat.zero_le _) hi) index.val index.isLt
  exact fun placed => closed (Or.inl placed)

end W402.BlockData


namespace W402.BlockNumbers
open W402.BlockData

noncomputable def instructions (i : Nat) : Nat :=
  if i < 33 then
    if i < 16 then
      if i < 8 then
        if i < 4 then
          if i < 2 then
            if i < 1 then
              0x42828680607d9060401131d051d050103010101010a0119139c023802380219970e13c60213c70201030103010502b60238020111280107010101010d010101080102010201140a06041101060107040601020e2e01230148041228070a170a15284719f17f284801035827044011f41a0419042e04071a802201e42128010104350112011b2815f7018228280416282828282801022801042801010103280101018200210108891d03a02d18cb3a0003df0901c819f63c07d72d14c50d092d0042002f000f092d0002000a03d90e03a02d07d72d12d72d16a2390203040e01e914c1028305138b2d1613a32d12d92d05981d060598210047002d1607092d160816090a0b0e0c160f82470c03cf3e03a02d119942058d43004700018000471614c64514f90b0e05059802010101010a01190107010101020203010101020103010b15f33a69750002f50008098a0b000901520051000a004f1a8d7603d902d501030105098a02bc0118000f040103010d050607010301060b01010101d70c0d0e0001840001860001a000230e740e741000740074007411004901c72015d43a001c001f04a6201612010715160117171819011a1a011416010316010301071b01010103010203010301010101000100015b2d5b2d001400100101020114160102058c02058c0f058c0201040105010801010101010101010101010059010101010103010201030104040108015901270059040b040f04040101010100590102010201030102010101030105010601080100570103010a0203012214c338011b011508f11f2828280405010e060801030108010301010104010900152828010319c611010f011008890200140114e80201020305060708090a0b0c0d0e0f03cf1228160128282828000116c402000316a02000032801000300031601693a0030002c055b3806070809160a0b0c0d0e0f10161112130105001f002a003e08d43d08d43c02933a195b2c002c28281628002c28002c002c1a280930280e3a1b003a1c1d1e1f002c2021001e2223042502933a1624252c380128030116040b040316000100015b260102030400180018001700170002000101282828010206058d13058d1317cd1308e01308e01303cf1201000902030004000403cf0e0e0f000f010204060728059312000b0828090a0005280100060007285b08012828010293022818910128000228281601011600120201020102020109010f0bdb081d07010101050101013b020a006b02010202020502050116160103002e010602020203010a02020204010102070201030108010c0202020228020103ce1b011a013e02182828161602010201020102030201020702030203010203ce0b02022802090103010503ce03282802280101280101010501022801010106282828010328010128
            else
              0x10b92d13973b13933b03d801941607d63b138d3b002c07dd3a1407303a16002c15019401002c1501970405010a000c178d1207000e00060102002a1501940002001e0028000200010028020194002701002702019401b5252201941399235b1a12db23001a019e3302872503af330023142313bd3306f22504e833139533139033001a10ba2513943302b52516002504ea331613a223138f330104c924043203d801950207923211a732280304090500321630315131001f020191001f0201920102302d00130300050004000403c9019504050004001e020192001d0201920003001b17ce010003001b02019200090002001a0002001a2201920009010114b20701b51808c60904b71802b518049b1804ed07049b18010304050107922115b82b04e82002b51201b40f511f02b41101b511000602871103af1f012806db1107bd1f02b5110304049b1101881f05141f01d81f141f04ea1f0e110e1612b41f0fde1112b31f06db1107bd1f13a81f141f141f0122018a01020313080405060704b70b04e91804c90a19a0018f011212ea1215018d02018e5b072828000122018e000501140204e3022800044003ed02c010001d17fb01cf40028914d503c114d603c001990208a003b519aa018004e81014100002db08a003a2141006e80206fa0212bf1007dd10000240039e088a7f11ee1011df1004ce0207c910000e02c010028b100002c70002c60104ce0207c9100026199e0113c41016bb020001b10001e904ce0213c2103010028b1012d51006e80206fa02301007db103810039b023810039b02039b02039b0213ac100002088a7e02c010028b10028b102801990201990201990201990202c010028b1012d81006e9020da10206e90210d20201990230100dbd10019902019902019902301002c01007db10028b100002157d02019001010102010303040105050801d90d13ba0d0102010f0105010712ab0b000b04dc0b010407c20a012d07c20a13b50a04dc0a04dc0a10bb01680a12da0407d90a010401010104010a12a90a01280009019e03028709028709282807b90907b90928282812dc0308aa01832828000908aa0184000203a1090207a60303a10907a60311a80900790075006d2828006928006416000b2800411607cb09001304db09140907cb0916283803380328501605890718f40619800187019e020008011912e406000b2815ee5007ab01c5100404e90604e90612e10607ab01be07fc01bd10047804010c00190017019e0628140615ff5128019e060104019e0607fc01a87804139806019e06019e06100815d501a103c501a003af06282813a006139f061005010192286806006e2868067804680678041668067804000a2816680610047804012816680617e40402000a0006680678042828282828680628100403680678
          else
            if i < 3 then
              0x30122018404b50819c801e110952a05a3018319b34501011606e3193b270100020206e31906d719000804d3190105010b000e16b301198c1201020101010201040101011085151084150101012101d5232201822c1504c42308ab01a708ab01a868690102010105a418010101060109013b22150183002700170fbc140fc11c10c42203d801850189685b22516810b05a1604e30d0f91145b22006406c5140f9314140d11e12206c21c10f1221611c522140d140d11e05a13c56807895a0204005a3068516830680008000f149c37060700280b0d04be2102018107da6706fd5906fe5912dd6701000300640104ca540462027f0fbb0d0061140a07bf61028761010061006102031460146010985104ca510e091607bf5e10e45001050d101f19f76311ad02079b020eb70f01b54d0002119b1511ab15019e5b03af5b0eb90f06f24d07931511ae1511aa15079b5b07d65b07da5b13915b02b20f03a15b16145b145b02b20f138a5b03a14d13925b145b00070106d707004d13b10405072c0704be1504c41501d41502b6152c0f078315004d04ea5b145a145a01010110b51301b413157d02018001072c0506fc1301d31301d51303c97e220181050506ea1304c4133b1302b61305a37f11cb1211c71213f44f050406fc12028612227b013b011a930182039e11199d0183039a1104dd570503039a11039e113b1110db113b11039a113b1104dd570faf0307931115b75d11941102800b108f1110d111145702800b12c05707de570049010304cb11139a5714ec3c020103010102ab03039e11039d1104eb570127039d1104cb1110da1102b049305704eb57001101d41102ab03039d1102ab030ebe0307851104cb11305711981111961112d6570da60b0d9a0b10d04902ab030ec00b11d011039e1107851102ab0b11ce11039d1110ed1102b04919a87804eb57050903860b06ea1104be11050b3b1101d41100491577020180039a1004dd56010413eb08000901000710bd0e10bc0e010101040207a25407a154010103010513060fbf080101010201020104012d04010207814610904606000805018207a25307a15301010110b14210b24201d20802b1400101d20802b14018937b01040106010701050102bb34054301020304190410c83c12cf4a15a635000202bb330fc20307813b02bb3517c83602bb3110910112f84712c447001204cd013b3910e90107bb350102b43804e33604b7385b6b045b36058909220194130a020195000700070201960513f1370201971622019822019902019a22019b000b06070b0c141920272d3604c93702874504ca37131b13094e0a4e0d28131412aa4513070103d801910202b43401b534002902b53422018f01ca4201d84212bb4213a74212f0420e0914422801010204ed0310d43010d53022019312b62b
            else
              0x54098701e4350214e55419f301e43503350619ba5519bc5506e00b0ff60110961b0ffe0128282806e00a02840902cb05038b0902ad090feb0902ad0904c301f916ce4608e9040c090183090fc90904a70902840901820911e9018b02b20901007f04a3090c090c0902840902b00902820906c40902b009038b0902b009003901be0806c40901cd0901b0090b090b090b09038a090b090b090b090338028409453a350a12b10d07a70b04ad09001006f1420f890901be0701cd0901833a04a60902820901cc0913ee0606f13d04c33c12c60313b703160efd090201c80902ae0906c30904c31e01830908e90601c35613f25a35500fec0902b20913f30102b20913f0530306df08028208049d02038a080001930101c10001db01c80601cb06560672061195018a72065606720601ff0601cf06038e062801280da206160201cb0603041604a6060301e801cf0604a806560602ae0601cb060dad060dc006007928007404f4311788380502ac0602ac0601b00628038c0601c301b101cb06038c0602cb08000e02cb0901c70601c70601be7702cb0316c57502cb72007101be4b01be4f0ef506001c17d30c2801be160ef806038a0601be022801be015606720604a10602ae0604a40604a20601029c0103aa17000308931c02030451018c050600102807003822018e06f51110cc460804b5110906f41110ca46078346001c09383f38450a1645101611cf1110d91107b8018c12e0018c16ff0194198201954501450104c0464503484645014501093804c04606c240450348460f94401604ac3807897e004051018c18d101961088400a108640000d0b0c0d3f380103038642057f10010511b3342c4405018104cf3311380140014640467e018c03841005018b04b51001d34530018b028402000104cf0303aa0403840e2c4305018c01dd018c17d2018d04d32b10b60b51018606eb4006f34010ec400039039c0a01d53f0039018901850035039c0600010035018901812c5b03943906f504000d010210a104039c0407a05e13f55f06a63303943910b73907a0390fe13306f339450215fa018b12b77f12b87f45044839450316450316483904d31306f4020fc0310ff7310386330533107001011e00140007000706f024039c2403862f01897b00030304050701131322240102010101010101220189013d01fd2610d834079c7a160103a07a11af6c079c7a010b01887a01887a03b07a0101011501d53401010103010b01010101010a0efb2e038a2e000300030f8a2310d70f02b46906fd6906fe6910d33107de7713bb770f972b10f03113ef204520452101012b070e00170012160eb52210b33010cb300fc32a10c53001020002000200020109010b010e08f111010b10e5010121142818d8220138150007020186010a098b030201030405070b01
        else
          if i < 6 then
            if i < 5 then
              0x2e02b601010de10c0dc80c01b2410f9b410b410b4100080401f2010501018602af4104019d0de40c2e029204950c0b99050dbf0c2e01f406a30c06bc410b410b410b41007c2e01d9070c0cc80c06a40c004100260b41004102af4102af41028f520b410b410b4104a94104a94104a941004100402e019d3f4101d04102af410f9e41011901ca4101ca4104a84100411297028201030101010116ae0a2809010401060b4106d1410b410b410108049c0c0deb0c038f410f80410101049c0c0de70c038f4101f80c01f80c01f80c0d930c010c010b011f04a54104a54119af01c804a5410101010101010001000106cd3f0c3f0c3f3f3f0c3d3f3d0104350706b00702ef0306b0070fe73c350701020302ee3c0df401000204ad3b0ddb010de005663a0e900701350a01b0390cd60412f921350b03ce030d971a28282801b039000101033811e8018c02033702ee3704da0502ee3604af36282801cd3604da050119880201d135090d1216292c0ff234049a4301cf0110830101b23406de340100040202853404ae3403040f862b070c340c34001500150c3400150f8334038b34563404a33306cc33038d3303903304ab3301cc3301c83300020001038d3118c17c165631010206df2f07b8010102562c01b22c01b22c14ef03038f2c04af2c04ab2c01c82c0fca2c04a32c01ff2c722c0301ff2c01b02c01ff2c1604a12c04a42c038f2b0001000201020002001b001b01cf2702b1270003001b66276627001b04a22701001a01cf2614ab018602039026001a01d126040701d126001a01d12604060019001901cf2506dd2406cb240018001828001a038518662303d602010301851714a91c562306d323049d1b2801851706a21a662314ae3802822301ca235b170fa61a06ca1a01c8230eb31a0da40406c3230fb91a0dab1706ca1a01ca23038b230004028223202301ca2306c523038d2300160101cc2201c82201b22004ab2001cc2001c82001020a04cf4401851218e81102841e45460012001216da45018512038e1e038e1e17b54701851201851208cc01018501000108cc0101040506010201f81014f007001001f810000f0001000e000316000d01b019000d0b190b1916c6028d284e0628000c2018201804aa182003282003000c282828282802ae1804a41804a218000b01cf1714aa6c000601000a0285160407028516000a028516040704ae15049c0c14af1d561501850956150101850906d315040507010106dd11721101b011038d1101cb11038c1100051aa32f06bc11010dd91001cd1003aa3a0b0714a5019c66100b1019ab0198600307ba220002660e15c33b160fad0e1604aa0e17ac3c00020002010b0e0b0e0c0e160c0e660e660e350801d10c010201c30f3515002f660c03900c3503350802820c0efe0c0eff0c0a140a1314e4
            else
              0x1d0101f601179c01031c0485230495230d952301ab230696230d912303580ef6580ef758015f03ec03351c06ae0103ec1015a571001c0dee0104da0e01cd5802fc015658188f01b50dc70102ad5803ec100f815802ad5804a758160d9001049d32001c01932d02ed0c01832c01821c030b011c012323580101030304010a0a0f16010101010e000e000e00040dff29011a002101f60e07c347400501830e40160ebf030006000707c3353f564001ac0108000801f60e0c560102010f0cd94a0c5601985602ac560187560c560c5601050107048319000d17190def0d12a70a000d0cd8010dc9080dc101000d000d02ad5504a75520550e932e000c01ca540daa1f0eba0104831d0c540df21f01835407a801a704831e03ed180054005412a40b0df51f005406d65401f90c0b13005412a33e010b000b000b0101c34701830b04ac5301c30c354704ac5315a75a0134001e0489060201830b40140fd15301f90b139b5312c75203040c533f534001aa01050501f60b04941e02fa1e17b46d0cd14706a01e0e8b0d0fae12159e5e01100cd04702805301985306980b08d21602805301985301985308d201b80187530c530c530105010704070102010201f6060cd419724e01f606724e01984e00190482130103110699050206990503904d0306de4d01b24d01cc4d069a1806984e0dc6050fe00c160ddf1804821106dc4d14ad0f564d14ac01ae031802fc05040318031801b24d07e56116d901a904ae4d038c4d02804d159d01ab204d01cb4d16049a180e892a0317049417171006b3220316040b06d64a00080a0a01d14a0314012e000f6648010ff10756480e8a07030201cd4801d1480004020301824806030502ae4701b047030202854603012c01ad06b201ad010266430c010c010b0103010b01030c06cd42010206dc420140000e03021382019b06ae01073305ec33030201cd4201d04201db018c030101d04219018401db018301824201d0420fd3420424000c0468010501080119580a046202af420430003a2810002e2e4c010101072e3d010d17bf01de17c001de0fa3422042098701df0fa44204aa4219f201df010201f211031001020d960d03ed06010d17060d940d0d8f0d01f24103410353010405ff0c02ef3701b24105ff0c03ed0c11e25107e557007a564114a8580e8e01a706b201a60e8003e70101a3000c02ef0c01930506b31f13ec2101020fbe41350606a30c0187413f411403cb350101874101874106cc4101cc4140073f4104af410f9f413f414004400540051403a840034003161601cc4106a40c0193050dea0c06a20c030df60c0c410c413f410c41001b040001aa16db4a160b4102b14102b141204120412041204104ad41004104940c04a1413f4140019a0c410187410c410c4101035801a50401e9010314ca01a1
          else
            if i < 7 then
              0x8d6107480911a901fe11b901861806180926130a0008261801180126028861180119d15a18530025260062000b26262602b309129568180926260509261804180418040e84091626130a1801140d109909180d180d04f4170009160e06090d0001ca000c13080001af0001f7003a1803010202b30602b30604bd0604e50c03ab0c00280e0616040e04bd0604c10603ab0c132a000808da1d4b0904e50910e805000b2608fe0604c10503ab0913b409162626050e05093806260501011610970218ab070102129b04000d03d61c16e008262615cd0e262626260407040c03129a0417c90d03a80a19b70b129e02010403be6002a202be0516ad0304028c0402db040a2e0492020003d14101e44102d04101e0000a2e03aa07ae740a02af160002ef01d86304400a028003040001b305058026000a2603d501c4199801c20411000a0a01c006040a018a0a040a2626018a0a2607082616092626058a7e007c260a260e02260b26160405260a03260a081600072601f204b60304b503020bda0e170d177c010e353d02ee04a80bce3c09de2d01ab04353a1701e901250bcc04fb091009820c0ddd010dde01db11c93f02ef04ec12b001e402fc0101f9010df301c612a5400e8f0e0e880d0e821b010a002301820114ed1d3f584001bb0187580c580c58010216dc62010c0cd24c04930102805801985801985802ac580187580c580c580106010804060b5801010485048901ab04880e8105017b02ed0102ed5800010be62303aa74000101f22301ab23089375072302ed0111c64511cd4500490bee0119d44619d546604007a701b204821d048903ed01f90106af230058190516280eb6580e0f0058005802fd23162801f90107ba02c6005802fd232802fd230e914812a64a010b01820111fa7814eb600ddc0111e7123f58031001f22303230377457b012305fd03810dda0101830101825802bb6607bb6701c31304810101c36407a865013d0023018201038544048102ef01f82306af23283f5801f9010187580187583f583f58400312ed01f112b901f001825872582801825812eb01dd13b001db3501be3f584001c501120493010da50106a05817b601c218cc1701d05801985802fa0104952306962301ab01f904a858069a4c05fd029b0da3010bcd029817b77a0e921502fc0101835802855801cb580120014b0cce0101d05815cc01c6119a01dd72582819c501ca00740b580b5807f401c82804f533006b0b5806d101d607f401c902fd4c0493010723048101e4282828280dbe0101ff5801ff58282828048902cf01d05801985802ac5801110b580b5802ca1f001b02ca1828725802ca1001082828280102280b5801012815af2e012d010802ca2b002a0b58282802ca230022000101f2018103018016000102fa0104857c01ab7b1602fa010106
            else
              0xb002502d10c091b10a444001b601618d2016a1d4a0114d71d4a0415d81a15d6184a01000181000180007c0002b00a0d0003f20901a101030a082003c116160e040001ca040e280500110a180a1505940205940205940104050614bc01ad0708090a0b006e0c375d07fa1616a33a07f61f0e060118011805010506301630140a0800049d00049c0a08180418f10800041804180400050003db0003da0a060a050066000200040004000500038e3605040c2701040400019e1804050801e303180426040b00100a0f16261626160013000d0fd401ed06c801e51804002f190d0012000d6a16262618042618042611a1031804261804262618040023050a01e3030004161804052c001503ba32098c1f1c1e2626163601000426260118050b71010fcd03a50fa803a4360400030003000b0010004b262626003e26260002a126022600028d02810281265101ee226108ff530524100e004415018815018a15018915019d26263a125f0a100d3a103604360426262626000300030202000302032616160201260030411400066a080904833606ba1e012706a114c70b160690000f0c8005ec160cbf05dd16039406c901d20a0600240001b704b301aa028101a9048e02ca262600722626048e04df001e044b26042d00411e04d20a462704ce2704cd2626282226261e04aa2608df0e2626261e04892626260002a402cd0902cd0708ee01050a01e3030026050901e303005d1e010055048e038605231e02f62702f32702f2098c261c25262626119212170508922002960b07ec162602bc018907ec161490160c01f8149116261e01148f161aaf01952600152626152a1543154527012615c60f26001417b90e26020602021616020106a919180206a9030ccd066a0907aa0401970316e90501020d9f0600060d920618030697030dcb0303180606081801180200010697010003109302b90db803550300029a00030fa005005c004700461606a1030dc3030ba903010bf40306a10300018701970307aa390e3616ba27198e0314b12609813119d92201970301970301970302c80702c80a0fc80502c80b16fd3902c80502c8011616010aee06fd130620020b02180e000d0001a30001a20fba02004f0b02691c010b2a0f8d020281020002b315a20a1626260c0204100b02280800120a180c020a140b02260001da2604b3022626262003a40e0400022606c9020b020002a6000216262602810201fd022601fd02262606bd0201fd0201c7022608bd1508bd13200201c7020e1d0e150e2120022002260e150e0c262626761610a80104c101c910cf01002404ff0a13194e08130c000c130c16cd021602b30704e50d04bd0903ab0d11f00302b30900071601041809180d1809181212e80d0508fe0c06001226130a05800305800108c90208c9031811184215
      else
        if i < 12 then
          if i < 10 then
            if i < 9 then
              0x140032018602000c10de0c04bf0506ff0518a64c161601860201b30507820501b60c07870c0415133d570c3d1417ca1626262626262601860201b30507820501b60c07870c2603083d120ee00a0ecd12710b0103150328039709570904bf0201d30901d309028c11570906f60204de1157093d11039708039501028a10030101040600100018004601260200600040003e003d000e133b133408c21e08c21e140e0007050a05062626028a02028a0b030e050128028c0b0104de0b028c0b03060308050726030207df0207df0b11f30d580c5842031d140926140914091409582517e624051b051b0304030c030e26050803030301034e1602c1082613830402c108028c0802c208262613aa0801d5012826028c08010401b40307d307031204fd0f04fd10010202c107030603070309028c0726059b05030102bf0702c2072601030202c104032e032626262612800d19921203030308260302010407040b040d001f041003060308031a0301d203a401d1041003a401ce0410040f0003018a0e03bd0e000301ab0300030003028f0e00040005018a0e03bd0e03bd0e0010410a010003018a0e26020326028f0e060a0d0e102603bd0d00010001018a0c028f0c2641070102000a26260009262604014105089e054108089e082e0b0103100203040a010309021a880108d9062e0615b60115b50108d90503010301030103162626030103010108b6092808280b0304030708b60517ee0217eb0217ea02262626000126260e230e330e3400150306030a0311031a03c8110e30002803c8110e17002503c8020e1c0e2e260e130301030b2618b9150e180303030d26000a0308260302010316163d050301e30305b902ea010305b40305b302ea01030206ef0c0003ce0305aa030902a4010003c80305a4030b02a40103028d0cde039b0002a402bc3f005802bc3d001a06d94e001206d94627039d0001990f8c2603cc030304ca07bc01c6000f3602c3003f02970701d60919271913001603da0403da102d14190717f10c07f501a901f00101f001001d13dc0199000f372b0587019700141a91280010392607f61505870182391409837905dc0101b90505104c113e2d01a438051c0012000f01a4241a16050a02a4014a09470147010301030101f001580308f80338147f017f0101ad0101f00119e603030128018001282805e901020102022802013904390602ea0102ea0105dc0116d30519b606030101f00102a401000d03010afe010b8c0101c6040301030101f00102a401010ca3048f18ef0b0001069503fd069503f702d10c012828282800070205ec038f06aa070bc3038c16d50d030405000c0071001317900602d10f060007007306aa0703b3091294100197070197070da00702d11307000704fc0802020202020102d10b0a070bac03168c
            else
              0xb090b0926135f260c09260742000401930401930301930a01d72f0704070416000400040004260302ce000f6404df0a05108c250004b603ac610004a8001306f925059a326404a2640d01d93400330003f103cd021603cd02166403d126001818ee080003b80003b708d60208d601641b010264038b6413000388002103be4b640384262626262608fa050002e426001201fc050002ba0c0501fb050c0564029203018d001401d27a0c01f60c01f10c01e1000b003200130b050b032001aa0b01a06505650500050b01936505261907260302280a0813a51a1a86040301033c14622626383b03022812ff1110c11603132815bd100896142801fb050896150e0f03040307030903c8060e0803010364028b002c6403c9030903280301fb108e01fa03be03cf10ae01f703cd03d5001c07a90a0cf302000207a9026402aa039901f00002d207d104ba03ac04b907d104b6039901cc0002ae03ac04960002aa01fb02039901c20002a403ac048c0cf40200020b020b02002106f9019e004801fb0201fb020c022626059a02e903be02e065026502059a02d2260001a801fb0203992100018303cd02a90303280103102603be02a303372614541452262601fe0f2601fe0f01fe0f070f01fe0f01fe0f030201fe1400020301031116b10116b0160716282608fa0d030103050341033f65020002031f03160073006c0315031f035b262604060a06002901fc02002501fc022002001e20022601fc020fa11720020301030a26260302040d030403050002030112cd170ebc0f12d01706eb0f0307030a07c71703940f040a12ce170ebd0f07c71703940f0302260701af070307050029070d0715030803240373030105eb7105eb01070d071526570619890d1d08089409262657060701830707004e07ac127103710d7103710d12831310aa0101b40d3d1502891510a71d01b40d028915710303950d01032f7106711500140ffc032610dd0603960604bf0602c115039506028a15070a0304060d15000501d30c3d140003a301860201b30501b60c109e0c07d314005e03960507ac7a00038901860201b30501b60c119c01b806ed0c03030002eb0004e101ab02db0002d401860201b30501b60c0e0f14140e0a0e0803970c039505028a140396050002ad10ac0510ee0510bf05018602039605000501b40c02891400028f01860201b30501b60c00420ede0203970c0001ff0001fe01860201b30501b60c11f201d51612f303f20001ed01860206e60501b30506ed0c01b60c01d81400072601d81438140e0b141414140e060126130d130503019b0014070204c203570c04c20c02bf1402c214028a1401d50c02c21416262606f60504de141314263d14131626264c120e1106e70c07be1413ab14260e0b0014570c3d1406ff05188d05108a0506e70c07be
          else
            if i < 11 then
              0xe0b02260b02260c0203d2462309260b022619ea47191a0b022604152e132002200219b90702012626270700071e071e071607000d000c26048b0726262626262616071607160701f4071607160701f4070007130401f4071607160701f4070203040603fd07700707973c07ee46190304cd020101b70201b70101b70101b70426262615c12b08982a08982901b7012601b70419fb0801b71201b708010302030a020a4348037c049a270001c217b202b70de6220001bd158802c60001159a01b006cb049317ff01b907a3480047070404e20903bb160b03eb160b03e30b03e20b5111f90408880d0888174a018d038e03a817a60f2816d8019108cb1708cb1a0c03971628000211fc04151200010201051201e306282602c51613081a891002c5018102c57a02c57905154c1403ba1607f7661694034c0207f75628550914a2570001042828070128285509006e02c54704f56a2800090503000110a22d16f90804990903fc010001fb00150001554b0301000101d227001e0001160100142618841f000b000f01d47e0ce908019703fc04980855410cdb08000b004e00142626049903a32618b1202626262626000b0201950800410001d10002d0554100410304001305019508004100410604961e0021004126262607262601950800410c01cf019508004101950800410041262618aa36634126260195080041261a902663412626069b086341069b0815fd0a003f08b94208b906260515262603ba122613fe38004026262619de3926019506003f019505003e019504003d04960d003c260102030381390381390c100039040507080c1002a639090b101b1c03b33a2604c02400431d1e00391f040d00172620130d2626260e06161601d22401d22402a7390b3e212224000818c30418c502010008010380302007200703fc3001c7070002ff0002fa002e02a62e0c33160002e60002e542020c330fe8050100049e0002a60005003d078d272828000298000297282802be2b0205930910a319002e000800170b3300018e28030404c602a828131328280001830001c7000500190c3300530c33002e12e301810c330416003a0b3313260c3302a72e0b330e080e05172019cc2101002902034a17260405060380290380290900290a481416481403fc2905881818ea26260e0a2602a7246005012602262626264e020e08016a090002fc4a6900750002d3018c030100140e05020506070297040b19440c0d0011262616eb2317022604ed1a002b14110e062613f81c26260f26261013081103d70809861d190c6a1a0118f509024701470101000a0055196a0c130c13195e070e04cd50070e006e131c000e26070e070e070e201316030101010c090c090b0905854805854705854602031301c7001d1301c00c090c0908da019c02a7047643691626
            else
              0x48403000c600801f101098105028d0b01db16763b08c01401df040101a20901a21201a20a0c07020007000186028d3a028d3c028d3e01d9081611b404190400036a0c03170319019100776a3f473f09863b03d7224a20139d2a2612e2174701470147010701010205028e15028e01fa0803a708056f0001c217383b3717333b3201b501ad3b210001a21502fd055802b4019e128a019a2203800001872202f52607b21907b21b004f3a2301a516261626262601a50101a201c60002b701007316162601a21801a21869018d2626262626020226020502030204262602021602035a35020102010202021026260201020402010203020a09f401886e01876e0f0301840cdf190e951a700e0bc10e0ca00e0ca40e02f00e11d413700e07ef14048d0e08a81d3e1e1c22050e366408a81f03ba1206920e19e02002f00e01f40e0ca50e02f00e0002700e700e07ef153e0b1c19050e160ae001010204050e712511d1266a08000200059e02f10d0005840c058117e5110004fd0cfe0403875e02f70d0fe304d36304048d0d0bad0d0bf80d28160d6304160d160d28282828160c2000012828700d000428280004282828700d700d149311270d270d0a0a161e0d160b802f700d02f10d02f70d0c880100041c0518c005004b068801068801048b0d700d07ee2318fe2400014802cf131e13074e094e0d1313130e280dd6040df70404900d04900d700d48028316d270048d0d150d0bfc0d28007503d00303d00300260001b65504270d0001006401d2630001a8003a003500351616003d550402a60d048b0d02f10d270d04900d0456001a001d0e051604f41c5504270d270d1e0d1e0d0e050e0a0e0602f70c049903010dae030de90303d228069302029229370302f80c03d22a0693020d990302f80c02922b00030003230c230c230c160c1527160c63036303160c160c160c16d61418bf302602020202161602010dcf010dd2010cec640dd50102f80a06920a17da3118b03216051300270a072603d23426191026260cac0a02f00a04110a100a0f2663016301160a160a712f16d73326029235000e71300cbb0a02f80a0292360005f90005f103d00302bc01850005e60005e511ff01ae17c601b541080a11040800038a02f109161e091e0902923818d9270002058f0e02950c042d280904282e26040a360916370501f40919fa04370703fd09079739012d010014600f00030c0200020002be0002ab0002aa1e0903870401ae029312fe5701ae028f07c65301ae028c01ae028b10e01b13b84e03870503870612841801ae02812601ae01f601ae01f3000d07c636199302042814cc132e25041101ae01dc2709270907963c07963d26260e0826375c0ed90202f70915c74202924300543909004703fd0900021704029608049f2a00680c020c020b020a
        else
          if i < 14 then
            if i < 13 then
              0xc017461c07038901b1039802880ee6019610c301ed14c81403890403890d07ce07058b0e19fd01170703920407cf070303980407c00710a60403980407c007130e000c098b010007171710cd1e01dc0705c401841707177b170703927307cf0701fa0412e50701fa0406fb0412b50701dc0710ce6201dc0710e75f01fa0410ea0403920410e60401e30512870516d106050403920404070106fb0101dc0402900a010203a707000a198b0e04fd0607c10301dc0307c10301dc0313af03000303a80412bd0303a80503a80713a90301dc02090409030412310507ce29010204040c018a0b41050a1708826914d3680a18088258041914f60f04112e110a1a0a1b14f50a15b109040d050884110b110404410404120a13010a11010203058b07028f06058b05089f0617e80c19ec0814cd05018a040001089f040117890701000215b2070a1600010a14010217ed06280917e906280228042806280300050e0a000f0002010e10020118af110108840817e70802030405060708090a0b0c0d0e0f0001ea0001d80004e311ba0a02b93b0004079f3d01b9074a360b01ac08bf100c01a4018004af0180010180010c019a11c80505051c040b9201051d050d00150543002a4c0700251c3f098d3e4c201c3a1a2b050c05e90126089b22088121088e1408a113261c212626262600018a7f016302ca00757f017f017f015502af005901ad0103f80103f801019701e901ad01018b5001ad01170503ca0900520af5010a070a0601ad01003801ad0101ad010180010180010180010180010102050800019b3b22153608cf0f16040d0405190d01db08761b16cc3606c8019006bd018f130816038c0004000416000100012702b0050b2702990a080005048401f804d8270026000100013601d404bb25059f01000100018305e604000705e6040007005919bf1919ee0341240a3041210a2e412206da01e00019028101da00131603c111fe4d5a6d0eab01b80e857e0f8b01b6000300035a0d5a125a030ecc4c1e038e1608f70608f7041610943008864710892c088649109c0a12f17118ba3b1e02d5005e675d12be5c675a5a03168f051608ce1c08ce141616041b0c9b06040c04050003d13b5115018d18b5500556001e157f2271128d01a413d02700263a1301e0010203020302060117085d0103c3075d0403ca0b5d015d025d021e061e06152f039f0b039f0c10083a0a1e062604e04c03d5282601a5022627062612a109170a17090201170702011709161601198a0403c10303c10103c10303c101050a6303a50003a226040b000f0a0e262626000960050100540002b204d83900383603161603cc04160301f1030201f1030028189705068d031603161e031601f10300030cf20501f10337310013048403003015d11d00030bd5032626230301f1032303
            else
              0x2ab019d0a019d0416029f16029e1986061b08149f4b23028908a942230287161b0701f301f516884b1b0105e3061b061b031b061b061b010707420542037f0390000385178f0211100708188e0f0ece07071802c908071009890603f60608f302110811200423110816110511021105110105e406110511081103110105f10716df0803ae302605130018264c0500111c171c14188c631a965f2605f009004e2615a10b26060c15050102040da703010001d30901ca14e6090901b90901b815a4019911de019306bb03bd15bc710eeb03990eea0398281aa4018a0eed03840eec038328282828282828281605a60b090428280908029007282801db01a5001c01db0197000e28282813d801872801db01822804d872006902c73c094031434b2f3146090d00224b2d3144091628282828312328280003cf0003ce19020be105ba0be005b42611937a14f804ae048705a317db04bb000599048705981600038f08f9042603c00303c00103c00303c00116b702ed03c308019c05019c01029401029401260be202a92626266746004167400be30294262626170715ba3e171902961b0296131707048703c7172803ca2700070294020294021537039f01bf1a8310100c3a0e039f01bb2626261e02e7262604e05b01a5022626262601e00101e0012601e00104fe01a404fe019f2626262626020526020102010204090402022602044b0d020109042602042601190f001f6a2a4a024a0147014701470203042626262615325f08100c3a1126090501069e0126069e0101a20626310501002b00019d0ba0091c081c070001870afa01860ca804a536049f02cf0f01020318960d001417dd01001606da580281570c8203fc2828059c0c281e03ef0681090681090b9f090b3b2818893d1ab30e040903fb090a0c02ec092606820906820904880903c30104880905f10903a701059c102803a70119eb112805019e04f9133002c80beb090bea095102bf04f91402cf1518bb01b904880906800904f91202cf1612fd028012ca01ff3001fd0014282802cf1a2816c919059c1b2828282814562810201029102c2828261025280ba20928262828001f002a08dd2308dd22002900280027162606800902cf1c14b309390419d70a1601010cfb1d020316d01e040519b41f2626001713d220010001d90903171b08c11c0001a203007301fd1a201a12ae2104a07804a07704a07616040506051d411b0a1458040708040f090a000e0b0c0d0e13152601c52201c52e00162601c520262602960303891a06b71a0a1001c50301c50701c5032601c501161a010903028f0101010203010cff01260101c70405c4080912262631090004197b4a7e4a0181001d000413234a060c040c044701470247020102170f1747039802d601078002d2173f01fa100ee501e9078002
          else
            if i < 15 then
              0x160cdc01a10fce03d606c703d50003c90dec018f08ea01e12003b403817b03807a18f001cf08d001cf159701c408d001d002b901f10a046f06bd01c602fc0002fb003d6f06ae079f01ce59069c01b9086f06994a01c55906920b02d108bf0e260c02ca06d802c70c02c11604c602880018138601fd0001df0001de262608fc042626000726262605071c056f04d502e904ce118801822601fa0f5904b8055205290514001f055000325904a44c0b002b1c496f049f6f049e6f049d098d48265904974c211c421a2a050f2626590487089b1e08811d088e1308a112261c265903d75903d65903d5262626262608c12203d32607a43815bf26485203d30103d30303d301191402971402970d01ba0301ba0101ba0101ba0500013b5c1501a016cf5a105d106000290072510289006b006702018d2201882612c11e150192260047003d157802018a263a145f09100c3a0e26262626262618ce0126262626020202020201020d020102010201020302010201020311b7080b8901a304f10b001204f11114d80704f1131995140b96018a2f6d26262302ac2302ab0002a6370326162626170d170802be04019a01ec2f0f06d801e949012649092f022f012f032f052f0615fb400b01c426210b21012101210321011621012101210203c9412241100214b70191018b3d01b83c2f022f0110052f012f032f0301da7410092f0113c16d07ca6a2f052f072f0707d85c13c05b2f01098e3217d839020802030201262f012f022f022626020e26262f032f030102760f17f6050505050a90050a8705050bd4070002a409ce050a9c050aa3050ac4050ab00511bc08040a19d209050a930505760a250509ec0505250104cc262805050ab50505370709f10509f005050006992539040a8d050a8c0505000687370d2306840015391e252525250525050505d6050505d6050ab80505252532052c5e019a05812905089201c608d102dc038102ac050eaa04ef2529050f8804e90ef904e82905000297159c02df188002f303050388028702ff04d403880282000281250516e66619c063038801e725038801e102ff04ae01d37f0aa6050aa005050aa40528282c01bc280aa505282828050ea303e528252801d5250525252502ff03cc02ff03cb2828280ea903ba13b66a2825282828052828050525252505252528282525000529052510fc01b12804c602b82528042828052512d40293252808df18050500340ac50501ac05050505050e03250525050517050e051305092828051a062805281a012809fc051a0228051a021a031a0105051a0a05051a0405051a020505051a18050528282528052801c105051a0208bb0f0e1008bb050e0401c1051a02280e091a02280501250d710ee97902900313894513083118090a091a02c7103118310f0100048201c2048116
            else
              0x18c81c2828301b301902e91802e91d25001d181d0405e504c705e504c6556d058f0907a50107a50102950113fa100ab104a201ad04a10180048603bf0503bf090b8803ef1603bf021603bf0117dc09152a100310020202331a00019f330f0a0a0a093301336f0ecb02bc161616fc07330733033310001c33133345330e01d95202950133043301330311f511042f14cb0e410d2e2b330a16af04280333023307330833013301010505e7170887150cf1019618b4019f08871363018204f3341984018a007b018004b5390204f80304f80104f80405e71e16a901d519c901cf12f21b128501b1590116e10c18ac0d159301af0ae903d559015a1a03cb1b5a0403cb0803b301a8740d1994027436050a7408042d042c16740574077404740774011a9405740119dd697407741111f10201de0217c51103cb0808ed0114870415ae064403029501029501447513856615b42816f12d2901370937032901440e6f01000c374d44413710440e08a902440644034406440814e24b44016f0116fe3639286f01441244024402441c44044402440301069c02001e004016ee4f2301002100181a970319bb01a11996070cee0715ad0802f20119e30912af02d315ec0393000185007e0078006f00680067018101018101005a07f301b0005007f301a314a601a201bc7b17c301880efa0c199a050e0b018101018101059305161ab1060e100e0f0f9002d00002cf0002ce6b076b036b08166b0301810101810101bc071713170e01bc0501bc0201bc0401bc0201bc0501bc0316068e011616199c0c0eb45f02cc0407ae1b02cc0102cc1f01810102cc012604f30a2602cc0404f30b16012626166b116b022608de1c041b042202be096b0305e40105f20108de10040f03f6010181016b0a6b142604076b03260101000f001200260440070e071007070405019305071715ac02018c370607092602c904260a02c904260b2601e1040c15f566018b4e07a4040101ba010201ba0101ba0101ba0103d73b07b70c000181161626200b200b16de0d16170a171017081601081b080e004700039f003914038e08030804080b08c41d08050803080108050805080108060002c9080108010002ba080203d901ef08010002a8080108010806161617070801000b03c30a080203ca16080208010801029403029401084801002e131a130d024e0b000b189402080202be060804080508030805080508010456080128342e750801282f2e6e080a004c282800452e6308042e5e602100390802080108010801280f601100292e4708020a310805080208b804280308022608030803080108010802080208010801260701962c01a00001dd02fb01dc2c01a6003e0dce01d101853c0d9b01cf0dd101c8088d01ed088d01ec0cca2b1606c703f10c03f008d101f10001a908ea01ec
    else
      if i < 24 then
        if i < 20 then
          if i < 18 then
            if i < 17 then
              0x1bb0901bb01000b19355408541e762a001b5403540415de1d19cd145412178425540454065401540301a50101a501041754065407040f5402540454010201020102014d0c090b090e020817f5090201020418a11817f90a020702010201020102050309b00e03df0e03029d0e03df0e09a90e03052601260305260105ca01260805010202d90d029d0d099f0d09ae0d09a40d09a10d09990d030acb010504d004167216711987065e015e010b8e01050ae301050b87010505e301188a051f0803f6011f040a0b1f011ab4081f021f051f021f0205ca010ad7010b8401050101a0070d010d8a090ee70a0aea060a0d28040a0b0a0806261c071d0c019c0415451010260828100c3a1028260326072828260203d53d26022804e0018301a5022826032604260428282801e00201e00201e0030417260626082828260226022826012811ef183c17041c000c04352609260f261404170424021317a91f260126032826012601040c260528260128260326032826010805010310e13e059d030401bb0401bb05012847010bdc01890bde01830bdd0182280da80308d34414a15500190018128c50004f08d336161d0408dc0a08dc0a0be90205ed020fea0206ac0106d00206cf0206d5020d9d010fac020f9202190700106a1706a7010fb8022806a7010f9c02282828470147022806ac0106cf0207e61305ed020b9a0206d00206d50201bb01010214ff0f13ce4716f2280e211d0205018915019c079402a1079d6a079a029f0794029c079d65079a029a02862301880292018902910188028f02b61718df019d11e6072201a413f61301b54410b84319a9019e05a3019c1981018e285f1110153a18283a153a12139601c916282818ca1069612828281d16020201c022179e1901c0180591171d16020201c00302011d06020101c00e020601c00a059113020102010591041d0302020203010301c10adf2d00290ce0018007f5293704058721390609831e03b80103b80103b80202960603b8024207420600660f8e463d2b3d2802bf243d1a3d18381626260a0b280302d305050303757601870502d302840503030a9402840aef029905028304030109d103a909d003a8052f1313140500039d00029c29180003900002910003870003860003855d0b2828285d021310130c01c11d01ac1d5d025d01285d01280cf02a0e9d2b0501a11001a11416fb2e199f2f252515f42d0505098430252509ef1d09ed1d2b0209ee1d0984310502b92f02b93d0aad1d0aa11d0aac1d05d41d05282c0505a00615a81928252825280505d41d0517811619e51705050a28251a020055051a03051a0225150001ba02bf3825250a911805252b020505052b01168d1b01de1507d52b01c11801de0501de0701de0401de0601de02160ee147050abf1d050aba1d0ab71d05321d
            else
              0x503c793c02993c4f3c01903c01a93c02db3c04010023010216ef1e17e11e1616090705a6022508e60d43334333256e09090d090a03e433046e06050409052525252525252500090009000e691c010205050525256915189c0f1a9e1902931515ed15189d0f01000225029315010203050505b528432803e528040502d7274327018f270401df0600040101df0700020102030405060705252503e42209b822042524242501020304050293062525431b0516f4032501020561164f167a16431602da16040203160561164f167a16431602da160409901609ac1609ad1605022e43162525001b0018001524252525162525042525091802010502020516020102010201020605050405021e2425030418e11102020205250206020202116e0a25046e0405040201250402024b0a020202022504050204252525252525252505250202250625252502320504242525000c25250425252501099304ec05099204ea09b204e90502d90f09b10f0309d404e209d504e109d304e003df0f0302d90f029d0f030a810305c80305c80311b80616e4070df01101843d03840319830411b11b12a00907f10407f1080502d90f029d0f09a70f0309ab0f050af71f0aff03e40b8a03e30309af0f09a50f0503da012525030ed001c2029d0f05ab0f032525232503302e302c03e70f2302e5022303f20232022523100225232302e50102e5012303e70f2302e50425232303f20232022302a30205d90388290201c2038603e70f0303b50303b50409c20f050503f202320203b50203b501006105d92905de281581010a99020304bb1118ed060a98020a97020309b30f099d0f0505de3705ab0f03151b1609b90f09bf0f050a80022702b116050505040b2523160505aa0f052902099c0f099b0f09c50f037b020ce22509940f057b0229023b5115018e0554198f0523105425007115019109c30f09bc0f0332022312c5280201962322018f2322018f01b54b0303230303162325052525101416b2063a103a0a2523030503050509bd0f030518a30325232303050523032316040a020103020303161609b50f160309b60f05020409d605a205fe200cd5440de34209dd059c004001f73f0f96028e06d42b0fdd2a06c601fd06be01fc0fe22425590d8101f304b401f205fe01f101ce01ec05c004f205c004f110c03e01fc01e00fa501d717ba4e118c01ec11d712148b2a09d704b703b62103b6230001941605134c153e5a1c5c0523252f3e103e441c5516251d050a1a8b1216c2161796029c18c2029c04fb2325010584281618b709169c01078e1317e0360ab402e70abd02dd0edb5a2902d6078e1316a70708f5110aab02d005d702ce08f50e05d702c518b64e028e080aaa02b70515028e1301b8081a9f01028e05028e02028e05028e030aae028c0aa2028b01d607
          else
            if i < 19 then
              0x6d506d02e06d02e06d007a04df260013153b02c37a000105796d05b86d0400130013023e00130013223f09c16d051540001100130188260189262503c94105250103b22303b20d13882608e152001303b20e04d11308e15304d11305b66d05b66d07b02607b02603b20d08ba0f04d11307c82605a2540b08a70c08ba1105a2550c00131542025108a70b04df25001c154401040107e404001116b90617802319a14607e4051322024501001f154304df222514180245024619990d381822470102224a0525040502470122472522470009241619c10613a113010203040507c81a05a24a13b9180101040a08ec0602c35100090107ea1214b6120201d912001201d912001205029859505979594f5901aa5904078a01078a032502df56242525148c0f01a756040505010308e50308e5046d5512d202012513be022504d6050543530404d90325435304042504d60604d60704d90304d9032513bc0c000301022525010505ba5005bb507a50525001e950041499090001ce0503e9507a5001e95004029e501292090510645f01a33a038f01e950128809251002b6139e0910038c10485f01875f02db1003877804955f01815f7e103b5f7a103604d44f03c5741018103103c556106b03c5019601a502d50505ba5005bb5003e9500191507a50525002e15001e95003e650040203040502dd500408b11404ec0925018f5004018f500404ec0904ec0925253809435004250515c50f0001cc18821f18da2007178726253a02af16138e093a02a62500019816003f25003825247802b005029a506d5001e750043809380925251488096d506d502504251001fd2504db0901880904db0914890901da090502d7504f507a5001ea50018f500407ea097801d301da092516803f3a01aa17c10501da0925251a8e4007d80901ea50040501ea50250065006401ea50050401da0925241609b7502524051616250413cf09042525042425252504240504251625242503b00903b00903b0090501a501250425252515e6100125434b040118852501020305504701904701a947045047054f472501a9470415e80b15f801bd0608b21407fb1408b23107fb03c9070a0550470299474f4702db470403c61305029847504779474f4701a947040b140502d84703e04701a74702df4704058102c916990c08a302c3058102be058102bd2524150518191a1b251c1e2b056147018f47040561477a474347018f47047a472525018f47044347434700018643470425040001bd2501df019001df01b32525252502d74701a74761477a474347018f4702da470405040503e647040503e5470424252525242505b24725252515f63108ac312524003f25252502d31225252508ac31001c242525250013052503d91e042505252531012501020105a6040200260307080502983c
            else
              0xaa06000901b11001c910070402fb0502aa0502fb0603820602aa060009000901b110731001c9100501e6018b01a8018b6c018b0299018b0406a60403910e0dd3020dd4010db30201a70187252505070c6101860ff40b0fe40b019a0b03910a019a0a03910a03910a02830a730a010fd90a0cfd030fda0a000200020ff00a019a0a0fef0a16019a0a02830a730a0501bf018561018502d4018552018504020fb00902900804b10804b10804b108092916ab17312704b0084b1931290fa208090504b0080fed080f85080bdf08310e04b008050502830873080106010ceb0606bb018302030412a8420fcc050fee060fcb060fd8050ff806049f3c0f9d06049f3d02d34910fd27160501a701814f0181040fb1041189141187122c5d02d47c01d3392c7601b901ce507c507c04b20101b901d7029e7c2101db6d7c250021001f0c0124059b01ca2507911114b91501b901d5079113240ec20f19a201d2089c162101d114921404b201118a321abb0105507c4f7c01a97c040cc00105797c4f7c01907c01aa7c01a97c0408a410090908a40317aa03bd17ab03ba08db0e08db0f01b1011ab90118c9080502987c507c797c4f7c02d47c01907c01a97c02db7c04003605003101b101052404b201089c180505b57c03e57c040ec435252417b819491b497724244970250b010b0149630fa70125252425250fd601491705b27c251a87080caa012525252525050405b37c040b0125254901491604252501b101491d0b014913242549042525252501b1012525250b010b01256e176e316e2f21016e2c21031602ce48094721010505b17c0401bf7c797c01917c02dd7c05b17c04093602ce6209610975210e00686e1500640063252505210104210116090c02ce1a091902ce220921215a0059162101210205040942210604252101210525042121242501e77c25251625254b0325091221012103210121072525210b25252501029b7b527b04029b7b2239029b7b527b02dc7b04000951346c7b617b02dc7b04000902860800095134018934153b0ed70e000e13c9030305029b7b6c7b617b05b77b0401bf7b527b04050a05220408090e213402860d223410f816050d05350106b10510fb033b0d02860d0188330189330502860c223609033102480b11840b018831223b050502b60500060006153c02900b078b07078b020101da3019be0c0ef005000a07e13007e13013ca3a0eee0510f51d3b0a153e0203a50103a50103a5010307880406c00a06ee0a01c90506c01d03a50206ee1d07881d01d40405053b0a01d40a001d001d1542024305099577029b7701bf776c776177527705b7770418d61d13f91107d42c01907310c20607d42c12cb2c3b06154001051c02db710401020304c51704c51704c71704c71705029871797101aa710404c51404c71450
        else
          if i < 22 then
            if i < 21 then
              0xf51802a81802de01a405b401a40501a601a4019101a402dd01a404092c095215e220750175010bc81875050bd21802c7280061091a15cf220505af01a405b001a401a601a4019101a402dd01a403e401a4047501056d01a40409300509a801a401e701a40402a8180bc71875070bcf187502750175020502d601a4029e01a401e701a4040694180e02247505254b0508bc074b0a750108bc074b0675070725250694184f01a10bd3150bd1150bd0150501aa01a1040b85050eae26049115231505d20505d20509fd05055001a14f01a102d401a101aa01a104091104ff09003e01f514091009a601a002de01a009be01a00501f514119d2309c901a002de01a0050101aa01a009c601a004ff21019001a009c701a003e801a003e801a003e801a017ec0e1aaa1502f61402f61402f6141aac071191021aa70310f2020fdc021aa9010fb6020cc4140ef12e0ef22f13d1302312231202b84502b844003d050998019e01a6019e09a0019e4f019e01ea019e0402b83002f6120503e9019e0191019e03e6019e042525241e12252525231202b82501af1202b81401af1201af1216a808001708f6222312231208f620242501af12252501af1208d7018b08d7018c2506b62301af1201af122525250dfa740bab10099a019c0996019c050dfc6c0bae1013e25f15860506861001a8019c09ca019c05169b53148d060dcd5955570db55602f5100ea1210ba31002f5100491100c971000100ef3030ef40315f00202f91010820302f510048c100501a6019c79019c040503ea019c0402f510048c100105029e019c041899040fff030baa1001af10030fdb020105b90199051aae2f1aab5606860d010201f50d05b90199052502d5019902de0199050301aa01991aad0c14018d2414018806830d02f90d11a61315b9150502e0019904001d02e001990ca60d03fb0d001501f50d056d01990402f40d02f90d14bd3a01f50d0bb70d03b909040501a8019903ea019902df01990401a7019910f64404360d003a14de200038068f0d02a80d0bbb0d17b123068f0d02a80d0bb80d068d0d1aa85f050502d8019903e0019901a8019901a7019903ea019902df019905b30199040603b90a0ea01e0fe51e0e9f1e02a80d05029a01996d01990403b90b080cb60d06910d2403b90314dd0401056d019304010502d6019102d5019101e7019104020316c00b25042525042525012525252503f9010711071103f9010711019a11056c018c046c018c04070b010506070a1104961101169a4b020497090ced10001000100497091293130507040382050382060009731002fb0603820602831073100cd709049709030dc5090bff0402f9040dfe060db4051990041587120cea067310731002aa05000901c9100e870702831013df330be8100cc210070402aa0511ac0802
            else
              0xb902d601b96d01b901e701b9040ec62a14962a2502c6090402c6052504050402c601040402c6010102a30a01c02c0d822d0ed60417920401070303118d0404e20403bb0b0413060a8e0a109f4b057c0a320a070420048d04030503de01b805ac01b8029a01b802d501b80402a30a000a189e020bed3d0501bf01b8019101b8040ab30a0aaf0a0501bf01b8019101b8040af91c09f60a05c70a05c70a0e0a1601ac0a01ac0a1ab030169e0d19e70e1a9a0f0505af01b805b001b801bf01b8019101b805b801b8045201b8250a950a055201b8019001b801e901b8040a960a189b01811aa10182055201b802e101b801e901b804055201b802dc01b8040607002d002715ab1001dd11131c09c001b804131325252502e101b804070b420a09c401b809bb01b805047c0a320a01e801b8040769077a6c01b8029901b801e801b80403f9470501e801b80415ea3d252525250501a801b86c01b8029901b803e301b8040a9a0a7b0a13de34290a0728004b07f9018b15d0018a0501a801b805ac01b86c01b801e801b803e301b8047c0a320a02dc01b8242c0b072925252501bd1e05b401b825018f01b80415e9052401bd037b0a290a0505059567029a01b86c01b86101b85201b809ba01b80425252525252517f237257b0a290a252525257b0a290a2501250404252501022501ef121d2205f7220503e101ae03e201ae01e601ae041d071d0901ef090501e601ae0409cd0101ee0801ee120aca120501e601ae04010205c6080ac60905db090acd1205dd1201ef120e94250ae10902f4220bfd221d071d0805ea01a40a820705c90805ea1205c9080691220b9b220a89080ac7120cb722030400571d071d0805e801900afb018f01ef1205e812050afd120bf12223222322050e0ad3120c91220bf72205df1205e212153c0add120bfb220ad2090ad41208b15f36220bb12205f422060bb522162216220bb4220bb3220cbd22693d00351abc191aba1a0bb2220bb02205f4220a86080a850802020bef220ae5120ad9120bb62205df120ad512161605e2120adb120503e101ae03e201ae01e601ae02d701ae0407080ace1201ef120ad60905f32201ef1205f7220912220bc22105c60605db0705dd100ae8070ae7100bc6040a83060b8b070b911001ee0201ee1b1d0201c00a1d1a01ee0a099e01a509080491190dca010de8010db6010c92190c851901e601a505bc01a5040cda090dfb0105f3196c01a50eda04118e0501108701e2108101e10c9618001806b92906b9290c01d902f41808f90d16f0091ab80b231805ef1805ef18161817f4020e9e290ea22906b5018f06b50190161808ca0108ca010501a701a45001a404090101d602057901a404001806b629231805048c18010205029e01a404019001a40db7018a1898051080018702f41803040601
          else
            if i < 23 then
              0x6ec019612fb04c901a102f60804c51615e10402d202f312ee04be00018215c901f40004b0007701a102d42b02ee08018907300001c700029112fc04921601d8048a14f4028a13e803fd04c803fa07ad641658391607c503e410f403e2582618db03ae58211607957406f77316161610df671403bb129f03b314f2713d03b007b603aa001907c503a83d039c02d202ab3d038d3d03871608a203118502ef04d51007b502ec07b502eb3d02dd028902dc0a0408a6301615dc7b188302b31601e40608a36008a62601a201e700181615e36c1617f301c005821d1616161608c47c1618c6062b032b022b0416162b012b012b032b062b0b2b072b0e162b062b012b012b0a1602a20901ee03e10505a801ba03e101ba02d801ba040aed029305ae01ba0504fc2c2806f01d516e000196281008282827039d28282836038604fc6b280005ec020402010201020502020205020216280005ce0c872e0002ad3702280005892d021d0a2d042d0109e504f309e804e6119f6e280a0a1b00100a0f28280184460184100184740004b81d04a615f13005c3049f01846f04985004984f28282819ca032808ef0108ef0109cf03d977017702770109e903c42805c303c016a67b282819c77c09e103a601840d09e703a46f0c2828018823018922018402018402381a0a0e0aa70c01c10c01c10c0a9b0c280401840101840105ae01ba09a201ba050af20d0aec0d0be50e0509b401ba03e201ba03de01ba0402a202e602a21300140c9c2e18e70302a50205d80c13fc0514b40502a5020a880c17a0010af315320c02cd0909f50c05084c083e281c29050e14a33600171c26149b1d050914df1315890d15db0c10c90613f70302a5020abc0c05d80c02a50219dc040501a601ba040af41711e41811e31f0ac1012701ed2701ec0a0a1e01e30502d801ba03e001ba01a801ba5001ba040d84247c0c320c0a8a0c0a9f0c0db2160a8b0c09aa01ba029a01ba02d501ba0406b12b3001b0055201ba045201ba0405497c0c070901d42300615101a27c0c320c51019e257b0c18ad01877b0c290c2525019001ba1380018512cc018430018201aa01ba01a901ba040bfa2e1485087c0c7c0c252524250ab92e02e90202e101ba16cb0a100a3a0d169d6615c40901ac0c01ac02252519b20b2538467c0c320c01e801ba24072314c228252501a801ba05bc01ba01e801ba03e301ba047c0c320c24252502da01ba24242501bd03257b0c290c250425257b0c25010c02a20102a22e0b98210001a705f8010ce83911be3a159f3b0501a601b9019101b90405f8010af81d0ac00b0bec3e0501a601b90405aa01b909c801b902a30b000b11b61a10fe3502a30b000b0501a601b902d601b96101b97a01b901ea01b9041495260ec52602c6086d01b904042517fe060503de01b909a301
            else
              0x403030105c506c604d0085e140baf06c20c9506c118fd06068906bc068306ba16068906af0cc506ae09fe06ac12c86305f606a805f906a70bf906a604d0080bf506a317df1b0b9e069b0bbf069a0c8a06990cb2069816069701c601911606950cbe0694165e02090f5e090c8e05fb090f5e035e092305ed16168701915e031615a0018e5e055e025e045e0105c505d205f605d10c8b05d00cb305cf05f905ce0c8f05cd0cb905cc0cbc05cb0cc105ca0caf05c913e002d907eb02af07eb02b1148602aa168502eb487f487e16bc02a6420419db02a40fbd059f02c34203fa04074702c937018c4301d705070e190a018c1401e10101e1011f0c420409361f34001408950a01fd019c1605a4731f091f031f113c3301d603ea3c1008b7103c2c01e22f08af1c08f4031f153c1901e21d1f071f041f0a1f0d05a56f161f021f0619b00194052903d501921f011f0119ff011f010901b51f2905a53b129c02f919d0266702f516b62613e1018c01a001e01f26040c1f081f041f0d1f0a1f051f031f041f041f031f0308af7e1f0508f4081f1a1691661f5408ad1108ad2b17cb4e168627161ab50816f701a9160d0516f347072b076101bd7746140d044618071107164650074f07650d090d0e0d1a0d120d1f188b0a46122c4d465f02d00b460e074802d05a462d07430d040d050d052c300d0716160d010d010d030d040d020d010d0701bd210d010d040d040d050d030d0107070d010d09050a9207f603f107f45c0712ac07ef2907eb2907ea04f60a5307e75307e35307e216dd01da1619df06f819b801d407843207863103f107d3071305d007d005d107cf3207ce3207cd0711122304b92104b81504e7486207ba7e07b96207b17e07b007e02b1605cf07a505cd07a405d507a36207a26207a1167e079f7e079e041a7d079b02e8079a0a177d07970a157d079402e807931605ce078d05cc078c16189a05ef049e7704c8019a12f7060bc906f20cb006ef03a31003ff06ea03a31e14cf0a079e01b1079e01c20cb106e302f206e10bf306de11ed02db07e906d82306d90f8402af12df01c1019406d3019406cf18fa04d601c6019e0e9a01a708c809019406c6019406c212de019f0bd706b90be406b82a012a032a0103ff06a605f506a505fc06a405fb06a3068b06a2068406a1068c06a02a0402a9069d2a01163606962a031602a906932a0107e31208fb04420313810902fe05cf078f02a2088f029b070f072002a70a12e91902fe05b606bf05b512b205b104e21c018c2007090d8605a813e31812ad059301e101071d076707080702bd580b149a02ba01a102d712f404f710ad029812c304f1070f574757029301a102e40001b6075f12f504e1003c0702f506e601a8109b028110dc01a40001a93d04d307901a07901900019b3d04ce028904cd
      else
        if i < 28 then
          if i < 26 then
            if i < 25 then
              0x89320dd701da0df901d915830205a70105a70405a7040db001ac08994d09855604b31508994919c34b09854f04ef502d5702bc08169705284e0218a7012d012d012d032d012d032d020f7714fe0411c0061aa60a14ee0715bb122828390407fa1608830c0883103910390d280adc5d0f1a09019f00070ec10d12d10f390618d01611a5070f022823072307198509068a070f0117c40c1d0a1d1903d4180f670ae26603b70103b70203b70103d40a03b7010f460117b30e0bbd0423070ce7020c9404068a070b83040ba7040cab040ba6040b8103068704068507020304070ade020bbc031d08001a058e2005da0105e0010b90010acc010ae4010b930105da0105e0010b94010acf010ae6010afc01059d01059d0203b4106a0d282823050bc00510c61113ed030ba8022705040e048f05018a140a1718880c0c930127010c86010687010c9004068504000311d5040101f3030eb005c401f3030eaf05bf01f30314fd028617de028e13e60514d2050228280cc30301c403048a030c9e03048f0301c4031e0302887602887517950201c40301c4030ca70301c403069003048a03282803b13503b13503b13514a73201c40328282801c40302a603001b1e0328129902bb169f08270302a60300029f28270327035f018e0a01ca04018f048f03018a01c01e031e035f6d2e01da04751e031e0341650a01b81004047c0c8c03048a0300762e019d28161e031e030046282e700ca90301f30306900316810d0c9f030c83030c8d030bf003280816161e031e03282816280f03019a06019a060f7611fd7310e30a17d9540283067306010215900c0317bc1217bd11158f050401b10601c90606e40601b90c16fa0e01b1060f0118dd110f02280fd5060f030f040f010f010f1a284901490149080f030f010f020f030f050f022103050f0108cd070f0608cd0c0f0b0f112102210606e40621040ff90621030fb30621010617d602730518cf02730401c9040f0110091506053417d7070002150a0f15011603b10213c802128b0207af0207af020f0408c60307b30207b3021612910502050f06100214b803018b0c01b80c0f0111fb0d0f0c0f2c100a28011403300310021007021a850e018b0d100201b80d10020f0428280f0110030f010f010f0101da03100c01a20d18950a000718b20b0f011a8c1707ca03100305881008be10018b0f01b80f0e0d018b12018b13018b1501b81201b81301b81501c90313a60313ae0305881408be14010f04040f04050f03090f090f0c0f150a0b0f010c0f101201df0813010f040f042818cd030f0208e6010101df0401690e0e100f04020318dc090f010f020f030f010f01010201098e030f0b0205020602030201179f160f150f1b021302040201280009020c0f020f02010f0128020e020f010f010f0101099101ae
            else
              0xa4c0d018d01018d04018d04242f0104ef1403f40b03f30b481718f90103f40b03f30b03f40b03f30b0a9d0b0ac30b030fc5070fc4070abe0b070b0116e80318ff0803cb0619c20416e30218e40708ed01010eac040203010e030abb040ab6040102069c01f005fa04c103a31905f204be24032403282817fd01e711bb028d24062805fa04ac0c9a04ab168901dc0c9d04a902ba0208c70102ba0101059e03059e012405240e2802ba01280ab2048636048502a904841e04821e048102f2048002f203ff0bf203fc162a042a012a113603e114db2207f82108f0302a03240c243007f80908f0312a012a012a10068e03c7162a022a052a012a032a012a0314f3172401000f24022812c909240228240128240124012401240c12e60608c71019ed0f02b702020302b70202b70118f703059e0202b7010d8502cb0d8c02ca069f02c92401071a02c93b018c46240328240224012807102403069f02a924022401282405240624082814d428240128240228018c0f24042404240401e10201e10116245e06e53908857706e53608857f16a5010810080d08e76b160801080108e77316080d05820a0807080308080802080408010808080104020812080108070809080102910117a50a02910902910d08070801029101029101080b02910102b70101020405044d270c01bb18e62303d60509ea0309801f18d70401ec0301ec03159b3501ec0317860d03f0034d0103f0034d024d054d024d044d0101e30f03f0032507070a250816250525022505250101ec03071e250d01ec03421601ec03250425032501250509eb0301d60c01d60e01d60e08d50208d5042808e30208e3020003d60002c509ff050ad8050b8f0517851f09f90302e70302e70302e70319fe011d029d0a84050ada050b95051a9b08070b05900407040590020590020a050001cc18c401980e9701b20e9901ab00019a650199603809fb0317bb0c02e70301ac01280c7d0a07005702e60302e60302e60302e603018926280a101601ed0301ed032828160109f80302b901c7059b7d005607d201800b049d2c6a12891a01b43312ec6407c46301b42e2003fd2003f32801b91e1296019a2807c407282003c50890019028280890018c18c76d01ed0209fa0208fc0203c70503c70103c70103c701281a2a000a281a0d1a061a121a041a011a2128281a041a112828282828281a021a021a181a0b1a3f01ed022801ed022801ed021a0303a4255e071d061d1c1d141a0403a41b1a011a061d091a011a031a0417018b0ff31e179d0102010ed50e02a10301c202ce01c202cd17910f03f502ca02a10103f502c303f502c202a10102a10102a12618bd31178c2a019b0200410a8f4015d71f019b04019b08019b01019b01019b03019b05019b01019b010ad001e40dd001e10ccc01de0bbe330c
          else
            if i < 27 then
              0x41b261b121b3723023101910ba402360231018d02c72d317b1b2a02f3020cb50203c66f000b04fe13178b1417ef5c1b0f1b041b021b031b011b051b0b16161b02161b031b011b0f1b051b12161b070cdd16071c02ba0402ba0107e7018c01020301d7060401d70f050601d70901d70a0a130e4e0b0d000d15be130e0f10111208971308971316131516000201d70216e7030101021616010216770517f80177017702770101770177021611db01e813cc0711d901e319018411dc01d611da01d511dd01d20fd00111d601b607a301b00001af0fb7010f9a010fdf0110ff4c07ff019d0fc748094104e14f04e17107ff0190091604e110148212199b106921692013184e081314130a0901e9109a04ae039304ad01a0021112420804d402420504d401094e114c1197050895010502f808e23003fa01c5000b05890d1310018b11161618e303a01109110411123c203c423c053c1e3c413c1708b7183c3d01e2410586290edc03b409820e111d16964e18e002e119a502e03c2501e22b110a1106110e111213ea0c07f2121607f21305a514161106110c08ff02b919b11516161105110611041105110511013801110113d601d813d501d715e003118202c509161102b60d1803ad010001ae03ad0100019e00019813e4028c1603ad0100018700018604b60182670113e5340033006e07d00110f70103ad01006104b660161101c707040703018c0212ef01a412e70114019814019413b30115cb1014a41514018014e37601a01a0d1b05861907b40114fa011a9905018e0507b40119f50615990a178a0e04f72412d30101a0190d1c0101112e090a0b0c041104130d040e0e01e4080f041010111213110b1106111511101105110311041104110311031416161101151116161c01110611021890290211071105110611071107110411051108110311011616018e0505018e0d018e10018e16018e12018e03018e03018e04018e04060708e201011a980302070109890201e40101e4050018058601110508f308112f000116920101004218a50503d0090402161ab7070203040517cc03161a9c0d16f801160d0501bd34073507018a01bd01ab461a0d04461f0717071d467207710701970d0f0d150d230d1a0d29461602ce5d2c7146018c02d00d461102d057076b02d001864647076b0d030d022c050d010d010d01461907180d022c1b0d010d010d010d0b0d020d010d0116160d030d040d020d010d0e2c1901bd2f0d010d050d060d070d050d010d010d030d0107090d010d0c11b21605c201b509f201b4168a0d08ae0d08ae0e08b30208b30108b01f019f1605c2019e000b08b006019f02019f01290b290b019f01019f04019f0517c20c019f03019f0109e66a09f369018d15018d23018d2f18a221019f20018d030412018d01018d03018d0110
            else
              0xcc09109d01ca03cc0b4801bd19ef0816010204160072006608e40108e4012d062d052d022d042d010506072d022d0a2d012d012d042d022d032d02010bb906e000350c9806d6002b0ac92a0cb806d31c081a9504ac0ac82218d501d409da0101920109d90115f2061c081a8f03b203ee0119e10705f00282077101920109d80112a201ef0df101ee168e1e02ec06840de502e70412041211c201bf169003c51887041603fb05da02ec05d802ec05d7162705d503ef0103ef0109420192010fd205b901ce05b8070607e70d0ba1020dcc029a01920101ce05ac0192010492029306ab02920d9c02917701770109230cd301eb11a005179b018716198d030c04e313c32604e62304e61c03b32001f701bf0dc401be07080db901b90595110001b601f701b516160ccf1206ab0e06ce019d03c2028603a2028901ce049903ee010592028117a4028918be01ff18bc028218b801fc03ee0101ce04860a060003f201ce03e904b403e612980818ae028101ce03dc14833e09df0106be03c70e9803c501fc03b205be016503a20003a01601920101920109dc0107f001ba02e4010708070d16164205070607f0741618f26e14a06c02e40102e4011602e40105c10103b64603b64a0001e319c4251616055a05280501cc2553256e05113e213e4a1c01960501890501960501ba1c018d0705052b1060057d253f3e163e571c7a16162527050e05bf0105bf01089a3608803504fb2a01a44505843e16161601020eca12390503f701f416e20916e50c03f701da03f701d90ee25d10a51b030b4801963f0ee32604000700170515965913cb0919e456600516d456000180192d0711d27611d375000d196601960a01962d193303d72f0031765676527650003e01960905d33113190aa92505d32401960301960101960301960201960208090a14810101190c06e205a71b018411c401eb0ea505a211c301d103850219d301c80385010193270eb81a019d3b1b01920ea405842302019304f306e204f211b5681b01a310fa02af02f30201c603160208910601f30223021602cd03370400690501d50501d41623020001c30001c218b30706b801b3159401d61616c71016b502e106b801a30003de0003dd1619a61119cf02d73c03c03c03be3c03c0019d021602019d3d16019d0714f71215f91202c369006813d367019d1c1601c60501c60908910c019d3a08c30d08b513059632019d3002f30208c30e08b508001305962505961e160e040ad1010ba502160002c80002c56702c10002c01b2a03b401e23c01e10902b83c01d917cf161614ce1504bc018b04bc018604bc0183095303b47903b46516bf0187096309754b018414da01b102c701b03101c91b0209141b0802f30204f539091e1b091b121618810f14e10216161b031b03161b061b021b0615df01d11b
        else
          if i < 30 then
            if i < 29 then
              0x2e20102e20102e20102e201072a075257273d4f320699320698070c122004b91e04b81004e74511ca0762068a7e06896206817e068016830e5305fe1602e30102e30102e3016205f06205ef167e05ed7e05ec041a7d05e902e805e80a177d05e50a157d05e213dd02b71602a00102a0011ab210188601f616049e7904c801a5160cfa0a2a140bf605be1605bc0ca205bb0d8802b803a31e1611bd0b0cb405af0cba05ad0ca105ab11ec02a107e902fb2305a302e3010194059918fb029616059416059308c809019405900194058c0194058b0ec70414970401eb012a032a011603ff04f305f504f205fc04f105fb04f0068b04ef068404ee068c04ed2a0402a904ea2a01163604e32a031602a904e02a011617d5038107e31508fb044207420416029f010f99049b02fe0490078f0198088f019101eb01118f0501eb0102fe04800d8b03ff06bf03f909cc0115c23142021603eb0103eb011601eb0101eb0101eb010014080e15ce1d1602a00102a001168b111782120802082d000606ec2a11815a14f104119e01ab179302078c01981180019411830193078c019208018516845207e87c138402d00037148477003507e8751190081602a00115e7031615e5051603eb010dd80c18a001e201d8029014028c14028b07b602811615b32419bd25161619f076080e0a018e1604d52104d51407fd3f0412041d413c043d08b850284f0a018308160809081c08331c04029f0101e47c16029f010dfd0c16029f01029f01051216160802000c04620809081e04220028001d189f44001b0a540803080616080119f413080116160801080308030801080c0805080d08111616080408101aa00f1616080108011616010205131452040bd65204d72c09800b04f70908c50e0b01a407b7304d0107064d024d054d024d044d0111cc531c04073014d94e07f94d424e2507070d250b16c30c0ac25c2501250525022505250115eb25251e059524250425050cfc540297070297060ed2590a0e0a0d0a0c0a0909db5118f80118eb1316aa0101bb0101bb0103bb1b03bb194e031603ef513c0301e20401925118de130192510d040d0546032c0b07020d010b970813fb09158a340ffb2a5a080ce31606e11e04ee2a0109e303370317ae100b860909e4030219f91139040d87091616088c0203fe690ccb0602eb3609e206010cf53b0bd95d5a5c04805b06a5065a5704805606a5060c995311f60355060bba470bfe46158201004216004003fe3f1603fe3d02eb060dba060dbc0600030200030302eb06000614800a00070ded0606ad060d9e060db1060bca060bcb0606ad060dbb060dc2060d980606048001010cf8020eef010df802010cf90102eb080daf0115a9210ebb1b07bc2c004d04d20204d20210be01ef04d2010f983d003804ef018618d45c16b80803
            else
              0x19c04250e8c4f03834e038301f50601dd128e04b310f9018f128f049d04d7049c002700241602c316001503d62119e901de003c0b0710b460132303c401b83401d613d42b07b103f01595029903c60b00451603a60103a60103a66b14ea01be038303bc0fcf071608a50b130900039d04d7039603c61008e8019b20070002f608e8018c13e902e9038302df13a402de13ad02dd15dd76060c16a10508f20e08f206060d065f169301c70b070b0719a70808c502b4001500130f870707b101a404019a040196040195161ab605178301f00608061f03c40103c40303c41206020603060406020603060106d2070b0701d9090b070608060506070608060906040605060a16060306011616340801a3410948095d4b62096701a3694b6901a335093401a3380937094d01a35901a3520951095617a32c0be72b340117a20c04860b04861304864034013405091234070fa907090f340134013402340416340303fa14340701a32d4b2d34013401340134013401090701a31301a30c090b0910340d3406340e09124b0d340911b00a07050117940205012626056c0609061513da1a0526490202cd66061713e70401dd0a15b0070606060c01dd0403d11d0101dd1801dd14060206020201dd0a0604060206030601060406020603060117f71b061018f603060208ee010601030501a100120503f00503fa060e0624060186169801a51a9201ac0002a60501890501bc060e007e007d1003cd0504d802c47902c402a93e03b601a404c1055e0001ed3e03ad01a404b71c03e0002216a41518e2230001d10001d0089d038f1c03ce103a0001c93e03895f038801a404930001c405a013052c0001bb3e02fb01a404860001b705a00605190001a8089d02e801a403f3060c04f24c02c401c2060214c001c502c401d60555062c04fa02cf14dc02ce04fa02bf14e001da059703c218a47216060c15ca02a217d101a616060703d11506011a8a7e060506020605060116c101a00606158c01fb08b42704fa01f515d901f4060a0606060b060f08b4134c1206080610060206020620006204f202c8059702c7005c005a04f202c2059702c1004f070f0049004608d802ae060803d140060503d116060106050603149d30060402c42c064f0602004d1a82450602060106070604060606070603060606061c01da060e1c01d106040604060506010609060c060f0614169501af060216bd110602060208d8019b06020603060101a4018e061a06290637060706040603060118a90e18a80d060306010603060106040602060306020601060106060603060606060603060316160601052e0604060b03bc2a050503bc124e04130509cb032906d009f706cf13ff185306cc0aeb0812f6762c4c10c707158403825306b45306b316ca01df1619ae01d910eb3510ef3416
          else
            if i < 31 then
              0x303f805010101020ec92817af0511f803554b09880503040503d4045d021d2008940e07fe1d1d07161607fe0f5d055d010cf70110a00116390639050e9b01a214b001e2159101dd19d601dd19b501d814ba01e215ef01e30bc4560bc55407ed029205ee078e05ee078d00078c0b82019a0b8d019908eb2608eb2506b401db06b401db049e01e400018a0b9c06d31e06d20c8406d10052019406c207ed02ba11c14806d42806ce2704e423018106950181069404e41504e4130b9d06851606826b016b02018c020a070a060fb201a0161a8101fd06ba01af06ba01bb0004e50fb504dd0ead04a228058e09058e09028903dd1799280722582a5701f601a1028410a901f32b028419a40283076308018957405701cb01a1029b0edd01b9085a08039307cc039202bf038504c201a002c202fb0edf019c12ba02f6160844071207cc02e311a402d907ad39580f14c90908f80b07956f06f76e11a3652b01db2802d201d503ae02a90034028d0703ae02a2002d07d23c01a101d31682071290028d08a20802d201c702d201c4280801f307cd01f207fd0919910c118601ed03ae01ec0801eb1401ea07cd01e90001e66701e26701e10001e01d0803d40214e7018728282828281d020988051617fa0c2805820b282816162b011d041d071d04161603840c2b0217980f2b012b012b032b041601025c03290129015c595c58165c490001b728080a115c020a0c5c022001a7265c015c01055c24128601c919da01c50b1a2605590159015c4a5301108d39056505e8160e9605e3262600522653010502a50211bf047e012504f63226250505262605530115a3052626265c058800058705179a01121b158e040002ea0002e9028801dc028801d91605a95912570402ce7d0101ac0105cb0132011605028d19ad0612822702bd2602bd4512101207121e05a14519cb0c19ce20109201f016b40e02bd1116ac1102bd3105a138121e290102bd1e05a1231208120412091210161203120805cb0112011201120119fc01120205a9028214e9028a12018602e8010aa801007b03a67119e801fe26179701b818e501f626262626262615aa0f2612bc02a413b202a32603a9029e261618e90703a902972603a9029203a9029126123742041601c10105835005834a0583491604321208120412081209042f1010042d042601e40c1207120c5301041c12071203120712081203161201120312011206040212310a9e010e0e160446120a1206120b120c120c041a0443101804410429042b283e1208120c12125301041d04241281071007120412051205120117a80e12021204161201120112051203120412041201120105069d0201069d0c108b03050308c0234a24052626050525262513d93e019c3605002e06050505262505252600360030019c0705131c05052625
            else
              if i < 32 then
                0xa1012502250103db019409e001950401930305020af002029c1305ad130d8e0c5c071580042901290104f60a15fc035301530116f50e1619e20f07843207863103f101071305d00105d101320132010711122304b92104b81504e74862017e01620107e20507e02b1605cf0105cd0105d501620162011607e20615c008041a7d0114fb0a0a177d010a157d0113db071605ce0105cc011619ac09011305079802018c0507980101e1010cc72b0cc601d70faa04ba0d8d01cd16f65718924b1aa2531aa503920ea603f517fc02ab0fc602db06b703a807020e8302d8070207990202900507990108ec0109061631091605be2331030902650384000383090509d2234b05310c31080920039301cb06f801ca07dc02dd10d601c4059901ce039301bf01a001d209190001b41601e20801e2051610ab3712c2029902882b03937106f87007dc028307d00280161604b60904e64701a0019001a0019401a001940d01940599018f05c1236701ae6701ad6701ac0001ab0599018213bf019f14c4660a0416040416058a27058a2605bd2305bd230d0207110d040d05460307040d010523040301029c120eb10c0cad0a0211f70501e5120ed81401e51203000e019c080c810a040507090a0bd80813fd09158b450ffa3009060cae0937030d89090fe91307e62a17b01d17be2818fc2719f80b3904161601bb0201000201019c02019c02029c08029c08029c080cf6120e9c1501f701a403a201cb0650090c0cef090ce4029e1592029c0e8d590fe605c80f9505c404f70f0ce5018a0de2018906a801880001870605bc06d205bb06c105b901f701810efc05b40ce67c0dac7b0492780b05ab01e50801e50806a86c0da96b0069164d0301f766160605984d0101e50811ea01dc00340fb4058e04923203a201d203c201d90cc9230fab04fd0ff504fc011618f301dc0ea704e910f30b03c201dc0ea804e50605059201d80604da03c201dd0d8004d504b404d40604d36504d20004d112fa1803040d8304ca06c104c46504c106c604ba059201de05ad080ec80b118b0c052303bc1e050314b50903bc124e054e0613d70486078d141a9d03dc164e0a1601e5081616ed7015e405148a47129d4507d5039c0018051608a50314987115c8411604f002a404f002a504f002a60002dd16148e0f03dd0803dd0803dd081c01fc05a41e0539054e050195051905018b0501f74c18052c4c393e01851c01f60502b817a71818d31c15d301d00514051b4c2605383e6b3e01c91c01e40705600501da3e461c01d3054f09970816be6d16161615d23025380515089a4c08804b161604fb3a15da39161c721c721c7016161605846017f05f14bf1003dc0803dc0803dc08161616161616160103a204149e040115fe02010ec30b0009020304090f760a14be0219d8030114bb08
              else
                0x1098f01c20305a802f00401c102ef02fe02010003db010114940b01c204a50e86051598587f04950af60494178e0917d05405e1048d17c7320eb2029401c2048401c20483370a11a212138715138c0a14d02c05e103f2058f167f03e87f03e7029501161608cf115a1d0ce102f211e50904ee019c0ffd7806e17104ee01a8333d5a12006c60670ed402d611eb340ecf590fd7580ed15719a3410ed3510f8f504802c0059f01059f02161604bb02af04ba02ad001e16ea01a704ba02a5001616ec019f11d8029a13cd0917ad018618ec01810ee4028d04ba028c33028b0ee8028a17d47b04cc028504cc028400028314fc0910af7810e277088b7019141904028d081615854b088b341a845d1608fd6908fd69195e195e195d195b190e03da1217e34919201947191817e21a088c25190a16c81c1616163103db3304320af12106ef1714d10517
  else 0

noncomputable def units (i : Nat) : Nat :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        0x8cf006ea09c30ce606e609c20cdc06e509be0cce06e509bc8cb806e509bb8cae06e209b78ca406d909830c96068e09800c84068a097f8c76068a097e8c58068a097e0c3a068a097d8c1c068a09738c12067e096d8c08066909670bfa066509658bdc066509620bc20660095d8ba8066009598b8e065e09458b80065509450b66065508120b5c056008108b420560080a8b34055407ff0b22054e07e98b10054607d60b02053e07aa0af40515072b0aea04a807268ad804a307200ac604a306b58abc03f706b48a9e03f706b40a8003f706b38a6603f706910a5803cd06850a4a03c806240a3a035d05060a2c02e105058a0602e104f089fc02d804ef89e602d804ee09d002d804eb89be02d804eb09a002d804e9898602d804e9096c02d804e8894a02d804e6893402d504e4891e02d504e4090002d5040488f20240040408d00240040388b602400402889c024004000882023e03ff8864023e03ff0846023e03f68838023503f60822023503f5880c023503f387fe023303f307e0023303f207ca023303ed07b8022b03e207a6022603e18794022603e10776022603db8768022603bd875e020b03bc874c020a03bc073e020a03ba8724020a03b9870a020a03b886f0020a03b786d6020a03b586bc020a03b406a2020a038c869801e2037e068a01e0037d867401e0037d066601e00368865801d00338864a01b20337064001ae0334863601a60309062c01990301861e019902fd8610019902e48606019002e405ec019002b405e2018202ab85d80182029f05ce017e029085c4017c028f85b2017b028f0594017b0282858a017a0282056801790281854e0179028105340179027f85220179027d05100178027c84f60178027b04e80178027684da0173025204d00165025184be01650250849c016501b2848e010a01a88484010701a78472010601a70464010601a6844e010601a6042c010601a48412010501a20400010501a003ea0105019e03d40105019d83ba0105019c83a00105019b83860105019b036c01050194035e0101019003500101018f83360101018f031801010186830a00fa017d82fc00f6017982ee00f2017582e000ee017282d200ea016e02c800e7016a82ba00e7016a029c00e70168828a00e70168026c00e70166824e00e70164023400e70162021e00e70160820000e7016001e200e7015701cc00e6015501b200e6015081a400e60150018a00e60141818000d4013d017600d10126816c00c80126015600c80125814000c80120013600c5011b812c00c10107812200b20104811400af0101010600aa00ff80f800a900f380ee00a600f280d800a600f180be00a500f100a400a500ef808e00a400ef007800a400ed006600a300ec805c00a300ad0052009500a7004400950002003400000000801e0000000000000000
      else
        if i < 2 then
          0x157b151e992c157b1517191e156f14b8991414d913ba990a131713b518ec131313ad98d2130a13ac98ac130a13aa188a130613a0987c12ee139e986612e61397985812db1382184a12c1137b184012b71376982a12af1369981c12a1135e980e129413301804125e132097f61249131e17d41247131297ba123c131117a8123a1310179e12371304979412341300977a123412e0976c11ff12da975e11fc12d0975011f812cf173211f812cd172411f612ba171611dd12a2970c11be129b16fe11b7129016ec11ac124a16de114d124696c81144124616ae1144124196981138123f968e11351229168411031225967a10ff1217166c10f21212965e10ee120d165010e911fd163a10d611e7962410b811e0961a10ad11cf960c109c11bb9602108211b795f0108111b695de108011b615d0108011a495c21067119495b4104d119195a6104a116c15981026116b957e1026114915740fe81144955e0fe5113c154c0fd610b295420efc109e15300ef0109a15160ef00fee95080e340fed14e60e340feb94cc0e340feb14ae0e340fe994940e340fe894720e340f4e94640d850f4994520d730f3c143c0d6b0f3a142a0d630f38940c0d5b0f3793f20d580f2613d80d490f2313b60d3b0f2013940d3b0f1e936a0d3b0f1e133c0d3b0f1b131a0d2e0f1a13040d2c0ef092ee0cec0eef92e00ce90ee892d20ce00ee692bc0cd90ed292ae0cb90e7892a40c740e7812820c740e73126c0c740e60925a0c520e38924c0c240e2c123e0c1c0e0f12340c010e08121a0c010e0412040bfe0e0391ee0bfe0dfc11dc0bed0dec91ca0be90dec11b00be90dcd91a60bbf0dcc118c0bbf0dc9917a0bbe0dc7916c0bbe0da091620b900d2e11580b2b0d22114e0b190d20913c0b180d1f912a0b180d1d91180b130d1c110a0b130d1510f80b0e0d0890ea0af80d0410dc0af40d0010ce0aee0cf890c00ae50cf610b60ae00cf090a80add0caa109e0a6a0ca7108c0a660c9910820a2c0c9010740a220c42906a093e0c41105809380c3b904609330c01903808fa0bfd102608f20bfc8ff808f20bfc0fd208f20bec0fc008eb0beb0fa608eb0be78f9408db0bde0f8608d30bdb8f7808cd0bd88f6e08c90bd08f6008be0bc40f5208ad0bbc8f4808aa0ba60f3e08940b688f3008530b4c0f2608340b4b0f0808340b4a8ee608340b318ed808120b310eae08120b290ea008120b238e9208110b158e8808060b148e7208060b120e6408060adb0e5607ec0ab10e4c07cd0aa78e3e07c70aa30e3407c20a9d0e2a07be0a970e1807b30a838e0a07ab0a818df407ab0a2c0dea07670a110ddc074e0a0f8dca074a0a0e8db0074a0a0d8d96074a0a0c0d80074a09f08d72072d09ed0d64072609eb8d4e072109eb0d24072109e30d16071309dc8d0c070309d80cfe070309cc
        else
          0x2feba83c29602eac282e28e12ea8a81428dc2ea827ee28dc2ea427dc28dc2e9ca7ca28dc2e7327bc28bc2e5ea7ae28b92e5e278828b92e56276a28b52e55a74828b52e53272e28b02e4fa71428ad2e4f26fe28ad2e4ea6e828ad2e4c26d228ad2e4ba6b028ad2e47a68e28ad2e45267028ad2e44264628ad2e43a61c28ad2e3ea5fa28aa2e3e25cc28a92e3ca5aa28a72e36a58c28a42e36257a28a42d6a256c28642d69a54628642d4ea53c28512d4ca52628512d4c250828512d4aa4f228512d4924dc28512cee24d2282c2ced24b4282b2ceca4a6282b2cec2488282b2ceb246a282b2ce8a44c282b2ce6a432282a2ce62424282a2ce5a3fa282a2ce523d4282a2c5023ca27d92c4fa3a827d92c4f238a27d92c4ca37827d92b1aa36a26f12b19a34426f12b19231a26f129e3231025a729e2a2e225a72987a2d42525283522c623ba2834a29c23ba282f228e23ae28182280238c2816227223832813a264237e27d0225a235927cd2244235727cb222e235727b7a224233327b5a20e23332792a204230b2769a1f622e92752a1ec22c12751a1d222c0275121b822c02726a1ae22a62725a19422a52725218622a52724a16422a526b3a156224d26ad2144224926a8212e223e269aa11c223a2694211222382689a1082224267fa0fa221d267c20ec221d267b20d2221d267aa0b8221d267420aa22112672209c22082670a0862208265a207821fc264fa06a21e22632a06021db260ba052219d2609203a219724aaa02c206923a1a022201523912010200a23909fe2200a23861fc8200223859f92200223851f5c2002236b9f4a1ffa22281f3c1f8d22271f221f8c22249f141f8c22219efe1f8c22209ed41f8c221d9eb21f8c221c1e901f8c221b1e6a1f8c22169e481f8c220f1e2e1f8c220d1e0c1f8c22081dea1f8c21f51dcc1f8c21f21dbe1f8520d51db41ee51fee1daa1e7c1feb1d981e7c1fe59d7a1e7b1e121d701d8b1de19d661d5e1de01d541d5a1dd11d421d551d1f9d301cf11d1e9d161cf01d1c9d081cf01b5d1cfa1c5e1b469cf01c5a1a4c9ce21ba119be9cd41b6619bd1cb61b6619b91ca41b6619ab9c961b5119ab1c701b5119a89c521b5119589c441b3d19579c2a1b3d19139c1c1b1619131bfa1b16190f9bec1b13190f1bce1b1317f29bc01a9917f19ba21a9917ee1b901a9917ea1b7e1a9917e99b601a9917e89b4e1a9717e79b3c1a9717e71b221a9717e29b101a9417e11afa1a9417cc1aec1a8d17ca9ad21a8d167d9ac4178916789ab6177f164e1aa8172e16319a9e170715f79a9016ce15b51a82164615b09a6c164415ae1a4e164415ac1a30164415a91a12164415a499fc1634156519f215cc155f19e415c2155999c615c0155019ac15b41548199215b2152f99881593152b196a158b1524994c15841522193a
    else
      if i < 5 then
        if i < 4 then
          0x398a41ec5475397c414f540c395c40eb5336394e3feb520db9443f5850da393a3e6e4fa6392c3d704f33b91e3d414ea539103d0f4e9fb8f63d0f4e9f38cc3d0f4e9eb8963d0f4e9e38643d0f4e9c383a3d0f4e9b38103d0e4e9ab8023d0e4e99b7d43d0e4e97b7a63d0e4e96b7783d0e4db7376a3c404db5374c3c404db437223c3f4bc7b70c3a8d4afd36f639d14af1b6cc39c84af0b6aa39c84af0368839c8490eb6723825490cb6443824490bb6363823490a360038234909b5ca3823479ab5b83757477fb5aa37544779b59437514777b56e3750477735603750465bb55236cb44eb354435d244e6b52635d144e5b51035d144d434fa35ca44ba34e835c344b9b4c635c34397b4b834d64390349a34ce4387b47c34cc437a346a34be4379b44034be4379341634be4378b3ec34bd437833be34bd4377339834bc4296338a34524295335834514294b34a34514294331434514292b2e634514291b2b83451428bb292344f428b325c344f428ab226344f4283b200344f427c31da344f427a31b0344f4277b186344f426d3160344c4260b13e344b4250b1343448425031223448424f31103448424e30fe3448423fb0dc3447423e30ce3447423830b43443419cb0a6341b419ab08c34194199b076341941993060341940eab052336940e9b034336840e8b026336840e6b0143362408a300633324083aff0332f407c2fda332b40362fcc32f240332fba32ea402eafa832e9402e2f9232e9402a2f8032e740002f7232d53ffcaf6432cf3ff6af5632c73ff52f4c32c33fef2f4232bb3fed2f3832b73fe2af2a32a53fdaaf2032a13fc9af1632993fc92f0032993fbc2ef632953fbbaee432953f88aed632803f85aec832803f83aeb232803f82ae9c32803f822e8232803f81ae6832803f80ae4e32803f802e3432803f782e2632803f76ae1432803f742e0632803f73ade832803f732dce32803f71adb432803f712d9a32803f70ad7c32803e34ad5a31c53e322d3831c13d1d2d2e314f3bc22d2430743bc12d0e30733bb1ad0030643ad1acf62ffd3ac3ace02ff93ac12cb62ff63949acac2f9b3948ac862f9b3947ac542f9b39412c362f9a393fac2c2f98393e2c222f98393cac182f9837ff2c0a2f0937f8abf02f0937b32bd42ea336522bbe2d983601aba82d4535fd2b8e2d4535a4ab782cf23425ab622bda34252b302bda337b2b262b923378ab0c2b9233702afa2b9233692ae82b90335f2ad62b8c335eaac02b8c33242ab22b6433202aa42b5b32032a962a9930c32a8829f43097aa7e29d430942a5c29cf308e2a3a29ca308aaa1829c53085a9fa29c03084a9d429bf308429aa29bf3017a99c29793011a98229773009296829713008a93629713008290429713006a8da2970300628cc29703005289e29703004a86829702feea8562960
        else
          0x54e0635bc79454c5635b475a54c5635ac72054c5635a46e654c56359c6a054c56357469254bd6354c68454b56345c676548162d3c668535d62d0c64a535d62ce462c535d62bcc61a5327629a460852b86297c5ee52b8625645dc5234625445ae5233621945a051ac6217457a51a86215c56c51a861b9c55a50c061b8453850bf61b5451a50bf61b1c50050bf61af44da50b961adc4b450b961aa449a50b361a9c48450b36193c46e509b6192c458509b618fc44e5099618344445094618244325093617644245073610d44164fc8610bc3f04fc8610a43da4fc26109c3b04fc2610043a24fb060fd43944fa460d7c3864f6260d243684f5f60ae435a4f2860acc34c4f26605b43424ef0605943204eea6057c2fe4eea6055c2dc4eea6051c2be4eea5f21c2b44d425efe42a64cee5eed42944ccf5eebc27e4cca5ed942644cb35e96c2564c405e95c2344c405e9142224c405e8f42004c3d5e89c1f24c275e8841e44c245e73c1da4c075e7041c84c075e6cc1b24c075e69c19c4c015e26c18e4b795e2241844b6d5e1c417a4b575e1a41704b525e1941624b4f5e0741584b395e0641464b375e04c1344b345e0441264b345e01c1184b315df9410a4b275df6c0f44b275defc0e24b1c5dee40d44b1c5ded40c64b195deac0b84b195dea409e4b195de9408c4b185de8c07e4b185de6c0704b155dab40664aed5da740504aed5da6c02a4aed5d9440204ad55d87c0164ac55d8540044ac45d643ffa4a9e5d63bfd84a9e5d633fb64a9e5c303fac49225c2d3f9649225c2a3f8449225c25bf7249225c20bf60491f5c1e3f4a491a5c1dbf34491a5c1c3f1e49165c1abf1049165b173f0248125b16bedc48125b133ec248125b123ea848115b11be9a48115b103e7848115b0e3e5e48105b0cbe44480e5b0bbe36480e5b0abe28480e5b09be06480e5ae8bdf847ed5ae03dea47ed5adfbdd047ed5ad3bdc247ea5ad23db847e85ad13daa47e85acfbd9c47e85abdbd8e47e85aa6bd8047e05a7a3d7247bb5a6b3d6047af5a6abd4a47af5a6a3d3447ae5a67bd1647ae5a663cf847ad5a633cde47ac5a613cc447ac5a533cb247945a503ca447945a4d3c9247905a43bc8847865a3ebc7a477c5a3bbc6c47715a3a3c5e47715a353c54476a5a32bc4647685a2ebc3847605a2c3c2a475d5a2abc18475d5a2a3c06475d5a29bbf0475d5a28bbe2475c5a1b3bd047525a173bc247505a123bb4474f5a0c3ba6474c5a0b3b94474c5a083b86474b59593b7846ab59583b5e46ab5957bb4446ab59573b2646ab5956bb0846ab5955baee46aa5954bad446aa581d3ab444f756c6baaa438b56be3a9043665680ba82432255e6ba74428a55bf3a6a427b55be3a48427a55bd3a3a427a55bcba08427a55bc39de427a556c39d44249556bb9a242495537b99841f9550a
      else
        if i < 6 then
          0x8024da0676708020d9e0766c801cd9d6766b8017d9b0766a801559a276698014d96076698014592a76687e8e5914744b7e8d58ea744b7e8a58c474477e7258b674357cc8d89071927cc3d876718b7bf4586c70eb7bbcd85270b77bbad82870b77bb7d80270b77b8157ec703f7b7e57c2703f7b7b5798703c7b7a577e703b7b77577470317b71576670287aeed7506fc57ae8d7366fc57ae7d7146fc47ae757066fc47ae6d6e06fc47ae5d6be6fc47ae5569c6fc47ae4d6766fc47932d6686de5789fd65a6d64789ed6286d61789d55ee6d61789c55b06d61789a557e6d61789955446d607898d5366d60789655006d607740d4ea6bb1773fd4d46bae76ebd4be6b7676e954986b7676e754766b7676e654506b7676e4d4266b7476e453f46b7476e0d3d26b6d76dbd3c86b6976da53be6b6976d9d3ac6b6976d5d3866b6676d4d3786b6676d3d36a6b6676d2d33c6b6676d2530e6b6676d1d2e06b6676d0d2b66b6676cfd28c6b6676cf525e6b6676bc52406b5676b352326b557635d2246af7751cd21669af74dfd208697874bad1fa693b74b3d1ec693874ab51de693374aad1c8693374aa51b6693374a851a0692e74a7d182692e74a75164692e74a6514a692e74a5d128692e74a55106692e74a4d0e4692e74a350ca692874a2d0a8692874a1d08a6928749f50706928749ed04e6928749e502c6928749dd00a6928749d4fe4692874794fd6691774504fc86904744ecfb26904743ccfa8690174384f9a6901742f4f8c68fd7414cf8268f973b6cf7468697359cf6a67c57358cf4467c47350cf3667af734b4f0867a9734aceee67a9734a4ed467a97349ceb667a9733e4e9467a07339ce82679e73394e68679e7338ce4e679e72164e4066227215ce0666227213cdd4662272114da2661f720ecd86661a7178cd7865a0708c4d6a651a6f6c4d60646d6eabcd5263b76e1e4d4463226e014d3262eb6dc04d2062c76da3cd0e62b66c2cccfc61ca6c2b4cd661ca6c2acca861ca6baccc9a61436ba74c7c613e6b9e4c5e61366b9dcc2c61366b9d4bfa61366b9bcbcc61346b7dcbbe61036b7bcb9861036b3bcb86607c6b3b4b6c607c6b3a4b56607c6b11cb4860606b0a4b3a60526b07cb2c60516b074b1a60516b06caf460516af4cae6603c6af44acc603c6af2cab6603a6af14aa060386af0ca8660386aef4a6860386aeeca4660386aed4a2c60366aecca1e60366aec4a1060366aebc9f660366aeac9dc60356aea49d260356ae8c9b860326abc49aa60056abbc99060056abb497660056ab8c9565ffd6912c9485de76715c93e5afc65684934587a6510491a57d863e9c90c561e63e8c8da561d63e848cc561d63e648a2561d63e44878561d63e3c846561d63df4820561963da47fa561663d947ec561663d847de5615636ec7c854e3636dc7ae
        else
          0x8a6a5e7e81478a64de7881338912de627fec87a5de587e5d87855e2e7e3887485e207e0987475dee7e0987465dbc7e098743dd927e098742dd687e088741dd5e7e08873f5d347e05873edd267e0587365d007dff85c5dcf27c2285c45cdc7c1e85c35cce7c1b85c2dca07c1b85c25c727c1b85bf5c547c1785bddc467c1785bd5c187c1785acdc027c0c85a65bd47c0a85a1dba27c0a859a5b707c04858cdb3e7bfc858bdb247bfb858b5b167bfb85885b087bfa8586dafa7bfa85575adc7bcf85565ac27bcc8551daa87bcc854f5a867bcc854b5a6c7bc985465a527bc88355da3c7a0f83545a227a0d81a95a147839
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

noncomputable def tags (i : Nat) : Nat :=
  if i < 44 then
    if i < 22 then
      if i < 11 then
        if i < 5 then
          if i < 2 then
            if i < 1 then
              0xe62a0e73a8b852a15b84d4290e2891622a36e0a5da2e42f0b9610bb5bffc1251290529381aa846506bc1c20380dabe04235ae6313265872ed15dad1b462624461d242504631107360d04934732b10b61032cdaa225a74406f36da1640e0c10c73110c5ce7251f1431a8adca103528681a06cca116a5283e644cb0e492a63740f881b1a8e672c19b391679ce2ec28096350c44488726206a4e4962b58ac9b354714a5a1a8e51a33215260ee81a81060d5625d8a52aff5314314be9295a21ab2a541501c1839c0719b586b0a9f197858a3f342c7269389198dc6b62b58d9f410a56319fb0d0b191b60b4421046432e414ce605ad239cd495b18a61ac948cab604b66ad46b37f659a761e4d39b073584368a6534ce731b3edba9625c079086ca1854a6132a5c841cb33292a8ccc906b8d54694a91332afe739cdac396b39150894d24d169ad25089199a385199a7a8b612f26299fa65b4173390290a40d0a60c17112c4a3485b9381bc9086288590c48136cb1900003603349740e68b5056c0def7bb5bf37e562497f6b205a7d8b0fdb05160c314cc584242d8cb16b23b7bf41004c87e3458723109620896396659a679991425295198def0b97996032b1eb341785e288371103458beb58acde42e86af5733454e09684699a5ac425af2b10d59ce6b982a4bf8d63bac903660358c5922896fc68bba2235c514a2ec35a873a08042008da52442508668e146d282597e882821835b05a061a09909965080e99bac7cce5596142ab85a541425b85a5405ad404796fda86fd63bc9096c39148c4b5d8b66c20368963416e9ba20d6deedfb50d6a1a940dad6a04b20c82190cbce721086fe4420da58ab10d0b4282118d643058390fcb192d446597b2ca29032a6b4a848d422a9aa98d996b0aabc86b6d0212934a4b441b5843b15840c0620ae0326732ce7244fcb2b4d63200233661297d695c732f716b32f2310571fcc898e42b08ff6505aa634b0565aa65a465286352d4cd51bf9ce3f9ad72c9a6bb4a8b1a8312fe894daed849811924380fe3307eb1da1f1c96b64a5258ff36366cd356d6320ca669ce4aed6a57099543d696c91585b6b50335258434a30d9a4ae125916690ccb5ad635a9a9199465897c25cb12dae35a80001610480aa858054434982a6bacfd65d016d29555d974a2f805f1744ad8bd52945ad40050140260aad2aca029c042d0d416a042d0d26305c156aae80ad017bad4082aabd414b5d00310974066d558a9ffa97c003d32c560016bb4ac058ae80adb5506e95a2c0202e80cd017b8c409ea96f51555f00a02d4a5816a5fd6a02980000065a58a12c54fe95fa31426695412c6c5fffbd58140080300042b2f408a2fad698010960a0eaa000601fc0300003ffc6b19000f8c05a0175b54604c2ff040608fff4fac60fd4608d39f1ac5262a8b
            else
              0x40028aa80942010340c9421b99c80202000444114e0090f96f328b230889fd2eca55964364000100001000013e058804000b7f8457faca297c4aa809f57c5f58be227c40f8860f89a3581632025f1024221b272944a2944c02446c8e94b8c52d5da54306516863189400ce0ba127a0a103a1689f687440d17ba8a2956e860d8516a1727846a0ca2614b715540996e05c27084e0c4accb82e3718a5142b6588985ddadbb0b53b17d0dc2d6f14520a3c295530d35086950dd561b6d642512536efcd40c9509512f4a443077b18e036c34b5b462a0562daca25eda61519729512b588605db78562db160c128282a2400dee8606655800b98981084d34d8ad1cd820ae826d1a56cd63bcd625b2bace73450cb6150b2a5000859b642c6aaee84cc8a54342b6b7f285096b5a77a16f7bcaf7694220cda221a745caf200a65cd2f6d5dab1dd6a00bd490d725ac63bc8509153185131f4241bc5775c8501aa03607f91a923524a195c4cb8bf9ba91f94c4b52d4880d9aca0ac58f4419086cc2f72648335ef25856317c22b8b221374c8096b58d4090822204268d1720aec58d2ec65a7735ee3a5ee5905635aad4b7af7b5eea95ef3952179046358abc9a5319584292bf02f848548ba2b4431894118443b7803b0c7018a824c0ad9df74226e510a2b204576d88b07874a2474cd240078b06908435ec9b26365d2945deebbc804f5e0480c0558c81ce465025665800baac6200420084d40c68200020080400446500a23a4810d02109fbd3416d62ea03578b62a2b905bc81c8196e56d4ad3299642c8c65900106e5836806590a80c88621ce494a45010a9968d4a66513558975593745e08624c04a10d60ad69350b002f0b352d649315298d25963d346258874415a52dca52a1b7bb6e945c6c936f70207a335a3a2c21f0c594ae81a517a859b76ac2195d635642ba0421bdeed85ee8b92d68282b568306fd749d2eb6d92945dbeb40442492d268934126d224d14ca496ad4b10eb905a1ab1734c8739a6439a480c9cbe590cad841b088d2a34a80b0e5f2c8698947200223294a594074167864dc80b45282c019c8b24308118a16040e53294051150308432814332b017ba4171aaedbdd17bc92d8646c4228c1521398e82926402a644a01086b5addd1ad6ddad6c9bfa1005a02890045400004a5d17bd109026990207236689b4ca989926225298da650e6320228105c17052f203606a0012bcae2c802015c5ea48294b6ed21000211244c88d4b74949100210534a4c0a0808904685d57bca3285a9706c370141698c1498c2179ac1a6ae8bbae40bc1b76c160bb4176ac00d280085acdbedb63245900435ce465448a5150005704594263a368d18ae21f071448b1151b7052ed1700a6880a85e17842176dff34fda21897c5dfed1b4625ad4cce435ce7410d421086b0de
          else
            if i < 3 then
              0x9c620dda70ac440b6e1380030848718421084301a4e3f25635ad23118a56e4276dda5f67393b4e90950ace72a66741304850848108427904bf69e0df8d27532e8486ed6942741509ba5233942d6946b3924a690f921c892b5e949d490a4e20fd216a9ad6910a4ad4760c01202285593495a3e359134dbc54480d6c6d690a8d44db081aec010000889a694d2a280125125a4826082258ded78816a8102108422e04133217681a9328ad6b4653a49a3634ba6328d5702499094087519424db8437b8cd06dee3a0c8202273d5ca1092748d04004c97b90971cade995058c53e4aa3148e59086259150d4b5ad6d84a02e6c948518447a919a331a4289220892d6422cd837c46c07432e4529516b20a112956a4e3098e9048d53bdee5142f38427088d96698a6b4acdb4a96b98b104906202e69dc8bb2af0899a4b1ad01ea42449ad145029350b322c6a26e3a0a28a2066634a6ba21036809f512908562520b2a22c51c1815142409acdf44de4da69a5caabdda46128d6b293bde738309a08453bcd17805170c0810ae578daf3bd902bdc810b0c89b5b76ce3154e28691610847c0b4cc8290cd048b5882120c4cbb3cb30482292524a0c31890b193e5134d12522842523614b6b1036b0c81594ac086c4d17451b0212598409836204211042140cc8b0c21084410848a08427b2841ce641ce781ce4e98a6314a5298a8289c671895014d013b20892951104ed628d2bf20a99a4b14a4a8000be2a12941166a0da229501d4910986125928d5b47ab21364a241628892ca864151705e7790480442410909a1a5ba4fa4af343ef48544fa0543422a0429b15a9d0441a82684101059164492099001e4c89e2250990686cdef4f902318881206416a2f7bfec5fa3410b6de28fe4428b7ffd62d0461ffd6208c33112a10ab210a84d134a511483108810aaa02c1802b14310880ffd4050be4008445aa4228844fb5a82a28d4a0a84241080d5787c4980d8290844034441085f104422889a6a0a84250d2a109bc2f72206c0092b1e8621102b4213c5ad635042d6db5f50856f8ac220444f0881112620b5641084214c5f1102111023a9821a4e1ea7090beaf0e4116832440050407c8412eac080240902100021248000057f20461f904100401204210000410657f8fe20842407c5a184025fd41091016849f404294a500424aaffc4129193b042423722fafe20849ac881e2c8084f3cb1d9a4a1421496f7a5fe8426ff420acbc12880f4b2104dfffe5b94ad284a457c620e481b4c63090642c2fff95612ad64106b9340a4102de050146c1aba4296a5294e01b5a5014e6400086d30c01018c6118473f0c6368eab109600004bb056119010535452a2eabdfe05356b5420a53039021884684a19625450162a53105a052953041000410d490104db642a69b2a008dbd0542180
            else
              if i < 4 then
                0xc3d042b18c8da0821085410598a12c62c92106c1b2689a90c1694ae4169434831089ad120842108421084e60b4a1588390842178021084217842108427a4821099f67a1fa9d8a542421084f40651580526084920849145a4d258d640ec84a8212042118504d0421206a1098210842108454080212029902126480a6904210900108421090b68174d488ad2adb222821084810b430095612542109821088210842108421084940842108421084e1090c5902d18c82410721086e85810289240cc52a2950490422114443010dc9800684a800c60059ad80894083291459a4b6d7bdc86ac61a241314a531d4ae8d25ad8b5b1935a8255404d8284d026cf021384201144221ac2c9257bb52abcd5223021bb6cda154d45d09950dabcc21c84212162500013f010d6a2c5894b7c86a13e732ce781086258a1842a62a0d68142425b1511286682952840509086b44ded7b9597a0f52506b3d68942a522904268d1b74862c8b40dbdd112682d8883ebdc2622835c84245a981294ea00ca53aae761b32087c309d81408813caec550b762a473d1810da31a04f2ca5a9329a8305f07988c6453209d5fa0c27b10278dee4084e15be2a588e496b39cf339ce72ace6abe150b11c810c82d6c0f7640fa200400005f6804154e420086316427840625155938886594a1085ead42ca1a74a1042f0a9e317a072a82b1106109c6100ce308c6bfac62321e2b79f47ce861c29434a48f1a04951593e599350210dd08f5ee821294a2e743528491a9e89094b52cf60892b2c92b59e4a3e9624b413d2d34ca057c9e79088781df7636e909290932c2bdae250421d34a711d2729ce2a2c276ace419e4a6bd8b52ce86c047fbe414b561a1831a10c1172f729a0b3312935954b8b81092d0597eabd852084f94de108b4213e55960140028c7e3cc438844541ef33cd11c94cce80f9c4cf249e80c4c725339e26f0845a109e228be81806f0310212b6216948109e256b617bddb031039842316962b6948d435116de45310213c50568a943bc6fb3e8711f8b842920a5a8485e541508b2107a058f811410b241e3e6f795e3130210c82f2bc8a7d273685a30899695ef26deef7c856bb0410843c0bc4dbdde84bca5128216052b7a6684bff44ada983db043d7c0a12879e8f7a78b7a12b521690bd4a4a97f08586cf0212a0272146516421e1057f8c42266995ac7c09cfa61c4220563110e7f9d63918213c0fe39487084f2084f4cf33209c118bd32cb52769de80b6303928143cb7085ed6c0c87a79966741bb48109c217c0210410d6c62d2a42109c210c211084270e48c3446d430c7c843eb8482084231102b5856b218f98dbc5f1509944adc9299cf3262f8a84b4946b4c130421bad643150109c6d1b4e4e04287c967a04653882196490bdff795ca10b5a36b5ad21c41c8c7910427c
              else
                0x21090590dc0b10cd1b9c204c307d8012d41084210c8ed696e820d0ca3660c8388b1dec5041ca6659caa817d92fd4d4c2aa636596778f52ce69c05da82952655dbf694a8264cc085f6b2ce4a1e84408949bc6bb1ac4a4882111f7231483c297390c10c16bb5ec83124f7ce36b20e4965413e486085760a0e4a5de4902f11496b311412dde578881bb5047cdeb2198315063bb2d4bb0d207c0724ae44895f08421084851280d181b1188200a54068ca0694410840108fe11ac611339a085e96a5ed0a381c85082a1af49981c9b59ca83500427cc801a04270f33908739ce5c109c2109e41e463323e7e41986b5a2ab0ec5528d40843c08427084e1384d17bd334862f421364c47ab3c7e424a90842b594d20842109c4c3da443be480842109c270b507208e2390c17de3abc16624a2f602d679351795e782092ce681d04873042608421084012042c100343881f00fe31846b11b8138425296d21182659c81084f90042189c8138426304f485de9604a541359566b996439ce780dd80839287a101629280284e84a4f4900b742aed2950c850885114c084306dfe716b27908e47dd376950c794a516ac56bdb738941086a00a4e50a5e30bea8381e3a006f25129a69090de87424834d2a079e807ce8303de964c757a4743d00f1a468483cf2500cd5a76aad751ac211c8c2194513c4d0a10214c42c09f51b1d5a08425d79060844110de31842380a8108720f5c62418cfb2103a040f81411d5aea2da05d7ee15c2eb1a821086a108425420a6000139d55559def8a0a889d625d080501430a84f1a8454150a5aca882d4c00e6865acf480af9f82f15725b58be83caa02de3a982138376da02f459e6c9240ce4d9cd0b3b40b3816d0b58ba29500cbd06994274bc4c0ac21805f229debaaac3d59635b02f8316a43f2bab08549e4f00428434a549b2c094a826b2a086a001000f150d00112680801350044888848006a2d2448863b6296b63924acd30c09209e22042b02c920042708527426c55587a7bca4786087c209785e1248083bc08904e7581f2001ef7eda77a24d590d920a262a24109c42229273a980796e06c2945bcc4506410caed7ddb76944d9b5a86d2340bc8c2ca47511e52dc2f905f739047204e17aee312042bbc72f852d8904a0caf7bcdf7bcc7785e6918820421a58a657bdc624de4dbc4846ada91282109641087e1184375842113359cd0210be417c625b94a58b60fbc1af7c48cb1acfb868d8068b3a18626834c9b2a0e735084ef219f0218260a461096c849cd4c90cf90439244c7086128360f92e0ba102f0d0215d032308326dec236421ce481b5f41d35821482110866798031fc231846b58c59a0427b4d24894c6092410d0210bfd25f9f70855af211e44d1715021904210868844881a3d0f489a1086810a90841def1b2f647ecc842
        else
          if i < 8 then
            if i < 6 then
              0x42a3d032c0c3435cc9644810b3415444e1e873188210d0e19ce38086c1f7d4849529884969a510499d9cb82a478b65e90551cc89fa682ea69387932e2d05b8d9cc8320d03409c340b021a282c2b4340b1b219cc19368421b21906414b2521515f5dc97584323bb81a098432d943b953b5c66384652a1615962561dc318b2acb0218a5d20b5b175021e0421bb52d096ed3046312ef00c9c7c85112a1097043cc8541080889b4346948d690c10b5bc0120d21204338e11a62e90505425d40f318bcaf06a421e05ad42437fb5c60842a35b01321c4a673c085410c8366c1c42fc631d1c10c8c10a82150438c10d76ddc54a1c1841c2e28340f1a21382308a410878dc15c2563181042a18c631346b1ac4e5042dc15ae171a58f30dc0c41705ad72c4a085870e4410d1c6b60c208421a67395078101cc10f0210f0233983c650410f021308055f16c5842b0334774b39c9d99d6734080e1420a8b8614ba2f0bdef74dda7770214a5317ba418a030fc10d3b8284a621684210fdad28111815058c0a88d3ed4b8210842d297ed0ada54048685d318705f826ffbfe1f1f3eb0843270585314cd7043c0e4e1080884b4366dda5235a43042d6f004834846c086707540d03ae06410cb2c8e126499d4352e93512677021967393e5dc18c8e364820f18e0864160748862c40e821d25697246dc2d030b0d90acc90c83c0c2f0e2e0b0c88608e4208641219c1114a430642210c341241108860f072a0aeb5ac52f84c3fc8410f021c90d219086087cb118440fc2424a9c5939c5842b22cce1002cccb2a0e816297d7bc25e05e161f8443042a0002a0cc3201004084a0094222001255f9392c280ac863b931b96e638581087e5fb650fb6f231c2c084e5b1c2a3483e43caf49a41d0740084e6606cc29d4108746a07810482ac81537868608421f5ee9085415ded729e855944434ade3a505214a97be04348760a8c97c126505116b5a6230017da4f9182a68ccb844d19135e21cc191501904217c1a5913c512432084256fa6a94086a0421e043a9054150001604f20c80c80c2aa18330d000014213bc8d691ad7fd41a1b853d0d9906810c801484eda2d2422ce65043a0842300c6234821565c15208f63ca82682a0ce0ba11e3a268a5d343425749e929a0646b22885892608429495116b4a28c262d0681d04320864318c620843208793fe454fc8a8507f3a099930db490941d5d461332b14a8acaaf79484c10a6cfd07a0ca81087810c83a084a22021f5240d508041074650a6892103a5e42cdd6b1f1098c1091a82d6a02360656b12dc58d6332c691a94a60bf66092d6082d1098b58d4108740228602b342016ca2042418af75900005c8000cc542f4ba2f801814c58e949d29c5ea01a25298c5648c2805cfd69a20b8a174a414c5b35435144350c8a2f8a1881f02884
            else
              if i < 7 then
                0x10841bb21252a22008529296292a531086a10850b2000aaac885108b31dd2084218c5e953d118bd2c0e9c14a6387b03a08c254b0c10950c087412c1313420871d41a86280a82d385410c891506ac08741085288c2117a82944633842717b03a0c9a98bc214a228325ec8da25b15e16c5e68c5b1845e4d06d6d35af404d1695a8689a36dbc6698a72283570421c8421a8421a874700439525098a5267b021d084921cc98bc306bd2c08004d6728416215ad063a821a872108432086458a269495288b02150740084311043a085b11043508428590005540442880f2c863b809b20a8424c94412fb43d188d24320210c821906a10e421c9d410ab2760676c16ce21a810d2e2c5ef7162f7bdcb7b888608021a7c210cb41a04320a22dba1a56b4a3b95183b0393e82108681a043af0ce60d0340c841d164d28a5417c6118d6311dca0d421210863ba810c8292b637ba6117008100081bcf0445f10840860a4a96c6d7bdd374de2e000284c10989d482a1098e4ec0d0320e801684a84c20989d81c9f59506b9702e8bc5010b409684a8481b0826210e727120a8424c1084202ac445856b218140d009b21052a4c1900086992a05da6421a64b0060e821005a86992c0800d810da0800b18863113d680da218864328210d40001000000040d4042dcad05a14a52d044800010a0295a0f5e17bc1a020021b5bc3f5e9bbb441084210c2f78340b288800257400681a02d0b7b704ced6d2e8958421918e1084010868108434084320000700421086595658949d416002d19586084031880b1886431c210d834005a94042c080006b20528000794bf1fd62368340be8108646cc834085090beed83e04330257981926821d784458ce6f8421086ef695ad308210ac776bc4608632886468450bd18e450435084210000400004401e4904210d0212a245bdda700080006a02051242004096410d0a97a5f02a9e84a5f079596bb508010aa0b4a1604280d8adbb5e893696bbc00268214c834424297a12969596b240f83c7a087d413ee395c2105bcb5888108430a3de10800022821086a00ccaf69433b8676b7865084b7294671020f29405a0205a5ee004060036056bca5588810842041e41084340424708434084a1bc1ea0dda054cad54d656ad70528ac0006f68c6d18c626b035bdc2cb56ecf5821ad5a55810da340db810b219c12b5e18b4a54103709446895015a026245e15a0260a821ad021af0320e5d9c858108541915e571a81e0541d64298864101c207a0a83d03e28b8538bd7bdcaffc3e97fce20c9ca08ca939a59a043ccb8212c93178741424c12fda6395102fca528ca848641d6406698ed318ee50599ce759ce6a98c4a99b9254c4701a9c1413d67181c3d10949cce2a863331c10f021a64314e1596043ac9f21730d908528c2ad30e17051821c616608
              else
                0x94ddfd4431756312c62588c4f9e4b29e25380f178c070ef6fdc7633ac72894ee918861f4a5317e52988b10d0319aa13e4e7748dd8c46658f701acc77d4f23b9d2db7049409de897f584351548b22c8b1e9951c12fc9c67621e581ab2f1eb236d27326d1859114ebc9393c5124e6b27cc59e5dc84034ac463d5a8018870d742f8c4221dbfb0c44d07e2111bf209bffc04314a5d21cc10e456d1c41388350b2a6598286498b1ace470c221108639cb842d99ac804c140d23482e82562944018f6314ba0004802084c295081247a2ecaf816022790e2410393c8258de3191039644220c5048e4b68ea5941a31220b00a03663760018422ed060a088352c935a91e9232c8921002021c92abec4aa2cf1e9081480420dc0234b58356364a0d6d96b1e9ad48c4b27c82211a4d540b041ab821c25e0025b9ed2211222d726ac7d11cee409a4db4a0274623e5f5416076a19acf4443f48238c091ca4d209d92a64d68baf7e30261fa838c637681568fa1c357692fb6f624bf4bf2902cd6b7005b56300c20265c239dc319dd5092ba19dc160c67208242fcb6b6c5afcb433904ed94a591063413a1f9f22c8c75f93f5dd89bb587a190f9ab4adf95622209d20cf67937f48c40583eb1bb25c425592fa3ec06bd746b58a5561752ea2d27f6527cbec28c4f59eaedb5abe9cf63aeacd74eb3ac4b70c6218c6318f401ac625b8e773aabf9f7a5bbd2eaf35d1eadfaceda896e18bfa590c821072212424d7431088710484110ab421ff10483191bf19c6e00c9fa8d631ac90b0f4302c76fb2a35e86b22db6d2c62aece000780002400d40c0e8140f03504800021204262f0b00a0d4084996931c318bd3608740506ae00007004364c407086a108401d9509494b0444010843ef4222086a10850b20005854040c080810c7750000f0010a8210f0210878708421014051102105d6431c2a080318bc940f02037e302c2f78bfe829825888c019c210ae062a206fc3e25a1672303a110cb218e1842de6082166beb330c13096722821ab801081ec0e80a0d4210843c0802a08421ab02108740084202a5f10878f89697fc02b8188c0e821084000128882602e2c2158b5f58c20100e650421a80252a2c1d043a8140250435084210f0200a810ded418a84c084210e80008435086ff0d6de988800843f5ac8000421208c10840529505a5fe8bfff7f8d81d043ffa39e5d3eb591621a821086a00840312c0b103e30d46220017bffebf8c8b183e32082b07c4b2000000041ffc44000660801f08400f84010aaaba023458421084210843c3ba400c821d04323842a7a22f8c5af4b03a705b1445ad4a6383b03a0c8a57064608905421268a181d0432844ac0874432fe15ae4e3a835a04320a83a08799c8739ee439cd039ce781c8421080e00840f505810ea0f4d83a0851101d410d42
          else
            if i < 9 then
              0x5d008eb5b8956348668ba1191d50802348ce2888ebef5ab39d6bab9942bd2b49dd2ea5316b7bfb89254c49741090338f543d30b9eb2ddefb6bca4acba5a88ed2d6e31fc7f19ccd46c873210930ccb5acc7a040408000205bb81c04109f7bef622044f6ff673b76b390ce662c9908d023ba4108d623a80262ee27478a0a4268c4d58fa5c3638c0fe6108446d1b4a056b33987aa62d296276a1fffa1308262ca34b0eb6826dfe380987aeec993046432bd4218c1192cad136974548d05d2884ca15361da8204bb41304018c7118aa77048e1b992a308e21536bb90b5da1074ba93385168a2e4b8cd1f63f90d26730386b10db161621a887420e6416e2bb0461ae5c356b71185b5fad8ad8475ef6c5f052a08608237eb606c17ab5b56e5d16b595102b0950b28bb5250ad4b0aeed21edac1510cbdeb2d8a82bc6b2ea65d10a441edb424aed2124db8fa621ba6bf45f87457823b037d2295c4437c7da8981b0aa6b5875a0c3f2407bb096312ca16fc62a16d6151ac157b54a576af6a24c3b548ab4dfdbb2b6a26477dac77d36c5b8edb5176a6dc77daec4cdd6d0859ad6083b85e55a102d2a25608c84f9062401021006608403000778a4610fd3259803a40768193100e9f5c5311d96b80c4e3e9adfa47f330e24c08758cc7650062a13b4a462230cde8eb03446661dc1abcaf7e18560022d91f67e016b245a00040114bb008b006d62dfb761dbc317b7ed888690c52668025b2187d46c84370189d521bb139f653b99a4b341aa187f8c6cd1a41ae9a5dc986706a10d641a86b1911c1ac89b6eca226c421b182fca4b68da21b0daee735d108f2bc8724ba10d4210d721a90443e480fd48270042d0dc258c47110c02e1204bc66000e739dd200015666c8f0ba7080fd13a40b34006ffc0403e54341058da0f8886014051100d590c7056c511003f90462920b1960458ec33bb4318ce222c0b3b9655acdd905bf498ef2a109615ff3a1bd82cecd7fc621c20384ff5988e110ece9dde6fc4221c32f80000d98b12ce477fe303c62682cf1886318c4430ec7760a895b08b0a5d2c84d2da4229092b35ab188630e25258ba10848270076188a2e9c411b8631f643f806318d6b188d5ce6800ed9a00a0c8437b18c4433f702bf656180fc43043541142df87988c00f76c30cbdeedbb5906268f6d9c6739c763b8c3dfbd041ade11868dbecfde3c85c3d6b14cb2e36582070c0bde7a0c49072466741af8473baa719cee95bc2318683f86319e4108435d02cf2c8c47144516e0c8436295a421e8726c3401ca031c06221842349a2ac84c3446b60e5afb04b809829042108aba30800d8b706c605144603318d83762d184300c631adb88c7636b623113b2418c2689643303511835903e470aa1aadc718841086ba61c62288ff30ba330aa646d0231cd5ed472a8ea330b452
            else
              if i < 10 then
                0x8860bad28ca883484ba0b4bab0ac1f5b17ffb00ba9dca19eaea49a9f9914294c9718ee5114330d4ea74be424be728c98f8a533a69b251ab4c802a6d343004d00b3158a248ac3d1662288854d93698d23118e542406b2104379dab28c77a70a40b08425800266f1070a9adf89e0a4668b84c306502ca44173218e021958218119904921446328ce310fda480e2208b83a27a08b84c40631714425378fcb8100a988f182a287926f168000495096ca0989dd1c48b1682188e1a9a02e32a0b143525bc4006a0b0945b08360dbe0fd4c5f87e12f795efc4640e970d434a52a1297fcb847daf4811ffa1034150b2a4c00013847c0903df8014090010d6b5bf3b7e7025cd4b7e24253f48c42414484b9a8009b26fc028206efb7e71ad65110a54150d28fe54016dfcbee6fd103ac86a298003d298bc0f2c531b14168bf1201ecd02ce57b46d2bdaf4b5f837400380672bd084cac57a5f8334cc7b5e56971868db86960821acd4c12d6b5ad48805c37090e00db58ad410dd026d62b11d01ca96a4a903d20035292bd163140201cbf2960d6b5882b5a5b27ff2a447296106b5882c1166ad0d4aceea2b412a2de048a52a0ab046c528a45b46c54a620944a546bde5da12e9dc12f9a8f25adfd9bd39801080256fdafb1562204206fecb219d4298e9340ec59c653b28e4dac4348166bcedb13a57bd28198517ac8ca145440a926b5f4bb45df8e4594a121ac6f58cff68a9d1ac621a5f4115e67c97d7c250ebdeb5ae8c76807a00e0387e394a035ac64a05656917df408b250c7237d037c8615228f0a40410bdeb7d03082dfdba2f0843a0c42a2fd01487d1747d19854633525f4098ae50eac0312fff581743b9558c5e9d81810e9d4080c10dd0932061bdcb431dd2ce4a87deefab98fae378a18214211438695a1dcc924c7b8a143b9920e83a290d4152ac0ea59e87395043a7bf091c535732414a62e3d5d51417591d81d502d4120431d1b4150934926aec4344acd30b4749abbb12c4348070c9bb369966b52f7bca32c8d5da0a8424c70806f60c63a8ca41b06820ce820e46a04324460f61363db36c950051088cb5c86b3116312871d480026e5a892b3423464844ad2a2a2ef7693f218e5460577910b121c3411442232f729608254393843510c63111893519121e42a0e806086318c44a8c636182d694a821800001205800431c2d418c71d068944e390c683b46389c6360437118e6118c70002005c466962cb22a08dda51181119d74822d4a1d6bbd5715d16bbb214a2ef72ae0c5fd7f2c89a764906c2a02098010462096e311444749cc648c7001c63d48c5b243931d4001f878c6e959afb488e0b5ad790c00bd70312b61e1b668ea842710de20d218e81499bc5b6296183de18d1b3121030568f056b0446db0d25ad8692cd22e0d218f4ee70d6a4c7c392b83a
              else
                0xa8b590c7909da138d8d62221384618c6251e51c48ea03486824c691d8318c4099665b2f138626c91f597654c9319264d92668c0201652888b9ac863d12631d941884a1186318a87914528a2454625f848b110c52428ad28b0a90be018c7018a8762094110732519260a831b286000800008510085b48a2bccb611270bc9506b16d590c7d3243128f3b6b4f19e46a334318a922968c4262d6919a6dcada0800631806688a70c6e51a4e2284310886c884436494a10c32aa8c5508a25c66a2e8666b2452d6aa10ca1017a5ad7a58b4b508c61509229a8c942ecb5192369d21b95265046b893459992690d919996228c664a22245ae5c64ca3a68415a53648ccab3921a37bd9ad6d840c935715d449386e728c07584e9385a009ce1480e95056879702d04318a57a0a52169726b8491524030cd214842c0e8b80ecb86090825c214862750431186300c631e163128fcc9ca9478cc6499a76a8e741cb5416e68f0541578588d18df14b36378d9b1c110545b166ce182b4a8698d15caee85e116996ba35666ad71361c512cc658d6b13021ce73c01c07dd9313a6c04d8a5426d08262e55000497676394586c86600884410c22eac21954904a061a8a0ce74154e1728810bb631b95464845108860011850d4b1106318995a4804011047410431e461108691dc01b045124ce2b9c330a0b13a47a048c598cca0437b8208200a21130d82e0361926152d61b854096cf83ad6bd8c229df6b15c7a0090a10245950024177221669555d004a5425e57e3a0380af2bda54bf060e11f0100f7e1a020da8ffd7f2889f6b71f590d45548e9630d89cb17a1ed8e310393b400d263d0054c5f2008a242627036290a237bb40d4c4fd4dfa030108424003361f4b5bf2a1266b6f0094ad6dff0287f731dc10ff092e3b8e97020e0c8fb5ad47e29750f50812f4a51201c03395fbdc0bb7e0c1820c4aedad29504335a9288a5c25a510923aff106e10437429deca547407001e2d9e5b435a86a4cf6bded189ab39de2e940201ca5837fffed0d6b4bb094470fe108edbb5b56d6fd677514cce82222655600a3194555d5bb5b584a3b2b88d942d04b6509570006b8f76bb2a773ed63b86c3b0eea588235c61ad582deeec0c2f1c52bb66f08b20b1c0b052331b1528c60577bb130be2cba9e5d0a625498ee8c5e9680a5427ad4241f4451f4be97fb6e02fcc7bfcc681c8e603e38d18eca2f74e1a8fb926602032a1852a2c3a01a368990a7ca85dccc71ea0789ad1f40768cc300cf5a30070000701ead1746bd9880380ffda5854c8a9ab5281d0c54fee02306340000206c90dea2bad966dd95a5505218e54b52bade5d2122ba2c4bab08c6888c21903920b2ef475635252fc861f7e52c96dfacc312628adbab10e9163055bcba592c62adc52b4bb742d23637e86898258eb7190c54920d
      else
        if i < 16 then
          if i < 13 then
            if i < 12 then
              0xc6ddd3fab132dcff54c8a3ce6e060820e40000c0000470bb46b08462237edeb5f0a37f2fae65bf20d875bc58473bcef4fd3ed74db36f5ca3cc746ddcf1c1535f04000003000000006000003050f4e00038113f850f400d6058c18c261fbf6002280322c00f9003027e94b6e4581f081d4316439cfc000f2b40003cae820700010f1c00043c55640a0280061802a62f601da000a54c5ee002282952f60078c1498b44e0426107dac575b10b02d62bcda1a62fb26364c5fab2411b141687908421084c4ee019e9b462f4e9068bd31014a9645e7446c03d9097d9f605ac9469203152544526780112e811b20a0482d14580602411f14a80250929a0542605896d6b78c7728010970c0585a00018000a0400184e3c0317c5860b8288088a52989500c002bf0d1ef26c54453e5fa30728f4aa6298b00f4162c415094a50942530845ee5000001c686680f426107d9850150003c1103d3eb15e57944ff25e58462f478b67f8a97bcb013955444a88c5045222c4463022aae08c0846990aab4cf208662d4c6286c03010668c770421c6180010ac07bc521941084a5288e10c4ea756920f3e824086750339ee3f8fcc2a1c3b4207484d202ec1f1810ba1dd260308c451899f1339a5349a6638c442a08511254061298e231c4cf349a663850431887a483cab03c096330eeb371d29719c638421e5240115093477be189441086de2a2a0421e49410e26881c8811243108871c46b38c4524a8889b138a21139243288925e3139ad72250210f2acd67a00b8d2738c7570318c5e9600a5413400938e965f8fa5b8ffc6378e46520449210dc2d7f910831e0627924a66bc5411e4e14bc108927282222942c925651343188926698392a652b5f04118912d70233400a80139882d0c4416862209025684450b4511d441296238c6318a5c751d4e18e492b2cce5c7288a541d82318f320b86298e04a9782ab8ca48ea65231991837a9869880f3214ca4a64673139ce636230c1a4f398d0b9b386a480539d5490df334a29394c755007324ed896275723789ee222d3454a2f7a552289b38a1ea250737d2538c4b19c5e1271ccc846992650951576c1b7520a84ce6528d52551802dec85ce0c2a228850922da33b3e705ce3044ec4915a5116c5b4e306310c8a10a251941dc6853245411a84a5542aa859c0f1511854c92ca05539dc144212609c28318e528ad7b50561d2d454e8265c6abccc7b0c569ac7208424e3b59a8536b7926386de90a2cd2c0b12c16d692600a477284d7e09409380204f071307710ca51a2789d94904dc0456f612518c5e4934476c888398eb79194b46258de2f0938e50180601a220164337186d1b0c4e60bc84c380c221504424091808002402a4c13bc98619597b5909b0e92430c7d2e8e50d54000a5a016aa134c06318311402209a1d2e4114445e
            else
              0x1023fa4e13b8d409cc9904fdbdcc13842ee0559ce739a84215002108c694a46235021381ef52681381c0084339ba18801c821a410526398e8ba4e923012920a8042044926e91027729452004216b537680630920300da300c6d83d5768c46e8421704e00c033219c1721023450b0ae06248270842a700210c81372d0437421700010840417c031908311940084210840d2897f1882b110231806418420190635a4623532754a5f13cea50d43110021005414283a08b4a08863b9529b444a00546a1b7135a22754220c3819281084210a8d84a905425af239e53aa534b92542109295292a2540e0a5295a868a876b4a80854a6ba5f9c96e9b614274adfb5bf0860e04a5f1040dfb5f8b8963f806018c61085bfb956fc006a529e350d7380c44305a8a7421515118c665a2a87746f7708d7a18413a00575d08742881c8210b46668e2aa36176ce452d0458886d51c0b5856d1b4d411a77348c58b4e144c2734cad084e51960081605194ce2b68d1a0b46dc668ccad55e373525fb94a797e832ba05848546b46bb96f22b6e55957439dcb084210b566e840378c410855483977943eb8496d4169dedd7f5a86755147735bf1b7e2a7ff458421087e510966271601a221504270bb20024f268847e5047935263f3a1704a8974270a53081821384217042a0842e0e739500a7c12805e1f8801e31132d437e82504268883108992140480a9c00800081c31f44d008853b9e5c40f82c92e6a4ed861ab80fa31088fc402159c74081b712de311562214e9bde05294e701cfd280e7e956b3bb866b7ff11302110270b809974274fd2809f21704e00269c01fe93812309c2e314e540000201adc143f3e05c6c2018047010c630ae020008002ce0001276c0a797c0749ce9034a94ace93c010238c0426572a2497cc7f2cba4404e59748599e8df95485054852525084fc0a8bff965c0a8a848549e296a9fd1f4a1304c06139b39705413812855da5095a509519ca82721c0001508485ff49c27024610a8cdf972a0148452665404e02a148e21082b5b74211939e05997e8828af9fce8436073b7ff83d40011673960f5001099eff3966228105510d91160108401200000002400485421a77e110721cb82a9c090e33b9094c125a1ca7721283a523726085a0b2085cd208aa94154441cd2414d1a8870adad1d29490825986126c9cbb90210b5a49ac5d08421085b01cc6e5e03820b246842d7104f690f7420e46fdf01bb2ace3b02c1d74ae106a4a995d49bca901f5ad49eeb7116457c842ac9428f04094a458b99ce73934bbf1902bb8fb82083790421f91624de6569534248a12cc89862f08425dce447214ee18c611ac8affc617c15f58feb1842108561264055672742947514e551dc121d483a8ee2f4b90640d74ee308824084226c063701c4c14140348a01d4e6961
          else
            if i < 14 then
              0x6589dfbac85d0ce35408c8d94a8915ad308e0000a569a27475781bf3390b20ad5f2100139082146cfb2c30d288462d5e32965358c581acb26c0106964d5ac5d0a1d2e82a2303e611cb2e94e529fb0eb7b558d633ac7189c6b8be631043f198e098e2df8cf5334d37055f34467101b05a820681b07cbad8281003db88296b8842857d6b539410855fc622d71f18c1d4846158c2dea84cee4396a52ea413e2f68c40000a872e0e51e982e266012e822e0431e4a31e86390663d240750007390791504c50c4000007480073c8e6968539c6e361cd35e4d6b886001b18b887918f44a53190ee338a40888e3309a290c4210ceba2c0ba43e0facf272ba0fc5252a4c773df84c80b8389d181c60010223c4047560111d4501273d0cec906319288a1324874621128e5000e0000e037f0390bff94a539be4bdfbfa140448ae8590ce045f27a0f2ebfe715003184706be227bda619d63135bd788481d006a3defa0de512c976a3b2eac97910812102159c8bbacce570004c4e07a63d9452f919a9381f06989da01e93500fba4d2bb68d324e5b900d390dde00a542685414a84c909a1534901086def18c1e4e94a84b4052a13d6a021180707bc7011280094d185c212b4a7005bf019bf318d031c9c503ed024214240d8413138228bc9314de29ba506045372b6e2e5fb14151fba5064212df8cc84a6882a10980cc06a563e1c1f68428494a8883ed08509190bf404242dd0588163000001d3801c68388c0b188ea766a510800038000000e001c702c8690394110f7a5c86904201123425e47e740e000007500e71508ba0cbc2cc491527a1687960ae919090000e380a11180003ba10a5313b8217a178c19320210832d6b313a212404718010850518b1f7a16b71a9f149c44092071bb2301c84d025c3e58c36882e1a7a5170393a1289e5063ef83d6b710d1ba13149ca811ba029517890a111a82b8c826b624494468b4708b5a3813a0001dc07fadc910979817fdcad2a5b77b60be10c0700a89351f48d2f95005016107ffef472ed68c2347ca709421424af0defd2856882cfc302e80840d124e042112682e10bfe5f8d00200a5795002b5ef410ce426257a280e00e538a410a614a260891da8394e938a87448e2a03883dd27a481c015ab5b4e04a4844be246a49117400014a92b7ff4c60d8760b8f28701004b9452e10c008fa008610188030ad631764430be3188af6b687a1567ebe0315cf01b5a3a056b0c4b45845c024a2883e98fe2ba1222bb409888e02000143c44280a2110c10ac81080010d3802043420420fac86728a0084010a800004010854827c25010212b9ff137ef7e02b590d4e002a03e70990d404ba10b821701116c5b0698940842151af411ae32a6f730809994974a6252a2eabaae47dd3759a5d08554085dcc8021715f88c8082a109375afc
            else
              if i < 15 then
                0x415084b8a852aa3166b1285b1104b51056118c23138e94c5b1441e6540eaa8c422180579aa028f6638663a9822207ef78880028e670940539553a4e6519557046a52aa6e0aaa555c7725e6aa151aa9c12e0663f32700cb83994009228e001ff94c7a80084a493c1b8437cc940a24423e6238254272348ea058d0844d095a5295e16b198f20c9a7328c7515e513e277aa4e081e6749af4bb086e1e97478a03e224a4ce90dae338d289e2f8cc8e798415c0c4e55314bcaf2c540414a98a12b4d530225304c22f91c8a32ab221c7250d55371f37be66924847b5ef690dcabc449204f6889c2b45f7ec4f115a2219d9cd408735caa9042aae447213b4fc49c4cb04490d0204d47d12fb76d6a1ad2a1b26b50931d3874de918dd500cb519c6a3b8db718aa554e6524ce53aae31c1188b10aed688d711392410adc4089ad68c4221863938c5498e31a0c7004e59bca83482d7b9ad69c86908d101a525c9c6255fb53e462a52751d5511c631888e512b521e151ceb270400dc9ab6ccab29c86748c169da7118e3048c2abc2841cd1798e20b5e7119f2188460b4b5909e3314cb38c703806f5806d1be231139d0a08142629234a3299ca8b54489145998a5349d90b63134c95c8b24307e5c9326710ca5548230c62cd61336c9288c21190c2ca928a8503ae486190860954417c2b0ac631846271d3b2aa09ac9dd6c370712aee8e1841603aacbb86ca97076eec8c56fc0556ffb9eca584c681060b0933f8ab33117b5110861152f6c163aed0421966435edffcc6fc55f0ac4300cc3c986338c439e13b4a5c0361054276a756ae31e38980539ce2ea8308c6e10441263bf132b915014b133cb1d96682b80b85553dbeb07c10e24b0e2280a1b9caa8cee3d4eb71155554633ba582e26d415096e102495254951234d3bca1262a486c2768422698892546370d930542c8691c286cdbb9be51563702b518835a668d05c18f1889a31ec6d18db3c3db55806bc45e3113b91295538d5581d6aa91443d739aa9552544418c8aa9e1d19d6398ceb1888720c6b1988791d557641141a71797648c0a58be59064c728cad41a73decc6818e4ee54d31d550a0b3ffca204045a82506ee5287c86000239ec03fc46b88c4438c3ffc73ffc4475e4605bc6289c4318c6223b3c41638308b0000c40187592006222b97089511083a91c6c2da5a81d91d40b05464718e5a904b990e211326728c70894318c449146f53a404c5c06a4ca18c44304202cca20e1b06e2663824873a42514470bb052b4f3001a55944d9b5063cd6e74e6b74dd851f108489d098ce94d2a9ba5d463e451a2610b0bc630451c2108df1138a5127a4125a412c6e0f5c24bdad4f52758c463aff93ad675b955c90469a21b6b525464886cf2631c6318a505ba5243b083546230423d8ead31c737c8c731b6638da5342
              else
                0x4d2000a6280dd940660196b1a0cb1ca4e71aa7c8439ce72c05000050e00028e0a0442dd1785c8eaa867a1a2238e2200014774a58bd4543e6003de52be66a81517a4a84ce3349c005022f7c269f800542908415ef9a76f22a64398eaa9a267a6a02a0711889d700078cd3101c092a53199668002652a113f80bd0017c9837552aa5dc0a884f712a4a84423388c531ffe842fa7750a5412047c3614554372ca72d5e549deee18a99c769882718a37188ba03a67bda3654c4e5ace652a15d0ae0904367727887f0f89a0afc6defc100701c45425293ffe24a20f19dc67bdf8200bb00805c405b2f76511444300a23acee000074c5403d4eaa80b1ad5e2000a82aa28a80bb2944702e6344e152450b3b9047fc44790c14880511170590c159e737cc4e4bc05fcc860bcbf4c7e873e2f12aa12bc4e2944402460017f3208c546e684206741dc33c4e771064218203945b19de3140623b8282cce49ce6330f0582aa1d8cef19862580eb1b82b72ccb1ac33dadcf21b6f5adcb4ed7858b9da480029507548333380a23444c61463f28129d4690e47371319066d9ce44381f18a89ca01089dee8512412969333554a0e8290beb44e84e3bb95a6270252f8f64f4fde5915a70c07d3501189c94002f733e41041b06d127116e10b42721bbc0462f4d1e88c5e9921342a6920210f6def183c9d8c5e9680a5427a56a1bf8c4452c45079284434a8e948ff81b17a3e50905d6a4c96fd3f335bf4fcdf49e9c728193d109994b3c19088cc218c50a71e457128f1ba925012dbb5095b5ed3e0c02950d6a1d74392274921214824c5a858c23115c7577393c8193f6718ce4eea5c10cba971839718210fcc293506329c7a7c44fc5e4153248747f137e3a39410a53171e85109c25c1d43c86e39a8f1a686014a52e0c23d0b4084a8bbcb72a1d2ee1ad690d48ba928c63283af127444314661042821af118e0271d413be6494e6d8b444221b1824e97b55d4cff320a63129277fda489505794e443c62491ad4842bf991f3aa810ae8b93c68219a768cc2edff7582e20fd0defc476d0d778cd738ae8bde02822e23842529505edee91056541d4ee54257e2324150849ba52a125c23a02a0212a10549a44e8c42218a86fc07794bf87c1f788212c1a66b7e82c0a23fe2d6c11f8057f59dd4504299a62e84309304294c70a086652a3010a52d2353177c68ce6b99cf6728844321334be352a025444a12c4e10c1e5a98b9554aa52ab9cab25122101d4280a5245920242c6931dd2cf739c9908436b92b501f94553960510847729a952ab3db52491c7252a45554c1901ab21cd96bcd2465a6334e4e8724a801094372943e436446183e6115ad6ffe2344639ec03fc47f88c4438421914e6104a7164d923b99a20a6784b12a0ee5462e3bc9173c4f1042f7290846668416611888822a22
        else
          if i < 19 then
            if i < 17 then
              0x10b5a226e0d694432806318f18280a5b43002c0b0b4062373aa0b025b35153e4c73d481905961887148871791155b17061c8bacbae68586295012b42c3b8316a42c6c42c395a83be2529c219042c754210842101c302558412c64aad8b212a638421087ad6082c6a02c140751b06b17c555b00312c1062d9ffc9805d4ee518f531cc7ac8a9744e67922631dca0853198266705810b1c1b0ecc706ca8dac277d8b5d9c4ec800011b62888bfac863b9a1619cdfad8407fa3108866fda10b0c020080258a55e0ab112c8c6168fb8863a8210842161aca219adfa8c163842939aa1740dc0942234a434da5114b118ba10842c3d789d8068346a77006080d83ab940000657a2c8846c97edca015084b8088b940010042a49544f6bdeca22419bad96431e42ab9ca390f571dceaaa406b669355244953129086c4c84240d53b2d13b82c7a21f83ec4a84287ee35b6e2f23a41b6f663b8868d8c7716ce33f7bb24cedd8a24da2711d8838364dee0674941b263212949da632701c603a52719b223ac65c8d2729b0b164c538c0200440100401042610a16b0432b57b1ec44b5a5f72db603884911ce518fd463132a5ee2edf5739469464d310ea9c8f5c627b82dd0c36736cc9531c20701d073db0ad5ce51ba10b079a9dc389c081d5ca06d04040863843b41370218e2219ca31de442a717b8262ccc7a98c531dca31cae508b38e30e73b0a254f523b7821df8062182555323a2774d4850880021082ce64c62075e02bc2095ec82001d4001c00000e6084075006319cd0fe08601440000ea4b8ca0126431c090008a0100319144384210fde2988a220dbf00da318c7f78c46ab0a8239f14c58772a400842163940b4a49749ac7280e02ecb449cc95a4e51fa16041229516b16c8958a0930a8b4230974ee00021080812b7ed29562205cb6fd8b218ea086c8b242d6fe4deb8ca0ce536cff25ac2c200221b7ec18ac221ad68118eb2c6e518040104408c2b1114d511b02056c31eb9e1a388a3aa9649b223a6c7e7084cc49636437ea3714d85e06a909ce50c527352b44aaec4c559344e6d5ca729ca1b9d5174e2114443543b10b7346cbb110dd1a8d2ac88ac2864919ad698950b449c61a4aa8316d441698ce52e35274f080833dbdb37b5a79b70d6b56d6bea469c9541c9dc42af56c8000de52776fdfde222c61dfde49264769c5511d47c1c5d421ff6b61f790afffd0d7ff0825433d9ca47e06a2ec8f084a796f63690ed1b46a54aa184daa9c8ee6b8ea1d4210ce050b6bb51c02134ad188440aa05514210b5ad29fa6ce727c84210b2b5513ae693b854c7d4c7135f6550cbb5339a4e94c4aa83da9142e8895a914268c59218447481b48364929ca4488068c44a924d1386dab942191ca9ec92729ca90d535905d1116490252f93ff2104e70880000037104af98d277
            else
              if i < 18 then
                0xcf671a6b1532490152431e4f959acb488a90a5022aaf51003656ac256af8377b1888849d46ea0a50022582806200d3aa48aa80cc04144dfd0622a3311262ac140511849d5051299b9b0421b46c110cd4a0652954bab1731cd8b58e401b00300d0a31dd9a488f2646c10ea29b26221b395104c18c40380fb4ef64931029205266df03c88ae8251254b532aa46008c221364a2168415197407da1854895200aac2d580056a80013682615581766a6053280001c0703500390b201cf56945561c42241a001d46ace49559256a85d85a442c87bb35452a64baab735b152e98adfd566230003080310a5d311429ac955104c456ac18c4a1808b18c6b1891b417632009f217e4533e32098bdb5bffaf7b9b5bb5dbbb6036a218e529444225298c9a22b5952a2406b4a2576112a242b089221a28b263245a5223468290dd4ed31026102b1458c90214b23554539cc728cc862aabb235b551068810c66ed4c2d583455881eca52b4a43016858f76da12982e4a912656a12d6a065295ad6a0d060d91915b59fe03296421d5b3f964c932039da6d9c1326d591935a392611695906b5b0175bfaec4c000631280397ea4f986a10ff51b0b2e8d4d6fd6b1acc69b25f18f6424c8b58cc25d41befc0007da3127e0fc1402554bef41b0441b9ad75a8175a82729cd7dfce6314fe25d4130027314eab015625cd7d6f7bd82d7504e6decdab40eac3ba495352bb4986b4840005800858160c21085860842c08585000e038020788360da29b203685ad641c21486c485ad08dad0442d6846cb3baaa9042c93582110c10b000380ef490a94c4b0b7da82dac569447804906220db2ceeaabb9ce734ce82160225b5931b14a5b5adb8bd04412acdc631792410164834a063b1057a64162d726adac25409681a03012d8343641a5b96d7021f8e0302cb22af318d83e238c5887acb803e307304a8421c7a86c10b38f4fd2879425d94af8b8210e1314ffff4d77f46f181471bc2228b14a8fdac549e5d4bf00c6126ab3814c5d84d784290dcb7e227211f8baa79058db12c4388522884433836ffec8b20920bdaf5be468bfe38c1ef37de37fcd2757a163042218216042027ed6b08815c3ec21aa060421604a9b1dc6af0a221a277040741c3141dd50089508441d9762219810b03679ed67e081c2370d90052238010000114a2e00585880280c5b86ed0dfc421e398b088690432b45e22058162309c24a8495252a0d20b0624c80320b8b20e4063c9292d8b58f86a85803859f6b6c931c759557591dc01820360ea60406c1d4c02991bd988c859f12381110422d989208008008a544b68499af2540d254e0790e68caae02df521bff0042118e43c3f0378c4663d923059068e2474442834c4a842c80cae954000584e00c631ac6221be26160d6a6b213ac3688801bacb18dcb188210d86
              else
                0xafc21e5460182951083cb803ca587de547c09825e90ad297bdf8c240942709815004c208825f88d58a900003a6298809195580381ef4c5ef4ee498a625434f16b4f169def3c53503defab5b0da4c849de57a5084250803df1781f08a76c4c5a93262dd800d6c5bb4b0096a2cd29509b35ad6a1ad459b66c1b0820a931e31a94a90476d46d0d8a36d2a189d94bb925296b5252c528d8e3ba9505695114436c2b4ad696cd695a58c771688094c529b5ad08ed6cb2c162ee1542225482d6b590591dcaee6a0917007950402007295054124091444424101ac68002288125dab0af454a5110463ece466cb6296c6b40b631e451306310e29117644a53b7da317ef6f4042bb6e317c2d5b3e317925d700e108e0d422a00102b6fcb56b6ad000bf281a5110c71ff631c0c495a5d10483d9765108855ecad2fe02090c0902402c18092d7006d9204a5f9321f9325d3b954ca80943e0f4c4b20162f7c80f2ac604246503e5d73caf7e2324150849ba52a1254e11d01c05781ad83ca97e0d227462110d8249f868f02e8c6321b08f80807bf0d010ad47c632889f6b71f590d450109021313a126998ef2394f118c724a99294a82490d2180e6c1ad6c4940268e95d284c5cd234a67000ba5ef0a5ef769145151d41d0259d0a54d057bb86311be8a0c4312528fad6b32d2b5d247eb509045a8495286f6913b8b21f61d1f46d1d1ca084a83e4d218647374054346149d27417090adca48e460c62d820c438ca53ca4b81c865c0f2388a7c1c9f096454fcf05bc86eb644e88e2110c7149c72486919e5d18472974e608245095fd038184b4a94c42013b0dc20a53131083c4f73805c0ba10a5b083cb04b5ad7a12d7fd3f2a44e0b6100ad0f7be010a52b72a8ca81090213198a87424d331cc720c442889490c3329d2861aa303de8aa0a8d9c50821156290fda580b1505410a82144210c481914e9000601aa210c649a629b0aa318c4a1546318a764a6492b01018d63518bbb1652195831986b1a8eee92ac1d6ac53a5624b2c108a2229dd8b6495566d4292856cdb3485524935532b2309830006316d0c648a0296422944318c63189470a76ada765ad552835e41ec8a2d58362c6a408e2b2108295359a0495a60f91bb9ab115ab0622304210c6453c938c144894a58beaf4d5f5647717918f10c6222aacab14f1306f116b362ab5ab033dee7329a6f36e6c5c0c8340e494612245f2945af68d9500000418e639c4238c631114f2558f68ab56556c2484210c645095212aa3418ed19c4c456ac908e3189432d6ac19d63998e718c6208ead5d76d2ab70794455dabfb4aac5b17566ed56358c6c0e31356312d671289d714493a9d5054865484318c4aab0c26484618c6250d8b1ec53b44ac34e62974e130406c8d8b1a96c2286b62e6394e4094992e98ee108a221a4531d1b9
          else
            if i < 20 then
              0x847018881185a9187cd58c5908b331bf0318421249e1093390806100ec000e7600e761889e941615ac23d386e1c84d9da7698461b58adf29cc15bde1174d18b3008d59aadab28d4db0daf7f9afc0db61bf2ab06025e5ce563cc0845812eb9cc9f691e5acadcfc61a3c8c5994b3a92f365c15976676b5b2318d62b33d0d644b508be10ecbaaab9cc9b62e2d92af4f6aec3989ad62c8b71f4e93fc313d72c60523ace55ed47d35ab3b56e2897e50aab82fda38ec07bd2e545e2739ca272ac9001861a4991992205046109232abce814169009836207812929620020b1425204a40b085282810942510845ee517052e0502e0443040f03ca84bf054252f295014c0a57bf061a25d03c0003c094c40003c082a000382207943f2a0002c4a8295252ad23001223a0a542510894bf295007a5298a56d417ed441bf82606effe6345714461149dcaab22753d4f511884dac9b2ec4549dd3b8e772a4751a387e0ca975917b8018bc91321ee54a27841c4548000b5134c11271fac084ad4ccc9349265000d2950482e0431ec52a8af88a649114c48cea919463aa4a548a86cd739b48c1358561c4d2282d6b66438420989655c8b282dabb360d2a89d771382a531c1718c4cb846308c4618c42763ca4e689ce6b9d8928ec8a0cc3858529cc00a90c3cba090c62245082481218891188448aa5d63d097288e2390e7388aec8016b8ca010046888b5ac863b033b4e6c348669362d6c48a6e2d8990d18880b2ae489416d84cc4e84252a1abe90445084d188443089d0cedd104440844a11063188c7e5699ce73c000072a771b152f8a5e97ecc48c5e94a6287a4ef4c76c8ed364a2082a627d96296253146d168ecacdb01f2a0b08a2c9024b64ee0c48125458a8495313b9542c5f52a1fb8bd097c4b17d591da580300068ed2945b7648109880004162841625425ee020b1aec3b2ee29b2c354561b456bb4c2d83d3e82a2af2eec8ab1f565a058213b796c5c5905c14b8440bbb604430428796c5c59167c0afb21260153b4bc0f4153b2a515b1caf7e0c0013652888b85964351520c6f74ba518b6ed6992e05da8238c00429783af222833196122e0b2105a369a4200d738362d80a87654c6390431088a750158e131a4ef89c2f805e713d4a84ef02251d4ad5c5ad68a604a63a0b1a908431d4e0631122821b385810aae51e810a23b324ee23de843de4c1a261001031283108958ac1525c743baac23c841500020004b5de54008e1a5ec45d36a0888211efb95ef821c5421e5294447ae8b83dee7e217590ca974001a138000894a6387d4698bc052a1fb738b889c004162978018014b043eac084154c5f8054257bf1100d26782317a71f18d004a009fc207c26350036e002a0794bb88d1105531a83684c4fb794a84980000360dc1f084224704287bf0313d087e3f02e0
            else
              if i < 21 then
                0xed6b587a4446832539198764a92b49aae01622d44431142b58b5b1ac6208fc358f435ac4e3c8c43882318844749ec256c9810e67909132c8c70000996652e2b39ce7828903a8c4b58dd8c1bea34135c246b11d92d6722cc8ee0884a65ac5637459f9cd6b895c08895ac651904217b0491801201436da59cb95509339c082226722cd73931fa521f0dc377261bb917d82110da5000110b0cf8c4d421cc0470e80fff1316312d6b628f5dad0c9024c64ba77042021400aa8ab6015f5888b40148590c7d673cca5e959865330b0d81958322cd21a54e1a3611b85e12cd32cd696d66b46d296def48a4693181c88b9e3c986138590928352e08b386964594acb6b6c5968b26b70d5889368dadc49859286d6e119ce67ec0b0b4630b5caa8f35a8cfb02c2edec616b9631e77bd04624845a4b261ab0b5a51117f590ccb19c7ee58923ba35f6423b99a721c2ee9cc807ab88fde33aa70019fb37ee1604ce8c0cc748682f0b668e8218a5148a680d9a2159a6f523eb34271c2001a45668631ba40374acd0c63718056686918dd240891239116b624416286c48e67b4ef35b1437c868ddec44a2a90c28908334a0b2158cd0d63911dd0c6c96a2247762833ad03112e4b85af2083010522c85e2159a18fc477462ee0ab0096b1f7c22182524072b7972f0fac90d906316c82596833416e31a2afa482c7d06180c758c0359a31d59cb8e831800902b9382aaaad9a3b81201ecb39000a8c44b2c67338124275e620074e8e2f10ee2aebab0f531cceb1ac733b8c538ce771800ada06b4742f0c4312cb0123cb808c47001580c63010412d90cf58ba80c6450421a96032a04b83de57f9f83d8e73c1c079ce77b3c7710d20c82196b2e5c8810d42b1c8810d4020680f9004000d6197b12110c00c8a3d38e6006473adc4006410c8b08488508421900320042c968ce6d982b484b0851220ce03acec19e433b94318cee70d8d1916b1a821a846a1a87651d6baad55594ee7ae0a61162806c2692c25d88458f46ce7b9314810c8cb9407090c723980c6a94463e6592873333488c5e9126507999a7b1837b06cd6724a8080010a5458b0113c545bde590d209441969630c8ad6cc43310efd0cfe18bc7ddac59c0e10b57a59d625acef12fcb0c88608542288e1904258c3cb946c33c7d2120e67999a59cd063ccc89e02f2d060c88e28843b6b5614ca16b24c0300c5cd8cb2d7a0900c289845b35848c8cd02b9ce5c1204230924004870093441c343269cc0485e18df21048d5134008495940412390b18481506a12642b692707ac896d9b363653d3fcdf2c9e78fcf2956e791e525a5b2a5ed6b48e167260842124b2758caf14b431c0246c0826498c98d82d3dafc11af4b88c694421a9a372d636156a5b96a195cb6c0936690e48c8c66ac86d87ace559005e464c720042d79055
              else
                0x86d651cfe5f8c5342d095b347e95caaef7826e28e9cc3318f5000a631cc601a0631ebd6480d6944707d6772aac7e252eaaa00006a02d6a255c002de5d8a5facab204a55ea99a0250f87d310162f5be407940848c0f975ca600604020ac45184124b9bf0080e208020854bacd20a697507c3ca8ec9e58bca57bca6ec8a221a2df83ff324e86bdad4fcc06b4b10001fffcc4725317e012024af2c56fc262f7a452048122a1efc08a804a0f4c1d8c3d784c7187af109758ad58b6f18e0901168dbcc8a52f2b12c66a409150904bd207a0d21504f4bd22f9b1690ec2dbcc2a58cd162c8c3cc66a103940065a3a975c0380a040c00483ff1b7e9b00a56a16dfd8bef801f28886394a56ffe5fc520b03e0b68402a4906c40bfd9256dbffffe061300d6b61fb3416e818c00c40603eb601bd0301d0323f3300df899a3b955cb0521487d94baa66992e8c92288969105d2305d18863229dad4ba290c43ee843e8c6251c06000de14922ea7a31287d0244392c6be8c02411461c87de8d4b821431213252ec3e81806006c668c7767599b5bffcc6a9fc7358d905265f6c1ab529625b0eed00fe6905d2ccb340000275a3208abeb66ab427e92dbf510c74ce7088e4dd594268fb32917384cc34967380cc252d8cec9806298c5b12b5e8eeaf0b14f447ca9c93b5847a085b59ad6d85d174631105d0fc6208c561914e297a5014561887f1ac6318947032226119a2ca4cec982d499d9307dcb07d6694e1800a31dc101c07288ea52d677559c001ad1881d29e0e045c20f2aa6673d667857183c3c5f801f005b93c000007fe31e43ef7483f045efe11c1084ad31c186e0df6b618393ac6e05d0725cc707d317102171020786010230102de08a220c5fc2d6433155d984f8856664821e760fdd8922976c9585b1a04c26c8964bbb06c646486c64ba1e38201d4510fe20d87ec9740728b76444e4b21ef7b081e00f112421e30070f1e964aa57ec8cb3041e187660a403cad61124f288625eec2b0e56b15b6699010843ce88a22000601c052a13cb7c86b0bfbb22d6b12320fe210fe5bfcbff34aa230c12e09228eca416fe66d65296c8ce800027e49f937568cbfda5804b45f492a52a1241b02d2d929e3582fafec6ee4d675ab67d1f8358431cb1dbecf448adb145d64bac91ecf10f6710f6538867400031bca514acdb36cd38acfb487bb20004a0e62eed2b4a5695ac310000135766bdac7a1afb57bf18aa32887558eab3b2c587ec7b1c410f1cad47130a300c0511c4cf2c170599c384c61846267965ed3a9dd0e5314e4ca38725c9c2b3a9cc437edfa10a4b188014806408ad66d64be2f67acc8f88a18c448f8a220970d404b5bc8aaba426334a9026c2cec8f461e7960224c4c6680c98f636298a66a4eea19a31ea12a104306639e8c7700918123bb253629b48414a9b2
    else
      if i < 33 then
        if i < 27 then
          if i < 24 then
            if i < 23 then
              0x7f87fa0a52f0eb40103778621117c42570faf8222f8b5e9861d882e7c080f081e13efb2311b44a827ecbb5adf2705f00c701889f42236b2fff333f15f080380fc380e03acf01fe251c3f019f8ce1dda58f9f0257f19bffb03e31041f58befb0236001e62b05fb7c5c0151c67c78f88c08259f1fc0b1b16310b8b12f9cfc1965f3ece09ef7dbe3459843b8161ff16b7c5ffb3ff1587f633ee208c1e0fe000c030006107c601ac061fe16f8c5a5564fcbf9f3970912aae3b0637335c7b92a71129c2aa5218f8554aa555c2c09f351cce2719a8c4a99bd332ce334cf73da513841313b993dc633338e329667002077335110c6271d43d38e48c48773ce2288eb5886772ab57888c03167a9d9a001162194943de45192235906214a549a2b22aa30300c0300061ea7125e513200630553a8423aceba9e6b669dcecb20000052a62f058b1780008d909842d17b800c22252a1200010f4462f43ca87fde82e000020afc240909f000000f4c531c0210431559295b4a1052a6209a62f795009bc138be7b7011141e7184f69015312bd1141caa4ce0f9cf6e601e54be602a273db92484e739cf6f7950f4966520260025e9c14139bd2f4a66004c132a208c62692a1efc2aa6081f07cc009cf67700859be73d9044d95e5224bb79770425ee015db797ef100002bf1b2cc0f1102f980139cf68de1e006f7b590cc974314a5b13b6313d5c541308235a96b85d0b47d23aaa620a849b086a4cd415099250d049ad49ba5437e03813f4c40001ca801ca30150d6ac0511da94c7f0875677554c0a22f3324d4c62f4b5e6639706b08603f0d332306c8d08b584e94493c532e9f1f6c8f8311914225dc370d12cc624baf7bf057e0627c65d10c2d4c60f80ff01899556b99ce7e771ceeab1ceab35cce87531ca43319a3f184ab38b6132c8319520f83af38cd3bb9922b56383573aace0c5920bde791cab47cf23922488d031dcaa810939926ab00060d56729233bd2c80cc002e0caeb82633476688a110ce50eaa31f892a6294c58772186380af42d7b3b1ca2950430049c4f073567b49815262a638886290867e108289c019b0b21b0a590f567000e2bfc10384394a821b06398e0072a54394ec4e1f7284436166aefee2fdc8ffdca243e625486219cac25dff91ca254ecd08bb219cca98ac6158cd39424b2c220c7360b484ba04c25253395854e631a6cbd786efbb0a35785f0ac9854ce2f8a2aa7db4a56e371441388e5287ef549c0300cffc7bd8d891b0acd180c88b089f083d8c4460191729c5e39df53358e631c230b177d048adccd00054706e357d64f0c002fe433adffe10b710c0f888e07f0e11750826034d89c02d8cd7b9c580865305163800033800300c0000c030a84237c9e370f961f86e25fd4459c0a52898318ca29e39047c651018b70a0350a6be6dcac2b9
            else
              0xa8000058950549523000a23fd052a128844a52a00f695094a5316b5258c62800008fc1bf82606ffe315fd3181dcaab34004709c08484c406c14b322106445052563b06d33da5288e0b89a12224f65def7bc00a54a0184800886e2794700300d1c4f1b9ec062ed3b2c4a8c25c931c18c20b3800a588113c2105444118c122c16312c51089eb2eb02001c0f9b633680fd420a84c407ac5f30252f9c6334c4007ca229822968007ea1f3281e84fca7040a751928880ff544c2500a84a4a52a220000f58cdb19a6718cdbd8c66d837f08cc95025ad4a3ad6a000011a9ffd22dfdad9fe50414863fd43f94a99823d1466d9a26deb67ffcc552ce736cd1083665e95098a2081a9299cd099ce6534a6d29542994b32abea87e62a9064335bd68f63eb55512e4046e008c96044c08dcf694c53bda63298220d826002229582526ae334ce409ae5d3b99aa034042664a981318088c15334c4130001304ca4c1d624622fc3ce54bf0f79f0aaea54e81bd47da3ea08e6b563eb4ee5686550d4320cc76cbe37252e6b64e895c20007072800737ff2b92e5fd3f72812c6318c4d334024b8c609442525ca500265084a539afa7d52a050009d241f2e93af7a03a001a4f9a02905e68000416142a00068beb219720793780bd14c0520781e900172afe09481290212e9dca000ea0008002c620152d02466079a0d0c0d0506930806079a0280c20101a9001a18c49d6800199471884a1986258f52024c310dab190033356300c4612d6b1a80d219ab1ac400184232fe0b917a90005d7c7f1901f1aff158240d2f43128eeab33971d40316c1410cef8fe319987ac58c4994c3098b5c58aaeb9f0879af84010f0c10f038c714608084e0c8298d5c5a10b5f0819f18be10daafc3f0184430bfe10887ab38f721e4d627e569e6f87ee1b9ce51b8531f8ed47e7e674ed08ee07ff8e38e32bb46562681688b1089f1103f039da769c672b8ca843f03dff1380e39e0e569810fc007000073cec2c5ec415362fd8c5bc4e5beccfc11fface87b1cad72b841c423fd424fc8a71084761c25adca6708a67d09b592a3284851be8510ca22546607e10fc47f8c4318984810845908bfaccae5741029805040051dc0fa8cf41b43d03e737020028c10000a73331325f1c6be001507003c849dcbf9f062bcff33d00c45e031340288ff180023ad6b3bb8c01c31d078cf8c7a3078c1585f27cda380efb7c5612e04d183c88ac82585f28b9f18896f9e1036be0fffe021cccf149f8fcc2d7fe221c5c003df295067fcab38ce667c003fbff412033ffff5a08b59d86296df170af670562fca5817825fc5f4d8ecb58a8ffedf78b9fe3382830a54b0e57fc4b40d96f94a2e7f8cb7d8ce7ffc673eb8078c3e9ca0e09f2701ef9c6739c6771980f7d29d7f89c93ff1e99cfa21f5ad7a20f5a3957ae3f5c0
          else
            if i < 25 then
              0x7a10f910c58b4a769dcb5ac624b63f081a96a1691f464316302c9e54c40f69c497a5a06c4105b47d02128785a8783e32252958cd16c5a72a4ed824e20b449fb5a01043f17c454c7f15c607700086c3e00008f281ed83480ec1a10800408480037a57fc620125007d0b225a95995cab33ac8105295272ce335ecc43a1044a630410fd001282cf652a0e06b50b9c920982732a0136e4a56a1139a67b3a6697b5b95576811e0f6ab641c0a743f682edfbdbe4688d1b14b726cda9924622a1309ce08189a56c5292b76d11fae04a2f88fae028056c4ae02b396a324fbe2948c4e015a412d632b47f8e4806c223f8a312394d68f2d7bfed6b60e03cef93d0e55799624a9890a542104338f2425e5238c978d4a398137ad5341cce06d0aa90c4244864c7648c5c7975514a1119a6698be608962989dd2c8279da220994138810374ba99ed28891d2724c918cd28e30dc362aaa5233240b349c54360d6b5c4361bb88412dca236a22d435a5713a83494434ff514c66977e95f7ab1927521a492a5b16c7e3535299aa23104312c662acd3508c8d6a4624896332e452aab08d64b94a716afe09024d5d64b92412fca2b96e3292fae3f148d97734a20474caf89444c888d145f12ac602cf643c0a771a4b4c95b18cf5abe0491ba0000bb83e1879762218131100900218c0e0234a627be720144e048a574daf0427b81c009bd0b29500def738488619640da5299012590800c41ef2167b03c1b2901b2830f24860981e45124098273280a540210c610721bbff82530604430005020a4290d211812110c380cd01036758c0f01e6b30002588d2e81f8de0522352aae5cfc6c5226da92481b4bf12174489ab6840c0815540164e0139a018c401c06e58c5350dc2218009026f7a0000026f7e31303e089740498305400049830200080020b083c000100fc00850104003f1018300c4c1810000013b314872015c292c6be80805c1b210cad049e2e800307c6220c0086070100ad18073001ef688076a960189643736424be300152001298bf1202ba0000094c5f8501405263804c0e4fc00426652a22f9026d34c86002724c5bf000124a12d295113b8086a4082b5389cdad9b500534a09a0006a1289ce6844d302cd316e0fd4bc188831d421e003a405008822d0989dc533c00025313ba408e1b14022d6b4a5460fd690098362003c004a4a588000415bf4812904129414084a1288422f728a9399c341045110d24b4a32b5f8374c9399f82a5f1f88458a23840802445328352f001ef6c5cfc350d1e25869dd0c09a9335f82e220015ef8b5b08360d83cb12752f6a50fc7def7bfefc4809462184bcbf4bdff027ef2bd252a52f797ff4c0ae301ed03c05425afc00a84a52f194a802605f95efc180003c689740f0000f8a0094a6200000f00000417e800c0038220797e98fc
            else
              if i < 26 then
                0xda109417715300e03d047462f03c60898ee502a32880031a2ac21063910e72a22c2b13426684c40924d2928a3d2b94050c422386a003117a1ef1917f07d738c5e058fb567345410052a12e500f15013332111a926604cd19d59549526525454953349ba784d42296b59888a14eac2c04a8aa0988ba9594a9008aa3bb80da4a58eea5d96dbd9528209368422e3a8002d9382a7684bad8728c02009b0604442d76590c7e0011424a537ec2afeb5ac6abab38710905426a2ad585ab06288a36044a75c4717c5ef5c044e15e4646368959bb45fc2a10432386389952576c154ec20c6318e164c46918b8a701cb2b8e651442218e378e02201c7208a57884430149def6b53c18d971b3998000d954262eda7187430931d4fb21983904f22de32bc5020845238db3e2c5de303b636cc18e873ed83bf06228008d46c111c0620ce508d1530112894098ca2310e00008000080c2d98994ef20800183631108419c640020a8620458c10801e411b9dd5259f82a8399f8054098813138371414a83950f7e00041411381e57bd2fc3ca03b9e84a1383b8ee4e110c476c5262540311c4c057a008795c03c5ee72aac047134c623425e9c03052c50906313426063b2b89c4e0a803086000a9c000ce704a713c6269454ece6a40a82a9338154c5e88c4a83e1352c4153c4e774227c46ac0000982760deec4300e0002c52fc49000004c7698eec04ac3b02447aeec78a0a23d8af316c83a4004ec1bdeed5dd770def76446c93ba4a426208a309998f5c4c0e99eac89f002c4b331eac055243567328269355871d598414870d6ac463104e31621cdc020053c76823a208037b63940990c572aa5c6e38a82388c715501084b9d39b964ab1022a12e9d5857285b60c6318886b2715d89084152510129840acc54767291623aacad59b624620eec076376de00e4c1ce7614638401001c0ddadb218e070007298f6296298a4e2000002822f2bec38ec09dac4e0d8a2398114c465dd8b67d900704050037b2c10089e2384223100007c51b5d5368d8f1ded3072b92d77340b00004d099cd0989d2873b08e955398c259926e31c189c4a9824c000278998f2010218950b086047000ae01082a126020a84980fc170541940420a849800085e8290b32a0d203da52a22a028136b5313bdb120000029c979512521339a5af9a5e53a26923e4e4624a3bdb83e1a09bdad6950d080b343d0d7e2081a205990c97bda48bd2529109c25e4345e88a6098b5e3934af7a609085ef0346d6c8b12a0b17bda5734ad8897f0822019000035b10000f69602fb5606b6245752f4952f0850978c62300124452096240001efc600d88c0b1ad6301711975432b4864ad318c8e41412d8a0a8309a7290c97bdef1c9a239905415ad6a5b1fadab8347d714a48a12688703908e73b9e56b4edfb4e8434a4
              else
                0xc66aae086aa0cc86d78c472882f10ca1088f510ce0100027840214a222d6b590d5a7320c2685cd38a6089405011a10e2c0c422719a01c09016c5fa0004b2febc3e0016dfff2ec000a0f9400f944431ee0000bfb17e3fc09eb83d7b02f105ef6e0809003e5fd9094a069002c5f83f0120860001700120002f7668002592205805bdd96b260081008fd816058620100cbfcba043f0112e005ff60586431dcaae7f9a3987cb19aa7158a018c4599452318b4e6c653871128f0514351e9c62e9472a945105ccd04a553830028e5286350f8cd5726290e2a60a6e130821be3c0c0ee18f5602afa19800555cb71863d7e4651840b042255c54c4e58d69c2e015a14462e0a0dd0000011129015e2308ad29cd9694a5386f8e80a0e98a70c8388423b883210c9421053bc625800f1b9745845781aeba5cb45dd7cab15a705415042153b415042151c06000c10a91a40edf9dd043042a5fe1f1feeb98e6c0301f633463b90e2042a6680c34d6620cd4199476056b510630846100c6a66b39a826843c8c8c6c221516550034b1e28aed3b129c9c6918ce9c9cca8a5c620007c2950b80c8529afcbdd6b51c145d214246629d1625ae6be334e01c07bbd200015a0000ae17d498000382e72a14958007e180a180e601800013d4200e6514045ac865111f2d904d539750000217e5012f0026c58104042ad3e7ed3ffeebf738a218f6f5edea1bc8f228a45916d13caa72c9b4e85d261448c631ae8345383a22e365ca644d145a288a3356424544aafab5e30170601281f88ee3bf0b021a235088521a065c4931c3f0fc4699ce7098cc205000a0014d0014001809b340a696086a80a020c6001404d9a5c00b00280b5280d4e9c3bb200325d00180038af401007020f841ca97410c0122900129ac1384ba7654a2228d83aab2e81405150a5c20aaba519a50684d298b4ee00c492ba0b729ca424c5d89d3514bb40d2688e23015ca5294a84318562b23f4c222baaab80ae815d181aa22305574c050140ffca432804014aa194a222d4b21aacd5380f8339d67e1f8021fe7ffc801f0e73cf80c6390030b95cd54061016b3f34000131c1d40547e4fc55f110e00080208c410705807c60fcf8226aac9043f0280a087ff415265243f11629c7c41fe31f13c2100501faaba6700a02821e18264079f423e5000e15ffff847ff3bb4a417841f09f22f9c369110f3e8094bc884bc26a31e107c27c0739cff2c3f031dda02063d021f1bc5a0151f583ebd715564b3a01c189cc6c30de46599f610ca9fd8c7cd961b8c1f8d85733ec159e2b09c077ddffac0b73155d4b852be388bd380a51886131a953b8bf69302a07a1fb4bd2fd99cf46025c20ae794a543c00000a87950883c1f862ac5079f0f3e10f3e10ffe7ab980380e10ad75fd8863850859f95a9f873d58e56a59ee69f2a10930
        else
          if i < 30 then
            if i < 28 then
              0x7c00b31746018207d8966afff83fff8d3f4b28b4c1254ae1f827f6fdc8b80e16fe7e300ee3b7e99f0c8517fe528be521809fffff1a6e6f908bb2d6320c9e1ae2b02febfc3f760efea7c69f94c9b106b1297a5d97f1f87907c00f843fe80009703f087e14cd29b18e1997733876b3b1daa7031411c188e3c72aba0540001e7b523653bb540515125422d8c42269f01c5552aaa8d989a0010aaaaafa8942a8c6318b54e33e1087e1f835c0034ae7c21f83fff98c7518e7555c0d3021fffff4c60bffceea80e0387e0fa021ffcc0fffe31240902fe6a9c3f07fff1043f11d6b8acf57298100401f8001f8fe1088ce00cc300c62aa99ae0000d010f704eb1fd55602ae28267ababb4b9c57554c084ffd043f0683f01d23f8429f841bddab6fc169f98ec5ffe20108427cab5fe0221aacfad7f3b95a0fc21087ee0843f08400380e027c44d2c86a80ecfd4c001c21f87e82406739d63a981501cc43fc443d407afc403817fafff57bff05fd7fa9fe45e8cc4d7f5d1bfaffcc23113a35580268620009562f4318804ab17afb11f5fd95668863fea31935ff890421884a92a666fe1ffeb50577b16bfff917587f46a8bfa256b5aec46f8ea2a8ebfffc75f988260084217de1888221b75b02dab6bf65a560f784bfffe1ffd61f9dcae5332efc00a82a000003428157308639c46318e4600000314e0280c700004a5e60300024187044ec00c652a0e76000a7540821f052a8d552a6ad914a2aaa6525ef01caf2e0c0501f38c633391c221cef3bdca3000a9c4401ad4a516189fc43312a75d5400000731d4a28aa03894aa80caa880001ca749d07a9ea8f9d40300ea1aaa01100648c0006d2239de910c62389e21926099673d9ce318c0f1bc4652aaa32aaa555554c0d5daff552c8b3294aaaf6bd98ee66a9c9116061d42308c7a90c3300c319d8e00127038457a549c20088114600006000c0c0108400c5c20001a10fc430832aa0014a84c40706d099820418064415292a506280009c53128225488e003994d713899302424c7022733a0c418cd3426658184a21eac4211100b1374502814058395566a80018001ad4b312a035846d0d68310423101319146154631888c10002a8c42188c8190ee02273d27c0992c028aa0b7b5eb78902a6b622a73f7ac001613df940d801b980a2218e02000555404112c300275f281b809043016b600a02aaa000180db051b24038021500010130169a27380c1b502202a583b0ed0201151959a3ba9c97c21f8421fffa10fc210ff39084210843f0fc09298e0000d642570498ee13345024a8601236683f55681fa0a5425914899a0fdc10c0823d4ccd45f17cdd50193382627704004e05303c440836bdac866010f29dcb0004980f4660421fd39967b463a8446388a728ecd56897c1353300c7d4481d5605d59a552de7e9448a98
            else
              if i < 29 then
                0xd62518abd8042a6f39de77ba1372fc210fc33a4d379a43ffa923604218526958fe49b0bff8097bdff798437b2617985631075e416e5220a127c210843f0ac402059785fe10101e284bff8c24105415c3ff5ad6a0aeff1000252e149de145b03abc3ebffa8180bfffad532c273984bf9c11f9afd6d7b4a5295fd33ff553d45ad57bb2ca5e96b5ffeb0aa1fd7e1f5fd74b2e9012eda5d153fa3f3faa625ce149fe90f88b0a2d9fa7ffffdefe67e96bffe1be8215ea85f83ff416daa7fe5a535f1ad6b1a8861fa645088218c4a2dbc84b17a516de589230895947c3f4e422841294433a62b395185ab92065274a9ea631ccaa17c210fc395061f5c13af2d4c0fc20264810840411b28d09531b183d15133119ad0d6b28b2557c21087f46504ca334616ae48195313014b0b53ba453d4f499cca230f53194b3840739f86631542f8421087f9c97ca17c21087e89967399746d1b4b53003f080202e0b100081fc625fd635533384e7f2a84a6672cce4d152a73f8d4cd6739a1754414b417c21f96e8294a2f84210fc255dfe8216e92fc3f08496008c12fedaf8e91f8214faef028800143e24c3e2fac90fc06108421087e5f8fecbdbde1d29a10ad728be1f88662fa05f87fea0c541216b1dede65f42190c61887ff8fe4f9be630e831dd7f588a1ffc862fd2109850ffec05fc50f8ff0a10081d3e222c761ffeb088c0fc570f9bff00e1087fccf2e9eb93f0351631d016d2c43ffd63bdd8ca7febf8cac58d945c20c58c4ac9eeca099466b228c53af7c6ace55e1c47a1e5970306c2b2ecd14421884a4e55798d905b04b0b203d65836696b1c2034c6d148959cfc2108421087e3f093180e0619af18a46a11685164975c1304c45012c22b9a035672265f5ebd8b648d37b4e9720933bcd9e810482de6842997f40a4332836419a590ab3142b1184609174b5bd1198442956559529ffcba88d406018262c6cd0fe318c80104294c56b5921f3080060181fb128431234b34067fe06098c5b343b0cc9ffc661f96420c45f9bff27d71fac4a0b34b8160b5a8210ac79c8edf57e1a1c6105093f54e7042be2233f66298261061088220882125bc25648150fea50d6111ade1174ace72ac887e294a555bcb82caaf8421fc6de817e1087e10e4211a7d1ce739cab2ac8fdff7d5667a1f087ffffd50f262b87d7918d6b18d6ace563cab21fabe38a5295882b82c6b5a8aa2c0a52c15f84209099445288358c7f18d4bce68cd2e9a5fc210843f5b17aa33401951afafe108421fb34ba5d7abac215856b5fc01b7feb00d60b2c0366bcba43f0fde1f67ffafe9638c57f8597fffee31301607ee0fdbec60180602c0fdc63130d766994ffd6cfb18bd0196bdc84b9086ffd302199ef6619a51631816205cc04e8df2800935cc2f092b002162fe1f05ed4bb16b5ebecfb00ca7e8c6
              else
                0x5e0005cb6d33d7d7ae2a5acbd411e441970c1090262145e03f8421084210fc10fc0a00c2c5817e2fa20b444568884cb0f4109525b14a9827d04c7e10fc3ffc1631068502005fa108f80a5bfd104591708401ffc772fefff8881b0045287f604056f0696fd854ffe05ffec225925f8fe1fa46c45bde0a1104ac6960d23ffc80d328087ffef5c90d5cbea13c3f0fe3208610404100a0bffc1ff8be287c3f58a9ff8c410ac5f295643000b6016c0140c05ef6f80002dbe1f8421087e00000c016e0b820007d37bfd905d210f82ff802ff02c000000067c11a3008bd21f5fc0c043ff8ad801d1808962b67e9f62c05b97f1a7ee90a62b1ffff8ac502feff00ff01880c05cc0024b0583e5b97e85b016ffef765be262f4776421f86213a8210fc2138421f850108427d30272199ad19410ce246061323359f84210fe810fc213e739ce72e3a2097b0217b00f1694109f26504e9104c10842757c21381854018f6683138ad64f841324213bce512421085303a8270328011193a10caa0286a299ac90cb21826840e7329865003109a28b9188a504a44e8c3043399c400852f5334109f2ca099466803bdd31100ba06a8258f2208421184011844a384210842109fe108421087faa10de65c44329370c42130421098213e4270fc843314b1c07651b59ce741098410a44cd45105915f0843fa088c3299a89a31991810922c9842108024084e09cde46066c498ea9bd4b3b3e10fc2a9c421385539acc109d81f84f69822a8b0b3084279fe73604ef54e137cfe752bf33b09ac802109821084c10cc2108d3384100084213643e504262642109e81090213e726c842108481084eac8427093e2084e13f823084f9ca9080bc5e108ffff86211d59c9027c84e287d013dbde5ad41823e8fa82b09cc259959ce722ca884228213244a08bca5c044c8879ce4e06504462e945334221bccf5c44328d4bc66460030a4210b1349bcd99d327a6159a44e73294a82186218c4609861d1849a08c840e86245394c482444253092bd5221f5e210915f084210fd14bcd37530a10fd4c0fcb347d962a11f2074118fff58c6b18fea3673409a6809a619c5464682a367e3504da62cdf32829b0edef87e18a3e1fa48c87c49ffade110c10a52621841097f1088628252b67824ce74cf8be9f30ca4a44418959f8421087ea621976058ad5ee50687722be1087e14a281fcee8002604945408673a088a213ea2428c004040026000120b2417480139a40004ca9d0f54a68a927ae21e893a33452cca800000016c5013e10842108421fe739a5e6c1aadf0fca4b26945b149a4c9450b4318805f0825f87e187c835906410c8358903087e35fc23507ffb6b21a0c01089364b3590d14966be4994042a52587c245580480d56f5089d2bdf2c08c4f804fa845a02f3f96e019137f93f39ded625e
          else
            if i < 31 then
              0x4168a021888e108405803cc3b95f087e10b3e1f84222382b1fcee50599cfc3f0802601d81d6739085810fc210fc0060009194092a18100400430020217067c2108421f8c095cca2f87e067d631842bf8581006734a92204d2e982251022b17c210fe018006bfac6207c0100c0900060ccfe9fac6260747a20b3498e610887087c10a7e1fb8210b02189449884c18c08ef84210fd406000160181087e160421fa271c902102021840b10842002038c043044268c1401084288c4138e0282303a894a540421d042000926425605a60677c210843f015302859a2a6de84205f8421fb87f817d6ffd040fe16878be42ff0fb08e30406080c1080003042b4880687e1f4a023f97e31183008589fac900a421f917f599cafa56603981a043f01e81600f40b834087e0385c050006a059a0842541113b98ec49c2c70541085ca09a81a3c4a7046e1b9460859f087e589dc571d5f0fd8160599f87e573941304ec08699d5426c9c62207e00448c0d3246642c0ff05447f15210e23021fe524728212180efb8608c625209810d00067c3f004218a1200b065410a327c3f0e3138cf0223034005810a722f8421f843613bf6485c830000086ca084216058c08668ccd0858fe108421087f90b03849421c294b1058843be10fc2cc84343fca818c7128a3314ca8205250b2d64171917c3f2e445c4d692c05f0843fce70058f1f8186bfe22bc0fe9facc35916262cb0f8fe3115234fc79120584210e57fe2527eb19be908541505410abe1f87e156739ce7350e741a1f210d0cc498afb94ccd060b9bc338cd433b14a9c6c4d0434f8421085410842a9dcb0410330ce33a10445532a08897894a589d73bdd531e981d218cd0c440884319281a0590a519a026e85dc863846578a065daf7598c681c8a08541546144b0210ab410aa6cb87410a273994a821821084210a8e108421084210855f704210fd336042a2068160681ffdcb1fdd46682a0842e0a82a085415042ad64ec8508708434084960e829a0477208f61a690bdef6f87d45dc7af0f5e27a873282157c21087f97309a098631b35403129a32902d19a08420b000ca0400604e060421394a1bac4c1dd0f45e25594a8030348ae9ffbd6ba468cd042ace54f23348633446105ad084318c64a3b2c0dc052dd09b1b59cb32c01617ba2ec269d165c260e90c66ac8d30a51786248985d07c45dbd04a611a1dcf35a2fb2741306810d85af0ee5bf8414310865d9728af0b8c5a090c144344f18865fad0f7e04358943bbe10fc270d1e4a18a6394a5bc21720407080003842101c2f4c40f0fdf13a34078028f9cc601e2f7fde3d302101c25fa020204073068542609884a529517f32e585cb685c208445f0843f152e26069466ae84f8a84dd37223e108421f800cb8cc6baee300a9060d9a8b2f1114971a4c98dc6c800a8
            else
              if i < 32 then
                0x2239558a23c480d445e1fa0f852a380e012e31d40a5014e0d08881281ac081b955053ea006902fd0a873f4309540a6941894e3d40000477fa3e81800735c0084c03218e020421080a02dc6222c0fb9d6433b4c087e10859f0843f0042103e31414219c021084089bdd5084070c4a62a5e534cf800000381e04a00078220794a82a1208a4b39801341ca10842978671828a84a2019c1119c42999dd567c3fa0421c6269304e00008f7bde220170c1c86afc21087ec004210c0a87a08a08c3080de82c51022aae0843f01c07f87e1f80e10280001c2103d1f4212a081f029c214fcb1f9d550800601e739ed210fc2109661297e8fce0524d08997ff9ecc1084610008108425817f02ff6b0c21f0148638421f8140497e499e65f9c410843f087e583e0787fe1fffef400a5f944a087ff843e87fe070afe85aaae65359e665d0e81a0003a0842c62089b58467a22873f083bdccfa821fd43a0a821557e1f852660570618e109c423ac4b3b1c05042149cae4b8473c4f05b99f084210fc21007ff4fd22305f08460f83f1f084210fc21447e47a509119c04fd254890332c608fc6bfffeb183ff58c0b5898aaeb34084202a0ea01f27896275542ac84e102b201084511444ab83a09c4510886dece4ca94aa982102805160781294a508840114a21abaf84210fc2110c4a781fbc1026f843f084df087e10842846de44a1271251340ddb1884800c9f084a1084a258486f8421087e1dfc870bce8f8421fb821dc06117c210fd0a2a26f9efe10fe7b208443e72403f6fd9007d904e000020fc0243e70c4313acf652d45058d6317f63110db7ffe72383f04c1318c4a3cdc773955dbe7b81c903a0e4704a51103f50dcf71d485ab0b1fcf35b8eaa98210fc0050421f81499a113f87e047ca88fe7f12a70fcd138fce10843f728410a10279080440ca296695856002c0082be108421f8421f80e0525ff10d3f1247f191623814e0fcef7a6302b9234b8a1f880517caf294e27006358c4a0851f788628fc0a084210fcbf1fd719fe30508673a87f78d422fcf0f9ca55aa655a6673a81f52d6a1382118c631252f4908ffa7f0325294fdffc24c108c624adc25a529c43e432aba6652879504395042967f86ffff9c67fe66399f2299fe708434f8421f8421a7c3f0d0210ebe1fe73408421084340843a0840108421a1dc108425ce6e00840058439086877282101c210d021544070868108433132e80d2c19e68965d254a429518e10842a082ca1252988130814b10875eba91ea2042b96c20842a0ae815e8031696c0d0210842bffeeb08547757e10843fce43a0843a08699ce781604214a4a8821313b9410d9160a9263842111d6b59d4ea9590f043a0d021a07410302c0e0218843a087ea005cc0e8210ba99a800770541084010240903ecb2fac9b2129399c1084364c
              else
                0xa1f3000e03c4481884b3a80e811ef3be7100cf87a10f38c6f43dee9d400020c003d027bca5dcde64954aaa94f23def19be03aaa77bd675bc62288098a6261212489a26421754d55b51509fd7715912229dc00000050000000a000140000000620542de000269000009e14a9a263845380015000008721480420f02c5384205ffde043c130000f420139ac101c5ef04c0f000008c3053c01804d2023d2f502037c6188615566a9c977e0a000018c44728000380371800008e617c00000ee5540050000001407000071c673b8c33b8c003962190ca0006a50d6e01cdf0000007c000100001000200031889f001ca57c0251dcb5ac86ab3540019403802200d402800500c00008010c04a0000000443806718007338000180b31000a0c64a18e00006b18807710677006b188000000000080708031fc00f806300d62a2aac31ce73280e010445888a1894052ccaa8d4a18cc32114a1906a58eaea00e431c44390d4000e2110c05aceaa800aa0802a006220004a00005508638140a0a821888231c06108c318880318c758d7439c073d1557000a001400014035044000c00000a01c6771a80500c00280039c0771800500000014e001c0501df1000a0294318886000423100618c80001540380aa0c4400c42218031088601fe410cee0386311a8321a803809405086381df7128027e841884225007010ee2500400a8027e8425062003e43b862fd063f808418c601906b1194001c0a528e600007a184611086a280a028c2a514a310e4a01473aa8051d44a7d42380ea52863110c71188001c001d08218c6319ce6a000a7008222c8602cd439294a08e320c63219c32184227d6218002238862186432c7f119c3a50942008720c8221c8220c841888420cc2210c23b80370a8311dc01888431c6418c6435006199c201ce371c4319dc310cee31c6efad6310ce01b8ff58067738e2a1c86a1854308f40504ef9a833d3f430c743b8ee1d06638c6ba0dc3a0c6b77cdf218c6188627006430884a10d420be210c8e70c807186231294309c700c6200c4b3adc011963ffdc0138075816b19d6e22ce221800001c31196412c7f22ce601dc73b86b00c0372ce61b9661901f1088b1084b1d15566b92e8012f8421f8341f80f42a6f1fa627001f48c4f44bd2fb98918bd084250f8bdf04df8024691ba7e04fd1f1029c87e17fa6272469747cb72f2fc05e0540074e1465bd3e802c048c2f005014a0000bc117446e0fc3e7728118bf088b908425ca8b8a8721ce738aa9a4a8209244a4660b9d8c01c072dc87416a3d389bdca94529f89dc0a00a92c4140152fa0c098d38e500a2252f1261caa700000098b9508c2b00c4f054600442317294445cf1f9c3eb218faa80000144454e2939dcaaf2919d0017a0b3401e87ce8eaf00001108794a88a225fa11cbfc712a2102c7e
      else
        if i < 38 then
          if i < 35 then
            if i < 34 then
              0x5f680123dd6b5ad8430436b35a4930434f12d68244b59ad494566b46311f925feeb5916b5b0ce084602808e01020a2c837904d41cb2151afbb5a4670210008e0102100080394a270081bcae42dcb67de1728650958631c18dbf108900447a6cd7a58268804b40e429049fb5b6fa5ed23c831042241d7618857382d01fecd6a0e023837104326b6d26083795f8db1c4543c52b9daf1b82195c61097801ae4d1c9b2f8ff26ac440864b77dbfa2ef262eebbad9742192bb2ed6c167739df7d9bf6b9727724e6dd84355568a4600ab41500074324ca70a264a0ca000b61021567321c8cd65007b45e88b4576889c1c874cdd22b5a94a206995daf69000135895b0ec690ec5b5aba70071344460d8c20c91cc9ab631ad590410ab4e080e118404082ff30820015ad401a303444034b24a65f48c6c6888068f8068d8b58f4005da40148202f43580091f34b1c8c05e8195880832c000000018811e458bd319c5b17a0802008c405c8ee566a1e72f62088c0aae9b8e89bf0571a42c1042a8c0111802701c423048109c1eb92774139927c22104a29c48c084200dcc2084c21fc611ac4a964f975e77301312185a00481082c61000005cde47cb9348810f0c22c4128c8c2064510c844080266c0c06c45a58c17ffda02c8c00164090c12308260002008805098412006320423084031ac2108421084260846254622c83321686205e3210c6312b2040f5930c4b18000ce9b9908c52c84d6984d4ae5a1812618b39ce4c02084b58d6b5ad6b58d593e400fda4b5a80005942ca96b1aee0c8d4b52d6308060bdd6cce4615a81a1ac600447a5a84b034806ac6d191b9c8d641e46b2046005f8bbb25ce3340219635880030a4b00000690a45ea4db2f52614d61e840023e36ae4b00040015b919160f904602f2b0446b05960b0c4a90f21fe7f90000a0018033c0c061077fdef7e080030004b00006800021052a5e0000000001e445088f911347f14963043dc003000795efc440c02702001e57bde97e3e007c18280007a6380244c00000000000034aad3697a1e52a4c0d00000780049440028075aaac419117b00c03cf6268009a6258bc00544f601ad6f25e057906818e83bca54453a01a24369093253a4fbc33248431d518d908424138c6d1345f18b2166318c2dbcc881ec0591a555c004d138227b3b80c014137c533d8c68218051236b498fb4be7b3ed09121207bde5143e09ce69824e6700000241bd91efc4e7b000002000f4a5f306c5b7a1131d4b0dcc7b2950002400001f8dbe6584f60fef0f7cc0028300c3c050140f01444330132a12603015110493236671e2f4a5e05a4c0011e0044e746e26dc4e47000c020898a27b208c5199074bf6f9cf60220af9ede3da768219c0000b89976fc4e139cf6f7be601b8a58ba1083c000030fc2520039ef1c0c2888e51
            else
              0x1c86b5ac7a302ede352768847714ada01a2e0f186de42215186c11f6ada37c8860000bbb5a72bf0d218a469204324a97812990c0b6f06202105c52e5b97f782290bdde8a60bf489e910d0991809b90401e2f8496fffa6ffffca98fe0310383582e314806188897dd3049e4030ca633d09b8a4e005f82bf051a6422bd2d908ad289df6d04311023ba7e4935a4188234b8891adb26c08d20e8d1904602c14000140501230280a2c05690c0a0210901a55d1cb5d00b82e9cd2aac0481a9ce609eceed145b10c5a38c7a5ad2600b4775003f7bd702531bc4475000038100b8887001690247705c7431d550681ae03402a044d134000340017712976f8a15b06ca0d888003d118a443d2063021604af5ca3a4ca98fa31c9850c75d518090352068000034a2d59bb03761ad6c58c103584006d1081e4e56a2d455b26b62da901a73000725ae10100001da38cfa301c510c5a03a5188f608812cda23b89e4f5c89231c9567d6b911fb7c88c009e264842269c5334721c9a5d40eb5e883109822690849e032b06c19c7a92ecfd82049485216c4c18c62d0110d836c90c0f1900b18c122306c6488700c83d3954e80132c7118bdf07e14ca046638ce2c140fc62669c31899d94e26203dee029629ba537fc3f13b940721c9729052a109317172a2807710048131ba00e2880e2c44513be31460b5b94760255d0006bdd6c728210aca2701cb0aeeb728fa02c1fb0cce08406080a23056b599ca05014050005e84018c1e18a8063340a334cd034cd329c3caa0c950f9cdf5731e8031d57d71bc28d0aed2650428454e73d5cca4801606417eca5db021a18210b03257339ceb3d08640a001408432084382b4ad44db33366d68894084325cc61085ad80c127030f42a9c6540ae5c80bfe1f89dca290dc29cee3043711d6b59dcaac80ee25a63b9291b8cd738c7a864d4c6506b527e3832694ee3dce73dcee3712f69cce080810104fc008815c326a1a73a0ee22d17c496d741c43554c49e2763a81e0cd409dcc7a20c3516c75856b156885c860f0a2110d18be182702c0864aa858cb98e7b1287b918c224e93b29ca86593ed155ef76204a4380412880510c44a16b1dc363e5020011819381188c723ba145c888b4a979133258c70b364ca1b86ffcc70c9c829032a0d635f03233025a1a3708647705ad610e71000d6b50b8116b619dcc459418d84b30848b292030b26528d21ac88dc323bcc44d868bc6e84864e2898e48da3a118392da591529b35a594a4db5d722ac42a2e5792e525b5626ad775b0dc7f02f78c62794490c87419283a2c6be7163086462ddb1125a431de26b44313fff789f23398913c0000b9c58886916ed68ce62b4406b564339fc0b5a41386d3e312226ed49dad3897c2ae5f92dcb7fdad5fdcd21982646c1952d64488c49a9c0802bb10c768da5b34
          else
            if i < 36 then
              0xc10710007e39f1d00000246006e1c8006898f4e0c44003ef251ef10164f9054000020000010c0497c02210c018c5205e54bc889a0c62902f2118600028000280050188012310200b8cad29af8c5ef790be02197203d2e2480692c12590101896014574e2aac01c0d118f50029f5c8e0383ed07e42381a303460698f55028005040a1039cc8022101b911630001b9538e50d4aa9800000a252d553814002814fb409883e491c0a0105400c5202620f9a40000663a68bf8cc731ce33ac7250c00fc440a7d639014bbf060002348ad6b91e46382927b40da715577c1400280051204d1d59036fbec9b42284bee84938031dee7a8cfb3828ef80f303d621101491be044ea59cf67280e2700009d67b76f6374ea01b8629008321880210c42a620d8f6f1aa2201e629008340c8b20c86016319cd0311e73dece9389c098c002c09b29b6f700a459852061ea5800004163c606718066144e07c4e903d40a9d73dac1b21dd2a719a79673dcf60d8f39ce7e2201e0112603980f8a8298801151d2f8cc217c50f8c5317aab118362081054c54199665d80a1021508a80004d138821b7b98310c4444d15dcdf0c246701ca99a5e5da1554c0bbdbdf83040f7e0860280533f05fa440001e98bf0f0244a0bc40500254111888ca54014103defc0018c3d694bc06444a95559a905f850de2c2b08c1c888c4f821c082bd2002f13c0cd1789084e16354d78c4d588c0fc9307850d18191ee03930c62207b92e53150c2a6bc2b1f40c08802305325aaf680004214d4184a764505291a5ca9ece10867b515e79a813d90d400421c5410aab6b71e0550d4a4c6a202803101403e1584a8035569cd3248c2a78d1eb20111e27bc431ddb31b4753dfa3140543d6086cfa74911745da3aa339cc5e044632ce402884d18bd04c13e928ee0004a96273289508ba526964e84e51768f57cd26aca659bf6f9e2789cf109c27b219e22208b010d21bdab795f2519ad2cd739ce44304891026dc484b7bb0b5c8d518c423b8e339dcf110c411086c252234078188351544418c63a8f63a8d6314b5467030fdd0432ee3bd4c770004420e43c0e433a899ce6929628425244a67b41206a1dc0084b72ee822ed14996659ec459c4a6151288415b5446256d1471f8108ee03d0bbd9f86fa0a431c04f842f7bff7fdca51117fbceeb219d266b3d0814ff37d7296efa68dcb80e6d0c0319532d1807035fe87bd22507a4484886a8701fd7000007980700dad28a2f45009140ed7d35c5fe4601c624c6e481a4707eeb8c8e4d148601d7f94847001a315fef10c521a3e291c1738a22008e308c6318c6118b4e5008d21da310de269c4318b407e24412f1202c6b180605ac7a35d1e87a84e49f82696b5e8836eb0dd0bcdf4844f35a2e41cb81f5429dcbc48896c8ee5e2526905a78dc3fbf0392c6b1b4ee
            else
              if i < 37 then
                0x75d48213046589843ed821b0ec10c4310984dd8c452965596c4ac5962888c4006c1b2c304413110e01144700860100455ac4210d8318b6c396c71889a700000b0009c5130027080233d9dc06000e9ece94d6609ecee014f382a139ed20014ef2977b7a8254246224d290cc670bc2f1fde25fc1b2976910895590a77180000004000043a1078380000080021e47a76f0126046f62dbf683bdf31d410dee700027b81c002000001dfbc06670fc30de03f9cdcfdbdfb980051820f0e36bc6cfffad0000000c4df8c01e19820521980004c019d277d509d9d460b00719d464c5260b0e7204167d886512d63a84c50408b592f058e0f9d27b2ec87a8d50801b12c0b110cc0dac6228008194c254016318220c632042000d961898c108642295f0280a0296b5294b554c7210ea028675546351c45425407a5ef49d8aa84804d46018455110883848509c45d8880190044042c3022f899f30cd1154f719c6639837bd94e4204223062a98eb1996689ae691c0288cf71288f39ef66384313a5718c5e68c4e201c2998ceaacd05a9d2221c90455691ce7b98c75aa5273042c7675904f681549b21b24166a2393392182123f68c8099013212673919328219c0000a3210c5998f32c273862789ceaf7bcaf9806e742661c5d82ce1081c0000307c6080065e9ffc60c40c2c873966401017647e4000000fc3c6fc61ef98000d8f0f7606f0027898fff810390000a0001374de08aa7002a73765595544129f113bdf54c62751323704b0aef7386d7971c89c042a4c088441610937b7910940c7b4381110c651a1e101c078896310967501c49866223cee3bc933046749c6e13850799eb7a0671bde518d0f2a50e554f350b274210354d2023cea121e17a1071162582aa2210864154098ea20d4449d57f0084430a6258cf93a94aa9ea731d59c8b2e2951b490f35254856c87295e27bde3221ef404b013cfb290cf292044c1e6f80eaa9ce97ad2633ceb48e25106738a12b3088852c55d98a61414baa155a966849922afd51592245ecaa288e000000500000006000140000003e30484e6348c4b2000002900000005614a544531c04820c00501c54000701408014ee000005810081c107281058b0a8467080c08501cf063ff78000420a07e14b02c637c4af80b05001402800006227424a040307045ee0140a580895b9295020318f0b2b84382aa0a00084cdc3118210836358363330000026f7cd33294a5c0313c4c78498099bc0550821021e278001808a8001f8c2d55000e00000006e1039b604ce22dce223823b0027b594c94800f06c00dc1303a5697b994e6a40cc80e085bb680a54a00b6c4ee086410cab56043272b99085e6e065955359ee5410baa0a85c10b80975599354392432431d284677189c8eb18431806380c44e0432c9182c8844320606000a00017ff
              else
                0x1c0039c431280750aa078d405296318d4f78d5531d4a3a9e2a80e001c0650840000ffa88a78a4e838ea7aa2bf3a80601c620848310005314491986318366488e7388ef4886311c4f10c9522523224a079ce318c0f18c46f8c4418c441904a5550a52aaa52ea9a9862a91303576bffeaa1a46380b7b49975218cb3b99aa4bb9c98663b940ac52e299ca03bc27196e51c67718e7711c4368ee2681a31c8076807d0c5a268622389af68870005a70bc210dda1115564800711ca710c3718f92088ec10c070dc2229950004ea9f3508c7b238cc010e6710d5cb1c00000470062238c700087cd4e71300011c4770c47110ca000c0000c35b80622849000c3200c036c4660c44308867084620063311c61280e10c622104a1880221802118c658c00009c630c40ad4c018c431996316c0012cc43ea5dce73da05c63916e1a4c7c88c7738f50000a600022e10930009c6308480188262c501400014e014a52d8ee098d628cce3800002b4028884210cc3922c0a52c368f1795e541196288870c63621c21112c51110b4b0fa705e579df8385ff7be277c60f7e08c4a6c701c7631dc100009b27e4b44ee610ec3b820024e94a036b40ee324e0420632181f09f1841000400051a09f08011744003e08cd212c8259a011e1882311fca76462f4b004b16d631c21000052be082680563347115093a588d1109b43f08691021cc10850866806132de080060193ad26c1080003235e12006fa405d25262a021f8986878c081816f200021dc00000c4d9897818239dc308ca227c29600a983016481e54a5361180000000000006000c004a0c2220600714bce77e040f84112a631824aefb9c34a3e007c6328000782298940ec24a260ac77d8d63b800004464c62c39ac235ac23b84705ac770429030a9b5922324c94c4624212e7a2093000c004a2130a5c1444625362bc2002716105364c06208c984940b288c07acee78c4879dd87ac820000f4e009581311c040fe0691bf052c11f07df8001e95bdefc00004c60f39dc84a52b37dd8c2c048c4914ad9a55641914422399a0280f4258078c422380ac9f3939fc824086701e866746067443e416f103e21f263b340118e01444f108a731caf2f8c710bc6391ca4bf387bb11c09804dad611c39cb1c430cf9b0d0e35b2e3d86871ec33dad92b8810c6c422476b5b16fdad670b595573990c646186339886090e609826b64f9cdbe217d093334421759cffc2278f62c5232a12c10c011904c5810b882c81a044420b10e740f681a4334bd2c6e6084cd685ab58514785f8150f2a0e9330f39ccea61aa000c4c00eac31cbbdb0801000310196188e221b479ce67530da7a0a83a4ca0807a518e0004221883a50c47110d5001860418c310e00000c030684980c395081b0bb2a1075b0939cd84aa989018553b1081d6739b0c
        else
          if i < 41 then
            if i < 39 then
              0xff590d466b99ccb3dce799f840988131501e5d81054c540020b3da40504c085422a0001344e208edee6053303d284bf054cd2f2ed13454a7dbdf8300000280f7e086028087a0a94e009298204ac0003d317e1e048940426099bc0f7be6f7e142520a94948928145120b89c269322007bdf87bdef7c1f84a5e0322254aaacd53920a105c3f0b41dc4524c834d27700c034d065c2063d68199dd898ea60100470098100851116772d6b21a8cd4833843009b8c7602d69da2c71ea540104318f89b8958280f502655d51081dccd0140569482684452a243804250bfeb0c42255c118d00011f3dbe6fd90cc7ad98b61930911358195304a983e257c0c27cc5380aaa000005414fc0150501185559a9539d00862110caa8143218ea31c8639000198c755580a814005727081ce199c651ea2a81c7085d573aa63ab270388a0384e3b9422388e52c8e09c8257fe3738037386e70d5566a8273947238ee5003a0301acaaa0600000d4e0006a002c8609083118e00007507c00f80610846c72b41cab41d0c4410c4223955c84207042b3d4810e82108eab1d4555d4610843a72999a48c3318ee098663bb2a0843acb820a92a63aea40e80ea818076803110eb6100438006008022680070c87a98e63d4c7a9aa73804cd1004d00c001b5a10895ad6ac0006b16b4210842218ee318f518ebafe844d0b422572331ce2d674720c5a19322a9aba5d755118e3157fa10ea4ae815ad6abaac951e800a83441304638b431b055aaeb55aeac200c3318c758000318e73980c1e72cad5755aeacc88ec5d40ca8c421180b19c641aea4102ac05560000822318605443d395a15743157431889911063a8d60038861b8c7a8000000e0188e002d677554c084c9394c770420380623842b59dcc554000840313f0341963121233540019dc649dd810c63110c021c444b80003886a8884300012262311d66220643084227ceb2008007c04211ee7388b3558ad042060c44590ce0800c5540a028206040c504000306b1816c008cc72aa431cc2210863b95503067228eaab806390a63b9411892a0454698e63138f5f80805808601c44a90c0380003a80a0014000c5f28ca857d0a8a4f573003128005018e1888b219c0610c730884218ee6018103000602c222c0c3b941030445088c0110453168218ee00c76218e63818a006c43286061c0c4a5e66002fb3defb10ca38980600e2614ec21c483b0513b1e300c652a0a5609e762ec10300987cc4458ea754213b8ca3b95509dc7724e32088a3540156d75a8d6220143028ea3bbee1a94a19d5532088219482608639c6772abf9945b2a0805092a72aa05294550d55303e018c6a301e43088770c66510e339dc6094461e1e28914638cc7505f38c633391df18c8e21ce779dee51821001538880b1ad4071670c4fe219895f80e001c003
            else
              if i < 40 then
                0x2a16312266200440000001733b007628080188029e480000169eec098c0006e622804431c1156e338c633b00755963a44445d2d08aa94c00013079063bb2000007000000780582155000ef54d3603e737ce6966800000e00190f524a9824ec5154c9d92001d33b580005807d200f8a1ecb41fa494058c107000a0020003a80000007016655940a000003813302ada1a2268a14000007a8268b2113b680401800200c038000b7ad6f7942b0ca81880582ca25140020105fa16228965308c55540005bd584e75f9040020a8f22609800005a7bf6ec09888030013b03630000000153f6f7056f642da10adac00586005bc5dce69b27d3f4edb1d8009ec82380167800902000010a4990a438264015e044c00254007bcaf78a60017c29826500000b4c1bb00009804706ce0da2c700000dda7b47b7e9d800f227ed8903200a42140705bd54cca59f89e280e30001e24fc304e04b120714e76000004f8b080910dcc104cd1b4a6b307840208009cc0406e6005b761a08039a7056d539ae1360000b150a5335e8950b1596a8111114155aafc94d6c94eb4b2ecaa4d52cd20a8d4365a954085ad686d40842b3002dbb2c800001b9d96605a35010c00036a27ac0f25609808600000df95b21ac00795359dddd97ff1036501c0001ea75208a51ea03d8443144221c8201c47008025ac4388c461888e0800070235138e131c8000cc7701c018c4470000110e2fac00011d557c21084005000a0000a03800038233b8c002d62190ca000201a8eb3cc6e37c210801f00004000040008000c6227c21081df5094772d6b21aacd5000653e1028060006631dd40015f081c0300ee71a80000a3110e119c6001cce0000602cc400283192863842101dc419dc01fd6310000000000100e10063f801f00c601fd62a2aac01ce73280e010445888a02862501505995511d4338c6a50d461908a50c8352c75753e1018f51108431e8001c422180b59d550842005544354041888118c031555521c4a028eaa88c632ce4f843f51866310d530ea31d4cb1d6a211887a3821090ea21d4073944a80447004418a6b58887f84210ac73188021886210c86038007280038062210c752947300c549cca0250600003118843196753aa08c48a380c03280000006a855522943554df08802318c318887391475548752ce4afc4011ce239c63110df0846201809118001c6b110844303e3254c2556a518e7519080011441d6aa52962fafeb18843008c7700e45080439083f90ee00000000000008000000388f03b823a8087f8ce713824988e13bbe1080e728c731a3eb5126319fe23b8550094001000a89c313804139c21380211c671384b38000010037080370c6317c030806bffc6018880588e0029d55800002eaa3ecff5b8e772d4bfd46b59d7539540021c7705c373bf3109c53fc1500b
              else
                0x5fd03e1f27d41420a549d2929621294a541d4e039267f42077c0579be03c4e77bf09ee3f83fd2601625f9c2b7b89f08429fbcc073bff4bde8414a9320884c49130bf17f5e8fa4852c7e5143e3f843f4c47f11fef88800fc16081dcaa80075262a0001548362fa7692a4a831dc0e81f3a90e59cd55319e6345f38914655673d90c0084485c4877cf63425555552aa9c29acdfb411294066599773f826b9a53b9cc294a4e67000020000024004cc08c41cb4bf137a108aa16e000000100f74ebb7ab6f109e89ed013ee1098cef1a0004aa73a800006270dbe73dce1faef73700187ed780ede0d80a0780a221ba00741d03e6f2a021294051150f13e70021ef07c899c00886ca9283ae1f55d9fd6af94afefe7b3f4bd7f77f4bfe5f967b401691f47faed0512103221305ad0b414f3daebb294901801d87de07bff0f840fefe0007d5b1b8c0428139bccf554cf355f312955488c318ca23fc20dbe73d80097bd2654d5f54d33a89c0200000012001004010000bcb80120f820a91800000c6f73f15183f528370414009a08606ce4d9cc021464190a43012f7ede533e013ade39d5f0725e07bd307bcaf8c5efc3ff37cf185e1e78144020000000002000400080210000061800080280a99c1f07bc8ad80007e1f8c0308014185831fc40050160226c000026fdc005060a9377ecd502eca80a8bfa129c8afe5c034d2e57406fb92e21953c4ff3110bd238cefc44af9313277094a15fc4e7d510c3338665b86621947ab126ffe3f026312a12e0263948ba0c8be4ffd38ffca8724a252ffd2084437ca837c4231006298a901125308e01223188fe058bab1fd7d40d635fff8fe0408fcc3589635a0432559a000070262a014a84b00f9dacc39a76458a549800045008dbf1420ead262c0020003c9a006d06017ed5920000ea026602c6760262088b5605acc4c6daf0edf8945104631b16208c10a380074b0af7b140387e2008a55790a44c6a1940510d1a5a1672180840ce4301f1600a2d24918dade4580f0db5e1d936898e2801104a00f4313eb781e5b3d68dbc90000755400500a05210051628440a88214c0000540421b460b24c00283d62a916b5a25d06d0b0963502c98fb5af4540f4e6004e652158cd5aca290cbf8156f4d4b188861880886bdeb43cb320aaa813e4a9255541602442228a54cc4242413f126842bc22950525400d90162900005a7bb026410421080000027b9ec53dfb739d8000785b9d768fee6007b7617ff02180000000001800000000000640000236000000acc152a00c056618200c802008541b583fb44180801809c273002c098373044130400000016345800012998190294a06456c0261386f69833477743dcfe99018a931dd117448efcea4a3ab428d93fd45518df01c00014c9554075f8a02cf5a494c0380159990532211988a8
          else
            if i < 42 then
              0x38c62500e31000aa895510c0200000000073a8c739146388caae54aa80f5100ea32ea2aa94aa800750aa315407080d532c8a38ce2f8ce610c86fad4719c4211073190e753cea52862f8d4a5a94b1806a59c550180718c43a8a75244635080019862f98631fc6355463003eb11c873885523de750c62388421906039007180ff3a6aa38c5f18c7f3906318003188c10842baaaa31294aaafe6555755296a52aaa513ebaa95551855a9aa422e155412682bf5aaaaaaaaab18cc31ac5fa93e6a90cbf90df210c659dccd642c0a94ac84677286220b2ca0946554e17914319d5573281ce72caf33acf64031444339c5328f544c4918d11a044e089ca3c718518f4c99463873854c62204aa50caa1406a11299228c38bf2418c59cf0158880e398c720204300842a08638283a14b41d38e55727ce78e1b946051145a29c3801400280a0c625d09ff8880a00ab7d08205ee31089cab03472b0a9cc543c4431502222c44353e799e6379e86225313b945728c0701c272d62728f4032bc225313b945728c0009c0009ca3b00c0318932844412d6111ca430c7a540c00194a80000000f03c00898f57500c05487d90eea3d6621dc378cd57b86b408c4a9b7b21dc31888600011a88cb318701d4940000c5710f750b8352893380825ee221dc8a1aaae10c74529c0014e050009bca4c3cb3350140500ea01082ddeb061603ba8ae55853d204a088a410e210c42255dc31d551114050ceaab9093152670080221c4741c431e822386772a848c62ab9174c030810aff76318a28f5190c7110c52188a12aa02186318c47a3800ddeb74aaaa55713aab78dedd43004430ea2a00634568825c424122ba16374dc868dd3bacf74415292dcb1a913340c8418930dad633295b0294a554b055555aa67542b6a31502d8d1471f9f118b4e094231386554e0a4504a02881c4718ec71ad38e029330285ca0000028005500aa4e9314cb4110dc028ea350eaa700e21a9c48a94e000054e84e627325154c505c000007626248c7410937051437e1d42800a982e02bfeabbaf75d263e180e0280e19dc32538602086381c020c40010002a1047b9e202de8290caa700a7d294e16f7f8146000102194002148810c701c0a7cc171729c05394e500055ee09cc639cff799608218003800400000025005a940001043388435014a2474151d4e1ceea1a941d062e0a80a3a9c1529c03c74bfcdf7d29ff8e9f789c0a0e23a3a83701d43d1d4a5074a0b9f042034711f1f2035ac74308e0f944e33ef1c0c6e58e057ba9177054a7deffd382290c910c6239ca329443e1c86f90cf1896759de319c6f1c04e051d4a00143b81432d74ffc0e5d1d400280badd405f0b00214453ebe2aacd673c024d308400888d8c7f05c150a3f4033b95d00009026789ce604813307d1004e6804e0989fe0020c044
            else
              if i < 43 then
                0x280f7b8ee1016252ce2c18e659feb738ce11de7700065a88001806c00c332c6350dce0006e019465a8ce0186030dca1986a019081396e5022e72d63010061c06a7016b1fd6a11066f88c299b13208845fd6a20c73c39c250d4e53942218f566a9ccc83fc82831c94cd01d6110061d8d23b86221182709c492abbb295b61dd2389f38ed2793983b15ab05a477554aa92439a1d230e646b64d21aa3102a21544052ab266a9c087f9fffe1a042100463111ca0840e08dc6084223985f584003b9550814108420501c0001c719cee30cee3042e58864328211a9435b80737c210843f08404084040808108c6227c217295f5054772d6b21aacd533c9773fc609300278183003627b000084e378c2120da52e89d8533d40289e00622f532a521884330ee98363da713718e631d4651ea83ce73d90c0124005a8867000a40d4a5540a5014852aa7668c533d4513f06461ea66b1825800b6060c00d8b780cfe06540816b61298fe11c5bc7505115300c5299a3b9d1633406446c6334a0000c99662089115300064c4a031c85394a53347a818004c0c35400619c00304412627701802950849a7b49673d99f3dbd0f311df9ef73100984009f9ad08d9486600163ba2762a7360276b1ccea8013030c063e6fb4596b288efd88ab20a4fae139d886aa95530007030a830191429550300c4112362816b26d6b0ce6b21efb5ac52a0860800003e229cc1615a070558f5da16311c8210ce4215578c4e06c63c54402209b21a6f309df010841a064f90d343b132ba68ab908517088a8ae72155210bb34f7b3edf37890a4154aacf69328e27888f199ef1896002d6b98dc10810a0296e58000429ca7e00a72e0a04d584aeacd539dfe65ffe421a84f5cb9c2a9c0e0b8d5a91c3110c3339c371aa753021219d9700e7711400e72b21b27cd59acd002188443298050c863a8c7218e40006631d4cd0182739470900e70cce328ec028006098071c0e039cc739863a8e471dca111c4728e071140709c77296470dc72095ff8dce00dce1b9c3533553088632944764c220cc1c886030862138401884310864084210800c0540c08004218ee502a050940a80e0000000540a02860a8008100ca00843308810800a07c00fa96002aa77302000004218ee6018060c8e300006304462d8c718eacfc60618000300051946101877008a03000000003e722380e7128e01a80210d423800c75421080e31980701c06188871180711c00108e710c4219cc2238e33b8ca0100210c4221aa45544a22aa73b895009c21888e511423ba6470abfa8802f9c43108e2a886e18dc258c4e5adc32182621cc7710c75988ef80023184630c622280a028002116a208e6767ea1080e52943188867288718c633b8022281f191ca10c6f70c8a3b96000147703eb21aa10842038ce0a9d40000e0000e00000
              else
                0xc87e1fe739fffe1c8cee302aa01086718ce51c00188ee0000702ce400006198ee50000700e0000e639063111c02180e308443800331c86398c7318e332ce037fe63b9556698430d863b8a33d4cc19cf5354e4318442188239cd5654c46104b610c7189831b060618621b04c22c822308baad8313082589663b940a81c00540a10c44300150281500c4402c863806431dc050000880ce2000e7606018d62701c0fbbee518f50540000c863d400056a3a8cc770000ab86e70c1531c00000c40540000864239ce7397531d4221946380663b8007284e728631022310e2774d62200cb208c030c62188c619863588e631c8e00c631114712863139c2f8cc718c6b39c6b110027
  else 0

noncomputable def entries (i : Nat) : Nat :=
  if i < 13 then
    if i < 6 then
      if i < 3 then
        if i < 1 then
          0x217016005e000000d72acbe3409f000b542e032d20243892418031dc558004735c00115cd03c1e35c0002cec5240b00193028df80009791110253a0000935d95020d703c03196000059f800014a600005238000135c0f00202584003d994000d80000035cc9000c7c90002ca03000a103c0021f9400085800000a39300028b0c0002505000079f40000c2d000002e00000094000002280000082000001d00000042000000e76900000d98d70030101600bb855802cb69a00a60bb0021e0fe0055cd7000b30000f2a000000a4756001bc00000550000013c558004f01600078df8001635c00034df8000c0000002cec52c0b3b10e02cd764c097d800025f583c0973595024ec524086a911021a48000867f9502000000014da0000175b54003160f00093528000a2000001b00000016c30000009e1f3dd0f71055801ad7ec004f8058013e0000f4b8df8012735c000d44800c1743203059cd0001637e00054610000b00195024df8000867e0f000b230c000be030002f0000008000000006c40000090000001fc0000043000000dc0000030da8d70026135c0087cd801dba324004b4558012d016003edcd310a47340f13c5583c4076a000ed7c03c0b37e0002878c38093b10e001f58000044c0f0010a000002be000005583c00001a00000029000000a0000001c6c802cfaa78c703e17156005200000114000002d0d70007535c0002c8780c0243203000df83c001e54700078d24001e30e0005f8000011c000002b80000094c300006ed800019530000650000000a20000007a6435c004f8558011b000004261030cdf1340f025fa8000935c0f0090600c002b6030001080000016030000021800000249fda50021b0000067400000a47910e1a4d70000b3b11100504800004ec03000d70000001bc1000000973c00000448d7000fb756c3101df800004ecc30008f00c000fe000000d8005015600030558000b35c0f001cd0000021ebe0001130c000009f1e0d7000000002000000073710000087cd8001c535c0071005801610000055cdf8001500000bc4000021e15a0038c0064c361260f00000212fa1560044400000e324d0f02c78c390d35c00240558005001600034d70030235c00be93a00070000000013a00000324000009343e1f35c0700113c600004e00be8058009135c0000003e8a63000004f93a0000137e0087855800fb75c0000012001cc00000000ac80000025083edcd80000000c400070002e435c0087cdf800090000000905b0c0027c000000030efb35c003edd583cfb7560013c00000000dd500000003c00192004b8d70008a000005580000002418c30090583c5135c0000009405c400000878058000b00000028000030100000000058000241800000558000021ec3004d700050000000000064e1f35c000008780c0000000
        else
          if i < 2 then
            0xf01cd703c0506e00008648000141400004f743c0081996002024440067f930019f8000048e0000105b0c0040000000f2650003c810000ec4380038400000d6c900035203000d383c002d550000b100c002af24000ab00c002740f0009843c00258d90008b00000220c300087ec800212000007f438001e70e00078d84001db180007530c001c3180006500c00190000005d8000015a000005580c0012a0000040a34000ee000003203c0006e0f0001983c000531c00012c400000c3a00000684000019c0000065400000c9000002d000000a80000029c000008c00000204000007a000001e00000073000001c0000006000000170000005900000154000004c0000008400000170000000b6800000d94000035635c00cc0000032900000c2c00002fa000c3bc40003ee947603a90bfceaa414600905f58021f3c8038793b00e1b4e80085c3f802170000f778d7001c4000c36ca0780180010005dcd70015735c075580003d437d8004f93e0013e4ec004f8404612d4ec034a8558011835c0045c558010d67e004261141509842c54261003cfc40e003ede8c70fb75c0f39c00000db47ac330400234af35c0028dcd03c9c11c0026404800774ec031dc375406f0019319cd7000657d600144d703c5135c07144d700c50000c311ce10004736000115e44443f7910e0fd4a0001e81994079f5e4c1e35cc3068d764c16819940553b00c10560d503d3800c0e42e030390600c0d75600030058000c0000f029d58000a3b111028006540935d93021aa52c083b14901dc3444076f40f01158354040360000c2f80c013c803004df83c0135cc3004d701c007ea00001d80000069800001688000059cc3000f843c003b161000df8000035c0f000d5b0c0033c03000c980c0031505000b3490002cd05000af03c00286000009f80c00276030007ec38001e34b00078c44001780000038bec000bd930002480000082c300007a380001e230000147000001a5000002f000000b700000264000009700000224000008700000214000007e000001b800000630000017c0000056000000d400000330000007c000001a0000000ee315600961cbe4e4815a008ad763661f38400860d70019d15a0055cf743d5735c0f55855801457dd5043005800fb7591b3edcd64cfb7340733020800b3156001e50b80c788090e1d055800500000f1400001c4f4e80013c9343c4f15a0011cdf80041746c30ed5e02c2535c00059e44380d73400030375400b1e311028d764c0a00193025e4438097340f02478d24083b10e005f5e4c0069200000cc00000279240006300000184000005e8000012b93000063fc000051b0000146400000bb000002d400000a500000144000004e000000a800000290000006c0000018c0000002fa0000fbb93a002ee0000f9b4000022b4a4038780031
          else
            0x400137f93004d700c008290f002096500080949001fec60007ef08001fb000007eb93001f7540007a6ea001d7c200075600001ca5380071596001c3d2c006fe0f001b4000006920f0016c03c00548000013b0000042a0000104800003e14a000ec58c003b149000dbd400035d93000d5e4c0031f05000c76500031c03000c5b0c003100f000c2c90002ee00000bb000002e4c3000b730c002c80f000abc9c002adb2000ab03c002a8c3000aa03c002a2c3000a130c0025ad900095b6400252d900087e580021ecc00078ca8001d8c300075b0c001d40f00073c24001cb1b0007230c001c7090006db0c001ada8000674140017c000005c00000166000005959c001634000057420001579300055b0c00138c30004e0000011cc30003f83c000fc000003c800000ec000003a800000d5a800034460000c706000306a0000b91c0002ccac000af930002bba8000ab0600029470000a0f6000252f800090e30002077400066e500018ed800058b200012f240004b7f00012d6c0004b5a00011d80000475f0000e30c000330800009ea0000256b000094d8000252b00009424000160f000024b80000815000006d800001ab0000069000001670000053400000a100000278000009c0000025800000950000023c000008b000002200000079000001dc00000680000019400000520000013c000004b00000114000003e000000bc00000260000001c0000004e1c4683f6501600d21f58033735c00c60d7003157c2c3c040001efb37e00bc43f802ee000c4bb80030ee95e0d9b90df802e34ec03b8c05802ca67f93999f581e621560f98055802577eb938ec000022c6820087cd730e1e000c385d3a00217000c3845ee43e1173593841583560535c007bc00001e600000750e5801b634c0a678000019673600648d70019067e00624ced01560dd50558058015153800540d70014935c00511a08014467e07509773653e0fe0f4b8d80012d4ecc34b400001260000040936800fc7d6073edd6e88f87520039d3a000e70fe0038c00000d54a8c02d1f5e4cb235c002a1f583ca0735932490630c91360002403754090000c32288f00c8a1560022805800857d0001e9f680079418031e1f5e4c6d001951b4000006a8294a18d2030c627f800178d14e85b48140149060005136000144d730c4f4f80013d1eb0c4f156c313c0064c4e6a90e138000004978600121fae4c4679111119cd03c40496000e52430c392b2000a524500253c803078f743c1d15600074375401b0019305d0b80c163c803054375401502f180503f800100360003d3830c0e418c3035e44380d36000034d730c0b53c0002d3a0000b416c302cee44c0b3b72b02c78d2c0a3b14902602444091e30e024006540900193022024440835d9302078d24080019501e02438077340f01dbd6540767e0
      else
        if i < 4 then
          0x7e90203df52ec007d00003df40000077df5801dc35c0076c00001d9842c3761d5801d547ac3745f5801ce4180073005801cc0019372c5583dc53c8c3700d603dbe1bac36f52a301ba3260f6d8d0ab5af5949b6acabc25a675600695e64399f7340f6753a0019b4aa0364df6801925900063cd3ed98b1f3de6280075d84774005f9a48017c24d0f5e55835576000005ccd70017152ac35b9a48016e682005a13a0016369c005881b8015f49203571cd80156000c35500064d54000005412f8014f692005317eb0d446920050dfa8013e0fe004f441801348290f4c9f58012e35d934b43f83d2d0fe004b40031128560d548e1083d227340f485a4801216820045c0580117000c344d06001123c80343c6eb0d0c4e800430558010c000c4429cd64d0984193408d7001013e10f404e1000fd7d6003edcd30cfb58c003ddf000cf7488033dd22000f52b2003c52349cef206ad3ad7ab0cea5f4c339c55800e70160038c00654e076e003695d2a8d33aac332d8ef38b542ec32d50600cb367f952cd9fe4cb3016002ca02438a47359528de4438a375600281e4438a0735952682480093740002490b80c9137e002413b00c90016002400003c8e560d52310b8008c4180022a02438877ea00219aa438827c2c31f52e80c7a0be031e50b8007837e001e0d7324777d7931dc0003c76560d51d59fe4c74190001cdaa4446f4e8001bc9343c6f156001b8000006a7d7931a9f580068590001a0d70006763e1718d2003c633e800178bfce85c001d7165200b4570000014d3800052419b2144f200c5136f501413b6504f24d4a13c934484f1e31113c404604f0000f128af0004879149121e44384875793121cd00048461cb119d7c20457910e115cd6544475f08109d5d9c42737671012580c4042203101088003f75f080fdd5e543f735930f905b0c3d5f2c30e57cb0c392b6be0d447000305eec30b58d7342c35dc109daa52c27692000990c80c2642ec3096066502540200094df8002418400089f5e5421562d507d0b80c1e73593079cd0001e3c803078d703c1d67f930753b00c1d0160005d0c8001741803059f5ec4167d6c3059d5e4c1673593058f743c1635cc30513a00012692000390c80c0e41800035d5e4c0d3c803031aa4440c67f93030640000c18400030003100b4160f02ceec380b1560f02c3f8000a7914b029e44440a73595029cd64c0a7340f029aa4440a4e800029368000a41e00028eec380a3b14b028e24200a38400028d703c0a21ec30288780c0a15d08025fbc20097ec00025f5e54097914b025cd64c0971794024fb800093e800024e5000093600002478d2c0879111021cd03c086c94c021ae30c0869203021a330c0868200020fa0000770d4b0142500002430b300877f04017d6000055000001501b60054059c0143b67004f20
        else
          if i < 5 then
            0x6a0000aef70002bb0c000aec00002b858000ac0f0002ac2c000ab050002a4ac000a90c0002a420000a90500029dd0000a76700028bb0000a2ea00028394000a0d40002803c0009f9b0002769c0009abd00026348000980f00025eb800096f60002503c00092cf00024b0c00090df0002433c000900f00023b840008dad000232fc000880f00021c6000082d40001fafc0007dad0001eba00007ae50001e6b400077ad0001d6d80006ec30001b51c0006ce70001b3900006cce0001ab5000067ad00019ba000066e7000196080005cc30001703c0005ad40001680000057db00015f5000057cc00015f0000057bb00015e0000057000001538800050c30001338000044d70001083c0004179000103a000040e50000fe040003d820000eea00003af60000eb5c00035220000d41400033340000ccb40002b84000095f40002537000094d4000253000008ac8000200000007a740001e6b000078640001e0b0000700000019c5000066e0000179400004334000101500003ba00000ee500003b700000ed200003b440000ce6000032380000c0a00002cb0000096d000024c400008c700001d5400005880000161c000051800000cbc00003210000070400001b3000006a400001a60000068c000019f00000678000019a0000065c000018d0000055c000015400000520000013a000003cc00000f0000003ac00000d40000031400000ba000002e400000a90000029800000a30000026800000980000024c000009200000244000008300000200000007b000001d80000075000001c8000006f000001b4000006c000001a8000006700000198000006400000188000005e00000174000005b0000016800000580000015c00000540000014c000005000000134000004a0000012400000480000011c000004600000110000004100000100000003f000000f4000003c000000ec0000038000000d80000034000000c80000031000000b8000002c000000ac000002800000088000001d00000034000000c000000180000005000000079b6fe00e69a18039969c00dc4558036521e03d945580365000c3d7d9f8035b00000d5d3a0035145cdbd0ce58033c01600cd8000032e73400ca8d7003220dd50c749a8030722400c155c2ab014ec03c053b0030115600c043f802ff746c3bf8adafafc416c3bf10583efa21ec3be88780efa000c4bc455802ef35c00bb83f802ee01600badc130eea6fe00b90f743ee435c07b7000312cc68800accd7706b034afbab405802a43020aa71f0b0e8f7b90fa38d700280694009f8bab66787afe19c47d77e6900000994470025f7d60794c77eda504ec03940058023f000008cd8075a2d3bb0e8b1a48022a6b4008899f802211040087ce24061f37e0f87cd764e1e4e800878375421b15a0085c00312170000083cbfcea05590
          else
            0xac30011530c00452c300113c6800449af00110c600042ac50010a80c00429930010a03c0041e0000103000003f107000f8c3c003e162000f7de0003dd4a000f6330003d810000f1d34003bd0e000eed24003bb0e000ecd34003b128000e85400039919000e6460003940f000e18000037f93000d87040035dc1000d6c9c0035b05000d583c0035538000d54240035505000d1d400033f09000ceb0c0033909000cd80c00334c3000ccc240032f74000cbbb00032ec3000cb83c0032cc3000cac240032932000c8b0c00320c3000c7c2400319ba000c65b00031203000c341800308c3000c204c00306d9000c104c002fef8000be00c002f603000bd64c002f2c3000bc30c002ee03000ba04c002e609000b883c002e173000b7800002dc0f000b6cf0002d34d000b4614002cf86000b349c002ca0f000b1c18002c705000b0b0c002c20f000b0424002bcc3000af04c002bc11000aec24002b932000ad464002b3b1000ac314002af06000abc14002ac00000a9850002a4d9000a75780029b50000a64140029776000a4c140029003000a3b0c0028d36000a34240028a03000a230c00282c3000a04c80027e000009eb0c0027a0f0009bb0c0026e1300098b0c002611200097e240025d8a0009536400250d900093f5800245160008fb0c0023d940008ee4800239910008c0000022e000008a800002280000089d5800223cf00088efc002237200087b140021e10000874f00021b900008664000211a1000838000020c0f0008150800203c800080d0c00201430007ff1c001fd490007eca8001fb280007c3f8001eefe0007b5fc001eb3f0007a4f8001df3a0007730c001d2c30007464c001cf240007300c001c80f000714c8001c3190006fc28001bc0f0006e564001b53d0006cd34001b1050006bc1c001aba80006a6a0001a7a8000696a0001a3a8000686a00019fa80006749c0019d240006680c0019a000006630c00196c3000650000018f0600062c18001880f00060a34001827c0006070c00174000005ce680016e000005b0000016b14000594e800163b8000580000015d2600056e54001591b00056468001551800053cd00014f06000534300014600000504b400141060004fcd40013f080004f00000139930004e2b4001371c0004dc6000133180004bc200012d1e0004a2c000125080004941800122000004803c001200300047c700011d93000465a8001170b00044b0c00110d900043dec0010b8b00040470000fa000003e000000f6e90003c54c000e9b000039b10000e6c30003980c000e15000037d70000db92000364cc000d7080003383c000cd8300032ea8000c70b000316a0000c30c00030c20000c30600030c14000bfb40002fb14000be0f0002f30c000bc0f0002eea0000b7340002d6a0000b3350002cc20000b3050002c
    else
      if i < 9 then
        if i < 7 then
          0x764c07001b101c006540683f71019e3dc40661b70019865bc06617ce019563f4064e3ce016073580581ad6014f3b58053ccd60140e000046a7180115b50404564d501158b540438b1801050824040d20900d75348034f00300d3c000034e00300d38000034de0f00ceb0000336cc300c4e80c030e5680098dab002613790096d83c025af180096b46002458f200915ed8024511c00912c60024380f0090b80c0242c00008f4800023ae0f008eb800023a74f008e8bc40239eff008e5b0c022ec00008a830c0227c00008921f0018199400602584017eb93005fab0c017ea00005f7bec017912a005d5e4c017560f005d58000173400005bfe4c016f400005b06500165a0000590d600163e8d0058f9f001608ae0057ffa00159e000056680001598000056400001584ff0055cbfc0154a0000551ed801544fa0054a00001519d8005430000150a030054280001501d700534340014c36800530000014be000052c800014ad3a0052880001478000050500c01412c5004f8c3c013e14a004f843c013dd4a004f66d0013d994004f630c013c8c6004eed24013b149004ec4380137fb3004df80c0137318004dc0000136f50004d80000135db3004d76c40135d93004d732400860c300215ad000842c30020ec1400836c30020c46400831180020be4c008259600209040008180300204444008110e002035340080b470020258c008092a00200bec007f000001fae54007ea0f001fa6c8007e705001f5e54007d793001f0000007bd0f001eab30007aac3001ea658007a994001ea0400079911001e458c0079161001e4524007912a001e44440078cb4001e24640078793001e0e500077d56001de4140077394001db8000076919001d9e4c007600f001d730c0075c00001d2d400074505001cd6cc0073595001cd64c00734c9001cc490007274d001c80000071f18001c75900071b0f001c5e580070d61001c34440070afb001c1c60006f8fb001bcce8006ee00001bac90006eb05001ba30c006e544001b8c90006d340001b3dd4006cd19001b3460006cb93001b1c3c006c2c3001b0650006c010001afba8006bc00001aeb58006b796001aa584006a94b001aa4a8006a928001aa444006a593001a85400069f18001a5c200069400001a20000067f950019e6500066d1800199528006639600198e5000662100019852c0065f5000195e4c00656c90019583c006451000183dd0005f80f0017b30c005e94100170e40005bec30016d1f00059cf80016703c0059200001613fc0056b7c00155b3000556c30015280000538000014930c00512f20014380000506ef001413f800502fe0013e30c004f54f0013cbec004edb40013b650004e80f00136800004d0d30012f480004b8000012730c00497940012430c004852d0011e000004697a001194100045
        else
          if i < 8 then
            0x94000e13bb0c384e0000dd54800374fcc30d4d2000353020a0d4b60003529e000d00a4603363dca0c99375431092000c192d482f072fa0bc1c2a82f06e000bc048002e534f90b58ef382b157c10a95dda4287250509db2530276b7960990d30c2643403095f5e4c2575793095030002535c0f091ea650240dd500900583c240000f08daa4a02280911089fb000225a51808805800200be0307d228001f4320307d0600c1f4180007a096501e7eb93079f5ec41e6b603078f23141e36000075f5e4c1d7d600075ade581d6a911075a4e541d67f95074375441d0160f0740003c1c82b4a0720ac3c1c811490708280c1b7359506d3b30c1b4620a06a0ac3c1a824100655935418740000613f80c181960005d1f00c168311805a0ad281682b0f059ee43c167914b059e45241675f08059d580016735b1058f600c163c8c60560ac3c1573593055cd000156f40005569460154ed940549000015185b30545680015156c305455800150dd51054006c4150000f0511303c14016000500064c140000004de45841311cc3045eeddc0f4f003039da4600e5bc000390c8000e4180f035d2d400d73593035bed400d3dd62034f600c0d37000034dbd400d35c07031ea6500c73593031a4e540c4ed940313b30c0c4ec030313b0000c138000303f8000b82b4c02e08e180b8114b02e045240b8110e02df5e4c0b700c302db86180b6dd0502db6b0c0b6c19402d6ac600b4ec0302d390000b4dc0002d2a03c0b47ac302cf74480b3d99402cf2b0c0b3b4ab02cd7c640b35d9502cd73240b33f0502cbece40b2930502c8d5740b2200302c78d240b15d0802c058000b001b102c0003c0a7acc3029e5c140a794ab029d9ecc0a75c00029d5e4c0a734c9029cd1f00a70d11029a50000a67b2402956e300a53ac30294530c0a490c3029104600a416f7029058540a3ee00028ec4380a36000028d76540a35c9b028d701c0a34000028b5d400a2cd050288d4540a1e34b02878d240a192000280a4600a0160002616b2809858ca0260ac3c098259602609040098199602604444098094b025ff424097ec0f025fae54097be00025ede500975f08025cd2340967705025648000958a000254a83c09430ad02505b0c093ecc3024eec38093b161024ec4440938908024d88000935dc1024d701c092d75002491c5c0923c03024883300921f940248780c0921556024558000885c00021e452c087910e021e14140875f08021cd654087348d021b630c086cd18021ade58086b6cc021adb0c086ad4b021aad2c0869708021a503c08694000216a46008592000213a000084da00020fd800083bb4b020ec52c0837e00020d701c0823c030208d574082320002078c4408156000200003c077d79501df583c077b91201dcd65407714c301dc5040077000001dbf800073b14b01cd
          else
            0xed840a47a810291e4524a475f08291cd64ca37914b28de4524a37911128dcd654a373593289e452ca275600289cd654a17811828202438a079111281cd0009f7c2c3279e04609d2b20026c4983c98001c125cdf800963b149255905b89473c0024caf000930be03249e18009242e0024906000913c8c3244f200c9073593241845fc904bac324090800902400024055b0c900fe0f2403f8008f6f40f2353783c8c4340022e024448b37e0022cd703c8a21e03228630008a0dd502280c3e88a000c42280003c897d60f224006cc880000021df583c867d793219038008640a00215cd654857340f211ed840847910e20e02438837911120de4438837359520dcd64c815b800200048007f35dc11f91a8387d4bb941f1cd6547c4bac51f12e80c7b73c001e9d000079786001e55402c7947f091e202584783dd0f1e0dc00077735931dc9000077016001d4df8007467f951d19fe4c740fe001d00003c74000071cd9f83c7242e001c6024447167f931c59f8007023c031c00003c6f70d111bdaa4446f621dc1bc935886f23ec51bc568006f0000f1ba03f4c6e15e001b8006546d809111b0006546b014001aa0b5286a82b0f1aa04c386a811491aa044386a5234d1a9478006a4c9b91a564000694da001a209b0c6860f671a1368006785c0019d36800667f39c19602438657ea00195f754064801931891eb0c6133ac3180a383c5f55200178a54e85e284001744c0005a001b816520c345835c00158df800550160015158354531960714c3e000530be031490665052418c61490630c5241803148648005159000144e24045137e00144d94045135db1144d764c504f8001413b000504eb1814113c605021e0314055e4c50156c31403f800500dd501400cc204f6a94913d7030c4f5b2c313d6ac604f54e0013c984484f23f9413c78c384f15d0813c3f8004f0f6e913c3d5584f00195135b25304d6a94b135aa5244c094001302475c4c07db61301cbe84c069b6130183e84b6a718129d08004a3020a128af03c4978a03125c8a34496ec8d1252480c4881994121f5ec4487d793121ef43c487b3a0121ea6504879cb6121e6c384875600121cd64c487340f121b06504854cfa121528004852f4d1214a000484d29b1212600048469c412117bb8484460f12102800484060011d368004738f4611ce0e88473811b11cdf83c473700011cd76544735cc411cd730c4735c07119e44384675795119cd6544637e03115ef4484575795114d7000447911110dcd64c4174905105d183c4152c00105398004078118101d9800407659c101d8800404b00010119f1840425b20fdef4483f7bd0f0fdee43c3f7a9960fdcd8003f735950fdcd03c3f693950f8e68003e192000f1f2c143b7b4ed0eddebc43b770c30ed8b5e43b6158f0ece9f083a420c30e52a314394
      else
        if i < 11 then
          if i < 10 then
            0x5513a001544ca00550935295424d0f550003255306e005492bb0d5167e0054531801514a6c35451a765503bb49540dfe555037e00540d80015035d9353d9f8014f4d600538f08014d6c421530d14e94b072fa5283e001495a000525050014938901524e10014935c0752037541476f407518f1641463931a511a3801437d79350d3500d416d705501a40013f080004f93ac653e4eb184f8564713c4ce004ed8a5f93a697064e4fa83d383c1184dcea30d36030fa4d59fe55347d8004d14780133566d54c558361304f0004bd5402d2f42e004bd060012e3db944b8f26512e3840f4b8d76cd2e35cc34b8d703d2e35c074b40001d2c7d6004ad3c0012a016004a49343d290000049cd8001264e80049805801257d607491d3001238450748e114152167e07481d73112075c0f481d70012075ba247c058011e24d294789343d1d19000471cd03d1b4fb0346d3a0011a7811846492f2d165380045558355114e80044513c611121e0344455801110000f4413a0010e21f964380030d0d596004308780d0c19000430000010b7d60742613c75098478e4261141d097c593425ddef9084880041d4ab0d063e40a418f4001053bead410d9aa90339003408f58010237e00408dbd410235cc3404f8589013dd12404f6b2d013da10404f6651013cb94404df83d0135c0f404d700100384003fcdf83cfe7d6173f1f8000fc7d7933f1807a4fc4873a3f10303cfb7acc33edea318fb757953edd3000fb625c93e9282bcf9520003e2133c4f8835053e20cba4f7855183ddf0040f647ac33d89f000f42b2003cc9f000f284f1f3ca0ec14f0355053be05b30ef816c33bcc2c14ef2af053b9ff800ed527273b024800ea5f6c33a52a704e80000039d3e03ce74f6fb39d3b30ce74280039c86e40e720a0339c56468e710118399d0000e549203391e800ce475f08391d5e4ce47359338c98448e324d4a38c934a4e324d1238c87e50e31e34938863c18e181810385f5e4ce17d6003859581cde6b2c3374de800dc2840f370a1000dc26c0a3704a800d9842c3360fc424d82cd2735cabc1cd72ab1b3590730cd439600348ea30cd13e80034208000d07f80033d94ef4ce41afb3340bbe8cc084aa3301af5ccc01400329875c0c9130003211bb04c7001da319fdc60c508bc1311fd26cc3639ce3098e2b0c10007c30202438bf8090e2fdaa52cbf67f952f9f6000be6a90e2f5d5800bc756002ec04800ba35dc12e5aa52cb8692002e19fe54b77d7952d9a2000b60be032d0f743cb437e002cdf5e4cb30dd502cc0b3e8b3000072c8d730cb235c0f2c40003cb0692002bcd701cae6f5932b864000ae156002b80003cad6a9112b59f83cac692002ad0d80caa35c072a5b1c3ca923c032a400000a8809492a202438a87ea0029c00000a68090e29602584a57d793291
          else
            0x8c3802316b8cc8c0ffd422f536c38b9b24a62e693b18b4dfec62d35cc98b1a5c1a2c67f938a59278a285c5908a13e002284431a8a03f80227001938998c77e2537e00894d7002240000788c87b0e2267f93881063121f43e0087cf6b1a1f3cac687cf23121f3700087cd94061f360c387cd7c661f35c0f879550021e4ecc38788dab61e156c3874d70021c60bb586d8bc0a1b4ec008697cb0e19613798656d83e19418008650583e183731885c8780e17005198594e0021567e0085158356133dd4a848c230e0f3042b83cc00020f2fcad83c99cea0e5cef5835f88020c7560082df5e4e0a00000825cd002080000081d1737a072ec00819cd64e0463e1781183d9e036f5678094cd9e01001d1801f1c9dff001d27f854001fd05d9d7f000001fb75c0f7e963001f90fe007e400001f8108007ddd2d41f6754ca7d055801f35a6007c9df83df138f7d7c1ceb29ef4e8007bc3f83def0dd507b931001ee000007b563d9ded3bd0e7b4ec585ed37fb17b4dfe55ed35d937b12780dec3f2037adc264dea718217a4bb801e914a037a158355e750c0079cd7001e624d4a79837541e53e800790da801e358fb678976b65e10fe0078147801df8279477400001db21e0376c55801da73600769cd01dd984507761d703dd873600761cd01dd7527277589343dd60000074c9f001d21e13b74547801d07d60073c05001ce418c6734f2315cd35c007313b651cc4bb9473113c61cc21e037300003dcc0000772c05801cb0000072847001c9746c3720adaf9c739d4571906001c537e007113a001c423cc571087b0dc421e0370def801c25e3d0704fecd9c0358be6fdb7c95bc3f8c36f0ceb0dbb3f6006e45103db86322d6dcf9ce9b737c006d8d14e9b63020a6d8bf2b5b57d54d6d214801b48494d6d205001b36e7936cd733d5b35889d6c57f03db040c0f6b94e001ac85f276acabc9daa586c36a55ed95a843cc269dd4021a575600695cd03da45bec36910a001a4404c368c00001a27d7936891e03da1806f7681f583d9f756006780003d9d45cd26748780d9c5cb986698348d996e8c36612d801977d60f654d7705947ec006494f8019159000641a48018e7d7c1634d76d98c35dc1621cf8018715e0061991f9d850200060cd40018202efa604208018007a456001c2a97f793dc5f9a38017e682005f99f81d7d016005ec014657a016005dcf200d75000005d1a00017367e005c94e00172156005c80580170590005c136801703e10f5bd9f8016e67e075b989f716d58c005b12d00d6b2d5505a8d3b0d690920059c0064d6632e00595a880d643aac358dac00162060fa5852e80d600120057de18015e51000575d24155c75600571cd6555b11d9356c470015a1260f5640070558568d556158355573c8c355cf2041564e8005592e001561560f5580000d55
        else
          if i < 12 then
            0xc0000fcf00001f3b15600ce847003397b94ace0e75173621e03cd4f843f3458c00ccd3a0033274ecacc51b30f2f5a600cb4ac8032c637cecac007072824d0fca05683f2800000c9c4500f2658f67c99368032526400c91060032350c00c8cf2b172136a00c819605f1f65967c7a0a43f1e58fb6c713381f1b3a8c3c6855803198290fc65fbc23197d793c65f58031951e00c60d80031715600c593a00314804c3c4dfa803137d60fc491737711000c3c41f5e4f0f53000c38000030d41000c312730f0b0dd50c2800003097ec00c21d6e8b061340fc102f80f0341803c0d060030237e03c08dc0030236f50c08d80030235cc3c08d703f014f800c0455b0f0021e03c0055b0f001560fbfdd183efd11c00becd730ef97d793be1fbc22f771b0fbd8ddb2af547603bd1bf49ef35c590bc95fb0ef255ec3bc53a002f101600bc15e322ef3c8c3bb400002ec35c00ba9bd802ea5094dba59cd42e871200b9d9be4ee64ec03b9913c72e60fe00b9805802e600195b9533002e437e0fb90dc002e436000b8c0001ee2374cab84d7002e037e00b7c00002de35c00b74d7002dc01600b6dbc03eda69200b65c430ed869200b5de1802d637e00b5400002d473400b4d8ad9ed234afbb4487b0ed101600b419fe4ecf51661b39a5002cd68400b31a2c06ca6ab11b29aa43aca69708b24df802c76ae00b199f802c54f000b142f002c435c00b0c00002c2603b5b049352ac035c0fafd1d80ebe6f600af401466bc6f600aecd703eba0fe00ae455802b873600adc9c2fab63a4bead4de002b410800ac936802b169200abd1e002ae47603ab158356ab6f600aa8d700ea90fe0faa437542a840200a9c87b0ea700000a985483ea54e194a909b02aa42673aa9052472a37cccaa89946b2a13f4c3a80ff30e9f31bb7a7601bde9b6f0c3a69746f299186c3a5dcb4929772b24a59e7802955d8d9a51a4802936f400a49f5e4e9173567a41c6c3e8e63e17a38df83e8d4260fa31bd0028b32400a29f3c9e8984a00a21ec366877c80fa19c0e9285582c1a11a48028349a00a09e97728169200a052983e7d692009f59fe4e7c69c009ed3a0027a016009e40030e77001d19d9816b275060fa9d417aaa7476c009cd81eb27205b9d9c0c90026f138009b93a0026c67e009ac040026a156009a80003e69016009a055e4e68156009a00003e67560d899d583566315600988000025e35c00974000025c0000096c000025a655ac964fa002566d40f9544336a5400000949f6002514a40393dfb0024e69200935f68024c7ef0192d603fe4a0fe00924f743e4935c0091d9f81e46209189154e002448279490df58024201400900050023f156008fc375423e24d0f8f53b8023c35c008ec3f8023a1ba0f8e5a5002395420f8e1d70023767f938dd9f802365c5908d5a5c0634697018c
          else
            0x3a883da8e9c7e2c7a6839a8e947df83a40a19de8cda003a2273d1e859ff47a066800e7d783679e57d66e75360039c623e4e60000039773325e599d30f9572507e519f30f9466b25e4d9dc1f9238de5e45c94179067106e3dcd7478e5bad6e34f758b8c65767e2d74ef38a850b4e2593eb7886f0c3e195bf8f8567e69e109a003835e7d0e09ce3f38147212e01970037f32400df85a0037d51c00df1f5e4f7b3f600de8c98037a3240fde5f48037875600ddc00003767ea00dd5cd8037573407dd1cd64f7311d93dc8df803704ec03dbc000036e4f800db4000036c73407dad1f0036921e03da40580369000c3da40003f6900007d9c4800f654e800d916946b6455d90d8df5e57626a90ed840b3eb605c8f4d7db1c3f5f67f93d79b1c3f5d67e00d70000035a0fe00d68003135900000d6177b675847403d58d701f5500007d51797435346b93d49f9003506668dd3d038034e51b67d3571e674c47003d2d87f9b4a41200d28d7003497a003d1d49c9f462bc07d1400003448478ed0cf500343396c3d0a0ac3f427d60fd0952003424440fd04d7003407d600cfc050033e418c6cf4f22fb3
  else 0

noncomputable def first (i : Nat) : Nat :=
  if i < 3 then
    if i < 1 then
      0x2eb318e708400bacc631821002ea318c608400ba4c631821002e8318c608400b84c631821002e10000000000b80c631821002e00000000000b58c639c21002d6318c608400b50c639c21002cf318c608400b34c639c21002cc318c608400b2cc631821002cb0002100000b28c631821002ca0002100000b24c631821002c8318c608400b040000000002c00000000000adcc639c21002b6318e708400ad8c631821002af318c608400ab8c631821002ad318e708400ab4c631821002ac318c608400aacc631821002aa318e708400aa8c631821002aa0002100000aa4c639c21002a9318c608400aa0c631821002a10000000000a80000000000297318c608400a58c63182100294318e708400a50c6318210028f318c608400a38c639c210028d318e708400a34c6318210028c318c608400a3000084000028b318c608400a28c6318210028a0002100000a24c63182100288318e708400a20c631821002810000000000a00c639c210028000000000009d4c639c2100275318c6084009bcc639c210026c318c6084009acc639c210026b318c608400980c639c21002600000000000784c631821001e10002100000780e731821001e0318e708400780c631821001ce08421000007380008400001c1318c6084007040008400001c0318e708400700c631821001af00021000006b80008400001a1318e708400684c631821001a10002100000680c639c21001a0318c60840068000000000018f318e708400638c6318210018c318e708400630c6318210018c0002100000604c631821001810002100000600c639c210018000000000005bcc639c210016f318c6084005b8c6318210016e00021000005b4e7318210016d318e7084005b4c6318210016c00021000005acc631821001610002100000584000000000160000000000053cc639c210014f318c608400538c639c210014e318c60840053800084000014d318c60840053400084000014c318e708400530c6318210014c00021000005280008400001410000000000500c6318210014000000000004bcc6318210012d318c6084004b0c639c210012c318c6084004acc639c210012b318c6084004a8c631821001210000000000480c63182100120000000000043cc6318210010d318c608400430c6318210010b318e70840042cc6318210010a318c608400420c631821001010000000000400c6318210010000000000000dc00000000003600000000000d400000000003400000000000a40000000000280000000000084210000000021000000000005000000000000e39ce70840003821084000000d000000000002c00000000000a00000000000200000000000031800000000004e73182100000318e708400000c63182100000084000000000007380210000000021000000000000000
    else
      if i < 2 then
        0xd39ce708482084c6318212082108421000820840008400206c9318c6084816a4c6318212056e39ce7084810000000000201aa318e708480628c639c212002d00000000800a4000000020009000000008000000000001e821000210007908400084001e021318c60847808400084001b81601ce00846e05007380211b80a0000000067084e739c2119981318c608466084e739c21198210842100065604c631821194210002100064604c6318211902100021000635acc639c2118d4a39ce708463528c639c2118c2139ce708463084c63182118c210842100063084000840018581318c60846108400084001840001ce00846060000000001812000000000604040000000181000000000060084c63182118021000210006008400000001800001ce008460000000000016c2100021000590840008400160210002100047084e739c211102100021000425ace739c211096b318e70844258000000001094a39ce708442528c639c211094101ce0084420dc07380211083501ce0084420a007380211082139ce708442084c631821108210842100042084073802110821000210004202c07380211080a01ce00844202007380211080001ce0084416b8c6318211040000000000406840000000101210000000040400000000010021000000004000000000000e800000000003900000000000e000000000002f530c6318210bac1000000002ea8400000000b9c139ce70842e70407380210b9c1000000002e6bce739c210b961000000002e50400000000b901000000002700000000000980000000000240000000000088210002100021bb0e739c21086e839ce708421b58e739c21086cc39ce708421b20e739c21086ab39ce708421aa4e739c210869439ce708421a34e739c210868b39ce708421a20e739c210867539ce7084219b0e739c210866839ce7084216a8e739c210856c39ce7084215ace739c210856139ce708421580e739c210854a39ce708421504e739c210852c39ce7084214ace739c210852a39ce708421430e739c210850b39ce708421420e739c210842801ce0084210842108400084210840000021084073802108421000000002103407380210840801ce00842100c6000000084000840000021000073802108400000000001a0000000000064000000000018000000000003eec318c60840f780000000003d4c318c60840eb84000000003ac1000000000ea840000000039e1000000000e704000000003961000000000e504000000003921000000000e404000000001c000000000005b24c631821016a9318c6084057a4c631821015b6318c6084056a4c6318210140000000000046a0c6318210100000000000030000000000002ef318e708400bbcc631821002ee318c608400bb4c639c21002ed318c608400bb0c63182100
      else
        0xeedaa08421003af7000000000e96a000000003a44000000000e81d539ce7087a06dcc639c21de2c0000000036e5bce731821d99aa0842100365a24c631821d95a9318c608765024c631821d92e000000003625000000000d85ea318c6087610000000000d81ad318e70876043cc631821d8000000000035a6a82108400d694939ce7087447a42108400d094000000003410000000000d0000000000032fb30e731821c95aa08421003246a0c631821c9008318c6087237a42108400c8d4000000003225acc631821c896000000003216a4c639c21c8589318e708721624c631821c840000000003206b4c639c21c818c318c6087206000000000c800000000003187a42108400c61aa084210030f7000000000c12e00000000302ad8c631821c09f6318c6087024000000000c0821318c6087010000000000c01b639ce70870000000000007e9c108421001ef7bc21084007bdef00021001ef73821084007bdce00021001ef638e7318217bd4e318e7085e7b3c210840079d2f08421001e643c2108400795c108421001e4738c631821791c108421001e4538c6318217910f318c6085e0b840000000782c100000001e0a840000000781c100000001e06bce739c21781a100000001e060400000007814100000001e048400000007810f318c6085e040400000007801400000001e003400000007800900000001e00200000000765e000000001ce7bc2108400739ef00021001ce7382108400739ce00021001ce638c631821715c000000001c4700000000070de000000001c37000000000709e000000001c1bb4c6318217054c39cc6085c1530c631821702ec318c6085c0b8000000007010000000000e5728c639c21395aa318e7084e47acc639c21391ce318c6084e2b34c63182138a8d318c6084e27d8c6318213896000000000e2528210840038821318c6084e0734e731821381ad39ce7084e06b4c639c21381ad318c6084e06a8c6318213810d39cc6084e00b400000003800c00000000e00000000000319ab318e7084c56a82108400311ab318e7084c46acc6318213100b318c6084c3480000000030981318c6084c2500000000030821318c6084c17acc639c213040000000000c060000000003000000000000ae05c00000002b80800000000a56b4e731821295ad318c6084a5630e7318212958c318c6084a3b80000000028ec000000000a3400000000028c2100021000a3030e739c2128ae000000000a2b000000000289ce318e7084a2500000000028821318c6084a208400084002880d39ce7084a1084c6318212840000000000a0ba0e731821281ad318c6084a0630c6318212818000000000a008400000002800000000000846b4e731821211ad318c608484630e7318212118c318c608484084c6318212100
  else 0

noncomputable def middle (i : Nat) : Nat :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        0x60003821081c10420e080007021083810001c01080e0042070010838000019fe760cfc42067e10833f00019f0000cf021067800032a0001939c00c9cc0064a00032108419080005ac4202cf9d8160d680a56ce052b470295a2814acec0a564e052b18029461014a1080a00c005000001fa2100fc10807e00e03f00601ce7380e731807298c03936101c80300e3108070e8203836101c1a080e030407014203808101bc2100dc3000650da0318e7018c6300c61680621800310a001867000c31080611c00304e301827000c109806018003008301780000aad3405565a02ab1801541680a56b4052b180283f90141f000a0c04050000027da6013ad3008b00804565a02282d0108d6808468004231802001b010000007c0840339c6019b6600cd930066318031842018c0000c221006108403080601840000c031806010803000601800000bc31805c08402e000012f2c008c53004613402280001130300882c0042fe40217c6010be00085900042c60021606010b010085800042108021042010800008200004008402000000f800007a21003d00001e0c600f02100780d803c00001580000a88d004fb00027d00013980009b61004da08026c840131860098c1004c508026204013084009818004c0380250000120000088000043a00021108010842008403004200001fd0c00fe40007ce0003e31801f10800f842007c03003e00001ed0000f340007863003c21001e09800f042007800003bb1801dd8000e9c60074e0003a21001d03000e8000071a6003840001c10800e04c007021003801801c00000c6000060ec003031801808400c000002f2c0015b6800ad3400510c001f60000fa00007c80003b00001ce3000e700007300003940001c80000e230007108003874001c22000db08006d040036420018e3000c70800613400308c0015ad000ad100056300029c00014610008230003f90001b40000ce30006700003330001988000ca00006318003110001884000c2400061080030000017ca0008c3000431800211400108400082500040000013800008c6000442000210800100c0008000003f90001f30000dec0006cc0003650001b20000d840006c000035a0001a60000d1800068a0003440001a18000d0800068200034000019d8000ce800065a0003270001930000c940006460003220001908000c8000063600031a00018c0000c1800060a0003030001810000c0400060000019a0000c600003b40001c60000e100007000003300001840000c0000051800028400014000008d0000438000218000108000081000040000019c0000c600005b00002d00001600000980000450000220000108000074000038000016000009c000046000022000010800006c000034000018000006800003000000e000006000002800000c000004000000
      else
        0xf220e07900803583f91a80000cfc3846711c233836119c0508ce02046700303314391984118c9d69864e34c32000018f8108c7c000635084319ce018cc230c650b463284c318c2118c6000c6008463000631800018ba108c4738062269a3108211884000c4008462000030fc00187c000c3d00061580030a80d184fa00c27c00613940309c42184d908c2628461309a308c211846000c2213461104230880017fa108bfc0845f39802f9c2517cc020be50005f10422f880017c2000bde0845e39802f132d1786108bc20005e08002e9c271746108ba2c005d10422e88001742000b9c1085ce0702e7021170a108b8420c5c18842e0c001704210b820845c10002e0400167e108b3e0845958002c8c211646000b220005908002594cd12c81689621084b104225142211f80188ea03447398a238ca111bc4188c631046314e230ca311846188c23004611062308231183b008c1d0046094623048311824008bc0ec44084221fc0010fc10887d08443e04221902110c610886300043084221840010be00085d08442e0422170001085b00842d044210b42108211084000841084420800207c21103a10881d00040e042207000100fb008060104018002008000fcac607e2d683f10841f88000fc00007de2e83e00421e88420f4000079c0003c08421e00000e4a00057d0002b58c615ac420aca06854a1082739ce139cc609c06084e02842700081374c009979204cbc602631ce1318c6098a1384c409c2611c01304a3097c0004a56b4252b1812882309440184a200024300812118c08ce7004673002336c2119b4108cc26846606823300c1195ad08c030046010823004211800308c000043c000213986109cc0084e210426cb021118610844208421d042108421081a108403084200041e00020e80010700008318204183902039c6101ce0080ac6040200020068010030008003d040010820007410002108000184000001fe8840ff42107fa0003fc1081fe0420ff01b07f80003ea0001f308c0f980707cac603e50001f20000f8f6007c62103e30841f18000f886307c41083e1d681f08840f842107c20003e0d101f00c60f804207c01083e00001ef6f60f7b5a07bc2103de0841ef01a0f780207bc0003dd1081ee8420f740007b99003dc18c1ee0840f700007979603cb0001e50000f1cc0078a0003c40001e18840f0c2107841083c20001e0eca0f075a07821083c00001d5e580eac0007540003a7c9c1d3e0e0e9d82074e7003a729c1d30880e9807074ad683a56301d28000e8c6d07463603a31081d18420e8c0007442103a20841d10000e844207421083a10001d00c60e804207401083a000c1d00000e70c0073821039c0841ce0060e7000071600038ac341c3ece0e1ce0070c038385d881c2b180e14c2070a1683850001c18840e0c2107
    else
      if i < 3 then
        0xf8c639fc631c9e318c6f18c2278c538bc60187e300c0f1804078c008bc52b5be2958cf14791f8a2003c439c5e2118cf104c1787e00bc30043e18003f0c000785e10bc2e843e11ce3f08e70784710bc23849e114e2f088007842d07c21043e10800f082007840d03c20043e10003f08000782600fc11801e08800f042217821087c1081be08403f04200781f213c0e843e07400f030427807383c02b19e00c42f00600780210bc01043e00800f001a07800283c00109e00058f00010f800003bfe8c7dff442effa0077fc18fbfe085df9841efca13f7bd10bbd0001de0021ef0001f56b10baa5085d50000e9ce6374c631ba611c1d3033ae94ac67484633a3308dd18c00e8c001f441087a13847d08421e84200741c18fa02b19d01426e80010f4000039e284dce8c00e74010f3a00039ce085ce7021e73800738710b9c29c5ce0c6ce70631f38310b9c1843ce0b65e7042173810879c00c1ce0021e70006738000f9c0001c5ac42e2942171400038739cbc39cc6e1ce22f0e006f865ecbc318e7e18c6370c2383860e89c300a0e1804070a563384235bc2118ce10463707d00383e043c195ade0c001f060003820001c08800e042217021087810801c01f40e00e707006d1b801885c00c00e004007000203800043c00004e000006bfc0875ef085af7821d7ba216bdd0875e2b19af0c42d784006bc000f5df085ae9b41d74000694a10b46318da2958cd08ad6e821087403035a00021d0000027de3ed3ef0069e73184e7fbc27263892b0e30929ca74940202465309222804900060480000214521102269a811341408806a04400102104280930d4042211fa36b4f90800752b223a8e711d47308e656da7288e13942001c64d34e3201a7190003888069c42d80e2035a702c023800001bea318dd118c6e800d37399c9b9cc60d9118c6328cd30000017fd368bf314e5f98a62fc25d17de2e8bd314c5e8ca02f42531786298bc018855af402ac9fc1564f98ab264c552bf92a95fc154acecaa5636552b182a9450154a200aa27f255130629ffb194fed8ca7f18653e36329f06194e4310a7214e5380c428cc631460d80a25fce5104a0288050143f334a131885098a72846519422d8ca111865087632843b0142128ca109405084802838701406298a019c05003602801901400600a0014050008028002014000e8a0004a4ff5a127fa7d13e43189ef1f44f78e5274e4393a51f89d28c24e8da4274463139c1909c218c4e0064267e20916bcec8b598c45ac842295a2914a2e88a514a45288421b84390c431085564a420cc620ce6310603048211824101a42042021000d8c8006c240034120019d1000c8c80064240008120000290000107fe0003f80001f86000fc20007e00803f00001f4a000fa30847d18003e80001f38210f9c0007c28003e003a1f00
      else
        0x1ff98c1ffc4217fe0003fdf9cbfee305ff70017fa738ffd39c1fe9ca2ff4e26ffa709ffd3031fe9421ff46307fa310bfd1843fe8c00ff44c17fa2117fd1085fe8825ff4410ffa118ffd0807fe8003ff40007d6b18feb5885f52842f9ce73fce731be718d9f38004f9b8607ccbc9fe65e31f318c6f98c53fcc0d83e52b5bf2958cf94470fc870ebe42341f2118cf904007c7c003e3308df18c00f8c3b07c6010be30007f18000f8846d7c40003e13847f08800f842217c21087e10801f07821f838217c07f83e03e01f01ce0f80c237c05633e01801f00021f800007be5087df0043ef8000f7bc217bde087dee885ef7400f78271fb83003dc1001ee0021f70000796b10bcb3631e52842f1ce6378e200fc709c7e32f0cf19466
  else 0

noncomputable def last (i : Nat) : Nat :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        0x83ff00020e74000801d0002000400080000001fffc0007ffe0001fe8c0007fa00001fe780007f9d0001fe700007f5d0001f1f40007c3f0001f0780007c1d0001f06c0007c080001f0000007bdf0001ef780007bc90001ef100007bc30001ef080007bbf0001eef80007bbd0001eeec0007ba30001ee840007b9e0001ee740007b840001ee040007b7e0001ed7c0007b430001ec88000785f0001e0fc00078230001e08800078210001e07800078020001e00400077de0001dd80000775c0001d00400074000001cffc00073e30001cf0c000739e0001ce00000735f0001cc00000703f0001c08c00070030001c00400070000001bc080006c220001b0800006c000001ac8800068090001a00000067a100019000000638400018d940005bc200016c8800058020001600000017fd00005ff000017e100005f7800017dd00005d000001721000051fc000147e000051f4000146300005188000146100005180000144100005100000143c00005084000142000005078000141c000050080001401000050000000fff00003ff80000ffc00003f840000fde00003f700000fdb00003f080000fc000003e8c0000fa100003e800000f8000003d8c0000f6000003d000000f20000031840000c3f000030980000c240000308c0000c22000030840000c20000030780000c040000300c0000c02000030040000c0000002ffc0000bfe00002ff40000be100002f780000bdd00002f000000ba300002e7c0000b4000002c840000ac10000217c000085e00002110000084300002108000084100002100000082400002084000082000002078000080200002004000080000001ff800007fd00001ff000007fb00001f9400007e100001f7800007dd00001f7000007c200001f0000007a300001e8400007a000001e78000079d00001e70000078000001d80000072000001c04000070000001b0400004810000118000004410000110000004240000108c000042200001084000042000000ffc00003fe00000ff000003e500000f9000003e300000f8800003e100000f7c00003de00000f7400003dc00000f6c00003c600000f0c00003c200000f0000003bf00000ef800003bd00000e8c00003a100000e80000039f00000e74000038400000e00000037f00000d9c000036600000d80000035e00000d00000032300000c88000032100000c80000030400000c00000009d000002700000082000002040000080000001f8000007d00000190000006300000188000006100000180000005f00000178000005c00000110000004300000108000004100000100000003f000000f4000003c000000a000000240000008c00000220000008400000200000007c000001e00000074000001c0000006c00000090000001400000040000000c0000002000000040000000
      else
        0x100842e0002108420084210402108400083f074020fb6500823ffc0208fa0008230080208c010082300002087e100821f0002084440081f0700207b8200802f000200804007c000001effa3007bf00c01e8bde007a200401e807f007a018401e801c007a000801e787e0078007001e001b0078001801e00040076000001d7bde0074000001c80000070002001300000047fff0011fbdc0047e1fc011f8630047e184011f7650047c0000118bff00462f840118bc200462efc0118b650046200001187fc00461f7001187c200461e8c01187a000461e0001184640046118401184600045fef00117f7c0045ef700117bc20045e0f00110be100442f00011082100442080011006100440180010fffe0043fe8c010fbde0043ee04010f81e0043cffc010f03f0043c000010dc0500421f8401087c000421d00010842200421084010842000420ffc01083e300420f0c01083a0004200100108002004200040108000003fef7400ffbc6003fd09000ff400003e1e0400f839d003e0c0000f8003003e000400f8000003da00000f043b003c000400f0000003bfef800effbd003bfe8c00eff9d003bfe1400efc5f003bf17800efc3f003bf07400ef39f003bce7400ef361003bc17800eebc2003b710c00e97dd003a3f7800e8c3f003a307800e8c01003a210c00e87dd003a0f7400e805f003a007400e8003003a000800e80010039cf8c00e700000383ffc00e0ffe00383cf800e07fd0038110c00e001d0038007000e00000037ce0000d8fc00036110400d83dd0036002400d80000034000c00cfbdd0032110000c801c0032000000c739d0031ce0000c0c200030110000c0000002bef780037bdf000de1f8003781e000c2000003047d000c11100030440000c10840030420000c00700030005000c000400300000007fe74001fc1d0007f000001fbdf0007ef74001fbc20007eef4001fb820007edf4001f85f0007e074001f4000007ce00001f0430007c000001ec0000063ffc0018fe500063f880018fe100063f0c0018fc000063e000018f6300063c800018c04000630040018c000006200000187fd00061f9400187e200061f8400187dd00061f0000187bd00061e80001878000061d0000184430006110400184400005fff80017c5e0005f1000017bde0005ef740017bc20005ee8c0017b810005edf4001785e0005e10c00178410005e09000178210005df74001745e0005c18c0016c40000451840010fe100043f100010fc0000430900010c23000430880010c21000430800010bc00004210c001084000040ff400100440004010400100400003fffc000fffe0003fe8c000fc400003ef7c000fbde0003e178000f81e0003c000000944100023ffc0008fc200023c800008c010002300000087e10002111000084400002108800084210002108
    else
      if i < 3 then
        0x7ce11f7653847cffce1197ff38465f84e1197c038465e80e11972238465c80e11940138465000e1187fb38461f8ce1187db38461e00e11848238461204e1184803845fdece117c283845f098e117bdb3845eef8e1178813845c20ce1117fe38445f84e11142138445080e11008037ba518cdcf9463373851fcdce0002370c0070dc1146131fbf0fcc7e801c31c7ef7cc71f3ff31c61180c71006031c3f000c70fbde31c3ee78c70f76031c3c000c70842331c21088c70842131c21080c7083ff31c20f0cc7083a031c20e00c70800231c20004c70800030fa5184c3e146030f85080c2f6b5f30bbf008c2ef7db30ba1270c2e1463308c2ffcc230ba3308c2004c230800308c1ff0c2304613085fe6cc217bdb3085ef08c217bbb3085ee8cc21789c3085e204c21146130845180c20eb5f30825004c030001300c0000c01940130045084c0114202f7c5188bd10bfb2f39cd6cbce147f29c23f88a708c0129c23000a70786128fc2104a3ef09c28fa51f4a3e946128fa2104a3e789c28f85190a3e146328f85188a3e146028f85170a3c146028cdfef0a330be128cc210ca33084128cc2100a30fb6528c3e16ca308c8128c1ff88a307bdb284c2000a117bdb28445184a11146028045100a007bdb2801cf8ca00739b28005e04a00178028005c84a000481277a51f89cf809c273851f49c003c22700027087000642047ef6c8119461204651808001421200002001fc800007c001fc1f0000007bdef781ef6f6707bdad781ef6b5c07bd8b001ef000007ba518c1ee884307b8518c1edfbc907b021001e00000077fd0801df885e077e00001de881e074630001d10840074230981d01400074020801d0001c074000081d00000073e00701ce739e0739ce701ce705e0739c10c1ce703f0739ae9c1ce147f073830fc1ce0afe073820fc1ce043c073800701cc83bc07061f701c187bc070230fc1c08c1e070200741ad787e0680000019cf3880640000018e705c0631ce2018000080536002407f800001fc000007e845e01fa007407e000001f000000718c6001c63000071084001c40110070fbdf01c3d100070842101c2108007083ff01c20004070800001c1ef7c070042101c00ffc07003fc01c0000003feb4700fe318403effa300fbf1f403ef7dc00fba1f403e885e00fa210803e884100fa0f0803e807d00f9e1f403e17fc00f8210c03e084000c7fc08031f87d00c62104031884000c3ef780308c2200c20f840307c6000c05f00030174000c02f000300b4000c0208003003fc00c0018c030006100c0018002f084200bbf07002e8bdd00ba200402e847d00b9e27002e787f00b7ef7c02cf3800085fff00217fbc0085fe740217c600085f1700217bdc0085ef080217bbc0085ed70021787d0085e1700216b21008431840210c6000842ff40210be
      else
        0x3f9a947dfe6a0027f4d947dfd360027e1c0008f84c0007bef0000ef38006f7dff47ddf7e30ff7dcf07ddf4c30ff7d08fa3d9f830ff6708003d9c2000b600141ed7bde27f5ef0fffd7bbd2775eef47ed7bbd0775ec8008d73c5ef74210fa3d0478fef4000425d000006f4000006cff7ef273fc147dcff00d9f22e1463c60000027ce73879f38006cff000003fbdef18fdc14283f400008fd000003f3e006cfc187bb3f061e10fc1144139fe0004e7f800039fbfef8e7e8fde39fa0074e7e0fff39c7fff4e71fbdd39c63e00e718c0139c63000e7187fd39c61100e71783d39c40100e707bde39c01f88e70042139c01080e7003ff39c00e00e70000139c00000e3e809d38f85100e3e142038f05080e2effa338ba5004e2e1400388df000e23781d388c3ffce230c00388c1100e217bc23885e274e21144138845100e1ffbc6387bf0fce1efc03387a0008e1e5be238785000e1e00043878000ce1e0002386a0004e137c3f384df080e137c00384dee04e137823384de078e1373c3384dc0fce1307e1384c1f78e1307c0384c1d00e130422384c1084e130420384c0ffce1303e3384c0f00e130004384c0004e1300003847f06ce11fbdb3847e2
  else 0

noncomputable def current : Bytes := ⟨instructions, units, roots, retained, tags, entries, first, middle, last⟩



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

