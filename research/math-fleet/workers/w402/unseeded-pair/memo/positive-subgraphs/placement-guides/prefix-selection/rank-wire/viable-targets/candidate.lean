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
    if withoutBits targets used = 0 then targets else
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
    have live : withoutBits targets used ≠ 0 := by
      intro empty
      have gone : targets.testBit last = false := by
        simpa only [pruneRows, if_pos empty] using removed
      exact Bool.noConfusion (present.symm.trans gone)
    rw [pruneRows, if_neg live] at removed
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
      have lost : (withoutBits targets choices).testBit last = false := removed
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
        simpa only [if_neg terminal, step, choices] using removed
      let closed := fun w => (endpoints neighbors depth w (used ||| 2^w)).testBit last = true
      have one (w pending : Nat) (before : pending.testBit last = true)
          (after : (step w pending).testBit last = false) : closed w :=
        ih w (used ||| 2^w) pending before after
      obtain ⟨w, hit, found⟩ := scanRow_removed step last closed one 22 choices targets present gone
      obtain ⟨mem, free⟩ := available w hit
      refine ⟨_, List.mem_map.mpr ⟨w, mem, rfl⟩, ?_⟩
      simpa only [free, Bool.false_eq_true, if_false] using found

structure GuidedState where
  vertex : Nat
  used : Nat

def rowVertices : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, row =>
    if row = 0 then [] else row.log2 :: rowVertices fuel (eraseTarget row row.log2)

theorem rowVertices_hit (fuel row v : Nat) (mem : v ∈ rowVertices fuel row) :
    row.testBit v = true := by
  induction fuel generalizing row with
  | zero => simp [rowVertices] at mem
  | succ fuel ih =>
    by_cases empty : row = 0
    · simp only [rowVertices, if_pos empty, List.not_mem_nil] at mem
    · rw [rowVertices, if_neg empty, List.mem_cons] at mem
      rcases mem with same | tail
      · subst v
        exact Nat.testBit_log2 empty
      · exact eraseTarget_keeps row row.log2 v (ih _ tail)

def guidedStates (rows : Nat → Nat) : Nat → GuidedState → List GuidedState
  | 0, p => [p]
  | depth+1, p =>
    (rowVertices 22 (withoutBits (rows p.vertex) p.used)).flatMap fun next =>
      guidedStates rows depth ⟨next, p.used ||| 2^next⟩

theorem guidedStates_lift (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (depth tail last : Nat) (p q : GuidedState) (inside : q ∈ guidedStates rows depth p)
    (found : (endpoints neighbors tail q.vertex q.used).testBit last = true) :
    (endpoints neighbors (depth+tail) p.vertex p.used).testBit last = true := by
  induction depth generalizing p with
  | zero =>
    have same : q = p := List.mem_singleton.mp inside
    subst p
    simpa only [Nat.zero_add] using found
  | succ depth ih =>
    obtain ⟨next, named, remaining⟩ := List.mem_flatMap.mp inside
    have hit := rowVertices_hit _ _ _ named
    rw [withoutBits_bit] at hit
    have pair := Bool.and_eq_true_iff.mp hit
    have free : p.used.testBit next = false := by
      cases value : p.used.testBit next with
      | false => rfl
      | true =>
        have no := pair.2
        rw [value] at no
        cases no
    rw [Nat.succ_add]
    apply (member_unionMasks _ last).mpr
    refine ⟨_, List.mem_map.mpr ⟨next, edge _ _ pair.1, rfl⟩, ?_⟩
    have lifted := ih ⟨next, p.used ||| 2^next⟩ remaining
    simpa only [free, Bool.false_eq_true, if_false] using lifted

def chooseVertex : Nat → List Nat → Option Nat
  | _, [] => none
  | 0, x :: _ => some x
  | i+1, _ :: xs => chooseVertex i xs

theorem chooseVertex_mem (i : Nat) (xs : List Nat) (v : Nat)
    (selected : chooseVertex i xs = some v) : v ∈ xs := by
  induction xs generalizing i with
  | nil => cases selected
  | cons x xs ih =>
    cases i with
    | zero =>
      have equal : x = v := Option.some.inj selected
      exact List.mem_cons.mpr (Or.inl equal.symm)
    | succ i => exact List.mem_cons_of_mem x (ih i selected)

def rankState (rows : Nat → Nat) : Nat → GuidedState → Nat → Option GuidedState
  | 0, p, _ => some p
  | depth+1, p, word =>
    let choices := rowVertices 22 (withoutBits (rows p.vertex) p.used)
    match chooseVertex (word % choices.length) choices with
    | none => none
    | some w => rankState rows depth ⟨w, p.used ||| 2^w⟩ (word / choices.length)

theorem rankState_member (rows : Nat → Nat) (depth : Nat) (p q : GuidedState) (word : Nat)
    (accepted : rankState rows depth p word = some q) : q ∈ guidedStates rows depth p := by
  induction depth generalizing p word with
  | zero =>
    have equal : p = q := Option.some.inj accepted
    exact List.mem_singleton.mpr equal.symm
  | succ depth ih =>
    let choices := rowVertices 22 (withoutBits (rows p.vertex) p.used)
    change (match chooseVertex (word % choices.length) choices with
      | none => none
      | some w => rankState rows depth ⟨w, p.used ||| 2^w⟩ (word / choices.length)) = some q at accepted
    cases choice : chooseVertex (word % choices.length) choices with
    | none =>
      rw [choice] at accepted
      cases accepted
    | some w =>
      rw [choice] at accepted
      apply List.mem_flatMap.mpr
      exact ⟨w, chooseVertex_mem _ _ _ choice, ih _ _ accepted⟩

def pruneRanks (rows : Nat → Nat) (depth tail : Nat) (p : GuidedState) : List Nat → Nat → Nat
  | [], targets => targets
  | word :: rest, targets =>
    let next := match rankState rows depth p word with
      | none => targets
      | some q => pruneRows rows tail q.vertex q.used targets
    pruneRanks rows depth tail p rest next

theorem pruneRanks_removed (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (depth tail last : Nat) (p : GuidedState) (words : List Nat) (targets : Nat)
    (present : targets.testBit last = true)
    (removed : (pruneRanks rows depth tail p words targets).testBit last = false) :
    (endpoints neighbors (depth+tail) p.vertex p.used).testBit last = true := by
  induction words generalizing targets with
  | nil =>
    change targets.testBit last = false at removed
    rw [present] at removed
    cases removed
  | cons word rest ih =>
    let next := match rankState rows depth p word with
      | none => targets
      | some q => pruneRows rows tail q.vertex q.used targets
    change (pruneRanks rows depth tail p rest next).testBit last = false at removed
    cases after : next.testBit last with
    | true => exact ih _ after removed
    | false =>
      cases picked : rankState rows depth p word with
      | none =>
        have drop : targets.testBit last = false := by simpa only [next, picked] using after
        rw [present] at drop
        cases drop
      | some q =>
        have drop : (pruneRows rows tail q.vertex q.used targets).testBit last = false := by
          simpa only [next, picked] using after
        exact guidedStates_lift rows neighbors edge depth tail last p q
          (rankState_member rows depth p q word picked)
          (pruneRows_removed rows neighbors edge _ _ _ _ _ present drop)


def unpackRanks : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, words =>
    if words = 0 then [] else ((words &&& 255)-1) :: unpackRanks fuel (words >>> 8)

def pruneFifteen (guide : Nat) (rows : Nat → Nat) (start used targets : Nat) : Nat :=
  if guide = 0 then pruneRows rows 15 start used targets else
    pruneRanks rows 6 9 ⟨start, used⟩ (unpackRanks 5 (guide-1)) targets

theorem pruneFifteen_removed (guide : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (start used targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneFifteen guide rows start used targets).testBit last = false) :
    (endpoints neighbors 15 start used).testBit last = true := by
  by_cases missing : guide = 0
  · rw [pruneFifteen, if_pos missing] at removed
    exact pruneRows_removed rows neighbors edge _ _ _ _ _ present removed
  · rw [pruneFifteen, if_neg missing] at removed
    exact pruneRanks_removed rows neighbors edge 6 9 last ⟨start, used⟩ _ _ present removed

def pruneRowCycles (long : Bool) (guide : Nat) (rows : Nat → Nat) (start targets : Nat) : Nat :=
  let used := 2^start
  let middle := pruneRows rows 7 start used (pruneRows rows 3 start used targets)
  if long then pruneFifteen guide rows start used middle else middle

private theorem threeCuts {P Q R : Prop} (long : Bool) (first second third : Nat → Nat)
    (targets last : Nat)
    (one : ∀ t, t.testBit last = true → (first t).testBit last = false → P)
    (two : ∀ t, t.testBit last = true → (second t).testBit last = false → Q)
    (three : ∀ t, t.testBit last = true → (third t).testBit last = false → R)
    (present : targets.testBit last = true)
    (removed : (if long then third (second (first targets)) else second (first targets)).testBit last = false) :
    P ∨ Q ∨ R := by
  cases a : (first targets).testBit last with
  | false => exact Or.inl (one _ present a)
  | true =>
    cases b : (second (first targets)).testBit last with
    | false => exact Or.inr (Or.inl (two _ a b))
    | true =>
      cases long with
      | false =>
        change (second (first targets)).testBit last = false at removed
        rw [b] at removed
        cases removed
      | true => exact Or.inr (Or.inr (three _ b removed))

set_option maxRecDepth 16384 in
theorem pruneRowCycles_removed (long : Bool) (guide : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (start targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneRowCycles long guide rows start targets).testBit last = false) :
    (endpoints neighbors 3 start (2^start)).testBit last = true ∨
    (endpoints neighbors 7 start (2^start)).testBit last = true ∨
    (endpoints neighbors 15 start (2^start)).testBit last = true := by
  let used := 2^start
  exact threeCuts long (pruneRows rows 3 start used) (pruneRows rows 7 start used)
    (pruneFifteen guide rows start used) targets last
    (fun t yes no => pruneRows_removed rows neighbors edge 3 start used t last yes no)
    (fun t yes no => pruneRows_removed rows neighbors edge 7 start used t last yes no)
    (fun t yes no => pruneFifteen_removed guide rows neighbors edge start used t last yes no)
    present removed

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

def prunedLabels (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool := true) (guide : Nat := 0) : List Nat :=
  let remaining := pruneRowCycles long guide (namedRowBits board)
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
    (long : Bool) (guide : Nat) (rows : Nat → Nat)
    (included : ∀ u v, (rows u).testBit v = true → v ∈ namedNeighbors board.size (matrixRow board) u)
    {pivot target targets : Nat} (inside : pivot < board.size)
    (present : targets.testBit target = true)
    (edge : G.Adj (placement.name pivot) (placement.name target)) :
    (pruneRowCycles long guide rows pivot targets).testBit target = true := by
  cases kept : (pruneRowCycles long guide rows pivot targets).testBit target with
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
    have hit := pruneRowCycles_removed long guide rows neighbors included pivot targets target present kept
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
    (edge : G.Adj (placement.name pivot) (placement.name target)) (long : Bool := true) (guide : Nat := 0) :
    (pruneRowCycles long guide (namedRowBits board) pivot targets).testBit target = true :=
  placement.prune_using free long guide _ (namedRowBits_subset board) inside present edge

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
      G.Adj (placement.name pivot) (placement.name target) → 2 ≤ target) (long : Bool := true) (guide : Nat := 0) :
    ∃ pair ∈ bundles (RowClasses.groups board (prunedLabels minimal board pivot long guide))
        (21-board.size) (required pivot-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let labels := prunedLabels minimal board pivot long guide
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
    exact ⟨candidate, placement.prune_actual world.free inside (initialMask_member.mpr candidate) edge long guide⟩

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
      (past.isEmpty || (pruneRowCycles long 0 (pastRows board pivot past) pivot (2^target)).testBit target) &&
        guardNamed long (addEdge board pivot target) pivot (target :: past) rest

def guardedChildren (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool := true) (guide : Nat := 0) : List Board :=
  let groups := RowClasses.groups board (prunedLabels minimal board pivot long guide)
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
    have kept := before.prune_using world.free long 0 (pastRows board pivot past)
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
    (ready : pivot < 2 ∨ marksReady board = true) (long : Bool := true) (guide : Nat := 0) :
    ∃ child ∈ guardedChildren minimal board pivot long guide, Nonempty (Placement G.Adj a b child) := by
  have ordinary (target : Nat) (named : target < board.size)
      (unknown : adjacent board pivot target = false)
      (edge : G.Adj (placement.name pivot) (placement.name target)) : 2 ≤ target := by
    rcases ready with marked | full
    · exact placement.ordinary_neighbor_of_marked apart marked edge
    · exact placement.unknown_ordinary world symmetric (marksReady_all full) inside named unknown edge
  obtain ⟨pair, member, actual⟩ := placement.pruned_bundles world symmetric pivot inside ordinary long guide
  obtain ⟨childPlacement⟩ := actual
  obtain ⟨capacity, labels⟩ := bundles_members
    (RowClasses.groups board (prunedLabels minimal board pivot long guide)) (21-board.size)
    (required pivot-count (adjacent board pivot) board.size) pair.1 pair.2 member
  have oldInside : ∀ target ∈ pair.1, target < board.size := by
    intro target selected
    have grouped := labels target selected
    have pruned := (RowClasses.groups_perm board (prunedLabels minimal board pivot long guide)).mem_iff.mp grouped
    exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1
  have small := placement.small
  have checked := guardNamed_of_real long world placement.bounded placement.large
    pivot inside pair.1 oldInside pair.2 (by omega) childPlacement []
  refine ⟨_, ?_, ⟨childPlacement⟩⟩
  apply List.mem_map.mpr
  exact ⟨pair, List.mem_filter.mpr ⟨member, checked⟩, rfl⟩

theorem guardedChildren_preserve {long : Bool} {guide : Nat} {board : Board} {minimal : Bool} {pivot : Nat}
    (symmetric : Symmetric board) (small : board.size ≤ 21) (inside : pivot < board.size)
    {child : Board} (member : child ∈ guardedChildren minimal board pivot long guide) :
    child.size ≤ 21 ∧ Symmetric child ∧ Extends board child := by
  obtain ⟨pair, filtered, rfl⟩ := List.mem_map.mp member
  have chosen := (List.mem_filter.mp filtered).1
  apply bundles_preserve board (RowClasses.groups board (prunedLabels minimal board pivot long guide))
    pivot (required pivot-count (adjacent board pivot) board.size) symmetric small inside _ pair chosen
  intro target grouped
  have pruned := (RowClasses.groups_perm board (prunedLabels minimal board pivot long guide)).mem_iff.mp grouped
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

def Placement.ofShape {V : Type u} {edge : V → V → Prop} {a b : V} {small large : Board}
    (p : Placement edge a b large) (image : Nat → Nat) (ok : copyShape small large image = true) :
    Placement edge (p.name (image 0)) (p.name (image 1)) small := by
  obtain ⟨two, order, inside, injection, edges⟩ := of_decide_eq_true ok
  have cap := Nat.le_trans order p.small
  refine ⟨fun i => p.name (image i), ?_, rfl, rfl, two, cap, ?_⟩
  · intro i j hi hj same
    let ii : Fin 22 := ⟨i, by omega⟩
    let jj : Fin 22 := ⟨j, by omega⟩
    exact injection ii jj hi hj (p.injective _ _ (inside ii hi) (inside jj hj) same)
  · intro i j hi hj bit
    let ii : Fin 22 := ⟨i, hi⟩
    let jj : Fin 22 := ⟨j, hj⟩
    obtain ⟨smallI, smallJ, known⟩ := edges ii jj bit
    have boundI := inside ii smallI
    have boundJ := inside jj smallJ
    have bounded := p.small
    exact ⟨smallI, smallJ, (p.holds (image i) (image j) (by
      change image i < large.size at boundI
      omega) (by
      change image j < large.size at boundJ
      omega) known).2.2⟩

theorem Placement.eitherCopy {V : Type u} {edge : V → V → Prop} {a b : V} {small large : Board}
    (p : Placement edge a b large) (image : Nat → Nat) (ok : validEither small large image = true) :
    Nonempty (Placement edge a b small) ∨ Nonempty (Placement edge b a small) := by
  obtain ⟨shape, oriented⟩ := Bool.and_eq_true_iff.mp ok
  have placed := p.ofShape image shape
  rcases of_decide_eq_true oriented with same | flipped
  · left
    have mark0 := (congrArg p.name same.1).trans p.first
    have mark1 := (congrArg p.name same.2).trans p.second
    exact ⟨by simpa only [mark0, mark1] using placed⟩
  · right
    have mark0 := (congrArg p.name flipped.1).trans p.second
    have mark1 := (congrArg p.name flipped.2).trans p.first
    exact ⟨by simpa only [mark0, mark1] using placed⟩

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
  | expand (pivot : Nat) (long : Bool) (guide : Nat)
  | high
  | identical (prior : Nat)
  | exterior (prior : Nat) (image : Nat → Nat)
  | localCopy (source : Nat) (image : Nat → Nat)

def action (root : Nat → Board) (index : Nat) (board : Board) :
    Advice → Option (Action Board (Nat → Nat))
  | .expand pivot long guide =>
    if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
      some (.split (guardedChildren true board pivot long guide))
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
    (covered : ∀ board pivot long guide, Stable board → pivot < board.size →
      (pivot < 2 ∨ marksReady board = true) → real board →
      ∃ child ∈ guardedChildren true board pivot long guide, real child)
    (highClosed : ∀ board, highPair board = true → ¬ real board)
    (copied : ∀ small large image, sparseEither small large image = true → real large → real small)
    (board : Board) (stable : Stable board) (children : List Board) (instruction : Advice)
    (checked : action root index board instruction = some (.split children)) :
    (∀ child ∈ children, Stable child) ∧ (real board → ∃ child ∈ children, real child) := by
  cases instruction with
  | expand pivot long guide =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      refine ⟨?_, covered board pivot long guide stable ok.1 ok.2⟩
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
    (covered : ∀ board pivot long guide, Stable board → pivot < board.size →
      (pivot < 2 ∨ marksReady board = true) → real board →
      ∃ child ∈ guardedChildren true board pivot long guide, real child)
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

def bitsAt (words : Nat → Nat) (position width : Nat) : Nat :=
  let limb := position / 8192
  let offset := position % 8192
  let low := words limb >>> offset
  let value := if offset + width ≤ 8192 then low else low ||| (words (limb+1) <<< (8192-offset))
  value &&& ((1 <<< width)-1)

def headerAt (data : Bytes) (unit : Nat) := bitsAt data.header (51*unit) 51
def start (data : Bytes) (unit : Nat) := (headerAt data unit) &&& 1048575
def shape (data : Bytes) (unit : Nat) := ((headerAt data unit) >>> 20) &&& 16383
def cursor (data : Bytes) (unit : Nat) := (headerAt data unit) >>> 34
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


def embeddingBits (data : Bytes) (number : Nat) : Nat :=
  let entry := bitsAt data.entries (30*number) 30
  let first := bitsAt data.first (50*(entry &&& 511)) 50
  let middle := bitsAt data.middle (25*((entry >>> 9) &&& 2047)) 25
  let last := bitsAt data.last (30*(entry >>> 20)) 30
  first ||| (middle <<< 50) ||| (last <<< 75)

def reverseNibble (n : Nat) := (0xf7b3d591e6a2c480 >>> (4*(n &&& 15))) &&& 15

def reverseWindow (n : Nat) :=
  (reverseNibble n <<< 13) ||| (reverseNibble (n >>> 4) <<< 9) |||
    (reverseNibble (n >>> 8) <<< 5) ||| (reverseNibble (n >>> 12) <<< 1) ||| ((n >>> 16) &&& 1)

def symbolSlot (v : Nat) : Nat × Nat :=
  if v < 129664 then
    if v < 118784 then
      if v < 86016 then
        if v < 40960 then
          (4, 0 + ((v >>> 13) - 0))
        else
          (5, 5 + ((v >>> 12) - 10))
      else
        if v < 104448 then
          (6, 16 + ((v >>> 11) - 42))
        else
          (7, 25 + ((v >>> 10) - 102))
    else
      if v < 128512 then
        if v < 123904 then
          (8, 39 + ((v >>> 9) - 232))
        else
          (9, 49 + ((v >>> 8) - 484))
      else
        (10, 67 + ((v >>> 7) - 1004))
  else
    if v < 131024 then
      if v < 130784 then
        if v < 130496 then
          (11, 76 + ((v >>> 6) - 2026))
        else
          (12, 89 + ((v >>> 5) - 4078))
      else
        if v < 130992 then
          (13, 98 + ((v >>> 4) - 8174))
        else
          (14, 111 + ((v >>> 3) - 16374))
    else
      if v < 131070 then
        if v < 131056 then
          (15, 115 + ((v >>> 2) - 32756))
        else
          (16, 123 + ((v >>> 1) - 65528))
      else
        (17, 130 + ((v >>> 0) - 131070))

def rankSlot (v : Nat) : Nat × Nat :=
  if v < 32256 then
    if v < 28672 then
      if v < 20480 then
        if v < 4096 then
          (3, 0 + ((v >>> 12) - 0))
        else
          (4, 1 + ((v >>> 11) - 2))
      else
        if v < 27648 then
          (5, 9 + ((v >>> 10) - 20))
        else
          (6, 16 + ((v >>> 9) - 54))
    else
      if v < 31872 then
        if v < 31488 then
          (7, 18 + ((v >>> 8) - 112))
        else
          (8, 29 + ((v >>> 7) - 246))
      else
        (9, 32 + ((v >>> 6) - 498))
  else
    if v < 32688 then
      if v < 32624 then
        if v < 32512 then
          (10, 38 + ((v >>> 5) - 1008))
        else
          (11, 46 + ((v >>> 4) - 2032))
      else
        (12, 53 + ((v >>> 3) - 4078))
    else
      if v < 32756 then
        if v < 32748 then
          (13, 61 + ((v >>> 2) - 8172))
        else
          (14, 76 + ((v >>> 1) - 16374))
      else
        (15, 80 + ((v >>> 0) - 32756))

def readRanks (data : Bytes) : Nat → Nat → Nat × Nat
  | 0, pos => (0, pos)
  | count+1, pos =>
    let slot := rankSlot ((reverseWindow (bitsAt data.instructions pos 17)) >>> 2)
    let rank := bitsAt data.tags (1188+8*slot.2) 8
    let tail := readRanks data count (pos+slot.1)
    (rank+1+(tail.1 <<< 8), tail.2)

def wireNat (words : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, pos => do
    let octet := bitsAt words pos 8
    if octet < 128 then return (octet, pos+8)
    let (rest, stop) ← wireNat words fuel (pos+8)
    return ((octet % 128) + 128*rest, stop)

def read (data : Bytes) (unit position offset _size : Nat) : Option (Advice × Nat) := do
  let base := start data unit
  let raw := base+offset
  let slot := symbolSlot ((reverseWindow (bitsAt data.instructions raw 17)) >>> 0)
  let symbol := bitsAt data.tags (9*slot.2) 9
  let tag := symbol &&& 63
  let atByte := raw+slot.1
  if tag = 22 then return (.high, atByte-base)
  if tag = 23 then
    let (delta, after) ← wireNat data.instructions 10 atByte
    return (.identical (unit-delta), after-base)
  if tag = 24 ∨ tag = 25 then
    let (delta, after) ← wireNat data.instructions 10 atByte
    let (number, done) ← wireNat data.instructions 10 after
    let changes := embeddingBits data number
    let mapped := fun vertex => vertex ^^^ ((changes >>> (5*vertex)) &&& 31)
    if tag = 24 then return (.localCopy (position-delta) mapped, done-base)
    else return (.exterior (unit-delta) mapped, done-base)
  let count := symbol >>> 6
  if count = 0 then return (.expand (tag%32) (decide (32≤tag)) 0, atByte-base)
  let (words, stop) := readRanks data (count-1) atByte
  return (.expand (tag%32) (decide (32≤tag)) (words+1), stop-base)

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
  have covered (board : Board) (pivot : Nat) (long : Bool) (guide : Nat) (stable : Stable board)
      (inside : pivot < board.size) (ready : pivot < 2 ∨ marksReady board = true)
      (live : real board) : ∃ child ∈ guardedChildren true board pivot long guide, real child := by
    rcases live with ⟨placed⟩ | ⟨placed⟩
    · obtain ⟨child, member, next⟩ := placed.guarded_children world apart stable.2 pivot inside ready long guide
      exact ⟨child, member, Or.inl next⟩
    · obtain ⟨child, member, next⟩ := placed.guarded_children (W402.OrientedMemo.exchange_world world)
        (fun edge => apart edge.symm) stable.2 pivot inside ready long guide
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
  if i < 97 then
    if i < 48 then
      if i < 24 then
        if i < 12 then
          if i < 6 then
            if i < 3 then
              if i < 1 then
                0xd229002685839d1638f5112d5fb1a444639d6a3d7523645e313fd40205e000201e025bad2803401ada9da7a1b75a88cbc597e4f34ec00024000253ec78b5adc4e2bca2d9316a0cc98caa7f8551647b69a6804da9714e6046819b60434cdf5ce003056296003059fedef8f9db96fae7001720f99da5800b927f6acadc800110a40f87b5b20002480268a3746edf68e5a0dfbfe28da7754da0bf336cfd7c7cdabf9cf1f73f2a522311558fe145d2b71344d176c450b92719474eedcc71d3b8c93b4478b7adec758fc3ffd6cd573fad8dab8a36db7b35b4ba7b282903edf6b7da5988820420062026811a0c682c689902c68990be689964b15952ff9e73a63f3c7e7b75576396308af157b04700990470099224402079e244645225bc5031dd4e404d33658e5b88961400138046d83607da0dafb9c7e66759f4b4496c28ddbbea180cd0c6cc0b6296a48b51bd00021000210282b69a72d803cf0e20ee8776106ecf73980383c95e90001e5157a0009a046a810d06341cd0e4ac799fe5ea6747b140059312c000b240841aaf5285667f8cbc663093542df9c6218851a90000a518f1d1bb3c1b4d78c04d00062880039274dc9db2d8410b6c66b65b3b2760134dfb1a9d506d644b46c657596e1b8f59e91f4dd9f18a804d0b3e2d96d5a8a580a4c0897182b1be8533487474ee36a26a30c48809202930b1e958ef40800112cde298eabe6aef454626529514175f4d96d7d32b56c72d318be99b4026eb9f3551563f37c6d64c4279ea72d9155626514a69b457db755555e1ac372d8e33686ff64fb4d5b050ca9262af5442215206318c5236eed9740d83188f3099732c7919fcc676744b48d8045b0004b008073a59d1309f5a38100e75b3d913474080b07b9c6713558a3abed9ec756f78117f77e3a0109c4755b5b58a3b1d6a3cc043f23ce3ae4c4d1575ad46360bdb08c1d07cd0080e6804173bd2afb6bad4da0101cd73013bca4d1dc4d544e36020ac44d1dc4d594a7f01d1388f4ed57758e801af35d0100e0e9dc72e360202c1e9db58aa89da31d0102e244474040b802695dd631a162ed1e602078005d995f7b3c4a2f8808360101677104dffab2b24c4080f0a58fe38e8042b356755d4080b03abd6ba88102640080e474040f8046e8040f3b9692d2004232beaba4772df56d63cc04332c040591b5a2040591b447dacff1b0100e58c079c37802358027d804318189526b4463526ead966fa35a0cadb511434458b256aa3a04039a0201c80201c40203c0201c884762a8103e77fa1c65bd1dd555530101e4444080f349ad8040b00f382f10080b1139b8104e20081e0082e01e701e257abbe46ef48a0011460080e2cdd0040724ba0105c8ea8eea8020596fd5f59746e02038af40106c9187c37ed573fea8de280207958efd5004071b1eb9f4dd230a35b51
              else
                if i < 2 then
                  0x478abb4d55ba2c369152e139a67fdc3a65585150f1aaff97e6c74ee02379a4fd5de6d8e6022b9616c04788fe582792f854bf1d3b84a97f3ac7e7ac7d1620ffe2d49786edea264759fcdf8488f38d63bb79b961b42c369118d8c086829a021c5a831a106aa0206402105a808190080900821008496a338f16fbe7fc7dcbd8d20f6aaef58e72512abda6ada997b6852772e1d32a42f4078d57fe4dd63b800ae69babb8b639e2792f854bfa2776d67158f6f6d4bfac48fc5a9f83735955fff9577874ca997c586938f5a57e7f7e57c39808196b680d8671844b5e6889b534ea693b63cc043c8044092312fa9066fb456a22ff9a7962d81d647e586eb6a161b4834a6029a54582224089120113d322b82a88da77ecbcdda4f130000a12804dabbac006c8f8f753914e80220ed51ff53b1686c8fb5368b73946e99a1107ec00539404d02340cda7a73b2258146d0535b95b53a5ac8d944ec9d0c0c6970e9c669f9dd6b49cc1cd8373a8aee38ed99e388f1c071d3bb729ce6d4e86168f3cc20d0934c810a342cd80c379f3e71abb049c452c90133ecfc228d3ca5a5c34d06bb32aed35838d0879bacf3ced68f7e660dcf3cf596a05bf3651904aefdc4e9603cf12ced33259df06966b5acd67769bd8d64850b6fda3af2e7e2ac1b84b009b6b627614d03fec79907b5fa68d8e46c9fa5a608dd8d09ba472f392cc73cfbfdbe3b9cc5143dbf83e1ce6940879f03636cf90f18a1aaaefaec9c065194c63363bf1d41e6281dffb46e800092fb62205b1008900315000197529ef7a2d4041918b694af6beda7a626358c11ba54874a0d33c4c00065dca1d05371b05dfec8db1bbbf108fbcea009a10feb7d320fd880019000190753fc64950fd14d7d4f7bd430b053630ef68c45a9a009ad274400604efd9000b0ad630029b68aa16ce0818d3039aa55b4608354ddbd3844b4b685ac5c2cf367e0c126d85851a166861a1a6d5d1f547d14a871a1e6c6803a4274a186e151da3b434134a06ad4cfa7a3081baacf7ea260996a358c2f42268dba8e6246899a020b966cdbb2833632000fe565c00cad86a6d016d57f25873002a26d3baa799e4d606f2a921b31ddbdbb140003ec08d43dc08d43cc6f6cd340aa3a02933a2193751b2d96144c0058588ef597396d5779db36d4dc326eaaba0a88b5f46cc5f4d8ba19b9a2005841cdc31b64ec0aaf3058a134400b0800b080143a18c2a346a0c247c5654bff0df5012619066fb0bf59bd63d4438e886cd4888c001d144514386a874dd0f1bcc7cd50b73801613733b4b3dcfd92036bf18e9dc74efd4c72e5fcc84d3000f6111b14548cdd40aca97fc0aca97f82c02129565c001499d16a302e3180ecdbcfbe71e32db90d81f8ab52c336c6b9c46b9ae5532b18c4462486c612c4a6961a706ea026a276546a6e914acb882bc2066ab
                else
                  0x66a2ca020395d310c4040b0040f23ac520042f057cce89a5d48000bd700020826282c83a0009217ea0054b00147000288013f06a35d880f640b5720040f004173b8d18a1314057991dc69a5008c63788f54003f1139e9e7b56f56f9eaba151d9bb8557134b57b7051bb2f57d410d0103c0958f8afbd5d14021b80a68ed063622dec4cfc47cc95fea67ac755f54039a8832a8040f0041b02756859a6437c040713a5546804075f030d84846876ab7ec96a615f11a0d35bda96b1838d6c27a27760e80c77b4e5b94d4b99f4bf23771e9c8ceabff34b840006130b9470e54e1fcc17c62ab9fe68ec5b0f223ea119b5fde9e200030d8000341948efcd8f6747ed91b67d389b32a3fa6bc76b1a6d092c8fc5151b522309a2ed4e3295a599f0b5962519e795e796d17f3db557795f47f33e0f8e9dc14795b4bf23e8fd0ca1b669dea58011e4ae65f454356f6d4d4439d0839d0a6aa5fd2040d64c7400e85ad4556b47e3b3b67ab1fa7637100742007425353bc52c22680249474038e4042ba8744003841ffecb196eff6ad3a96da77579d3b8525b4746b1f6001f28d9504a62022c8feda2e3acf74be5c7b1e07dab23f29afdb8eb9a7acb9b676eceabe00153d29682a0cf16d4be0df5a303e1290ae324a952e6fc6d184d448d0107c9d6d8d14bf55ab23f2f153742c6808b90b9a306e864d011a21a374a0114c333d42f8aa418cafd5bc98d3ab7bed1e3f1a4947b055a0103ce75142e5ea42e9afc7c5450081e0083e7603a0979a55f9964aaed34d40d9bcc35d239600203828b1f37e5d2aeb195f6f23c040f004d023600cd00c0081e363ee35788080e7728a0ced3964a020392580557400012000125b2d255260ab65a55f414c0029934ef52fb92e7c00431b91c7e966e9dcada9752e4665f91d47f596a912cff79cda26026a1a45735ffb73a346893af73d4d42a92a0102c05a4a834022981f2d9ab5bb6ad9d1b6feaf55b5b6d5a258ed9db3b551ed17a00102c1ecfa058c02cd72416303f0163008a3402098020b8021181a29639a9752f4af6fc04070a9d009a02038bca282026e8ba6b0b1ff7f97b27a30d2421d4f2469a8c5163f9fd9780809009ad8d402038afa005920101cb7c04072df0103cd0e5a8040b33fdaaf0e8040f00413156faadf804340423005648049f22a5c07f6fa5002c9124935fb6b2ebda0008178081f800c9064a833dac9af6ab4924877208098010dfed259210101cd40080e0e5400b2492c9e3ac43ab01355c08d4cc6d11a63b4272ae93864e3da6bf1abec1231abd5f6fe7ff6202058aaed8ea352e2a0103c5f5dc347d7b665b7daaf88081624b1da020383e5cdb10103c0105c56c020d802118afa96dd4b6d76c8dddbfb7ef318ae7f95d0b26004d0057c01032010a2d408d033501532a24cf599e340245829867196e7185516
            else
              if i < 4 then
                0xd0123c014820412c02807c0a17c01552f953154fae6142b80d51f58ef052cb6e3b97c239a833e2fe50186eac5dfb5aaec4029068081e2c13e02206008fa0d6020ce0217600203e0d4011600f210e061b8080e46010d700044b0046f016bd3bd7a778afb80c114270efdc77c66585655df16d4105b030ded86f186f184ff80c3780102c1599fe10041332aef837d22020391400103c561bc0080e2a00203046fa6d9d7dcf1664cf45830010e574c0404d4d6a72d214a871bb8a37454c99016154448b04448ee01d0169163b44e3a09f5518cb3a219194d0cba9a472fdbaa9a1944cd4ba97605856a3969932181615c4e6582ede03a462c1a650512e35b0001efe4c627f859a770901c8c8e279eb26898cf877fca99b3f63c43109c578871e563f48577e35e6d4ae8a5c61e0c1cbdd5876796cbab0ec2a3da93f677a99c5b84e55b6984ac7c1647c57df2f850cfb1e10e5bf6f0ad65a3e26ad5b99ccd6dc2f722d5756947f55d6dd551605370eead6ab1f6fd68e2740d41f5cb487ca39527f3dea500453143497e7bafcf744e947a0b55eac63db5234125a5181ab8a16223575ed0c68dd97df39fbe73cf2aa2b78e804010b1b5bb8fdadc8e3fc4f56f1cb703f8eacb499a2c005e4de2b2fcb676fca8003f024b4a65a55dd5cc00044df4ee5f1000ac03d90ec8b7b527f0603a02d207d72d212d72d20cf3b6a43b528ed4af4d02d447251d44fac1fd0ed97c8d83e1ffb141abbb7fd8c44daaa046819a086eac9c56ac8fc684aad683807a7053040a0f0647d5d90c1febaaf14b6b9d5e8014d54ca8519ab44e2cb4a2d06e768b517d3d035b23f375ad91f6877d97a0529632e65aab1dc6b23f906c144e8cb4a04b64b4b83b18370011eea2aa96a05981dc81c772f063743451ff5d5564ee2d8a0b6a3f8d8166087226bdfa5245518a24cb5475353795935f8d5faef055affef2e2b3ff1d7bf935002390cbef8e23f2e2a89a69664d0c005a42c1cd4b49474b4a47428496928a5c1874ef02c20dac77b2b8b517c9dc46d1b67f289a1950935a13a14d145410002146af4ebf2edf00b3410352edf5443830a2902c3e091ca2a5c061b11346d53327118c52c079e7d8a803a02d2801199422058d4320c78f5150023944b2dd3dbfc7a14ee6353acf6f2c252ea5a6aa5d4b6e550000c014523667744ed6dea5d4b92b75975f97650cb196bfd56bb0f1f92d4008e48918d79cc3ba484e46a5bb10ab0b44d3f2a7f6f0af6577b6755b2d5b0891614c6452414f90b2846bb1ff0e05c4275129348d4352898ca6f8b3b5cb957a064a7a28ffb9cafc44f8f39fc40166008a069ddbc1b6742202038df1fbd35a9a534026e9402158023391ff4284c7680006df98b65fd3331c7cbfa7bf7871458fc75ad47258e5c6a5a8041f00554bfe4b6e98374d004071658a000811011a0
              else
                if i < 5 then
                  0x76024d014413574166d97544b6810a01f6428b50104c0e1daf2320020399d3884426906a6d4a804130042b2bb7bd695027edc2695d53ada33ea12a90a2d0404d497d97a4ff0000924480019e03200287092501438494da9949632ea5d1ba3ad2d1be65507b909207b90921f1b77f1f4517fe1532aef057b0ccf92f0df0de30a896e0192045500c190cdf0de300012481154030843d80d4000880e8424ac04683d301901d08495a33db1ddbc512c0ca091000f4c06423501256d401e730ac99801d728a6b24400036e2eab9fea6f60069cb457c7780032644046ca842c400b68c0fb70df6538b57fb3acb4692f914cfdf2baa75d638005e068f64d2d357794c8de1638e89a1a1510000838dfed808881700f96125100b00ab41bec8b657fb2bc4ebc8fd91b143e299fb31d69e3ae3ca563f24e47c43ffcf3b87650c0027911d71e28aa440026d84947b3d98eb8fce318a58502481f2c249b86da0da3aa8bb4467ddacae7f8cfbb00700650096f0070065005ec142817786e2111110df605c002c48390c7a031400cc000c3926a1019e02200082d163b2a725efd73044d25ab5577c4f9abe7f7a97c3a8999400233825c80c4d90000bc59b80447530af728103d580e2e080210027483100274831097083103d580df603fe00dee080213c0210280433000670005f0067818a3595cfe0280c482bfea249fe10033c0c402098033c0c40ff803518f0084027300c4033c0c4033c0c4201182baa03438078a0341810075e0c4a497d3744ff813a0062139f062100520010192c5f5df0aa3403100376446b2b9fecd00c4f008413cd2fb40310836f008402c5a9da0189e01096d1c7f63b1479f53800567732e45b51b8b868062628187d0e880213c021002fb404d8a9bc45c340310bf202102a046c000562c7ef22a8001b2893cbf358c54bfe283adb9f00f86a6d15f68062780426a8e133b63b8d5df43abb8eaef9f53ce93e768e36771d6557ffd66b28530d2b1fb269fb479d276a68ac40205ac1faabbea6e3accff2f1cb978288c0fcbda018a5e16aabbd20401080cd068062a773d44780420401ec5afc963ea5cd573fe55df1db3c5a01898b188403ec8316a086869392840089e35d8ff8e82e68741734de0dd262d8e969e89dd6b5ae602079df3c1fd75a0101cd730134042b0046704e70088e008b1d1e9c0112bc665c3b15e888278c0448278e0448cf2b744437d358c444040f0040f004172238e815b01144e00890004471aa3ec386ec5cbdcb2bc2fc8bbda6aeedcbbb4dc041f2cd86e31b51479276b180404804d010dc9c9a7339562c92518c4aafa0101c156e9fd4cb8bc0423025b8fd392c964bd4c7e9ab8008160081636403a5008a6664073dead546959daad05036055a397a8d004104700041b0041f356d4101b0340020583283281a00f30e34b8
                else
                  0xcc00089000e7b2b1d853310ec7e987429dcf73c02db0ea72db18d59ee95346d0d346d0aa98da37edcc2229fc8063b00d08f708108ef8812b9f2e1d4af50a376f826701103e488124b1cb40d74c4507edf1cb4d204000760e4b1d963b56a5976e702c0102028b10206877a9e599fea0000b1f0000b1b053b01f6a3fac77001cb45375b6d6fc1dcfb3864fdd63af8c62b0fc23ac745ff9369e5c73f2e21c528a013413380881f2440bac1e5b3aa7b9e73da36291fb6f68d8edeb7aadc58009b225e994a89119fcda3c407455419da810aa2bcc380f887199e01cae21c25dac2c7e493ce66923f31d43ec9cc750fe5b876a6d5e9a0c5585c2ad33a643c88fcc5becb6b9c4f1040a2d69774d554fc30794daaed3534d732cfa5bba763e5879c8fe78ee25809d7e77cfd3b051f49f78efb4e443a186e8d1b0cca1e7554ed5bd5b6ad53b52c32bceda8716bb02c548a7080000d8e54b0d7dec7708cbb61f2c273a870d54d802b612ba54d155407ca9ad37e03f96cfc7c9e14ded0f98843e46e87429a969a828e7874fa9e1d3a04d5ed994352e47d2fcd39a61540007a70932bca97fe9b48a413380884f0840a3169f3697f0aad75aa5f17446746e998c040ad33ce0516204025aa20419a2c7fad1f6fde341c31ff6d38ef6313f97d0e5e16d52fa9de41b0306aad9c366d0a76dabbf53b82762893f9e9981506e802206fa02286a3b9277afaaf5891f97db1e602045e53d6583ed88172607020407360451554b9f1e3b24eede8a7777c3e62df4960702040736044608cfa5fcf5bb7bedb7ebdbd8773e368ec3d68c7b7a75f2319fe11039b022039b02213ac1024e6000453684c34ecae6542229f88231802c0102028b1020483565992de21028b10208978294292e428905cc50066e52c2fb42d8c349fac3af22c9c52294334ad2b6ebbe00332044d76aea000cc811473e67694c03320440332044ef82b5f2ab5f2a180b004080a2c4082ae9804b6040820dd2044ef806d081103748110869011400cc8111808106de8814f281ee51d401990220199022019902230102802c010207db102028b1020b000110abe90100c817b1db400809009a046a8040c80cd0437980829029a106fa523f63928fd8fb1ca471a4691a7b1d80764349bc8477d8c53bec7d8d0a3913ba0d297d008164b3b156f3211fa50a85cc8bc043f1a4ec2563fcd44dff099d09318ff8f3856497a36b67f0a2fcfd229628f2020b8020f8dc7cf59ef0fe39e3e452dc8e3c8443a45ccdc4d679acec49c4aac2c95547c4fd68fcf4002c993544355b62be9b4549d9e4696ac8fd563f65409b81646b04b8ccead07338519a9602098b277cf8ee65a81f08288004b70723c47a81f082884ed4288015499f73e3536acf867f3fdbaacbb71a3609b8144d6fd6ea8d77a73db8a7c5ef2346c137028a3421
          else
            if i < 9 then
              if i < 7 then
                0x9bc669fee50185861e9a1dcfbd68a11977581f413bd3328313aaaabbb69dd43b7aaef32f9fcf54556dcb3b9a01bc894813a0cc84e54cc84e40ccb9800d173e13f8cdce5cf1dc06aeb4e7f0e5ec58b085d12909ca199180ad494864788c36b4767abd53cf17a4fd31adadfd8f3db8fc0cb0d9798fafe3f197c071e6004a5df964f78d380fdae7d0613ce35f1ee469fa98dabf8fe4bf164827519973ed61a6d1162744464271e66460809bcc132490810c888a5f207b0032a5e0c2a496008d079232211a7322e611d6bbf4dd22000cdd021b18a7309052f79537a20000c8a2901ef0bf451413031251312f327eacf7f98a1e001f20201912f28007c8080648bda01379811aa302d2f0009e0c623e0f12a03367dc0f84f9bee07fcbef79900052cf86c632fd1fe0d000213713afbdcf72bf34ee000840792032a4d8628d8a20fb261ec3a7e7cbf30434c0a6aa000853db98fead0001e20201922f000e90100c917061d300032001b217ce01c19c797cf22bff146c51be8e48382a87e8a8900032001b20201922f0004900011000d14a736c794600044003444403245e0009201340c1924cfd01543e3260f804d14b207201b5182e8c2ff52c23182482012dc6080ad4608126c60920013b41ca31049b1828c403e0134b907a75adc4b95f78946712a2e41c799c76819a1a043414de602684799cadd0a32bc8fdfda1aab6ad083c91090456e0ac813a08080ad448aa5c6201ae54c80da079288f979038a0fa56df07302b411201b51124cf17b547da000624597d0050e224075e3e4a01343136c5dc6aef38efacb5565cbc1b6c4481ef47cbad16a1bf96f5b5b43d0056a224066a2021b0093622403103e5e0537c90283e4d2fadf00ec0f94600507ca76b4b04ea1f2f0708e070b62095a0f907ef08907904acc7c81b6c4481ef47c84ea07c8507c8507caa9a4bf926de5e2918cba4050b85ab404d22018a2f65a59696d4a3ed54bfc04d02340cdf0a37ecf31c4c20bbd75afb66c086829a0c6d8c0e6aa096e164104e918209282648510cd000c7900089109750910a80c690100c71794b60e52519b8b7cde51f9ed155cfe89d71fd630e9dcb9968e000255ff96586f2da94880638bd5f3859cca6b2ea91e573e9e62800290a9ba2372f48f8156086c3c0268782723c945107c063d2d88feb0a4500883a7d009c604486e3d20008556d8aa6db6954d86553da5e36f191000fb700b00408000770703b78c17ec4ecbe94b74bb43b5b859d15a75fe8ac67ddfe3fe0aaea17fb01cfc6c7d0fb71f43e3ddcff9daadb5469733739efbdedc4f130d6599000a270053540f07053580f030066408a0154b43942ad5822800ed7066a80600834958e32e9409d02041141020002dbc9f1e15b1d6593b32c3f90e1140074591b7260282040dd00440df4044257e2040fba2051
              else
                if i < 8 then
                  0x8b3c74f9e63815d999776f9f3e2d87f6f9fbe3acbed1b143f080cab1d8f939141469ef23907813b21e46902bb35217c8362d7554ae5d3a5e5ccb629b25e9155580aecc4b514ed554353db3ad32f0a109101212f847208701f55b6a5b244b111c84660e03cf507c004b3bb6a5d4b584e23054133404b8507c47076724d6fd4ef52c43a404821607bb352d404d02b438204e336208d8c096e70525c2facb6d7888542fad6ff8c104354b66c40b12124d6e84403285e3098517730004032a5e50e59ada6cb52cd657bda3000390003967ab631ce3d0100cb17940a69266d2486ddd607cb2113f1372018a6030818c3d0ec950100cb97ac2f484403305ea740880664bd31a7f2c46ee004033444403365e000b28886df1da31e052a0c6839a166f30c3450d193480d2736c5a69b1bac799167e631e004c93720287452502651b936543ed581faf9e3fdd2cc348ff2a0263790261389c1589c1b915d3af3ff5a26299025548a56ef550260f9089002681ec00c897aa9f554bf48b516c046fa0031a950a0568684036a6840052421d9564ddfb237a55b4015a9a11100c7934301ca422b070d2075ef0e9f88b601d84228c02095da1109d3a117904bc1088382713c82884489106f14808ce7cf714eb63f7c87a5863dd05193d682a53725f1ef0a260ad5804df009a602343a04ed03210d430210d5302297289e590be9f9f7a4becb6c806b5a897fdd075a050743af7878c03557741d6f6fd9a01557620a1743a5f6fd86857ef557414a9100c997b5296c33bc4ab1397adbed523efca80f35a3fd23f76f99bf6a7128ff12256c5641a968f51aaec54ba7725c5842e4b484e5cec84e4cec954b665f47b13e62fbd1a881ec00ca17976c7c09e55a50d870cd1b47caedb55f1e1739ed40fac764292b62271a765a0801610c7a0083ee9d147395bbac3bf4a18fd3884d491d6c99f0bbf6d2e5c7314072303a201ba29c6651769eb47eefc2800b08540650bc026d74d7fcb2e9cd36b07046c00b0854065cbc086d814d30085658003305e344b2c1f7315fb087a202dd4c57ec06110c22f4558c0e6aa001d93af632a9f8cc3844305706589c001886759f87c1a013408de75d39ff2e69b7878f9b43961b002a21501942f080f0381c43d000112bc0078aa5abc20005040004536aaf8a36d18000902a87d650002820201942f75a1e7af2be28d914dca625b53b896586c3a610002720134ba734c6396b67e2883ec5916cfe20aa1fa280a9b4ec85f146fbd90be341f2dacb551420004e40403285e9f5b9ff76297d7d15f0550fc6b5e95fb4ec377fe7ebd1ee7164d5fa500da92937ae3d6d189d736e7c8806508836cb3912e6462777fcaa7aca97fda1399232337efdb530b2d8d1096d91919400345cc6613f9fd0dedb3db147ac9f48300cf199014392901d799928008c
                else
                  0x1d7ad9283ae43c81bc93481e4c54846b854846a854b45e6d2affd795003cdad9687b7927fbca06dd306f83eb2d903ed2d909c8ad9680ac83c80e856cac596e332fce7c3c427c67b434f647f4e8e45b5d32bda9cceda2a28b6428b6514402b75005641e42714b6407429a42724b656145b20007c6f74d688a4009a0df91ede3d2feb0db7f63c6b2b9fea2c3702595cff9706d707257c458b3e0a3c54009a5ddb3289d8821699332c745f184f9ec46540a0e4580e4097c2a409882a403a82a4056c2a4581e40f062a4009a409d4b65e08a2d115ab28a2d14600404804d10b513201b4132157d20201802e78083e16029037e09900e989900ea89901e4bf11100c0973c141481ba84c813104c8ec4c80ad84c8168dfcbda508e589108e389109fa279047bdcd2d8f7ba2a7e0d55feb1647fad9c6d9e693cb82821037e0910143091113d97b402778026cf13ea5d23c6a4c0608a5c2073c224333a030640a039a11204dd57202ec1e7235b6a146c29d0afab7d64e8356db229b0281901cd089001cf0891d889086d88921d8890c82a07342247622409baae401f5e065a83c98890adbae90446504480a002c8423c4484344448515c80a002c84b015c81f795ca34009240207809962242734ae4029d8799a0234040f25a9e5c2348080e4ca15015581901cf08901ce8890275ab900093e01ce8890265889086d0890158249182b90275ab90526747653c2aa368a6016ad0d9e23b54160011201d411202ab032039d112002ab0320ebe0325f4d83c28892bc132c44a5f1305720d4466044846584484b595c821b4c1641b3416421a0925005560641d8016423a0224073c2240f0a2240556164239c224073a22421da22405609243350f0409d6ae41a0509203860b206ea11204be112050b23b11201d411200492157720201802f01cd081026eab10064aa0104c0d6da3960ea13eb08208000920134001c842f438842f03883ff3988080e779597e05e0a0104c02366364d865928c8281e895081e8550a218b0010101c1cd6d03342020b8260d83a9b0fbf082a2b640407110040b0040b054b1f98fa1feda49c0680410804b7010d5b467e1a332a2b1c3dbd2dbc9752f25807599d67e34d5064d93ded0ed51db51e9331aaa1c779c4eab523b67d37368cffb680fb7c37dede1d5246c70dab86b60102cc48a2c7c1e0518b3389d08482310418de6001040a03045e07a253207a15320101c8e2c40049d80134143963963b7136a973ed940610b142210b2422c963b49d16e9b2daadefc897df9c4ab4156bcb1e80e90410158a01009a03a410405628043126f64185cf1e1404130041b0041f069daedc04173384fddb373b73e271458fe144785c2dbe026815d9a16a0a865e013408d5019a086f31904210c83c212cf4a21c7d9471964c0858e38f1c61ec2b4c6a5ae8
            else
              if i < 10 then
                0x1128cf271b18048711bb749fb784e6abb8e88f6391c50a3265e1ec53bee70bf8c6c111767b8d404d42a3b3770b96f89f57b97d8e05723c1a6a1000720201862f00856363dc2563f2afac9c262c0cb83ee785be78408d050081e021a0a6841cd0b3740b9ee3ac99147d44d8aceca74ec9647c15512897b90103c013787bee423fda79100c21787238870604b508288ce400f09084a9517588bf05a301832986a6f33fa38fb8eb627515abb1489866cd148bc8a7c93346d2c9d61809b1d4c03cad7fb599ff29bc427c045b01b8c648ec9cbac9dbcd5a3e51f2cb8404d3000110cb251905408db03718c9036b8c96a0011809a63380020b80217959ef62cfcd5a001d82d660381c27555a331825800205902dec8080e0f2a05e469a8040b0041305b5f8d386b6a8f95007d3b4a344cedab4a3013415496c5a140101c2484770e004214548421054a2020391050090e00ea9191100c1178b054813108ca5fc389ea9eb5b2f86afd85147d15ee1f70e5e0c1845580d3975358a97e7d49f24ca9cbb06115603505cf6869205008162bf9830101c19502d20c17bd10101c5f7b5008360084e0c35cfdae634f92b37fdcf9a4eaab620101342046105cca8ec88854060cbd10161a7deb18009f061f7e67a96002f9568a7ad470308583ef050941f823842188444a6f1df3b1b6c7ee69dd6301f6e723f4fe737458ab47fb553756cd271dba0eb0fa03d801852e78198aa57ac0dc392c947558fc0625a09b0d4b644430e7aefe08f028b417842c168b0388ceb1fa40cc4771ddbcfb450b04e30d2e9479a9b4f184583e445094d2ea58796dabb6e1a7eb23f99d47f9ea555dc9399d63f5f493f9b63a42d911003264ad3cad3e71e07d6518d92a6f8ef33a8fdbce47e90c95cea3f515ade6b1fb7c8700edb11a9b9b478b03628a107c98a10a0692caa11e122206c21c210f122216238a4448281a4281a55577888f02d109e2b4103c4ad14195023410dd002d11834128b41361a8c1a09a1b4071f0cffbe72bf34ee25996579e5b59fd5a2990752c531b70301cc606acac7c35958fb76fdd4b00082d55a29800796a3e909cc10545270dcb40c6841cdb00141059a1a6ea097c4240403025e6c300a07c98041f699c820dfab245d280dfcb2425bace55f969dec4f1f23f83a0134039d789f50001900321009a02f0f8132950811889a9aaa995ad4c47b545938e8009fc8430fbb0d2d003090a0514740f7ec24a0c0143b09284603f3d91fb3b010134018480184808d033405180b1da96a8a3012a3f5cd9a2142130a240994a251081ec308704e220b07bf5e24410e450248c52004dd02869080f97835b10ec751c05e0a108cfbb1902846b40881e6c08b41d6e1e4036a9a400044deaa9fcf6ea88cbdedc3a9623362a423562a5655b1fbdb39c27eb7cf92f55edf8d00cf2d90
              else
                if i < 11 then
                  0x9140704507d28a8a038d88ae7fd16024e0813011881b09009140f1211883e510090582561c124501e25f8a0dcd50040251018c268f60a3cd1ba28e2bd8ed18d10196296a7e6211080414688432013527ecb17b25680e921300069059a15430d0d36c7e705a8081e01c321102bf97840d50082e08d99a168b1108140604bc099e665cc44d3834050080518900d4635f8d018c35c07082040a03165e04b510201d345230018b2f280a1008b9b6076c0e3e837234fac9de71f7f64260e7ea8ff0b638ec32da0a28ff7cf3dac1d00009026781901d50217303840e22c43205018c2f00ee80c610be900c6978134cacbc216c1641cf80f3e09f10d92de3b1f373ea2030c42f10c67b9688e32db5331b73f4564723fc1a376eaf2ec59706eb40206f340210ec4028c78a15001c901ce05100ea9f9001c900c480c297a0de58a8fa83d30d4d49c00d480e701880004800d4806240604bc58b65e0394392ab467c11e8f0041bd410a4410ffedf68d56fa77c4e2105247c3d9800371bd5b977b3d82ab60fcdf6d9483f272c7f720a013408dd08508212a07380841e083d02f109faaf9041a98cc80e50e4842dce481e80e483f84cc81bcce49140b057e8062c804addfc84ae1fc8d08a09890725af42281e0b4503c41688907249180f304d3132f037a01107e0189717a59fb338baa8087fb989063e003863320533210702f009a023d800284000e4000e55e3f00378121780e709080e18bc82101897b2f69931cb10d126000321289464150336c086ea0a6a81cd01132133488d243798081637abacb602039df9f06bda00101cac48faca1a0101ce29100c49793234d53ed2804f72651cb2cd9bc6ef346d8b45573227a06cd82c601fd26210d8342079c7a2ae9b5a3962fd0a809be547807bec6d776f494b9a9ba2a64cbc7d4f86ced282c2b5770ad68c36d543e25fa2c0740f44235ed840f38f45a8085e00c43d1574fbbd3380c43d1574f3d00ec1e8b9fad7cf8040739e9a0115c42fe186a5ea9d2bd9ef480ea9a1365ebd99aa412a9d6a0203830fda0103c18638ef4802178dffcfff79fefbef498bd4d79f494d7b402039cf4a4a666a90101c5f9ef20c34021586569dcf4aeeb18ea910efb2e2038a2e2450610163b1f9aa1c334f4000064000658916ae7e1f14464610d70f2f2a91cd5bf59502b469206fd69206fe69292aa56ed90886998903ef3b9409ddbb942070d103e5cac843c0c491138d09f79012290122909009a0257956f32d217908783a77bf3df94d03871000be08649a14004b3a50eaa7f9db997642a3ad4f0aa8bb7c3ad488a389ccb8a5842ccc08432cc083f0ca884314c0b501022000220002200022a7c7caf28508084e0085e0087657dcf75b6b1f761f61cc71d69ca52f917fa311d0047888e58042f2c821ca02568cf86968594b3856cda3
                else
                  0x914e8b99a85109588692aa07a70b2b025684958004301bc50b03e24248c037c0e5e500e684928060ceb0d451e8094c1256d040a0824bbd01cc092d09f703603789ee02619e6072896301909db8197b0309b6383603b5b6f3c5d83bf424b41e785f682046a8072024b4055c1240d86124a04c31ec0183092c484748317b3fb1bd473a4023e0d8070d5884fc96895355020fec09202b2092413f301c4480a80ac82484fc14cac066b81b7c20ac59018665860aae0a814104158127408a78ed138e80069a8ffbe3ead1d2a8df29d31d4faa978f1f13a038a08250738b799d77cc625c2000326402038240003b64d8c76c4764ce395f43bbffa8dd1624075a75ec2a03900c5a01cb0625558189c81894232a03144e40c4a44448560627206201ff062500e783101c703173aabb19b809b1aee6eae94b360da2062173eea0c0468527c6f4a8b00e58312a25d8306033630ad5810db0cb9f3ba950688a95d985e91504a60625680c07a08073c18812a018b9ab031015703128072c18950dad0620dc00621960001e70939accff6ea401d31bedb4027a18e040bc41c12a1b4563b1ca872d94d57e7754029b52e314e62c9d13eff1abc593a252c05580c5ddb306c7205580c48601b0062502db77c1a2df38a4503142e94b5ac681d573fb5d344d208d9a00e301885b1068c52c03860362403960c407180c4a81658460590003b1633995802cb09c05e76c0038e0c4038e0c409052c65c4006f9df00b2c0f05b15d70a580165b960038e2053f39e384f1563a8f301be4bc401be4fcb1a29ad33f5ae7155130ef5062d5bfb7ebfbc75f43afa1e21d8fb4f40039915e1d8cbde32ac7f0aed3e55f1ae30fdf31d69a18bfb1a265741d5803a087fca7d479d9205f4c33053bc06f85b2c000001388079877c03118b84e6543cf9801c503105006f80b079b9806f8072236560627206204a106202ae06204a406204a206257abf6ced596a5ce413bf26d37b57576020539802681d50be739b53b5df08f93e6b0001904498e673d011aa033410db6944063087dee7aa3ed48c35479dd8d85b743b4363b1f4f3da2aa053418dd730010c0d51fb5607c732592cb86cb0d1ff036de1dded581fe9465ac8039a13001c11100c712e7eeaeb3b1f06bda09e603530c9fd7c348d3a127434a088090eb2c0d69cf993d565f8020dea22421988c429c63575be5d3b2bc2f841433f63dec7864fc475759d95f4bfe05041b604b5112f049a0106f411210ca4628bbf83c1a31567c1aeedbb80c140039952ea38546210b049c1216a5b70fedbe795f19ee00fce09a1dc68dce439fd0ef9f100992348952cc1dd0d3b982a450ac168a219e0564b0978b0b11cf11210d911207b8018c212e0018c216ff01942198201952097c59140704507d1140704543f36874804c04624503c484626f91cfd
        else
          if i < 18 then
            if i < 15 then
              if i < 13 then
                0x9a086829be3031aa809a046e807e040853c01f3c002052b697f33259c66a580fc081627a5cbaf9197291fc1dc55dcb87714efd64cf8a7737fcee6001e400025db71c53db71fb1e06e5000710fa1f320006434c58d31e6adf380034ba13f5238c933f4599f80d80c90a36001a416324163242d8c051a42c59fc61b98a0f88ce9c0d8de5b1b631f3cbd44e9c73e78d38c7a71ced8a7a20fae3716f52e000c2201822018204aa1822003216829148dead2003288837456c8006100513496351c4789f38ed5deafa28e29dd8dd25a7febeef44c74ef4e746f102ae18204a418204a2182538002c8d850e1435b5c039e2e42954d85cc0018804df0005101428b10203e07513c88e28d81428b1656d82a87c38c47e0aa1f1280a9b0550f804002880a1458a7c6faa6f98203e004a97f5b4007aa1f57805c095c2a4ae8127030b4295e3a4af356152500c28492b0a92804d34c65ad9216485da0ea72f121d6242ee6030a1240da62a4a043414d0737c026bb9a2038202684036e88973339c844806c04494071a224601cb112565785f6a73d6ef801c60892a000a435465e4a84c792e0946f0d8d716ca035e08918202686ec8814424901cd102501d51d1730b07244d25e27ce289c452940670940166102454058810cd580cc129800c802e07ba22284e54e500800112a00028d9053307144004570cecb9a2b5152e318c28587d68710505aa012a83885eb0f0b98001100011009a015200042c3882c38a456577ffe301800c0e216181c400ad738873e71660e2660e288442e83508c01d10c23009aa0236c03861e4a9a8ae0dd1a6791e57c75f78eaee34ee348f50c7bc00bf2b2b1fe163c696d07da97f800b306101c806158d40f0d42300a0830ac1dfc185de877f86128285300284f005391508261c079087aaadfe6a05829caa854519f301e42803503c3506c55925f36fd54466e954bb0ed45ff8cde2a94403e70ca3e473a771195f6a770f81b802c8c1fec024212c3641ffc0259cde8ab37cb54d445f91bb70d8e5a83e06e00a23014204901658297b0a3eadf80e2c24ac1501568490edc7233db1407d48541fd6124a81568492a098603f382d9c8c411d2085e09830248756cd85f58060c2483f24248129c24950e80a1024b980c104908f480c5e280ac824ac026803fe587d768182518496821812418124050812405601253eddb2db2c347028209206c4092b015804946a5e3bdc7791cfed09623d79e002aabb5b7f1244517fa5059414939c7b01abc02a46ba071612560f7e47ee18a6490d80ac0249b3318d8db54df61b081800e7006f820b5fe3aa6f1f6a08362049587c6d0311a63187b1a815edb8782039a124a8e56e406c024941612416124161242bdad3edb4f50567bda58ea40e28249416124161241612525ab4addbdb291300e80ce080a1024
              else
                if i < 14 then
                  0xc6e445547e968c38609b40a4a81771b126512104af362229737cb43e196b2d4c8a46e45e950a832d6512039a6c4a04da0525404d198802c0d5a1f55a10f9d601d13523049a1a6891aa8b1a526961baada3ad03c768724ceb48f5c5d2c55a571a22696707f91a1264276e4eb820934879cfdaece265fc17116c881338073c048420c04b980d91a1036f1a16804d000426e3c4b75d808d301429a102571a12a066f810d0f862b271820e6861a1061a1048e99041f66c48f8276002a435c42760800a9061a14ebe20f884005483e0cd080e2cd0aded2b1a1283eb404a3332d0725851265c600d98664071a6646540e40ccac2f8722a99ea4025599900e619900e41996bc0004434ec69df483b758000901c698953a3182f843b71766c8d245090911ab18904d5b1c77223f7ef4e54c5217009a046b81b7cbcac392b7cfcb9c15b8aa39cfcb6f05bcd7adf6f58ec7285573d97f03dc009731ef78cedfae9d57c5c1013408d52b1612806c8b0b40364585a14ef032f01c79616812bcb08c09565840390585ab07e5161198a3b4128cb0b403fe58461daa4f05c8b0953edd00040cd01ff2c2500d81612807fcb0bbda3994a8d585c5b1bb8565c41284b081290b095e773038f2b2d41803136bceb0fd676bcb40f8000493a5a2a66200045122d46c5379c890026d808d300011000d9278f12e5000d93746dba36d1bb4039e4e405624e5cc000c8006c9989c83fe2a6fad1c51b66272a78e58b42003648911acb44c12889c94ef009a00344dc53f5438f676e29d795a5c039e4c42956030c5cc08d0390262b000d100e89310203e07513b7d7628d80e8931681543e3280a9b0550f80400688074498a60d8d4df30406c0158fada00af00bbc0032491d291b9400324df2c59e3e63a5da01cf252e63d73d73a7750ffe377a4eb6cd20dba4840d96485cc006093f230f8a36effbd200305d2e475cfe6fb8200344070a304cc46560d3b3d607ac0441184ee0d009a066f3018517214a91c2b2b11903699192812746c9b5db5f6abdc0c5637444d3806145c81a88689416623214ae382b014111900e5119596c5c83e9868a7ac6b009fff9756dbeeef19c57d9f57703650d104d5ee8e7601c8232d07598d1736b621c1b4808480d864650a0fb91a20dab17206ca1a2e608d8d60ae8b0af9bf8f0787f0039446407164656444481ec6d22918758001080a088c85107c6b0516ba398237dedcf2b0fcc6b0f481f1ad20808c9c03944642903e2a6dd18b036291901c69191bc002c4026c00e611100e411169c19bb3d61801b220204ab20201cc20201c8202d009a046851b604cf442e6030a24431d0239e081420f122a3173001220012216da452e6030a2449e081c70f17336a00e387885ed51cb980c289100c289106023300710b1e7134406140480004a21198038657ce50
                else
                  0x87412018741206cc412e74073104b4800f87e8251ed97ac8257a0907cfa0918fd0490013100171001703507cd49d158a28075188007880078035944a2d05c602a80e6209681a9030b9fa01930520dea0c206a20c25040cd506fb061683104831048669239fa09676f60aef5ff1b051f9c327daa3c0260c4129b73e76f61001bc0434150001aa216db4a2564785fe0229e08b0b41202b141202b1412204122041211bb8f5fbce0db16b68f06c304082440824095a825141cb1b4df3e02008240928184b8d5241c12850494124e483f731543e0b1fa092000cd16a18824030e824188241882402078b0034b80803d380020782994034385c056d80bc8080e73c141bc21841b9018403648241f36825a0b4120b412997b9509672f259bfe0008c0401f2c00105c010186c02af412d4100677003790308493aa493b758cbe5c052580092a18533cea0b990520dbf0c2d4cbc96afb4f88eb0c9f9b47916cd5f7229c571db11c7864fb247cf7b97986db632dac81f9c8ac65f2e01f4c062d81a8c3083507d0a0d7882460b4120b4129c85a0953ab98afcc1b6f9bb8f06f9eaea1537a2adb2abb80c01f30b80767015070c20cc80c25f475035206169bd617d7d1c01049b4f5bd8d617e7a3cf470d41f42985563e2ab1f5f470026c5864fb5391f68a85a09002090fb45ff50c1b4b4534b02af41202af412028f52c4e123fdac2ff18c005a0905a0905a090254a094d3d306c18254a090254a090020e002061700cee058fd04807410480abd0483e7904b50119c01ca4121f58a21b7ed0501ca4121f5b1e47e0950824dff6aeb3b5b740500412129702822ce5aabbf4b5ca9e80103ced310f8a850101c42e7d0080e4d3a2eaa5b4b16ae0ac2809c09a00826008362fb57a6251b4072f92c6002d0481b450482d0482d04804231bf9fd2ff9409381841bd6184071e8241f00825a0101c57abc09381841bce184071e825a01f80c201f80c26280fc06114b19c7b5bdd8364c309a58a9b010ccb57d62f5b6af62c5eb63124ed66298042f0047f1178636a20da88915698129504b5a96d2c1295048cefea557730dbe3a335e03904094a825aea2d92c4040703e6bfb74db4040733af83f6f8080e7798805c00025328f06c78f600024d01c51b12897b9006cd3f2296187e532c05a03d1532187e519a4e7e7e41059078e3f6187a51909cfcf4820208563507206b0072d7405de0640d600e5af30fe73c251a839009ae02340cd02ee3c2306fa0090001102569d958376c049552e06b2b83a0de0052e6cc74560e900725404d350a2c4e460360724a0cd604212f921cf1a85901e701e606d959674cfb41b2e3459c7ef058e685f42f1fbc5563f1558feb2b1fd172bec8dc93237248ebafb193bfd00360724a75800049039653e0a804dd019c108f400c61730235c066e405d
            else
              if i < 16 then
                0x80a014c806614ca63806980b208d2162540a014c806614ca6b03e2f8019853208d201b82d4061d4c8314c8314cab3100105c0107cb6a080f8159b0008160aa97f8807ce0102c0d1c5163e3ca72ce464242492cb264960c6558f8d36b7e907ea0746d201cc80fb031066a0c9392712807d8189c9389403309c5a800c90241099009a062240d320a4046fac0d320a407209a560337c606de4d214ed7bbd20f62d5d7007403649a403989a5aa970df43ea5d65f55de1bafb2fb2fb2d7d58fda5eebbd65c0041a686081a613b037181483f8030b42c377c60812084481b713494a8a56879695934852b006b8940630499a8ead1b447f3c9eb68945a9f836c541b447e259c87fe3017e029021be540c6080c60806c93481f9584b42db203525a04ae4d2038c4d2566b2a5fe9e0814026968567406acb4409a4a801cb4d2558aa5f682c2b502d0126860912291e7583a24a8b50317204941720000f9da1710206b32225018b17248b56f63157798771a7bb47f6370205e0036b2510004605056000e8a5106a8ffbef583c0b236779b0784d5e1d300818a10d22594d5a23acac7da1dc6d77a96296877148da23f17b804bb0003f19920872296d39f9ea7b1fadd9ae5ec8f234a46026f8c1fe20e5a56482507450392a06058039a90428d80e8a41365ec8a7930e9d26a3f180010808df2a066d8060920b50635c060b8d97d95cba8d32055c8e403608e46f81816068e2883e050a8c4451c8a40c0705107c53ed397179600d69035900d69009a046fa079628e464242cc86418024180241602406038c58c0442c04a310081866681b3508b402058d51eb123fd9ecb1465a4841b71089402818001d9dce5a124d80c0b279dc51b0a66b22d0cb984e08066f020d5c024a8399902f61990181600e6a110a9b1e45a144980741088076c063300c07051b6a6015407410886406130076c060f2290890196f577134cb61210036018242201d04220fd3422d4109300033011a300041700423004671602b0118b000abd08b50430c0428972537c00eb1aadb53d6b54458fa273145f51408600176172660214040724b2537c041f057de32e5312c4b94cdf2e3dc0010dc17bf01de217c001de2c759dadba567bdb2f5d6f714ee6fc07d1a111021104c380ef907d221102552110cf900ef9726d2ea59262d0102c8cbe0007c84700c4323a63a0102c0d960d2d01f683168043702563e1a3e72d8afbc3ab24e5c7d2bb8eab1d7531170620d940d20d8f0d2507c03e48240682406a64020980bfe18405de6e40364825a05ff0c203ed0c211e251207e5572d003d12b2090a542c1283a38069f01ac8069b03a000f9f3c02034780018405de18403260a40d663e427d8424a0136c0469992c9f583ef9048c6a0d80d461843c607d30a6080c3a091fa090a01e5e2241a80e4521003e01
              else
                if i < 17 then
                  0x4a80ffac100ffac131bb1b9679ce7be3a19bc621184b02448167900e82c100cc2c101562c16a0223816b0416b0405943f8911001bc8c01650c674667f472582d52000b28430042303ffdac8ffa333fd63be232b9fd0228020595374080b58288080e771df11015af2ec012dc0108c02ca2bc002ac80b582e8ccffdaccff00059447800458810001201f20181c030180c160002405f4024090af980356f782c0be8048041b07404807d804adac742f380382fd440c70812148c812548c836548c806ac8c81a588c836448c80d6083bd96083bdd60b9f9ca015fc03ec03251a8e103570092a07d82042b4ae24af000e106f70095a834cf741c7defa3e8c5607e83973026d0712ae01cd5821581f1c7991c630d8c37c9e4d46dafc602fc01255596094d59e8ae188f01b52504371c04a072c51c8c8486aa1d32602ad582540fb04083e056094591e3a0e8530156ac10253ac12a0188b0d900128c54ef581274c8b5d000e100c9969280bb430ac0306584a80c10e10185973013470d01232233560d6602680819019a086e80428828d0f3458de6020240268087100071000710002106ff94e78046b00084807d83881f0d1f083b2002918060c3890058956a641a251d0ebf0325400188001cba89fa41c1f0cd73d63f5624001ac2d4042080020807d838831588040b1b8fb8a2c7c72da67957953e45e021f819b294418ac429eb4722c97b18a539453d4f63019856202ac562d4061d588315883158bb9880082e0083e5b588773600887ce502418c9000690b8c906f7869371b71f4324dba1a65b8db8fa1b24c254e144ab8003485229a8cb5a0660cd8012543724209037040496dce126080069000690fee7e92730156aa90253aa92a40aa4d95bc8f1a4737e14e99535777ac1d265c5a8006117e9c3f720394a8560daa1f29dbe0eba012b02418e9062a128123b06f90f96a6018354207a801a7254120c7880fb460801508923918eba7da731c87600542648e4639e0e2b13f14fb4c5627e2fe7984a902c950df51f250b46a3cf07a0c015081b59509123918e72144c86699f73facac7e443b16b2df79cf3df603f21842b03ebe438f8fb08c738c5607c5ec9f7f21e430542c4cb1dc7559ac0f8ac0fc87990054208fb7871581fa28ac0fd6461b81581f41581f8fd2df4517f0d5a197f82c25467c5ab8042c8002c8002c804d01c347201830b204ac532d4070c308d51c812b14cb515a75a257c02698003c409120c4046d993995f47910ec964879e601830b2401425622521e0d147920e4187e8a9962630db0689300fc85909cda9e0963a9602a066821b489e913cf73cc618a6518d643eb1fa992000d516a020a40a680fb059024a0f1017d0f10bda3692833451c81a807894b6e798cb25e8a65a389452d998cc1d161a41f5c2456159e5e2540443033411c
                else
                  0x22ef79ced625f5fdefab170fb75338859baabed5b86fb5b7c7c56eb117240b56201f7fc8022801509d3aaa9101e80405200800d95f8b735f3cfacb7c0501902200b735d3c8e0a08c4017aa451220391e4ea2a8000f9140e8f5cdaa45548846b6d77558a46b8afc03e4096d806096b806045cc2f683b05c3705df314021d86a7a5a817702546182f38f09509de2dcd00d582173353a2d45c07a714024b8179809f78122195d3a7edb8e13041981fe7a71f638fa1e8bd86ee809183778076f2c23927e5a81778276676da7edb8e18c798e1f095800f21747d1d06894740bf004807e404950df301c6cb0952a016ae0e8f0ec0e880dc0e821bcf008560011900c1009656dd247a28714ed1dcf1fac12000dd96a030eb0418b0418b04020582db8c45c0abfb65ecf2452d97b2d74c7917808660669261024980901402c100cc2c10c54bf8fa28bfd93a8e006616080ab160b501875820c5820c5821e620020d802119499ea9ea080d8016b048980080e2bc03e76812141227006ac122303a0414b980bde01768090176ac158000482f988c80ea9d0b98000900f911900d59190449ba973f03919017680908e322908e6a290024e0f670bee01c1acf0033a88c433aa8c4c08181f1de201f03d380d9158120874812240fb7007e404bbf070ffc1e3d7b0d035791973005821905c08b5c63e345fb267cf58f19563f195dea3a0f0dc6d4ec50875b2c12db9f23808707e27801608016080bf48ca2c9848aefd9308b44c7577c45b98f80c03f2024ac006201f03dd01631326c9e3addb9a0016080bf48c8caac6ef884c102fd2320c47c160e9148212a64a2d5c02178030402423f4f0429d6c18c1983770049511e712cb1fac16a0620403e44640646406ee48af65cc048c817f40e070376804ac03060240304b040576cc40f76ce5a98070c4c81204048070d9081ea19495013dc0023201820120385442048102efc6d671f63a07441c07e08c81abc8cb9b57ba20f4fd07ffdfeaf3f5828a2610300fc8092a030eb04030eb047eb047eb048007825da03e38257203e181a1f539647b26938e710182582725828c2b38ef8a00c12c1097580eee409d800ede78363501be23f5824001c52d4044b0124c048167a2a651d0da5012541a816085ed807089564f0a31982f91601d05820198582d40be804812548c81a588c806ac07e4812a160b9834d26102fe814de06d1809582f340a632a9cd5cd5d85edde8aa3b4183a485480bf0048060d6080a15608072d60950120c014bc0cce01201d058215cc01c62d4466807749c96093b3bf6b33f8ce280e516a8ee5bb3e0001d302d6082d6081fd00720bb95cff188027a99e0035e05ac1036880eb103fa00e4904040bf5308124c0481c8c81204079317d9da51f739650ba0fffbfe893b4b4e2b3f8accfe1e5fbfd0c1b7c02
          else
            if i < 21 then
              if i < 19 then
                0x8d550c09956000467bf030d5ff139a3618384e5f0103a046d0ee04c61b55e1a83fefc2a1844b09c444488f89b5f43c4623f7d2566e6aa1f11a403350a4e10c55b110098139424b58088740296aa000bcefd6f0746a11fc0c5ac5de48804c105203ab09213b4092d55379225f1e161866818d43999b6b27ffd5e03e0eacf5456a9aa0615059c8b450b31ebeb090ce2911488c0427afe547856bfe041c17c0a1d9e28f9e80a139e380624ff955a7efb9afbd63ce0b5fd3d14514752f9ca0805198c2d7ea50d157ae250e508461065103a828097804df79ca0b35c7d68740c506b2bfb26910f883d7caf39caa56bb6574dfc15298336711171109702218ab072d63508844228a9b545a6d480c04df278ddc80e5ec987554a7bfdaa838af13e08f47edd8f359fb7ec4bfedd1cd72e1c723ab3b714f81bdbacb0dd3e0ce5be4f7f6e68f94cc08d129b042000dc4978c07daf76e640f5873021e16e0082d5586f4f6f4880f25bdd7aba900a8ae687156bc4065a2b6f084f6d75ebae5fa7090a5330f04101c8103080cd8edd57d02534085e817c90d2d40ea0288da862119b70b29ea7328d148f81c8253c04510001f79651eb0f989804dd5408077d81dd7299d800a8b3ad037c219815f02e2a6adcf2cf2c0b5681e22367ba4299820146602016de02051017024960441b0ab28e4730311d1512b67b8975fabc4a1ff015b7ef64ee0098e514c1844533f2f6880d945011b1009013c4a2a3319b4d78aa6f4ead48ece2710003d1c89a6860faf3b7bcba8203c988205a186008d5dc4cd089ad93a26de630fc84cf9953a9b5da128a8c8e832a81508203c18001445c075581e056b36f63e6a3e1ab7162fd3ab6a27d151e5dfc281eb9d30011c14055f80b06f0ba8d358371432b131f68a374ec628a8da346e5291101610019682ba800177e4407618f0531f6c453197445b582206445c418acd80f23ca82315154dc519c7bce77f03b403ab1dab2850140603348f019a50f5ec417cbe76afabfcb69b5732a086b380f3308f20000d9e4d28a567b421c0a6acab4ab3d4dd6d8665c3ee1ae83eb5c1bccc627f222395058026cd5786d1980051480f4b62dab6a8b39adbeb74f2b1bffd51eb7537d75280f5407132676cadada9d8df795f77ff8ccc00e164648dc50104710002882807030018d747bce44f3b5040a20d554f380628288c89e08040a201cceb154fe0a4ee777df85475d4aa7821c3f3dc6d9c8ac550225641980c50510d7f039b0106a26b1febf6f017ad2b4ee84d5bbe3751540f049bacb703e85ee381f95d53fa163009f20cc13c1d2e1805795b7cba402c53f64401f325755effe28e0a370a3d629ab55459a3324d22ab348c615a9a4aaa998f3296d4c1b35288354f5cd2548e7c7dab83ab1dbdb62cfde6bbe8ea6559fa3e8c45c890888888a870162452
              else
                if i < 20 then
                  0x95379c8f80e381120037ae090b1a708bd15c58d3c4045e89e20480088071c08838771038570388711a58f8c92840044400443faec954421c2b89ac4d25d94c349ac61c1989a9adbe2d1b53d8d13bb18abd21de552dedbdd744a47f84de84482c2fc3d140f8da7616c09146424bead13dc6d9f4803046d669a926198d026f3842a004b510c4a2180c6b3614c098203938219e0250356021a75db10e3eb0024cceea72b72f0a827f856098ce427046447ccf1f33d558986640ae7e4c00331b5ef1868f72febdf8ad3b5a3e89d2b1f4f552fe905edf1587f6f8ae002a485195130cc8898263586f7aa1826858fc5629a43b500b368fde0def32f9c6565cca8b668116a364e6f0b4432a1501598396aad6d0e5186afea305c09ca1a5a825e84901d58696aa11f0032d40acc24b528d40e00072d541557ddb556b2c0555c4218d02d4a8d6d4adb0860aacc04d0437554010342a061e053318092180d2d460248604884ba034b5053423f830b5080f031a0002595fa13fea10e130ac88551d1148f400416000f2a5ceb14dfc920b000385d3ddf68108c902c08c903cf7bde72860470610b0563587353039b256d332be97f867e4809211a901fecf33872846e4061b0b2d961b1806c1809c1b47ae56e26158390008c1eb8cad98f46c60070163e29d2c0f8c00e47adbe0020510c382d9c60072933c00ce8ad607b6201f0c29e6b2d6f0b00004b881f2de10119423a714e284c228efa79caa227a02200c591f3a3458c42cd4001655b652ded91c3e5a7b928e55e5cdd2cf50fbafe4c8b59e271f195af8b7d5b843c0566124252ad19e18092f66bc420e80f199f9c56e369b8ff880f02849286b8c0260c0260c026074204955d34623e070befae82615850d22786c600705da869088890014abbe72760f12abaa5dce30f199ab70a672f5477ed056d5b5436670054d6d95bdb629088281a5df2b6fea54619884c8490c0690c069043813d05f10aea451619fa0002491c888cd482c381b1111231480ea126869ba0001cac000c21af732a261191899826123c2b11ee8900120d6ae5342b069ff9798200035f8bebdaf187b275fc43c03a8000fbe08d33191f7341e3d49f081800eb13b6fdc656fb598315eafaaeaef55bbe3adb95a7082be47695f93def223be7052aaf38fbf38fdec9ce428ed5bc050689d7f7debf7ec4751f1fefddbfe7de57d6ff5edda93c42623df377b2dc94318e55e21e35f7194931e52588bf6eb89ca97f1d54bfb4bdd6420a1803201340c046aa05660c5af63f7c7bced7c9ef3954ef63f7c042999f76dd113ca02b306204bd06204e50c203ab0c2d550028c4779e5fb9d410702c6162aaf13304c2478d5c285147d508aa28746ea9aa1c0d88a44d115e9001880aaad8d55060af90e913229516688b74e0d0a040e204bd06204c106203ab0c2
                else
                  0x87e4b1e3353a213ea05900b8df30f21a3f4f330fcbe0205900383e34f474dd34fe652deb5e8c455df58a143c7518d4b3327ad4455deb2e5f194cd1171172f502ae013403478da54f50aee06fdc08309836410011240581152676cb48696780729c63283e180ec000dc707da81a265228ced0000d1e0000d1637e3f65ad61a2394badb919b1e2b4ff6ada81c1f74045db7b6f6d01804013f02c08878fb88a610d65b6d1a03db8cdacab1f98cda6b399e5651dbe61e139d7de7ac69b6d00fbbcc28d4adbacbba15c28bf30f324ebef3d66ce86d0cdeb0dfd50d23992b0f22cb1b45eb5e6737cd00db69d1d6368156df3adac3da1dc88faed08927db403ed3301343078faf375c4d8487c183dcd91e254dca66165591e8c5c1a9976806ad8661f1a04480ed40a04088000acf056882892694f40e38f459b337e3ef463ab8da59583051e21a3f9ca66da5b4f634b6ad662c4b814b17a9ec619f1dfb90064c2ef6adcf43968f54daaefed55556d577ee585756f0f6dc52be1aa99f1758f37db25d6a5a267fae9db76f4f07b69627a561e096272c4e290a0631887da0c0220410c00b0222808c0012c0a18c00c022ab46ae93f050a6044307c323f0cef4ae95c0058114306da37dae357ef3bffdf8f802e33758eada255016a60e661101a741da0001dac00c1f52dc0cd0307ea1515d0da455b14675cb5f5e5b1e39d65ad27ae18880ab752d41fd6812cc08a310b8ded5baccfb6079d1b1195f9aced1fa44567f88c2ff439ab78f5e72291c8f94e5c5e6d761ba2cfd51ecf2dd40c507cb1debb6de889c1bdad2b1ba8951a02b1a736acd329931a032e6d75dd6cfbbea671aec7a866d99e20da62a25df477f504007498a67a8340702622276348d7ce0002207238cad181c15f2f5232d8f27774f93c62ef8c8f9a6e533ea42e8c8da8dc0bdd897053d1b46631b71b7a93bd217181b24089358e8d98646d50fcd5b5979367403accb87d36f4dc64e9c5d8574f07818219df0abd696c62e036146eb4b665b5a38981c2597c3bc8edac83c7e3bcb07a150aae010b0220002a6cefc7dcb6756d2615eb2ed9d9c6296c5d1d4631051cabd8a60d400088da8d3ba5353d75a2ce89eb4addf524daabfd1143e68d4f539961dc7e3beaaceae350d9751eaa67295338850248dabfd5ba05071779b4015368e5a33080598578eece0584d9c671c8fca9abb3628f0b7eedf2495aff85761de0031fdbb7a33d60c0502044b763508dd1ba9ae9007f408a6b6f01f4d315bbf11488a1407f408a6a6c7554fe91a6eb2bf4ebbf1a2c3668d59ea3e4cf8fa3c69dd59eb1291f1367acf9967e35d37d7ddbffb76955d3eadd60c3e34ffb3d571d55b30fbf155651d2b929bd619ea1f7ca3a56cf5a57068f3f7d5df6a6c9d5d2db2581f34035e811057c9b65ab5d000fe8114e207fbd7ed7c7
            else
              if i < 22 then
                0x63d56dd56df14d5cb30523cf2cb3f7a43dadd3459e923c05ed813db249c0bcf09c0bcb07536b4dbf42a70c671d08f284c613640e12e7aa52fe3ede2b9f0a3eb1e3236d8cd8d0d995fb8e71f5167f88cd895bb6db535cade3ab7cbf931e42e17131e98ed119b32bcdb9c147a7aa777c646e35ff69db1d167fcd31f3b56544648489b28a4fcea5b8b82e2b8ac5cf599eb2133c422488326392cab7feb33b567850acfcec8c3b71c63eb2b259351814b05e28bf187c2b15b9566bef6c7be3396d93533f381fb058b0b3dac2ffadabf33552fe5d296aed5eb95d8e0db3f040af0062701fb058852405883007e30524458bbd56bf5b735fad6f8fc9fabb458c00f0090a478b10d5780cae0719bcd7abb100bb436ce1f4742e7c2c9f8d1f248f3f8da75523db61d00a8005727b6c7d3613dfa47d0fbbe0ce8b38fc44f8e7b5e94ca063be3ce3dc40da058d7731a527237586f83d4d5dcdf8663d74537caa5526a48a07e9ee29e6fed6f1a1b8d3348a42225a1ea27944749f0f3d5166daf689a95ecc4749f11d20ffe318e8ce5454ab3da1543cf0aa2e789c04a63b7a29549a46281a15c60f28ac79d2d08b31dba26110d07c1ddb23de34c25ae018d4fc0f399efbe1400299289c25ecd996ded7de54c302f721c596d75caeb389e8c2ff884d2446a2ddb9270a4670cd19a0634632aa8b30206c64f7f03c54af6710202c4888b1710201c8ebceb6adc6dc7d0c924ac1aa4670c300440d52064abb4199a0c4d4138107aa042019703211d63fecf2425d13a0b7482976588fb1f872e83e72804d023415b341f43b897cfd5c610f56eb68f70ff410d9f062000626c8c8f3af06c90316b5d79c652d21f0e5c0d3d79c650c0192a0d2e064ad3c03a8d6a60dcb032554066b318062063420db0c0090c0112ab0db86dad12831ad3ab8ca0001294a74f6377b576b0d4e3aabc60697012574000655b7b201d300f87359efd992abcb854121d46ae12b2aeee8b430af8243aa2b1ba037402a109302b9cf06dc0192a70dfbe154d576b6d6def4970d836c3c2a61541d6b3dd33854cabcb87caa06400053589d0cc889aa51410c83904f0e41141d0001907d00292ab26fd93efc3304ab4a5661ab32b400b99c5880353ab9601e96d99b32e8435e4d40011f0011b0347acb58cfac4a62124da3d19501aeb58d46a5d4b37c05a9115a303508194472d403c7388c3c1b86065a892c401ab2ea5828ca9da3c64350ba90320137c17e80640d42065ac2224019ba43a34c61e54693400030f868444480d5110c10197032cf86cb0dc79cf5d3e71f538041ea8e7038db05ae89f066380f29229624d91098131c19d922c00f8065c0c8786d3210f93499f2a68fc8a441fef4fe4fe703e8831f910c032e064032e06419de03e0c043e02c807c02c80ac0fc805202c80bc16fd39c0cef016ed8
              else
                if i < 23 then
                  0xb543fd4f65341a96a94d710ee7425806449e57c2b040370e84300d81087ba351cd810b25eb021de2696e47c3dadf2cdaeb59e50a01f11669194d9263ab4b53300c8e3a8c475301bb93700600b7345f4547cacaa66cd3534db2d1e9f459edbc028cc78edfd2f4aa88db356f885223ff71ebf43b73abbece309ac8cc68d666c83ffa99b167545235cf2e155754cc3647fdf3164a1ba8d8ab7ab8c107e0d114d443ba007394ba40923e48d8bc000c9938ebad1b5800032d3535330202cebaa6710003288101e27faf134458b30100e475f3ac9ed5da57726da94ff5c2de74d8cfc50cbb83e7582c814b3b4cc1672b74cc74a173dbbac16a8ed1f67be633aca172ff7b4b3bda46556cb6cf00030c695bd3577bfaefbe4e64114c054001b33947ec4dd6acf02bee7e275b68ad4b9e46ee38b00c5e4d4b6d658ebadb91bb45b47480fa9e5924b5046073badf2ae016f9ef72a576c1f0f3d848ebb0cc07f3919093048241e1b035d64c7d9f6fbd0e07804bbd7667c479eeb5f7a3ad8a06544a3ad93da61f86c4e0d438256ecd957c73d00f8531c2f0036ed601160690c911e7fdfa1029062c04360b821e67a50007e38072112a6e11fb51899cb58d351864002f66043233b75e9329eb1c62b9f12db499f8b6ca5ae032fc177718ad4b6342d7441ec557d794b4ae5ca07af68b01ca6036480e96050367245b2be2d85fe48d0dabbec2ff1391f9c5e61cb907a965ec6329b0024cef11f9f907b723cffa41e3b793a0001b7cea7748e33b7236e71d4387c87b4534f2965e47d9ff825980d56014080d4e4c66c7a85feb67c4d51e3cf6a26af191bec3c7cc66edf0ffcccb8e3f507eaf75afb0c7ac3d476c7ef83e2f0741d6b48d4091c05958cc6dcedd63a371da9c746dbee742a17b924828f49ecb5fa5ad6592d71db49efaa3803967667af3d74cf6513f49d0bd988cb4908247026fe000f60225e75a3d6b4ca6b8216e5240107383e0eb58f026962ca148d8c92704cec2704cdcecb21b1da3a9b1d4d8eb6ff57c363adbfc50458b4ba6360f8f47ae86c7db7c172296f48eadf3d3b67d2213953b1613d2714b8adac8f02556457e36a58cdac76f08df0ec8afd8fa44e8eeebf6d58edfe48c50b003d9c7b3cafa5f62b73db50a8df8fb69fe8abc8f0244e452d2e3b7a8b8edee1a1b1d6dedcabfd100eac60002a4c02cd09c10c522948c4302cd07ce1ec4a91874a463764b3847700e0ba91f3c3f5028567aab6c7680f181e47c2510f2d46fb44a21a7eaa1f11ed69ce337cf0fc2cc009b014273c03c60789e128c34ca6652a1ba2590e52031ac26f84c2a54f8e8d8a7bee59c746fbce7150f6e43c746d07481f150f1d1b42953ee4038eac66e69c4fa9adab19b6dbdb563e87e5e0017712b9d603c6d1ac923c02435802ae48e83f8eadd62d5a9e565f00b3048e0386ceb
                else
                  0xd11d6d195034cf10010003dbc0003dac6cf6bb25a30088906d74a0a06c00a05c0144e0e6c71fd92700f9418000abce0066c4344960bf470ba4ae72062ba71872bda00022034421368001080010855de61dc001710b1e3c80001c76472c400f5ced57c45343045218d07cb65751d1a360521286b6c1abdcb76aec71bbd6563e1822f96deea5b63591f97bbda040cc057e809c04822eff2cfc8202602be33961dfcc42ad6ccc00067b0601090a85ee49230d8bd0fbad98284678078c0f0b97a18ca30e6b03fddb38a8fd0fbac230085dd699aeb8205e00008608621af5b6d0a0fc042b6b22fbaf117c5802faedb66336bd62e201d5b50729b5b6b9b5b8fd3ecfde3ee18f53f7c7f656af8eb58b079247f819e8004f10758e1f68003724a3ac768c43507ea00f6e40a678ee7a9a8fc0d9003cb996d78fa9180428ff39fa0e1e5d7fcb2c36005f97ffedef4cc7e67358e1eaeecc64370200259d682f86a97e628bf3159f000dc6a16c0e54dca7316fa28e10de5b596f62b659219a36dc361f1de3f68f18042a4cf899c68d89607edfacb7b27c5180429adbedf0f9c234206430084daf221e4922b6b66dad987acedae060109b587b33fbb7c91b0f581fca943eaf3db7ae344bb5ed460108008f25a3967b96c7ea532a050acf00f181e27b8bc18acafe2b2bff69b1495d075ac20008534e384e10d45657f9a37346d0a85ee4032b373d376ffbcb1d2f4b5ac93586fa588c4a6a2eb5abe6d9d7de565f00b3180425b733e2b2bf8acaffd59d75956ffae598296678005700ee8cb2838eabf285657feccd4a1f1da5c5387e9b6e90f57b198c3fd0e7dee78da4779c61f8fbdcf8679ca13183f90383d9e095afc96758f9240f8feb8fd7174ad5db6cf5167fcb1be2b559b0094be3c000859f5da9b53ee473ff7e50dfbf1923710f6b73459ff356f8f9dab1804d546014a01ba55a982dc718a880b1ac759a37efc668d9834e01362d1a1b41b3ea226d06ae0fcd03a5c0fa803a4c0f70ee99f3dd3ee8e59b5f3ba18eadd777ce4378de76a5a23e1016daee86c085aea68acf7a5732cc00064dac7965b63580fd6a3566aab9987b5276bad49e65e8fbae0683f8a06cd62bef1ad18c0006514976f99ad1d3a6dcb0fe6adc75f29980059625718c4afcb87ce1c63180d1296800860944a338966b9e07c4617ea9004bc9caa7fec8c7213afb89fe5f9faacb15b788cdb7cddc00fb3133c716f0f83e3bb45bc2144fc0e3000150e4d5bd2a3d19c046f630bf3961c3bb798e1fb7e1b909c756f74b84c00051b8391e82557371465acbbe9a02810281c4b5248dc1893d17f8fdbd3e5578b7e3b84cef6aa203dd8b0e0ad906d199130e7bb103e81408ff53c4f6ba30292678403b0011305406233c2a03159ed646a1f866914eac202a03139e15019dcf0d7f7e52642f52a62d53ac
      else
        if i < 36 then
          if i < 30 then
            if i < 27 then
              if i < 25 then
                0xe9a5bbab67ba8349647e961f430fffde789f87d2b1d5bfe912ecfd8a28065c1c836801c80b444c839b9507375000724e9eedbeedbedbcb87c09f8104df6df7b75437f3c39958810164622040594eaaaad210201c8579d681dbcdec6b0d01688590730a07c00bac032f04dc01ff9c01b58238fc38fc6d285a302c83cc00972b1c5b0cc0a48da368fa182a6d8f67936a05f9f07d14fdec0dae6b7d1a47899d2392ac7e2fe78168861073758246f0c21488986001bc4f46e01805b2201adbdeb6d756ea4a6f93afc1f5fd678c6900e64b541bcd43b8180c2d641dfdbf4a01c9947414d71dc04a04c15d81aca9638aeb0c64699e940395fdacb51829329853bbbeef87e4ed4add4d29649cc1f2b1d3ac96d0000c0e0000c0676597e801f3236d02a60002b0c9eb0fe7ac2160a0dc09105f0553592c238b01157518807ca872b0e0f78e1eaf78e1fd8e21d014448b7940838eb57ac0007e59968042634842af1911202406870bfe82cff4146ec6b5b7f453cffd7a657950135c066d8ca319469fa6519508504601001e0e47ab3d16022b0ee201f6b1210f8da488b40511235e54719e1551e7caba92beb9a79eb50bce9ab8a2f84854fcdbbe56237df2c37d76540b0e04c4442e9a46bc6570d402274761a328d1a4436820003958081d80500b800238143181df2c050ae03733add574b123a8fe56ee8abadb802e1d8f4fb96ab5536c366897eb9b8807ca994916f17f43aaaad0d3ca0e8caa246944597e8cd9e4cf2ae7f96cda06572dc972feedd402ca01602ca01618c6059401c32a167223ac15382d091001043620020a686b401412db46b682c124ee81d474132a0c685a31b68036814bc01adc8ab18c558c2b1b40431a0553c3a32993a966abba3282ab948eb28da80f65c353a884caada0107350264ee8582132bb1c04e83d5ae888d46d387ea653285ab65e108340c126d828d0b3402341fa5d4bc76b6a7f5372d36efc00376061a0a97f2e13cbb029c8e75826ebb8ec761ca742a0ff42d90e74285a8ceb1cad407469d7b78b263cba84485765ea14a8562aadae82a634a07f61fc0a0550a88ed69a8f269dbb11a6bd60af44c92e885243b50901440e06c44448eb0f8a45bdcc04df2f2cd3de7df84c6519572ba73826e8d8271776d49eb697328588907c602341fa3a96bd7a1bb96b4720a3f98e5dcb5a30fc1dfd3d5faeac83caeb5bdf2b4fd13960f42b5a8557cb4211c7155796e5ce3dbb791ff2738fbb4318eaaa6e211c3718f79070d6b7472c44218a463061801218052013414d06379980b678c0533d8ae5d148c7e918e22d850462f4c868ff65128e57a445b5e9f69cb8bdd6d00024ee00024e60c4742b73efe33ac5cb3cd3256013050460367993a26df2608ea600db4a18042428c78846183ab0002127f7bdd46be1804275806010800149c13d
              else
                if i < 26 then
                  0x363050ac586258fd6f4eb733f787d2870fa58efdedbedfb8967cbe1e72d2738c6310d5e3ffdfdf9d3e7a77b97d8edd8b6fca1b07d9793875b56f99c63cadc2718e71ab858b25e61cc5c117c6318d930b6ae02a401244a09c1aa76e93aa6a4f5b2a658a2feae01346c63590c8e03864701c2a66543e7018090180900f800967f81e303ccb007811f00780b1b15bfcc702982b0bf8ac2fe8500d9fc049fc04806b404aab9e8b458f00f80090cf3019747eb3b5d280c04b98ffe6e390ed300bb403000243def42b68fb379c0fda7778635e05e90120afb3389d34298fb231c08072473fbe040591cdd008071b31d79ca31c826775f647afbe3ecd6baf7dd41f5ef82a4fea7f486bd0f9202be52f9042c02b4720d8dac5229ec6dafb188eb5d7be9f4521af43e02ea012089c0210f69405d4025cf5302ee0097316d3052228c0e3d19b6062e97beacf77993c9705c1f0180900f8009015200973d280037218bdcf5219d0719efcaf9843439000f47bad83f58d01809057f00905c60097355807181080c04875aff57964fc1998052440791b8d23e4819415aee4630a6b9fadf8fa13b27dfc7e05221601519d75f58fd1fb18a8340602403e00240548025cf532a026b30ca3048fc18ef0b27054e707d6e600024318c631f786893034a81fee0944a320a834a81fbe016886107372804d9fdfeedffc1eefe6f2d2e7c5adf19b7f77f4fdde9f95de893cbcd3e8a0dab300aaedd17ebb4a5f16b7c66dfe310fdbddea0044580f482fdaa8ffc15632a5fc7ef6e55709e187362f76cfce2014eb00039405ad004682b12dd81544805195322acdc713fe2f4b33373fbed8a3eb2069788c793032a0bd8071f80d540e560bc3038cc16d50d2f042154808552020662cac05a1522c7ac1168c79111215cdda76b987c0ab019a6043414d77a7b9e3a5196b3e34043e4f324fc239858a1f000664e47b443f12db99b4af58da2ec1d6c1d9e064d7f63059f000e39afc3213d8da57bf81b9e6b6f53d6f5b176866aa70fcc8b4f9bd6f52b98b7d3730e94002794ff7ada5200c7a15578f93e1287d6d0bc8036782c9f55bc81c6517fadcf23acb68fd9e5de022d68fab29a34e1d76fd926cae963b68d3b48c613a70ec1a41ff79fa50676d1f47cd9da36a762fe7816887907371818d000724c48eac4a91356acdcb1d1b44cbdb6fdabe50b389e723b7a9fd97c952cab68c00e7985ee563f9755e31d1dad33114667814ffd3f53f27a052e79e5adce32f7ae97e1cfd6d38b7d045cfd8a3e7a0bfdfebbe0a92cf5a1f97c4fb3f5dafd9e476c5734fe3c6d4cc6149cd3d8b9fcd279a4f60d1b483968dcd8ca12f7c836d6ce265eda696da95f6be2b7613f0a07b01815638ea973681aa81cac21db53b9a7703b309cd7655e5c22528205e0197072ec843e92cbe25dacb5bba8958fb47ff
                else
                  0x512442d22df22abdffa0004954357da6adf149ed53fc501004904148227814904208227820a25c164002681886672d808d0337c5fcdadeb717cc5b79c081441eb0e7d6f3aa56732809a061380468d4400e7036e67e4b408d906282e062015b601215b501208d905281da29a2380c071c15af8a06039a0301c4a9b0b018b67aceaa9ba2f7e9f36c1be4ac7ee67e7d7b0ebcf4144bf0adbed9e85bc3fd8feb80c0707ac200c04804d08b609c2808c280bc40304c0307c08b605c17ee022494da58b5222fd60442fd40449015b735fad66d6e06b4f520dd65bd55d788f65f92f9b273684d9d6de710001241fa52c7e8ac8ff4dafa6d737dc3f52d1fa2aa1f66eb787a9a6b44b773d15f61ec79c0711e0719e071a6000ae201836018560188e018d601e408e0718620014601e408e070be0012e201e40166bdae61c3981c5d885d30148d7a4f5ed0709e2440c072280617835ceb0944fbd7c96cc698c5c8ae0583863102206078061b82aa9fc0002b100c2325c5553fcb8d396896110302cc0d5eb4fd64801340c58858d3d345c0c078f00c16e700ba804b9eba0305b4c0305b3c02ea012e7aaa060440dde198e0003cec0305aac0309202a4012e6e0003c8c0305a4c030b202a4012e76d5406051b9a0cde039bcd0001526015e1fe4f598016338b3d391e06602bc3dc72a003580db29d83ca3cb494fc69f0dc002580db28d8d1f7d4fdd33f7af9c751d3e1989c0e771075e78e1e2508fae9d5b07f0000cce667a499f1e5e3c7a69faf74eadd1e5c6beeeeec7a95bfc8c788ed87c61364ba3c76e7ce74f86155064748e61b3b895f1add1f638e3286acbb311c0f300f03fc72ecf3381826564ba139b72f99e4b2bf2395e56917f9c0f78038d81a86c96753c79ff1a70c6957bf90f71e7f0c52d18007e71671d674f88e66e32e1f93c74e1fc83cba6c05879ea756c9c531fc39743fc397400ff0bcdbeeea7c475757ba40a5c1f034fcfa57957e7a394879e03ac138324f8d18caa8c89e3472e87f622f82800b677481ed02653ad187fb58bf4e81ed08604b4532691907c1f18fb79d67128fc8bf88660f4b723d2250cd32e5cf924f69895a3ef5e7a74bcdb6766dc3e7581fd406a7007c004807c004badcedfd0f3000ee4bb0a89ee00cce0007e1b95e2c83c161c065f000533b99c6a44a32789c00430e49b1b5ae71dbf43d2dc1fd85703399d2dd0b9c6a3d7aea5cffd4b00b0e0305999c8f93294e9a8d8a593914c6d61306f380bb80251cb746e7bb7dfddbef5947a96db267eeb4fdf1b25bb78f79fbeb1abdd6f6b51e91f1848f8cc03720b89f0c1271967c662cd3fbcf694ffb7f1daa397fe792dc97fa4bfd3c9f698bf9eeb028862608e1f16e00d21c6790726541473283ccf79f67fb4d7a78f98fdd3a62ff3ce00258dccf3c4e001f80348498c18d0b6
            else
              if i < 28 then
                0x51096c02440011a00a00c180af8d730040c8003ec003dc000e2133bc7223381da2669900d6cfe7747b6acf5afaa3fc35a155d11dc2aa1fea7ddb5a9afd62aa1f8868f4669100036d78984610f104610f147c9a140e20007c6db6fc47034897c602633fbb58f92e8b23f9fd1e0b8505f78142b3de660a0a0d9ef33058c7cee614b6adad7ad7801ae2000a2808bc0514164e030ec9e4753305012f4c471ff877cc47149c0a302cbc026826f059380a302cbc060d806118b4eb98283e7b3ebcbf80c0b169407df022f03ef8593833acfea2b6447cc37160331610b000c77076f5bdd625140926f684ffecd71cf2d64d931409264c502491938444140928abe1609705f989300146f0146f23e0304c030cc030ec97f62543f311eb42d7fcaaeb828467a5fde970303cec36859714c7d2fe44c0c0711307040d3b1b2391d59fcb62f6a9d4391c43afc3b416b2a9982640b0420bd4f533042b3fdaefe8d8fd712d8693d84e0c10addfcd9bdb1dbf4762816084101460417b98161041583257f35fbae8557313aa082b717bf3de901d5012b4fef1e7f9da36cf41bae7d2faf5d7d8fdca74abfa914d00a3020bc1013410d700da019581f4c1cbc06258de99e6dd2db46e8a09fa1e5319c4507e6504fd1025955c04d0236c05820e5e0f018360183e0184e47fecedf33f33d205180e581f45bd69f02cd829780c07169402bf07202c2072b05b8363f5c4a026d80c0b2b338059ba73da2b640b0410bc065d8c59cd86798e27cce153f6b39be36f0779b271aa71982f819bef226233b3c7ce79ebcd93b2764280c7a5f5fc323c317f9b41f9a7ef0c1bacb7d65bd938e1d84a0037066484b023ef095938e1d80c0f00c231131efbb1ddbf5fc2567c0940c0b1bf912d802026c2cb34c101c8102c810348007f01040800c1b00c2300c6b00c074b00e90074701040800e90073b0104083a55f49f8517cdff0861f8a4f34dc293ba2c9db5cc103c83c9e70f68bed88e9f11d936c4722ebcc5f3857d2fb623c8a7f088e223a39b11d13914f1914f2f50001900c50713a6303e10233d95c9db4d9ef5b17ee9da013b376a583c077a1c51168ed4d6b4a800032a2f7a0356064af5776a9d11e1dc0000c8000c80a3c38aad2b41bfd8c330004200052018a0e203bd0e203bd0e2001021daaf41fa8e887e821443ac2004d09b4000c8062838aad7045431d1b0f096dfcc7f9f04e1b1554ffde1cd347011b603367eb665d32e514dc5577988f164f9337c3475e50d1d45577b4bb71dd5a968f4663c41f1b453e12e2e0885aab6f0097c4352f40fc00a3c38a5f4508c73063428d0d3438d10342a679ae80077a1a51b7d198f584000090abba80004806283080a3c3085627f08c048edf2c7dc2d6d96cfda740a05ce820e5528f40788fc9af5f55df9364d5ea66026811b1e02ccfe7222
              else
                if i < 29 then
                  0xa3cb5a26233803718e95a700a81bb43080c0f359ea0fd4d4743dd2820005d79898f91c2340009c39996fcc029696972f0035605b785eb7cb05996140005a98030c04403660a4036c1853b6b68497f9bbd6d0e0fc44141420ea681c15882d40e08c4416d2781db258b5202cc0e5c3080e541480a28509c072c0a5e0002adc10ac052e4c43b814bbfaec02e10bf05277527ea4f016a0ed49e2030c04511a610501cb029780014806d03080a2450ace00028fc018602201b305201b60c250021667ae8ac69c02cc3b780880e5c309c0003ff80003fd8030c04403660a4036c18423e403ab8102c4bcc0fcb1100120360001edc018602206e605201b305206ed0c201b60c201d81420007c1b65f1118aa7f4801d81428c01c0a1220705e2020a0a10a0a1070362022465d203a0137d652a3fe30befd6b2592004c372204c17235089e935145d6a003e75943fed7a3701a03019bc8d57b733c46c72e2b6d7c3700ced008002855ad0340e0440984064ae1840984184057e284058428560e7f5ca6d5f3859cca45b9f0c1d81a17d650f5b91dcdc8e5c67ec8fc8d938dad9fecb328dad9f14b14795680a2850a661f85ecce45c2d5a999db1af554dd54d82cb2701d50c202c2142b585ae50b1eaa2e1ed5bda7a066333d6daeba5bdb7bae0dec0a409bc284137098a62951ff07a284262d8968f5eb6ebfcd76fc4505627f4c12c40e11c44406e70c207be14213ab142eb46bdbf5cb1e0d358705e25ad6e0d2c911e8a69001001421da3ce99ab8611e8a1588a2c9cbb072ec1cbb071f70bab6bce0c1fa5c796e80d4bd0601bfc14bc39188d05c62b9b2d5c72ee4f4349d1421140a40dce1840f7c2843b5023b50bc76d0ed44cb8bb8ed1eabb8aaff797513195f17c20ea6ede0032c8c4061808a35b507687501afed4b0a82c59ec1eadf000614f105f9fa21bc185e08f5a56da097e0a40dfe0a5eefb6749ed9e698c532664d396cf34f8a92d9c2e6e23afaedd76d40fda0be0baab725a05a838fb85ab6d5962a1ea5874a1752e4bdce7f285e91657726b2b26a8d55b56a45babbf65acb5372b7b672c4b1c2c75ef3a2030c04403660a40f040a4036c1840f0e18496c42cc105484cf71017da42b8611e8a10be50b15b549ba352d43da3db5e2c9aa208dc7f3fa5f9ed9f4cd9e4b8d75e364f5b56f3badab6b5d2b6d6bc6ab5eb5f51018602201b3052078205201b60c207870c2cadbe5f111087388184620c8a873d122b0770051076689179c42c9c026818ae019462d3e54743711ee7a8f2bb19b6fee387dcd981cb849395c249bcadf953304bf022f00e98496271229e74c203a61240518225e5709206f602204de11272b8491e889580e5c2080e540480a28409c06024026821a0c6d8004304beefd61a0018c8cf582fb2d6130046c05ed20004dab6796b455bd5c3
                else
                  0xca04532e6b60d4303c6b16e932c5cd756fb5a8927e066ca04532c3069ca0b3405a5835d7d71862b1e038c5c010c1c4bae29c2471e27c5c73e6602cc0006a31ab3cf19e5aa5f6cb68c04a03f604501d4765a040ed6d1b68c312c580860e3f6a7272c1dbe8d95a9368f06607324380003078079a05538ee6060783277b34b404d04ccbf3c206218da771ae22887ff6acedd1b58cf2e3c3792f9e9684e3cc02077c05478e0337c058f54eaadb991f96f111d0571c06ad0a2a60f195f1452c62d2649b063f5c56dfcf57e63e791f8db81f2f8f03e803fc1e4839ed797f807f83ca799c07f83c81c3cbbcf74acbcf01fe0f25e323fc96cc1407f83ca3dc8a71f730818162fc77914e03fc284000440603896c4bf80c4707138c8ca9b8362d62039d87716b01620716264f73e5de25acb7a2b847d06e00180e48e75e5cff0d7955c0c1725b3cc1bc0d035700b87a9db11fb1f7dce032ce80d0739819fe786b3fa14ca044000441a3b53d6b8167d1395a7578ad5e7d32fb847f46bc5957a34063f9cfbf3e1cb0d1fda5018b6730073cef4ced86e316d4df801b302479e31c00bf18ebc7fb4f182f9f43f3480be19818ae018fe01ade08cafb1452859c362aa9feb2a9fe5c5e89a5b89b344e391f3d78101b00281b0043bacb0ae6010029c01fc022466004b803f80444004549ad348001ec4200228c5219a8031dd7448c280eb68a37af6a5f1f3301abd2059dfd5c63d2768da9a01fc0228c43e845c93c72fd448008a398180e04a1605e061581fcede5f8c74f18d74f1c7409e382966f818160a7238f0206e0018260182e000112b80e004a0603825880089668b9075e0794404b405c81bac3c80c1f00c2b01f1c5c80e503cb5cc102b004b385c83af43cb400f8e2e407281e4060582aa9fe20175bb28380d7e03819038290014e03869038a9580c2300c9300dcf00c04817adc7017ac0481c3481c54ad990cd757062928cc486e00e841044a0492cb3bb03aebc56dcd74e5ec83eeb570628c403ae60e030780e0e56004ec2fe18c76dd32ffe80740f58258a66e2064e21a4e71032710d27094189e37882fe46dfdf43edf1cdab4c746c21a10aa01201b40d23d1520289152b05bcbd406a5a57e5b7f5f1de56ee1810a71dc1edf1ebef796af80e5b78c76f48e36f8f38db3cf332ed92ed38ee1dafb6e58a5be778854cc06d03480a2454ada7103203950d277301340cbf1c4189c4549cc51863d691a80053072251c8c84859aed10eb5807fe01924f5e3d47f086e83179c1d01cb031782da8ea04bf062f33a9752c205822a5e0395062028a152773070a2b019a086831a1a68a9ba8002900e98611e8a158000e8f0061808806cc14806d83091192c964a4074213c1840fa6285e005ecc0e43b7274072c0a5e07ac7ac70001c4e00c301100d982900db06167b5f5c0
          else
            if i < 33 then
              if i < 31 then
                0xf683e040fb4a108c25c7680012db00eb1871ce8f9f29b9cfd09c2b5e8200009518002780df24b80b34658e532025163206e38618386d92ea4bef23839add5685bd6eea6b5b86dc0101d934c0033c6b723e8dc1e507da6484b253c6a45b3ba7a140007e39d1c7903156c2922213d1d440f340b23a44c581e68160b8f94eb336403d1ccd768c7e471f99e659e90f9c03ec31ad12a0018c8f26e066831dc118e08001dc60001dbe77980e7c046b0162bb38846b00e403b56641bc9e9f7b417009a08881aefe7400468126cd22034eb3201c5e3209e38000e230008700ef92f1cc80709936a7f1fb7f7a7e092a7fd74ffaedf99fbcbde5f057eb864b6f2d9f7d7d2ca11f40b812f192d798805c0005c9838c61a861af3e53301a7fd7f468004b11007f01492a9d6d9d7b17c0c311ecad0a7a290db6b6b301c43653400057581d20745ef83d20c397c441b2c768cb35338814b500060290000fd8290602947c112fe3bc42eb73640292c03018dca4f503f8005327bd8a72366a1f1a25abda833a36b4f80749eb06dec7a62d0833d0600fb6270f121d0600f8e0dbdd4b64854397319bd0b42b4fa79669dc030078705107fc0167cc002f38bc5ee493a195b22512d6592a6cb275c594e9400658d96cd5a2aee0aeed1f46c91e03067c5e2d6512968009e0cb2519c4b36b732160a416064840035589251e41c86889c0682c068319414a650860f498a28fd9414800149933a7f8f360be0b0193c65052ab6bae320f819b67b6f084334c3e0e760302c99bd6207c2823112274a344350c08499448180e56207d1324e5c5fe033cc0c1e6138fa7753723b543b6a3896b8da23b69dda23af211462ceb076d471451fcf28ed12e398abbb30c1d33854cd6be4bea53214cf73d4a5b5ae816f3de997d2650a99ee7a9aa681383bc623754c539f80c0b3dff5881f12ff11210c11621c8a5795796722f0313c6c3bc2543e2b7a204112c284dc4e1a3a00948ddb901fb0520896152042a7fcb6d4a5f928bc383f22806098060f80613807900d89ae61c11889e3d2278d00c072291eb380cdd65f10c80517800598c807938e0309c0328c0301fbc108e01fac03be03cfc7085700fbe01e681eae3bc00399100a81ea42b39ea03c1e9df43f2c02a0cf30220002207a902c80e8f4132d5ee6cd900aab1c073203e180005a580fa209758075809738ed03e8825b639d454cb5271591fd6431cd71082a6594fb532ebcacd6c5728232338e07320399800055d80758092d8ef000155609407ec08a020732038580005498075809198e6619e804400044d51daa3e47e70581105811306d49e39aeb58512a0021c0c9c327190c63108338894837c80cf603820091803f604403f604418044b24e85480fc7af41ac69e3170751ff0a704e62520b3405d38e0b35040ef80b831c36b17c6d1f4
              else
                if i < 32 then
                  0x3959ad0a358f45bde4167329168d6d89e3a912f53de67ea58b995047bd48ab013679ce90e7ed9fa9008d72d195ffdeac6c9db13ad93b3e5fa3899b457ff4b3c8d7dab1a72ac06b62ce62015780050865bb47d16b73ee3d586a17dbbc07b2b64f0a306e414bf9aebf91e2d16866d490c5f9946b0f8a317c2e66d13bf9f746f8cda216d1f46bef5e27c7dbac4381712235ce301a403302362d6d7c96d493f46da8583da829a0c6eb6b6a1ac02205b5f553669e8a0fa9e8a40781122810f2bd6d5c0e6814b82617f1b7c87b577d1f06d2b7ab02f1b539958a2fe7a82cd1944c0c343ec2a6719cdf570c70ec7a4ae53dc216a8f0f819869b62da1f5b500112ecb15bd8ebb7d75c7b9e05bac8f053805d45c0b145f23d2de8f7529b23e3fc0209da35800578282249dea2b0e06c4aebce348ce3480f209fc0e1471dbe38eded1879b9af5ae2f8f4440d41308c89434817fa1111201c226f36c82f7438d618a7abc0f5c2302618770203219814d5432d43581019d404d7406b0009a838235c4ad97ea31ea138e0235354701c8a380e6a80e0f865d4222cf0f440009a17583e000a28b22240290a830ece5002ae0a46370cb5665a121b224004304c8304c8657b1b8cedffd97c038710f595ac9cdb1f5b3c3e04cd50c50e5ce545a5f1e070e270eb62b633f6df33c01bb04c73070d91634586f6a7aded6c87cbfd8b9d9ee7b1757aeefc0fb783f64d5ea066001c410b943d9e8f68feb94cc723aeb5c2c1ef01c3119ae39ac3fcd616f03871038710387126bf9c70e6f5f3f71e785a5984526ad088a38804c99ba069e1ecdf9236b4b397f45203e88b0337d18fa2eb6a02684072aee7b27c4f15af0df6d979947202682bd5acf013421f222428938b94aef2eee078f21d520218124181248dfd5a6b3687c89efbf86a0f821aff561f255b250926cf99463f270c2bd550cc2c2487ef47a8cc0479ae3ee32b1479570cf5b72d0c78161523016151f016151b0367228ea6c22ff2bb38cf5a73c08d67aa00cd1301c7cd75a0d50003b82603818cf5406049060490cd3b55f9b8f762a711fdd63a3645880acbac86985c2a99f1481ad232f537b55e11b4033981a3fb6cbd436c630cc0a9c10a793b94cdd90f3580b48b667d70c79b9cea665f5e7f0ca32f99e26ce6d67ac5229e8a14651f9225194367a405849058490adbd03e135fc67a47f8876da3adbd3da84df0b3dc1812561eb84b1a7a01d0b3ad64e3600042019304c1da0326078eff1a73dc4fa998fccdabec03261581301d72fc0188e8b3fc75828fb462c81c1c1081c10a4745fb0b8c6ceb00021000210002159beb8a87d759462d77b3587f9afd695a795a70fed9af35c75fd8447e7be72f2e8dad1d4239e31c8785369006059d8001f8c809bf9528e5d1ed375bdaefd6c51ac7a10a05c0ecbec8443a601f2ac1
                else
                  0x127b127ad5fcd7e0d8000a9b0001481235e27e6007b80f1a4f85cdc66f2f0fb5000298c000297c6ccb47eb4701f46b0f300c9b867d8f3cc246059ccc9b841c057c564c5ee7a902352388e9a82c984e451b14f334fdca75f2edb14f298ca653298e6b8c503e508518c92bb6f8360fadc56f3d82c476f7d1fa6364fd94e002e20008ceedfb0b95d636d0c9fa4ba3eb199a9b1ada193f3d4cfb85fcec002f9dfdf731c4da3cda385ca437dc17054183f96c1c3864f840ecf07476f6180b3328abc21cf524cc61c3476cf6c56cf6b19c6c1ec00031d9dd93c86afa14691c6d9e4c478e3ea1fa5930ed21fa4347a7d2898bf9eaf05836d541e45592da879e079eac3ee1f7d0a992001c3ab407d0e6d41f00f3d703805366038756c07322ced89376f0c67bc00e18adfb6002e033410dd413180aa307970e8dbada8446b1503822714af9f70e9ee6f1c238c0f2f44a458f1954f228d8989e3bf8146e3e7b9bf634ea9177d5a5ffb9afe28dd5a99146ead42a6451b50a3756abcb87c9ca3e6b70f7034e31d11da8000c1e231754f25bce0d756e0b16d6d7c1b2242eb3b5707c00038f93e8cfe71c66b09ea2ae3de4bf1ebdd791f814000a40032517006199447b4746ebd1b48800a229c1697bc78e1f220f21f0029e06199784a3d9e3d8955c2a002e26d1b68f6e6da3fc6e70df802a8094625c603038152a2a704351f7ba576e7a8332b2593eb7adac7911201d60d750f727aa27ff7553830cc8105b000eb26ad55b632c6d9e258897c01728216665db7d5b7d01f2099362831ae70c30ccb3399f072360c3e802a72e2ed1b687e808c35244042cccaad05d550d6f6819b73863e445a7e0e08c4e0e21c0b88df6a30791a4073662e40439019cc2129f9ea7b1ad203a3632a2ca1759be61c746ec0d40e1612f7fa122b142a7009a0052410d8ceb3f99870b3c35023600cd00a50b90eb6f19410d005342e00dada840512018dd78478fa1f7c1551a01c014901c01492006024db4b8cea00524213a6a14680500029028432d8205a40a1440ff0a4a28880b1030490ef4b4711ee233db93c4eaa7336b4272ad5ee0d5ccd1698d6d997e269ac78b3c7dd13a56859770c7513132b7335065f3b4b5c382b04b619ef55b7d2b05779e7dc4b2fa4c13b457802a724257c580148004d4fe3b7cd07b011acf89b73b3d6000305c73f7f6380eb6e2714d515b79000c42af5680d646c6b88b78435d748ed5ae9c0451840e08c40a009a144f24227f46b9a66ac6d1d92e6a09c0e6b9e7b96b96a578f7b3b5d5c1f7607cd6de80017e640fa3d2ff5f94fd7c1ddaa534e0d65d938f58ab1a7311f9ff229cb87d35ef35b7a2570cea00eb83ed9f8b5f8c3cfa956c1c2b051f46c9c15c0005a79114f5b0fb4ac67bd6623e61b263cb8159adc16018c03cb239d6d53cef6be8b82dadb544f
            else
              if i < 34 then
                0x7aa73364b80654208010494cc25c1004120635c104961e200212004121f6de185514dce421b3bdaeebc04fee29fc407c0c2340e68126cd26adf05b6bae9a75806542080104869ee9ec6ef6bb9621d119a6ed7948ef074c1a4be8218039f932cca0ab2e6b0c7b4dcba019508200412a95b9a971f86dcb34eedcaaee5331ae68db5a3fc6c03a18dda52e61e7d0f38d4de9b872c5e0ce0038540c00ca841002090c8047e3b8e34424e1deb002097983cf4143d1577568c73b6003b33336330e49a27cc91866fd99cf238c76bab7e7a103d48b2d3ee0e7ae2d04f319fc95b13f79ce03ce33f80b2c1a44b835b96cb8c551b131a094735c2323adbfd6d00ca841002094751550693900b7901ff4da8186724ee22de2b23f88d481360d647f0c68243ebdbc3279436cc75e3d5e8de82d2c61a05bf8efe81191f8c955de89dd13844c6471de3c0d36104c6824c505628ca15982ac7e0ab1f95300d361051628cfacee7a8afe8513140635a46a1c894723212167254e5ee492328d65966007f9c5ec845ca11045c831217b359196921503348800f4abe93d5b5d70515cf506b6cf52f75c6a3d7ae0774259dd701c09ff1c10020136b9c7d63cad0f58d961b1aeae25988f12c7962de6fc5a386d0b1eafdd7098cef1c94415be3e76ac032a0c4007e4299f453d8dc2992635cfb1c2032a0a4007c4bf38cff53518d760195042003d218ed7957967235824b069001e10d3348aa87c05543f2911b875b7a76404d0237503347daf695fa5f10016f99e96fb3d2818c7af7eb9fbc81c09c977e5aeb4e38fb281c09c95728e3f06081001c94914bfa4f72fd4232821b6d58b6b5b505341cdb041b3ee781964cbe78f4d43040ab2054c725da7b4844069c7798a3243e72824d66166881a3668732dad3ab9bfa8e1a5d3cebed6b640ecce8ab5dab3c6be6c657e7d1ede32bf111e75b2d94dadab7b4af2d6c470579156b298b6d420980484a0043c5db10f0474d5da23f61526478d5da109bfe066007243e686a081b8002f85c47a9139efba941a3e3fc02406c0504c3733eb86065eb6adcb735e6aa9fe0338d13bd4561c0d882da3416d1a4078074890807489080a9ce4953ebe7f0602cf8bb2fa084d0911a0ee6486ebb885f8e50906001052d9fb4e39fa76cfdcf9d66e0711bbcdaf602370c38a0e0630c108631408a8375873d9ec809a3deccfba5f42f07600104900ae16960f039628e55e5dc251cdadaa4009baac07eca07006042aa1f11c100392cbac10039440ff0c0910071c1c921de2e38fde63ac071550f88c72c9a061b353f5b54880080017fe74a418750002face2a7be1f001714fd4d42054c5c500186642c0681c00001736000172e5bc17459080b2ceb6be9e9f06c1b6ae0c3324b5ada879c6b6b6aef396920c3acfcd8781f5b383fa014b8a5ad03ee6026f80
              else
                if i < 35 then
                  0x64718acc232c5f0232c6b23cf3d0c0397c0af5b5b5ed655ff7db88f12b7249b7a33dc5ec56fc5b3ec5574f9e4c60767cfff1a467a82e4dd6138f3167e76bbcad955c01478706b68faeac0008873ad91d1584aff865d43f0d8abec7f27c37730af2cfdf98e3d37e1d5f79c7ef30e23f80993ece3ee21ebf92feafa368e198a896797a72cf8f53f563573c938d5d15b4b71fa65d47a3d5f3ce3ebced9b33000128a272259f0201c0d1feff9d9c3c7e6de53f87cfc1fe7b1e69cb957ded7c1e3ff9f7e86ddbf7dac0144b3c03c60d9e80fe99eb9aa73f11cbae3fbb371d6df154bbf6a730d3ce0cb7b10c430fc00b145b0216be8ac4c23206a24430bcf38f58ae3e0dff9fddb59d9d2be2c2db9e002058a03039c58f47ce02c57ac02c579c0515cf3699c0f64c14cf6beb6a07742d8b9e79187d7590e01fdd9b05a500f1799db2de5b77c876cea98058c577f56c562c781fdd5b239fc7bb4eca7a13d405fd98f9c9f20d8626f00d8601550925a6052895f1ab3c0479388040004a3e1e8c763f3fb67c3a638f30c10a327b678e6f9e8041c04b38fb42a7cdfbe95ffe21e8dd7974c3efc750e2daaa84906cfcf8770ce32c0003760d47402c547c04f56ac4e519bf71d8406be671911ef957632309c754e9e184fe727b3f8fde702000400248140f3cb2c67ebdd3d3c34824d23ce000126cafad5f1ef833d18ec63b40a67fd6544eda8851169773ee9e16fb40a4445be4233d147024c84945d10c52207f80255fd1ab8ba6180475ef30e31744922bef11ae31cd9e940003f78002b82512af3eb280004b3d0b9552f2c03637019ac6bb07dcf4060240beb0548af07984b78d4000243dadade8f541e01d227c9e1b790f301ec1cf4003d9dec85f244e3d9cb12e57d2fd814000241b382eb3d0b7b6dad26a1502e2ae3dd073733013623fa3f743f800533a99e4798791b354c7ef12bd7cfda4fa1543fb3d11bf0c420f917e8f4661d0005e36b0eb20fe0d0007e00ea3f637e9dc7d3b8661a833a4208065c0ff33132fed9e91eb237aea7d13dcafccb0498082554129a20f866d8417802cf98005e747d1ac324e961a67a3e8d61b254d964eb8b29d28013b133de89e83ab455de61dcbc63e51eb0c19f47d1ac344a5a0029825128ce259b15adccf51bcfaeb60fd1c0cb9c659fa381a7cf0d02652d05ccb32282ebd96b824c81d1e4d1b9c6baf699cd7c28c589010433191b6d21091e5a8b3fc6bb691fcf6f08ff1b9a37356f091e6ade1aebb69f6b9bac00178046fb5c13c9479f58ac51e8d612c4ede27a8f3d019508200412a8ea39a4f677942bcee0d57e7da3b4ab0000e8e4a45b9feeeed6ce7a23c4ad01b50df83f080016862cac59cb5ad46cb2e9ffcb4cb8347872992aa82401b3840488c5a3314004124812bbd666066821be50009e029be679ecc63c799fe
                else
                  0xae2f467acb6b6c796da147e163e99507565029608c5198adc8f2db24fa36a6a67e7024f956003460601106011058110507600581127a2d7eb6e6bf5a9c7389678c0058113a21c66f35cd100fac1804407a48c42b6fb23e8b1f2e923092eb63db1f5d45ed66e0d82c08abfaa1e4ec768fb5f5d5188cf5239180646b02c08a106d369f5cc914ec0047ced8f9db1a606763b147582082b805c27810040044840045180b16db04d4dabc066e41ca260fb502379873f18d638db2ceca013402b06cb30f6b1ebb3d5f5d3eff7bb08287ac2b00b6bea8e22873eb8cf5a5950e759214eab73a6232ad5c183fbf5f8d3f8d55db61ddb75759d67591ced619fa218b3c007527072c57118afbd6f332fe2b1b67c5700166960ab55059bd764050458dd5ad68435000726c66e07cc79fae7adb686b61e072a8db6eb03c0e556842eb45a3d419f9bd3a4e0581c87d0ad83ef19b99bb1879f19baf46fcde6ed746fbad73371e6a1f9f4dc45b23361bdea03237e0d467c0cd3b61ec9ea03b62b0000dc000cc46d7ed63ce0cc6ad0315eedafcf808a024583952baebf3c148957abfc66fd1ac7ade6d7e866df89db49dbac4faf5db0d8d8dd26d96f6c302fe676d789f58b7b6b9667ac1fcfc36d7ed6ae1a8b03957beff96d9c1836fcf37f4b2cb8ac183160721607242f941585693b43ddb53b99b4b595a80fa0396768f2fc5d8edb27f55e70ed77ac9a8b0390b03900fa0390f469914001c87537ae2bb784c13221b6a166d488001f4072b2f23ea5b4bc581c8581c807d01c876f68a1f1da32f998408d033410df031a07fa0e4e00e40f2e7840fdc8c46d75b033755a0cc75d8bfa8cc52236b07f78eee2cd5a8c819299ea172ed066c5086b604cd02267a85a19c06ba85a07db81f4801340300e500db81662bc480db80e62b0559d6575000db80e4da901a82bb6c3913a1bd5d684075a7efbe0a759d652599f108670110500db8262953ae1dd7eeb80439d002b8257811305581130538036e0388e08b16b842a7330a806dc13067ec2330a1c280db896059a95e8101b708c0c6285f218a294e7075f009a0604406144046851a866a41a6037ccd024d13e0000e160bd9015be6bc1bcc45800037b82b10058d9a7000090e6030b92c7324ee5f4fb277076b64f68331c7905f02b34036180d96092782ffe03739a73399e7595a39f7ddbb59d798e18f41e8d230011f3a1e7efb0495fefcbd0c7a1d41c132cbe36e1b27bcf3b6592dee7f8e3fb3d3e04e209c03bb16cb0581f5e4f8f3f879fe7d8822ff3d091c58581f1e0581f1657f3f38e6c39e09eb2c56e1cf0d9e13eff430b27a1e0fada87b8c3d0d93a85a8e172f6506348066e11f904c08880dcf77b07cf592d184440be792806373bfb8e8514f7a7be3cf53e33e7ad9038e03a8c17a60fc1eb719fbaf3b65bf9cf64dc5b6
        else
          if i < 42 then
            if i < 39 then
              if i < 37 then
                0xec7e08860b987087ceb06e780906e900934173e103a797619d8c993f42e0dd50123017c051034905119c2fb46241d46ba670c5819163b60c1f396dd3b0e1668c71d703350289e0013e0503e00da6f38b69e79e0225f6b7c403e755a07a468460baad2fc6df1300c88637b5bd9a440072d116f6a36195814405e0144608208e00508600507e055d1fea46ffa2c535cfb3c6003b3f21f87f18ff3d3e6bb803eb31809318090b0510b051389790b6b999182dadbb005a8db51bee36fb040a48d48ce88538666ed0cc003b1ad6d716801a36c500e7b33a2cff97c4bdb2d790e90cdc4c0832ec2880be02880a48d88ded799647c56000bf3893f2117ebe70002f8e201e801e07fa19357580af00617000179b0001797129ec1a6455b1ce26df8c787b6c9e7fbeeb08ff80d76497b3d9e4b85f1806d70b22f75904230284700102302a51b470d532b189fe2b8e2bc574580579b15ebd76201f2a3573ade0f6aef39dad9400071583a375b47b2e1d784701486cf2e2f5e5000b6b95e27e000c9875f1aaef63f380bc4248d1e6a9fae7131789cd7dd3a1a8f0490f0493713c878ac63d455bc56d1f3c1ca029238215b78afdf0f9c01e8eae87ce2e5abae08fcf207ff8af158f16e5c2ec563f2dd72c325b96e63f478cafe18d927ca5618af15a26172ac000443f3db6488d516b32715b245ea702c7876382052a198e529c11836a070adb0c54153ac3b7bd30ee1546b382085b8050139000851805c4d800815811060053609218287cd08258f6c695a62b80aba1d50b74576d5d3705c700281ceb07ccf993f6bed7dee16471f0373795bd5e07ab9d60a871aa76843d62f55ed4b5f6b2f42b9ec7c5d29a7d736e72779fd1db9fd0d43e01f409219fa04c71b83e38647bb0316abf5d5ceb05981fe84903cb9c919004dd7ce42f1f8b4071b29abac0029833df99383007e07e8f00f8000c8300882b6d9380563fa3c03e800bac1f773d8366d5c5db47cf700011050a3f43ed421a787ceb07d36ceeb453e7de8f3faf3fadce70ebb06bed41c33dfb5878079fd600057d83f5d265f586b69fa0eec07f3adffed9b36800002abc0002aac2cf022f824e259d7eafffd00ffb5e27e88eb1e09288eb190d59a80e1c10806b80a4f04bf95f3d601ae028fc07c653cf00d70146600d70145e08700de09dc276782070e0a4070e0c42508319eb00d70140e222782d185f8fb6f0fc02035c03ed80b0035c03e78001b80f8c6d9eb0f5c7706c33260580cf00f810a302453304f0b89702c082380035c03b9888160f138491384903cb1e103cb1e90d7e7c33e04b00956d75c382312ad44441faf81a4075367ae7570767e1b71b25b8cde75946eb981db204405ee1242b8e8440524864675801531b5b6a5374b959699d63909c70023e449d88ca9c6513aa75bccc0ff4248c000442e098
              else
                if i < 38 then
                  0x75ec3017b8691855bae75c0c2108d7e6f90dff807ad61e45bf87158f87b55730fe304d3cf3741edebf058c10a9e32323977b5048d0d2c742eb43482fe0348dce5ac9fc48f26e896cb071ca2c1a51cb8af8b1cbcf17b98c108583485834a66d6ffde91c7dccfd691fbb3bfbb3be59de89d715f7677b79c572d0dfdb5c0f078faf15cc07bbfe8d333cac7c8a856f22e75b732db4e597f299ad2c1af5861060fd65f58a43a9b9800092c47a40ee9d6d91f5e61259c03cf1d6fcf59fea387167323e6e2f76be53806918566f1d0c743d10a1962002e000421f5b6dff9b89bb7cf23f990eab82800108062de87160d410c1fa1974eef4c8d69b06c1864dc67b401cb3bc2a76acdc0348c68800b80690a49889189c3489c348282b005d5daba55b7003c1a51c4c59803a85c017e19c03480bc43480bdc348c1910024855a43be7075e645800e47e7000210e02e793e7c31800a551cfcf9da8025e406a0d100240d10025009161a58ad0b8ae0026700d207ee23230c7f1213bf887e0ee56d8861f8000094ebacd2b64f158240167e2ca0d9e6263d90260f89c1389c1b90b6ceb6cf1cc4c4f2275c604c3b215e918aca9d2bacb654d8beeb677c424ebe73acaec00541bac0841bee084a2cb7d1b070009201a4604900d23773deb0f6497d69f4d15324912e7d21b38955c2a700d232462549005078811ce208a16d270c33060a544d18a730ea091a1a46150dcf05fe0691a59df56d5b8ecb87c9aab58eaaf3801d7100f400f03fd0c9a840f400f0934326a10026c99670a642bc5610304c3b30c5e0e0001b6c17c2a8211386947be105000090032600e931e3640006a32061abfcd9db2a0ad5e5c3ddab0c35003ac9a361af800d71618782d1ab57001ae4443d4022c5801ee2a82101530690245869222927aca1b75a106901330665040bc4348c131f4da0bc1c2f88578ed086a4e1a409201a46e4d04ae56a08ad800358003b99db6e1c1c0b88889148008b8306ceb4fb46cb6cbeaa8755d437e0013d07311d576288e8a42a821138691386963a83c1a43c1a5da373d37018ae9396a0fb5143f2f84228702e222237fdc3c3feb62870565158a3db6ea996b0e06ca2f5362d263db6d93480f367602f70c23024c8196173e563e6fabebe01343ef6a01b5c064a0de903230eb6d2112397845f1f63f6099d6268e266f0475533755a07a450460caf3c97bf1383498114af3b5a05245246f38dc0c878876b5be8e05f018466a37d181e91511bcde338b5b3e5f7b5fdce7ec596e7f034981106cc819280be03080a48ac8ced4000c8000c88c3088c3088c30858308549f3c2c18534c353044503589a201a87cc6064c60642c1842c1842c184cfb69a05b58508d568c8c5f9811a3134d50c9188ff8d6260202c488810162bcd130b16a30100e475f3ac1f6a1f07daa90b1d2e
                else
                  0xcd756c8b99e1d996625b77a9ae6d9fa4f5880da80d6e464b6c7c4de24a9a14363b21c0001a2c1502fdcf02ac6780ad0067b3bb732251403359e0e2a8880e033ded648d84cf1a9bd101899be00030f84405eb9eb075ef552d8f66c5b688f33aafc91bb433e4c4347d412f5262b0eaedb0ca32f52a8eb60adbd89aca661a7aed5ebeb108181ec86701ec86f030009f8910a6610b40fb10d6c1061ceba99122c874478114448a44c276ab984f45e5680034a2d811fe085161634f6a9fd020d1f7fad5db1ff1ff14571d5b7abb576fbf1a759e2b300d280e555d803e58aaf86ceb155f800148f638a45ea37e29e95366d6933aba80688071b0df16d162ccc34788d8aaea80ec028022f1e578b6da45eacc93aa5076d4cca1402cc7ddcff78f791f67c5070002b7ce492649a14d658ce2f52bc42804d4b6b09eb7a9ea2a683b59d804b0b5fb6bdeac1389b9ee87f5b024822fb26010b5b8aec662ea645e7537729deae4b2592cda25008039e45798a471ef3dd8f9ef5964b2669c5565037a359c3c9b9cd26b69be328d944a2dcf3695bd6ab857485f990c2f5517b6eade8b57a716395509af6d6f45f72a8ca33547a37adbade8dad677d4e69556dd4cdf8d43f69be8a9f33ad7ff71c2fc639b4794c139b66a6d2d44e19f5a5f5f5f7e0c03443180344318891669018dc4516bea11fe14b4217d7d50d4f5334b75a5ed8ff8c52210b7a654f6de89ef8037a118a0623a8101612b665ae040b804078040995aeb29b489e2cf96b810160b16a2fec040781ada2cd9ad1ae7be04039341c08073df6ff631d750202c8eba8108637aa42bb6b3b8b3ed74f5bd486f47f5e23a8100e27a04098040389e97d80e8ef588101e5163116f62cd2d66cd984e31d4082b1bd42bba94db3affa5b63394d4de72aba762d7fda6deffc533f10fe36d460cf755013e803118dc030f8dc1e46030184c0cdf1920e951a23380711902f04388328038832903880bc0388c111d4132700e207ef1423024687104540e91b3e673e1ec1c22cf0287678d993022a07c80ee84b061c0349071565b19e0202977a309afddac8178071565bed3ee5bcadbacb7d9f00fa07106528710a40bc038ab2d804c3b9eadabcdfcbb2ea163db9c4eb2df72d874dbf1e76db8f9dad9400044e01c4650ed344005c03881fbc548c7c17838339e050ecf4b7b148314532e2fc2cd318b62cdf57ee39f3d647f3d5ba28aa87e5f1e578570009004cdde53e2796e7ac8fc7ced6ccc04d023410d053741c6aae24a423a24c466a08c8f1b14ab6c3ac948c3b899cbf2e143b5747d6dfbe2fe78e43bc86a6c56360ed1b47cf05000110002cf62154990a8930f8d99a7f3e5d405e21a468c543a3711d1b306a000b0992d1e68d8602c0e4d1b17e511c080027ee4b479a3649d5a19fc0842b6d321562b552b8a261ee6e038
            else
              if i < 40 then
                0xe20648a533f04000c833c81715c501f103219683666e638e0013c101e34d5ac564e272304840320030c87700feb4207884eb2e728407ebe4e69d07141b9c2ba23b9528907c33000320bd5032b7e3f6a2734dabdf15758fb7f36b5b286e8357688e56b57dcf6dfc99ab7d17930e23032ee4df27c980f881947bcd06d5f6d5ed5e4606409080641c476d3175b46d400333be5ba580232bfcad2b8c7b1af37cb74847a1f07c09008580d29007c4049beacbe158f3f260ea813020b830e836cea594e5ee42bf4674cb8fa5fa7cf67535bbf341fbf34980a342f1dfebf2e7cd7ca5f21c55e42bf2c4424172816728076c5b1d8ef0211802981d621103bd6e238ac3b798e5fc5b8d51122d1aa22477a8ef74f255c92298077c131a9a2452c1a4cf4ae9d22a9493299102914b79ccc35326ba9ace53be0a0134d104580b399ce3adaa64db54f668d8cd9bd23cd82b0e2b0aa35052275b1b55060c803441380344258891efcf2632b39406882b3394b955132d1611111122de0c0720d1f15d82b6ac7c5745d75b29931f6e06098ac2d45d4c868a59331e8cfbaeffbaa76ca170b54eadeb6623a63df1d79f44f9ea0b30237530e75d4c9006888440b471ec13dee8714ec0d8876c6abec5ce9e46be2fe7eb21b27590f530c79f1ee31f430374384480b6a6d4d6e87064e7c5175ef4d6d75d4c000e49ecd5856dea7ac5ce16f6430a2b6f4d12a61ac84a9f81438c69a826390d4a9c75b4bf0c3d1b436a00030d8051a758051a798051a7d9d90f83ef447911202c030d4dcfab635d4dac4c0a888440b459516d50643eaa9b4f41873aea65479122c885d75327a295ff43ef222400ec84126bda371d595f68dd16d95f7a4d63f72f8058bbfea2e7baad4d13475332ba77534da634daaff247726e29118fa2c0cdc0b089f59da88da0266a01b2a11122da9830654051122c868a47eae3bda74b8c3b14c1ef7bd8533f0c82104000c9a83302066a1a2968982c91347bd4517aa1703c528ca661f3a21892bf00154bc3eae89c6aebffd1fffb4afc9c9d45f632912320323885ce2900f951c354ba1ed34baa0b2a14b4c2da80ec000ef886d75306bae71f6139e9b4568ad2033f64e5c63fac166344eb2d7cad47f88e7f82f099d5f609863bc0801eb916053dd46d8e16d52883026139d2ac0585fd82bb7ee5fb6fac842c5f83b3e013d8d41617f612e217cb01813dd6634f458b1b95f7a688494a87d0d0011e9b6fe63b7ec9d0b33d168b68ea68b3d3bd34628a4701c432380e22380e22bd83e7039ba50743001350d09ac77a6ef6002026811b6083224028147678540a3b3ddcf709c57dcf7051879852fb0bf0a362b95fb5a7e5059980fd0462b230d41750db50301d38460181a93f273eef24b334e6ef26c9d85ea660adf9eeab1930cb2f1650000e1646a662ea61738c3b37
              else
                if i < 41 then
                  0xc7006419bf5fdec4a34069339f3fb8f1459faf4fbe61e31d730e36e2423ca3cfa1eaa6d9589e813e00136554dd54db71d54dc7561263a13c15c7eed6e276f75bf0d8db9fa59e7a9176aa6eaa6eaa6cdf1e575375537309e9deed0fedf6dbf0dcd3aa9b1a7311eefd0b2e1f4fe879f81f522e151203c00389e30acdf570ac78a71b538876cb2baa9b9f39c64d3cdcf8575fcf9c7af3e2b5754715b67c7b63b746eaa6d7f471b671f1e79a0f9fcb73f3445f8f9ee9341f15ea2bce39ef96aa6f8b249ebc7334f368ff7cc3fbcfdda1f3397f0dd7f0de728bb5537553632aea6f38cf9e318c2b8fe337e0080f392b4d4734f52ddda77bfeeabc5f8ae26a762040793dd5e33e2bc4f51cb79ef8d0a490206c1769d116c3fb7dbee65eaf3accc04dd45c2315c51907ae80e57efdf155c00f0c1f132ba099eecbd9674cd155c140794178a22c076492ba039da6914cf95d02c5d02c2c6324e54c14cf537533c70cb3a82cfdf59e0203e257e030560b9daeccb850fc5b0874658f2287ee87ca5960c890891cbc3658eac047dcfcfa388eb3fefcd7ba75b8db8c75ec2b6ab90db23c0c43c0c51aff9dbc575188eb3db536bba8f770317d631860a66e152fcf01cf85901cf86122d391363a4f36a7d440230e82b007818a32381f1f189dffaf8b5fd644dc89bd4ad04e04cc03d528c19456deb1e701a502c929b296003e458b782fba2274c20ac754ce09c1881037ba1417df0b1014f882fba1648da1672a9fca9c09508490045c2b142e138a0201c0d9f1330b83e2a31aa60403833dcca1709c5285a8caf16a3299f9d6d009b6198a04c24af241d279c344a4685501e081e7173cf8e786df0d407820393c32962807820793e69e6942281e080e4f0d4cdc81a1503e87dd691a872251c8c84859a150bdc927a5168cff6a1e59660a159e6303a5cc2f430003a2c16c8e83e1febebd8f9738a8fd0fbac2a066910012fac14d87dfacad42fae19a22007bad329ae081780001f981e075d6db4283b010a56d67bae89c580afebb6d98375d65e6df100eac001393914b002e7790911f87914847a1f2c7ec1d6187010f815a01346542b146415df9eda010054c755a138f6f746db68bc340005658bebc7d394dcb24ce45338dcdda036aca17026c1ce001c6474d2d72d13d353bb4b96a8fcdf0b02c69da4d1b0190cb2be31de963382f347d454ba96e44808b57d242417e8fcd1d5c5c6310c71318e95e672c6cb24903cc04c48e666fb34962cd2394b59e85fe721548cc93668cd0b6a69d61603201f10326e55e7c046854803e2064af059801460ace994b50625c14a5fd29f0e53b671ae520d1a065175825141160321c6d8e68dcd3ef4e9c21e4995799fca54669f80319a7e57a3a5f040ff00b1e03268cea05c48bf2be355f601675b540ce3d1001f429de0527253ca66803
                else
                  0x5a798cfde27d583a973f578ee67537787a99df111e2564d5e5e3e7ba79b27c173cdd6cbdd61fcdb6cd3e7ad0b456feb6c8cb1e4519eedf75bfae00200024000245e48bf45ec645af97f9db6f6f3d6b1ffb7c71fef39f6f6dabdc914bf6b67a2f65fdbf6d5e5c24e056181cb1fa715c7e9e860a1789fe1967a5ef4e2b4e5ea7b3ae3be4e5e87cf0fc24e053381411818ac567a2c0455e5f16e201d594000a4de358771cb1e97283fcc388e6d6e5cccd879361a4b8121007e303647e1e4daf20e0826c13e00136353d2e5a26e0ceea0b00009772ed3b96757aa5f340f97aa000049bf6a76d0aa0d807531225ef7963c7acdaeb33f1f550fa271af1b5087c109101676812ec97354ec1dbcc3e7b63b47a6f5a5b7987b7ac9afaefdac167c07033bb3c5fed7b2d72d4e57dfbf83e034ed6bab9a5d75d58c000245ca1f2f93824aff63d40003eb3800060f275c7d62f0b02f3021000396775d01fc46aeb7b40bcc084000e45d938fcf39fe2b0cbf9c02188f13e193b6583e7807e1eb070c002ce0cdf8ce2bc21a4880d7a388cf701e6a025a6bced4c0d0c02348249814618082438145d815db6da58d4a9fa2d72824580e4ec8e2324f9a736faf9ae7e9dd4037e4008320c33bd4adc3ce1d26aee429655c8312cbc4b00d0e3a8abebf0e29f6c37207dd6af697100d94cc1b68078300067113e53a47ac0a04076b0004f03b4f2792b8eb5b07aa474e46b6fb1603c1ca7d3fb89fa1e2b73865ad7d81fc23fc9b8b4db91fe69fc41cbf63e061d56037181d0afd83fb8787c580db63658fd7e71b479794fc1ea600032000325a0dcd57d1d7c1c83cffad0966ab4065db79fb0da1b75b461d9899885d21e0c780e3b33c65e43f57b5f475eb16895f211ee0d8c9ed69c23dc131922e7d8f0eb8ff0f5b25a3d44250c3022191f315b84224b3022192735109c0ac10da5c2c7562349f9cf18978b8e6a0b1c143ea31747798ad795b63820fec573efb8ff39fdfe9f3afa9f38c708f016ae002f633aee095f2e62f1eeceb591d58f4eb97f62987f31f3c45fe460e5a032168f0524ff69fb0da1b75a47073f9397e4edd7b2fac58f6e3f3f738eb2e1f3f075afb35fa7f63e3ce5f25f584670e657f6e1f1f963f9ce1f2d4f3a7d2f73cadd6119c2993efbce39e78b5f5fdf1e2c4bee6b3f645820de479c74fd36ca3b436d219360c510fc63b4a3cebdf06d0eb5e7d649040cc8fd2dfc3f4e9f48fd69f4cf47d1532080b9498f38f0fc63d33498a5a1d6b17ea6b28000f470ed4705406373cd11da0382c7050e316aa180d8d5a98155b3c003d821c79f63d71db1886dfe7ca7c78c7c56a6d71db5876eb8edd61d8b2b197dadf246dd1b6b7d441eaa6fcbcbde71efc31b275157fc40f38630f5aa9baa9b16c7e2b15c70ccd3f7d3ed7e5c4abe0397124e334e334ebfa3b4270c9c89
          else
            if i < 45 then
              if i < 43 then
                0x2248f2c50c019ac19ea5b924f6493e4c5fcf75a9edd6851943fd701fe450ff5c004472014814171bc31c04cec3e9451384f61f7ad8a3f89c7f238fa78fd0e9eb2972172402589ea6454e5e87cf0fc283ca99828ee5060a1b8002b80a8780bd801562f4af4cc6980f8004b8387f8c184c69f62fcf7e55f34e9841838759e1a2bc48c1433283a782f480937d7ee67ac844d916044090e53d3c785ac8d6712b5a38fd67196334a04470a6045089e7263ddcccbd2b669399ea631acb4f916fa7b4a591c21c60e522914cc73c59f8d5adc976cebf5cdf8fe9d3abead2febad38e9ce985997f5ebfae10f7c71ec6dcf7c689f6364f9d6d4dd1faddf0ecdfe7fdd80d99b7eddd8ee84e7dd8f78b6165399f9def3acaf5839d387ad68197f21e1b29999bc6b6f6e00018ac7f0122fc6b6f60b8c35fb4fcf7594be3f22734dc1653181656003ae3f8092ed6e59f258ed68f58d3a9de6667f0127f01212d6dea47a15f470a824365502afc0059c906c65af59c7901a711a601f0769eb2d90b50d238678282c694a7aca0d83eb2ad6561679adbdec67b3b9f593f37c0d15b4c8537a0df0b00d680927f6e6e6d046c7a1e03f801203f8012019701e9c1ec450b15176cea09c63d4dc53eeaede4e50db16c0cddcebf4795cdbfcf671fe8f49a8dbebee56faf807af5afd059db8878cb7eb920feccf5d46c51eb987ad83e463d9eeff94a776d87387dae777d6ab78dd81fba45f09bc035a02466e73c97c1018b50c01ad012b4d539bca662e0b8a4480cf1a655c140794138a48018d2201a3b29999bfefdd7f5e9e5dd607039b2e7382ccd400a5815ea02436b8360a07c00a06c05f1b808c6201f1806b404a7d0e8f645d982a40abb6c9076ed5db318597f66c783c35b1e0f5fa01920f31c001c647bdb9e2a9cab138cccd8d39a761066035a024035a0248542f72b69b8b3080b445769b48800c03301800121faefb38018001280018001201800128b40222407dcf5d009a046829a106f300019bc3b22c1536cf34679f31c2b041e6eb6bcf591fa9edba0fd28e21f4a3cfbec2b08176c3976c3b7df7dfa7bf4a768f31cc317d73ea7f93e6fafa9f1e9e3b71fbe61f1857311c7ba2998d3cc71eefd6544a47ec564528fb49b925fe9a8d5c2bce9d3b7ddaf1856d2997cfb98233c3f05cd67199f9f3974ca32cb7dd9a410373a9ed3957d3fdded38ac3479992080b954a16794747947e59345648bfceb696548e61ebd28953f7878aea3987254fc23b7865f8eb973e7f03887a99bc79f56c930c86e04076c231d86f029fe3aabed23b798e213cb5ba568e9728e2d986d8d964a460d90032180d7a031f8261183f34e23ce231cb664a51f7ebe7cce279ee16038cc5cd3b4257cbc7ac7560008415d3c2befc6c90ec40010b5ce1d3ea89f7abefd7d3ebae2b2e31f847bbe1ffb42fb
              else
                if i < 44 then
                  0x2798e636863c6b3f12ea64e6184cab78b53e63257c332195013408d0d40e9c1f00002b0662c3b01be715fee5f3cfccdadcbf388f80efaf78fffafe76fe4bf36c5b87fede2015027e831172c03e08192958a00ee0192b8b56b41bcfff61021ece1aa9e5e7bd23bf9f7fbb91d7fe2db9f5b62ad9d84fc0f8206403b80646fc558fa3118f807116cf7c44ebc0c94010003203a8042b40963c257a064a03a805203a8072efcb38d5e56f150be62da793c656ea84cf8323f6132b1f0592a5f996184d91f9138f7f1ae422752064a07672c4233aaaa8ec17a4501dc02237cca30482618240f0d1afa6363b18aa082440620b8662c18226543f94a019507ce29cd404d023410d702061000c5059208292050b90282209a70534da314829850c102a0813550157182209631509f97f7a2506a8041920146ec0a8a7b07e020891708906aa14e0286881caf140a1b2014f50a2b0ad88496a081a400a684420894560d80677c9b67b8848e3b76f36ce8c8dd7d3511b533d564f62b0bfb7db96f1058c2fe49ed3b6f23ec73382c5d5db94f8757bc284c5b50af75965f9e28dd6d6a9b074059a22684101090410810488284c814026fa29c5ae1c29544e4c284482b6926106518ddf50d0af075fda21ae83c276ad3d8a5c062fe5e43f3cb10966ff6a3a314354b1b45d1b274ae8b6207d1305f427e65412774e4740319511db049cbdb23e8fa2a026811b60334162c1f00a3c1886181bbea28162c170227c1885fa030a8a6f9e11a8cf60410a6682922bd2000628109000049bf69250227c10863de28dc52004d178907280135bf5061d6b440002215b20720a162050c3000120a1420013408d17ed0622809c417e90622802c40c51f2804c2806c414ec3a50078829d82db4801585fd589c40014a310e0a2455c8e45437e26fa1d82b6dfee3b5e800792000114c5bc770bd0c1f6b7b38d0376adfdfc02aa28da4009a34c384092c046eb11f6c65b9d2c3682db40550fc884febf9182fe1d603e3dee407a55b32b6930c04db02db18af11257c4404d73ac5d756e6088408217e708286f5c47502340cd500f9d5794a821b175439d635aed405352018d5281cd555108343b157d824d7051bd0ec16d82b78e859a88918174defc26a861b11b44bd7d7df08d16e3adb50d3438d565a21a3f2f1f43ebca47c3cd97c5522fb146e3cdb6811dc77d37569a211779572a38fd97edd2238fdc543d7203e15e8f93b73c4babb7955dabb63e6db17316239fdbda358af4e2dedd5f24b6d8000f5637f1fba0e5dd61b071870e73ac1cf5328000763000138f1bc87982ae4a8265008dd0517640c00a0db5e6cc0ae4ef2c0008556803cf9ee4fb1c69cdabe301b907c10d28db0525da3b1738fa71d7d630e1603598117e218d9a7f634ca25921803498d68eb68e0300095f910180012018001
                else
                  0xe8606dad41f16a0f0932a64f8db37da536c5676bbbd8a0fd11b4a2360b30d5f77fdf8cf7abb9433d1b0980f680f450447d1faeadc92c9b6b6a43f8802893ab4a9701478094009b9af2dee552154a05b71ce0d8c361d9acafa95ae550b46d1ac5b1801f45a830dd6d9d6a30cceab20a9b168d6ae026811a066b3c7dbceb8cd7199538d635c62ad66758bffef1d17f15361ed9e404d1f6f3ae335c7b75b6e358d718aa75b781e9f1f7bbdffbf051f5c8f5aabfc9643aa8877ac51b8867f8090b7a8dd26780897ebca7f8804cce85de660269869073348b35479c655d99743355c664c071c1099c4bc6956f56e176be05c408c0912c34c749fd9de836bf5dd1dae0ccd0c4270c35b300abe21f5c4caf9bca700f165f0aafa67087fca3d0ca8714ca9becdaa3a3332b0ef000210cbde253f60554f32a888e52500c0e059a14caa22382003b84532a93a8e88e50cc0278c1c313d463e80fb41b1787792768aaff635e5a0d8bc1c6eb7bd5735b8ac0f8ed1c6b64e28d8edd6c9c11b4747b70fc46dcfc4b1a8063b1802055d4e21c5319548a281ccc001097b70e1d448fa6f32d8c1cceb1cf1385c2e84c21c97725d0a8cf7964104c8f021585540eb0bf867e5ce655105617f073348673a0f6962940d9118a331f4617fc00430109a509a68a0e8cf7c5433de8ccca430a66344d29a749b1d94cca860210da35cd83d597c5982be28cd1c0703eb3238160701eccc64702cab4ca87d6013408d77932108b87e0ba3e280e600b5b350137c0f0005a59adb58995f385cff1403f4219e096e3e00ee501e9c078002c0cd52011d8a782e1746c52fcd247553fb73364701f3d491d5f4763de1e754b1d555cc47d151f507df45228cff3832ff27bce081c480d8e01cc014466b316e93086b62f563bfdf7a42445a56e9c2f233df109c041c1dcc032d8218603db9a84d1105320530200e241084a2ed12737bf98fa3e0aaf26881603890d207ce072058b0e2d78bc23d38aaf1114f5fa70e892be30c67bebb7b1ebf13bef7a923dc33fa039cff7bdcf325bf9c0150b839280e481081f3c1c94a819ae8a800e601081f001cb510a60428a2800e601081f001cb5130ec8000cc54262c072abed4000f902e2f8219a3d89101dc072536dc7ad500105c40184c1707252151577822ef782e0e4af7a2e0039273c07cf072500fd02109728392a9ec9b26a0a780fd021037d821095a83900ee0392843398b007701c9421cebf803f408421d4084652a1715ace9a2aeaa22072408421cc084aea04f00f182e7a3e327949e759113ce721b3b603e8118a584a1c1485b4418b5050424b2590bfeedbd18eb1b6b1997cea87157d8c11864c0e4810a6d11f837c055b88b7740228a8410d07359809a1eca00df602403b8084a0c55c9a326a445782052015861a1bb580c031ecbd5641fe84cab5
            else
              if i < 46 then
                0xc5b701d450fab63eade1573c0fadd6ed0ab82440490340049027c89101678b173670858012fd0280c12ca01ffc09800fee780053065928ce279b16d8370095d81a778afbcdd199868fb3a57405ea02cf1a214ef9b6b9f8b648c902ce0d927fa8aac46ef557a77a7ebbc2ad602828ad8ae713d59f82c755685080ada6e1046f552942bdc0ccc4083040a7040b30053bd5dc638a778057a863691db3b7f16fe8f79730812e22451b8c375a435a7d4a991482182e8824a6337d59d62db54744f3cb4d158ef8ca5bcc08db6bdd418d99995b1367cdc7906eaf169803eec6abf518ab5ebf7c2a3eb0d32a05ada1d05866653332bdd6dbe7c20afbfa12aae4be84f0c800fe0015622207899f0b0aebb56f5dab66e9bfe8056e4bec3aa46ab9b5b5708dd23c08dd22c970c9fc1c2f47bcdd5355b529aada9ad6d61a3e900053800518004f90b69b8b6eac1b60fb095cff3206d94fb4df073775662d23549961358a6b1f1b3aede155edebaddf3bfe8068009202cf1c2e6eb2abe83f721e3fcec52cc248723ace41313f21e33ae145de5b1ceb9f7ca1d6c56e43e4b3ef858048758ae39bf64e661bf8aa79166fecff2804d586b99bf59ccc33ec74808d44a47491c0cd0dbc2da03c408691414df0cda0f947d671b3228d8ab78a369af999f9b324c61e4005f18a027a44186e4c2ca809a2ed3bd8e3d7ef7dd07a0cdefd9d30b567fefc2c8900db567edaf7972c044453542711880c2dab950632b650000ece743b3217dfc5ded938b768e4b1e1edd38fa9fecad4e02bd831950903c317a823f74358d632aa7339142f9950fb5171b298ce99570084608e137d7685eaa1f3800068b02903b6985207a97dfbcb7231e463f796c759c2ab794cd3d3965e9d88f765dc765d45473450e8390ca6388e066a0530b6e53694c6521d5c00e794f11c2b51c2454a03fa34518c2adab48a4100d1275ba451548c61de5043d0255c42489100e5475fb306b3ab7d4cc617e1e0ac300e8c3103381281e301281df01281db3bda2a7b45995baf5afb5f6beb7d580fa2c0e535488c51cbc0f5eb08bb06a98d3aad83e5d231e3295043414d806355e7028e94458c1dde95be6e731bea8e67cf877da7f7bab6d6d706a35c0774c62832a044415b8d60a0a08de050a102c02659076b5d5039a106bada820790049a146ceb8000e2800b3430d80d3750e344cd0f998943d581e6f8c0fcb47bdd460b3153606553f9a2002ad807148b00714bb00058a23b599b1dbd203543fd91e5c601c520c28dbeb735346fafddbdbe0d1488c626b7b5aab8ca273280a580f1463299f9c07123440d6e3441421803fdeaadfe038a078038a0f9ad88b1300e281e5855be30118ff5fb517fe038a0396578807ca8b1a346f301345230e7b1e21419426e96744d158481e1b5a4cdd8ccab527ed1b99592d41e2883
              else
                if i < 47 then
                  0x43c6059f1dcb7371792632a252c66a943d7cf1e3f6e632ab6c7ada3fdd940a500b00a500b0d8e963554cdc2a6f9e039f01bfc6f28d4188671274100cc3a0eca481cf80dde745bfb56f44e26fa2df49e74780b9f06d456ffa7b60d8e93c7ade8b7f3bd055f5f6fd16f04e05bc01a502ced5bca5800f90b1e92bf4f1b46bac5bc8a35ca39701e001c62b603c0038b16f01e001c2755804fe01a4c62e72f9e383490bf046db1827f00cfe47a2dedbbd48cad7c11b2bbd16fed5bc6b8d72a61830102e741b168b7134fafd74df0201c1f5b66040386301026240482618080b3a2df130102647b59a586e18080719848261bbac3f75c260204c2dbdd7832be75b50134d0a852335299d8ca994cd014b2c00dd504330343348440b395554ce14908cd584668916f0c87e04007f1a8ab035f3df0a5a6199259a45919a50162c71e115148b344a01c8ac85828a466cd2d1111edcd921be5a955a2dba8cd1c070c8e03864702c431950f9c066aa086b7fb453796e6ba7d76a7696efe8c5bd3bfec50d9d3b35667d4bd75da323cdf8dad1889bce5454cb3cbaf78cea1f08674fa2bb995b454ffb2be11820198742380cf8aa1f408a2c59a7fa6c7b6aeecf2a5f8f7bb7546b6d75ec01f77d23b53b0cec9328d155b5577ed19c6a1f467457652845b449fb531e8525ea50cec7b49a062d13199a8c120b86b18d13274c62af9daf362ce364b38f009b67227cbb4c1de1b6438bce8ff5b4e203f3e66e7ccdbbf0ce19a240433069e0122ffbdbd201a78049213f5b40b398a8566c501a206c058e75211bfeba451122de3105c334706032a0aa5199a8d0aa8ccd464660269919995b39000af00006772c1f382e8024870233c380f9e12c7ad68c7ced4dcc00061f02be8061b051bab52032a0129719b7f67f226e36049fc141dd0059e1e5cf5b1804d02359980cde63ed9dc118960d2e7e910e03a20f0014cf51078bee80e45d89e6002d80db4b180502af8190407f9921d4de5838c7cd3963e8df9ee502ce06151b8f01f7e4f5b3f9efb5edca7f98381a042481a042482e7c2488b5687c16778189bfb6d6d61137046c6d2a72b0ff0333741b1ae198c449ee73573ad7cd198690b5f1ad1304ff59e75b26035661c5cc208138007f6124814198005d81255b79c21601233eb87f18804d6d53fe1892f6918341049442650341049024404973672b8f4e18ebdddf0507ecedf67f7cca77e26ad0b3060a5612e6533256078603995f7403290c65330488092e6e05f109203a701c4d607c1c16704090dfbe0e074e03835633d62249fe653305019ecf2cb1d155fe5d1917f816e8ccc309ee69ecc009f2265ccc00b233c083c0485f584905f504973328815fe7813e450b982f79da3995aacbd2f63e8afe06cf56cd0059e2a5cc281d342862ec06e73ca6ab7376014d8f60b0911a56
                else
                  0xfc1d7b6f13f5ab9a420d76077b9a836bd43e800af280067bd8c83e7919275961c2b78e3881ed7100f6bb443da9b9877581cce077501cc673b11bf381aa4018ace61e62b16b900b6b0f83e0eed0384c0eec0383ce7ab56757759ddad9f3485f8d1deeb40064a1f10ea357d3773573cd3bddd9e9bf4ddd601d47d1b843500805d6ad649727c7ddf9e5de0eb06be32b0c5ce2ac02e36a1e94c66298cabad03d2677e011053b342ad99a5c49816bce9ec8ec50baddebb0ff6bfea20a6aec556f6e8e16e9ebb075e685ab78156e78e3f7e9ea170f9ce9ff6ebcb1ab7fee3aebdfefcb888f17079d821c0eb59276ffffedf50e60b4c17860904c337177d1ba755f6bdd0d29434bcca8424230dd1c0c0f9fd4e30ef98207569006029007c377687759cc99f9b9d537b1956c61fcf3fd6d8c3f981b86758c3b9a8ef1e41bf83c5c654076c06970007308a5f3cd1c1d73fb7bf12dcbf3080ed80cbe000764466e01702b63d77cd3bfb5d7aa78b80227b0030f9dcbbe01c03b6030583d7787d6e86aceaf2634c92d4d09245b61cc1361cb22632bdb7e7ce200d3801b1a3beb97cfcce02c73cc0940c3143c3734b2fc3146c30486e18008b12cb70c5130c122d86accf5cd66b3eff377f9eec8a1e8ac69d1bcbc93ce6fcd8fe56283d4a9ffac74a3d57cd56bf45a2c191125f0bf43fe7d4d33eff45f457e0c48f0d1744d34b40f63cfb9eeeb36bb7364d13f7e3c542f651df2f9477a40f6bb50bf1154e558f132be672575b5afa7b8fbddb5822b17abb3f05021f6a00079f800079d8dca10f8211902c0d2610fb5666505f082dd676a6faa6e6d9e3c17c00b6995fee9f3bff8f9d6d4d2187ea533b6a2326f5829f0095d8090e0b4789617db04bbc8c6c1ab80016670121c16632221b17df850bd55aa8000e3f14ad59d8ca847c826327b330da9f75d129181e001e53e7c73c38b7c3501e000e6068503c003c9d279a500f00072786a66eb185adc0bb7100f0c231b203380b813b575e78db3dad5c151efcddb73f6deb019c01c44d063029401ced3029401cef23fbcd94cccacb278e50a998fe917fd9acb873d15f99a766ac0e563eb7fac83d436fb7cedf9cf2289f9144fb79e57c2cd54f800f50716f6b85f10154e0d7eeb8693e6c8da3cbdf6dedab4f45bc2ce8d82d16cf91d7e7c600838ce81817c60529835fa2debedbc20ee4f26a320f3fe2e0f8a15ba3eceea3b1492a9f91e7a8e21c34ff587f547a8f5fcf7bea8f0a1719c5014b0de29a5cc9079ebec7eb8428e40a584f151e71e3e3fb6ea3afec7b93ffbc3d903f5fc47f5b76e3e701d3ffbc3f3a0790711fd629a999acacba45c772dc3e1707c5024381e3e704fcec907c772dcc58d92c901f14cc9319550b94629656e5a903ca27c50fb750003e617ded4fb6877af3ad9384fb7555baa7f672f5efedbdfc7db
    else
      if i < 72 then
        if i < 60 then
          if i < 54 then
            if i < 51 then
              if i < 49 then
                0x1e216d50c4630c121586091ac30163886188c61bdafa384790dab3c198a3cc43f0c68d7d688f47d1d7d24ee2655dcd9a804d000482c01c20481c1602abc019d0ac22afb9d7d8e91a06033a0985768b51b062c053f82c053d8330c0d9d1b3abcf5334d69b3ad1b06e1b08c149f4bc9d6daa79fff07e2f16b92a48c0a27022a50b08c0a1f2b9e0eb9cf1ae3d7f5cb619152a9c6bd8b20eb91943f1b07c01f301f5c16884bc2aa71a16bf30eb5a246c072751c178c18bddd6360d836078360d8360d821f5223aa7b1d6b1b01cec8f2a6ae6b6aab5b9587ac7acf650a5fe67aa4b18383e17a89ec750d03e94b2840b93ed434203cefb31d57db3fdf73f81c86075a72a874e485ff17a950ec9f7bcad1200070b99cbd4d4a1e9f50cb92a872cfb8b69497f593a87df59fefb8c2f1e058c1d169281a7a22218bee76a4e3fecfb2add958e089e7f645df7ef7adecab40f0342bbf28729eb672fead3380384617a311c1f81d9c0f9496863c8f9ad0a0e3199fd1b3b96f789a0e53296f40b242301c433bd098906cef7867cccfec7af33ae75b7b291ecf9996f72dee75db5081fb0310479816306bac78863e888460890637f47db772afce0423c058cf2cec6dedbfa3edbb9561012bf75b679e1e141a94ae7956bc3694bcfbcfe8f1e4ebac75e1b8442308ae8f3efd8734ce2c4381105c1102c1105ce2d7c36fd787cafdd0b2d49f8880e767b8005e406216fb1276220b8221189ff7dff3dc575995fbaffd83c431103c1101c0eafb9ee5f1f78804ca660be20e43187159f0e2b3fd68bfd9ed48c5fed5cc5cc8775b6406d36bc66c3cc716ba198b6f841376a33076b633650b9f33890f69db6fedf26fb2426f8e48a3914a9bd471c8da075c618a15e07e76cb859f4bcc9fad4d70513cf000c67253ebf263c6980b800238382f9e16ce991c14cf2173a0c4631e6573d65b6af8dc46a597f1ab3c79786fba43fa63ac79fa6be26af671f3b5b1817c02495ea360c26565b5f4ae311acbdb76c71b503099d16a73c366008027647fd7fef3b078da1376079e23c5aa0abfb03e5a6066b4cf1da7c3e0f2ea67e1af3ffaf96abd9ac2064f87e1fbcaba99e7c83cb6f7f3e1ebb622108299f7869c913e4196b97b17bcfd387a402fb2f80ea67082b42164b43754a4754f9f54d062df49a41b5b2bcc18d0c3454d17f3bde76a673b532bcc04d55350f90a013195f73306a6e7130011a6c4cc6d4139a6bcf99957330435439d75338369c0cb573b5373480134217dbd67bf9e0eb0ba31ac62a5ffcf074bc4bc04261f3ada8000e9e36793e0b243a9824072b05398270c96e75d6e4a7857b9a4caf408480dce0480dc6455e6d55e70632be32a16800bac9ad83ee7c962e7aa6b1d748fa5719bce914e60f8569006671a520e798c565efe33ad85c28fe40223bc0327905d3dafbfa3a
              else
                if i < 50 then
                  0x17b05bf2e29f5e138554543aa813bf3baff0799482907c40274e077c82746582520a400052f82b3805bf8310005e7967180cdac6114cfbefb1af5aa2e0710050f805fe09a985ffc7f397f29fc071005058000503859ef1ccbf9d1eebfcbd61a9469efc2e15cfdd722dcccd95d638e7df63380c7810540e20079f03963ddd7a01c400f0e017f8257647a318f9dccc03a6ff9e0aa60521c6a85500297330ba22a10aa4052e6686762a6e1dabbc2af8b006f33dd6f74ef4de072dc47130542154a0a5cc5f136b79901cb71c6fd2c730e6e9008eaf1dfe579530aa2e1d4607cb9d37046f4e6e03aa4b81e09976edfaf380bcc07c4378615ad7b6be03d1cc0bfc0f3300bfc0f2f26d05febd5df255e5570f43e9b9163e4f04d9577875481dd609db35679b9ef1d5de22a3ff6403a69e4f577cf5df2377c7b2118f8c11947d9c6d6c5e39f1666da8ffcdce06d6eb33cd3bc6542d2632f388cf6b3fc0bad23d3be353b4e8cabc8bb75e375bafe7c73eebf99b9c326662d15126f0afabfd5ec5e2232861b5b6d7d16799e39d7f46fe66ebbd3731b9acde3ebf99b98237c55e000a5ccde55d6290521d61dd787310fc01b1c1cf78cdfc9ef793ce09813180ae306dc48de4997570df992410d0937a9ba2a6e62eaf54d8a6f8c62a822aaf9b2c55e73d3dabcc4b500a4f2bafe7e9d5deeffb6e7edb9fadcfcfd16e4237c633b28e2b748808f39c84c6a98bc79c0479c62a982836b611cc5c00d3132158a0a5cc006b014b980bf074e8f3d970f2f1d3b9f887628f202f1dd8c7763bb1dd170e702e1c0788954d202bafacd73d1b3bdf96e22f886f0985fa38f300517cf028767b9f8144f3c0a139e8f99349abbe67dacffe5e929f4df134f73373f3958a73171a06c15d67e22b77a045eb9b88b6340393d77a404fe0290d01609bc605d831ba34059df9e1c756c680f0680733fe18414d02f1dd178e634158c56e79985d06b17808d0263264930ba0b8d016450d1488e7188f3e62eb4ccddd8f31737384edf7afc436ba2e859e74c1e70d0c606b682e1fe79b79c347c5e2563cff26e69faf4ff80d6d05cc693770404070414b9a0b8d016045d87e2070862045d82e07026200e08290d01649ba0704e244680b0293d77abe6e8ba42b6d55d86026f3f98237fa9edf2e1f898b6aef1911c6579c7fd764fbba9b380922b8e1fdb5ee2d5f00f875db51f2dadaba03f86f0cbdb782e0e6657be83ce83f02d7cb8f33ede9063e8e3189fc9459d88fb1d8f476fd4eadbff4bab8e51cbe271b3be11ec51e1a38bfce308dd8f565c61cbf438c9d85de494cf856f7c1ae381dd2f3829f9c65723844877ac8abbc05e61dbe5c3879c2bf7e812c7a3184f3adaea50e00c052007868fb5f195138945c1308c2fe538f991bfe01b353dce06c1858334c073cc71f6f84e10697a51f73d24330
                else
                  0xd7f44a26b18f6c79155fd3f6fbaf4cd07557d0201c98c08071b6e57f0201cce8ec080f008072bb53cf43ac933f10201c5285b19f1d7ab6c76f5404078d6771533f38cae846dc23150b8901a3c6f3238e1c5d86a104f10bcaf50004b025b45f9e5c3d0a899ebb9717827888e723b14d807c04f113c199514cef42e58062b3dfe8a01f5fa30efc3f6c721d6b20fd2dce0a3907230f6c3d7fe1aedaaaad332f6dc6ed66d49eb5fad466ae0e0f6b76c51996df3acaa116c964040f9ad547fa3b932eea29ba29b53a3c6d2ba08c0ab308c0aaf1093758000a9b0dc0f1c2c6c55bc5a15cd4ba22b13f92455bdd6170dc536b6d79afbc0f6d6bc76b48ebabb2e45c2315148f2357afa3a655ea5454a188f02be04c22c751531a47a959ed7d8b3f2bad4066807b32c5e1f80db003d3849546d59f4901c1af2f5652ad5bf0f7abd34921385e058ae27adead2f01c29422adead2f03c2f05c2f06ccc8c3137fb447eb0b9915fb40c0b01c4cab6038dbe2018a8842f30befb7e25e271d6f1e31f47aa70a2101c4b72101c09ef51081e1080e0a77a9622c840714a2101c528840b15ea67e7580f2507089073d61002c14b70191c0018b3dc01b83cc8a417816215121b03e5e03889408802e55bd5a5e038aa1781e55a5e079a4648600769d3022013956f569780e5144f05b70300f94d5805e0b8aa8bc1f0bc1f15448e4aaa83ec2e609e02de206de488b2052228aa8bc070921484ab6280131c65881ab6282fb073890188c62960208ceda01edb148c0101e0100e0620316ffe5e03892c22aa8bc0b0bc0b08aac96de8dffd00083b0b5d233d717c4bc0f145e078ac5548b79da9804d0235deb3b07e06759f1d17f60525700b85d05d1026f6a341cc66c8e1b183068c72335b55798b8548029054382973545c2f501c8000a93027381482a7014b9842a8c1482b1014b9855802907e283f9d8223781040815801cd022bea5b9c57e57e631e6033a4125d0ef99a3cc02aea2e15260a42eec1581800c36b2c7ff7f101ed4dcd8370cf3c15ed7df676f6579e11709ec052177239ceb0798f287dcdcab78ebaff730135572b1e702661362e9de2f3e61fcdde497b950dbb597e8ecb30a8462005e002ad41485cdc1f1ce55cab82eb7336a13e20a413e00a42e000d338b6f6b6f62bea6ffe1c72098ef795eeb2a60a8d0520a8c05217000687c370dc71183426000ae1c8f63b03f1a9f550ed0ccaf23d5f988e36b625186f31a39dbee1d1d7f5d76cc312adffa163d5c41bc4547f8fab23c333acaf3d5bacb3e88f0bda293586f0b38001c5da4dfdd118bac6e61630b9724999db99db97b06d0bcd822f5e93d803605a6c1302eb0290b82eb029055c0290bc7870de9089060aa600110088b447f886dcf554c8148b17b2c6019a0581cb14829044900e360468816e65bce038102acc
            else
              if i < 52 then
                0xfb4723eadce31e2344ff06af8bc198eb1cb97dd5b9ea3a65b865f596b970c7bdf0741e71dbcb8fb2fad411f8098c92c96bea79f5a2503195baf3c472edf6b2f79f5c001f0ba43f1dbd83e2f43aa48a5cad4e74f07d0f8adfd7eff5fa9ed397b820a0f8de1d5a380b81c36f04d5ce9591384d5a1c30fac0ba4133b18b5f13d7c8f5d3c74e9e8694f594b911880182cc4ad322d6ba72f43e787e101fa0fc5904b8c0552c60d0795330529ca0c14530007f01543065ee3ac3cf13801960a7b6e3f6dc71c6b209498981780057838938c1b7824fe37824f637824ee04c6a4677c9d3e55e3b7f734eb2092f889843838859e1a2ac37e0a1f941f6671f5bfb4a78dbebf733d6564121f0226c7b022047729eb8f0b5912f5ad9faf59da94088e13c08a112ca2c7ab5fb9995656cdbf77fd4c3c6b2d3e652c8e13630756b655e43a4b8e3d7fb8f5fee397187ab6ad19471e52f81cbc874f41ebad3ac81ebe2c81eb62c81eae07fce6babead2f8edf1d35a73a612f8edf5fd7c8d3c716fd76a4dfabfceb6a65423048b00f4c9b123ed7451f8137f886f2da4a307a438c0b621e9ca9e73f43b0cfd4e213847e7b1f493e7e3ce1ad630ac56fc9b017bd147af417be7c71db11e7e7a9d23ed725ed63da4297d3a603a1de7efbb4a1586f705ee0bdfb5a42963158b34a640f4c0739a1bf8f481e981e01e980e3799a7ef8bfca8f1b7ac645302052e2981e8c143ebd050f05ee9fd256052e1b81ea670eaea96fbee5ca51f4a596ca1e34b8651c3e01ba03ceeb46fff0fcb345f7fea6037403845228e301ba01c1b272f43f6f23cd173ab8bc06e81706c59f8d83d2734c0eb051c651c8f3b1072e4a98d83fb55333000091dae60a80d06785b3d6b043e2bbeb4641ebed5a20bb9e66994cd3f3389ac620c19ed65a1db1ecbd0029c1f471b47018f6bb5f1978f3fac95f373f0072c510289ce7aaa38cfe8035e36d0f9e63d5a00cf804031b9e663fa9f87befb239c880623007d9648d7e2f84b047b03a7d2fac16a7b96c62a03259e1a5bed91862c008f952d65a9ce992d169f3cf46007b82af180403159ed463e6bbeb47a1c7b6ee7b6387f52328dbe9becd718ac3af984feadcf91f3c6c55bcba7d8d9e1a9d0a60a7adcb65c7966d46fad9e57c27040330e83b005a5c63b63b78d797899fbf7c76f37e88d8f53eba95eefd0a01f0fadf641f5bc8b85972fa319c0393e43b38ee30fcefad1edbb0eb4e1fd37d9d5abe613faff8ede2adecf8d7b1e71ed76dfeb74efad4f651384da08bf146c7f353f97b31facf3ce243c6de7b23fb29694cb475fee7a396d2be7bbefde0ee5e1527b56adb9e396d05eafaad7d78f9adffded4b637febda93156fef6350400d14dd11b67446d3bed8ebfa332db6d622a0202caeb4e4aca98101648c3aa204038592fa041b8bd3a79ffab2f7bfd6
              else
                if i < 53 then
                  0x801c60c2c0a0002a8ce0ec200704227e1893bfedca10038b4cedcaae100d8591f8997fadbad7d4fe00b3162c5c1f144576100393d7001000bc03c30ac2e50802c6c972817280550103ca16c540050ba6812a70100595db4affe8a0400e70610039e6f621029403c029401c88c054cc21233b1f71f83c2b0fe1402d97b6a026bb838fc1e15c282558b65c14005d99f8ffde92c187fc1ea8671dfcb7b6eabefe63e504c6b2b31ad84c372008df2705e43bad000bc448189402c4c4d1d1486f6c8e80084016015f036282013383bcfc13e41ab8402e0401e0402e0402e343b20d039d73af8127e10039c193e49aba99822b6002bb0801c6e43d0aae506985ceb8009d8400e67e43e0a0bf0b9bb00202b0013327d4f52e79f47f5a85f90650518008b85cc780100981913edeb2e5ec0e95808702000e70200b3b089fed749a0400e2fd610039dad8aec200733ff0501f8c0238005385c8f80cc6d24fe148a0802c97ba15148b30a31c00805c8cae3f2d542372e7eb4200b14c1c3308b804c2803c40802c196f48040803c0803c24cb5a227010039456b5020071189d8401604016062a7d832db010039e4b6d10801c4888079e2b00566ba0380cb61600d065940003bb805f603b985d3dd2b01c61975a8b0069b2ccc00fb03738074700614f30366c073f17a57a4bcf73fe0fb5d8374407232c111a03db969ec7e8eb5844680f66513b0cca2bc77245836381f8e0601f860b27e4c8ddaf1cebc73c8d3d47cf5046880f8e753b1f1b0d7a010001a9c08ea01eccefaa1d4798eb9fd5a2c3370068703f380f5b01b1c0f5715c91e42ff27a0dafedabebfb6af8fa7197d630fe70001e4e77356e7e8e1bd8031f9df27a7e5a5e47daff1adba775ed5b56d7f6adcf908ea01e1cb17ede94800ed32bdcc81c0bde01c03d655a5c50bfc1b3e5fa9ebf5dd1553f9d3b2e9d38fe5bd588fc9e16bd5b475f467e6f87fe66b4e70c63c0073f3b5a4611a0039f8dad98ccfce9e7e7f62b2e0389811a003a18e5015c80f8e58281301b2118f95a571f9cb286436f06bdc01c602fcc0002fbcac8e323e543f9ca003dce0c93ff8e81f56ae83e65bc1abb3387ecfeadab6ad64cec99eb96ebf33ab401e7c073b3a51c69d5bdc6b20d3980372119c1b7834ce2500e2e0a7ad1d8b9d3c8ebe3a0eb20d2581605a38117e1d859a2f5b5ae890c02cac6b476a8e0db0058f934da9248f2450c02c1c19e4a7c927b249f262fe7bac8594f82e49f90864cf0015024cfd5b85442e7ab561af5859857a7c10e187d7ddcf3d8ec1d462e22579c3c69fcf463e87d1217e013180a2323b3d41e5d434ead5a738600318270c03fb830cb8756f00ee1f227e7aeade09c7c6d27eb566bab7ce1a63d7156b24356f61fdb7f5d7f3e72f21fc038000efe0000ef60c672e3f632f6be19fd5b56e718f1a65
                else
                  0x249f9b7c4ebc0c16be896c62eb1c43c649f9cd6238d60589da9fad44d35c2378730106f0108b016df6b4ce057c138be44fbbfd69829b06b03c6689e79e0f82f200902f9009046f0860207e001fb00900c0809035856358a60236cd699f5f8cb7a40203e02a936b03c196fccc41a2392143fd4c436e7a9804d5404d000fc6f2df73d3d3965fcb297f5a3f7f8b7f2ed5fc21e4fc9fb21299a4be70e34c7d4e1e6600258004d85d23b754e85ef4bb7bb7fae742d73e0440c6c1b16b754f1cf54548387657d0710c2f73de94b20e0f95f45a0868a67128a36592cf7dcf4bb167d9feff9a9affe952c5efb06c5a0a6db5e571f31e9a650c5b6e56081d305f176a76f0c7ab6fa9e396797bcc3257cae61a821fc699f24ae141ff56a16e7a2daa545d23a454aae89ea7def75d8fec79652011b59672c3651f2492bee7ec1b9fdee2d8f33700c982e2bbc7dc318d19b81c5f2c2b58058c59ead2c72f700c61be5818d07350a6c6424d09ebf06250ec964a4380b241324a20d84462935ce18da0d748c28d002c904c77fb447a468dfaf0d60fd183ac18df0368166829b01d06df5c6d168b593700f0826707e686a40cb2eb6bcc30d336992ce348e30e2f15795e57900bbcaafe3e9fbcc7a86bcce0e0b27a1a5ade08afab3637b3df71b27bdd3a7f05c03169d8dd5abdb500800c6011f6f1e7a33f6f2d5fc047d8dde533b34634d153b693b46de8d2def74b46c1e7f41e90132a312b507ee917f9ca013406e80707e811ab569918c06e80706cee5e037403824ec561c06e8070728e5335a43227e15d532b4e38c1ca70a43358e8815178cbb07f758b4bf43c5a2fb6add2da502d88e07ae77910a9d45ccf5ada73b6786dbb5c012fd0f16fbe2f07b70c2000181c527ead458d0bdb59e6973f186e69382366fcbdc0cd6c52f85560082762f581ea054cc5cd3166ce28024ef500a9ba7b95ba52d5f4395bdebee7e35d2dc0df265d9f6ec6904016440164b8e5f1e3ef6356fdea7516de0d240046c31b0948ea622818a96d9ebb67b6b54e7c7aaa2a557d9f18db1162e158a1710c56706e3aaa2ace91708c50b5078e2a7ffeaf3ff1a95166ef73b0f25fdbeec5eab6f7935c69d93074fd5e59d83a8e8b00026c00b60dff43a40f858a040de0cf384764ac3cd28f42f9c1547a95593ab44f6ba9432a60a0b3080ec0047c00039fc92e74ff8cc17e5f86c9e7f5a70ca56ab800801ce37d8014038eca48401e040264963f3ff3ad0a9c0553677085f7c5f6c576a080bc42c3823107714359d8b9dc9fd37d030805c128f0c89faf9eaff49f8200f020071acec83af98b158b390805c1eae5bde55b59dabd40148e550402e7756de9976d2a0801c97ae55404036000164e0fd61a3c93d90615286763d3dc2007027b0801c0aea500002bac4feaf8a10058dd68182900f6407bf2bd
          else
            if i < 57 then
              if i < 55 then
                0xecab00f8dc431c881d81152059ea943e9adb2978b2c1daa3cc749f4220362201e22036220460d738a7125e08e61d4a21cf6da7343f5157f4401c6a8f45ef1873780953b52c7822dfc6d82f6a8f221d0173f76f758b7d6e79ab63f3f62b6cb272518e6f0124412c42a2016220164f7bcf9b5fe7bb5f62c7ce510732bf1fa71a153e4d7c6908809888058880795fbed71a65baf78eac997644b9fc8edf9234ffd17bb54757badcd4ab3013740d380446001ec0040c16ee4fc5fa996d2deafd2ccb8bfcd4cea9dce9eb9cb342da64ef3d423012ec4afb7f5bb06f5c1f0010e0fcc3dbd9c7359d3f4724f9210018c1a9703c19bb01a1c4fecfb4dfd9e1f2866581f0033b81c856b420aa3a2a66205e402433c6125c98384abc0b4f057b00e4f2dcc0006171bcf753d3d5e5c200fd8df3dcbdcf5210078c5b7beed87b65cfd0f6cbdc86c00df8de7ba9e9eaf2e10068c0067c018101201810125a7beea76ca09fee7cfaddb65ee42a005ac6d649f9e36dcadcb1d69da3b03f980d8658014313b3b1695ad4b583fb5ff60db4600fe603478294c034580378f782f8603119672cb1d65f6859caad399b52b5feb6773277d58e2da86de874ad3d8fae7f4e53d2ed8e081a9cefcbad56f14316d75fbbfac5a1df4198dea17d8b5b06fb06fab9eb95f68ccd0290705e215bf44745f5a7b1b538b56854fe6bea7dca56493eee767806ba56854fad0a9f6f3360d1f61b5a3f153f6709f34f34e7d3fddbfcea3886016c6b244fc7ccc83b74cd36a4b196d0eb64fa285b32b7afdb17b24f532480c080900c08092cbed6df60b260b82d4cf6d7ed52cad1ccadb53c75e768db2f625efb06f8ae2b5a5186dac1e222c6ac418838430bec1c383f1003e400b430000b3f0000b3b1b6cf1b68dac1f1ac0f1ac231b6fbec1bcebcf9d3817d91b8b581e65ad6ce30b339fd8f3fbec934544a0603020240302024dcf53d0d120203780f82e278a2cf476fc5c3b14df987a806f017006f00b006f0133bd3db70e7c70f9fde1e037805836946803780b9148c5006f00f25e5f5946a676495f6be2d00b26389e8c7c1d5e080f38f2a5b688d79a96aa9c30db7d32805922b44f8afd8ad13eb2f68aec1b8f05b9a95b49e6b9da0db41b16b5a3b41bee5c38b88b63de9cc1b466e9eced280bc7e69f92198c1a380497ad151ef79c49efa5046c5be05362c5be579d27eb56505a7b9f53979a75f7b5005a56c62d22f85be7463148e11f3da2f1633381841d68bf830d8f47ce0dabc47a3a33400d1571d26c5527d649f99793d18166026306efff4352bef6d68e08d83d70de341bee5c3816600e369c660da3302cc1fc1ccda3ad93adbd80c08090b5649d65ec0b3007065bd02623cea3ca6281ae21c3107c4696f9a33a27ceff688f44fa013cc28841b86b475eb829b68360598099009e61642c0
              else
                if i < 56 then
                  0x259dde0d90b1001f26bf42a70066078ef0402d4bcf8800998865bbc479f2fdeedd5a7fe3660c00732661e5fbde933f7f07f2bf04c66278668b886d6593ca45eeef3cd7fe4ccf9bff107ba539987cb87d6e0cbf76726afffafc119c308a7fc34ecb1fbdc2bc2223f283835d5f9beb2fc7dbe2955e7fe7ad1b77bcc3e559a7ac3e2fe3e9ddcf9ba5afcd873d610b1987600eca964e3d50d00e029501c37642eb407a3b18cc133a322c58cc0719e852c043c6607823ea238085f8029961d8821b85c5780661593a87c4dc41f5fb6ee5fe60c205abc130a00f10cc0b3bf16bfa400027900cc1f0cc233b4edd4ebad5e1143301c24c3fccc07193d84079b3574a01345c179c5f35ecf82b0d7ac221c57350cf10196c6ea3b741c62d0067f19351f8221c4f1958e3acf65ecb554fe22cb2740f9e1fb180c1602799a64e93f02d7c6610062b2a3f003de3060ac18fbdb7d471863d632f645018004b5cf386dec67a96e4923d7e779dd9470feb2498f03c5fef9acda8eda0e32a64e40b1baf3b076eb6fa09f007932d07449c13e0072749da1b15c09f0099ee8e8373ada98179c7b1a31ac7a8948da345e569e7b241237f16a901d5cce03e4b23cf31b65923392039f82d0f5e11bf97a3ea7ed28987c6d46b4e1d8bfc25e4379a894280d8e2c8090b63fa9e7d62dc219831581b9af8564c06bf02ba40f5716404b3cdd8f55f485cfb6933fdadbef6b6b07b7d1d173ebcebe373554b4359a81e58de6a5d2172d0266a3d3318cbdb7f39e398e4a59f0f5f27592cc60796119afa63f79d34f807f0f58bf5301d980d463a06e0cca0164d2d51f348ab7436c6d58fb7ef2e804142b3ce8118085b8085993db7d6ce3d2d7c5c0a5d0171d01f1d0131d01f3bffa6bf1cf7bf7d2dfaf0fdf572eba00e35311a9405292f77401c9e8f1ed47d3de5df77e36b275b678f4d5b5b671e7b08ff79e47d8fb127f0a46775a71d01f27d1c4bddd0472558f7bcab0eea9feaf577f8fbf7e8fcff2f7cff561e7dddfaff2bff2fe1e6ad8a7ce558b24937e23e205851965baf3f476fa1f6b5adbe80ef01639a8efda9a71f9bd62f8a2389ca9e61e4b3f43ed4c0796119af5201d5bcbb1ecbc23b40733fb9d21d4de4d4c091bfce7b4ce1e1487042d7537673f30fcfcc3eb947ad2dac307d716c3c1e62b5c0d8d94403c5cf3fbb8fb56ae0e2c6052a03854c0a5407037be756675911d713fa0162badad4b5d72ad7c79af5138566c6ffe3e01ed8c3f8d35eb615b428c92a74cf25cecf73d74435326618b9eb349717dd4c2575a3b56644448008faf6e692d7afbf136a7049fa49fbc79e9245816f12dc2e99fc59f6a7cd8f97986bd503aeb0927aee83b536ba9b3eaccd4a41480937ab6ba6e138e1ae7bdc7dd0eac3f3703c7226a9b9ce0fec1f148092207637809000661ba6e391107255cbb2
                else
                  0xd60e92e8167389a2b7f5d01ce84cfe8ba0389ff3fde700aea650678151074e9590b80d0886580684532c2df65c4333e5e5dafea37cf285970da5a38afa1690bc31671a24b58bc04c218176bcb5d7d7dffe35f84f78e904f68e91581604f70e92b84c21890bdb554dcc0ae4bf2c05727b960aad1d20aa11d2e610aac1d20cf20ba83a5cc5d7e57e68df8a580b80b400d9e15a819288eab9ff3fc37d1babfb41dba9bd3ffce56c99a2f304e602e11e7cc2a8f2b8c175074b98b8e45e0458826705e73c1c67945ca5fcc152fc387e8f98273017050acf7bde1d5df1caafe158fe54c3e72a340583288a802ae2262e8b0e151a03c194791788d016575f1579db532854d540006eb3c057e7191f5b3e7ea182881819bcb66cd798036af67a73798c81cc6ecc3628fa38215223042e86a2b8d9af340e8a3e81c0cadc38ac0b1c2ee171789580e45c6b6aaab9adb3828fbeda83d6b1c63efb5b475eb168d1b22ed1d7c9f35afa3c6b64b47ab467af58f8ac107ec3c562b8e101de15cd41f54af07df73fb4edebfbc565da38c3aed1c63de2b0b87df65db4e5f580e08c10f2f9c7afb33cae1862bcf2d9e579d32c180ef02e00ef03e00ef02600ef03677cbd901f14be7b289c798d3e03bc0582c44787fa9ac1dc28e5cc5c2afc74b98b855d0e9055b8e97317321d218c81c2a37e9bfb5718c06f3c60339e02e918202e91d28c752c2c7f0e807c003a4d9198fb9ebafb9fbda99d6554306b31d3744fc2a663e63a420bca098f80bca098d8aadb9cad3f274cb694f94fd9fdf17d8c0b1e138e07a501cefd44fab83a71e78e6183d280e77ea27d00a54073bc61f3ac27f4219aa4be02ac4128b006b4128702168ec250f8f89f2a9c3e06f2e75b3ac3c26bb3507b63769944b637659971780c0024361243bda24cf9269f02f66d2bac077e0b96488072580efc2702e200fbf2903fa3e7abf431f4fed0222c0efc0b05c53f8dda7e30f1f3c0efc07228cf5373550b1f202fb81389dbcf4f579775854ab3cdc761003cea67d0b72dcf47a84ff4220058bf4358d9fa9b59f470f59e5c3644dbbacfc9eeb3f25bd970b3f6718f0feda2395b99f5d6bec05a17eea68e50fd8f8b1476ea75fd21e3866898b656cada4080b21b2dbcee666359de7eec905ce9c674f1d757aa1655c965d9562def3d9d93de42269975131e05f8bddeb0000cfe1987e53c7b6da74f6b5f73cfec79569f29d2e1bbdadd608505600504e04b7dccc072783e013e6315e1edc403ee666df81d96057985e838e6ba67d9c933845cbb1a8bd75d723d63a9b9fa223e58b9fb9ea758d7530975324178e3b8ebee8b7e03e27e397fa2dc68be31f0eb1c7e1c7e1c49380e6b2cf41819232fc1daea474f3776957f42db17f3f991532ae01ecf30fa0da86b35668d7c60444446a65dd2494684948e7671983e3a2
            else
              if i < 58 then
                0x80086350be041a9c0483ee008acdd2755ba4e83eb7da77d7b52d5c020d4e0241f3804568f4dd5ed9ba09bd4b8d7a95f4c8e03864702caf4ef31950f9d39700356009036781158ca83f309e1831fd884103a40dbc605ed0228c6c08817340440da004480daa044037603889632a026811ba8a7f87e17ad92cac3037743ce347603bcce9977eda13ce47c4afa4c30e06388bb5ef3a1ae63d6ee7cdb9fea7e70f9fac83afdd735fabf7a59e74396902de45181c4389ceb973d4a5cc7b4d00173d4a112f9f4be9718dbc3a059a8eaba712ff4031b3e1bdd462312ecee3cccab81406273c2a03399e958e3f197b9e47079402a1c079d6ac079a029fcb2a0f28053980f3acb80f34053596e72dcedf6fa6a76050c478031005258031205239e0188028fcb7fd329736c4c40ad85f0637c06773dcc223cc0f9642201a4cf044fd84f02036a89821708783352033d803edf400b4603399e0d8146604063b023100d80427137059e5b190575cda5d97c47040570e86303b19fb37194e85701657744ce84b0279d1292478409cb00e4e0f36195baf798b1eeb3fb37918cfec4ef1ab7e7cec01f0773db87ffbbbdedf41afe9ef9e73dbabeac99c75b2efaa1db7b6b9c7eef7e65cff6eafdd115577fccb9f9a7aef8a67d11123a457d734d56665a183fe450ce6bdacea3dce8be7465679a3ed9928f1ae82e7eddcb564b6edfec689c73418ca10c8b34b0e77e4cfe234a9691e5f3ee542c78063f8d2d004500e26188bc2bd4ec47f66e34c393bc71a4bd7b5eafda4ebd40c0e8b668080b007008b342f3c3380380319a5416445f0745b3404058038007860201c6abb32a3a0d9a5620403929aba01c00ecd010364d331807002b016444f3404039cceccac4a98100e441644130740f3404059ceeb404078ad7bae7e7009a060383815be5b865330029c0ce00180c303fa94e1b8263a9fcf2e4161c870b2720d8e09831ec6a6d0c936b47baca660770039498eb03b801c2fd1e140770058052c0d8a6febbb881dc0164fd57a99f8dad1602c12d7eb6aa66840f964206cb2153368f2649db572a3ac3b7a9d3de43c9b53be4f245e6ff9c00cd890d51e5ee1c8f8baceb3796d2122c7570e4f6d4f1e67a579f28bd2128d0a340f8e46c97bad6b5ac258f14c5078a0fb2c07eaaf330c0599db571e95e5999e946599a015f9261bf602e6b58cb66613d1acb1e8c658e05b162df2bb7a140360a0bc02803ca2b567b25168b011b4403a995d7302d305c170303c7535d8d54061cd1702d302842170303c0a94028420aef02992170283349eafc04d09d103a9c09d003a8c172f132133450de62e00073b810f80000a7310a4609d6e6aea000721818000291c8c7dcd5000387c000386c000385c1a8ed1b6bf59742f2c3d03a7f854dda3b2c667f80f2e81609886409866400e08e9240
              else
                if i < 59 then
                  0x575760201cc8c0807065cfc51cc832db41f5b2a60040b9dd27d508a657ced7352bf09b00e203df0e257e053a1c407be1c413521c4afc5d993009130190b9300902e5009130410b809a046816c869014e86904cf86904d706904d206904d086904cc8692bf0acb0121704d004c94d143e1672c1671c198706c095d5e7be98ad3ce90f9d06544abc0382b8e255732f00e0ad33e86542e380485edae82b8c0485c72dce762abcb98ba0797832a170e0242ee05e3012188a052a4c23da84cacc6eff0c635e1aff5da8f8460793c193fae9d75f67c5fe701fb0090f8260505e0487f0d0ec7c07387b801ab40821f02c1eae25f1f78804c3e0b8dc906b9e7f3a23e0583e05912e29a2a1302e5009056b80905c20090beb9809a616ea87d6803382ceb78caebae4f77de262a3ea1300d003e19befbd62618be9ac4340723a995b68bf773db971ed5b04c76318caeae0d8a0920ee70a2d6c15d40c4cf00ab96e107582163c2fe01b44000ec0170506e0140260505e00f3df0141180d59dab3c0463188075d7306349873075b275c507375cec680d0e86668067013263d07a06d0f4880e665455173c20219558e4c1194f5b5b99563acffd9100cc3a10ca49925b76eb96311f5cdc980f0981f3bb456ff2743f9bc737e6b1bb98980b00f54f70652602c59bf6b3827000c1e00d281614dca5800fa4aee4c0784c0984c0988559bacb6e39439ba572bbca987bfb7c07800b26de6595d01e002ceebbafa1c07800f2b2d3cbbc95be70082f9c51c981b0982316377a1639b95dae73a41475e52df93016130162cb6e394a6e4c038b1bbca9c76a9c0223de318782f80839892c0033010d725c98270983f09853072c72cca820be02126013a8980213c596d8bd48fe2cad2c72cd4e93b2fdc8f2601cea604c078de56377a3a4c038b2b64c038b2b6900819804c0b861b5dc66eb2aa4c039dda3ca6f54e01acee4c0784c078b96b1bbd65b64c038b2b6801f3ada841a2e026e9c6f019a632bae764faf421c27d8630e56e9b568f92d63adbfeeb3d7fa636b9fa034c182ce81e6ac96f6b99a3ad3adad58239821ba8b5b5cd006ec13006ec1734eb5912c9cccaea02687b287a343ad8a1e61c03d5c0333746c07a2380e3b987da982f7006273515a27f41305ef00c1e05ee80c166b6e61e6df3307daa7f81b4600da803234406aea78d2dc7e5945faeb9b7910dfe203c234d1335d0cb0111e7ae21e34ce2942ab9efe800670006304a31430013f07cc5fe907af355f008d336cd79c7e4f1fd07f675d6b9ad5b175ad6b9845a687413349a181fae619e7d111e70200042533d8d3f665fee7a44423702b023702b261a3a3a885f481144b3babc328ef1d3658cba88cb8f3d4d655c0bda04560fea022b03560090368011036781159ca836a8115836740483eb00883e4808ade1907c
                else
                  0xa303cd7bd5fbf0a88a8ffdcbfe5fabfe11d5923d5faa1d605d50d75d75f7e022e9ac6a9ad17fd5ff4bfe9a8b08418102b00038a5b76dba40400455ebd7408073aeabdd5b555fc716e2b68f10203c95fbd6def88abf162c26d43c85abf884db0790bf9d6e7a02354cc9e13ac0b4580bfc419a866aa266a1bc685813ba0b3980081803ee7f88d9b07cb014766ae3007de80843e03036a15e07ee956036300fee035f00fe61ace0fe224cb12ace19c1b0203e78096803e580bfc03e3812135c3080e700f6618170013cb0170013c700533784300fb3b8fc601fc01e0c44595656cfbc60fa501d7c17ba4ecb3b5118c01ecc9f90f4fd75d33d72d83adaddffb6f7c2d642db50d86b1eba7b10c475c4b3cc59ebf7b92d7d61148b2acb04eb825be4c31e3baf1d78eb80f9ef81d01ef77e1f8437582076c438076c47961e3b18e00006531236b5a796764fbfaf3d170810d7d1d6c0a278982b87cb5838b99e0fad697c6a0a479e8b5b5252fc0db583e10c3e44c1c55cf34beafd1fcd9f6bed56c9c5fac4a3b81050acf592da8d45896400b610b605a941796029cc18c2029cc04fb23c1abe4c7bd30fb4c2247a243840efd2501c1b3b62f7e8fd1abf791101610a30b86930e036b6b60db5b5b5b6b5e71e530eb1d5c45eb6884436b5b588d5c46ac3e7195d73504462dc270deb40603ed40281169c01c0a278ce078e13c17e036ce4f82ad00b9f1d09cb41d563dba96c61f390abd02ddc8f49c7d1e160876dad614816b603c709e045a9c1f023d44702155605a18dd60bae059d85f93c7e4f3908f50ec0c76e7ad65905d702c5c18b64ec4ee63e6830ff5874c7acbe436d40a382302aa80adf017a5a24f49ac60a2b9e028e13ceb7dfb2d51dbe80dc0464cd2b3ff820d4f80e202be16535d3459e8a3ab878a051c0b8051c058051c0b8df5bedc3848c72f028e03c37ec5e4c782ab80a3302a880a2f1c6d2bcc6d1eb5fbf856b89cca43e01d607cefa9db1bb0fef8be4208818ff8ddd7f32ebc6efb29748f0c583da99dfb725928c06ec2722b5fbfb9234f982a72f01bb01ce8ce54dd6d4cae8002f064d702a8118a83d891b4421abb156063bb0155231fd93842202000379d4ed02c18d511200d0a8078a80991aa442404b940f385778771aa9dbef6376af247afcd2fe339a2999e83bea8258b2cf1a8bc212e08f99bffd6ead7ef78d923e5e7de0b6a17f45e4ebce859beb7d6f6f5f9a5fddf5404c5406ca42d7c3fcbd6abeb7b2a00e7bea8078034a039dab2f40694070a5800f8105f01501b1501f27d7cf6d4103f02006d6d1500b1501306577af5bd950073aaca9c2b804080723130100e0cb38100e0cb3db54d0cc090bc090ec30104622b34371d3a364cf8bfa84e25530201c64f50204c18a118c17f90acaa7060207c1ba32bb2c8d893f1b153f2ac7a0100e
        else
          if i < 66 then
            if i < 63 then
              if i < 61 then
                0x39180202c1cb08102e752a846858ff2f0206c0202c9708e586017df12f10211c6e0ac2a6efccb5af9a64f6e04cee5bbfa1cb34631545cc4f30100e1b43d7e8c62781016258563be68e8c04058680202c429bccb49956964f170204ca94df9af2ebd3934858ffc936a2b6acfd274915a57d6d59f8d269af24c93886f0e8d789611058f46e4793b886f053710de804058825a365b14856fff40c6cb7de804582c3796be5e458a94de8500811962d22e4fc0ff9af49712c32c6f008e3b18a0204b7de9117c40033239af884a95bff8e993f2599072cadf55d7a4d35afa28493de2d82462d15621d896bd25bef40134264c13b305c264813ab026c813a705c0b643c826c43c95fb309d404e2c09d504e1c09d304e0c57303df0f257e05b21e4053a1e4afc2a040c912be76291daa3bbe1f02e401927eb77d9674ffa7be05c80322fdbf78f8ce575cc46e0188bf0757070b72039176c3a163e6eb6aa86f808e6a03087b807080783306099e193b6abb3bf65685f395d08d88de6add186a2540125123f74880578227c923d05f6d58b6d55d63f7082a0fe20980fe2118af6d6daf7cbef58b46a88890aeb9985c0b643c80a743c8269c3c95f84d58790b857b8fe2bcc2bfc0f9302e280f8f15b7357e135e1e4134a1e42e07b40395d7975eafc21f583ef5b57076800e162a6029d0f205ab0f257eba37af5eb4affd2173edc689c6a537abff3b5302ecf18166780f9c3ca8bfe05ca059c5ffcc81f9011190110a1bda95ff0880164d0ded4affb4b5ff481e4ad7f817280e354702e501c8ada59ffe1d7c07ce1e545ff02e504c2fafe2d7ff8bff007e404464044d4affc7a31ec3924ffe3ed5d63015181102ec81c461481100e101c3601f38792bf03b503c03b504c09c20f21741703f20223202280b80ed40b1028076a038891ad8caf30061c05d929c05de28c545604072453c86e0a99022f4515fdb53025d88e6ae69463b41b07bed5da8562973bb2bb5b182a600882a5c08bcafd509b30f2099d0f21705de37c5416ac3c95f8a8de787fbc741613721e4137e1e549170a800222702b1c1562ac56dea1d16af8d245c3e3445c5e0102f000016537a1631affe54e003a985c622fe759505aa0f21729022099c0f2099b0f209c50f257ee7b0220ce225209940f2177b022290223b51c15018ecf02aa678663c1702bffc02b100ea20a99e366bf508038e0a80c8e78270c3c826f03c95f990112e75ff4c81269ef7a29a844b14a335020196cf043cbcaffc07b522018fcf6b3caffc1100c7e7806d52f22aff557e5cbffad79f53f30d5fabe2afe22f5f74abfe1154261a75cd7eaa845d5cd78ebc30106f4aa1d4c202980aa40b590361d08606a68aa890741581a9a2a8ebcc3c8f64fff8abf36a65403e17d5101557e2f099000806a1a84cdd58b84de8792bf17d7518
              else
                if i < 62 then
                  0x41858fe030de1ae1fc214d2209714d7c62a505b2472aebd35e01996b5f2e2bec62411586241824ebafa0feef801fe44b5f1dc8f6e1bd06bc27a002d312c574d26be02281d42ebd88df108ac31280800e600fed8e249d75e14d7a6bc004f12a9b563ea98b87f6e61dbc7536e25826bd130ea289a03d91ec1baac6109edd7c5325f787731b42ebd7c735e85ca68a1b518e9874cd148b189bec966d41b465404d817d4734aa3b7a94de96013408db67fdba1bf455004d34e582d3026190cc534e5995ae588488b2d23811b61cb1ea18271344400988c89a2a066990cac6295fa3ebb47a4b8c61d18e9316073420d1702983c2503c2793c202993c24f3c201903c201a93c202db3c227a47b78aa72364d1130a043fe232c6c94b408cfa05801341b2e2dc47b749262917c4d3888011940e5855e96013408d83096ad5bdbe32dcf857c3ab4a048cb0ee7f74df2c21695fe896bc3b30cf7cc47840e4163d3bcc6ed5fbf36357e5dc67be623c14026d2199332b10a9621a945bbc78a301808bf08f104742e8dd1dbf6340c0614a58d3e352ada38ad33e2c5e1558fd6e7e960907c302d30161a0d1432a89af444008e60dc84333243332a4f245f18c42a58f4a9bc30dc138121b86090ac301f219913cc492c964d9d285d2655b81b0c2e4f0905c3418d132a832da065ebafaebd029df9ef8802457195fc29bc35d7975e05d7c6a34d7c62c00124656289d728d38c6c00124001c4d238514013408d48ee8bd85d5eaa0bfb4d5f68248bdb3faded5357b575f0069837d5d358d060469152189c0f281a9e19280293152815ed152189d0f20aee8ede2c0268000115906bed64881498a94059dab78e955b009a046819b60536105b897b9cfdfd9fbe3cd7ec2ed5bc469c7a5b0b82da9412194101f294113fbf2ffbe7e1d16e13c28b816b9392193900c793913c077c1880010804d01df07200022464c97bc5e026811a066821a0a6d818db039a99f1fbc5fbedd35f6174deff13cd781f211104dc11113caa6fa0ff41fecaf5f3efe48be389e21be2026a2462891b011a066c5010db029a05260c435f60537a0bc924924c610c6ca2af8a463605b06cf8986ce450d9f13b0be2754f13ea45bd00c8360b58122885d7a25a2026811ba32b1d2b117611624f1627a1624316202da16227c4d1574654080f104aaea8b88bb08b1278b13d0b1218b1016d0b113ccac7592e2a8e5c4264058826b058a2135a2c518c45c08bb10c589df6ebfb52c7f8800de24400631df8800ae2195f7f1d6275c3fe275d7e4b64caa58fe6aebc5ab9af56282f17c475eaf77e24faebe90de25a41824631df0201c17c96040582eef8b31808070c0403860201cc74081b05c4b4483044b32a6d0b93e261731a2a810f61816d8e5d4b001cb000e07fc437cbcd3009a76fefc0cd64c10dd6a28831c22
                else
                  0x860028a4712ebe3dde70ec4b2ffbdf2c4be9271f5b67f258aad7c5c0a69409b5408079d4089e70124dee849dcd63b7cb5fa2938092629bdb12adffdaa9430a4404936a8136a81327a1e9dd8d478a56bc19e60527e6bc4007f70072c3f5dfbf1df2a6fcf8ee3d04db09201880926f978e8fa4254bfc963d04db0928a40a448492b56f309f0a3978509822f8ace03b412402e05aea049ea04f4a0403d4a04031ea044f07ea0928c3c00e9e000ed0491872c7e14bf1cb152c7f16803f23a01aac017c105c0f3ef694076824a5ed891fc6bd06a39008201f6024ac03d4a051aa64f178c63601ea5028896d891fe001970019322d1c4f4d95d89789ea2601ea5025472ea98bc49e36fa01da092aa709afc0fe2e369876c5aa730ee61de7f426dd4090a9af4f6a98fac7d5ffd70fecf8fbfa755f7eadad6b0baa6162eda1dbea31b54b19660eda2ac631aebc9f113cf092b55327ab4858ff49d6be24f8eb1d8eb938887558eaccf01feb3486f67a6beccf88ce9d9711faef6b5fa9a64f8296a9ea26a0ffa17278248fe2edfee3bcdb9bbffe9df1cba0ff5d781d80495bea81d804901d8049455d7651701a501c6d793e7942e3aae811bc31be5fad2a9af48c629600a07f6f7cc6ec2d0108916428dd1dbfbfe7a93455b3146e8ede31d4a0af308145804dacd6bd0d2c89f2e0268c42929462613975b47afc9d930135535808d0336c18544b064c365f4756c3f551fa883f6a5b40ba823900c823900d4a3913d411c814db27a392bd35f116c7cd2ab5bc6c601a9472278af40590afc00dee0031a011642840ff628411646240ff60793810107346558b0f50c64541657c659e1032aaa463d2c051b45b0ba8239014ca3927a39016da3913f46d41b465430a89608986c3d8301e309e683b0af78ef25f5303d543ff6ed5ea47bd8760b014547a825ef9ce3daa61a3d03faf763d91f7a0420b6817029847250472794724f47201a947227859a286e16aded02e05b08e407c08e4034e8e405be8e44f6ca97fbde97bdefd9fa1caa8550ab1b1816040b2713dfc0b4c866404518161e4469c6016040afb016040af733e52baf488d43fc52da153415da279e613fce1d8be16d1630c1a3269868d1b3433e43dac3e82760a6f4b1951c3478d2b374d2aba0f9a96a5d40bb0a3900c7a3913da51cb0f9a96a51d73c0bb0a393d23921a3900c7a3913de91c816332c3ebd5c2a5c96d4d4b5d780c7a3913d0d1c90d1c81df000186c80a1a3954a4fc755a29bd343193c0006f72a9eab5f112d5f2f801df0190c01df01b3c8c4f35f1da6a9d75f15d7c415f9af57a016ba3900d3a3930a393d23921a3900c7a39016d23913ea5174279bb962efbf1dba6b4ac463a3979eb3c0b81f323913e10385cb7c4ea51703e547227cedf491a82cc629dcb17476e6b7d5840085212b87f6b247f
            else
              if i < 64 then
                0x4004c8550880944bda08a70b204df2520001c215442f009a0868404d07e40420011216b9062178023219a1462007e40521322202452f5804d001f215432f026f9110775f028304048a5e02462f0cf78ccc86921c0c1112397804d0236ddcce48928807033df11e172ebeadd223d6043414d002472f009a448e5e8c4f2a6f5722472f37fddcfdbf78c2ff18d80024b13efc970ff1ff22ec33820c5113a1132f06221b009a046819a086c029b6000b03e40d102d125104698b09dc8c1437b7b455f00026c2009a086851be08ec06c36a00d1d6ac656003d8f79b7ff8f7897001b07592ea31e8180b0d4700024993d326130987415c4e4b10ecc026aa610ed53314ca864e21d887621df6512894640290890107ea1220a0a5b0912a18158fa8088d38f29a0834749023712918448b17c7c1c07644881431898abaa8c0048a47df52ea301d9122001220b0b814c2c9282c93cac927ac900d52c913c67592c43b0d1c4bb188a0f140240f140655afb180b7d58a83fd4a2193f4c914de6eb5b0e51edec5f6c914de029181e4a80d3ab12213c5e28914417b0404d0337411ca06410cecbe423941082deb6aa90ff57c760b72a8969011582026b14de9613be0220aa688535e1b026b029028f4ea53b56e2e86a644f04d903217d735d7a1a9913c651c0caf27c4c167c5563f95bbbf56f00104d606204d6072e11e690806013640c813640cb0b95378bc4ef030a12293e11f13137bf000320013408d54c5d7c0237cd336e60d8691d130091601345c16e940816ed409e94094940807a54089f630c9833b985264248d6544b12c650001cec5513cb0b0b81f4a813d28100f4a8113c0a7940aab1f33a129209217987625d64419317c068f079d9d01c7e0d47ce22bf1a01e95021288092efadeea02c00586fb0127a308015b609cf0490801c660082462f80c3e0cddaf816de0801c3e3c024ae4baf80c0e63a2b8ebefd992c7d71c40ef17deb27e8f5691036c04d44fc03c574c6e2ec14571d54575a5436714855bdbf08a837f74654367e2aff4155c4063040c700f155b041af00f14065b0173bbe0a034a05ab802e0b74a040b76a0407d2a040322a04f4a04a4a0405c2a0403d2a0407cca044f02340cd0437552c64ecc961ba2e05baa044f0500ed53ad44d6e4ea7e86ad0aa2404588a634befe013b024aa5aebc063d4089e031ea04af2782441021012313ca02760490276049575e912ebce02492c86a044fa94df8eaa0a68ae2879690000733062087c8636880a3921de499507345e1c98b56ea4caf4a6f06782ce74055f80dcceb48d3851a62c4e382482d8e9d01536012696676adf402956c9dbefc437cbc1478187b59fab7000198c01768c4cfa003fc8f8ef30efaab1fc1465801c6204d63c72c8fc2163f8543ff7d6f6df77f1d06978ec774346b0cb0ebc015
              else
                if i < 65 then
                  0x1a33be3e47edc2b8130064c0063c086fc4c797dcb429bcd54e3a09b262e4203992c9e899080e778771612199102ce1ac0919c02ce22c0921c215ac0059c30b2101c8f1e8c420595c8e5eaa98bc49e1285862106c0e993cb5e38e262101c4d1884170bc65cbd8e26ad7e89e689090e117bc3baca03f87ec1f58537f78ee491c079df0aa92c7149e37c91bc5cd83c62a982829bfa1dc21bd2c0f1011bd6d8f480912c31080e7787709081e1080e3523d4aaf89083e0a37ac79f25e78ed5f4d7a6626210bc1bb346f969bc4bc9660ea6be0d157ce01340a6dec949ec89e0536f65de0722392f580a6dec949ec80b71ec89e00124a2685e6c7b2617b202dc7b227800491640a182080024944d080624d0bca9854ecbc0132aa86c1dae1c4001c43e860e0613c903264c43b032a0668b814dbd9363d930bd902dbbd913f4037ef64a4f644f050a205222f021a106849a1c6909a686bbcd99a63fd1f9e602860d22234260cc21f02d9cf856c0a1a40a6a5e01343606b1052f0d3021f606413b0d202860d201883320189332f585c0a1830888d8bc120786595b2620586586655202cba3f427f749d1ededcffbf811840b20e240620c4888ecbcb6f7ec2c524141480ad8148001880018b12aff5854f0bc05201786d03c583e40187dd006da078b02cd075632a02680620101da3020f69ad3f7836306c337c1981de00a42f000a20e46af6f818675a8b0f209de8c107e130207e1302627621dfa04f28eb03bb814843d47482643b1953b0a2153e2f011a6d41b46540e94071272c65848be00e94072bb67540e940715d44500cd8078804206c00a206ee0a201c9052406c01d203a502c06ee1d2407881d28b78075010814148ec2880750288007480074855088090cbc2e132aee40536ee4037eee4d8ee4c2ee4a4ee40b6eee44f5740111ef3097001b627b2c63587485e27f22240fa85841019073210c206207d42c212cb2c209d8310aa017804d051c2f016db8913c0026b452a9a3bf60aa026811a066aa098a2e4098a2e41804c717204c7172aa60caf47df957c42c2e0530e24f2e240354e244fd40183632a6fc21e3ee87cf40c098a284098e2841919bbd506d2506d202e06d202e06d2007ac04df262000132153b2f0161bd617f47cddaf0c0c000245fd30487d6ec3b6f3eed1f185de5b4816e1b489e0026562f57180099011f178004cac32763f62100132223f2f182705b485c5500bd8e8fd0011c28ed241cc5ca5fd0013201882620189262f17f5aa6f1f47d301e4a0978076efdefd3cfeaf0ebe8bfad6086f1f7c605404d03b223c03b20d2138826208e152208009901d907102688990470a990413444c816d9b49bfa0b6cda40f604c40f604c480a397b89a26ae07641b811741e409a22640f904c40b44a8410b34229c30aadec11742240b44aa4100c3
                else
                  0xd86181951c98ca8182155621111034e0134c19d60c425835d80c1e02e144b2ca74e3a15408d0334c086984aa10b04157c2792f258ce4b302ae5b07364b0fcc052087f70312a39319577e7954cc511e78f7e90223c181550fcb062cfdb8443a3edc447f6914b262fd79d81871d9f3c53ff1e1f13eef84aa1fb00a410ff8062d024f9e107ce8310dd8566dd2bcb051cbf7f0093e7a5993667b9364b309745812fbd71f92d21502d349200887e93977e669aa156e100c738f7e3a1316e2d930087435e70b80d380c092780c0913c3ec410bc2312285ac0c3412287dc5ef857c1725f27df02ff25808c3891162ee780b51f08074ce70b1db006e4073b3ca0f84a0f840964024037203af9e029e7c2586d95cfce839080ede506daf8410de2bf73c99ffb3e550021c16fb001fc0c0124cc87ff0420b3603959e11ac35869af5868a981e4444852e454806e407573c0f222654501ff321d841e4334403a58011382c44203a39e08a490a169797be5ba7ba73d33e304b20129973af3c96579db2d2d2dccd2c159312db6cf1dd64c6588c51910d5d80e15317c0ba83e127be100d4be113e3592e0c1980025ad19512f32b68f96fc55e59392d6d1c4b0ae45de5f093df080641f0806a9f0806a5f089e11482181213861c77408471de238ee811480791a44cc8657be330962f85ede656ff0cf2d07fbe384ab1e3fe7c3cf1dd0c298bd501dee315b22f56077583961308db0ec08db0fc12c15df54c23df6fab56f6fc685d1762a84c653db8e55e612c06c40483478ccfef8e3572038b68eb18718c908219c96af41702987c2507c2797c24f7c202d47c201907c201a97c202db7c227801b62262e89d4a00638036202489f7bb4544c8a2f05f0ff3a4e49c5b98f41e1df8ff1c4183a8a8259009044e0c17146933f450e8fac2b7f8fc2d7e5e93aa46dd13648bc5c16d5f080f95f089e1d886a45537d07f57c5205ee064b445491bc5a274977cc2d43fadac4bff6cb6703fa4b864cb3d4bd979537c7ca74eb2ce8fe44b0b0120b0124963c0fa7012ac37d21bd04be97a1fc4b429bd35f001fac0258ea48be453e9e0b64f8435f8e8d43846674e312dcedc32a804b58e8a9bf1d8d0d0df9af98e3d8ad86f1afc76023ba2b8e0a2e84f05b37c227a250d5cd3b5b72b70b0125e4794e98d3140932754746d78a963f82480e2a6d248b64db85f93f12b1feade76f6f8726a897d287b7d00f9f7a57b741af408401b1012491dc9e9c058092489e4153880fe5d7a4826554de5af8ac37c627853780d880936247f8c6851bf10de901602416025181a1bc608adfe305afc402dc2f8dc639133717e44c42038b6cedc59862103caf2c65e3a2c0b39230251f084071bf2bbe2e0b62f844f01bf7c2797c201917c202dd7c205b17c227849b6016731604b0e04bae18843b1699db1dc0
          else
            if i < 69 then
              if i < 67 then
                0x605c06a0066480fa8066480b7c066489e034e0332421ec884efc389f1fb6d126c1a4e5f90801d60a6f106001c6034786901540693bf60bbb0d217b1232068f0d202a80d2305dc06918c0d1a1a43550be53c6ec62705367cbb19ccc505c0b60066480f800664806a006648069c066480fa8066480b7c0664816cc066489e0c681dc851183a8078935a270a1fca3c41d3e3c5dd76b4600aa0348d3a297eb2e17029a019926d019922781dc8591820d0cb60d206910d2d7807f6caae888d1e161bf41d7ec4f5bb6caae007720653d34514dd0423574b7296c670bdf60f013605db4064c89f8501360573a6b6f624998ad7ca9c0b816b00c89016a80c8900f380c8913c08d0337358b6005e4533ff9ff5fdd30a449e9af2388d68c491fe7a52a58ff10a4423068e155e4f42ebd228b49444d54de8026c0e627eb1ce6472eb4b4df4858ff1697c29be2812a963fcb81fc80903889581c44ac07f2025607112019a112b0bb600c6113db0063089e0e1656013414d06341cd0a3444dd4125844804d545a692cb5e0234125c24833b440b41304858b2dec4b050995001029a716f561800810fd28c6ceec9e35acde8f6d67eef82a092e1242526265a1707042038205203820620009273102b017d83101c10310141881398815833b12cb946d1ebc8066b84977a092e12419db543e23bd0405b4066d8371424a0325880f85119f0a31fa25ee4b1cbb67a8a982ffc10951c98caa40017c821442206837f818b41b680a46ed3d68ca8cc8026048963c27889601f0ac3891237cbcf89a6188ba25e4b8842164fc160cea06273102b39881583071045fe992602aa0520009201c9102b2a1d0e0e4050620560cecd92c4f7ccc950be81020cc2102e09c33b0cec33b62b14790083821015502908d604101550310004900d888100e48815bc0e08405f60a405540a405f60c407040c405540c400124001240362204e62040392205617700f300c5900d400c593600c59014c80c5913fbb476f4c0d4c08407221c5600dd3022d06ea0091836cc08b4034e030e43ffe9af74505dda32a0e185661018620ff40b20fe40b2700cd059580e4428ac03341440722145603910a2b0141851398515950137c609e83c1fb214419fa0641fb4145a00022000220a743fc02895019a0a209d07f78512479611ea750274c989625896ef8b019a0a216fa8cfff968a8b745476e156faf06c0506144e614561701bf01852610185202d401852520185227811ae302a1f60124144432ba029008c30a453a3699397e8ca8258841025884102588410494e0dd16ab17c3127c36812c02092c670c4a70c1f44105e0905c3025804107f684107c2841788a450bdf08212e30646cb1927aedfb19274fe5d6342c4a5694b2621d8604b0082d4f20f1d0b8ba7af718ebbe87d195028308273082b009a0c6
              else
                if i < 68 then
                  0x17fdbbec3b44d9130ea058bf56d1dcdfaea0385e3c2c3a8165638c0b816b00d21014f00d2100f380d2113d5e0d2830554c380b12350ff1487505c91a245fff4b05c08bc0724b0ac47501ce4845e03e2583623a83e039bdfd046fa2c7a94df1483034a0c12bed3658abf7121f06203c9e0342417a62a596e17a22a417a02a5548b80d500d0913dc170a0a41d5c4c409222a462315205d205228f0b1491b667e0ba40a4109fd0521b667f898385d40068493c068480b500684806a8068489f60911c3027f84e001f600fa8a11824430c134c0340405bc03404137c034042e03ea2846119d23209c901a0202de01a02176d279fee46026800d500d0104e300d01027f90e3627019001a0209c701a020ed1e9ea3f133e20703e801a0203e801a0203e801a0217ec0ec1aaa15c6c817b0a10da9bf8d07817b0a1017b0a122699ea75ee64b5cbc6ab01f046440886a9c0c843c80883f700895fa41f2a1c6aa40716377881cb587db0112b818331050951f50fd4ce8542ab8778971077917909e89812a462444624405708b80570899154853354c400f72354a26170b84cc00cf100d300cf104d000cf12780cf100f500cf113c0ae0c33a5ea7a99140bd8488cae17b88cfe3b96f89e2789d4a2e07d2033c40322033c407cc033c44f724b247f64c14adc3b529bea1fd5c078489aa6f64d9dc4c5bb1417deaf10491fc2610de607048c4880ae09702035e2440570298101af12201af12216a808c0017c08f622c0918911189145a9808f620c0e2781fe69e21be5d5c06bc4890b0df2f6c37a40406bc48aa9846b80c59046b80c611a5c7458ff10aa60d6c4652e035e244035e2445d7847b0df10bad4558fe3d31086fd3a638c1756205a099a019c20996019c2170dfc6ccf682eb8408c27c4bf9ed0ac3029381a1840b40350033841394033842e2d36a79e148d062706e6ace59555f036d55b03a02f510232a1d42424174620405ea204256c8484f21ddbe1f1993e0491102338325c40ac002041de60641de8064eb0af801107405f2205a15f716708410192391d60817a8810246081185c069806709e4067089e851c7e753ddeb0b81f500ce113cc05ea2046048c1023009a2e053c033844feed9dceb0c4c821043ffc0cbc60baa10201af102d019aaea1fb604410137c9000b72033242e355c5f83556ad82f0303430696804d03011a03ea1a4605b90199217aeb5946671f6247f6fe3b4fee9c7970180b54066480b78066485c0cd1483ac035403324355a1840114018dc70c1ffee4140188c17e2071f50f5f9420c0d061a405f21a5a11a613c15b915c30b817000cc913c007700b800664832983480fec34a6c1f33890015c01f50d232272f7e429e802eda033244f02f40d2620f620f2f463f7f1d700602f90d2d0a5e9d600fa869182edc3480ee424a7b47043
                else
                  0x6a18cb590f7bffbe71f5a706e56f9e7cf5b0df54e9593c9e5d7f93ddd7809a3d41ef808d8ef1df92a6ff00f78910e91102fb911685c0f8406b880f8806b88079806b889e3a0e43a12403de125a1701e601ae22784e68096807b820807b84882b2848951701e601ae227809a046e817182082b18248176c2482b34488177448807bc4883a5094b415c212405e844417fa444a8e8390e84102f500d26054103902e484102f509102e484103489116bce0b9b2220a890820ac71220cb722205033410d12c015f0741c87420817a0064302bec063f2203de2440bd02440a6857e89105f89116bceb119111191102876782b4c48832448882fdc88b40bbe2440bc4245648c54f33c15ba24417f6445a0ad20920ad412208b15f236222afb06a97309c2ec488b41d05f4222afa0c6e85261cb979e55e91485da9114bd83e16222162220bb42220bb3222b065e911349ee0cb7685eb19f1e8e3d1e561c00d70924992685e945e35783243574344aa5bdbf6571dbebbcc40e5e171d80bb22220bb022205f4222b0543041474150a105154080b12158982fbc88b415ca24415b2244176c4440bbe24415aa2451162c72e20bc424415b62456f3b51703e101ae203e201ae201e601ae202d701ae227839a10685670912a03de24415ac1240be6444a80f789102fb9116824d123488de61784424605c606205db07205dd1029e31dba44adc92699648bfceb0574039057388163b309f1d0bc6042b4b87c15060c417160e417222051e8c63eb3b50533263b701ee02201ee1b2547408b403801443a345a01ee0a25426780694824230c092232460dca012ad61bd00241b6c0249186490c906428c92a03cc034a40b78034a44fb066d04e06fd80938c0be6324ab600d29076d02108c70293b4026ea210e03c58210203c39e7064b0c158006081ae4a481ae4a4830076700bd060823e437246c95fe2de013923aad7f8d5c05e0afbc76345cb7ef7467c95ff576b138f47a4f82e2318205ef18205ef1821618277f935e3f14ffc5fd00b1b2df69c394fffb0e9c3a78a483a88a4abc76a4ffe3c0d6a031e40d6a032042c30411940383e295f8e9846500e7bfdb9bceb0b80d380d212800d2113c240480758088c2ef2034844f0018206b6292807118c14505fceb02460c11804d02345c0a78069089e0320034841b6e0315831300a4110800187cf180bd06095033410d063407d46080aa0608c05bc034840b68034842e034c0348403220348405ba034844f092cc0952c30af11063a80e4f4a615d4070571c4aae60bc81827505c0bd218202c728c0061ccc98246b20573c8b2b3144cc2e0b5e034840b6003484034c0348403220348405ba0348407c8034844f47501c9ed1e2dff70b02eda034844f0930c30bc51026a006908079c0690a24f02a8182305e38c13a83e05e78c1
            else
              if i < 70 then
                0x7edd30ff6c7dd360fba73dbd87e2e07bc0372413460372405ac03724da0372403ce037244f0ec62a214962a29ccc6dc37848729ef99e980b80b18272788e4f44f72cbc2f2818a016302e7631f4de91278b93e28058c0384f27c500b1807231835b55404dd015185100e016106c1169076b0264f2d67d6179204cf009beec625910feb6a0e06560334463410bc09c40840776179604344c1b22204b11febfcf01ab82a382895109f4b2f40962002357cafc00a6dad6d42f8144641440e099620048dc5962b5a66b8b5ad68000403c0b5803aaa2e07bc037040b580370405340370405aa037044f02a30a2000a2848b67fa7ff6313c0599fe9ffd8cf70fc02fb4f4822e037e037040322037044f0ab30a20aaf0a208b80df80dc100c880dc113c2be470827d8288171c288171c288627189c2b9860d11cb23dbeb9ff40a8e3f23d2f947773ee911990e0ac401603581440358144c51ab0302169e0d219e70e2e962235341e4011705af01b8205b001b8201bf01b82019101b8205b801b8227a900dc162b2d78782a5428abcfdfab22ea40370403200370403d2037044f7054b0510c4d80c0948fbd26835420304502ea40370405c20370403d2037044f9e27b315bc617c23b6f86cff7c5d4806e080b7006e089e3e8561101e06341cd0002dc60f15d70f1580013e793ab0870ad588600ee88e098e6404e000dc113c4c4f223a27ae9e611fffd3d24e7ad936fafbf751ee2bae599758aa7148a432563ffbe90011ab9873af6fffd37f81c05c2037044f070bc1fa841599ea245bddff5de73adaf63f740e7fb3d5f74fc1dd3f0fe7c0e09c401b828fe562c004dd80dc10bd91c81bbd64cc6d3ae284ff33e2ef5b50be0511905100f400dc113c1da701deb2cd80370405320370403d0037044f03f947cb048eded66b91e8b80f400dc113c57a8f72739afef2e6723ad78f67a6f8b363b151f346f1ea65bd118bf806a006e09b006e080a6406e080f8c06e089eeb4054d0513d851667330c18009ef1a60cb261b1168adea2625214510728c004bc883fc80c5e0ae800c5622761701a801b8205ac01b826c01b8201e801b8203e301b8227be05119051016e00dc1607f2c0bcf0394e58523ac3aebe102535f01285d7a0463c037a3d96702da00dc166bfc21f06296c649b733bbb48e8c974bc063c06e089f02bd20b92f81e0fff9979f2f997d0e01bd03c448a459ec288a428bbc8bb070909e317059567cb014d00dc13600dc13080dc12900dc104dd00dc113e8a3d7a175f1118f6b5e9e324ed09ef59335fcf4b414ac591ffc1fe28dfeee59fb9678d87b258b273df7ac2fe46f89afb4636873d8511485122224225132b9a0ffd120130c2163fb266a6f64c2894484d532537f0610de5d7490bd85114851224153174465e5c25bac530952b7fe01b6aa9804d148e
              else
                if i < 71 then
                  0x10370279c0e931bc309072c66f5c8cdd32803104780312459e0f795dc06100b006100b3132fa70358801f050760055386100e086100e0861054d86114026557380c200e514a5a4044061007383297e8805ca9816b806e88268806e885c2bc83482bb03482f94388c2e13680374407c40374407bc037444f02a202e6c02a2132001420c9c2e218e703c10d681d630eb44f8502a502205d80c2afb8989fe0290a5a029015281105440610bd000e166bef3dda85798a919061016684e7827d430bb189431fcabd2dc32e99c35f7c1f82846260461f1460e14e78143b28314a336c962cfcf44e002f8384d8c18a4d8ee2460a1383c31a671fccf59228e7a914df13c1f1b53d947a3d15890dc15db0cc1f57639f61443241884fdc0c80a940882af030b3cf67dbc8a7c176030abe9bfd83abecc54ccb167e569ea9815281157d1e9c7fcb475f73c633b80841e638fabbf3b530b80d300dd113f415e82e423c830423c63e49ad35f7da4842b0404bc4e03db84e03d9814158150c062bd8faf7003c03c79144cbafc01d45c0b6006e880f8006e8806a006e894006e889e60d8424c7c0c2320c20a8a0c20a9f0c2098f947221ab85836c858902a2c30ba9a26821d644a58c1272a616d5c13540374405340374405aa037444f06b12bcf1800d86785d4806e889ea4037444f0549cf3e0610384e5807508f00187144068b3cf818464184a2033d9d4f6392c378e47229b3d8610c5680c3e753dca6399fcf618452185da710dfd96b1e6bfd6d4064006e884e00061704b300613026003059e1f7bf47d4eaf120354037440352037444f0bfa2e214850827c0c21ae708edf03084ab4ce5891fea54ed06f1f68a3d8a1df6754f3aa7987725587f2c48fecff7c215725c405d204405c20374482d9614420158741b802d3acc42b88124035818403580454faa632a6bdab1f45cf4537857119b20b20ff0ff2ebce11b10a01f3e0611906100f400dd1543f8391e585308a33939cb5d7827f7c19dc9668dfe801a801ba205bc01ba201e801ba203e301ba227be061190610fa1fff5292750f2b1fe1f552fdbf0df246f02da01ba21e1fe83f8248ffcf5701bd03c12cbd8ab1fc4b167b0c2290c21fd793d2b1e898437abf3e75e358ff3d861468a6fef31b6ae369501379861aa660544024a81511762a173043800034f80bf0024a86741c908df1d10acf9d918d590ea4b2dbbf0140c673fc632e40c6b149fdd0dc617b00d300dc900c880dc913f505f8012542be074ac158016417d87c56d45c069806e489e0b5403724121304e400dc94593307c054616400165e88f4623e33846d86b2c21fc6a40546164001642b1fddcae158ee8f787c7e64e2e30b80d300dc9016b00dc93080dc93d00dc900f500dc913c52549883b149880b18231b406e489e4f9e51e90df2f0117fe062d
                else
                  0xf03b3c14f271cf1e81d865ad6f041ed80eab0006701f140ea33da0c060003ab1e81ce6580b480aaf2c18d6ad60878347a071b96f7ada3d0387cb7ac1a1768f045101e7ad6b224007d010118502efc04d510cf03da8176603da8175e2682111113de0e8f40b7700a240b732ce0a04c08088042298c3221d7835ad4790111002e400c400b8c20aee3de0c418159e40380201400c505c05c9ad068007901b03c08101e0804004800040c00063ce08a360c4746923ce08a626c48000f90111003a01a201e7c0a05d000319ef23bd089e724279c1f2385c62909e15e36cc47785c45fcc070313ce77a35e00e831a0c7b40b043b9a870b0e93da17a0a26bcef393481f224748e4d2245c2c22c0210a424382311f31003001a00e8205c42039c80318c0d8e0a40435a0c3bc5607889056058911f45c56099018a0b16e2b01c871580e7a25607918a7a2e08fa002560d856178560f8561d8e480c422282c23e09583679def3922560388560388e8f828e88500ac2b05c404622229ab6a6579a99815104e00f701f0e285c16a006e880f8406e880b6006e889e15da05278a82d700dd10b827e1667b4d19e7cc712c1072375b475b07f03780ee28b760fbdebb1ae3f6969ec35a663f625840bb072ec1db1fb6cb65b2299862fcc789f9f1b71fb6c7ee588bf14dbfcc00065b01b1e9a312e623ccdc402339233798d3837827039dcd7398e3c1bcd36e5f79bb25a3f02e3d0979d3a7ce6eb2896de5e6be5df99b01c36096de9caf38c827e35e26b9cfcf9d3395b97a06fd90005ecc881026017e364da5a2604039a0201cd6808170080b0081704bef3c7f7912ebe66312c080b05888f4fff3ac000b9d8bd38718e618eb2cb7c6e9caf3d964baddfcf0ee22cf2e8f9739ce6cb66f7bf4897be69c20163837d334a04321cb89ceeff5f7fac000ab71c6e058e8bb3fcb87a71b7b5ce6238962591493de75a06e2ff38001627345a059d59e92858ed0e3a159a2d04ce2a7cbc7ed7bd21680e1748907d73758279413cf279603439731870ef5badae613d009cd8233edd850158143780330f12c65ac9723aeddac00433bf5f7fbdfac65acb758507e0566b2dac4bef59cb960225fd6d73cefefaaf0e6f100f95d406111b006104300611d300012e3039602c3f73c629f79d6d79ebbd038f743a094d82be26053c30c9c4a3d089c170c127f39fd8d3cfefb67e9daf301846fc049850c04984fc05e67e561972f72af2d18f3360e0b391bf79a76cf312c79ba0c645571947926859b07ce6f00eb6a31b6463e7df1f1c67280f03a9e54e25b27337d27322a1533cc23bc0739847780e752e0fac139e07b39ad3b80e6b9a3bf6e5a37702cea5b2917701c6ca3ada84f481e266866f605c303c0c16a67b2d0a61b3e7cdd5ecc9f399be8316d0ce3be10afb3fad2459ded427840e9b006
      else
        if i < 84 then
          if i < 78 then
            if i < 75 then
              if i < 73 then
                0xb9a861a0383e8681e0682606816765f73f35c8680e2d9df7d88683e07fa0720ed049f6b7b01bd21c1e8680e0f913e1a0981a0981a0b81a0782392297ebdb96fec5f1530d01c0f21e0e0f8cfe48680e00644fb521913f60d09ce963d38327c380fd4dbeb6a6de5adfeda995d73533170a9207f6cd01f883fa62e03e095603f7e22403ac520fd78520fd5809ec158e5307e7c47054c1f8f14c1f8b05b74076b23c181633be0df18337003a980f086580f0c639e75b503f107d3c0713cb02e803e8602e883e7e1903e761903e6e0388e58488f1c097243809702b809ce918ef27bce0a79c16207bac7e07b9c746100366207b1c7e07b0c4b5922e07e02bcf04582e783d2e02e683d2602ea83d1e3103d163103d0e0b7e079fc7e079ec041ac07d079bc02e8079ac0a17c07d0797c0a15c07d0794c02e80793c4480160b9c0f1b80b980f198eb5858c4d02f7e45bce8c6201d4cae81279df01320066b0da12f706c705e4837964006580377e0740746219603ff06eac03a31ecb0a67856041e7806c701e78070b032c41b8f000bc81b872102fcc1b7b03423da05b780fd20db18460db381f08055f825be0383901e019406d3c4f200ca0367e0c7d026b6782e01c6019ec0e9a01a7c08c809c080ca03636442003280d85825bc033f9a440d07c17ae0d73817c80d7185403891482a03cf3813ce2a01c48a401ff8353602fa8352e02fe0352602fd8351e03458351603420350e0346035061502600154834ee3a0a80711059b034b61501e0b02a90693c442a01c48c6ada983ef783607e312c7047d8260404602c9164203cb4436d52d6440a005ac80968a6aed09c084e7803e80f007405fc0b9f80f1e05459e88008447814de463eb6a0e1f80e4196d401538564684ba46712000bf816db01afc16d703425640b63809c439803184196d007c0e13960d8605a8cd46a120203e13e318c0c40512004ab4164f0210fa291d7bc03c2039ef6adab81c7701d9f2c0e1180e057b96580bc149a02bac01a102d7cb097a027be07500215a05318258609e381070fc5747c570293c01a102e4cb0000db6793ce0e81d7f2c25ea09c381003cc0702f5cb037300d46084d8140e7bc21b803499e7040006a70f4134f2c0f203580f2033800033787a099d80512099b967037600cb6097d8264e3806840bdb2c10098b8e1702bc209805a405e79612ee04becb591200200030582b9203e9910100004b0c0a20003be00d0816a615817765b41003138e0730cb6920000071f12200200052389100112fc0492cf0b084f380760122b1c8901d2007429e805159e13e803fdc0d026401fd66803e07ad64c70b706960e7005e812220340f8a07c99e10f403e2c0f3834b04d8031b6075d91a5821c017a00d2403caba6037bb9e0b0f39205e9105886fb3e002220a01dde20246036129
              else
                if i < 74 then
                  0xff7db1738fa71d7d69089f0016ce2a0fd6055f80fd605638290c055582d0a05d785b7487fc487ec091fa5816bc02a6c4204cb0ced815267a36d4c390f792f1970cc1f7a0b3f8602c342c2e1f83a0a81fd02603a3e77a9d6d9f98d8b31c8605926f803188796e8fc1d01d705c0b3b8e8b7b7e50c1c3b2d9edc7f211f4c3ece34fe6ff868542f7251f255190ac0cc60154be4ba43c9e4aa5d236edb740f24003eb4c72c1c3aefdb92c92406305319e5dad9fcc61d5f1846390c46be61cc9d23c3a6318c5f8abe1d16e618c078407243300f080e07538917d5b6ae1f0cc4204c1f4723e8a7de47a15f9c126d861f34cce50014c6fa0bdb47291c78377fdb56883f3d380422542b07cb1dc979f78f521f2757d4f063d0afc9d5cfa52fdbf8124f3a8e03fa0339981b47b68f6bae78ce98b05a473ce0c9ff077c193f4e31cba65e71fc170f84e0f81e0f88e1e19e32407580fab02b4eac007d863ac7d1e85678218116e2187859803c45f80115e39811e8079c1b2593c5ef89d8f8ae275709d5d43ed93ada9da1da6bd94539ab1e7691fab6958ab24e7833803c43b92e3e0f83e0983e1583e1b8bc31b07856034f5699d934f53ab05a56fc179feac3fe0f83e2763e0583e0d8b24af8cd800ca637f58294e4ebe0c0f54064b08a3e038b2ce3e0380bd8cff80e14b00130f80e4c3b62abcb842406d70c3e539ac047521964e1585de5f182f7c9098e3ec1694ef22121129c02f9c19d026c0686ce05eb82d6c4d8d1fbd9e93e2be60e19ffd7ffdebfc7e0709f080c6600d000f06187c9b3b21c9e8e5138864fd3eac2035d33a063e7d5f4d7c34eae618fa3d0ac10330338acbf5282fb0576dcfb86f689d5e242b77e0170f8460f8260f86e54a360f0fee153ab587de61f5f5931ef0769efbed86d86d86dfa3e1588e9964bd8dc3ea3c6a3e936c31f05c1f03c1f04c1f04c1b07ac39ebe68edf471f03c1f03c714305ed0a9860471e6d75afa572d0fbe8457bf60f82e7823d0233c9e389f94888fac3e358e1e9802fb20fd36fb4fcee63169166c4f07feb0e3ed799f96e3df911b8f65cb71edb824fbbbdd47d53022b447022b4af17a2708be5a760b4313e607c49e027b20c4a2b2d7fdf19b53f0e1865e65b5b5b5903009ec27b6c3408b1ab508cf5b5f4fbd84f71f4787b4822c0b7b80d4e2f497c61fa9efe30c07e49fa902f8c3853c61afe41278ea49d6cde7dec2bced9148bd655cf8e20298a2cfe70682e0b79a3e0395e03b0e00debbe591853034131186301c4701c5b18a8ca180e9f80ecb960d09c0d0ec0d1ac0d12c0d1fc188b0aceeb1c8f42abc427b4612c2c4dc465fc67f240b402f1183b01d2300b416b19f9aed69fadcb7d444c3fe30fd48d68c5b80e87962a61a0981a0b81a0b832e2cd8b25861889d532861a0f918efb52c7d53aa6528b1650c3407
                else
                  0x981ff20c4420781f660c490420391579d60637517d6022e7cfbaeeef84019cc14ac09dcbc71cf97969a9712f9c363ba4b8c678111a1cc108072410ac3c075a61e039d8d0402705418bc0a699e8808beb8390000110a851783c57276e2580f8b27e5f2b1f8f21cc04d0160762045102790044858cf45e06128b02207af02207af0220f04c08c603205770c03d981103d981106105a09488292462ca0237c0a6bb0aee9fdc477087836727a300c2a2005829700640031618403701841e038ef86047ec3703c3303cb30402b038770a5bce88be31de52809a1500a01918019730c53fb1880162a71a830200f8046c546350a1c4a80018b0d21002c01b80d208a1b2a611002c14362f856281e098d2c63bd61de568780e172a82200781e038c550780e2903c07141801da03208806600d106e0c4a8510003e0c5905940780e2146a305c8300f940640200788800b10204117c204803161e403701e41c1b8891018b122018b132018b15201b812201b813201b815201c903213a603213ae032082c40a1045f0a1245abc62f801343c13010d542a901e0981e58bd508891605343c0f03e5150934291140f09c0f0cc0f15c0a3552fb730f859aa80e76e7695515f06ebf6861bda54c54aa0780e624290186879a206891a101df08c0888c52318c6318a584cdf009a1e0981e098de5deddd5463618cd03c0f02c08e601c77ed0026da3148879603be098026a5a368c51a43883843103c131a589713011a066a0c6e04946c1e038aa4503c0b03c0f0468ac6d110f01ceda01e038db628df807d00bf6809a046a441004d48804c701920785e0102e64be716966573e6654081b003148c0101e0100e06151179f16c0f15c0f1bc0213c0fc561f0c2845550436efc55519650bbe8ac010260100e2bc7fe5de86fc5510009c020cc80f02c0f02c697ad01350221e03829de101020ec8811b10f01c9c6910f01c77e21e038efa4594802684c880d7113c0cd57e02682e28363602680462f0a6582ebc1b0b032541b070c31fa0d815b513e0d120d7986068306bac5eb5f14bfee0c5b61af5fbe0d7ac01a241abf033141abb0c13fc0d5982590c78c9302fb0354602fc8353e05fc835362a09a011817ea0d4782fbe378994ce170b549430b9e069bc0bbf069ac0c8a0699c0cb20698c160697c01c60191c160695c0cbe0694c6f6f309d7cd9f97caf2d8c5b965b8c2dd6d9f8b48f3e96e52f1926bcf3dcbc058121f865e09c0c8e05fbce0c7f33f06b0d7ac7c6121f865e03ccf91d7ae1782708c17b73831fe4aff07d86bef6d4ac35eb162d0e03238bc0782c5680063b0bc87b1578171780b178133830e9ceb0ebd6bc038be8f0605c505d2c05f605d1c0c8b05d0c0cb305cfc05f905cec0c8f05cdc0cb905ccc0cbc05cbc0cc105cac0caf05c9c56daeb95e7d71dbf0fb21
            else
              if i < 76 then
                0x160cec4a0f6fa0fa680c8a8d7d79b6fe7f3a9a5ce9ea6796d6536bec0f9154a50d4dbbf6fc549e62bf188d45425aa2a545b6c61dff18f4b8983ceb8fbe6194e0655c593f5c7da2430732c22407100c949a40d26a291e7ce280d200640914064a0d1739658da51c527ba6c03e6c38159b37e122a1f4dc1bf3e0b86a0b8cc9840c0ec4d700ec4d700ec4d7239f38c0055d6ce596ddbd06d3c168ce6fc0a539960da6fc402e18f7cc07100c86dea1b087227d66fdeffad35a83a23e4bee9b09f0d1b5b4dfa23cd0b150277aa2e8f0f631de6fa7ed8b72ef71be013418ba070e80e20192b55779d6e54066d21d7302a6032001bc1e0328bbe01f37ee87d07a6fa338746d86d6ef1b44a640aef05a7c2315ec9718c6260093819015301975d0ed7c39bcfda0a3425647e6296ede6db973600053f8a05b6db75b63e1d730fb62b0fa265f01d76c3ae61f0eb987d123dcd5159b965c62118c4c17138191381922f80c76028500e5603810063f00123c0c806280703351046861056d67d45546bb6b63d89636d21b03731e0321e0325f6dc2e01dac07023ae00f0190f01920b2e0500dc6008026786257f0b0e047cc00c8c03212d4258315a5cf2e3abeaa7da5868f6973e7d5f048a0325176c7aaaea220cda5f98adb7f9d66b2a0076c800c89f948bb9ede7ca4d0dc683f05c033b802adad23fc1c508efa8feff594d8f6d61f58b62e5f9e5fa361df3e4f8240f0190f01940cfa2bdba8fa440277f0023602db0ff469bb5dceb687c7e7587d5fc5ce180e0ca9032b7e007cc0c81a400c94dfa81fea1b0ea8d02d021a425a84be79fb578b7e8ef64afb729c3850cbf67a37dfc13e8e0c9f0320c830325027740c8d0320bf00326acfcca023122a5ccda29391b50b416a146e3003c0643c064a8b93877e7b44df510f8eea344a5c5a5c4d92c72ae651659865e759bce2b0fd538f9ce70be787451bc3715907dd153b9a9c9694b30075b076bf076d281e07803340c5654066818ac1eed823fae79e6c9946d73e2c195c99b421c61582fb2a991300141831398315804d023548a0b769b42b20199eedd19879e18c882cff3b407e1a5b4107e039a2934066f55dc2603a1dd6b43ea7497514b5f00fc87dd207c05ef04b05ef44722769a623c4de34e1b0f1a2be8dd4a6e3ae62b1e0b9e82b600c8630201bf043542d898dd687b621003620c403920c5655c0dc80c40372199e16fa0e2401b10620f01c018dd1120f02c6962aef0c07ea8310781e078263146d1b7b21e038d6a0780e4ed800f1ac9b4df4aa9795c750c77ca510d25370092039cc6d39a480e75a868c5154908c0f03c0c91fced00f01c228407816455488781e0782e3529cd58a2821e059154840f014d8c0780e6643108cd07c0f06c08cd0cc0f0bc0f11c2102c482106c1c7cc719a2a98dce268aa0dc80c442
              else
                if i < 77 then
                  0x9680e517b99485a0793d3fb402d01c8a21681e280c863283c5a058808abada661eef829fc0995ea14a3aa8788fa30180d13ef2e13e1fd8da11c006240f93d19c83eab9c6a982b1036a0f2d6d4761cf889fabc75d75d55df8dae6122314ee07cf2e5ac3b8add8960cb23cf51f244b2ed1f9225e1b8d318ef17f9d63904c7704ee0975bb2d8ce9cade55e5c2d2b75d65e72f7c9f40ff42d8ee6d8a2f84418660a4220c4325c5f9e5f64e4431c0b0721b8e42e71f43c0cb0e06e902f57c62eb78c15b8bb8ad550f1ac09019fc0ae5b4b899d6000720ec10d212d10f28b161c720d8e88c680b144a5c5d6f2a234a0f910f02c23777d02e2307223072198509c083450390780e316022f8818518c42eb0e8566874673407a8319a0f67c0ae266c8ab0076e03888076e05995f7a4680edc070c6540f502b34654ca81db80e2a654dae7e56a1e8d8026d3e79a873db24fe7cddf3f571aa1cf22f661d8676b41ea9adb3dc3fb07b4f54ffcb86c177a084460e4dc53b675f7bdab8da50673816064a021181a281c941706084c18ab2f99db99fdf305d38210655821682174c08417020640d0e0846068507255b9811a066821aa839acc2b780882ef00c943a119a001ac058e20cd02ed00902f000905c8009282b300482b900482e4c04a3eba2ced6d173e7b5b35f63dbda761edb5f781b1f1b80d02ed00902f000905ca0092a2cf40acf0120ae60120afc0126b63f1b57a02ce80e29c0b3a059dac67b57b6b99b503b410cb731c7706a0dc12f0dfba631de2ff3ad5c52be01e6dcbef382460a417800a5c1de3d18c7ceb6aa10c611c773649be1f3adfb74a382ddae707da89f68192bba6c7e78e2a1d5d4c7e7379c5a1f97f73705d40112bba6d8be778a5fbde9cbf383ce5f831e37e0b89c148103b00123c1480628530207c39d6142f80efe1b2c622030959e561f1e4e2df78793f9c11ae43cb0fd511e9b7761e3dc01d6c61c8fe11f8ced06498097340e89c04bce3107dcf347983a899dd7631d77c7cb1ae3c2ff347dbe010c86012e6858800b60711e06c452febac3983438091832401081a1410956d4000c8c69cb0fbcddd0d784b03181bd3e94f8dae7a88ea8212804df7558fceb12edf7e56ef800f98194f9ce1e0eb005c4c801f30321e580eaf05bfc62c2406aa5d5b1cfce5afe3d30ad39e807cc0c853f40a1b05f780a3b00c27cc0a4a70a6902e2e39f1a22bce14f51503738eab592d40046aa288c9e3a6fa8da0f3097372e6e1f066181929d449fa5001c40325692291e60914064a09832780c9b2e8251e4b048f03201c4032579c3c0659fda1ed307bd00510ed80510eb82d37d46cdf578a74c231305dcc7ac5e6d221829d3000f439b4a179502c331546d687f1b00b72da1538b43e4b01c403257b5f8427b47e8a8fa2be4b1a0f92fbf3c901c4032538
                else
                  0x2e044800c860b52325e1bf3e12149d64ed378578224006331a5fa2a3818c76dc8f200f681122222204fd011242aeb047e016017b43c2d48440e1a103fe8448540f1c170bf879f970f50446b5a80f1c072291403c701c403c701c8c51508cb2c82fbc3f4c6bdfa0e6ae0c3f056318aa085ffb554eb0fef6ab19fbef629b4ff3dea8016f9d8db61b8e61374513f2ba12f9d10fd40dae3d5aaf3a39f5a940a6c2156c34721737cf861fa2a2914ab7ce45246314542345581ff2fade6be3734f9753711e72f2c72b6dd0005636d8e69de387c7d6db4bb647ea80e28e57adb6c74fb96e1de6fc5b6a127b500468370681b0684b2231dfb69bfe1f6cf50ebac5a010fe506da0c98049352cbf3c681309249520d00e472de6903443832d49c267ac0fd372c144b0506f92c275f93e913c9792dabdf749f5581e1b3a7fcbc2072f093ccba8234098895d647e10342388ba87e4b5ebe482e4bc37e9bf25a5f4df0df0dd8b2e2f06eaf481a02ce6911a02cc9690a1a18c0a4027e8e9fbd827764a26c9f28682f029328423defb2896b3bc29c347f803da044039eb62b063d6c5497542ca9da907fec96fb5519cadb48b0ef7fd5ba848001ed0224c969db8ed370535a08d82400f681124bb8252912b55d0c1f24c3a183e09a629b40808d01e440e909734bc0f83a0d83a399a1d14cd0d0262820748379a1a01cd44681b29e28d80474273434038c9b26a1a03c6b1b22c74e8c743409910d1f1d7356da985c062f141fe63d8ab7adeae8b3bfe2f3a0382d89ffbfe72b1cb0357090af91158c79210201c857ced076a876236dfadfad85fc4b02a103c64b2538eb3f0d58fc5f1eb00e10167600e10166e0bc887e780fd40b2b1b20542039dc48fe03c07ea0587807ea0585914e902a101c1f4f1d161a3f02a101c5e247e9a0fada81509362a317a638af3178c2ac54066c0b38a3300a82a00838151e8182bae3f8a80cd82600cd8464c79eb3dc683c96792cf59eeb0c632f9b52b019b01cc5685019b01cacf780019b03c019b05ca0c657c6be3098457b2880336038331019b01c1a62af3d3946d43e543e09ebb226aae8c15a003c98a0dd001e1c554199803bd8a85df19e064499606eb80ed606fc80ece2b642ea66f5eed4b62b060589d5b5d48c4d1405a701c44c2dcedc02d382602d382652b2e4a9927e53aca9bf5eb36afacb4daab696d48d7ccdea01b6003598ab8c11329b8130aad8e42c7afdae804b315c57089949c19c34bc09854fc72be4f2a104ef50c74be12152d57c72bb1f6344edee0578118d18b4b82e17fdc73555e7cb47cac5fe5487150283e0d4cb378c5412309fe56c1a80c9c0590c9ee0ca88055c3286bf6a29145b65eaabfd18aa091068055bcc65f9e65fcaf4ef39cc864f22aa8cc547f9bedb56314e0388982950a8e5706444854b4071b2c9cd5
          else
            if i < 81 then
              if i < 79 then
                0x70940b0941727bd974af4e1c7c39587caf887fe4a0393d1e2c03d8065c1c038f6589437007b00c9a52c81653ac3c7cb87412e716e7124e842d9601ec0322504c1efb11fb4fcfb4f41e4a0784a0381f5a7587b72b4fc44b1c5b1d8bd9282e06b3df60e2dcec9b6a655413d606521a6bb23070daecdd6afdd0ff067cb462ff47e0f0f00eb06637ca1713dac71c07583b007583b235d7dfd4d681958760e1be5be5638f9ae296effd8f00fcd63db76ba8d5fee6a3226bb276535a00fef6e08d502c74dab9f2a7dd0fee878ac3846a8260fef6e8e33cfbac6b3261f5d87d8b7aecdeb06ede50238c0b0b92a611c6058b8c93b194aeacf40007ad800058b813fe0a415b00a4171e0a4d58fa8bc28fe0c07b547aa4b3dc2c13f2065d4d2512b1dd66abbf7fc05ce06405ce06405ce0643276d5761b691bfc83f37b619fe01c6c6ec6ac03a1d029dc0a840520ada0520b950521ebd46a6c23193d6d1d7ef177a69c8fb5fb25ac5da3f343eb00e1796059004c480704cb02c8016787aec3d6b6c7b02c801625b5d7354ca19ed7699bb0fd5f6aa0a05c01e4e2dc05b8b700f9c1bdc2157d6e0f9ea87b9400073304a398e1c463100663053aabf2ae5024fd8dc9e372beb4f03cf1dcf1d8f63adc3a5c06cb26319fa24947aa0e9901abc6f2c44ed486fb75a63e8e498fa3cebdeab79c0003358ca033391650f5c93b2f376d2c5a788f2fd0ee529ad1954e57e7abb50e372bed45bdcd9dcb87550fac99faaed93dcab98f628ed3ebefbdae7e97277deb62c7c8bb6c8f9677ef804b97b805708b01c60054881ced897c3c2b27b55839d8dd4a6e8acf8c7f63fa2376a0084fd81904bc0bdd86677deb4de7f5aa225f0dc5fd718a83aa24479de4f79d3cbdc004200035f5828f2f01cf51e93d69005ce065ac6b008889aa355a6a914852ba37301ac0126a8f59bf4b5700c5b968597a87ce0c7dc0a07c01fcca27f07893f005da091b127e9d1de71f27e348fc8ebe3f230dfe236cb65121215d3c95e344fc95f427044c3af38015f00b980c80b980c9395bc771f19d6af5085a57dcebbd1f67ef4699d9fefc74b48ec7c7d28635223abcd394ecd576cf1a45bdf57d3bdcc0b980c80b980c91b2c06249b3daa9695d2bf730e1bbbf42807c1421802c07b40c807b40c883e7cfbed7ff2ef6cbafd5dfd2e5f458088b0f2e7e8797100b9465404d6613f00640572038f96ec3cb7e69b16e32e396395bc7720f4a879b63b82cdbee782aa002b62202d254a841f4806033c16093b8c46ea1b79ef1a61bdf3cf7a8348acf2a81944d5d78b1ab3c2dc4b12891ac01b433c12ec64c07c463ce78406d0bb3c4007fb882a6c54dcbe3a41eb8699d1001f9e4bc2bfcdb79fa579c566ea080dc8f67921aa3b5075b3b822615784a58066b266ed2e3d1abc0a894020f880f9e8acdd4a8f1001e
              else
                if i < 80 then
                  0x4b02ba012013416780f016780703d187dae6900480b8481d958ef1861a6d7ed75ee00ae80722186e11a0ab20486c360485c02a90484c81e0482c1e0481c02f20480c02f203ffc840bf203fcc050b2a04c80009500e22428a847325ab592d405fa74890a3603e1c2f2d501414db22c07f821c08f030cd1501e1206612186681fe027023c0c73454038b1f455fff8a65403854a41508604c1a380f1f325a0cb9e8a6e5e12f8ef581e3aea5e55deb1dd502ca80b003151502e17e1b25c0a2a01c0aa254078a881500e7269112a03c891878eb9db530a798be7890073b19b80fb5000fc2402cd61bc55e12c909cf1201661b97b4900730dd51e2401c8fed42401c6c66d09007138cd87dad890333425cc0d8118e219a819ed0fcd0015b811011a066a80adc0b20000adc073aad411418f703c059e02c02b701c956ad737592d6d421b0a059781b18059580d3e0593848038c58b46daf81c6b2c059277803188d962403cd61bbbfc900b0ba47c648039d8ef05781c432c4807811a069f02a9c485120164d2d19200e61b854480b8480d84811881f32751c3740f83ef27a28ab20a6a1461200e61b8be0900b3586f14500c607e5a392f9a1202612026120260fc7a1f60f18c55e507c03c2059a527efbed66c07840712dd73b6ae1648bd9a06e539c088577cd03729b60442bfe6938c716a501c92c7d3b5504086775fbcf0e78efef82c7bcfc8fe741de2efdd7efa0538203711325e4bf6a9e6fcbff7f0473b5e69c2c20073c24ec20070438c400473b9e694116101b83cf7bad3c7defbd57e8e505820acf438201f0200f020231bf75affa5d5bbbab8ead1ddeea100588e485040260200402007000212509118404676ad2aaf9e9617c0400e78bd8502016020ca044100210259c51a071a079fe97aae91e4f53d15f7ee3dfd49f438200713d40807c0809ce2ce34c33f56250f75781b8200727b384430a029101c1afa5f7688bd2856014884e014886e0403e2be283f58fd69e40801c40c6740fe029101c18691f912052203850ec10179afa2dfefbf1029101ceeac3ce56b999564f6856fd4fea756ded2b02b701cc568026811a086829a4f804d27ce86180377900b67631cc479e081eb02e527b5907b04f50192db1d6d0e13003f831ae098b8edec4f5bdcf20f52bb01ec03201ec0325b7b5b43f1617d3d7dd7fd8f3f37f29620ec1db5ac682b366b8b57003d80642f0c1b8b24fd85afcd2b187b01f801927a85eabbef99eaad34071659c0fc00c9340b33f27b153cf1d934171340b13413164eebfb5397a9d61d34073b23fdfe7b8c909011c93955db7585fd4bff7f74abbef8649f6b44a78078c3f3d9ca5eb1ea5765d3c72e1d3eaacb9b6a2b1fa99157df7aabe87cf0fc207e00644a0f93e7d97e9fda7e878041c2b2c4a11845097fdfda7587d145b260941
                else
                  0x2c098f0a3fff5a23e50318a505240c3e5b9f4042d7e71f15ad1f6d6000039f3d2d80f402733fa9ac020116b001fdd622c6adc1f220031dec453c046fad6b6bed7c1f580cd0436014d7174ceb2966bb7be243c3edb93698f0abffb22b0f70ce0a41c106418fbda0366438e1a645f300c8216bed68f840fdd56d280738752812603d349f0611635381b9eb6bef5bf687124843c1fa28940f1cbe05be00487e8fdcfe9c3a67a9886013368c6b5d5850a188e9da3abbfb6bad4b9c7ef67121c4c6a2ed51c406308e7572fb54b9e3c1a0b8037a6980e6b80e03158037a035796461ac0d04c461fc0717c071dc44672c0771c070197cb0687e068ae0691e068d60694e7a3f43fbac18b1f5f6bea62522208c2d8059cbb858e388c0319965702d00dc4611c02d057c076bc02d00186cb66bb5ac1e386fa81ff059044647c076bcb0681e3b8a590d02c2c05cf0680e62670d01c190d01ceccfe7230ce038c606816160de4434070b21a039dac7f83407193758342f2a58f8c26bb5536e3afac952fea9a0681617360d01c75430d01c0fc58b2861a0781a0981a058af59a943407093da6bb44343b228832fb0e41cb0b5f197baa719d83e5e58338037a5f960d01c69434170341b0341f0341727ebc8fd5cb723b14340703e434073bf5f8340f323686e0d01cec2d7c1c272d10d01c02c8f174bf147b068661534442d712ccee84058fb6a23642d9a05c201b5c09f201b4c6e53a53fae4808b45069045706904570710459816275fba4422cc070b8f7409822c07f0067c5b01708067b0002f16c54fd836af6de848f2eee4b3d3e4b251ac22c01b03fd636bb6ff21eb1f53f4181f2e1019f02c44e7a13d80cf80e6173da0a42c8a42c8067c07333c3dc70f6033e098033e0b82f8418589c1667cc80cf81e00cf80e757b181f9db0f8db509e66ac09f369cf00c68ae00c691e00c697e0c5110e00cf90600c681e497dd1394fc12ebf70412c09f7f11c475636bb11c78063407071d2b018d03c018d01cc2bbacf78b5670dbf09100ac4c0dc0180c680e2756031a098031a09925f72a6132322cfffe0989163f3dc6d73554485f8026a813bc531c07e816407e6165d6f558f8da40be1148a494c8c7c80e44df17f9c07e816407e6164a03f40b203f30b256ba982a742c82b0c2c94eb7303343f141c83f101cba1879855f059281cdb6950b359809b616e803218ff08276a07960d9a8ce1021385b8c08863901c9c11da039dd2ed4c0268750eac04202342bf6e3c0cd00fbbb71fbe6bfc809a5cbdfa311f81d37430881c0788954d2039855d821055b0212804d034011b1001ef94069c01f0c302fd0260e01d18ce5817c812fb0900f0900f04bc37c3717fd01e7c44dc02376051b8480d836f63d7cf0dd340bf4095981934095782d1203b98193a09538a0815d01604638096
            else
              if i < 82 then
                0xe95f0636f75f9b5fd9e220d822199485afa047f815ce35320c66c4549baebf7bc6bebe57e162e2efc44170441b0441304417044173358f9d906dadb58880e0cbece00486c54fc440703fe5e01309eb00ec609ea80ebe0af00190446080b1713c2b1fc30f58fec9ebe472feafd60848b118440adb3c9eb05691e883e7e91c21a3046f7800eb40480006bb3ab6d61f5563e01b0756dd5df5a0d603ad01200019ec624f9eb6cab6d69e78000cc636b6fc27c8051982fd29f0d6dc5b5b7d09e61d83a81d68090000c3e0000c360d5c4412d8060b2300133380923b3adb08584f94d3000cf1130d8c1a8037603e800918c680444010f701203ad0120061c04b660c4313a9063442005ac2c44071f2c0e09960703cb4636b5a36d43e00f5806300b2c9eb6a896f453d795a6c25de0349830e9241e70c93e35b512e70120140198c2a754140194c413b30128d6003b9f0ae5881053c529054bd0d28f3de00500603100538ddb01b901a01a20d1b230416186704630c461186df41ed00487cc9fb693b507b0fd4fd71afe083f7ad41c7d4ef453e80723ab6569f8ff797f8006a64148063814a020f68025441eddcbbb4d44071f327ec51b227e995f3b8b62efad19f464c67d41895c463f5aad2315cf1e6f5bd1abf7c3e15990a2178a0e22fc83fadfc663620feff20e4187dfe43d7f8fd009ee499e12d3012aa47ea7ada8fd2c4f2fd7c2980f07530f9d62b4a37ade8f3dd9e89aeb2e49f04068064834708ce01355013444bb06cedbd7f7e64f1a837afee0109342028dd63c0166861a01041120413209863575c869a081d801c680f20460079a082040206889a246a0099aefc02e110bc1106c1115c62a00070a3e761f77d6e67aa75f7bea279f597dafe1c3fbd4f756c36c31b7ba2f3d9e222188e71263476140ff60eecffe728d893bfed51f49d27e1105c1103c1104c1104c0ffc1fb6b01103c1103c1434a192458b41101c9d654c302a6888b10b1a3869804d1106c11022189029ca953fe041811a220f8220b8220d8220f8220f821d6bd7e950cbae75a0681923b1104c1105c1108caedfba3758cbedcdd68818881e0880e0f9d87d6362a7e82c59530018e05205340638370063843006385b2c031c258031c078031c0795ebbbe943018e04ca8ed5f4a980c70265868ee6376e0636c0e6db5808e2012a7fb3fe0f2f1fbb1fb187ac8e38a0e5e3f58004d470d4c019526757ea8ac4bee3276af5ab8811aef071470fed878380904c48115b921fe15cc7ea7aa7101e401201e405201ab1abd7e1c54e3d399441abee5c003183c0f089d2a57250c161804844173c11e6119ec8e229111f5844bf1c03476000243f60083f3bc32f603f422d240249e6a7c8e8747530e1847dee23ef73ca790618fbdcbd13b90e1d165db975b5f67b680137c592cf6274b67a29004
              else
                if i < 83 then
                  0xae2c6c0b0580e6d0f1b03c1b01c6c35a629f0e432e187e361f8360b83625849e8d13687ef3872d11e696d63c422dcdd75ae2360f80d8fb18363a48f132b6d5419ba2c4a12c4038ca838e6580ae8133bd3de6592602ba01c5a7b4880703f380c665804df011a066fbd9edc721da601700eb8364c34c9810d54203ae1f80a6aa1e0634075c2719d4b7001d70a2ab70f051a1f195130ec80f9382f23a38e0e203fccfe0fa6b9f8392a5b87d1096e1f03acc91e1869a3d73ff8fb70f5d7f10e1fc1800371bd2d5b6beb6eaec7856f84c838d0f34ce00a7840d6adb419704ab6c44d7797ba9dcbbcd5b69e6d6d956d891a0ae0089713208971321f2875f5b600d4a2fadba2ac7d7d6d8f5d5d1695b74ed5d742a266db5153458d522018289e0804000883c101d702208b7381905ab6c04df009a046b56d8b8817399484ca803155013408d16d6f0096fee2c8fe7cce5184a4be79649a11dc1705fe0049020d17701c6cc4dfbb8163bfa651dfc0748a5f6e6a528ddc04804d55dc073dfaaee058ab64cac558a38d106555856a5b6dadb848cb356f02ca9cbdb22bdb15b3e9709bcdfd1fa3f7d6307511db01e8c13cc07c48308ec80f1e26a60fb8b4ae3ab300c80c26408ee00eb608ed00eae2408ee80e9619b96d23d00157c3f47e8f1dfac60aa2bdb658ad9f4b86c1fa002423ac036d88ad83e07a301b0c0001afc0fb70120f9a0128480fdf01256c91e800ea21fe9980ffe033b86087e3a4675331821e0941c04e14fc04e171c07ff0190c3048b6190791a4209c22186f02e647943316b8fbb155c79f44c03f73d1fa60d6c6948a410960635f1a73394d47e8fd1e3b307d1d4220d018c183d1d59a10de34242441823abeba10b5a34f88a56beef86a919baecbe00d39199b10c4321badb68d2439d1b490617b01e1318c8ecb1e4e08c841314c8130ac892c63110864488eacdec2b72df9201570480f4e084d0257601c98256e00d001118444b108231bd1f20ed96f413500b1081706ced93e4c1350073b459fb3fdff38253b0c22998232e0b8e1fa357eaa47ca3ebde844a80e0fdf7fce0502f8c22f9bdea7644c6cec7e8d595211c461807f4038b85d33f961d4ad52d7c7ab1eac61d8002c93ce71d271d47480ef4751fa905890d21f53c2620403018b11220d05907111631c6074182ada33915bd7f71d47880d6205cbe7044427044130444b0f0830f10b00f0170f07b0f10703d592c4fe64dc782f8116e318787b803c483800b0c5381db807698d49f8301b7bc48f5f9b5fda184c1076033c44771b35dbf71ab81ab60c6adb3ece1af1fb6fa9a8b4b2763275c575fe6ac7d6b478c700170e0cd2817060d913faed8d7fea7e3c25c01e22bc0110ac1106c110ec1112cf0871ffafee1f89f50610f9df81fc8488583f90992d31ab6d60b4a2842c64ec6d76ee0
                else
                  0x121f009b01f39ded4643301b88169f06c06132c611c401ebc0ea505a2c86287a0f1909088e180e8e01c281662476d137f6e89bfafa0f6cb24674c072300e14071b44dff9397179ac03264f960eb81ac019d3bc1b0192cb383a90161310b85c2e16aef9c4604410e3bc59d02ef00c98279e03710279608dab460d80d1e59510fa02afc1960000026f0563301798114ea3924c157dcc1e8bdf533b75ec699eb13818ab6eb9603c038c064be0fd1d5d0f0b011044883140375b75cb005d69e33e8e6f2ae01f3022e0e733f07ea0eb5f88c08b8316036c337fe20fb1b114bf60dabd87e065e96d3577c059a079e4aba1f38dc10801a7014075701407533a23e7adbea45827f5b62ff38c1e379c4604400038780003858bac7f0842d7f84b1538c59839156dd5deca3fce0d27c0d7003679596ca20045650075b058b638817bbeb1ad5c05ad40b8701ae0068f39b85f0003dec0003ddc059d3b202c6698448673c0b5f0f00f032a37678cf00efb0f00f033d5ac0cab6592614e5cca80ce816036bd8b011363019d3dc2fd0768d05cbfc66c6d1d17b449806741f01dfc6b2be1ddaba1f0a7b8910afc8910161b4e0034609e9b3e4b676c79dbd127d8b1e320a80ce8e6314c657d14f91a791c7f55262caa0dc4fd4956d84c5f26c9ab1e53f6478782038c0a4038c1241122184df96fc995019d3ac0c191d4b708c30d208b513c059632c080ce98606dfaaa8ca3d4b6c0bcc088230c38822d4230004f01658970359552de0be416587b022c658e1c098dccea8da59f1a43d29642b440482e940885c182c9b5b84000b232930800162e23b5fb7958cbece0583800058181e70d95601da00f161e00f0e04815c619928e9a8a3f067803b3868f79c82f9e2c492f8016299c2a5349812f0062f3ab3d163b26604bc0186ce773d4704bc0183ce0ea564974925df8084a9e01da3ce01da32e0b5f80c3e04b1e04bae2580c260a6d00d8e016380d861880e4e186c0b024530c3611805e6045c504f539cad65c963091ec30d84e214789687ef1061fc0d8960b18810f214e102c37f4f94b479e391a967ff6d47e2b85b9c849571636078360782d110a360d836058360d9c18aef80e8e37887099c72f1b04c74f5b5a3a160d1577d1f875743577ce1b26c1b12c1b37c23022809748e3ce039bc1276039eb6ea5b71e7478c406471dfddffce0ba402236022949880c6e184a139fb6cab6e5e039d211f6c7ce96c6901fd270fe93cd2ed7f9e93f27290816396e18bde186cab00bcc08a8b3c4193958add60b00624cd295b6bee710c32d40880f19bf0002f1a9ad7576013f84ca69ecb7d51e63a97e902f1628480358494a2fdeb991059e02361f841c7cee0d215c83f3bbad838840d8260d8160d81e706135ac6c0728a3c46c17312d8d09381b0bc1635a4d2949edbacb970a491e
        else
          if i < 90 then
            if i < 87 then
              if i < 85 then
                0x104e623cf406a0104e61ccf01d990600fb80dfe06e200df67ac0e11960db901b9c059511cb0000db600fb80dae240b42a71533616af69c689f6ae3066789624581aac3b01b3806772c0784050d8672404402e03a20289c3007c180000f9c601ce0499c301f700902c90140e185e900a27062f807ff0c317805058376022317003f986f3ac07dc024039c090d8680b4018281b00793858d1ec3a700f9c0007e588837403e0f807380fa70d604b403e6c1298082edd00d9062b80a070de01ce03dcc3725938184c29067d813be0253c31e5bc0f034f9ef1d00dbd0606be03c7c3074c01e2e7a0cc5f183d0d9f1a3a3f19386803f80765888b2acad9e19c14d181f8d11ba0b7c024ca0745860003a0c5b47098b080e71df59da80c900900c900979c1b79d6d4277004bcef3a53e4080b07507f001bac02e4012b62b8ebaa46001c232c80e1b96f5bce16e4b5ac9eb6a14c81640361c82f5807de4f3ada8ba4771f960bfc7ba7caae0840b968ce9b3ada838365ad642d92da841fc1d3058c793762225822940d98c180603ce440d83c9ef38205c802532c0506b09ee05e160f903eb01720094c3ed5df47d188fbef81c2d101c1ef7bb0fc21bac102e401205c101203b646c03b64acb76aeda380001e3c8a46c33884b8e9e59e7d44cbebefa2e1021a8b055acf029460280e6678954f095bb020a2387c4387c95838032d9e050189c050196cf7a122c0a03759eb46a38031b821a581c172d68a22584310d2da87d6b7adcf8d414af3c20c180afb9e253fc0da20f85b0f95f071eb3c2f584e5f08f847f4fcf935f6ab44fa8bf58949f020a1d9e4805bf01205bf012048089a36c088035c22870b0d4a0511013ecab2aac3c98f7bd1e987c98448f4487081a85bf058e80d4d3c069117083f791101610fb0b8689011690089008116b6bdcdad6d6d68eb5fa750a46a1311e530ea8ae22c5eb649a5103fe2aaf15874863a80431f38cae94cc04d0234281f3ac1d94259ae468971142eb1c82e3ab6f0e0c5d6f279c1f79c0e00abe702a07ee03e98a87c02dc4138e545b94333caa42a0aa4038158ffaa1e03f701dac03f701d9c855d11ff88472b016d4ca0ee25dc10a51bc703ace00a383e0334201d1f58042d231c8e80b1b501963fc0ee326c876be0437500072448f3f70704c002f81e0b803a829a670acb2ce09e584e0cf22b63002e0385b515b1201c1f0000c060c96e0781cdd7de8308e93b608e9bae47a3ce48f4006c001b832cd8101960ac01962dc1933c0a45c07ae5f810b435200638ecad81407652c0bb286063ab8099200300174404000fb11020e0c580658271d089001164805d331c800898ce4404218a055492e02e992600cb01e4382148019601cd75080cb01e22422062904ac06580b006580b22210f2aa66106849a146b3d0a40809383e08b93
              else
                if i < 86 then
                  0x7acbd8bcbe67597b62c786256d4f97b09ea271ad83413034171180f0b02f2dda76e0d35838165a93b0680e5725aeda99556b9b30b9708c848800db513fb09cb2007d60f803e0158a34c0ffb2ac4087d6d4cb4119a86718b6581b847b013b8ab350137c13c60646e078e7205c1b7b58d45eb8431de0b8609209e403276ae76a1f5808df0cfc88e382c72098e8779d680703ad10706c38497822c2c5a39c11180588e7239c96d4caea1ceb781de7580ff9a70332c189502eb36c304f10362a026db50cf53bc305ecaee2d2e602402de03528316be5a57c048056c06a5062d432654f047d80f22015506200480f82ee91f02ff91b05608071350042c160081807fc7f82c0ff8f7100bac18836e818836f01890ceb2a00064046d95000325520212201d6d40cd02eb0620006214800ac70003906f683147da8035683106cf0312a1b620c417940c417960c49ac5358d63aa035683106dd83106e103106cc0312aeb1818dd282810f9c0900024140f9c026d833e00883bbc04837e008950135c19f202405d6119a86a1f47500daf0125456a4871da875d8de181ef0b31ca8026e2407a26004d202c0f0269016085f00f7e04134807203e60f720150038c04ef0186c7207b50f83ed43ed43afbc31a8b99065405ae02301503cc09c0884e80e5601e605e055562035d75d4c90037b833de1189185558888800f9c10fb544d5516ac02b0ac06a026a07de85408d57c090aa0021b1a875563aabac07c91a8b561350d550072cd75d758eb10d5150066c08e401cd423900715083407d0aa21a35d63aeb18ea602d06c0a0421f44b4170b40b0b413021f7bc12d01c32029a0c69b5d63ac63a981cd8f1a3a968161b54888096856453c8091d420b4073531680e6b12d04c2d02c2d03c08031825a059ac22aeb2b1aaa91aaa8900026c0226a910bb906e0c0035c70051c1f6a19300dad800578159255819700da7838119e1a9504acc48f05641160c6a80ea6463e76b6304ed00900c90090453eeca1f38276404857c818870233c351e0765891e03ee01219e10728c7ce35b505f00282c0771c019201209d801212a201efc485fdf6bd387a4e431486ce2503a86f880f760b470f6279c15e9f39bae111200205d80d0981e80c4b837940b9f0104b0104b1c01d600022384037f82d20078b8310e08402911a47a210cca00622005fa2007f60bb58005d80bb1805d80baf82c9c1757000103739c110ea6b2a07de02407de0241285864808805c03240241fa40b738039c0b7186b6a0e0d9607e70dcb05d081106e6014d6180648048073816b30d6019201204920293c06ab0292c0d9c0291c32451dc072267701c8099d6d403e0c00007ceb6a1247864f05bd6d5c19a603d781f0497387ceb08d0029243536179b0187cec760d7d4afa90ef6a2c66340f0030138f2227864d8
                else
                  0x79302c0f4a3e9f06c0f1803319251f32111800194c11830193c078c0192c480800431f59da8400c2e08d3fe19f85bc2d08a58107e87cc0d84e100b43000df05211df000d701fa1d703a88c80415b50b592da845815000940af381e404214480f782deb6a1eb47c1a8b815e505c8f7a3de448008b03eb0120dd80c24818a001e2c080ec014864bc04500a330500a2f1063d45f1100107b60281c1681a862daeb85441f7540015b324c19bd25c0b026badad68c0b88b8a4420cf83b6407ce080ecf05a028063b03c0082c3ce04d521c04d514c07fd3fc0412c041dc413cc043dc08b850c284fc0a0183c00816c0809c081cc0833c1c04cf47b13f380a7c0493501e47cc0f0b4f7a1c053e0241dec7837f430bce16053e024053e0240a259ef615113d457171b027a89e171e746a1005916000cc0462c00809c081ecd61c90e0422c0873a21c0051911e4f43a23e001dc189f44c001bc0a54c00803c47404036239112058400e20cfa0990400e24458b40801c4800803c8c78200f020072ced6210198100b8101b8102391d6deefabf0b8bbde746d117aa463e8ebe62d8201302043132ef386a803c9c8e70b6fb10ea7f858400e6a1003902c5c403a32bcc04d023540a6b3133450de6a4693c2f59488135cb333ae3e758709800bc64ae3b027b84e306b2a7fc23143b1734fc0b5f9a571d82c069301edcc30b34f4f46ad129a038b9e70706c6f5340b3bce9ec89e78ec9a0b89a0589a09855775ff3a72f571a680e2e3f7f9ee308e62991748d1d8e026170d125914f07daf394ba465775d3d0e9e3565c8c9d9675e2f86afa1f3c3f0839860a6ca7603fca6e2127658941f3b0fb0e758041c372c4a179dea9e5ac9f1e4e3dcf3c63b7a6b970f16c30cccf31e679c21584b844a03934c494170940b0941727bdf7d2dfaf0f1c39d73c49f2501c9e8f1615eb25c1aa764b27da7be8864a3d92c49f0f2c9f96f63f7b0fb0e75da2dc28be2bcf3d3258ed5ce0d48d4b5f059524cb31615da591878fb3fb8f1d5daf485749d5e4a098218869f9f63d61c7dcc377f8fb92f61c3efd1e1e7d87ec58ed68e25ec9417035fe57fe5fc39716d7c536d4caeb9a833f1508799e64a35f63f65f83e29f3e705a921ec847b49f380a5c1f02052e0d819f249ff64319b47874c3ed741da4b251ffdfbbf383f9f3769a84283b00283701c141981dd70141380c5808f9d18c403a32aa09db5126844fd13ce9af58c7c00e0624fdc1f1863ac4f03a1defa1dac6677b522bbf16aa01c2c8043e5a07d7d706ab4ec037603921d806ec0707b458ea5c953ee51fe719503bb1bcb01dd8ce595b2b82b016b0bc3c9c079116816db79ba9101ab80fbd44911793c03c01e204c0597bef46ad83eff56d64ffbe0134f7b8997f078dd6f598bd019251202e53d88c6f09e1b5080c9289172974924
            else
              if i < 88 then
                0x23ebde8301648fbe05af447020180b0180b0be822a7e11b00337800c058dfd597a0c0780c039c2df7ab0e1a3e899001a4018ecf04bea276e5766fa0aee254c15d98186b018a7018df05d62f227b58cae7fb7181d8adcc639d8daa980f27181e3a9db5d6296ec58ec9d46189bfed85cfb4173eaab1e94bab12d8a9d4a932b5da9e8aaead275572fd4a5b0303e1530c48dff0c58f8648f8d63e95d8181304b1e351fa97d0603c0601ce16c2b0c51f880c548760c5406e0301e0300e0fbef5f58b6e210603c2bb91ea0c038010604c0602c0603cf7ec1debf7bbe0c05896f2f10601c4f418070020c0d80c0780c0d80c0d9d56d6f665601674180f0180f12dec5f63e733aab9ae7162e018073aaf0a0a5d9e0604c060bc03bc2acf6beb57216b7b50505cf116dc00465880f0401de0967a3c9c0990260b9118c2700e901480704e5819148368604fb8367e09ff8c6394c1b333bc7ac3bc15d61041f0097b3b616266207ce10c707c70ac201c162240394c1ad314c1acf05b28077f203d02e2335c03b3821d66b821de6980ed6c2c0b880480b880480b880480b880481cab01d4b2cae4f87a9f96320699c320698c070ccb091063812e47b012e0430139d171c23940e49e705881a2b1f81a272318400d9881a071f81a0305a0c3894c17fb12de8fa7ea3822c0b8c0480b8c0480b8c0498817c318817bf05bf02f6e3f02f66020d603e82f4e017402f46050be03e82f2e050ae03e82f1609ee815be22400b02a001202a00121ab2102188601f6c70bb45bce8c6201d4cae81279e70132006970da1619f41445429960bf605bec08b02de6065102dde2043e76836200ae300e8c7b2c2c46f42c832d016bf1c19740b5b810ca105abcf39c1d08f60150e03f4817de1182d1e4ca901e02e30124f200ca02cce0c7d814b6782e160594c160593c08c809c080ca02c86442003280b19803280b179a440d07c1d8e084292e08403d602454079e70279c5403882e29007fe09e780bea09e580bf809e380bf609e180d1609df80d0809dd80d1809db8540980055209d58e82a01c44166c09c78540782c0aa41383110a807105c6356d4c2faa07039ef783607e315c7047d8260404602c840f9648b210265ba9c436d63d64f225ac960a005ac80968a6aed0b029f0120f99049bc0fb580000fb405fc092180f1e03319e8800844780c8e463eb6a03d6024231e0a403d602405fc090181b1607ff9ad803a835f81fce024004e6009220ae118e246b6d43d164202cb7adac04218f80581f580901f58090bb0502100ea14d51350c535d62021ed3807ac04807ac04807ac0483d60f5800531ceb06a101d900e15ce1dc8048f7f8c603c2c0a800480a800485a2c4485e0848a285fd480802c8484884008416e38001b01bb0ab1d611815ac14f104cf08cf00d5e240007d6b5bc11
              else
                if i < 89 then
                  0xf80c0d80c19803ba09807a23b94f0134be874077463139d1280ee8a6003016240301640476046800ee85603026030160301e70b7eff8ac3163e0c03811da03026030160301e0fbee3d8e9418072003e17f71bce01ed3d5f00edf723ec0fc0397a4e8308626b1ea67ec0ea824fd81e0267562efd5f5b58c31ec0780c05811dc0385e8300e0b72c87ce03341406870004b0140fc30140feb3c0c1d80c4980c030d82d30034b8352403599dcfbc000a9b3a544d5eda8280c4e0280de678076eff6658ece830764c31f443be6fb11b53ff7f0932a00fd800fb820079b80a09b19e02c479c02c402a9c08ca0760d1da50d1faa3c347f1acd2d8ddeb5d16e67cf80edb0069013073cc9efa4ef3a0abd80003db87c075b83d6c069012df3caf723807c18818c0e5940cc2ead360d5058e0a00459d2f721d1357f0b520ae0c7111e0f738000e8e0000e862553844e81c7e0e01e767ac2075800039387c07138be07118034809279e0001c4c95a57ebecad2bf1a9416804f2c0a59800037787c05f780348090d9e0001b7c24afd05a006cb13aaa27fe45e16e34cd8146700006a3022740ba3006900fcf3da8306617d1e29fb767874e1ff25f51d5413c933000b10070b020c0582980038b80058803ad810555cf03166027d0167e0a6e016767048f95b842c7c3147cadc7dbda016da2fb9eb29009f4057f94509c46b9e2d528a7000ed602cb81e1600c523967593a5738b6a4f18c2c46a50c068b6d41833057280a8b05f44069b025b8ffea2982bb08ef516100c0f807a22b93c8d670f9adbf725f41807013b1a8a7ec0605c0602c0605ce16cbe8563b7c5618a3e0c03819dc00b6080d0604181b0563007ef0be82db08b427c6d5a027d00fae0aec80fa603056030360305e0307e597faddbfbeddbfdf13b4c7ef1fab092ce5742789ea18a3ec5b6116827898258188adff40608c0610c68b73c85fe5b3d2b05760aee5c16df25b9f7f7d18f7d7de2db96f740491f0602c0602c08ef95847818830018b1a1a3ec182790164602cb8163e4d200b98b2a7005ac04f202c2c059702c1c06ca19fd022878013f3bd0070fca2e7e0c01271be7bd0046c08d802aec0d4182300f4503027b10e8ad873af709e8302e01e88b654a56f05f41807013b428302e0301e0a4e9860302670b75f40b10b33158628f8327e030160026e067635048b91e0602ca57e0601cc569912b7e0607c0604c0606c0607c657c5b6de8569918f7f55cfb712bb62db0603c0606ccb74c8676bede5bde2b2800c0d88500a78e00ed678183b025b8ffea890cee4b9e579c13b94f7876dca51c01d1cf203026030260302e373ef005761fedd01807023bea600923e0d4fd1c577cd77c56c1827018330183f0185333e918f7e76aafcd63c938944e1fedafdcbe8b4a80d7e5536cb1cbecd14bed56896d
                else
                  0xbabce8a44c8f00f1006e30d0075b3d613d42bcaa47a0f6207e192598c7ad7456540a6728a3d10703c60bc0ec1e15e0d1f0045c0e8648f9b8a3f107edd547dba0ba2e8838f963a8b3f03a601ca287a40edc838757b79dbd167e074c038ddb453ff62c7abdbc074cd7829d4037d9e5f55cf9bbfee760d833580e0c0ef33c1f9e0e42e022942f208bd2da76fdfd27b57c97a964e944c2724b093f2ac63e63e008001cee3667e53c0104d70396c60e883980f184325f0ae75c70910e6fc3247e60a3ebb71c8648f847400cde306400e43fbb6aa7e3fde8d8dbedad9fe74b187d1c980017b6076a71fe917f4992a708e8018cce7cd2734bd5b95d6db89f48174e56de26cb7e74b187eb65dbf7cb81c1816fe09d2016f609d6816ee7ada8aeebb603066585a841710a11e41d96ace7a4e11e40d965e3ce283973554f49a153249d553d8c0c1b80cbf82d26038f8bccf5c85839058390cd384104b73e61ea9c40bd08c502b4c0015c922d7c004f253de5dd95e7b5227eba5e6de775b18797aa1f0e0e5c2dabc7adc452c0f62034981d6d35c076fedd557bedfbc5f604019ac6b76fad27608032d808032b8d0ec3fbd2853cc655dfcaed88a0188b1ab605cb55d2db97b68a4005205e0c07c32893abd54b70e3ef056d5fdf6f10a668b6d4182309238f0fef128f6448b73db5061fc1a5b03c401c6d47880b072f739e8a3867710994481e201e7bf8b700ced5da93dbbdbc53c7f755f5796e70d40f104b0180b25580301e04b7daad7c018130180b0180f385bf7feeac3163e0c03811d8403690390583900ec84905839030460302e0303e030460304e27dbbb4ffbee1fdcfd5c77fb31fb8edcbf5648ef89db5ad830260302e030564f7be1aac15dead57d452f8bef57de8301e0300e07f6edffab6868fc0b1649804d0230068d07025230257712d8b0259f0068da712da70c03466b8126980346718126f8129b80346b380346a5812a3812ad862a62f4659817ce57868038334ac5e8833012182f012184f01219030d007352fa680b9af14b21225863407cd431277fc3ea41c8a9972121f86aa6680382b8f3401c15c7ea68058b5713404c172dee99a4cc6807934c0fe8530c680f8347736c7b4117bfed67603465b8965b81d3401c1f227e68039dffabaf4d0072a33401c6824fcd007248a5f8483e00d189e00d18660485e048863be1aeb0e6340dc3406c340ece4f243227e1225860ffa7b158a961b868fe3898d027293d4f9a1bbfed4dbcfbb79f7e6c7ea6657ce662360144cc1cd17d009a2f2805810d9c243e75638670d9662feb2f11eb2ce31f360809becd7b272d8218ff056ccf0304e030ae09ed0d6214349b6a0a4d9e8cdbb15240b18b3d7aaaa4997840b359b3c0c2f827ce099ae7f43991ea57c35c84c469ec77e5cccf28e6291994f42003ba159002b6
          else
            if i < 93 then
              if i < 91 then
                0x8900e2cbd8cfe00e14b00166240580b5205058cc53a40a2b198900c362d3dad1db61f4675702e80120aa801242b1401ef06678c2e65a1c675fb5b593fe4c0e99c7332bef6d8633d003fd91fe1258fc4ef38c78bcb80dc67493b27356256d71c14639407db19b919d99e7976df5e36cd7695a50ebe4fb36f96f67fbfe66456745ed9a7ff35f3f4b079ae52e6bf4a5ed2bac8ad507e46528cd335f5a57d6a2faeb3c7667281596a427188cc7913cbfcbe76de3fbc750ff6fefc54281268257805498276405478cd5f9ae1c303a9029ec5f7b5a7b0fae131631d20e40752052f8bef6cfbaeaf03a90292c03a90291c6ebd975ee8e0891be2fcd908133bd1fe875fb0cc3b6a160c3aacbdb7ec5adaf530144497c78580e080902c1a8637ab5876fff5bfb6ff560b069580b0693929597b597d97486c5ed85d83fbd4d7bac3810cb004823048130482304827010bf39220218085b80084d8003c81980240f824198a6025d0d65aeb041cc0ced8f6dbefad8f194fc55f9741207c1203c1207c1208c441e1baa1e76c3f541203c17a91448070bcfb95357e94480f048071b6bb1900890364757e08eafc10402c0a2a02034a011231cea569ed69efbb7eed872f0ad3dabc2a7804bd15f7b4e277a90749ba60b9f597d8707634bdacbec3471d63d6df6b6d27e5e031f6b3f1f733f597b597db75adbec5b13ba97dfbfb7597d716e5c3e75efcd4e5f0088d8024158240d8241782419824198083580887802031808838008538085780507d800241182419824258a602554ebac107701093004a041f03257c401f036709e6bbea6b4f6d4e75ed65ec2d8ac481304817048171032eb40cbaf358900e36bac8bd407614a240585d711204cafa078bcd7498900e27ca24038d6cf54e026df71205c1203c1204c1204ce6bb01ad5c914bf1201c68ce24038bf5d165c2cc5ccae81a74089c026d81a74332cd1b436621160654ff0585c0cd7046011e07bd6d2eb334a24c08bb83fac77006dde9760f2fee6bf7b000acc1c1766b8be2c2e1dafbd0665d83e696a55ec2fdafbd1f59d8028172062e40806ded4c1214d7e6b9722e7e10de27b27d954b636e342d7354b80670db0bcc72ed0e0a6ca61980176031b02e02e2e291af35d7837a1672e148f962d117661100177fd78cb590e6bc404000db020a168cf290030c01482863c03380f905f291b47c45cfd05c4c73230ce282f1679948a445c6bf483d35e1fc00ce026146dd785231148973081a9950e8c4fc03834ec038301f5cf0300eee7523d107b09470259e472d728f138a4c21f2031f8b0dbf5b75b74de0847737532d8b685cf85aa42251e093b809ae09398004f9441e7a45f0024cea0f3051f161e3efcacbf3ea9fd657b58f481cc05862d8002b83445f81eb10e0cf480ef63060a801e6058394ba3d1e610b460c8cd
              else
                if i < 92 then
                  0xf2d48ef48ee05a4038983d1f3b449e7728ed3fe89de7827e852a6ae010801f3c07cd01f2cf03fe84e0cc8866008c300f6e01d700f660400f5e0a00f5603e680f4e4b96400079b236b3380f163380f0e0000f060f2017000743a119ad77db1d351a76b9fbced075a4d24738d01ea01669dae71ad7314e70187cd7e9a6cb69b85a6f2df7ad34dda6e9a69bf3e1c3a059a4ac69a7691c13100b8ed7b4ed6b49ad473162ff4198b4d934af9e63c4e3374e7df9c7a4629a0c7816082f13fe6f2f8704387d9631fbfeb4474523947e72b61bb5d80eee71ad34de4368f62f5ce29e0144c2247bdc541946584e7e008b0080d223e8fa5bed13c930d093871580e69dad0e8260e83e6bce1d04cd0631d0b160708198e8e9da2b02c17980fcd1580e54b8bb45603952d630f89581e15826353d07fce85c79db532a026811bcd700f0758e15b5d94809148092e2ce2e2c6547012fac3dbd61e2dbfe0f5e52fad7955ede66b89389e75998000dbe140460508e0a5700b24b1d6576b246feb244fc49db6b24fc2833192b8059291dbada5dff2001a7ccd762a714d700716454febeb76bcae00e36b6977ffb28f9717f85d709304a180727332119da01c5cac8ff438ff7db30b1ac1feff613cd7017b2c8090d93b664b3c8c57e5fdd68eda69e9cb1e83ac8091146d9d8ac557f59cb8958e158e1197b66a6024211a738e176505e8cecbd861161d2c0bc79ecf1fbd818c36d6c966b20fcd76d61fecd7ea4200a580bd18ccf9afe530128cc3700b815281108df8213f0092f11c31bd386104f632c73b35cb5ed11c6d24fb434ca650b85ea435f201ff23e91f8c07e30c0bd7ce1cb86cfa18c8bf243bd7ce3fdf3978f2b6fe960ba795b7a0ba98090ad182966ba7d23e5c3a656df1ecd78ff3fb17c2e02c460002c3e0b84e22f34038aff3ada890de0ac70267addaae7db41ec0005d580005d38051003b99a97ea3814400ece2d5c0b6ffa3cfefbb7d475e52e95e5570f9c0b52b38cc495f03861fdd43c25ef73ffb6d42160c2168d65efbd68c2c1b6bdef7ab56010402cec7d01201ac01285788bc3d9c3ef6bf569349d136d6dae7a8f6d7c0b9602529d7bd586b56324e013451fb264025deb1738fa3e9c75f5ab2f45828146e17b12f569ce9eab6fade8cd68314a6539ea3f82e128227c02bd26c02bd45c01210c1207c121ec05a145c648ce58660ce7106327bd109201f0c9f1da5f2feb24dd19701f7d7def0659cf49dba4fa8fa4f170b5a076015e88e0b5608e015e98e02d09c60090f627c3767f759aba0ed9d5b071150c3e57ceda5ef3929012f67e5fdc7f90bf2a6bf53c5c34ef2057a3d80b424792f60fee7ff751208c1204c1209c1210c6ebef51395603ef7bd5ab6daed9317ab2b77f56df5c2407824118be787acbdb2b8d4a1e0b96024caf831201c956240389f2
                else
                  0x7a8099a6f3a88fceb9f9740b074833411281d80ffc3b9a1d07cd22447402c5c003ff07e6974173be58e70f410ba038b277e93ba44073d4c19ee025a758bfd762ffd2ffd8d785f091a10a0012808c00742fd1ffefa3ffd4587ed042ba47d331f9d6ae57582720d8e3905c743a31875bda0e9b01a2c36bcc23fa6bfa47e3f3ad1fcaeb0452c0078b05644077721c33ac03bb8336a03b190eb78c297403c58615ef01e3c3187d21b4047fc863b8ec03ad389cc1f6b50bc456c305e2aa603f6814961b5a82f703c7602f703c6e0003c6605c100cd605c680cce04759360c308eb25c11b53e0d6803b780d6803b78b8c3ed5da049e01e4c30000c566a1e0ac3ced7438843ce4e0d03ab06e48ce6021a8595ad5879c890010b9c06d3c1e06d2c0c8406d1c68f580c42149a69a868014b006501b0b01fb40aeb0d6e6de5b0dda1e50fc3ad0a42e11c148cef21d97d9701e70fe27d075b7300f93f9d6b9836a146036713e59c09c8479a01810695c01810694c9f57ded6509eb40fab3b3c3a04e415cd027209e682e741a171da160682c2c9668b52d038b580e4fd716b02cf3b56e7a993e5f6b3fa61a80b0e43d109101abb987d6d602c031805964f5b5727cb690cf2cb85c140f80140d81389dc0e9ec7b803ed40393ceb6807a1ebf10e58ed52c23a9d61f6403419330f1e622a58b70d7330f9986ffab7b5400fa0034f0085a2da8d4080fee00511123da7035d00d7e035d00dde4d5d4bd6a5d536d6d6d46b1eeb61abcf21e3d5b2b76820009cb90014d6341f6a09bb888dceba6e41b2e2132091c743eb3d701d3cb096f96016fe5c3d7e5a2655eade857a571ee76c63afef8e9db3cfb51fa79cfd8f50ae99fadca00244f48d32fd5c6281b5a558756825165ad6b6a1caafb6b6d75ce9ef756ff74f62fd5d83dcabcc4ab4ee74ef7319bc043975ce2d010e61b6be058e09cd17e0eae1a058e09cd0e50bb61d06318dbab42c7aeb9b80a240f772c328edf45e64a32d1cf40e458b0558ae03ed8034205099610a901f3c2b0284cb6866900a0f2da6ff74dfec37d22ea003cc1d8f2deb075eb6b98400c4e3803ae6d4c6b5cd5d0315c072f006840a6f2defff741cc6bafabf4356d4ebd4730edd01b9c085ac080393c07cc0392c70d6dec474a26a213a6a5815f81c2e6ac95c3afadda1941308068300b080bef2c3d0edf019cca96257405ed8b2b062ed52dd52fb2e3a99bb4e610844c703896581f300b8f1c9e7206b98446900b672b900f81eb4e71cb01f8090299213811f017800f2adf80deedd91cb3966790e0dcd0e0468d9723c1bbf42806dae65603b79690f5ad738e58f2db2da6e05a403ab96081d70154e001a6014683e0a601b01d7015160016e5736acd2601f03e91e6780684074f2d5d3dd74762d040f952e39eb989480146e6b9eb9e822882300b48071
            else
              if i < 95 then
                if i < 94 then
                  0xf9505c4cd413dc3f3c19ca031581bc4031380d500311800030f80c0b7980da40b779a836082dce5807dc06072c81df80b699a86733e606d63de4f300924f181b0582d5e4420600079420807942081aa1b3036a5af2c00d382d340f007dd9b05da20c0b3189a0396d7ce300f284108f500ee6001a607da02c7602491960007ce301d100e96180f0807670c80e0866491e07d5827ee07fa827e618d006898ce0fac0268b418f301dcc3043a9c13a7043cc2f00f0807730c1d5009cb80c0b960d8300b2403b186f3818136b02c078403bb860d8004d5c04b404d4c0604d3c6504d2c0004d1c12fa18cf019a086c78360c132b3de8b781b04131312cca0983910968f0363025d602c900ef619da82d6841076405908c58610291e7910207783d9e0503cf0a5a84e05203d0103bc12cf47938171381b223de84884f0601de4f383613d70486c0078d14c8848800ea16d62c16d7de706a353a07b990e84807582d1e777a0e8d45eb09c15902fd0911e8d611c88e88a43a3172004079420821e0f9c01f4420e162ddae182bc80b9010c04289016148a47cb094ea2e581f540e73000630023608f05c0a68bb44045281e3ad6b224005d60f222279c2930e3901615c841c1680eb422306e40b79d104f002a4c04f002a5c04f002a6cb79c0005bb82e201d452383c80f742080f742080f742087007f33c9e05a41ecd7d60539c054ec050195cf028ce0280c5e0280fbe793063014b3130e70f8061707007db3c89160502b8cf240bd38c60c698e65b58b6b082ba603a1900a2980a378984d80a7187cd787c039383803c99ef583ef0583e80db50736d6d415833dac0280ed67ac18eb1adad6d4f91b070074f3d68d5235054fcf04cb8410b5f36e0750c42de4f40b4f0610022e36f27a22013bf503deb0f87eb5ac902d2d68dad1415d230c4b47d1a929c60414573c8909ac27ba82e344b4044d266044025e205205851105a25b54404fb3ac15da39c1718f07bd11a80f8fb60fd6448f4442020e39678071cb3c838e19e17e6a75b79205a220bf022202c23060bf82fe2240452fc4080f702080f702080f7020a3adb548b5adac4586dac75b5a36b5b5b5805c75b5b5b0635d43a80443f63f5b74b1fc90a27617aeb6d6dadb58a20512302f50161d40311601160010c7ce32a02681d102118527810ad6b009a2bfc0449e759202004d36a2c1b6be0ec30b29e185913d6d5c6d00049011a066821a6d79849aa879acd4ec1581ecb0017387ca1b7b52fd7a7eff97eee33e9442ff22fd0a5f01143867600ca1d6f278fb58ebb07da0134360f852ec2080cd5faeddff52000fe01488b6b2716d049a5a0340268582931c860268224009a046f30ec928cd45f02f5e0b8ef043e011f803ca4c02aa97800b2f7f201f04c402e6934d2e7e5d26b9bada819be043414de6e475820
                else
                  0xff1aa50f07616f657ca961a18c4925e0d5129e4f35bfcf8e33fe7d8dab1738040026f387a354a07259dff9f7418f75e9e3b7acbd707c10fac1b7b577fe1f5bf47d0ac021d4c07eb912917fc02abc0fc602dbc8d802e06b703a8c0702cb3bf4b5ada8741816c65ac0e05969aa7b5b5f1950d4a16876e2c7075f586bc7597d7cd6ffcfb195afe61e3580ba0f3205805200b81d2ffcc3d01e64070b8d1bf847600e046b77fdf84836185cc07a515330621382e88b6be0dfe3a6ba47e317c9cac3af837f77fdffac0b7c46539a8ec63103c35ac657ce7746632a12058637e863195b3281c260001c1e0482e187b32b7b013a44650d91c7632582e188661a61dc58c4230ce4cd9d6b58cafb50920c301c980e5e037c00e560f41f700b770c1d44358071301664073b0c1701c980dfe00d000e961a02393d1f9c1233860001b4c96cec56cabcb847d0ac69628fa3d0ac32bf69e856c1d6573f61070b1e856158f6007882301bafb203c40b802e7ec47977fcae5e01308559be0961014ce0f77ce37fe3593d9fa602882bc18763ddc77c176a0726e380df0e19cd760fb8050786083e80140618bcad3edf406dbab98730753eed81c2dae85b1d1c8f9405c55e1ffed7d9ba01d6d6d42096c13809cc8f9e01a00190c3216b9080d000ca6184639b5b501a00194c30680ca61bb218943581664063f03aced257ba1d98b69e0bbf8c80f83c757f647dbdd62b155c020b82464ce035d8ce035b8ce0359800035785fbdf71c77bde82cc80c1673b1375b4fc277e033f9a9b9f16bbc9cdd0839b2001707cabdb5d7e90e14c466c1ab449ebd60281301b20158053d60c30e16080980008bf2802c025e8e5d9f5cfd5e5733e73abbb2af6e95bacb917dba573bb36d4006d9c2b08f42b5f3efe1ab6865ef3e1b365f9996d6d47d0ae52386de8d7f005d7c9f4080f8348882c513e02c51364631ef51c0b7a4640b7a4641a0581f360711cb45d10d04c0d05c4603cae6ceb7069ac1c132ce8d2760d01c1ed93592478ea6575cd98b919aa27abf01340a704883ac430b50cad0a2f6a046b9d1af847dc171c03ca244e0eba8392002817391c1d7d63076c0a100f2891005c066b8003b3de70580670230320428810d05362010737c126ea65428dd05ec0464244006c613fd09cb2007d60f803e0158b45c0ffa30c4087d632a120d86873ade0cae09203703c73902e0dbc60d8909cb07f489e03f31561a0c2f603b8ef0bdf1463863f09f1ce339c60fade0779d680703ade19f80bc7058e4131d0ef3ad10723bc116162d1ce01bb02c47391ce4b195d430010dac0e0134300810002201361006700b030910e8019c02c48848840029c082029c082029c0820cf61220e9c15201f701a4c03a201cbc3032866a1219860cef0920ce4029ec1592029cc000f9d60e8d59cd43f9817232d16
              else
                if i < 96 then
                  0xff7fff81ed809009a9e70452502f35b00e10252e0005c10bade0e8605c159858c48f39fc125702bd8125305e38273c2fa0a991f002f08246e0be39960759014a60503e7580708121300708120f0dc2b1c2344259e138715c138c0ac14d02ccf07c08900e05e103f2c0082c78b6383101e7f03e8c7f03e7c40f803e087c10f9031f014a80e0458b0f9d6d4ca9802860f9cb2a7b50993ded43af80218000847bc1d4da840c1113007c9064432046788e182908683044200c11d6264830446221f3acb43b9a86708179638479427013b80673350ffd78cb4240041b85c7013b806a335333dcb2d0966a00d98900c0cf9100f83b500b5b1003e708f59a6583b3d6703f5d6303b455f07e319a341c0b803b4d4703e3d431ce2d6890058188918702cf80e38167c0b05b85bac1f6a0976055f9a825d0156e000f60b7500d3e2007da825d0152e000b60b7600cfe6baa6a81f3847600a6b04f342705eb4061b357239c831d803039a87c1dc8051b809740519866051781dd0051581017d47bcd413300a17013300a130000a0f21001ce739d1d43eb4006c1f0a7e04e207ce10af78c10e277c75a1ceb2240445b86746908be3f3a7d8c00c8a60621011904c0a242404281448c7821f0380a3423111202de8b22439d02d03e4448fbc918015854bc8758222cd33a1f43779d03508bb918b47d01f87c18f85c5ce0ba3d1c3f3823f5a7023f5a7031b00caf60caf604657702dd632b78140c512c8e70c87601ed0962385f8d270360c6c170c906050651f028eb2052c3231811f64e998745d617e21ac1f8dce8c5022309700642b028da8f4b385b20732314171b402045c061bd0d7597d080088b8d81119fdadce8b259d675a003ed4caeb9989aa03db33227991a15e2439a44558ca83778be383b0029a20b8146dd0abce4800343a1c0ab6a15cddb582b379caf43069e9bfe5689f29c645babee76237117a101c0eabced6d6d41489e972e50507d02b46c41f5311b00ea904a059ac46b04a0396b6aa32bae607b60328413c0032a44f0193355f8b97ff0af0022d014e09902d689906c70612e03e0ac002122403ac520245202409ec158e15fc03247054c0494c0485bd438a3c1817119e20f2078432c078631cf3ada81f88090389e5817400481744048c8048c80481c472c24478e04b921c04b815c04e748c7793de7053ce0b10093f0093a30801b3100903f102925ac91703f015e7822c173c048173404817540498804988048583f10310ae0041020d603e8090a7d851050be03e809050ae03e80909ed83922400b05ce01205cc01275ac2ec33581256f3a318807532ba01379a99899a2f5fcc3c6b01f41e600b006301707a5ff987a03cc00e5708dfc0784070235b3fdf0cc72bc0cc601d7c0faa04bac6cb2657cdfe47dc3eb5eb0f6cb243634073702b4e95a5c2
                else
                  0x134263c070895f82d40178113c0704d02ef340bf8d2fffff
  else 0

noncomputable def units (i : Nat) : Nat :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        0x62c0ca27097e0c3a1943a12fb1838327f825ce3048648204b6c6040c82509670bfa18f1e12cb17b831d9425882f08637c84aec5d40c69c09598b8e18c94128b17003131825142d986261040905ae0a7b608108b4214f461015166829c081ffc2c8852f383f4c5880a3d407d60b021447c0f5415e8278381cac2ba849cc0393456c0932807200ac61254a0d6b157821ca81ad22a78438b835a05400871306b38a6610e1e0d2214b0210581a14292841830312051d07b0205060a2c0c97e0a0b140c192c013c227f031a58277c4f30633d04ee09d00c63e09d7137c18bc013ac268031738274c4c3062b304e9096c0c55e09d1129418a4c139a24d031350272448f0623a04e409000c46a080911e413a181010234027408201c45b04e750402889c09cca08001104138740ffe2190270401ff842304df603f6883809a9007ec1044134e80fd62030269701f9c3ff04d0403f307e0099f807e40f94133c00fb41ee0263881f103d304b3a03e187940963607c20eec12c440f6e1da0256701dec3af0483903bc874c0904c07780e7c120680eea1c9023f781dcc385047dc03b886f008f9c076f0dac11f140ed61af023cf01da035104773038c86980884206fc0d1410c6c0df619d0218501be833304305036886580820406710c940f3740cdc19001e57819a431b03c590309062c0714806030c3c0e01c0bf618401bef017243030361602e405ec06c1405680bc40cb5c0aae1760192b014f82e70318b029085c4060f6051f0b640c1ac0a3c1650182f814142c502f820282056805ee005030a9c0bd780a0414d017ad013fc29102f41027d051005e3004f909ec0bc3809ec13a01780813b426d02e96025204d0057f604a3097c0afd80942127015f380d942470207901a8848403fda034f08e407f6c069c11900feb00d3422701fd201a6042c03f900349082407ec4068810000fc580d001f501f6f019e03d403eac033b077407d4406720e800fa400cdc1c301f2b019b036c03e4e032806bc07b1006400d400f4600c7c19b01e87018f031803cfc030d06140772405f60bf00e8c80bcc17701c9c017582e00383e02e505a406f2405b80b200db280b5415d01afb016a029c035c002d1051406b3805a009b00d6480b3412701aa601640234034f402c4043c06988058208000d1a80b000f101a24015701cc0327202aa036406400054206900c6d00a800c5018d50141818002eca027a02ec05c78049a05b00ab6809300ab015680125814002abc0240026c053b8046e04b00a4f8083c0910132501048114025cc0202020c04a3c03fe03e009398079c077011c200f280d80236601e3017c0467803c4029008ca8077c0470117500ef0078022e001da00cc0454c03b2017008a50056802900d5800a70044019d400040068000500002007800028000000000000
      else
        if i < 2 then
          0xb4189888bd41b6621310179e36c8226092f286d5404c025de8da8209704bb61b1f812da975e3634e25a12ea06c3e44b3c5cc8d87689668b921b0c712ba171635dc625452e186b1644a6c5bf8d5d689480b761aa65124a16de34742248d2d9068ce449185ab8d19a0920cb4c1a29f123f968e344e024522d086800c489659e8cfdd890b8b3619e291212965e33b66241a2ca0674d847f458e8cd9008f3cb12198e611e0961a33076239f2c186596446ee5808ca4e88dbcaf81946d11b695de328b6236c2ba06515c46925708c95288ca4ada19124119195a6321c622d82b306394045ae55f8c72608a48aba18a331144955e3137222782a986230c42ca5508bd61084f0a9817936109a15162f1ea1fdd2a105a8e83fb45398b50b07f5ca66169fe0feb14ae2d3f41fd329285a78c3fa251c8b4e287a74a3215b650f4994522b54e1e782878565403ce850a8ac7f879c4a06158b20f3793f22b1221e4c27b055afc3c8c4ed8ab1b079009ca1560a0f1e936a2abea1e3c2678557983c6c4c68aab2878d09821554c0ef092ee2a2781ddf25c05446c3ba24b48a83a0773495e1502b0ed292ae29c761cf1254851ab839e04a08a35507398936146610e60925a288ce1c712498502bc38b048f89fe90707891a13cf10e08121a278c81c0824084f024380e47b89dfe06fe08ee13b040dec91ca273b41bd823604e708373646989b5a86e608c6136970dc9917a26ccc1b8f22d84d910368245889936069708ac127450d22114e24c101a412278497c4347e44a892e9868ec88c125990d1c110a24b0c1a2a21f0493d8342243a891d30682086e1233e0d0010ce245d819f121804898833d842d8911106784854121b20caa109e2330e194e211846508326442088b790648083a115e10c42906a2167e188220b042c0c30ee411885460600c81c104d80bfd1026208dc17f91ff0411902ff03f48823005f607e01032e0beb0fa62062e17cf1f28409e42f783e1880b485edc7bc101200bd88f6e201b817a11ec0400082f103d487f2e85de47a40fdd00ba60f3e1f74416d11e603da2c2d303c987a0285a587840f3f60b4a8ee61e7da16631db03c6fc2cc43ab878db859487500f1340b238e921e1b6162b1d103bebc2c5239c877d2858907320ef790adb0e561d6e615621c983a0342a9e38f873988551871a0e69b0a9d0e2a1cc3a152e1c303956c2a0e382871a60540c6fa0e2ef0a2c0dea1b57e14221bb836370283e37286c57850746d80d8a00a0d8d961b11414181b00361e027c235c86ad484f686b20d53709eb8d4e1a9fa13d61a48353c0278c345869e984ee46860d30209d80cfe1a564139919e0345b0270c3398684a84e1066e0d08209be0cce1a058137919703404c26ee32b867f904dbc6520cf8009830c9619524130019083291c25fe31d8651e84bf4
        else
          0x5309421f9b296a552793f3532d4924dc7e68e59dc49a4fb4e4b3b492d1f693967652533ed232cec24887da3c59d648d4fb3f0b3a29131f662167352193ec9f2ce624247d92e59cb47f4fb234b3948f51f642162811e53e1522c4fa3a87c29c589e4714f8514b1328de1f08c958d51b53c8462b19a3447907256324634f20d4a78c8c41d5d114f151713ab972987a2d47446e506a458ce11f0a0d28a71c23b94179147383d9281822807032c502c44e4e04f4a04e8991c07d13e8112d37c0427cd22446f7a04f96445cdeee89ede8891bcce93dad107379762792a2046eca44ed343ecdca3c9d4a87b1b7fb13a8d0e936fd6275121b86df9a4e4d435cdb0349c968651b5fd939290c336bf12724a1646d7cc4d6742acd89349ab48511b0f1935410973614b269aa11c6c05a4d284224d7f649a268421af56933fd07d35df9267c20ec6bba44cf641a4d770499ea82e1aedb933a105535d082672209c6b9604ce1410cd725c996881e1ad6d1327d035359a12632a0606af2e4c1740a4d4f80982480e9a9cd12555016331f823a1a02263d3847224020c75208e427f898ea211c30fe431c8323859f92638fc470a3eb8c71e48dae7d298d5711140f9e306fa22271f2260dce44493e28c1ad888867bf9834b91104f6a3068c221d9eb260cd444383d20c195c886c79a98324110b4f24305fd220f1e2e60abc441a3c18c14dc882077a9825c10fa8ee63038421f21dbe6065641aa3b68bab887fb876a96cbc8ff58ecc2d95b1fe59d7a5b1dc3c243ae0abf747786759955e78ef00eaa2aba11dd11d42555523a3f3a60a77e0747a74594ef30e8e4e8429dbc1b5d1cfa4fac4368d39e09f02869327389348c0cdf4e6a25e2819bd1cb64bc20337239489779866ae72592e5b8cd58e3825cb219a89c524b93032b1388895f48655e70a92be40c89ce0e252d919131bfa4a5aa321f37d894a7c643c6f39294d0bf94de023ef417f19ba247dbe2fdc37208fb045fa86df91f4a0bf4cdb023e9017e89b4e47cf02fcf36788f9c05f9c6c891f360bf14d8823e0717e11afa47bf62f9835d88f37c5f2a6b491e648b3ecd62213f916789ab6426e22c9c355083abc58c66a7905db8afbcd482058215b51a823fbc82b6134d87f5e456b86938fea50ad60d181fd0c15a91a123f9b62b4933f87f0cc559467c8fac00aaf8cf21f4fb155999c63e8e62aa033587cdbc55206648f9510a97ccc41f04d152b196a3df862a4932987bc1c548864e8f7530a8f4c961ee711517191e3db962971322878f644eea6428e36689da8c761c63c13ad98d238b1027593158715944ea86228e29289d04c3e1c407139e98663876c272f30b070c284e086128e06109bd8c201c0211376982a37f3626d330386f9b84d7a6038dec389980c021b946132097f636fda263c2fa86de7c4c4a5ee8d
    else
      if i < 5 then
        if i < 4 then
          0x2173f451350d3eae73f225d1a745cd2244b9b4c6b9a3c872f69716d1550e40d26ad9ba21c3da3e5b2a2437a346ab62fc86f368816c5d50de4d05ad8b3a1bc59f65b157437833beb629286ee67316c4d10a58ce2ad088214a99ac5a0f94294b34ab41dc85286629683790a4acb9ad0682148d95c5a0c1428bb292b40a6851664b9681110a2ac89ad01a2141d90059fad427c31dab3dde84f4636167b2909dec61acf48213698b059dd74260b13eb39e084a1626966f290940c48acdd62127988859b81424e30feb36d4847f61b96692d08f8c33acd15a11c185a599a9419cb0a6b1ee08335611963d290666c1dac79e20cc983058f3740eab052b026681d360696048103a2c09ac088a073580a580cf408a3006af33681075fe15e49901f0bf6abc58a01b17e6572ee40332fbaae52a805d5f515c95100b8be4ab928201517c05720d40002f72adde67ff95ec95ba88ffdabd5ab7051ffa97a656ddc3fef2f42adaa67fda5e715b470ff8abcaab6001fed579056b7f3fc9af16ad42a7f925e015a840fef0bbdab4679fddd772568ca3f88aed6aca3a7f0b5d91593f8fe0ebacab2691fc1574e564ba3f822e82ac96a7f035cd1592a4fe02b93ab24b1fc0171a564913f782e26ac82e7eed5c2959014fdd0b81ab1ef9fb9d6f4563d23f732dceac79a7ee35b6958eccfdc4b66ab1d79fb856be5639f3e34ad5aa93767c645a71525f0f474b4ba98631de1169250dcb3bc12d0ea1b7077635a01430c4eb46b3da7dcb1d61d6704fab63ac12cb69f4f87293595938d50e522b21a71a59ca3d62a4e33c39412c369c5da727f585938b30e4f8b08a715f9c9e560c4e2b337ff2c0a997666ff157e132c74deccaf5261dc9b2915df4a6e43601aba8940926bfa571d28068d692ade24c439a12d5b147a7334252b308f4dc66f6564d1b600cde2ac3236b219b8157d46cd333692ae88d8e066be55ad1af64cd7aab0235ea999215594682333202aa48cf606406552d13984c30caa221a7f984bd53f4314130942a5c861ca611c54750c110c22aa86217ed9842d4fd42f523084a9d485e76610853550bcc8c05ea672135d1808d4c1426203009296884ae46011526d095a4c020a41212b01803546d42540300628cc84a6e600a513d0945cc012a1a2128497f7542b4236c2feba83c846225d58505d031e4baa2a052060d975413f740c112ea427dc817ac5d394f9502d4cb9cc9ef20437972f53d74070a2e5e278880e025cac4ed501910b9569d22032017299397405fe2e4fa71480b505c9e4dfd0165cb93a9ba202c817261369405792e4ba6b080aea5c8f4d1d01488b91499c2027f97221323404f52e43a61c809da5c7d4bf501224b8f89732023e971e52d5404602e36a58c808265c6c4af50103cb5a895b1faaa16b4d2a33f54b2d4ea53c7e7045a994a4cfcda8b
        else
          0xccbdda852a04ea97baf09fc09baaf6ca132811ae5e96c25701690bd2b846a02cf57a45088c0581af47a10080ac95e89c1f3013d4bd1083ca0270d79cf076c0401af3820e4807e15e6cc1b300f42bcd3833a01d31789b063bffdc2f1120c27ff2e5e1c417affc94bc3482e1ff83d7865058bfef7af03a0ac7fc705e064146ff8aebc098269ff0c17811049bfe162f00e08c7fbef5df9410aff60ebbed81e9febbd77bf038bfd292ef7206a7fa3f5ded40c6ff43ebbd58171fe7e577a9027bfcfaaef4a0467f9e35de8c07eff3bebbcd80e1fe6c176ad019bfa9b2ed3a0287f4ee5da6c02afe9cabb288041fccc5761f005bf9042ec2a0027f1e75d643ffafdddcbac77fb1fbb79758cfedbf76aae181fd67d2075c2d3f96fa39ab8547f09f46d17096fdcbe8b1ae105fb07d1065c1e3f4afa18ab83b7e69f42f57070fc7be847ae0d5f887d0745b173f02f7688b62d7db9eece56c4cfb0bdd8b2d891f547bb045b11be9af75f6b6207cf1eeb856c38f97bdd5c2d865f227ba975b0bbe36f74feb6157c51ee9c16c26f81bdd332d745efc7b7c35ae03deaf6e7eb5bf7ba1edced6b4ef70bdb362d691edc7b64c5ad13daaf6c7ab59f7b39ed8856af6f63bda54ad535ec07b3285a7a3d72f5ff2b4d67ac1ebb9169aaf52bd76dad351e9a7aed35a67bd16f5d48b4cc79f1eba35698cf37bd72f2d309e627ae4c5a533cb2f5a04b4a07949eb34d6934f24bd6492d21de447ab9e5a3ebc7af55ecb47778d9eaa1168e8f17bd530ad1a9e2a7a9f15a32bc46f5360b45d7871ea4f968b0f0abd4802d155e0c7a8da5a2a3c06f51aab45377e1ea32d68a2ef8bd45aad0d9de87a7ce5a173bc2f4f28b4247769e9ccd6830ee9bd3672d059dca7a6c55a083b86f4d42b2b276f1e63a56560ed7bcc6f2cabdda2798d959573b26f31a0b2ad7611e632d6556ebbbcc5d2caa5d6a798a4581d3ab4ef96aad8d7555d790d5af8ea43ae6e2b405d417575b55e6ba74e936aab7e74d5d1da556f8e923a3ab2ade9d1d7474755bcba08e8e84ab7873bdd1cf955b0e753a09f2ab5dcd1741395537b998e78e6aa147315ce43951d4e5f395bfaa061cae722e25336394ee1e78a41b7289bdfe94368e4eb6d54a7d31c966bc364f33b91ed64ee9d4a7221a9e413a7ee3db538da74f9c666a7104e9eb896d4dfc9d3c70c9a9bd13a70e0eb536ca74d9c086a6c74e9ab802d4d869d336fa9a9ad93a5ede9b5344274b5bbc6a67f4db7376ad24ee9b6a6e99a497d36d0dc8b4927a5e3db8665de24afd36f6c9a4c95e36d99931952bc2daab2628a5781b4464c4c490eb672c4ce292196c898991d242ed8db131924851b00626084909b5cac4c088f356b71816511dfed6ab0228a3bcdaca603f44777b56ec07b48eee6ac180f59196ed54af78ca2759aa25d02444e6b526b9fbe89cb6a
      else
        if i < 6 then
          0xf525f4aabced78a48294f89dacd48cd29ab3b1ae912a4a6f751cd21745e18e9bfa4128a6c9d2eb47ed12ce3a59e8f6a24f274ab51df4487ee955a392890edd2a946dd12163a5428d0a23de74a7d183447aae94ea2ca88f25d299452d11ddba52e894a23a874a551074473ae949a1ca88e61d28d432d11ae3a516854a235074a1d08b44672e93ea0e288c31d27b413d11843a4f2816a22fc749dd00b445e4e93a9fca88bb5d1e53f5d103a3a2827e4a1db7744ecfb343b24e8799f52870a9d0e13e6d0dee3a17a7c6a1b507414cf834333ae76d9eea84005cd673dad0297b9ac67a2a051c7350cf3740842e6969e1280e99cd2b3bbd01c939a5276aa03867349ceb7406eee67c9d2a80a89cce73a0d0134399ca734a025c7338ce4f404b0e42c9c827a0f1c857381cf416b909e6ea9e7fd72114da33cf7ae41d9b0e79df1c5e335e4ec2cb84626b59c5316f6c4d6135e7cdd579aa667c05b8793514c9393700a69998f186dc04d2131448db479a1e61fd9b0b333f4b505b615a66b969e56c2acca92d3c2d759993657d81ae9d31f4af78b5cf262f95e1d6b9dcc2d2bc18d73a97f657805ae6f2f34aeef35bee5df95afe6b7bcb992b596d677970e54f29aced2db4a9deb59d25ab953b06b11cb492a1c6d614967654065ac1f2cb4a7fc3583a58d94ff36b06caf529fcad5e995ce53a15abd12b34a7403579655b94e5d6af14aa129c72d5e1950e538d5abbd29a4a70b3577652394e076aed4a2d29bced5d9943e53789abb12844a6ef3575e4fb94dda6aeac9dd29b90d5d493a65370daba326e4a6cfb55e24d594a226abbc9912943ad57692ee52865aae3255ca4e2b48964a491c846715c93f1e836cad0926a318059441246c5e6db1f4e4868a01e63e8c8db1400ec7d0919a27ff98f99228c4fee31f2243c89fa463e3c84713f30c7be904227cb98f691fec4f6e31eca3f689ec663d847df13d5ec6dd8f92242a58db71ebc484431ade3ca88ec0635b475b11d70c6b58e4223acd8d691b9c4754b1ace35088e9c6357469311c8ac6a98d0a237b98d1719dc45deb169e33487ccf62d0c64b0f93ec59c8c5a1f2258af3186c3d06314d2304874986297c5ef0e8b6c4ac8bba1b365895116bc3655b10ca2d0866296217457b0cbeac42b8ada197a586e7156c2d2730dc229c85a2d61b5451b0b414c3638a02166f586bd136c2cb5b0d6e25a8594261aa449b0b1cac353890a16371864f11bc2b6e30c9622c856ce618fc44f0ad44c306888a15701860910cc2acfb0bb221285436610d441709314c21787e2125a584290f6c24963084e1d884928610043a309080c1fa872a11f19835f0e1c2202306921b4843b860ae435b08036c159869a0ffe9816d0d0c1ccf302ca1908395c6057c2ff07292c0ab85ba0e4c581470afc1c67af90e15a819685efe42a702a
        else
          0x8a6a5e7f8018914c9bcf2fff9e244b798df45043d2ef2cbc8dc87855e2f78ce70e90bc42f0b3a1d1d77bde162c3a32edebc2bc8743dd93785490e85bad2f0a461d07757de144c39fae9abc25a873edd27784ad0e6cba02f0782171773cdd2f8c2e22e6eba5c285c35ccf74b430b85b942e9672170971cdd2cbc2dfae2aba55a85bddc4774a9d0b7ab832e952a16b3700dd21ec2d32deaba3e085a1dba3746e70b34b6e2e8ba216336cfdd104c2c5ed92ba1f7858b5b17743e50b10b612e870e161b6bedd0dbc2abad6eb9e4585565ac373c490aa3b552e775a153d6a1dcede42a5ad36b9d8185465a5373a5d06abb47add9460d51688dbb1740d4ad0ab4ace8024da07646af0041b3c2c8c0e0073675d9166400becd8b2278801559a3644a30029b2c2c8932005164ad91203f472c8aaf7ec7e8d58eb5efa0fd14b18abde55f9c962dd7b07be646c48ad21a7cc3d8775a354f7e8b0daaf991eef3614d5d613ddd6c14abaaf7bb7d80357524f702afdaad399edf95f0d5a64bdbdabccab4957b7a577f56904f6eeaeeaad055edc55d9d59c93d776ba8aab937ae8d737556b2f5cfae2aaad1deb9d5c1d55a1bd736b70aab3f7ae5d6bf5566af5caad3aaacc5eb9359dd55963c996b34a89ee789fd65b5007ef13dac52a0079e27557bd40083c4e2ad8a8006789a557f4ffdef132aa8a9ff75e26354dd3fec3c4b2a80a7fbe7740d4eb4bc0aee7fa9aa97791dbaf52fd2b9fbb74aa4ca572976e754774ae2eedcca8a295c39db93509d2b78bb7229faa56ec76e0d3d34ad0eedb7a792958b9db694efd2b0fbb6ce9d6a561b76d5d3874abaaeda9a6f295711db4f4dad2acebb69699ea558b76d2530f4ab0eeda3a5c2955f9db434add2ab5bb67e946a556276c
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
  if i < 1 then
    0x8c7572625e5b5a595554514f535041315d5c524e4d4a49454442403f3d393856463e3c3b3533303a373634322f232e2b2927252421202d2c2a2826221f19181e1d1c1b1a17151413111016120d0c0b090801000f0e0a060504030207008035faed5eab4b6c12dbad123721944c23015d2d366b2dcae16fb6dadc6a3170b054291409ee771b559cd0661a0b4572e964aa512692a90d432188c05e039a4c25b29371b0d66933cce653197cae4eea74399caa53a1cce06f368cc08f4773b1d2aa54298e47102bcde4f1783bddaeb73ab958a90b0200cb4582bd5aab5385c180a59ac962140803c1c0d058240e190c04c2411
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

