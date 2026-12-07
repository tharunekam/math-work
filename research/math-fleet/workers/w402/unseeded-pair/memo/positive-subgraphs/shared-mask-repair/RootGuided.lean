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
        simpa only [pruneRows, if_neg terminal, step, choices] using removed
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

def pruneChosen (rows : Nat → Nat) (tail : Nat) : List GuidedState → Nat → Nat → Nat
  | [], _, targets => targets
  | p::ps, mask, targets =>
    let next := if mask % 2 = 1 then pruneRows rows tail p.vertex p.used targets else targets
    pruneChosen rows tail ps (mask / 2) next

theorem pruneChosen_removed (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (tail last : Nat) (ps : List GuidedState) (mask targets : Nat)
    (present : targets.testBit last = true)
    (removed : (pruneChosen rows tail ps mask targets).testBit last = false) :
    ∃ p ∈ ps, (endpoints neighbors tail p.vertex p.used).testBit last = true := by
  induction ps generalizing mask targets with
  | nil =>
    change targets.testBit last = false at removed
    rw [present] at removed
    cases removed
  | cons p ps ih =>
    let next := if mask % 2 = 1 then pruneRows rows tail p.vertex p.used targets else targets
    change (pruneChosen rows tail ps (mask / 2) next).testBit last = false at removed
    cases after : next.testBit last with
    | false =>
      by_cases chosen : mask % 2 = 1
      · have drop : (pruneRows rows tail p.vertex p.used targets).testBit last = false := by
          simpa only [next, if_pos chosen] using after
        exact ⟨p, List.mem_cons_self, pruneRows_removed rows neighbors edge _ _ _ _ _ present drop⟩
      · have drop : targets.testBit last = false := by
          simpa only [next, if_neg chosen] using after
        rw [present] at drop
        cases drop
    | true =>
      obtain ⟨q, inTail, found⟩ := ih _ _ after removed
      exact ⟨q, List.mem_cons_of_mem p inTail, found⟩

def pruneFifteen (guide : Nat) (rows : Nat → Nat) (start used targets : Nat) : Nat :=
  if guide = 0 then pruneRows rows 15 start used targets else if guide = 1 then targets else
    pruneChosen rows 11 (guidedStates rows 4 ⟨start, used⟩) (guide-1) targets

theorem pruneFifteen_removed (guide : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (start used targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneFifteen guide rows start used targets).testBit last = false) :
    (endpoints neighbors 15 start used).testBit last = true := by
  by_cases missing : guide = 0
  · rw [pruneFifteen, if_pos missing] at removed
    exact pruneRows_removed rows neighbors edge _ _ _ _ _ present removed
  · by_cases skipped : guide = 1
    · rw [pruneFifteen, if_neg missing, if_pos skipped, present] at removed
      cases removed
    · rw [pruneFifteen, if_neg missing, if_neg skipped] at removed
      obtain ⟨q, inside, found⟩ := pruneChosen_removed rows neighbors edge _ _ _ _ _ present removed
      exact guidedStates_lift rows neighbors edge 4 11 last ⟨start, used⟩ q inside found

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
  if v < 117120 then
    if v < 84992 then
      if v < 69632 then
        if v < 40960 then
          (4, 0 + ((v >>> 13) - 0))
        else
          (5, 5 + ((v >>> 12) - 10))
      else
        if v < 77824 then
          (6, 12 + ((v >>> 11) - 34))
        else
          (7, 16 + ((v >>> 10) - 76))
    else
      if v < 109824 then
        if v < 96768 then
          (8, 23 + ((v >>> 9) - 166))
        else
          (9, 46 + ((v >>> 8) - 378))
      else
        (10, 97 + ((v >>> 7) - 858))
  else
    if v < 129640 then
      if v < 125888 then
        if v < 122368 then
          (11, 154 + ((v >>> 6) - 1830))
        else
          (12, 236 + ((v >>> 5) - 3824))
      else
        if v < 128064 then
          (13, 346 + ((v >>> 4) - 7868))
        else
          (14, 482 + ((v >>> 3) - 16008))
    else
      if v < 131070 then
        if v < 130320 then
          (15, 679 + ((v >>> 2) - 32410))
        else
          (16, 849 + ((v >>> 1) - 65160))
      else
        (17, 1224 + ((v >>> 0) - 131070))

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
  let slot := symbolSlot (reverseWindow (bitsAt data.instructions raw 17))
  let symbol := bitsAt data.tags (27*slot.2) 27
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
  return (.expand (tag%32) (decide (32≤tag)) (symbol >>> 6), atByte-base)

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
  if i < 87 then
    if i < 43 then
      if i < 21 then
        if i < 10 then
          if i < 5 then
            if i < 2 then
              if i < 1 then
                0x5539c00b0babf99cf148298da77c47a5bcc8764869d000f6115214c48e9462eb8bac970084a51dc001499d122187210c3d67b6763ddb2d86e1c4ebf48f08d980e2ce78eb1086202124a4308625a4b2938a4901a534ca0ca740a47610a1f80e9a1a052006903048dc98e885abd578681298ea2887a68132497a300817800080781a3451500221e3d44d4575146024372e5eea60001200012d8fbafe6f730e2d16c98918d26f679ad575d351101a5a614b205481d2604a75e5c00608ca9c0060b8bfb535f2e002e5c3bb6002e4ba94740008bc3ff6e3a000248034c57d2788c7657ff6b0a147aabdfb3be3ffe876715feaa40424dcd7f311d2d3539bc052cbdbb88f55c47b2f54f42fc4f4de75c4f6b78faac5788e2d57f2c54f0fc4723c58082042078203481520d482c689902c68990be68993ceeb8a9a9a2344c64b0c22a8554c11c026411c02648810f01e7891691489d85025ba31380d3a3addde19d850004e0152678fa579ce3a05fe868ad332cd334d01d3e1fd569953a90201f44001080010b7431305e6f0079e1c42d8b7082b9cfa00e0f2a1a4000790686800348152a04a41a907a43376b21aa5b82c2800b26258001649e08a686a56d6195094c26957b76421f042a948000520c2e53c0c394c701a4001882000e4905e4665b082e2fcda11f97a99806986cdaeed5e31910c136b144f6db55c0e36db81842a01a7d030a87a910a180a4c08b866ba4f442854cfe9bcf5b55a189101240522a7a4a74f000115b614eee87b5a2821d294a0a3905ea4799eb15d0c8fad3ae9101a51b365431f0dc8e142edd573a64c710e956ba577f16f1c687e04faaf7eff53a9e26f26b1cd0d0d4100f949e084214098472a9e378301b20dda5e0f42f16dbb4098045b0004b008073aba6b8f438100e70e66de98101670fd9fdcf1b4f4332ac24ccf27fc0614404273a7898c4864614510d9010fc0d90a2143a0e28a2884260bdb08c1d07c440407110105ceda1989449d22020388d9013bcb9f4ee78a684c04158dbd3b9e3b394f4d0ba98c64851006bc2510201c11de61301016269890e29a608510205c4880a2040b8034c8c90c22e5c98364040f000bb2eb81dae0c2020d8040582ef2467aa10203cb509851010ac27a789204059c9d125108102640080e0510207c02a510103c6edbb480108c99e28c8c4bd13121b20219860202c098c10202c0983b584c040386d01e70de008d6009f6010c6782174680c236de26dad1d1a35899180a682e5c8778fcc0807110201c80201c40203c0201c88e98710207c099a9d78e38e8080f2202040788a1260102c03ce0bc40202c4b6c082710040f0041700f380f136bb6d02800451802038e9f40101c35a2020b8126464a008166ce86ddca70101ca1a00836047ce7ca746db0a0081e6d64a0080e04d1b36da0615a3221
              else
                0x7c017342c6c47fa90c0404806985a804071551005920101c46c040711b0103c445ba8040b04743f220207802098a46d48dc02520211802b24024f90d384ed15002c96aea9ef2eebc00102f0103f00028055068c2ed7e3b3d5039820260044b7b30be0101c4600407075400b248e1f0921e4e034aa81525a1305c7bafb9f57dce13421636866cd29d0e868dd8c2020598f370a21e585402078d3b77a17de67da184040b1a67a02038d38984040f00417313008360084650d7dd7dd75e6d9f4dc5bf05801a4015f0040c804288902a40e949d2d55775dc220245829867186b306b55d7ecf4457513d4869c25948ce5aa25ef7088e7e23808de22239ec590115c31ec04788fe19c73af50fc47957fff7cfbf9d67af374fa4c2ed70dc2406c8447dad2ba25748084da04a4169010e2241a908a71010320108224040c80404804108042489bcedefb7bf2dc229334993166752aa987ba9cb668521fb96aab783e111cfc470015c4433cf62cb8e75ea1f88e25e93f24f7379eec7fdaf6b75d521c1b13c67ffc5fc2c808191268f1867184489b28da0da54d0fa1b2021e402204810a4d235eb3abafec897fcde047ef7f23a77bf48d5b78f222a8304448112240258f48aa0ac2e835e43d1a874000284a01a7a64c07c7c168d7714e8022357fff73df8f837c9f13a3aea1101701ead01a40a903a4d6964c8866cfe8c169356ae86321aa0e74d035281fbec5b451452c83d31a16d1565fc9f7bd88e6a965bdd347a73b211484d3a4f0552174c065366cd908ae1360286480f8ff8456a2a1a54369016fcfb7d183a9f07d24c5b2630627f77e2d9479ba78d4cad23cbfc4f4301e789626e90c03076f4631b45fdacda32429c9f6e9c9715f08601a4c6b999b512dfd202fbba00f36fd1ebc2b845d3e96b6496538bb5e57b1c28a457e1642a7bd6553f13dec214d5b6fbfe1bb5bad69ade63439850247f98000944e2205b1008903c150001966d8ec62d4041810eaa24ec66ed0eb46d78579bda805c3a00032fcfff31ae13780671f05c061f4cfbb401a7d7d49e901610003200032f984f554abed99d8ec69a7295dbb3060305f401a5a4e8800c080664002c231b400b4982a85b38206a740f4a946474114a877cf343227b5bbb43c682693390aa42e90ca4369f993745621d487d30886ae6a2a3d8c4f4f4110b6e9e91d1d51d08528dd688740f3568da72888d2ba8c5912a44e90105c31a9b1683a6d2000fe4770135c113d08d7f6ec2c801511d6a8b17460ad5240ec68cc6140003ec08d43dc08d43cc89baa7941440a4ce8866944265b2c20e800b08eb69c767588d0bf29fd6dabbb0505c807f4ebba8ce7e8200585b5c37a99927a1ebd3bed0400b0800b08377a7e0c62354a3fbdd7b9fa30126191a4b7dd3fc34421c744374a4406000e8a028a1ca543b4a23d4d91fa
            else
              if i < 3 then
                0x9627465a5025b25a5b9cf603cab442a69a8166077235de4306a51ed7e63c463eebc2956fc26059821c8bad15205410a20b75454d56bdb1b43440dfccbf75a6a8011c9a7c30967f0aa1c74354d34005a4e41e943307d0d43a5092d253b71a11e1c8453a1f9955caafb01304c5a9a9ac42696af5ba0a620801e0aa535db46c02e904f34d1b50438308290e43e091ca3970194c4647f1d36c04214301e79f62a00e80b4a00466508816350cbc63a215002390683fcc6a223eb42dc0de7e76de688bcda75aa00018020a04d23445b4f769b4e83da71d994ddb7763523deef3500239220609b2b5f568b09abe710a339a9a5f6e154caaef14abb0890614c6452414f90b28491dd61c0b88f5a236a4231ca9a6b86e5b69de7e8805af7e27f1132f840166008a10de95e46010101cd6ff4451e5444069454021580233975a582ff37000f23741faba0f45ef711e145144275f2c2f350083e05d7cb6d06d40101c258500040880a903a509602039f9f0f820205802078124290021782be6744d2ea40005eb8001041314165e440024b068c00a960028e000510027e0d46bb101ec816ae40081e0082e04d27426280af32235115008c65d7c4003f135c799c67fd3f3355ade9c8f771a5a184bf77bb21aa920948081e79beeb55450086e02d27a0d484f6cb86cbaa075daa01e944dd50081e0083626ae85d3a486c040712755088080ebe0653090995d5ca142c50e2110da626863683a944ff31e6f980b737cf57cb4cff16e9a39ffa95f0000c2655735b77ecbd42e7ff27aaa7fd23e1000186c0001a0cb8f24feee472b7ebba57e7cc731b5cdc26b853189a406111cf7d27d1897ad69cebf6fdbe7f88da623b9ff88f9b5dff2ef4d28f5e6d30023c7f7e98f8f4f5110873a1073a15d690214850a200e848a21c6f3f77a3ab7fe1f0803a1003a12bede14308d200924144071c8085750e8800708eb69bccfb7354e41eaa31e0fef2324f3000f904d882531013aaeb90a3e3a2f30c37f37db7ecec38b73d4ee4743800576e8c3108186bf858d2b85b7f18faaa54ac36130610912a4041f1eb4b7fc7cde4315a5116a4045c85e918a5119a4046886a945402299a81a9c92d495a7b4b76ebbb1f1a955cde52202079f3453921a93b6352a28040f0041f0fdd275d3daa5526a230374d9f167f9600203911ffded55aedebfc040f006902a600e90f40081e42c26aa10101c2d456e79d6ee02038dde12755400012000125b2d2554d2ad9692aeb740029823b4e870010c0cf4334c46d3e5b7bf11da6a677a974d01a53401fc551d4220d82d5688c2916a0102c9dd9a8110114c35b1d779bc8ea5d5ba27bcd9ebcc462311a975ca2002058e9d1058c02c479416303f0163008a110104c0105c0108c045db1d69f2d155e50101cd5440690101cc5a2bc034a28b88fbe90c2c6fbb
              else
                if i < 4 then
                  0x280433000670005f006781883b580a03120affa8947b8400cf0310082600cf03103fe00d463c021009cc03100cf03100cf031080460aea80d0e01e280d060401d783128eb94e91ef027400c4273e0c4200a40020325929e31468062006ec80ed6668062780420b8ff6806286ef00840e473b40313c0213e7ed7cf65e0015913caa534a7730d00c55a1ab18ac40109e01080226034c4a70b986806217e40420c40a98000acbad2a8001b18795b375851c3e0df8223afb40313c0213e7b53ac83d13af6bb2f61df39d7b5e2f175ba737d4df3b0eda98840206bca794f6d90e3b21a4f0dc86d00c443034a7481004203a41a018ba60b4478042040aedd5dbdaf6b02e168062ad084201f64188904a7ddde7420044f247758e82e223a0b88d47edaa5f851b9a2f5a28a28d90103c79ff25144040711b203480856008ce09ce0111c0114b7499c01150c665c3b286888278c0448278e044903f6d1121b42431010103c0103c0105c80f76056c044138022400111cbae686e6dd9d0b78c79bede41f6d8083e1a1b842610f4d31b4020240348086e1cf47339e30649d29a5554404071c3fcf2cae0c0423143e966bdd35856d5500102c0102c1d0f22a0114c398147cf5508e223522140d807ad346110f0208e0008360083e22624101b01100102cc5a62d0110f590ea4ba90123c014820412c02807c0a17c030fdd4c3f46c850ae059bf6b35aa760f21c23d2833e2fe5016de210198c6308792290103c5827c0440c011f41ac0419c042ec00407c1a8022c01e421c0b6c0407030086b8002258023789553ca715f70182288eedb0a5854a78312082d816d9a53c5b6188f78094f00205929e100413253c436810101c0a00081e2adb80101c54078060a974ecec192a58d0010e167e3c034a2289d7a42b1a77e2bd296e9276314448304448ee01d01695174d0a200bc4632ce8ac7b1d1102fa2159be288e2d22779bccd3b0a25e65ba4d4ec62edde6085e3c8a258d2535bce0930001efe307d688e12039181a5f8eda9bc6f75d1f61f06961ded93d21413c59babe7633c6bcee7fe735fabfe7188abfd3aec4bee7d5e9be6f50fbac870a19f63c22df6e144d0f73c57627b1cf774e67b89249fd5eba4aa0c0adce7a1ddd6ba59e80483eb9694e8aabfdfd4a0f0a62869167ffdfe8821e87b43c4215d484424b48309dc36b014ef13f423a69e27f39e2ab4bfcc3c0085971f23cbbdc724273eff9dab6ea0c005e526ffcb9aa8003f024b49e771eaba00022a2e4308005601ec87605b5fc680e80b481f5cb484b5cb4bc41feafcf74f5017a816a23920a308ef464721c3749853ede930c0744e205481d2094a2644af5c229548a21c03d382982050795331c37eed54286273b44016951ad2e2d744e2cb48295f9b72a06d1088f7afa5f60fe5a24b76dbb79aae3db5fcf4
                else
                  0x57f800006c71a7e99cbbc03f334774b68ff48e135fc2dbaa62a88aa89c370cdfe15f0a5d8a1f45eefc8f2b4d11809b0e8987e9ed557a5f72fd3fd3537d88000f4e76dd68ea8504ce02213c21020c1b9df5aa4713fe78dd1d74602046eae0516204025aa205e88f89afbf7bf5d617bb8cf9545e66b334ee3e470d022bbcdf48f67947dc7ad7eb7fb9e83106e802206fa0228037e9bf3355d4fef7301026f77983ed88154c0e04080e6c0882a6980fdde9bf3311c071611b6ec0e04080e6c08b5e957e66bb55e8d9f633e17c3302f877dc370081cd81101cd81109d608125900022baff69c732aeb1088a7e2008600b004080a2c40812351deaeb0f80a2c40820860a572e2fc8906a14054fed6177dc3044eb9cc742854d79b57ac06003320442d8b6800332044142fb5d00cc81100cc81100c3135e2953405802040516204063d0096c081781ba40880601b420440dd204421a404500332044602041b7a205153d1646803320440332044033204460205005802040fb620405162040600022157d2020190270acd0020240348152a0103203a4129b2020a40b48452ee2e53e2e5329d97d9ecf6653300ec86945d7794ccde5329cec513ba0d29544040b113ee1e7300be7c96e0c043f3fdfcdf11e0dd3343759cf7736fa79f5b83d9854a5a020b8020f95ddd694d7b4f3cb403e4527df00dcbb6f712ab0b2c5419ecde0b000b26d50411f6e191d3116c5737a5fb4f15409b8165a304ad6a91f62eb716d30104c18fcaef3503e105100096e0ed9bea07c20a213b50a200c53edf827e356fdd6a340e09e09b814485e0754228b81ee64b1d04f04dc0a284442ec049a028b67ddee9ecae225b408500fb2144480826307c51d00101ca984021ca0ebaaa0104c010acdb7fab5040e1ab155df5095485123e01a4eb76d18f70000924480019e0320028709250143849557c53aceb54f29fa6dde539cf107b909207b9092a8fdebbac969b582a9bcbb76ddb618c44b700c9022a8060cadbb6c30001248115403084ab8024000880e84248c05483d301901d08491a3471a3addd8ad0488007a603211a809231200f386b4dd003ae1af464880006dc94f29cc00d3868b6c00193220026544ec40394ae95c56d45513dcd39da8ee674ce0017959f53437dbea76dc2674d4d42a200010704701110e601f2c24a20d7018a5715b515cce99ce746fed47733a67737a694bfc878454d0009e42670a62910009b61241398ea67b210850c281240f9612495d2bfcf17268891ed70638038032804ee00e00ca03d60a140953e1088888b1c3980058907218f406280198001872427c033c044001048ebbdd57df46c836bcf16ee976687f9fbb4dd280046704b90188740002f253804049d0af728103d580e2e080210027483100274831097083103d580df603fe00dee080213c021
          else
            if i < 7 then
              if i < 6 then
                0x9108d39915908d17e53a44001d28825210a590905273b1d3a20000c882900e73970515e30312513127036ebadde41c003e40403224e5000f90100c9139101a6c8152a302d270009e04c26c3d5a80e9a6f6ddce1fbb7df16000a435c077b7b811000420afdf72ec470004203c9019527ee47e9ba6f9bdd072b64129d02d388002112ffae8000f10100c9138007480806489875300032001b217ce01cbce01fe2bd971ba5f4dd2e680019000d90100c913800248000880068937fdf1a00044003444403244e0009201a435e64ff4a6e3baf3806914b207201b5182bae3b08c60920804b718202b5182049b18248004ed072084126c608210f380693ae6366e6bbac963bab5017d69e81d20882520b4d901a7d3beda5399f7a3046475df03c91097856e0ac813a08080ad4489a61087a76280da079288f939335f491dc1640ad044806d444a2807a82e440018912ba00a1c4480ebc7c9403485cddb8edfbfdbb54764306db11207bd1f2e6e2690d9ee8cf41d0056a224074a202530093622403103e4e05a5c90283e4ed88dc03b03e4180141f211bb609d43e4e0e11c0e16c412b41f20fde11207209598f9036d88903de8f909d40f90a0f90a0f926a4ab904be542810caa47929ad7406922018a271ec767db5bac06902a40e97457ba0bc4c20a738e9812905a41a93681e9c412dc2cbc09d230406b04c90a219a0018f200112212ea12215018d202018e27296c1c8d749e85f777be8f6b4cd71b5a6f35b2e00024758d73d259100c713855296e6c7617351de40014a2bd4b90d02e0519d3c1c0348380abf769bacc2f27dc6cd14022e57402718110fb85000425d3297d1a9701d34a84ced22001f6e01600810000ee197bf7985b95454633aecdfd232cff1f55fbd775ceaaa85fec073f1c3fc37f15ff766354239bfe73cefc5fb8eedfcd3d200144e00a6a81e0e0a6b01e0600cc8114063a3b5f2913045001dae0cd500c01022f1f5a8a813a040bc282040005b7863a4e03b4debe5b07e114007458133680a0810374011037d011095f88103ee8814590002240039ececff450fcddbf91ecf9cf141ff3a0f29a9568a9969a65a5c75a461b359088a7f20f1c01111ee10211df102c4e3eaa1aa2bd1b04ce02207c91028ef969eb9f87e8df2d11408000ec39be7ad7c5a625c0b004080a2c40828ba256fe8c000163e0001636207f011c33c01e68a50f12f60faec2bebb8df2fe2f75ea98edfbdf6a2806904ce02207c91028cfc3aa73c4ebbca235d3dd1f5be0c004d81f5d295045fdee75d31578469ef2a0d3f0ccf199e01c09ff0f9c47d97d773b7fa6e9b4de0705da1a23e0a8d693fc796abbf4b96ce713c4102831ba68ffb9d7eeffee88b8fe9d0dfeeddb2789bf3b14b1cfffef75ea7b9ea675d351ddd3fdbbee9abe67aeef523d369f9fb68f16bb02c50
              else
                0xb742dd14c54602bb31227b3f1c4117ef672b0a109101212f8472f117a2bad3d9896223900fafaf86f800962eb4da77d80e18826680966be03c1d9c940f71ed310e9012f0181eecd48901a40ad0e08138cd88026d025b9c11acd6e32db5e2254ae3236ed7812952d9b102c4849337422019427684c288b6000806549cae5e8c8dab4f46539c8e8001c8001cb4b94e35102019627281690aba17c63ec5f09f89b92cea6b3f06b489fdaa0201972719ca284403304e1581100cc9396bcebf1ff002019a222019b270005905fbc33061c0ac41a907a42e9b21948a5233490524f498b6936a490d9f31430e004c93720287452502651b9387ee1fc8ffb9bbd036ec404c6f204c271382b13837236b11898a6409552291bd550260f9089003481ec00c893aa766f4832530152e80f0676740ad0d0806d4d0800a4834d8a680cc9cb89a00ad4d0888063c9fa03948446c9a45d6dae4a601d84220c02095da1109d3a113904bc1088382711c82884488198f8523d8bd8fe0c692f97744dbaad1f226a28f94a158cffe4d0522601a5c034e80a9f2209da06421a860421aa604edb9772f6afe3b79c500451443ea8f914415e46ebfe8023d347e7befa80577610548fe7bee08a67a3dd82b12201932722a1f19e8b53690cabab4772a01ddeee59a37a11a9bfd9895b159023b1ead7ce1bbe9b770610b92d213973b213933b2c74695d0ed5b92b9d08840f6006509d2385c08e51a7defdd04c172af374387392eea07d63b2ede6c2271a7648f800b08a688781f74e8a2ce9bf4df5be76e1f68fb3efc03322d38b2280e46074402b6d0dab9321bc070a002c21501942700d36dddb71d34a635c00b0854065c9c09498169d0085618003305e344b0de759c2ff03a200dd9fc2fd1fde3f60d146d03d38800766fbf67ef7e0d0506b0e000c5a6ffce04406902a6cdb776dc706f83c6b801510a80ca13b33e113c35100022a1800f134e87e000282000220aecb29800095379d000282020194271c7ebb65e177569a1bde635dd7c0004e4034a6a694cbdfd379df2f0d374a115f7db2f33e67f378ed497c0004e40403284e2f7f0af9774de1145c79d3c6f5a0d1743ac8536868a806d494b8bfb739fabf9100ca106a52ddd2d2d7ae28ab911399232d787b68196c6884b6c8cb4a001a2b3b6fdf68be8bd2b2be91a019e332028725203af33250011909bd2759819668e57cefcd8a11934be8277a6651a7ad4d328f56d7e9bde68341aa3bbb8fd40379129027419909ca99909c819959001a241c4fbd53907acd5517e321cec1842e89484e50ccb4056a4a5ab09b7ecf0355d9a0dca2142bb65e4bacc6bd27e19d661b2004a46bb3fceb37228359957d90bd7fcfda130e70f6827519920cc6ed305c89d111909c79996bc034d904c924204322f3140f6006549c04b44b005483c91
            else
              if i < 8 then
                0x83e6ff8da623362a423562a46c47df8ef07e078b2daaa370880cf2d901d7ad9283ae43c81bc93481e4c54846b854846a854917f7f8b5003cdad9225ee3be345c4360facb640fb4b642722b648815907901d0ad91a2b8ffc4ee8f7acd352efeec75cbd7aa1b6cd74c4516c8516c82880234600ac83c84e296c80e853484e496c8c28b64000f8f5e8d014801a4153eedfe1792ecb5617865ca836b83950c27dd0e15002691eda89d8821229baccfc1f9984b540a0e4580e4097c2a409882a403a82a4056c2a4581e40f062a4009a409d4b64ef0a2d144c9628b44180101201a442d44c806d04c855f48080600906020f8580a40df826403a626403aa2640792fc44403024830505206ea13204c41323b13202b613205a37f2722a11cb12211c712213f44f2f6dbdfdfc3cb3fc78d8fa5fc6ff1e19e54141081bf04880a1848889ec9c8809de00d2c39379c6a4c0608a57c073c224333a030640a039a11204dd5720deec7077a9961d3f5e7e27a03bc74298140c80e6844800e78448ec448436c4490ec448e61881cd0891d889026eab9007d7819120f262242b6eba5e119411202800b2108f11210d11121457202800b212c057207de57284401248040f0132c4484e695c8053b0f31102a4040f33df95f6ac040712f940556064073c224073a22409d6ae40024f8073a224099622421b4224056092460ae409d6ae415bd3eefbb8e8c2c24e7bf1e191d4060011201d411202ab032039d112002ab0320ebe0323d0785112a1826588910c260ae40488cc08908cb089096b2b97836982c836682c8434124a00aac0c83b002c847404480e784481e144480aac2c847384480e7444843b44480ac124866a1e0813ad5c8110509203860b206ea11204be112050b23b11201d411200492157720201802701cd081026eab107a75402098a1f1a65d427d6104100012403480039085e871085e0711d63a10101c0b7c60c140209805484fda63592c74140f44a840f42a85109603c020383b2381d3e0105c1306c6587df8415ac50101c440102c0102c88fa6ebaeb008808210096e0252d1f809f58bebe7d70f79b4de61e274bee78854d16d1e8deaba2c27c5419ff9f1e5f6ebbd1fe95dd3da3d401ff0faa81260102cd9c4783c0a3116e6a221208c5e06a6c800410280c11381e894c81e854c8040722d6203df3801a4142df967bab372c166506842c508842c90885b9ef767a8f931e96bccd766a47d88770580e90410158a0100d203a410405628043126f640dde35270104c0106c0107c5af038082e30e35ffb5ec3c47eefa7fddad46c06902bb34224150c9c0348152a03a4129b2320842190784259e94413dd09c5d056e684cc2b4c6a44a200044e5e0bc0aecccbcf27f91ce534a1f840644af8e7ad4b9a5a3a0f027645b9a05766a42f906c44a3dad3f9b4dabe
              else
                if i < 9 then
                  0xfbcee502776ee50993440f972b210f03124758444fbc8091480914848069012bc4f7e5a462fde6198ce6734441c388005f186da94004b0c7c5fdde66ade9f77ddc5ca361d6a4441a5f2c28610b330210cb3020fc32a210c5302240408800088000880008bc9a9aa5f0084e0085e0087624d2649890bb26b3858e7ad2dc1b830144023c4470c021786410e5012343f50d13b17762982125c54d09b402438936f61f5d315e8e8dc50a3097a3f67edbf8c6c1113d7824069ade9c8f7607a5bd72198e05703e3427c000e404030c4e010ac8f7fcdf2bcce1316065e32d50f41f80a9050081e02520b4f81e90ba51dd558aea694f3e9b5bd3eefd39afbb8ced69a8081e00d3a39af927e48806109c8df271a04b508208ce400f09084a95104bf82d180c1906a90bdccaf849348d31318503a19b3452b77d3741330e4380d2127405dfa77298b808b603718c91d9397478a9ed6a595f00d3a000223592c743102a4c0dc63240dae32448004602698ce00082e0085e5d6962ae800760b5980e35752e8cc609600081641e9cc04070e6a08bddd402058020987b7da87a8e6a0f38471b9a235d8d01a414fee7be40101cd98406c008428a908420a9040407020a0121c01d523222018227160a902621194ab8b3f36f3dcdf980df4c7c61a43059845580d3952f3df6d7d35d65566115603504836869205008162ab9fa02039d9fa81690609ce08080e3d75008360084e1b7daf4efc3b86dc83bed5a3087806908affff4ed8ea3b22215018327440182b9c6d0013e2ccbb69800be68ea68a210df0183ef050941f823842188444a79a9758f11f23f2efc2f6b07a935d3dbecf5194f440f6006149061add529c607ea4e6b11c0625a0986a5b222d1f43f70438145a09c2160b44c30f6bf482d8811d8ba29c8271869317827d17e1060f91142534da6edebbd8623d7bf0be8d375af782f95216c88801933f5ffd7d4ba529f6a9e75ef977a46cc63d42311e53c00461b0f3ee0c0d8a2841f26284281a5baa11e122206c21c210f122272238a4448281a4281a4d3088f02d109e2b4103c4ad146b102a41294401688c1a0945a0986a306820df2f7b7f2ec479d4afdc07faed4c35a753d1acd670b0d137f13761b4c0020915da98007922170eebc188a4e1b9220d4f81e930014105d21b492097c4240403024ef187bc69a1e07da672f037eac905406fe59212dd672b531b97cd779101a43d4efd40006400c84034860fce04ca542046226d554c46dba3a829a144009fc8343eec349100612140a20a20f7ec24af40143b0928e3e5df238f00d200c2400c2405481d2028c042b69e228c058fb7d44284261448132944a213de3f0704e223907bf5e24410e45024085200694414348407c9ca1f41f68f860d2fbc33eec640a11ad022079b022443adc3c806d53480008b6de9da
                else
                  0x41a946c8008639bd23c56b52caf8ce6f9f7ed691f3b5a6a00f4fb40070444031c4f5fbb9185c08b910b1e0115d7fc681e9f9eb04541101a3b4c346c5b935169b83c0dea22421988c553087a6a9fa616ff0298bf87aebe03f7723937b8141149812d4449c1348781bd044843291882f583c1a3145702335ffa382800731a70b85043e03049c12569efb8bbd67007e704c9f7ef8b041f67a0c21ed242288f3d48d1977ebca450ac728a218e050b7095833911cf11210d911207b8018c212e0018c216ff01942198201952021c191407123d11407123ffa9009808c48a078908c426fcc8a03891e86b4501c48fb580938204c046206c24024503c484620f94402472095870481407897e28d59c40100944063098bd0ecba1d3deba31a2032c4d5ec88442010552210c80419c56b45447930bed0006905d3ec43290da4c7e70448081e01c321102bf93842950082e08d99a122588840a03024e04cf332b22349c5202804028c4814a352fd480c6536038410205018b27025a88100e9a291800c593940508045640bf7b498617cc7f9be6bed7895fd5de639be683affcb98de4400048133c0c80ea810ac81c2071162190280c61380774063085f4806349c09a6564e10b60b2f1dbcadfc9f6e87dddfd440618b07932d353cff9ea8bbfa62a1fe34aceab2be6541bad0081bcd00843b1008214be5001c901ce05100ea9f9001c900c480c293a34e077a81c1aa0ce006a407380c400024006a4031203024e2c5b2701ca1c948e3ae0874383c0dea085b6fa3613c4a3e961f02827befa000dceb7fcdeb86211fbef3a1ae75350500d2054a22142085881ce02103bc0f40bc427eabe5e06a6332039439210b739207a03920fe133206f33924502c15fa018b2012b77f212b87f2d422826241c922e84503c728a0788e51120e49031eb209a6264e06f40220fc03124be7cbfcd51e0ff7312f05c0070c6640a66420e04e01a4047b000508001c8001c827700378121380e709080e18bcbde01897b27220df2c37374000649528e8620749812924169503d2022642749152494d90102c0edc3c04070d5c08b9100101cf37a50440407129100c493857b755c8a804f70d7cb8a6137d973a955749a8845301b403fa4c421b06840f38f449bcdf2dcba3101a5ca87078789bfab1db2d296e823fc6edde76313192c47a3b5bfcb74180e81e8846bdb081e71e889010bc01887a2ed73f60310f45da83403b07a241938b70080e20d110115c4f18232baa8e273cd01d53423ad1716ea826aa248080e4d7b910103c9afdce8a0085e247f85fabaf5425079a88b910101c41a66a16ea8080e487fbf411010acd63d3058b648424a043becb880e28b8915e84ad831dc89fe75440000c8000cb6689e1f14465a10d70f276213077b8d8815a349037eb49037f34912f1acf17c21a6624
        else
          if i < 15 then
            if i < 12 then
              if i < 11 then
                0x4821e75b8b80e31ff1e86ff381b802cb41fec024212c3641ffc0256dcec173d52ebf94e95cebd5e70370051680a102480b2c149c6bd2ee038b0923794055a125e9f8ab3f2b3d5f283fac24b102ad092c4130c07e705b3918823a4109ded06049137d1adc601830920fc909204a7092c7c8814204959018209211e9018bc5015904918069007fc30dfff8c128c2491f06049060490142049015804921754ea9d8bc0a082481b10248c0560124169f76c9fc3b912587cbc0794634f77059b7f6a04b9d0bb5d67430f293a607161246f43bdf3ee385f180ac024874273d5d38ff06800e7006f8209fa2b53675781b10248ce9e9e0f7729f8075062cdc1de01cd09256ec501b0092505849058490584942bfbb75df2a0bad2c7681c5049282c2482c2482c24896bbede77329343c8819c10142049229d159350a212b10d2c540f4e164604ad0923000860378a1607c48496806f81c9ca01cd092500c19d66843d01298248c8f80a0824a660398124889f703603789ee02619e67912c603213b7032768e155e7a175fcda0dc983bf42491f59dd723e02a54039012488157049036184928130c7b0060c24b5611d20c4e74f44214002ef18070d5884fc968b1355020fec09202b2092413f301c448f280ac82484fc14c8c074d81b7c208d140bbe8db92d543102820823024e8116574d0a205dd11d544c14714c5f68511afc6d3e6a20714104af4d7c5a25a1895f0000c990080e090000ed905aafe4b6bdd73ae79d829dce671880e40312203960c58ab0313903128465406289c8189488890ac0c4e40c403fe0c4a01cf062038e062b333c2fc069845d3eab58a60da206273e3a31a02a7c8bda2a8300e583162f337a340748614898129337641ea546a2017a728a62094c0c4a440c07a08073c18812a018acab031015703128072c18b10dad0620dc0062ad800079c4ddacdca00e987d34027a18e040bc41c163e3402c7543a3a88b9bea805a5a610a591ded31e863a150c05580c47be1f1d02ac0624d00d80312973c060b9f642814f053668631b51b58b7a8e51afa8038c062daf88d0428601c301b1201cb062038c062c40b2c2300c8001d93bac600b2c27097233000e383100e3831024376ed84006f9df00b2c0f05b15d71bb002cb72c0071c4f7972e1c42886c80df25e200df27e1b41445181a28d90e29a1dea0c48f2f2f67af7af70870d351001cc0de7ffd7ee1fa1f89e86109e270a28ddbf3683ac51f2260f23ebb7a21b264817d30cc94e037c2d8600000a9843d643be018b57deb1f59b2007140c5e401be02cb6f4037c0390132b03139031025083101570310252031025103129c2311a58ee270439e9189ccc040a73006903aa17cb317a6ec2fd18000c8224c732ca2054a80e904a4c8a880c61617c47eae8f899bcda35996ba6856177e7a62a05a
              else
                0xf45d9603a24c48d37ad065d370f000d100e89312e786f64101b009df9e8050c3d67000c920509d94003243be6285b22039e4a565479ec4756dffd2f47ca0dba4840d96485640060a1bb2c57b400609dbdae1bb78006880e14609988c8dee9a8c0f5808bd7dd81101a40e9b2030a2e4295238465623206d32325024e8d969791e87609d9cf44446c030a2e40d44344af331190a571c1180a088c807288c8cb62e41f4c344a3fec3c75c8e8dd81bd0eab606ca1a2a5d0ed164c0390464887598d15911c458369010901b0c8ca141f723441b562e40d94345646be0f3b68323bfd2be4dc00e511901c5919191112323e8140c58c0008405044654dffb49e47b4591ae0debdecff79afff69040465601ca232677ecbb060c0d8a464071a465a7000b100d30039844403904448dbd2351fa006c880812ac80807308080720809101a40a90aa4c099e88564061448863a0471de02841e245462b200244002442db48a56406144891de038e1e2b3a4600e387885ed51cac80c289100c28917a02330071286c87410185012000120846600e6b1759403482520b4bb40d4e20348152880fc0810a7803e3800409abc4e25f16d301f810276e8b4e2769ec7bce9dfa77da699c4786dd6b2001e4000247df2a67e1e8f65000711fbe2c000c9dbb9eef8b5d7580034843fa1cadf06f80d80c932c003482c6482c6485b180a349d5f9ed377ed381b0b7fb59fbadef5bfd6db5cce75d12ce7bab6000c2201822018204aa18220032bafddf3b5ae9001907c3f6b14003083cdaf33ed6be9766253d0fb388f39f1dc9bfa6ca74b36d840ab86081290608128860956000b2d24fe35f976c039e2e42954d85640018806970005101428b10203e030e8b6581428b1137a6ec9f4de741974dc3c00144050a2c57eee9f64101f0023fcf40013e861eb02570a9628824e06122295e3a58d956152500c28492b0a928069d04ea3d9fb67eb23e45dbd9f91d9fad6406142481b4c549409482d20f4b8069b59440b780690806dd112b3ab3908900d8089280e3444b403962258e67a9fd6030038c112c4001486a8cbcb1cd0e6db3517bc1c31501af044b5e01a437644083e0a039a204a03aa3a2b2160e4daf3a5d90a68452940670941e66102454058810cd580cc129800c83d607ba22284b6a1e0002254007907414cc1c5101e15c33b2b28a461a6108614e43eb438bc8e55009541c42f587856400088000880690f29003c161c4161c575863d00181c4e4303880148d90859b21660e2660e20807d683508c01d10c2d00d2a02a4c03861e589a8ae777e7ca7bdc7fdbc1b57b6005f9a6f92efee89ef01e660c203900c231a81e1a8460141061183bf830bd43bfc309414298014278029c8a84130e03c8405cd40b0539550a7467cc0790a00d40f0d41b14679d9b1a823374aa5f9c66f15
            else
              if i < 13 then
                0xdd610c005a0905a0905a090254a0926a393c98254a090254a090020e002061700cee018fd04807410480abd0483e7904890119c01ca412059ac87d192c072904817a9e09508256331c8d3dd09600824252e050444b69da9ad1d002078edf275b5a020385da2020389b3a8c76ed8b570561404e52d004130041b226edeb4f566432586002d0481b450482d0482d048042324dee5024e06106f586101c7a0907c02092202039435381270308379c3080e3d049101f80c201f80c24a03f0184edd67b67306c9861376cb010cc358d29e9a6614a7a10a698c97402178023f88439ea27374448f6fa04a541225bb76c129504b4032483f503f76335e03904094a82449375e4b08080e16fb7474602038cb46c04070b421eb000092565a7bc0004bcbd969528e803669f93b6187e4963c71fb58a187e41becfcfcbc075f470c3d208e9f9e97804108c6a0e40d600e44a205de0640d600e44d90fe73c251a83900d3602a40e902ee3c2d06fa0090001102569d918376c04944b7cfdadbc886f002959663a230748039620349a85122e160360724a0cd604212f921c71a85901e701e10e739ce5ae44365c68a73fcec594ae869ff11c4711e7595fb6d376be559dcbfba006c0e4956300009279ed7794034a20670423d003185640a9b019b901771b92550509b0c136814b102ee3622de5f02579b1791cf9ef9d5a3a0da5daf76752a569a8501cd3625026d029620348cc40167a47f3a47f79d6300e89a9682690da44a9c45a929a4b292533ef67eee9f54176d9f90b1a89a86b07f91a10a821716ede049a43cb2e44e79b2aef5929913dab00e780908418095901b234206de342440690004229ead5b30153a028534204ae342c40e9702521f0c5656d781e90c3420c3424cf143de650fa2e002a58386e66f000a9061a12b79ee1f000a907c19a101c59a119c8ab1a12beb404a333247cf3f66e8c7006cc332038d332d6207206646c1c5931455a4025599900e619900e419922e00022257c95f32ead8000901c698918c6305f0a077268bab4bb3ed29ab18901378cf458ebaeafac0348153606df2f2345f6e739170e316d4cef0accfd3fd9e2a97105cab81ee004ac82e755b31d0c36f00d2054a958b0940364584880d91612229de064e038f2c24412bcb0b4095658403905848983f28b0b496ebc128cb09101ff2c2d1ea91de722c25297e880780e901ff2c2500d81612807fcb0933e94a844ce432ef079841284b081290b094eb59038f2b246341e0e91758d9de461dd3ce0001249db58a1000220f98d4ba75912006930153a00022001b209f36ca001b204f04f29d9101cf27202b1272b20006400364cc4e475b2f8bb2d989cbc9d79ef8006c912031da682511392ace01a400689cb997b5158a16c039e4c42956030c5640a903902623000d100e89310203e03
              else
                if i < 14 then
                  0x8564fc1d804bb0003f1992085517ddc77b4a6e30ad68ac50b1a034bb41fe20e48ab241283a281cb10302c01cd4826580e8a416e96f6b8f530b1aed000210152ec40e9300c1241120d4d80c171a67379c6c502ae47201b047286c0c0b38bd370285462258e850301ca6f53b9cae0cb006b481ac806b4806902a5d18b9d3996e6f9990c830048300482c0480c072b430010b0120843c0619888366a11220205899fcde2a5be6d757c0db8844a0140c000ec1d91fc14c06059f1fd97e8b1647f4ae84e08066f3c0d5c02588399902f61990181600e6a1132e2c8fecdd00e821100ed80c660180e32fbb87b101d0422190184c01db0183c0a42240567feee9691384840f18060908807410883f4d08890424c000cc0468c00105c0108c0119c580ac0462c002af4222410c3012f2eb61b003ac7f76d451457dd350df51408600176172660250101cddad86c041f2eb69a6f2f977386cb8f700043705efc077885f000778bbb91a7ba5d6d34423e23c3701f4684440844130e03be41f48844095484433e403be57316ef3b99e8081604870003e4238062199a144040b03658349103ed0624404373cdf6ef7aeebceea72b9dc5beef10a3aa1170620d940d20d8f0d2579c03e48240682406a64020980bfe18405de6e40364824882ff86101f686108f128903f2ab92200f44ac8242950b04a0e8e01a7c06b201a6c0e8003e7c70080d1e00061017786100c982903598f909f61092806930153a0a15c60fbe412d1a83603518610d74add78061d048fd048500f2f1120d407029081e700c3a0900c3a09036620974c073104914007c3f41291e54e6095e8241f3e825a3f4124004c4005c4005c6f7e9b776d4500ea31000f1000f167bb6ae51c863d880e6209220d481848344064c14837a83081a883095e03a541bec1848862090620962f34fd0488728f8f7f75e3df79c3da0c4127f79e7f000de0252188000d510b6da5163edc0051de7216824056282405628244082440824e6fac7b2eb4f46bfa0810488104812b504829cb4ae838f00209024a06142d5a5e0942824af3ae9796871f380c7e824800334448620900c3a0906209062090081e2c00d2e0200f4e00081e0a6500d0e17015b6062c04071060a0de10c20dc80c201b24120f9b412442d0482d04929cd53aedb57c36e0008c0401f2c00105c010186c02af412241006770037903098755979bbe5c052580092a1846b505cc82906df861229754f3d0f1efa9a531e76ae7dd578f7a6f47e43d11779b4bf138bbf2e01f4c0ad3035186137bd2835e209682d0482d04abb85a0974f3de35ceb1ae8355532d1a0f18f59803e61700ece0620e1841990185d9d40d4818489bbfd9c0104b54f38bbfaae79edefadd13726fd9c009b23dedbb1fa62168240082575a31938ed14ed8157a090157a090147a963fb
                else
                  0xf8158255d78cf5ba02ad58204a7582c43c1721b2002410aace3024e991128800e100c9969280bb4308c0306585880c10e1018595901a47290123223a5629320348081901d2094a20214415487d22d4d90101201a40438800388003880010837fca71c023580042403ec1c40f868f81a640052d00c1871200b163ddc3737a61d7e0658800310003930fa5e0f866b8e31fab12000d6112021040010403ec1c418ac40205883c4796f2ced6c5c18087e066ca51062b105e2f5a94a7ab9de5ed2980cc2b101562b112030eac418ac418ac43a100105c0107c312101d30007ceb28120c648003485c64837bc348c785e4c29b2717fbfdc9e6e84a9c28b1b000696cfb63547e3d066c009621b9210481b820255de6ebc001a4001a53b65fa02ad55204a7552c4815492de7e2ffdf54dd556ce3074997112001851a3a0394a8460daa1f2d1b83ae8048c09063a418a84a0099837c87c89d00c1aa103d400d396209063c407da30400a84147636a77329e4cc00a859a6b1ad1fd9f5375ecfc1a0f42548165886fa8f92aabd1bca7e8e00a840daca859a3b1b17d9b93d56be4df7bf2ceff96ce03f2184cb3affeffa363597837522fc9862162642beef18af65e4f1600a85e9bff65ceb2e29ec32d1962bbafcbbe21b80c25467c44d8042c8002c8002c806901c347201830b204ac53224070c308d51c812b14c8915a75a2c5c02698003c409120c40549b371705fe5f9bdbe41e8060c2c90050b188ed077a87d2ff187e8a9952cf7c79ba01f90b2139b53c12c752c0c40e904a6fbbee7384e18a6410c5f38c7ea64800354448082902d203ec16409283c405f43c42f68da4a0cd147206a01e2509729c5b185e2f3a14b4a7a0e8b0d20fae12230acf2f1620221819a08e40500a640330a6453806980b208d2162c40a014c806614ca2bf0700330a6411a403704480c3a99062990629945080082e0083e1890407c08a600102cbac21e758040b1e3e23c567454b737c162d4c2f8dd5fea7039973b7a6a87b1603ec0c419a8324e49c4a01f6062724e2500cc2711200324090426403481889034c8290152e3034c82901c8269180e97681b7934bb3e4661ff3ddd83c880d926900e626922f38d0f79bcc478fade6f3e588f6a23bce03c0d343040d309d81b8c0a41fc01848b90ddf182048211206dc4d2562295a1e48ab2690a5600d71280c60a2c6aeb27b0f23a55d1afe5193d28e936ed017e0290252ec40c6080c60806c93481f95849116d901a924412b93480e3134b1bad1de02804d244567406ac91204d25400e5a69635aad1d6c2918728093430488148758c1d125444818b9024a0b900079d6445c4081acc8894062c5abf2ba5311f53f560d94ec0817800dac9440011814158003a2945def05e8781ad7bfa1f4ba1ba8780c50b573a8b5d2993764f79b4c2b27
          else
            if i < 18 then
              if i < 16 then
                0xe821bc7008560011900c10093879f6d1e29da3b8e3f5824001bb224061d6083160831608040b05b71888a7ff74b797352ceba9ae0c043303349308124c0480a01608066160aebbadd636006616080ab1608901875820c5820c5828a100106c0108c7eee6482036005ac152c004072861e759104850489c01ab0488c0e81052b202f7805da02405dab046000120be623203aa742b20002403e446403564641126ea565c0e46405da024238c8a4239a8a4009393a17dc03805e00675118867551898103083c21e703d380d9118120874812240fb7007e404a363403c1106af232b200b04320b9e7213997fb5a9907907c686db6e5f5be0eb65822ecc78f0707e23801608016080bf48c8353f79154df3975dae022a1706807e404b180f043ce07ba02c62a5a6f769dea0016080bf48cb58db61f6bc05fa465e80b80c1d22904254c9444d8042f0060804847e9e0853ad833c7a0ddc012c4479c4b0c7eb0448188100f91190191901bb922bd9590123205fd0381c0dda012300c180900c12c1015db3103ddb3913a01c3132048101201c364207a8652c404f70008c806080480e1510812040bbf053fe9fc675c07e08c81abc8cacf879d7f289d7b5d0cfd60829be0d00fc80962030eb04030eb047eb047eb048007825da03e38257203e1808867baf9adb16420304b04e4b0418c6db0a00c12c1097580eee409d800ede3bc63501be23f5824001c5224044b0124c04b874a5bd30da5012c41a816085ed80708b16d258c660be41807416080661608902fa0120495232069623201ab01f9204a8582b20d349840bfa053781b4602460bcd0298c750ec66617b77a28d34683a485480bf0048060d6080a15608072d60b10120c014bc0cce01201d058215cc01c6224466807749c9608ebdac6714072889e9c0f03800074c0b5820b58207f401c82dac21004f533c006bc0b58206d101d6207f401c9208f017ea61024980903919024080f26177e4bb8be513af6b61cebdaf6b6ef6b4d06df0096203feb0403feb0549f39f16cfb6146db08403086048902cf201d0582019858202ac58224044702d6082d6080b287f1202003781802ca18cdad1c9608948002ca10c0108c3ad0dfb5db61dad00280205929d0202d608202039b5c04056bcbb004b70042300b28af000ab202d60b6bdae000b288f0008b13c0002403e4030380603018e4000480be80481215f3006adef1c817d009008360e80900fb0091890a22f380398344206384090a464092a4641b2a46403564640d2c4641b2246406b041decb041deeb0565d6500afe01f601928d47081ab804b103ec10215a57125380070837b8048c1b177bdaffdfeb2c3657409b41c58d80735609971b8b299e9ef2f2c6b8dda02fc012c5596094fda5b0c4780da92bc1b8e02511676296e6fa3396e80ab560b103ec102
              else
                if i < 17 then
                  0x5094f46225eb6d7c678bc9848321480a4063c1faf72820ddca6feeb8143b1dc341a0284e38e018b93ea7a0fe73f29debfa3828ae1dabacaf0790cf57b5f4ec579db5f00610b513c4828093806973acaf1909f07a78290efe9a81f39fa4b94eb594333dd0f055cc0c9980b90884b8110c55839130480402014c744a037aa6dc069723b514db90d37c4aad5fb8957907ed779f3f4ea3fc1b318e817b17e3edf6b82b3cec66bbdf3cdacfa0b94640a9129b042000dc4950c79c488cb40f58733c0e16e008227185f7e9100e3eb37dda40622b9a1c4cdc402e9b611a336cdb6d848528c83bc080e408184074c18f174094d0213a05f24348903a80a2d13e0f866dc2c873e95a0a05c164129e0228800f39de75b9a87403492a0403bec056f876002a2cd1843610640af817144dd279d816ad03c44f77a428c820146602016de02051017024960446896962c5845a6293fbbe7487a1ce837009ef65f6076f1515e3080a6fba204545015310091ddf568a08d7426b54ea7a9073a584000f4721d534e31b78ad0407931040b433400115d2f509b7da68d7a1f4a52e7a8b4c7568d9f502a1040783000288b80eab01c0a27f3c75f812defd32d7d31c58ac281eb9d30012c14055f80cb3593d9f658534aa588e2bfa610a631304fd5a4041c84007370c490002efc080ec31e54c461a9d8f680ab60881901b30d9618b1550042a5d0a19873ac2b07a1c9cf774280a0300ca4380e96192e1f157fa1ba7dd575882526601c6421c80003679ca8a573611605a676dba86baec190d0d51a8e34e327372225b1058026c25968640028a7bd1857dd4132e1f59d65fd4112f54575280f540713143f9b5dbf7fac6660070b0271e140411c4000a20a01c0c006a6d0e75911d6241028809c51d6018a0a2d2238201028831bef4972331e3718c575628e08b3abe36f9ae7540883a0640628288db703d30114a21357fe0e49cefe61c9c07f34c501c13492bdd69f77b5a1801503208ef99b7095b372a900b14fd81007ccde852c154f9d6e9aa25413286535038994086144e8978a8c8ea87a834ca94c357ebf493a420c2e26dc9e475d099738c6e093ac4cb82e0c06c890888889887016205203673ad6242cdbb1bc436f6d4642174938b895ed9b0b8fa4c06c90e71087ac70045002a3b49c52201d0080a40101def84d6bba0cdb80a0320440d19b68e4b05046203925028810acf91a628000f814f9c57d1281c50201d1ae7f10a41283b807c812db00c12d700c08ac85ed0760b86e0bbe628043b0d4f48902ee04a8cd05e71e16213bc5b8880d582159353a2245c07a714024b8179809f78122182af1e13041986be9cfdf6b86ee809683778076f0c23927e44817782766087e8dfc178ff384ac007908072986e6f4c0bf004807e404b10df301c6c30952a011360e8f0ec0e880dc0
                else
                  0x4bbf10117a2789e2002201c70220e1dc40e15c0e21c48ee351684004440044b9ff5541f070ae2234b4f9d2fdab8587066223bd084f961682b086869167627dd1b361503dfda740592e0e0a79da45d85b3c9717da1deafa7480d78fa650975f04d3da75842a0048921ed5661aa3d377d026080e4e086780942b707ef4dfaa30024c31cd7958c413fc2b04c67213823210ffdfb95898664747db400333adf0c3fbe8bff79ff4be9e6fbad2273eadeeb56f01e5242b5889866407505f519e7253505fbaeaddb522c4878c94dce08fdabadac657588b66811137de9ce51358f9405660e44e2bb5beef56bd604e50d22412f42480eac3489508f8019120566124480ea0b0003912a019e8d079d8019c426b50e54a09ea1ec26bd89901a4129271000d4a1a0e051918092180d22460248604884ba0348905a423f8308908070352000259bd2422c26159118a5a0290e80f02c001e67bf43f5416000735403d3c11920581192078e739d650c08e0c2160ac6b0e13a07a4f5f16eb832e4809211a901fec7198b2846e4061b283d7b1806c1809c3e9b6cdc4c2b0e6001186d92cd7463003925c28bd8c00e1b701e028861cad1801c02f0033a2b59cd843ce1853c2543eb6000097138ffc23c4b0a58512d4c02803475b144474004018b02eb049610f8ca8002cb4712fd97f3b273b155657539d6715dd179b334b0bb58dfbfedf81c0566124252ad18e1809274570f82d00ed1975aeb5ec3de201c0a124ae2f1804c1804c1804c0e8409231e83017059c9b6826158c3485ec600705b59a4222240790c6eb6b74aaaaf9a6bf13afbc28c90d5085f25afbaa3cb802943c47a30a4220a0690cbea5060c884c8490c0690c069045813d05f105b48dd832e8000924b2221952390e06c444408523c484d21b4a200039580018451fd62261190edf505fbaeadf7dfa24079fb2ba5a50de4e43d780006bf003e95fa9987c3c48000fbe18f142d9f3dcf3f834007589eef9aea3d78283ab7e9a0e03f8fdf7e0c5d2341dc8e739246eb79256b3ff3bfe0d8efa469ef1e4bef7dfee791be55daffc65f66f7d869709fef5a87cef83bb83947eb5d62a06bff5c5d775bf62f814300640348680a9c40acc1889a97e1ceb12e473aca31f4bfc7bc85ae4f74447280acc18812f418813943080eac3089c400a3246832ed5e0b24f06b819bb7d3b7d8f41e1406faa1314532ee788703622a968943480f44794bb04aa35e34fd03a4562e7501a9c6a14081c4097a0c409820c4075618504e3e8132ac0008cc6e3ddf4b65d87e9643888fe811b43b9ed6a47a1f2bf8dc63e844b09c44440c67f9ee63e57e36915ecb31d200caafbf7a176021ed0272849131e10e805225400178f2f85a0908fe06224367244026082901d584909da049138e9c90438739f4194f413ec5b57faac79de24c928a2
            else
              if i < 19 then
                0x6a10322611120359be47413839508a2200030f9a8444480251135e0197032c0fe07f1bfc78670f03d51ce071b60b5d13e0cc701e22c52c49b02130263833b24581e700cb81948e6bef391148aa8d722913f3ba7de891ae44d00cb81900cb819067c79de8f79c05900f805901581f900a405901782dfa73819f1eb0f49c07d74c2bc902c805cfe867807c871e02c801c8d47051a98af5bd145c109e7f921fe85108553e935144223b4c861a5e82e42e486a0c6c03486c7c4dd490aee06fdc08d09836410011240581157675a457701655b5a579c301d8001b96f3890d074a456ac88000d1e0000d166effa8f4744b2ba6bbe6ffa6a0b07dd0112eaeaeacc3c009f81604479c29be02793d163e7ba5c6ba13139ad0ff5d2f2dea3a5f361e71ce15a95ab7d356f0afaf4996f51eafdd3579fea8691cc34ff6ad6fa60f5dc37a803ef4e7b3e874e473d9f411bfd7402eaba1e7226406964fc67f19fdb7f3993f662f0bad94642cab21c10d809d2e879760c87c68112058902810220002b3c15a20a24e547404e1c132661b0b9c10936d229727c5c365dd6519d5a2ca623e6ccb979c76f9d5e186a796803aface247436cba68e7f712a199dbf1da0f13b4ff74e04a8cee930e5d9d25a689c5e962fe8ef68d879583bcc3b0fdbe4f0421f3910c0220410c00b0222808c0012c0a18c00c022d18f7537050a604478f03f0cf958ce002c08a3c73ef81e3db9c7dc6c2e0f5b53d937cd5479b42c64223dd30b220003b580c9f69d80ca327d18546c7f485d0a1925be7e7b1b99ffed37be88805d4795f45104b3022087d6d389fb7f32ea5fe3cbb8d737befb59ef4db1d0b59f7395c1e9174f9ce49e676bd1865ea7947e8eb1a71233f9e6ab51eccfa24cc58bad47a5744a299c06a3308f0d1833e5e234892c280d0068c1001d2628ca31a80e04c444e1a412eb000110592da523a0b025d9fcddbb37b84203a5bad946757d685afbf78c1dbf3f6f1c7a1985e4bfa9357d6d036481138ec3f58b48f26e9537bb0f23d9fda960ddb54b0d80bf6b9ff0d7993ed7071184360d5afcf966746530e82cf364ff99a7ea7ea7fcf9550f05811000153642f96674773f6b77ecc842230d8288421258ed0d2e80900022d221e9a2a6d2492ed3491980d489aff1aff508927fa3effd4f2543dc2307598e4a8cead46621409eef5d441441e7a00a3d79a19f078cfb43f330e6e666303fdd554cf7bfb1dff1bfc2b03f80f1dbf4324c680a0408ba704fbe62b4251401fd022de836a1e7f01c052035a03fa04561fbd4847adfcb701c22bdea09324997997863b926498a1ee6649e2f04a283ef4fba9fce8c98d46f27324c2f5399f637033fe8ce7dc98324fb1b8d199924671ab57c901baa6f4f9b5ef500d7a045c9db5db5128800fe8112e702f63a95de038e04480039e0912ef845e8ae
              else
                if i < 20 then
                  0x66a9382676138266e169f4477ee7ddeb8fbbd71411622ecd2ff29f77b06baa177abdfe910d5d2c7ebe16dcd968f0255641f547dde846f87645bbefde9666f47bd720435b008efe37937d696aef94caffad8a3c0913813eef55bdb4fbef45686e08791368000a9300b3427037b754261a059a0f8c5e7427da1396fd5c23b8073e61341936a050ac774fdb80f181e05d3a1b55e823b50d5d62e1473f41937e32004d80a138e01e303c474e868a8af6a9effe7437b7273dfa1bf68b5f659e7aed97e68deb1f65a32e8decbb575350f1e7ecbcdeef9abacb89c8f15f2b000bb85de87c4e7b0a3c0253d802ae32d73f2df75764de1e32091c070d8f1fd3e9b77d1ccc8291e381beac47ab5bb31e02f6c62faa4e05e784e05e5961fb3e5b5f1b17ff3f25098c26c81c25c76ea2bf9ef25d4d7b74f5cfa55f8f3eb2eb66beaebbfde90c2c3b76d6969b135cfa55b5b37c7380d7b0ddbcfbaa1759136223242453b99fbb4ec5c17144b0af5d969761089220c09c4781702f0a0afdd94c83fe742858d02960bc514fcd696e375877f87e69aa32eb03f60b16edd7a31dbac29f446cd8b761e65de02bc0189c07ec16214901620c01f8c14911620afa31cf11cf7ff773a1801e012148f1621aaf0195c5ef8bfbb087ac8f9f3b35ff9d5da0b92b5da46ddbd396e1e5000ae74d7403dccb018199ce56fe8e162a7a1b3ffe784348cec23161150d765f8d1d0fe1b83329fa2ab54a6d52053c3c28e3d7eb9e1132814840be3460976eff906a099f0f6d550ccdbbf91fe10851d5b1152ac7222a878e1545c71380906ffa294da810a0222b8c1e41e8f9e804cfb69a01047ce011fb69be36c3d08c6789eeb85000a6397810cc99e6d3ddd7d02f721c47d66c5b33175c4222910886b3bac290cc194329e8475ac54132040d81423c2aa1990810162405cb908100e051758c498f0bc985cec1aa46734300440d520658d910ccd0626a09cf03d502100cb81977bcb757d1505ba4149a7defb547ceb2806902a4971487fb7e9bd064db5932707c97c9b47c1b3e0c4000c43a3a3a8b83648189125175b4a45f9cd384d45d6d28600cb10697032c7c87918449d06e581962a03a4c8c031035211498600486008b16186cf615237349b69400025db9bc3b389b13153092a7681a5c04b144000cbdb9a83a879d15b3c56b55657cab6fe253bc24557ccf7d18bb57e2753fcc3e61e50849815ce3836e00c947b8dfb1d74d75776643e4fc7ba96aaf12d9e2b5a2aab2be72a81900014d6210fa444252b413498b04745045791000320fa005250eff53487d00f6833d20fa52200b996b101ae9b761e22fa8a2bf022e4240011f0011b18bda73a4c6ac3e758d474a8025126110f2f970d839522291d035081904bffd40fdc2c1c1b860648c4ec4069a6d3dd358363a0485d481900d2e0bf40320
                else
                  0x9791fe5b58259ad461413d2c422d0972a3a19eff726f0f1918042597db3db3c966afce66414b31c002b8077465843c20ee53679ae5bf91efb1afabe7af3af9b700f74f489d7c2e720e0cb77098c1fc81c1ec775bf35836bdca7f81ee466aa7d3eb2eb73b3601221c380010b7adb53faf8dba7e3615ec27d3eef42eb226d00d388c0294066a89d05b8e56a256c12125978d8597a046c0348635348fc7a301d2204d83f340e9703ea00e933dcffe8fefc8c5be897588780fe6375934ed3ac8f27847b1ffd0d810892750d9e3379e8000ca4baa785d47d12507d07631fefb7aefbf30b51e03df6a1ac1d078451d68000c831da37ab4f738ec9b80fe125ca3200165b3fe83795f3ad0b8df1e6ae80086254a3bb3334defbd98025e6f476362ef655068b4c03f52e41e007d9e403ff3993ca3ff79d5c16d000150e6f5007475602a4b3ceb64f4ce4da571ddeda57da00028dcbce8955755b5a7301a220502050382345ee34ea8c4bfe5542c9fed59c4a880f762ce0fa7a86489871d7ee9e408ff53c47128e814931c201d8008982a03118e15018ac71291f065032bf00a80c4e385406771d29fe368bd56eaa92ea9291fab1511f6eeaf23c33ce84b03489157c2b040370e84300d810a46f9cd81085b93019e1d727e8d53e894498a943cef2167df9424bcd46400261443012741a5cf01a0f567fa2b164b5193284ea26c1ff24bde8790ce3bfadb550747bd0f92033f917d8e480cc8611109eb504b07fa8cba75052098ee15d35190cfb1c215357efbd555ee350142433d03d5a1401b5ef06000649a12514744c0001922eaa3204059d351908001904080f0db0e82e5ce80807024bac647136454b9f977be154673a5f4adbceb180c9e435913339eeb15d5f375d8de4cf1a92f897b5f5bd767f3d9e2f150f8180018679e5e9cb619f482298188003625b1c48c0bc51bfc6974c7cd8e37602b7348bf17e9d8d11ba479de4d755a8233d232d550f24bf6c45b379de3d5719a2c13714b737412090786c0d75956fdf58703c0253d9a061f1cf69351a50d63e67bed06c9bf189c1a870f5e68b430cb61e70a6385e078ca30f0b034867d749846cc2b63de37ade0719454001f9601500b8f629b918f2a30a530c8005eccf7b767b44573533bce65f733aa380cbf05ddcdded29a28cd3d2aaa2e56ada7f5eabc580e5301b24074b0281b396b4d795d3d4eb9a13758eb9a7aab4c74ae004997efcd3c2bfc35f9eeaa200036f831e939cd44b8479a9f797cbb7fd04b301aac028101a9c1af99ebb76ea31c469b4300ff7b8d746c9b7194cff5db3a8f35f83f6758f7ed6bf435461350247016561912ff5b2fa3d96fdf9f26bab65cf39b64b51c5de9e9e74ce00e583a6de079a8aa7e7b5150daeaf81238137f0007b0112f133a8cb7f5e085b9b30041c0d0d518f026964e8523
      else
        if i < 32 then
          if i < 26 then
            if i < 23 then
              if i < 22 then
                0x34d80e93695ad2b5eba56b1f0504601001e0e040bcec00773843ce4737de769148834791121172a73c2a34b555de27ab6a729aa4b8384851ccc4b52f5b0ad9950e438131112e6908bb4aa08c021a70474ad42289a47c0003958081d80500b8002381431806b80a15c0eafd355ac08fb9e77a701b9d35bb51a96cbd0703e10f3b1d2920cebe98f1c5868e5791d628908abc90d1d45cd557e7a7a1ac6470ee433ea300b280580b28059ad6816500735881ac89637956034244078129880f02d208a21e4dd323a322060d4f4f22147dac41a9030426443c6814bc01adc0e2108710c621347bd0882bcf91d293797a15a3a57b1b292c656918f34e35510fb4a5d0f03d29ed7cc0def69413c01d75db04275691b677acf96a53d21f82290d04d260aa42e90f667c76d3f99e9ee07c07000dd819486275c3ccc0ab25ac6f1baee5be71655a3107fa16c8b5a142d46759652302ba5c67c29a9518448572d1852a310a976d19b08a81fd87f3c9e542a215b4442da9d30dcffb0a1b6eada21491646123c881c0d888891dfe14833ac80d2e9d0b1453fb5a56b1b628dad53b04d4b0d9751c7ba5a94229e18f66784da783a3f342f94f53c27f9f372993618bf2abd3a3798c47c6f7534fb5d1daaaf37f796bc2a0ef680ffaff6d8df6fe08515d0fa1b84265fd3ddab603ef050218d0c0090c02900d20b4835364c05b1c60298e19fcf37fae3efe3e1411815ddf5b3a6a1793fd4dd65707632200093b800093990ef4b1afbb5634e74d0ec3da0a08c015154d35d0049d078c8a86010928c788466bc898001092763460970c02158c030084000a5684fa258c8e9516b101e0003dbc0003dac2dfacc860c02224689454140d80140b802a16b779a879caf400794eb0033626a3763b3fac4bb593d14b0c594e4400088341f7b48800210002108fa9e000b8ea5a000071d84b880d6e23a1853535e0be84573c5b4b4226c0a55aeeff1d0edd315fb7f937f46eb8f3f4c8df21d9c882066050d102701200a4f6382026050c2ed844e1f28931900019ec18042f3e4d79747f3939ecc8284638078c0f3cacdbbe8ecbb5d5c9cf7e180429ecb62b8205e0000863f5fb3d88c283f0139b2d72cd85cd6c03a7fe6c6bcf6e421e44c485953dcf67bfd725feb0f13d86238dc1e7b06dc06510013c44cfe722001b84b4ce13f1a83f5007b722d60b734a6e06c801e5ce6e63ecc6010a2a27aa776c6b8017e1f4280ee32fafb2799190dcf0009655bff97fa1be56fc00371a85b3c09f739f7fd39f5777b3a5babe65af6c9f59e3008415f1bdfbb4be8def6e76a30085bd46fceb08d08190c021647ea7f97cff6667b325dcf70300853dfa2afbf5ed9796fd577ab5e16c8b89180420023ca1db3d57cd2d50285638078c0f11d5ab36cf6cf6d4a1d86a8fc000849a39fc04b67b2d97e7c9a879
              else
                0x1f1b0202c9cf40201c350a2eb2b472099fd8acf7c32d51fabb43fd5de558f57ef5f39203c9687980522720d8a3d5a2ca6a32994d47eaef5e5f7af9c05d40242a1ef039150175009592740bb8025645b4c14bc847fa8cdb03165bc981d9dabd5b7ade70180900f8009015200959454001b91e4d757c75c6df2bb3e0445403c36f51c98440c0482bf80482e3004aca8c038c08406024add8c75b5c113c0292201c91a817244e82912d8df2b76301c73b684dc0a4f300a0b8dc72dfa842a0440c04807c00480a9004ac93ac4069321946091f831de1656f2ad6f38d640004a37fb1ac3cdd034a81fee254a3a18834a81fbe0168861059b280694f79a7ed755cf743f6bdad136ba2bc6c5c02903f7ef3dd0f0876b50022547d20bdc146d6262ff955061859b5b5b3100ab18001ca00c6802a414aef30628900ad63a451895fadddc2e5eeeb14352b010a686b105ec038fc06aa072305e181c660b6a8693bc118a4046290103b06c600d18f9871820c187222242acd91b2367ce05180e9d02520b4d9c5dc6ecec576a3de72d708b3e9df380033334c126eb4d6748a9c6d2399f99f030d23f4daf40e001c71fbe2d369155f43565c693b1a4e33d3599c9bd205724d2685a196f567c8a8004f3cb9c645484382fca09ecdd5be7191179006c7782ba47299af06e35901da71ae69c0075689951ab3dcf0a656ec2ead78dcceb330229affe8345466f8dfedac6c67e0d0605a21e4166da06a4001c9033fabf3ea4d52263ae2bd364746cd63f92dcd4982c864b4328c8e801cf37447f9aa866df73d12c75f5f8674d441539dddf1bebf30d96d3429394fef71cf3301828d715e43842f91d77f35d7c26ebad5f7ad97fbeefb3023a4505ba0a9b4a4a73011c5cd95323e4c8987c67d2dd1a60d6eda754ae9106aa0723527e33ca3c0ecc2711155595f094a08138065c1c857de712c871f316e99f4609ba222b44cab4634f34377bf7dfe71374815cb614500cb83906d00390168899059b620f492000e48b7adebf6e57ce04fc0827ae33ea8d2fd6210202c0c04080b3bbc71edf0100e429d634297e1ae30440b442c82c8503e005d601939b6c04dbac1e31bc63b8c7769150b460597ac8012e04c2fdd02bfb1b1ac30548f0ee6ea08aef382b1e1a45c3ffbfdb5fe947e0d0605a2184166c6091bcd085222668006f2d3fc0300b6043deddc6e391d1f77dd563e0b818c6900e1d6a8d39a8773d0005f1d015e54a01cd5414d71dc04a04c15d81aced15d618c84606940392dbcd5af225d3cc0603c5f6fcd1150e7d79d8851b190c88000c0e0000c062521a200f98132218e8000ac31464da8fc060a0dc00af0c5113af08ad800e288421e72a2d8c5bc1efc43dfc388b4791120ce51c7d46a718000fcb39b87a97dbef29da44480901a1cbedae77adf9867bf54dc1fd74a7620
            else
              if i < 24 then
                0x690309c02a46a2007173da062dd0236418a0b8188056d804856d4048236414a0f6a68960301cb0667eb40c07110301cbf703018b638d65d35a6d974f437da07faf34f6ab49c5bbb7a655819d7d99d80c07147080301201a422d8270a0230a02f100c1300c1f022d81705fb80891dbb4e268117eb02217ea022480e6f8bf9b322359d2d111b36a66c2ab218b7b2dabb7333a3b2100012455c76ab11d18ae8e47c37655aeaac13ccd8ce55a23cdde7641a50ccab0d980e23c0e33c0e34c0015c40306c030ac0311c031ac03c811c0e30c40028c03c811c0e17c0025c403c802c45c8d90e1cc0e2ec471c3b4dbb9a2e44384f1020603814030bc22fdf3fb6edb15e3b33d9f18b915c03070c620040c0f00c3737a0001588061192bbd95b6fcddbb00818162ce86eae32400d2062c42d49ed2ca0603c78060b73805d4025649440c16d300c16cf00ba804ac93881811037786658000f3b00c16ab00c2480a9004acd8000f2300c169300c2c80a9004ac9895018146e2219bc0737888001526015e1fe7d7a0058c6efdbc361e80af0f72d8800d6036ca761ad28529e4ec002580db28d8038af9f299c3744e073b8895e69e943fbe9847b8000667227677d9bea7b6fe98acfdfec79fd47f7b9b7f87c61367cdeb7ec37d8a7a709bf7a68b858afd380ec3c7a665e07980790beef870304cac31baa7bd7762fc5476bbe2c2e0dd607bc01c6cf30f37e71a03b0d1789cfd0bc9a2e34003f2bbaed1bea3747706794feecd80b0f1dd3fce8b36ff30de9801fe7cd5fff93eab8db7029707cf79cddd358d2aff20c0758270649f0264bc4644f00731f3bcd6002d9da07b4099ddf0eddf98c0f68433c5a29814641f0074ecbbb51d17f10ccd515edb5f26dac5eda9daf0dd398cc7d34f7f3ac607f501a9c01f001201f0012f27efd000ee74e3113dc0199c000fc372bc14f05870197c0014ceae3522518c3800861c9362b771f05ff4ec1fd8573c4b4ecbb24ffeeb7ebb5805870182c15fee6db72af29a5353914c56c260de701770048319f42d5f7b47fd9c8bd6e6729eaa170f9bf1b43b19c8921637571ba01b905cc9a07e7637517cc50bcbe9e2f28aeae6a6b6e0d0763028862608e1f16e00d21c6390d758828e610e732b7a6e7bfd8f98f5e5c004b1fde81f000fc01a424c618d0b67f4142b087e54efbb12fe3ad7edac617dd656f0db5b9ff7fbe3555f7897f9957f4fdaf6b0dfb6aeb1631317fb3b76f8dfeaa81855a3f55eff87c3750313602a401244a09c2cfc4fc755324d8ebdb550f6826d68c9a4701cd2380e3aeb1f3ac060240602403e00253db8f4b007811f00781e747029975dd6943c67f0127f01201ad0129d9d9d8700f80090cf301970dc6b128a80c04acdb66a0ea1eb22030002563f5cef8731f29b3fffa11702f48096766a7344537d6870201ce
              else
                if i < 25 then
                  0x24603970820395012028a102b0180900d2094835260010c49dce3044006302e362ee3a98023631748001a7471446cdaa823102380488002a43740183028708d90040c8003ec003dc000e2133bcb2219891c4cd3203cbadf9efde0f79dce3ad5767b32f55c7adbfdb2c375d0ca4402cf07a584610f104610f105c888a0710003e2ea370159a410c301c3bb54ebaf797bf777496e70285639c64960a0d8e719dd085d6b3e3ec4cdb36e01c71000514044e028a0b2b0187650ea320a024ea1f8dfa1cc3f028c0b2700d209bc1656028c0b2701836018460546c8283e3b7b2ae0302c0a80fbe044e07df0b2b7b3dee9d8a23e61b8b0198b08580063b87a2371ce8a04909ffb9c7164f5b5b450249b45024913611105024834385825c17e624c0051bc051bc0b80c1300c3300c3b255c91f75cc3dca66c14231d2ae74a8181e2e74b2bda174ab9d40c071d42de034ec2d46ea16e94d548dff3f7b7d1ca551908a0582104ef2a3209606e46fdf03e74d89e613830423169b57952816084101460413ac8161041182df8e7e47d6aac89d50411bc9aea80ea80918adf64c137aee7e32ffc5f69cb6dbd0f553500a30209de01a4129b00da019181f4c1c9c06259ab14cede174a09fa1e5e5d23d2827e881255501a40a930160839381c060d8060f8061396a2b14281460391b7bf7f66e059b05270180e6cd00afc1c80b081c8de5ecdb4a034980c0b34bfc00c146bed628160821380cbb12c4e6c5d92cfc5b57b586c472efbeff5fb37e074b9c9b8de07def9b77da6992e8eab5cfdd8bb37f3ee9ae71f77bbd4d59984a0037066484b002e7254d59980c0f00c232e6ab74879b6e4b0384a06059152983c034c6ea6820390205902069000fe0208100183601846018d60180e9601d200e8e02081001d200e7602081012dab9bbf0dbb264dcbbe9b6977ec14d32364103c81c8eb0579f67dd4cfb4a8b92badd9ffd9d8771f67da5bb3a6b0e161c86a00032018a0e2b617081b7cca76e6462a87f689852cc7d430380ef43883cde4744514550000653b3301ab032a1ab46ab0753c0000c8000c80a3c38847130be860c800210002900c507101de87101de8710008168e8699dd2c126d0428b070801a40f4000c8062838b4760859b2c1cf38a2ae03eef566ea9602a4c074a5799ecffbffd2ed71f05e14d6d86d1bcea37534cd2a51ea46eba193e88fb5cdd86c01033360043082243426c00a3c38887ba018b20d485521b48752214f9464db4003bd0d20a3686547080001211d4000240314184051e185bd00c7a7bb763ad89f9745a20aeae820e44b558417d2d47b8f4d4da1a8c80d2054c383bdf75911000289020636f7a800125e3a19b7a14de8501004904148227814904208227820825c16400348188656980a903a5c2a6338d5ae4a6758102881c68ae33ac4b3294
                else
                  0x167628ef6f8c9ee4d4700ffc032436d33b84374189d6f22072c0c4ef447d4097e0c4e32f369f80b04549c072a0c405142a56b20e144603a412906a436915a490005201d30c23d14230001d1e00c301100d982900db0612276f6f6a4791109e0c207d31427002f668ef9f366a2072c0a4e07ac7acb0001c4e00c301100d982900db06167755da4ba8d34467006e32d7d87940dda184060788e774cee88851cee8abc0005d796dd8bc2110004e1c89c560148be5cac00d5816de7aaa735a58500016a600c301100d982900db06108d776649fe261c1f8882828415340e0ac45d40e08c44d1b6accdb9fd7523c640e5c3080e541480a2850ac072c0a4e0002adc10ac05271c43b814a661eb085f8295afbbee3dbddf6101860220d2fc0a039605270002900da06101448a11ac00051f8030c04403660a4036c184a0042c55d8399c3c643b780880e5c30ac0003ff80003fd8030c04403660a4036c18423e403ab810e44bcc0fcb1100123c60001edc018602206e605201b305206ed0c201b60c201d81420007ce6c8701dea400ec0a10600e050910382f10105050850508381b1011032a91e440697194a0f7862ee3190c900261b910260b908c26a288c2545180f3ac651e7d970088180cde4227a73bf7e5c2e9ec0193402000a128e8088381102610192b8610261061015f8a101610a11bca3eccc2a94b734f4bb8596695c652acf3ec79ff1f162b973cfadf279e15296a91028a14230fe6bf2fbb5abb174708b9757496c380ea86101610a118dcdeca72ab506cab5d4d440cf9e6d9b3ec4d9b06f605204de142a9d84c5314a0f783d1421316c3db4fe8dfae346e029bd4c12c40e11c44406e70c207be14213ab142119b68da4e1c9b8c382f10c6364d0c8155b6a40780050974e6899570c23d1423251ddec8bf7b499ad1322eb1d78eda768f3cd1f4037f829387462341712d9bb551db26a259e8a108a05206e70c207be14291d3d23a04e646474d737e4755a82bd6a31c3e0e11966700196042030c04415d43df231ebcfed3f2bdbbbdaeb80030953ffd44378309de99da9f412fc1481bfc149cfda3f69a314c9994be1d3675387f5843eba8fb74cf7eb515d79a7b7bb1d6ae99a70efb4fc8a9cf2c966b729ca2896c9b3a9aa845764740e9bf5ad355a88de69433a145ceb04061808806cc1481e0814806d83081e1c308461f1904152133dc462e90ae1847a2842f942c4645b6c1e5aa03e2b8535415edbddfb44c9979859b0991c644ceb1f574db411b37089b66da21018602201b3052078205201b60c207870c2de90e203e0b210308c41d20fe7a24460ee00a20ecd122738859580690315c0328c45b9523c43aca30e50efff17f3ac990397092b2b8491acd546412fc089c03a61256dd17736df00e98490146089395c2481bd8088137844acae1247a2
          else
            if i < 29 then
              if i < 27 then
                0x9c0328c0301fbc108e01fac03be03cfcb085700fbe01e681eae59c0039810f281ea42b2ca300e28f45abc3ca0cf30220002207a902c8085a20d353ac996402aacb01cc80f86000169603e8825d601d6025ce59107d104b6cb5ad62df6238ef838387c0a4a15c8a545ca51d2d95ec5d0e07320399800055d80758092d96700015564e80fd8114780e64070b0000a9300eb012332c6433d0088000891ba3785bac1604416045e3bec383a8fecd50010e30ec3e2fc1087c06623b41be4067b02de0048c01fb02201fb0220c0221cfe5209b5cfcbbe67086de443de1560c5c6cc16680ba72de32af01df017065afdf65d1650224aa386ab07c1d7518bbbfdaeb91442e3b80cb28112580d3582cd0169660eb9fcbbd87e6dc21b07a1df6eecbcabf879ae0af8b8f190001a8cc6ff1fc1feed94c27407ec08a3c8c4768107a7d29866d6c7bcbeebd1b7cbcfa234ef703207324380003078079a055396b206079e7fe64460348459541f80c430a3ed3e75d777ef5dca9ebcd0623b986c8780ef80a8f2c066f9ba6aa5d39dfbe8dd21de6dd488a2a670e28a593aedd372781e6da0d56cea7a574ae803fc1e49178bc86e01fe0f2e1c07f83c81c3ca2a2d2a0c07f83ca43da6677407f83c8315342eb3e0302c0cf0af01fe142000220301c11c4ab80c470b3f178b53a78b5880e0678b580b1038b17fbfbdff3bbd45508fa0dc00301ce1d286a5550305c10faf66dfc6aa1eb627d5785d766de2a206839640cff1cfdba14ca0440004543b6a28d574dbed4e11e2dc95d43ba1174553a11031fcb26ae79d0ee454062d96401cf3cbc370870bb801b338bd0e0165f6b84c275f0a183832062b8063f806b78fdf9d9d69f77bbd95c1b6aedccca686176517020360050360487dac2ac87800a7007f00890c8012e00fe0111001154ea690003d884004410a419507a19b448dd36f1304f45c890c2e326de8691a6f70fbe91389a2203f80441087d08b904c868848008a2c8180e6afcc60c0c2b0a3f0a03da7c070a2003c4770d818167680f0e040dc00304c0305c00022552ef00940c0712c40784b345c83af03c82025a02e40dd61e4060f8061580f8e2e407281e48d9040ac012ce1720ebd0f24401f1c5c80e503c80c0b37a10f58d3a0e035f80e0640e0a4005380e1a40e2a460308c0324c0373c0301205eb71c05eb012070d20715231cc073d5c188d633121b803a104112812425ecb366e39b1cf7e86b8d5c188210f23641c060f01c1c8c009d9e355b6d8c3c883d609628cb88193886959c40c9c434ac250627926fcc765ff79bdcd97e04442a804806d0348f45480a24548de8ed18f47693bca2dc3dffd0214e3b9cb330ae01dcfbd501cd7e5cd5a667999e606de3bed8ec3e51901b40d20289152322e2064072a1a56b20348197e38831388a9592e8ea384d400299
              else
                if i < 28 then
                  0xceb03b58d730fabc954190b0925584c939c78e71af92d296a81bc4cf7d0e058548c058547c058546ce1fcf37f60dcaa642a34418153035401d226038f849243aa0007704c0703206a80c0920c092bef93ba35f9d2f7ff67b6b11edd27c69bb5aa818521474090d513a1846d00ce65d71190d4230860c8153821707eca32ec8784c79a45b3f5fe870a7d46775dbbbae337332ba6490a051c14e1c6b9021361c0d202c2482c2499b4f384d7f206871ff36cda389f437e81d830248c6dfb868e80742cd1a684c00084032609955e03260787d71f7dd466d3fd0cc0326158e380eb97e1773ecf6a9e6086341c1081c1082de672109ac600042000420004231b6a3a8e1389d9ca3936a3b8d7ddf64d994751c2fd367bf55bad16c1318248420e37273ef480302cec000fc6404dfcddc5d834bb19c8a8e954755f8281701e65a01a9879ca379c8f9c09e722a108c25cb2200096d80758c396b0eb948efddbc2f3e8f800012a30004f01be49701668cb2ca6404a2c640dcb1770b44cd68a4ee725bca3d847e28f544d2bd83c03b26980067913caf85d81caf3910bab0a53526a7fa3a140007e3813c393d02385244423828840f340b028a6b903cd02c72172ac632c807a3839e13d0fc3a50be7596643a8f9aa0018c0d2ec065063b8232de0003b8c0003b7c8b0083808d602c5532108d601c80b226641bc0ae723eb00d208880896a2005480366522011b19900e2f1904f2c000711800438077c9796640384cd1b47fb9b8097bd36fabf9b577a2b834ddb3239e8ce847d02e04ac34e2843d60002e4c09f47568f8b728ce8e6dba110012c4401fc0524a9e8f6be0e347a2fe6fc8e0a41f7466747881d444000aeb3c8e8fb5d668a1b721c040eb3d1d32a321054ea000c0520001fb0520c0520b8032ef0fac6b2c80525806031b814edee0014c62e14c732ae1e6a67abca5c2b80749eb28bfbb9ef80ca21803ed86df37c88600f8e517b4f37ca798d744f7ddaedd11c030078729bb83c66c8005e1ac963a1514a3bbb3b173543a1514b9a8a800cb31715744764f31c260de4c0ceecec5cd5d0013c3592c776664478b0b0520b03242001aac492efd7cfa3ac0221603418ca0a5e7cd1eedebdeca0a4000a5e44695c1603278ca0a523c571907cf5d7827fef79d7ce0b260302c2ce91e14119ca274a344350c0845bca0603891edb5395c1b80cf3333d8711d555d13f8bf2cc7aae51f55e2f8518b3cbf8bd7bd2ed7bce2c88e66c3e2b5a2bc5ed3d515f0a9aea9f59b4f0aeacaa22b5a2a6bab734f1c1de2f7aa14b2e0302cdad23c4bfc4484304588742eecec5c18189e4bbf48f15bd10208961426afc5d012ed66a03f60a4112c2a415ad3e8f4b830e0fc0a018260183e0184e01e403622364382310a68a14d00c070290e3580e9248710c80517800598c8079396030
                else
                  0xbbbdbba3ce41326c57a090d0c3321d2d77a161be74015397148ec3747a6bd4911e0b3325d3592a86ce9ef3e0b912e6e0e08c421c21c0b89cda0694d202c991720215019cc2121dd5e1f6832db3e897d631976598383c0d3aabf6ecef95601a400a4973e9bfd2ff40c0902a600e90f250b96f52704a40169f583c631211e44806a49acf49fb1b0546a01c014901c0149207a026934a9cc9002920af4242a90f200792050b74c10e520508207f85241444058818248b39e3e35ff2e6a5a2c9558c88e97b9fa1d809b19476fade290ea6848529cbeda83a595b0c751310cec655e21e8cdb0e0acdd3676cdcae8bfa7f6a436da2e8ab0054e485430b0029000d3aafef6602a607025cc93001e8c6faba3e8e961426566a01e0f95574dbcfbf1789bffbccd84cc6da70110610382313c8034f911c9099dd47e5e4e65e16cd4139e51c56b4d42f47f358926de756bea382c000bf321273316fffaf62529a7147bed4741e9775c553657ce2d7d4755cedac72401d71fbb58df20f7783d3b92d277dced8000b4f035324c9341fc64c970d4d8b60528f60300c601e192d63128eb389706c0624c4a23aca51e7547999e8ad696e69ea8ee5e3b7cf6837ed4a5aaf4cedba7701a6bb85f3f76dc3ca39e78f6c3b97bee072bc383cfb53551d07a5c97e0a3a52d08794e00142b1f47333d84fcccbbab066fb7d07a992cf723f51efdf9e9efb9ba647f6aa3f9dfdc1c51bf449cfd0f5139b49a8fe391c908702e205478df1a401902a60c625c8626a6e098903038905a41a924c6240980440312eb99947053c74705201c08814f0394e313607a40a5c132162be5594f27e793870c1bb54b8341a82e91944c0ca7ce35a087e1b55f02e67a9fd3ff7a03fce0321b49b9bf38c4800890ed6a4d9b66c0bc0b7591e54e27491702c5127f37a9fd4a80f0f70f02768d60015e0a089224f3b0e06c466e35031a900e413f81c266d9be187d26db3783870442941308c0b0d2306e8444480b08d3647497f5f5bfa3cd0c0f5c2302618773c032199e425513b50d678316480d368026001090b7b5b879b219231ea139602a5094701c0a380e12816f389648406060e88001a7d6379c0014506444805254c99aca0055cb6e53b0cb567376dfc64480f06099060990caf6757f521c0387125788d3647fee07e70266a862a27b5950621c381c38aca3a57f7aeba0600dd82639981f2586d6347e3e8e2f9cab0dacab5586c35f6fb7cce26d3686a032001c5ef594ab60f9a676519c5cf6cd81bc76ff4428e1d6e4da8e067038710387103871278f871606fbb08b32108bd184052c4026466d1abf1c3785f566655c148f382e40e97042e0d8c480d211e99df74bcef0bf372bba3a03482ae8e06034fbce444853686ca5577b7dbf13f8948f06049060492076849ef9c8ab0d579def077e722e9af
            else
              if i < 30 then
                0x84b22be8f027fc704008059efa9f37e65e17e2f55adbaf5b0e4cfffde6ee5fbaaada7e9633bc724128fc2eb2260195062003f20b9dc294ed534dd6fcbe0195052003e20cff294f5b98065410800f49569528ee0e092c1a400784140bf65832c294edbd41501a40a9240e949f8eaddc43880f45d9df42f8ca64f573981c09c91adcb98fba0702725bb0b706081001c92a7f8c864f92704a4c49acc63120b483d2608a5d3c57771fbdd090c1028a054c725db9a010a9c0e85357ceb28269321748852374fac72cf5586c91ca7e7fc478b03b33a236f1bc12eef7e03fabc443ac6e6e05f98c4d8e5723d5705391463292989f026012128010f247083bc3b4ae9b7f2a28f52bbef436e032007243f4812081b8002f849ea75d4fea540787b8788298f20986e1b7e8b53eae88cdbdec7bfa8893cec381b11c94d1c94d201c03a448403a4484054e724af2eef4059f156ba0869f115216b2494a25afed7cfd000824bfd4a6aeb1a23fe57d9c55c217621e347818c304218c502221ec68a5b6380d3e39687bf25d07c00209201540c05f116762aacad9bbd8e63129003493bdee81c018132ca70400e4949820072081fe1812200e38392459d11f46fbdb2ca63b530df1aa6e3129101e0002ffc9d0df120005f59ba98df9c005c5ea84f80a98b8a0030cc9c9b70d800002e6c0002e5c33bd683210161ac625c8b778de31360c3324318c4facc1263136758286f89b1cd95e49ac1fd00a497eb4f3ac80d2e00049ec41d7ffb778c00054d8000a41c3c5d9003dc078d27c98fba7c87e712000531800052f83b43a670b1ff7eb21edcffdd9cb60261145473fe0b015f1597935d502a52cba120b2613814150afe0fbe78af687b7b7b43fd8429e728428c649423778de71897d1fd6c68f1ae077ccab00171000463c7ff59401f9b7fb6dfde2d97fde27fc3bfb60ec98005f16663c5b7d5faca486edeb79475dd99f19ffe5f030b32bfe80b3320d0fc1649e502fb2fa392f472eccb9800063b1cbbf7e73427142860bc9cd71c33736f3e68378341a9c06f18950391464313eb3a3aac879af99f95da00c391cbbacd1de1eb24e8f00a1d861c8f0167c9f630bf61e7706de2d4fb01eb01d209492098c0551913d99763121104854162cfe584ff2ba7e3d3ffbb1ceba96a8d596262782b0cb1d74f9bbd589fcf64df659e9ab2cfb6a6acb532cf55657cee2ea3d8165dcfb44b12000307893a4a390ceb7b73f6f253189778c17d63589b79c00038f9f5f870a3b8e4cac317864ff71ae0500029000c906c018665123a574ae9101e4455bd3a7df9c883be70029e06199392f8fcefa555f2800b8b0bee7da27a9f9eb83ca8f14c4b8c06073ca50556f0125dd07320d5e4a1756e338c4c3911202c602490752c94cee4aac18664082d80075833548e186f0325852b83d65782cccbd
              else
                if i < 31 then
                  0xc35c382eb0162bd60162bce028ae38284cc98298e25c6240ee85b27384c92487807f766c169403caecb6b4c132d25300b2b793d692e1c0feead8128fe85a0b71c90c19685d62d00d98fc0068795424bb6052895f00bc0053421e000120b956ab0d81c5b8bbf410a31fb54fd561e070122f74b05f3733e63f8bb3f427e38312aa1258dd071606f5b0000dd9d9d00b151f013d5ab2b773f9b784781b8ee5be663b71f927e8eb8fdd64746b9d60400f000490281e3a762568e59a403690eb000091cebb05b8156abcee9e4fac969a6244288b4883e8e6ce9e4808b7c8463829604990920d83e0a040ff004ac72b0d9fa1e95bf421b07973b0eb70c59328a80007ef000570d64b8ae3280004957eb2aa5e18173c028fadcde759440c04896e37948a77aceaffaa0001255aeaad56a0700e913e64da3e53cc1651001eccce59eab79bcc2de605000096376ee8aafd133228a230a87215555a2166c640690fa73b7b800533358bc34c732a58f45c5741ffad5176a5dc31083e4f6f433e44002f0eb9d77022001f803a8fd831fa9fe0d5067484100cb81fe63b7dafbcea5d1ed74176f3049808255412a6e19b6104e0f19b2001780394c342a21b14072986e6a8742a29735150027645cce1aba23ea780eea1a064072986e6ae800a6254a3bb3335a23c5cfbef4fdf87025c4bf0e1b506088169ecee2ccf900d66c12640e8f1970b0d8b69f358c5890104195efb7cc5e7d8afda51ff8fab9f7ac5fbdf337dae46cd8c00178054b9172fe2fe3ceceaaf07f30f65f1aab0195082004128d8dbecd6729fbb02211fd2c8a8c0003a39b389c9ff88ec7d98446b39f77137e0002d0c25a58b135ce2b68ee2da878b282aaa09017611da533d1d0a002092425b38c640e904a5ca0013c05a5c655613817aad56339b6019508200412519cdb78010481a9b781258788008480104b7be856171df78d6722cdc0447fc6acc21107a401b329bd8e6d9b446c6019508200412d5a2ca767233b11680a6d917292cef221a92a8f830073f1274a4b4b3dfa1c8f94406542080104ad455a61be447f2ab6519bcfe1711ea7e1e4427645405e65e354eb679e0c0cc07b753d0032a104008258b0f6a784d101b8b38c00824e59aac14ab55c4ca62380039e17dedb735ddba3c3663343aad9b558478e9060ae36f81f130837dbb967817d1f87701cd66912a02389ca8c551b131a0904dbf0eef5c644065420801048288545dd2270f3a7bb6bd3d06753efdf11c235204d9def8634127b7e59ee9e662bc3b0ba3e76cbba793dfba033ebb8c78c7a6c38f5dc33e1c0d36104c682494d69476b4cd7bebdfab00d3610419d1d71ad64915fd0a2adc9cf6135459d8a3bdbe333b5a6bca967b8a6400ff3c8a845ca11045c831568a8edaeaf940652203c4b6af23c570515c74d7817258e797bf23c0ee
                else
                  0x11422f7c5fa4831c07a47234d0d58c614b1bc082b805c2781004004484004418037366065d0c066e41c83af38902a6cf8278384e73326500d21b9f03999f28e5ffe074371c0dfe0528e9dc3d69f252de7d83854686545ac64855a47e50e2d44da03e66f8254bb163d26c6b1ac64b589832e88f301e249c1ca57112bf5277e57e65701e3286f28950194664057a26bbcdf8090007278fc197e0ea33e81261e072859f4981e07291fdeb18253240cb935dbc0b03902e561bfbfe0ffe6dc0bfb2dd19ebaad8d765a970f17e23a2f2427ffdc048eb80cd1bea6490e61980006e000662367aec0ccac3613e39e83800a02458392b7e2f4182b354e02fee8261c6728dd065abf47f9bfb4fae75cf4b92fff18757ed7f4cfe39f1523cbb8e7a8d54091607249e36e7ec3c79efe86dd958068b0390b03956b949df73e87d071ea29743194480fa039087c679e9bd54eb1ed9c6424581c8581c807d01c8f3f73b5000721ae4cacce1304c8811cec8e910003e80e46b0ff74c43160721607201f40723dc2e7bbae33e02a40e904a5c0d481fe8393803903cb9e103f723168924c066cba065466f54321407faffdc265448c81928c93eb68c0cd6f8093026681119240d066009240d0bda400d21e80b2806dc0b13becc06dc0713b828d632aa8006dc0739ba40120a5d8b21e936342058d33c6c156358ca4340c210660020a01b704c528db066d9b008b5a005704af02260ab02260a7006dc0712c106c8ff795633e500db8260cfd8461afc9380db89678caa869e01b708cf04298bf0514ab5bc4b806903022030a202a42a943a5229d01be62209344f800038582f64056f88b837988b00006f7056200b1b11b0000957780dd69c50cf7590f0b1264723e01e1c9838159a01b0c06cb0493c17ff01b9c46c650bd2c2d63cc5dc5d1c160f46918008f8b3a2f177eeacd57e241c130cd9fd67da85e5babeab5fe3ecdc09c413807762d860b03ebc09f470cfc35f059f6e42c0f8f02c0f8b1d39ccd16ede73b521c878185c6f26063cf83bce313e09f9861490b51cad8a91a90066c23f209811101b8e8cf330b1a11102f8e4a018dc7ce97975786abf2f338a071c075182f4c1f8abf2ee9e28eaaf0bf16d80191cad3211962f811963581b3330c0397ccec9318930fc6c43ed455d7c7cef0696cba5552d4d08f8180e913347305fc76c709975914be55424b806d67ee7c0008a29264b07a3ee9d27c73a15de3b59f25eceabfef2782f02f11fc04cc2f80f61f2dcef2be360c8a8963833f33e4f2b40f8ce773786e4a4ccd565d97714c64000482da56f0201cbcf8dbac99ec8abf6cb89b558e79d6cf46f6f7d67b1f9ec0144b1c03c60d8e8f26babc5fd3ba0bf6ffc6a8ababf51d6f3670d619360058a2d9eeff9d8984640d44886176a310f8397cbb3283dac17701e02c50181
        else
          if i < 37 then
            if i < 34 then
              if i < 33 then
                0x306e780906e900955732ec1e19d8c99ebeb06ea809680be02881a4828b5617da31231a3d7ab0c5819118cc65deb31c59ce82131d80ca8144f0009f0281f017b31e378009dbf0879d68981e91a16bd689a2be1d00c8861ebf329101e89bdbf5ce195814405e0145af0208e00508600507e018ebb9d0cf605c30123399364d84d4dbb079c66301263012160a2160a2712f216d7332d79fdcc1ebf7bf7457cde0292352d5a21565ce6832001d9ede7b834032fc879274dc87043ad29a419713020cbb0a202f80a20292362d389b305f2b0005f9c41df60c97580017c7100f400f01b4d21363015e00c2e0002f360002f2e27921e298e2d2e34c615078dd8c23fe035d893d8e5bab617c601b5c35c1d8c82118142380081181bbe9c098b639586572b9d80a1ea564c770879ca826d63381c4d9d6b12650001c5632e47b1caf89e2e014bb95c1da807947fee000ebe25da3194dd602f1092d78ce7dddcf77f198c091e0921e0926afe395ff49eee571a830b280a48e08c6adf1bf3ac1e01cc7e75b74c76f297cae56fef2beb4acc7bb014c613743b4aae18d927ceaf095cadd7d65180008a47da63aa0c60b2b0b83558163c3b2de02950ccb2956f1ea82c63f055e558d55f7331eeab46b7810b700a02720010a300b89b00102b0223404b360924afa84adf6e1eaf495c00b663539b079b98cdc172c00a0b58de7198aa371d8cd699f47b5ac97fa3936b1bca5af508fc0e324d4e27fb51d8d5b97bc3676fadcf4cdf633d49813e700fa0490cfd02658dc1f2cedecbffebb43249b58de3207fa1240f2e725a401a4975902771680e45426c60014c959a83007e3a879c00064180452b3504eeea1e7407ac6f3b7dc31665dff8d41d80008bde667e713ef79f3ac6f3bcd8d1e6c71aa3faed6b2b66025c485a56e30764feb0002bec51dcfeb024c930b4a7bad2d9874d0000055780005559179ded5dd3faf8e04db8e96e0a8c782482a31d024ca80e1c10806b80a4f04bf95f1c601ae028fc07c653c700d70146600d70145e08700de09dc2763bc070e0a4070e0c42508318e300d70140e2223bca9fbd26c3c035c03ed95b0035c03e78001b80f8c6d8e350f6f18664c0b02061e7021461578a6609e1712e01810470006b807731100c0e270922709207963c207963d274fe83881c56c0248f15c3823139ba2226f74748f13a42f550b3f6342c6e9d6328dd7303b640880bdc248571d0880a490cb563002a62fba95ab651eeac63909cb0023e064611d55b4a91aac671903fd092d000110b82628975d9698cc75a633554b79d029608c56ab4b4c6ea534d519758127cab001a3030088300882c088283b002c0882be8c73c460dc0b86002c08ac15ef8bf410f38c1804407a48c4631d7afb48c248fa7d66d5a3336f182c0886bd56389e77b4fa82119ea472d00c8d6058
              else
                0xddd31a67cc78de0d071431604ea57c1f1b1a8305000110002cf66ea8b7caa9f9da39f941caa80bc434b410a996165e809000584cb2ecb0c0581c658bf288e780013f72cbb2d34fa19fc0846335f2a56a56e14d0759b01c3af6680bdc34b463399243fbde9edcb1f68f9ed8dfafb83895590fe304d3c7407dc6ef3182112c74e63b6712091a1a51dc2eb43482fe034b56773fd3dd3fab8be3258b0694e8cd2daa0f07663042160d2160d2277a67ccf3edc3fcc7f9bbf852466e1fc565629f3dc047ff6338b7c5634d57ded6b455c98cc76b2ae519edc9eb70c20c51fd617c4eac800096af7bb60ec5e4d90aec3d64c69bff1b168a2a39fc1d89729c034b471e6303183a2153b101eb000213d639f82ef5d8eb9f55050002168f13c98726af587f2647fe863b8f93c9fb0bfd1d34727fff2ac499700d2d6a203ce01a42926225a270d2270d20a0ac0722d98cc7003c1a41a5b9d07890b802fcd380690178869017b8696832200492eac5b75bc4d9f301e01dd6000421c05c716b8630014a163aeb120097900483440090344009402458690ceb46701ed3806903f71196863f8909eb0d774cc61a4d8000094f63b2bb9ab704802cfcdd08b644c7b204c1f138271383723e3fe3e2c8989e44f618130ec8a1a40cdd55bf76ea96f76ff8849eeccf62dc07941bac0841bee084a31c686c0024806968124034b42b46fd551e6da8ae6a50a5da555f29c034b4908b5240141e20459082285b49c3341a0a507410a59f12091a1a5a150dc705fe0696b13f9e9e98e57ce4254484953ac00eb8807a00780da6909f01e801e0369a427c004d9e7d16572bf06bbb8ac3706160001b6cc1c2a821138694637e05000090032600e931e450001a8c87eed62a93baacafb46438120075809e04b800d70db83bc5351360035c086921e72e400f71541080a98348122c3491148e361a8d18691ed06e95e02f10d2d7775d4c185b0711433df0124e1a409201a5aa5a25b2890456c001ac001dc7ae2c1c0b888881480f398d217bb75de6e5495458c690dc0027a0e6258c6144b0521541089c3489c3485683c1a43c1a4bacb8041ea6defe57c8709e4381711110d3fa8e4b0e0acddb531a6b8c381b376976ada636d48f5932602f70c2d024c81912cc70daa92e01a7ce71201b5c064a0de9032d18d2123656116bd33c22921d05dbe9c0125466da303d2282d780bb773983498117911814914969d6370328cf13a1c0be030b57ee1303d22a2d3babc4c75ca5feefeb453ee06930220d990325017c06101491596ac480019000191186111861118610b0610a93e385830a0be04e820280487410027ce6303263032160c2160c2160c23313d40b6b0a16b475dc62fcc0b514b425348180f78243a0202c4808101650f41d3972ad0100e049758de713e779c4a92e6d8a6ef0681d7f79d6
            else
              if i < 35 then
                0x6b51fe239fe60fcbd0cc130c779e003d722cf58c9a1ff031294419ed09ce9565d7300fffb3763f80c45f0380b1c1375cc25c42f860d058c9b2fdd83683bb1ea21123d3501ebf77cee5d387dd4a6093a0c0d2c7a085148e0389a4701c44701c455379d607a515064c00694d421300bd02e03c0348152608d224028147638540a3b1c11f45cac23e0ad62e152afc2b433e77ddbb94063203f4118a01c0949c9f1890d01d38460682fbcd1585154d91a6a69b06a320adf8e19e2f44b95832800070b209d252742e718766f8493145ccf0eccb117ddd4e87b992101b501adc0fc7e67ffb5352f8c7643800034582a05fb8e0558c7015a00cf608cb44a28066b1c06b51101c0639c4af67efc13a744054e1b000187c2202f5c71bc4aad555ccb9f55e0bfefdcd06697d6f5010d483396f133377ddd5504930cec61d19467de79b66c90f8340f643380f64379e8004fc488519f01a1261024c11a8a493a448321d11e005110290c3876c3ce87680034a2d801ee13ae40dadea046838d9f4461ee1ee1e4f9dd8f47a3c6c3f33233d00d280e67660f3b1bf972ee003978bf2e0d50dc79d1e897ed5540344038d90d9e92e0c66f3f0d2aaaa23bc0283d8339ae7f2e0d58b91a9407d4c5a50f193cf08fd57dec000adf355d5d52e8cfde0d4ab10a01a50c4c58ec76345047d8c3c25cc4cac123fe1be49812cbd343de3d199b4949d262c9d1cd067bbbb5a7a943c00e781c58506dfd31b7e2d1615d42a3282c615cfb13ecd761b89d2d6d4bb3d11e8d57d59fa4d60d53aba4d8dcd0d2b6755084aed8dcdaab4ad5e74b18aec67a06f71f555a32745351ec368ae2ffb37c2e275baa5c4ec3f9b4d8327d66c9c6e3403443180344318890669018dc451b64807bf90d08cd929af2a32863e88c3dc2140fbd63d2b7a898d8058c0214f40490202c0eccef408170080f00813073e7dd219dfbd0202c7379cc040780498264cad1ae63604039bd8100e6372d8424920405812490210cb1aac606f099c8fb1d8d22c7faf809204039630204c0201cb1d8e00de484080f096180d8c2679b3264cd2c2124082b2c7635eccccf9b0b17e84e9d654a7f9a4782f0b87ab5ee9aa027d006231b8061f1b83cb4060309819be3241d2a345a700e2d205e08710650071065207101780716bc23a8264e01c40fde285a048d0e208a81d2d2179f0f60e11638143b1c6cc9811503e40774258b3806920e2318cf01014b729a2e3b96817807118d34c663319ab807d0388329438bb40bc0388c60edcf3f31d0ffa99f8eeea5b4b3198dd72bcc61758932800089c038b4aaafd44079c03881fbc54b47c17838338e050ec71570a13a1657064b4d8eee61b55cf798cc73acb21c3a8615c00240edf5f9e9685f3185d624c6406902a412905a510ea717125211d1262d3504646ce98cc7dbfd5cfe37d
              else
                if i < 36 then
                  0xb0facb06f47b5d561ab7e50194880f28c14fd56cfa8a38328881e56cb7f5e081780001f993f1ab6230a0ec0ade6cb59b44ad808afcd8d756f7a10f2260009c1545b002e0ef694dd5df57e49f9c1a16378e3de7029101a4d7e4966a0a2d5d0f002a65a47a5aee17e6f060880015961f68d951d852dcd8db1f43473beb026c1ce001c60516eda69a8fdbdbbef7c36069d846c8a226c06425ccde8bf76a151869b4ec891e72aa8a42422c2aab90843e0f28428a9c65e3e3bda0798098131ae3a16742c53d328e0dd6ad521906cca194e6d11b18580c807c40cbcc570153e5200f881929de3200518fd96aea0c4b8294abbb5d63f9c1fb41a340c836376a2bc2c06413f0d969a19fc0e44b5db94a0a6b83c14d729d04b71a7b81c8f0194c7ea9dd9b9750c29ef0f19d1a80cc3a203ce8559c0a445a39465007c40c914a32ef00019067902e2ab407c40cab487326e63960013c3f7eccf6d42e684c12100c800c322c29f1314f72f3b3be051b6a690f043dac2ba23b86bd0f8320006417aa065cb55eda9a99e96a61627135ce43aaf17d1a67ef42ef6742c588c0c92bb6b680f881904b4874cf077e86460640908065c5c286c647448006616f6b004616858d49c22eb1f67e49f9de702407980454803e20257d4ae98ff175e2502604170db90e5a4c56ee3b2b7426d57fd8e6a4e8c730dc6c2e80a342f1ebb52df25a1e4d42d622120d500d6500ed8b63b1de782300533c4c422002fd3cfdfb39178251120d04a22402c57cbcaae54ba01df04c6d440a1bc96562bf2a5225d22790286758c813a4249d1aca01828069d447980358cc6c8eacd3136365e2cdab8b34afc33f2a09056ac9368957a348034413803442588918dc5d6955a03441595b5aa8f36b08888890670603950e3330cd338ce74924ca6d1190e0833036e93a4d050c2b0e815c5fcf152daea93638b1aa1b4e9a83578c81524ea2924e92035110880658f0b1ca7d2cc1fdf3e4d5fe0d064e4c293932751ba1fe37261ac9c2240189d13a364e348838dd26c7a312493a00072b1e772bb1d8ed7d63c9f83bb1e82ebe8be7570280771d410bc9a95fd5d61e174d1200030d8051a758051a798051a7d873f3bce7443911200cc30274833d8249d121d02a221100d0654189489fce5d4746a2924e950e4483225249d23829ebe73911200764209095d092335d4a61b7d4cbdc8713a17ac973d3513a0e824eb3bf993a3dd68f686e4886e148085d0603369d80ae358911b404c243c6542224189d7a34a8f222419341495c02fe719d2ebc0b05c28cb86410bc00064d4199e03a5341430740640e820b4502d42e078a569467ceb447980f2887e7707e4bfceeabeaf720527066d2b946406473cf2879cad1d4b9f3ee973ea032a14edc0c497730003be26892740493b6fb9b2e572b480bed1bb8de326ef25d
                else
                  0x8e68d967fcb74600540187e30cf25b0c36e6ab64a5aaac3ad21d6c03f42886872afd876f1a57d0dbb0878ca320db403c180033883bdbadc0a04076b0004f033767db1b83f8c94edcafdf71603c1cf3e433e4e576b377d6f9dfee11fe4dc5a6dc39f994fecfa3875580dc60742bf6407c3e2c06db12ba706efb6193a00032000325a0dc27d3febbf7eb5a12c25680cb1bcd790f8394c3b313313b7de31e038ec8dfebd7ecffdb944acf847b836669bbc23dc13335c8fbe21ee51e6f0c9109430c088647c56f610892cc088649c2442702b0dbf99d9598e8738d12f171c26e3e71f2462e8ef25717b39d774ad4bd2a5ccef9fc3c05ab800bd8cebb8257cb98b1fb3ad64ad369ffea749f86bf0b0b2d0190b47829167be7f4751d23c6e5fc1f6cffdb910f98fd4712e5dd466bb1f85739a8e119c39951fc97f1e6aeada55f77eb08ce14c52f02f56f06dcbf4bb8ae4106f2d3f4df4efd0a19360c4178fd56ce1afd51917faa08199ab1cf6de7bcdbce6b2d0405cd9c9724f1d6d0af9fd4783274650001e8e1da8e0a80c6e3ae3e71fb8f9c7c62d5430027513a0556c7000f606e8f69c277ea8ff9f72b5317d87fd3feba52d89b8267abae3f75d7007f47ee8dcd2455ff3c61b35e4aeae8372b7cfebec2b9fa2efd1e545455bded3b57bf79138e68fe3fe97b894680d2620dede8afe171bd767e0f3db6fe0bc1eba8389e813e001362eae84ebb2b45e8e84f1f39eb57918e7e25ed62f6fcd7575761bc5c8ebac38acf76bfc73f4d5da5dd7154b2be74673b79297c8501e001c098ce1b55958e791f83cb656bb39ec7d55795bf6e9e56a78f2b7f29eaef2f9f3bdfdbf957d074dee564817c5a55dad72f0b61eebe37a12f23897d3ff47ffad15aeae9ae4710f84c071984f0dc0101e72f6c6eaeafe7f3eee87834ee1d47708101e477eae33a9931457fbe754081b3a62b2dff10ff5dc86a758c64069245c2315e563eba039b1ff2aa007860f85aba098e4bc396a5550501e505e2bcc045cd5d01c4d40a1aae8162e81670dbddd414649d5761a6a4f0f5dc0479d9db8352b12ef5f925ae7f8c725ed5ebf394963489091b2b13b2b0877f65f9dfe3679fe70b01c03e57c9f27147818878188317fe338580fe3757ac9eedf3f8301fc60a336152fc701cf85901cf861226ae7bf7e672440230e82b00781882b9f55fcc3c95cebd93cd827026601ea94624fbdcf780d281644ed603ce436d2de8973f02a5ba8cc138310275bf6b96fb5880f214b7eec4e777aeb025421241e170ac50b84e280807387a5e85c1f1410d4c0807107d285c2714a72ad50dcab4a32eb19101a4c3314098147436a7e30b1b3aa03c103cf31a1ba3a80f04071676a1403c103c61c2a4e81e080e06a8cd9fb5afd61ab6135459d8a3bdbe33e7c9af292c4dfab714c82856398c0e972d434000e8
          else
            if i < 40 then
              if i < 38 then
                0xafc8ff7827084e5a136dfe85758c4e8077196667ae60d62f9457d3d596e1bb7c0cab19759ceb194e37b4bf5b86d1fff8ca33a8df1d800062b1fc04b87e30e1fb83e83b1951ae6d4db0194c60595800eb8fe024ba2b03aafdef1556719d3f8093f8094eaeeaf8fe78ff2b57e32a8157e002ce1eeece96838e1a9879d1dfcda992b0e362060a036b351c6578de7194632b762ae82c319e2afc361a85dd25d3a21b0300d68092e73d1afe38380fe00480fe0048065c07a73c780a50a9fb552c27a1e9aea6bc7d2980cdacf2fe7f817e50b1bf5d6fd7a1ea3f57f7e7bc5fad63e7356e35d68de0afef3c0c06e52acbb16b08ed671a8ced4a7f9dfed3806b404b5c3cebbc0316a18035a02461cfa728c8b82e29120234b554140794138a4808d4880e1994674f5dc3f2b630582c2b6b580c65400a5815ea02423b78c140f80140d817ef0010843ced00d680978e2b49d27f5e52794bba5f135d09c0c7dfac43ffd7ea1ed2f09e000e303e42aacfaa9611af4bdcfe032035a024035a025e7c9ae170990803442f69101e80320300025e380ccc00c00094000c000900c000941a011123ceb24a203481520b484536400066f0ec8b054db1c5eff6795b47bd78dd33e27e33f69b7ed52f95f80edf99ff9fdbb3e4f80fcefdcfd57297867e371bd04f2ba1debcd61eeb8acee6f0dc334b1a175cbab1aab2be0fbd70b95f9d2c7fa08cf0fc735de2c43f73099afcf5410373562efeef346779f4141017336d4d4573a6a152eae0dd63229426fd26b7339b741cc77ed97d577e84f87f2ff193a85a77edd0c86e78076c231d86f3c5356e99e87bef4ba7715c47c5b30db0b756341b20064301af4063f04c23043f7ef8714b6d635d3c50a83b0b01c6630f56f8d247b0004241fc8ce34298c20008449bbc97519d67e492333eef380c9b722e42bc4b8579393dde4e6389c9d64c9d00ef3dabaaaca8cc4de25debf33dae79af9fad2eefd66b25ed466f5fd701e0001200012277db3bfbdebf2a355ff35159e7ff7dab677ad5657c4e05619e734679ac3050bcf196d6a2c67bbab3524c6e9d61a0c9bf13814ce0504600cf1bcec00686e9f843c8994000a50bfb78770b651a7e1391e3b9f7a57f76d8121007e3033d2bc50b7813609f0009b1b5179a6d833d4060001244fa097a1a8879ee4354000091f5177ca83601d4c40df553d4bc6752eeb08bb44fbce084880359104bb25c2427a1fd9c268fab4f43fd6e6f37182cf80e1dbf03c1b89ad35e5199ebf008d91249b5a924a26d0000956f9c6efab7f0c9000f38d6000183c51ffbc18181798108001ca476826e209b19c882f3021000395f7a5e33f4abac0fd7af7d8a86a0c09bf227fa00167066fc67287e04522009858467b80f09079a22eb13a07e804228249814618082438145d8071fdbb957f5a734122c0b27178f7e
              else
                if i < 39 then
                  0xafc51d86f4884fdc55fef5bd697fdea6e07c103201dc03286c3885c18085da3c0645f089d7819283c000640750084689d87095e819280ea01480ea01c8971b43bac2ac19174704f75aa055de36fed62177a03f5a3fb413b93605384d7c2752064a0b7988491e38c8e3d7c80ee011437a56824133412079a0ccf5a16c21c4104880c417344b8d007589368b40d620f9c538480d205482536040c20018a0b24105240a17205044134e0a69b46292a614304188252f140c6da088258c5424be8935ea804192052e60c453d83f010448b844809526c050d1059542814364029ea144615b10922410348016908841120c5786e7a9efb8411635fe785ec7a5ed503c7c786f11a7610c37807a40fa3e3742fc36ff7c113fad022eae4e4b9541b2d7413c2d017488d3e0404241042041220a1320500d2e0a56977856288da142240ba0d84695ad02d3518f8eabc35461133ce16c1a6cff49e210c234b0429add09836099276c15ed343b3f58b0f6cd40d6b115b0fb5e16fa620348152603a4162c1f00a3c18b470d2ad140b160b8113e0c42fd018585d061048cf60410a66829250d200062810900004846150227c1093bb0f0a400d22f120e50034a4d26bf07440002215b20720a1620568e0002414284003481522fda0c45013882fd20c4500589f2f9402614036219bc56500789d9e45d2030deab98400148210e0a24c6c96454247fecf22fea2b0580079200011697f992c13d0b9ada85cfb3714f04bc59690034d2c384090c054921d185fde86f6e45d183f957df74ed83f97bb8d1745b46180d2622e315e225438080d36b195b66fa088408217e7082851c04902a40e957e7f235395882521b10f99fbcf9ea02d2900d4a940f4e2a08453d30d0cc134d82a9ecf22e45c56174a22063bbd0a7a5e2194c04d043bd7f0845c249890da43a955d7e9721b27f4b87d2430e2fd6586469b9e1967ba0806cec6ca2efeda41770ab5ba57c29c175a853b99d8aeae85c7d0d92c059b9a090d4c2cdf1721170001eac7ae1b2b636f61b16b58c1649d28000763000138f013faf2b355ed28046e8288543400af189b2640ae4ef0c0008523803cf9ee197f775d8d01b907cf1a51b605e5f3e6338580d66045f8860ef9fec50bda1803498f9fd380c00257e040600048060004b94b528600cd645d58aeac54d6dc1a0ec6f3f592f77eb806ed7eb80f08e40290282e4d78e02606d68aecfc6e3f219fd3be761f94a6a1724025aadb6b3ac341937e435519051dc598286e000ae02a1e157002acd5a2ca6980f8004b8387f8c3098d3ec8a96fb4c20c1c3ac70d15e04c14331665d82f48090e79765a11364581102439e68bfad2daed2f2817dd0e6a04470a6045089e05871cd2ce9af6c5a9c6cef936fcf9351c21c6185d5a2ca6cef0e8f16fde47c3789f43d1febc1bb6edbe33f
                else
                  0x7c9bbed576db9d8481e6896dd70f58b575d4a143df4dd341130f7843de8bd63a5f786f9bb591bd6def52e8a5c9661e0314e9daab41adf080f9fbd1401f1d47ed856dc1f349b08029357756c051e0250034b8f6bf7555aa511708d73de9adbf563dffeae6e7aa39e8600167a87aba95ead12d46465f3751d5406902a40e981d674af84af08aa8ea3842a271dff0decbdaf3501a6b3a57c25784c685d4751c215257987f90fd8538a7bae6aa3a8e65bd35041478af0867f80968cfa05e0020dfe10f6a47eb38c80d3ad5858ca04caa1d6d636b1ed0671b69b4071c108c84268cdd9bfac4b81710230244b3465fe63659b76871c68ca1884e692bcc87a861fec3ac5c15e1e4a438579f0369ac412eb186cc9f686758c59c0008432f7894fd9e579d62889652500c0e78ca5d628896f000ee79d629c5d12cac5c042c2d8b85b2d2be0c073f5701e2a57c185b552fe3642e71fedcc7fce7a9dfe71ae9666e4defbfa58243d10b004f2ae6104bad628145058c8002157b8af959673fe858c80ec3fadddd2fc1ab6d5b4629dc5041323c08524ea84ec3ceb1444ec2c6520cd2bf6a14a06c80850c98bf01e0c0424a09a8ae9a76152768674a4d26eb41d3685d4b7a5eb10c0423dfef3df12184c850c28651c07307d2381654799d691c0b347ac7ce300d2054d9d17de170fc1747c501cc016b612034b81e000b4b093121d62eb0b9fe2807e8431da5c2e00ee501e9c078002c0c25202461477ac2e8d8a2d3ef18cfea28e03e38fbc5d109f83ac4b0938987fa63ea9eae0a05206eb7886e473ade038901b1c03980288c248bd4fcaefc1e31eda42407cbac454ec2e3c782c1dcc032d8218603db84dcd1105320530200e241092f76c3e853c7bf92f14d440301c486903e703902c587113e443d3caac0535fa4398790e9d86b8dc63739d79ec33fa03883739c83d276eb07942e0e4a039204207cf072562074d82a0039804207c007224429810828a0039804207c0072244c3b20003331098b01c08fea0007c81717c10cd1ec4080ee039290ba8ea80f02e200c260b839292a6367785def05c1c94e706c00724e780f9e0e4a01fa04212e50725794d4d507901fa04206fb04212b507201dc0725086731600ee03928439d7f007e810843a810b4ac7d63ec8f502b54040e48108439810955408e01e305c705da47291d632223ad64d41bf400850c250e0a42da20c44828212190c9f333821242624295d6c986866d0061340e481099dfe21b0677e0263000a63e04a41e932034f928037d80900ee0212bc1526a26a9114ef01480566974c60d5bffaac86a327afb58df60380ec3337f12aa4d0df6b16cfad264f49ac406902a40903a707c0000ac198b0ec0737efdd8ef590eebc048bf1bff63deffa769d843ca04fd062ad807c10325621401dc0325255dc0fd8e13c0e9
            else
              if i < 41 then
                0xc060a02f5b8de94038e4e82b1a09584ae9464660786039d5e81a526b4a32091012566c0be2124074e03884c11782ce0810fb84781d380e20e33d62251efa51905019ec72586cf5cf8ee0dc1f3b1dfa55cbdf4009f226564c00b231ca6fc5b70beb0920bea092b3a5102bfc7027c8a15958f4cfa5126b58f6cf0d4d7d401678a959f2777a850c5d80dce394eefe9c02bf3e7612023d83be0568a9af35f770bfcd77caa09101240d0012409f2244059e2c564cc258012fd0280c12ca01ffcf1800fee3800530d64b1dd5d9a0f82e1e16e365f6cf91e2d6dfe98b6183501678d1427f078b648c902ce0d947bab3b6b7aa13e13fca263c828ad8ab303aff1c319d68420e39ff0d7254a5367868c881060814e081660427aacbc2782b72573a5773efb67cae8409733597105fb409f35a5b9a09a0ba20921af5aceff6e6d9e6f5109e19f7f4bda5bd4b9f4679b0eadb2da4fa1c4f41e73f603cacf3b3be1a5aa49d74573b0674a33a53b93fa0e11b3dd08339d7423ac7001fc002ac447efc7eec2933f1396f13eee1b745e7ee78ad483da87aa846e91e046e9164ab87dde49e03f91a9ddea5287aa83d23fd2000a7000a30009f214b8646cb619f74fd8ab9dfb2324cb948252761090a12176a6beed0c73fe6e01ba01a002480b3c70acd8d8ef669f25e29661242aa33904c8b7c675c288d4a73da4dca51f9a8f4a9370b00928fb3ff5d453c73d47c0dca01a566a5dc6b190cfb1d202a737868dc0e9f19c2da03c4094da82d2e19b41f20b8d6d62d97bd65e07e2e29b375ab1c005f12809e910669340d880d3ddae7e8752fdec37429e47adec5381912037b357eb6020353c5c78087260626ca8d6b132800076732bebcfac8e2a771b25eeb8f7dabac058e35ac4240f3493452ff4d1b46d62ab1961f58f9c48b8d977bf8b550f04608e17fba4b78f9d60001a2c0ded3437b90ffa5e87a1f4bba7f622a2be6d6565b86462b158ad318ad1e917ddb65c0e94f2117ed37687b7c4d801cf3c94e318d8482580fe8d104318a0e8148201a2442e814c50218b395e0740957109224405949efd01335fb6eb83bc438070fc10d581281e301281df01281db2c73b7dadf2ad9363b1d8fd6a3f6b03a84a404296a8fe0fe726f54f5490f7caa061da56209482d300d4a9d6051d28836ba60ef74fa86f1c6fb9d7dfb48ebb6025f3f80ed0852d502222eb51c15e411bc0a14205804c321e8b6a07a4229b189040f2009a42a9d2fe00038a002e90ca60369243a913a7ce32941ce386d46ba51f56bc645698deea203d89807148b00714bb00058a21c7a797d2123cd62db4038a4191ae3b036981faafc68290108746713a9c26ba5014b01e2b5a5197580e246881adc6882843016df80e281e00e283e1264a1d00e281e1b7a1800cdbf01c501c32a843cec45a91aa6c80d21437b38
              else
                if i < 42 then
                  0x381aa3363685adc0bb7100f0c230b40670173b3e6d6f1a5aa355050613ffe7a8c0670071353860528038ea052803925e29946758b97b5f28cb9775e7c3673b5732a7ef932fe3f285fb5f6b97bff8cabcc07bebc4f03c2f880aa70db36fddae153e86c4c47dbbdf33a3644e26e9c270041c6740c0be30294c36f7acdf82db3ed8d7efd62e0f8a15ba3ec3efc807f98d086c07cfb8d7eed73ee142e338a02961bc5798a1bb5d470962814b09e2843d4bcfbd8fb027f3ddfa137ffe532ec9fc5befd0a8d3546746c4573a634efce1707c5024381e3e0ac8da3cc69deb87cbca5ded75abad62a1728c556c50a07944f8af6d4000f862fba9e8577f9c19ba90babe3d25f5d09d741daf2634ef5e7575ac77787a08f4b7e73fad63b1f66f725029402c029402cd18f878a8cd854df1c073e037f9e46a0c43333a080661d0767681cf80dde6f59b43eef7b6463c05cf9baffcb5bf99c27ddec8e75ffb7bd04e05bc01a502c66ed603cead357fe4fa6def529b71b2a03c0038f580f000e6f40780071ebc6013f806930bba1c01b5eca609fc033f81dec8fb40baf62def59b36cdb75f4680817323eba7b53c8f7ae1b0201c22e64080735a0204c480904cd010166f43a0204c3e994b0dcd0100e190904cd307e6dfb404099cdb371ac5d6312034ea150a432a51936b1d28ca0292c00ad410643506521100d6c715198524219c610ca2419c321f9e001fc6a2acf2770aed83214ca4190ca5016507f8450502651280720740de45219328609279a99222f6a8c191a194701cd2380e691c0b135ac7ceb01d388253e3cfbc4c73c73e6de86be9b68930a6aa663ed439fa376f0d84c60c074eb622a658ef6d1de1067ccc7f9a2e5abe118201987423806515fa044e84c82782cdf3bae0b4ed41d1b3660f3bd3e6dfaef75fea2b47880cd08ef43331f6a01a2f7305f9256d75de0bb9a7a0c1d68cab4120b9a36b41d768438bac4d99d8d0a661c0349ac15d23e81865a15bf326f0dfb3ff67f01c1983289010641a7804955fd201a78049209ba01ad5b5a66b406881b2b6056909bd40a22419c620b9a8d8d06b149d4ad1956a31568cab4864069d219d626b20015e0000cee1bceb05d00490e04638701f1d5b0e318217589d59000187c0afa0186c74fd1a406540252e199cee75b1b024fe14ed0059e1e564936806902a4ce80e9b3e6de18960d2b2e3aef9f34f0014c71a78bee80e06dabb2002d80db4b180502af8190407f999382ed1f1b65d4b3a0eca059c0c22ce3c07df9dafb679b7ec8581a042481a042482e7c24bcaef9c1677949ffede7bf4171aebaeba9f7019d32e7b83231127b96556547650cfa75fff6ea0c9ff077501ab30e2b3e0409c003fb09240a0cc002ec092d1d98ad8048de9361087b462793fa363ffd06820920fb4a06820920488092b26693ff18c
                else
                  0xf087b4a320be20e403f07fe0fe23c1b84613c1b89b1ac7415b1d08f7ee9fd3febb68322dbe104234321624da8be4b737c0aff161bcdf4363b3a5b9aa68f8ec4c0eb8c3150dc472be324b0cf13fd78289e380063028e785e1a602e0008e0e0be380b968e0a63bca0c4631e1765a7dbf708d4b2fe017871ef2f2aabfc0fa5d0cc85d624da05f0092558586fb4a3d0b0b09d8bf2c4dfbed582db7efa0f0027672ffd47c8fed117c9742fabd4322f3dd0194b1dae22f955197257ca7fcda9ce3f0688bce6aaa33a9fe6d93f89c07de05195989bc37eb21bf73dd237de33a8cc20ad08595fbe694dd506da86db6a4689363641a90ca456965759ceb13ab589d6364069c509f3bc87b5ac5d67404eac8740054e9dbeb448259426cd9d63632094aa2924eac1b4e0644dac4eaca400d21159f0de830b1a471b86f4185a562563d53f3ac62400074f22e6bbd9be274120395829cc139a433d763054768fabaa1a782406e702406e30343d138d98d6b176b103407ac6424de759edf216342858dd3ace5f5e70ad200cce790d8a10e5bddab1a76b4b43c23bc032791cae396d46ef1266f19f2f81aec0ef70905193e7407ad403d85f51f17a3eb62c2b78e389e71843cad9820e275643bac0e6703ba80e632c9adbb30354803159641c9529a87947e779c1dda070981dd8070796497ed56c6b28e0703fed6fb1a03d51e1f12adcb3dabb84fb1a9672cf630087967f0121e0f58d3deada5dfbabf0b180976b18f23d87ada27c4bd692eb58d8d017403804434fa8c4b42d9d43eb0bc5d2fac69ecd2dfaa205e9871bad2ce6cad9bc4d94bedc74ee3e9a4fadc3fb73b04bafffb78dcab1786deb2608b058c64bafdb242c82d305e682413344afe63e99d8cd34153443d63e0908cd42e3fb6f7b1d904e4e901a029007cd1c7f63592d9b5a0b9b58987ece0e61fb21af8fc5dfb41789c0fdc36d6203b6034b8003993b16ca5bc4fabfd2f2b67c03b6032f8001d8182e1eb5dbfb2fc27b8c7386c1e13d80187c6b7c058076c060b365f71da3ce2daedc2836815eb0b209b0e581d6b142f66c8401a703c6d439bfeac058e7981281862879ab2965f8628d9a090dcd001162596e18a2668245b355d8e8e8ee376707fd5b1eee7b590d347de0de3def6963dc989dcef43c6f3b3b1a44421c4cc9bb3538bb5a317fc1891e6836806d0d035e1b259fd8dfd9aca6a6e3619d4f56b790dade9035e59e11cfe9c3ac5c66b6c62793b1bd4619de0d54cbbc9ef3890003cfc0003cecb5f79def0c81679b7de712674a0be105bacd1dfbd770e0be005b4c00fc2eb189d06936a5193122326f5829f0095d8090e0b4788617db04bbc084c04d80016670121c1663021b5b8dc29c92a25400071f8a51264dac423e4133b6286b69b616340f000f3cc6868747501e000e2ced40f000f1870a80780
    else
      if i < 65 then
        if i < 54 then
          if i < 48 then
            if i < 45 then
              if i < 44 then
                0x259f1df6756425f0d0c0014ace9d8d8c520a53d863bc2c887e00d8e487e0bb91ce723aded0263015c65675ac2cae305ec8504a420b9674c75659556e6a2fe1087104c71756871b3b6fc6c896a0149e63becb895f8afc797625ecb822a11be319152d59d22003671614373650d9800d90871d79143e11659400d30b42b1414ac800d602959065c9c77c58abf29c7708f4a5a0ca99f0c778ef1dd942cc328701e2236a4063bce63bc3eec2df0b2a07fb4cbc30d900517c7028763acb8144f1c0a138e0b935213c7bfc8694b2cf4b4759d5975b10a59651a06c46e1d97d3ccb49ea1f1a01c84f4809fc0521a02c1f70c3286c771a02c01e3b8d01e0d00e30fc9750cb1dd962c8d0562515b3a6549ed963c340989a8bd32a328d01605341488b2180d9b2cb4bd7cc36597566373dfb9316d950e663d03ac34318a1f46526ef3d6df65884f82fad6e3de143e8cbad417b0478070414aca328d016045d87e2070862045d82e07026200e08290d01641740e09c408d01679213e86636548c4c4ab26034a0ec84beef33de6c189b3b4896d636423fb769ac0151b936627cb879d3d989b53189b413701b2d99deb059d62533af56f7cfeb9382f55d6fa94f2bda749a0f7dd4fc5ff3ccc43c1be2f8375b531e1d927febd17f59c95deefab835c703ba5e7135d6d62138448b38c98d9c0d1e75c1d64cf74258704308eb189258701a029003cd05c4bb5889c4a2e0984616e970f1b971643acc0de0b1ebcfb8ffc1e774bbd9fb4bc206250c4633412159a091acd0163886188c669c4ba28721c0bc6bbdcc43f35a825c688705c125cc1e1d636b2654034800241600e10240e0b0155e00ce85625cf7da701d66033a0982dce84fe316029fc16029ec198606c29f763bcb73b9f771a1b61b08c149f4bc518e7defcf935d5230289c08a942c230287cc5bf717fd01dfb8b0db5aefbeee5fb8bb526c6c1f007cc07d705a212f2cbcc3c3546146c073b382f183139471b06c1b03c1b06c1b06cc9f6c2f57c3518d80e5e77555d189518d9df67398ad6f9d5e18383e7aeac2c870db5354205cbe90e840792d80e9dff03c6ecfe0721989fa5f0afb81649fa9fae7614000e1712e6ca7f9c99aca78abad4d9b2da6e4e5b81e376d0bc781606ceea86fa88886577f9fd6c79ddadb80376334e93b1cb79d8690f5a2ac3d985755f9700708c998c4707e076703e057ef6b8ed41c632c669d63f5727b3d9cb605921180e2192d84c483658c2bd8ee9ff05fb8dc72decc2b9697bac7b8cc4f80fd818823cc0b036a61bea22118224180bbee76eb0211e067bcd380782efb9d84011bc0b90e93872d779db0f748def6f6f7d586d8442312d98dec3aedcb0e044170440b044172b58751fad7f5a2af8880e2c7c002f20313f4d38882e0884658efb33cee272379ebe1a22078220399d9cbe41
              else
                0x7dbc37d0d114909c2f02cc757ed88cbc0709611ede8cbc0f0bc170bc1b2c7d77c43d16ee7315fb40c0b01c4c11c3cbe10f0544217959c2bb74b8f6cc7b2f53851080e7b64203952fa8840f084070ebad0b92101c528840714a2102ca1a8cbac603c941c2241c718400b052dc064700062cf7006e0f302905e05893f6ae72f01c45a7840173db119780e6285e079a32f03c452dbfa00769d33c20139ed88cbc073744f05b73d00f94d5805e0b98a8bc1f0bc1f31448d9e3883ec2e609e02de278ce488327920298a8bc07357e4841185002638cb13c230a0bec1ce247a0210a1808230461e11850300407804039e88f077a5e0391d8071517816178166ee3aafa6f500083b0db409b78309781e28bc0f310e29067589d00d2054d9c6760fcf79796e2fec0a4aa1eb32a32a27b4e2733f5a62ff1b5e8d04213d189c6cb28548029054382959c5942f501c8000a93027381482a7014acf82a8c1482b1014ac8558029137a1f64de11bc082040ac00b2810ab43590c58a10d9019d2092ecfb3a0d90f624b2854982932bb0567a03d14afc53c40389d59c9dabba0c3151d8d3dcd8a0fcca13d80a4cb64b5ac6f59ddf3acdb18d5add64069c6d8c3ac09984d859d94d3ecd9c843b63e328d3df358c403100cb00156a0a4ca6e0f96b636c6deb1ace8909f105209f005265000699cff7d33ec5f8b1c82659cea1d8d8e82a341482a3014994001a1f0dc372c460d098002b8723d96d1ddaf35eec3d2a837aaea1fad40fd6825ef160bf6b7ff572f836aa52fa8be171a86eac6c6c92ad8aba21cca680aa6f0358002d51f68086c6d59036994d796f3cf5f2a6f1a229bccb14c1e3022cded02eb0293282eb029055c02932c38a5f48448d036800040034afc3e359271320522c5ec368066816070c520a41124038d811a205b9867580e040ab3194de22ff0aff629887550277e31beef59290520f8804e9c0ef904e8c378a4148000a5f056700b7f062000bcf0d6d01d203fb66b1e03cf78b281c40143e017f826a66e96b80e200a0b0000a073cdfcb655d608a7ee9efc6b0cfdccbedae7316e666cc1cc758f19c063cf062071003cf93b0e637d00e20078700bfc12bb21c1085d6b3a01d37fc7055302904f8855002959d32a263e0aa4052b3a8eee0b38167f62e2c01bcc7787cb72cf0a1f80dcc31f055282959c1c03bf160a1f81f79d8b329d2025bc27ba86ebec5943a8c0f970b384bf05c07549701ded097bf60cba5e81fe8c503f5b80745902ff03ccc02ff03cbcb6ff2cf3a9557d932ce942e477b505c3aa40eeb04ed9ab1d21f82f72f9a83aa3a0bc27c1709a8042ed7bcf9750fb2c59addd7f5661ddfd7709fbb5aedf76cc0613e194fb8eeed4778ef5a736540f8ef4da0e2ce3beceacc26ea77742e9cfdf87b2c07169a50fbebc9685f1644bfeceba659f5ab
            else
              if i < 46 then
                0x76790cfe9df3f6b0d3ca53511880182cd506ed59b9d61a0c9bf00fd07e2c825c602a9678d0d546414a71660a298003f80aa18c5da3d03e00659cbcbca135904a4c4c0bc002bc1c49c61b7824fe37824f637824ee04c6a466674afaff7dac824be22610e0e2163868ab3fa0a1f8b32ee5bfd16531cf2ecb564121f0226c7b0220477377d3fd696a5e502fca8111c27811422593b0e66ce697c9af28ad4ca73b3b5a6a384d8c35df317961defafc3be33e8f47c5d0bf08f3b7ef77dac81ebe2c81eb62c81eae1cd9ba1e8e7dfa9e6b6fa7dfc8ffe84c3bdd5fed0dd6313ac423048b00f4c9b026a3e2e32fc416e6ff41e90e33da9fad74fb9c02bcbbffc2a53e0fd760494f73e2b7e4d901fd0eab56e79f65c3384d469547eb26fd580dce67ff6bb9fdcfc07eadd4690a5896742c503d301c197fb40f4c0f00f4c07228378de0dca09a8c64533c052e299e858a78d7d1bd5be17c66052e1b9ee1f93ecf1bfe77fb6a6bf5db7b207fe700dd01e05bf9366bf9fefb7301ba01c4a940701ba01c72fea4dc5b1eb5570603740b9f2fe65ea6161476a63f0f76bdcd5d6bddc4a8ce800048ed7305406831c2d9eb584381bd748bd57a3105dc7198b16b4b734071060c71271f2af630029c60f867cdb9a785c2fd736b5f0072c510289c41aa171ea00d79c1ec1fd18033e0100c6e38c8ee27d5731f9100c461b739e69b75ae12c11ec6db571bdaa3bfd150192c73cbf9a17e830023e569cf942ee92fc9af0c00f7055e3008062b1c484c0deba11ec1f55efb0b29cb70d9909847e5bfa3baf7efbda5f0e06049d0a6669e9ecae2cc807f47157c27040330e83b00f5f3827e6dcac7cbf68ff0dcfbcccdb550e2a50f3a25f3244be95279596c6338072339980981bd7583dabcb70d995dcb7c13fdec0e09f8f34f7d92ff6f6372feeea9e7ae2fe4332fdc50a132db7796a1b56c1f49d8cb7b52693a0f90fcab1c4c2bce9a2c615c2dfcb64b36f4d7336e5b824103c71ea5cccfba27bfa19e6cc4c054040599ef8f6ea0405889ea08100e1acb6041b815f9dcb6c6fe5e5e187ffe776af817fbdaac604038038100e26bf0201cbe8101e0100e247cedeb2f84080714a5d0ad7a4ecbfaa8080f0d385465d6d62888db846621712034798b877cc7813e04f10bccee800258086fa8ed79543fcae0c13c4472c629b00f809e2278332a299630b96018acbeda87d6e0c0a937fd61fd6c37757f4fe371e4dfae56cc4e2a44c97b6e1f4c9678e788d0caa858fa230a19e6dd63629e4c86404f3846a0f74b0595b587d87aadc3b5b41181566118155e23ad8c00054d86e0796d1ef5cd6db56c1deeaef6c6170dc528d47add35f51ffbeccd39a8b846282135afa19f7d9fd0d4a0a954b02be04cd553ac9752bd65b099762892033403d9862f0fc06d801e9cd5e3cefd24070db21e3abc
              else
                if i < 47 then
                  0x820072567550100d80005938a306f6bb0c096b5c8de10039b5c20070676a000057599dda840167d61a0a403d901efc558400e06818140005518b5c200716bfabfe42007273f9550806c92eeb79ffadbddc1e32e5c8b83e2a5b0801c51c078002f00f0c2b1b3e100585ad9f0ad0f2a3c07942d8a80f2767d3ceb01005971fdc140801c0d0801c77a87c05280780528039018f28c8424601ff987c664dc280f654c480d360d30f8ce141a9cf65414005d8fefeadfa1ef5419839fa9b3bc59cd04c6b0760930986e40152e4e0bc8b08c002f112062500b11c74b0523d4c9680f04016015f03628201316ba9786aa8402e0401e0402e0402e6fbc35fae351fabe10039b5dd555464115b032b8400e2c7fcaa941a6173ae06570801ca8ff0505f85cdd801015800998e5fabf7bc1bd8650518008b85cc78010099b5e7b2e5ec09d6021c080039c0802cdaffddcd020073fb0801cc1cd38400e28e0a03f18047000a70b91f00ca7bf0a450401610ed0a0a04c8518e00402e0407fd755093bcd8401628360c845c0261401e2040161b6900810078100780da8d136020073764740801c434e10058100594ef0de6e020071c23304200712021eb2330051b680e032d85803418650000eee017d80ee66cfb77b61ab6a2c01a6c319003ec0dce01d1c01853cc0d9b01cfcd5a2d55ff8dc660dd101c8c3044680f6e1bb3c6ff6111a03d9945c3328af2dcae41b1c0fc70300fc305795569528ac6a0d411a203e39aefa8ffd9dc3c000353811d403d99e3a933c1bebae43370068703f380f5b01b1c0f5715ca2bca35d2a5158ceeb0001e4e1ce474ce1bd8031f917c9ef2a8fa1f99c8f23bfffc8f1423a807870c239d2003b4c05e2c0e05ef00e01eb176fba1dbdcfffdcbfd43fdf713f8fd9d34d6ab3ee65f86c9b719edc98c7800e7e38c2611a0039f93d99b1d03ff9e2b2e0389811a003a1965015c80f8e1828130074025a1635d64be7eb7835ee00e3017e600017de72f29fbbaca003dc7d7f51ebb1b8b6f06aecaf73d91d77cf93556dc66470079f01cec32fb9aec6ac834e600dc84678dbc1a6712807170285f3e633ac83496058168e045f87645ad91d9b0a1805958f9fd3836c0163e037cbca5be4300b0722f28aeac54d6dc1a0ec6add9bbd641d08ad80f2aadf5d25a793d61ab7e33ed5bbc43b8fcbf670d85b98812e03c531c15fc9be013180a23222fd79553b75de536e00318270c03fb81a1aba49fb31771ae9bbea3f451a95b5d75ae783c2ee6f97727adebbcf738fc00077f000077b127e77d8ba17faec8f79c1b11d67aede758fe1f0606795b3e8e0bcb726a336d66fd7e90faeff7dd46a08fc04ced1551d2dc61436777b05f89f7e9b6000f815e5f61d6e8fab6be4285f1e4d29b781faada43b78141f26bd747017035bc13572b62ecf47e3718174826
                else
                  0x68ece8efa39b7790f05137edbc4dec5d15e1f87785777a3cbbc2e95d76d3a57af77213d0d2c6ba19b577e4306c3eafb860d1c024a345439ceb3f6d70bf36ec2ee575caac3c4e740f3a07d873cea0f79fe9edab8f5d60842919a23c1b9199c0c20eb45fce6e146baa842a1940f4ec2ea75aa6d7e77b4a60598098b33eba02bd7b4f85c1eb86f12bd7b816600e26846ba1902cc1fc1decf7d9e701810123d61f6b816600e1b680c1fa1f5429eb0fb4bf1a2377570ae3eaa7857402798512e78e5b4faf671e0598099009e61642c0244eff169f8eafabc372b5e1febabacd6238d6058c3c4db7f5e11bc3980837808458079fe3c0af8270f39f6e6bd83581e196d49ff05e401205f201208de10c040fc003f6012018101206b0ac6b14c1ae65fb7e9b690080f80a6d6b03c36ebb843d3ee5f850f8d649d00d3880d2001f82b39fcdacab92fa80f7d081bff81d91f9685b70a45eeddbdc1c64004b0009b2cbe67f20b4b7817f26ae0440c78f9efe70ccd5aa0e1d8ab0710c99df6d4541c1f2fa7a094a59d659a8acb77d2b7c0f1b772a4f54f3c373d05a4c4caebbc3935867a6cec11352775fbc355b8679dcec3507cec355e8d4b1e570ae4ea3df5e6faaab2e913aaa16960b98f837c548c2fc3e178d0baae9e1bfbbcf61c66c03260b8afeb0e350cd81c5f0c2b5805896abf8643b00c61be181a907a4471384d206de4ebdf373522c059209893ae7080853caf686df0c2a9002c904c3ec978d436e3fb1a1633c7dd3d02e95ec34377a233de6d36c03c209993706abc66b631364329d052ec2c6879f3162c50f59ca48fbc7e4ebb0b7b95668633bc2beacd9ea0ef84dea5aef58062d3b256aa6243c00530f729fbf37f804f876728c9827ab1ce39c27ebabf54584d87ea0f480985325847f6e0dd6500d2037403835e054ab78b1a037403925e4301ba01cbeef603740386a96519ed5ae3df6e6731c2cab05f7a744f2a161effecf4f5f3dc1989cdcd4f7a781eb9de07cab4ee2f46da7a35f4760f547cf71bc183db8610000c0e2b3b570d2abe29fb9edf635e1b21d80c9bbfca307b2bb9261569e51973ca13264280b5c90f2b675bdb13af711d7b9b6865ce1656066e1a4100591005970c87c396e09beecc916de0d2405ed73e6a46ce029e0a9fb7ecc4d4e3495054ab1c6e8c2e45c2b142e218ac0f8495055ca2e118a72a01c2a41c27528266ceb26b1dbdfb54efebab76f4d0b7afc7e4ca696000698089c7f587bd92c2810378977de1d839d52bade50766a30f688e24961ba82bc64203b0011f0000e7f04bf27b77be7d367bd1ed793c07800e73d600500e3b334200f0201324bfd779f4758f28d3c3f5fa69d4101795b1608c41dc501774f605c361a100b906f5af6eff5370401e0400e1a7f196852a52d0805c0ee13e1ddf686a0f22550402e5e7e16542a
          else
            if i < 51 then
              if i < 49 then
                0xe0c9d01d980d463a06e0cca01672d4f543b7436ccef9398c3c0a158e7408c042dc042cc5f72efcb98d57405c7407c7404c7407ce5e1babe145dfeafeedd007394235280a496f7401cb2f0e279398dc536f7aee1cfee05c87f1fbebeedeee0a33bad38e80f9cb7af7411ccef938ccc64e764f47f75c97c7bcb780e2debefee15d651a2f2ff447c40b0a62b83bc7a4fce275bd8c07780b2c93713a8d728c5f14471273af5bebe713a03cb08c27661e24d7fe664308ed01cf5b6fe274e42744efc5a5070a43821124e8e6b1fd0f06c2ab669ee1e0ef5915ae06c1d4403ce1dd1a1daa85b86052a038ea052a0397afd4fab1911d72661eadb1899d51e5795f8392270acd8038a7f0f86ad92615b428c6ae6b9b6b7acb760813a158f26bab6f527496c680ef4888901e7f70bf5938dc0af478e72ed17e605bc4b7117438360d90f4a392863b18545616274493a0ef5ca90520241dbd66e1396d6fa9c57c9c9b3703cb66b6dad626cde7148092207637809000661ba6e59110703b16cc6330f38dc432c881d81152058eddf397ded52fd746f0b45ba1101b1100f1101b1102300b8a7125e04d873a43b87a1fbd4bfa200e237c97c3166f01216c970ef0b7f1b660d1b9d749ce46f5f72edfdde3fafb9a9c94659bc049104b2d5100b1100b32df7aff2ea3a883990b77f51d536352110131100b1100f1eb84c758de127b6475ef35dc13e4f92fa37a1d8d65589901a51069c022d000f6002060b7727e4cc5796c6ab3595c1bb5476d6719cccd69bd6fa84602425f2b858ede70010e28ec71a05d6bfd3737c00318352e078337603439331b7f81f9ca199607c00cee07215ad08229dac5081790090cf1849268584abc0b4f057b00e4f0d6400061705457caacaf801fb057c9aeaf801e30f38a7f9d0ff26be30037e0a8af95595f003460033e00c080900c08091e7ccfe400bd17f26be5002d636bfa9feeceb7b94cc0fe60361860050c9b79e88f5783dcfdf0f80e00fe603478294c034580378f782f86031186b5572afe4b5462d877d8fd5f39ee8f63d56cf3ae3982eab830d561556d46730cf54774f67a1df4198937e9ebc7c6b817b1c4633340a41c1796b2dc57f9e76ae7a26f71dccd52c775aee061e4589bc4de7d08dc9fa7d6e27e0c3850cffb2f930f04c4df8b8ded4d0a03f37c6fd147a976b9e70b4b0a03020240302025b5cab82c982e44d0fb135258d4bf9dd394dfa5ef0dcd7611da9ef07c05c8d58831070867078707e2007c801686000167e000167644f53f29b583e3581e358463f61bfc7e9b0e57385ac0f39b88e340c66cbac785ad0a1a030202403020242bb359a247806f01f05c4f142b0be5170ec50abf500de02e00de01600de026007e4f3df3dc06f00b0fa03a00de02e05021401bc03c21e0f0b51932793d0f050e6c699753822a7dbcdc
              else
                if i < 50 then
                  0xcb302fe5cbb8a1a03bc0b803bc0f803bc09803bc0d9ba6ab3b5c5c57562e03bc058e6f39364e8c1dc28e565942afc74acb2855d0e9055b8e95965321d218c81c22ce59dc4db460378e3019c701748c101748e9042484be630f380074874742eb2492eb2e713ab1b150c5264769457b5a2a6babe05e504c7c05e504c6c556dc41f338af29ad778de0cda058f09cb03d280e047eaa168d098683d280e047e8052a03813f9d6309fd0861284380ab104a2c01ad04a1cf7a166cf70ce5be700adac63af0ad9b43f2b8af2e573595c180c00243672824d65f0be630667cd8c077e0b864880b2180efc2702e200fbf343e1683556186a005c81df816390e57fec2d06077e03814324eace3e4d405f70272bbf2ab2b630a9563bfa61003cb6f9dfc5a6bc324157e1002c55fa17032744be79cf2be36698fdfe6f47f34172be32e6d96cd04b10f924cce00d0ab2746b92f0601cce3967c270642852a50a04059094ceb59331ac0ec2f9f21395935a83a5eed070edfde162846af76eb79f07671800067f0cc3f3cbd7dbfdd6b47e578bedb74ffbb1bc1415801413816af9980e1a7c01684216f843ceb266df81d96057991b175605c4bf9cf7704b924924a64849d5974416f935d52609274949d2442e3fb2316fc07c8d21b83fd42990e03b0c342eb0164bb6186bfbfd91ff7ce92deaeff0683b33a5aaa1e8b67ce8d1204ea7d412ed0222220362d85fea0548b26b1983e582e9ecef1ad6203ce47ea3ac01981e59c113a4b41c4078cc430d9afccdfcef9384de3001cc14f337e7386bfcedded1989e19a2e268961fb707624ffcd78fff17ed4b04fcaf9c6d1cc763e94770406807c69e7478a184412c2dedcfb9c623fe4bd4ff5fd6863cf7cef4a3f39cbec8316d46e59a8fc06330ec01d952cfe929a80b014a80e6a2fac68f04cda3304c09a5831980e40d2d63c0e3303c11f511c042fc014cb0ec410dc2e2bc0330acfec3ac1cd390dde30816af04c2803c43302c4d7e900008e403307c3308c06cd4b71d0c02866038ea0d9980e78c23d64ce28a80696505e717c2455de0d5184438ae1219e2032d865fa5e3168033f81616e088713ccee3457cf935779b2f7ea0c9b630182c04f334c61eade3308031591ae007bc0d9d0d62f55fc6e362fe4060012d71d662f17562baae3759d6aae4dc57571e0f1bd1aabca7cec53902cc1f33e7b49827c01e250d1ce09f003839f474b604f804c74686dac62740bce3d91aa3ccf97fb1a86baa83ed2778b5480eae407eb7cc6c50a3392039f9f593befa19f35d7ced13adfb3f06e12f21bc244a1406c716404843e96a316e10cc18ac0dc25c2b26035f815d207ab8b2025eb33a1acbeb2fab77d519a7df55df8a4bb567152d0d61207963784ecfd65a04c24280ec5e2c680e6b39b9c7aa4d680e07961184b82773addde53ee71
                else
                  0xfd84f3c036a89821708783352033d81eda200b4603398ef19bb8cc080c7600421e30167c1749f93ce618a365db32f88e080ae1d0c6023bf05c96742b8041eda742588b91d6f7b8409cb00e4e16988ba4ecb931c0e0b8fbbcbf0a17b364c1e70ae073acc69da3e5f7c581d55131698c7407885673236647d9cc69346d71ece9a89f688881451551b288e2f969a3aed7d13a4f16886c747168eb1d2e3b55e11037e676f116d1bcaf4d8b283194219066961ca77f29a1d7a1d7d9ad06c3c534340790f5cfc1c1824d31df82f73dae1692a9349a4ee6934f40e8b62204058038045888bcf0ce00e00c623882c88be0e8b622040580380079a0201c9b7eb11d06c47108100e52f14407003b110206c4dd6807002b016444f110201cb1eb10ba8100e041644130740f110202c91a288101e629346cbac0348180e0e056f96e6946400a7033800603340fea5386e0996f28335058721c153906cb04c18f636bf5d7bdec651903b801c76f3d81dc00e1f70a03b802c029606c532ff840ee00b3d686a32ed133b006f7d6e312a32840f864206c36e96982db5331365467f545c5f3aee7e5e5c1c36eb0033624347c876acf0d8d6316f2fb7753c5afa6f36a1dc540be8d48d40f8e46c21d8c6318d59f53d4fea7cda9f254e33e8031931363d2bc3193d28c319402bf24c86cc05aa3dd319f1e8d618f4630c702d9bddea50f18282f00a00f2740b9927676002608789d628d902d305c650303c75a5da9c4061e96502d302842650303c0a94028420aef02992650283a57ac9c06909d103a9c09d003a8c652f13213a4529b2ca00073b9ef380000a7310a460ac6b38920007219e8000291c085d671000387c000386c000385c46f1aa3719742f0dfd8f702cf1a684f8072e81609886409866400e08e92400d60e92e816598637eba0395afe8ba0391ee0bb301893a50678151074e9593280d0886180684530c2df65c4333e5e5add8bf152caf8d438afa16932c4ec685fed9602610c0b5bfef07397f0fd09ef1d209ed1d22b02c09ee1d2550984312653138eac815c97e180ae4f70c155a3a415423a567c15583a5e1505d41d2b2ca3a3a59fc9602e02d00363856a0648309f4bfe59e87bdd8bf1eeeb62639a5b209641940366cfb139c2c175074acb28e8bc08b1797adb249f19e517221d90c7fbc3b20964194142b1ce73a13f768772fbaf9d6c4680b316898802ae36b2a64e311a03cdd2d6508d0160c7c38d9313a50ad388000dd6380afce315b81faa6bc81a1a15ea23fd078c0bc3ffd6bc6f9fa5b7d2de0a91182654d12eda88ff5161ffe38bcf8b158165996ccaca12b01c0db46271559c6f3ba3c679ec27d1cfb9ec5a346c9f3df6e3bceade6f0c92f7fb3cada3f4795be7f00ef0ae120faa579a3ddbfa3f95b07c8760f90e83fada3b979ec070460bcbb8cd776
            else
              if i < 52 then
                0x195c7c0736bc00d5a0410f816076120f843da1f05c157ef0eeb047c0b07c0b22553531f6817280482b5c0482e10049951b2034eab3e3e71a03560358ced624a28b00feee8dc9f6806801f3401e4c37bf42421a0381275899131c0eb3c4c0639b5ad624d836282483b9c28893057503140c3d8a77e0b18213b0f1a200db983d60a0dc02804c0a0bc04ee02823000b81780084210f128d906a4987327be547c83d28d936a0111d0cc4406701310bfa20e858fa44059d622a8b8e1010ced2608cf2eeff2e2f96880661d08676e9e703b4c93dd3e4c0784c0f9e45b54fedbb241fa2602c03d53dc49c980b2db0ae09c003078034a05939f6b01e71d64c0784c0984c099bb6dd07d6ed6931f75014e8d80f00164e7f962d80f0016607f5ee03c0078dd9d645ecc020be66930361304638bf6b6d8b67345c3bce69ca4c0584c05941fbb39e4c0383eeeb18b0f08f78c61e0be020e63b600198086b92a4c1384c1f84c298d369eb10417c0424c091db780213ca0f17a91fc9d76da7a96e639571c980729604c0783ae2fc8c9807143c9807143d2010330098173451e3ef3b89300e3dbedba9c01d64c0784c078d3717e83c9807143d03ceb18908a59406946da701d3ad628d9360e888709f66b517e7a44d5dfeb51a67e0763d691b2e8045fa0b3a0788990ce46ce828a3632289822c82528c18c8d9401bb04c01bb05c46c6322192ceb124069f2507422a3adf59034f550f6d6869e88e0396b3e713a0bdc0189c24f3a3ed05ef00c1e05ee80c16126b2b9f675e7131ee1a47401b50065a88026de73426e25e0c946c987987c234d130946b63de5cc3e9452855731b4400670006304a31430013f1cb9977ec0234cdb09b2d5d466a4a28d9eafb5451451b3e72888e8262288d2be8d9f0aba221d60400f22cb5c3e5a43720d20211b815811b81581a960a210be902284f7f43f437f85154fba8863b0d92746c6c0bda04460fea02230356009036801103678111ad8836a8111836740483eb00883e48088ce1907cf00086350be781a9c0483ee0088df9f1fce9a5fbdfd261dd543c0d4e0241f3804460c17a1db6949e1dc293449e91c07348e05939fad63e75b176006ac01206cf02236b107e613cd79261f027914f19da05ed022084c08817340440da004480daa0440376038886d62034815248a7f87e58c74b434347efc3f9c00dbf14066444f391f102ebc711a1eed2663046ca4f83d1e0fe0f49a36526939d8a8c76902de45181c438967abda9a86a681d5ed7d1dd976ddb084ce1d02c44288fbe8846c0e2c688602133786ceb1b0280c4e385406731d4effe7d0e0f28054380f3ad580f34053f86c41e500a7301e759701e680a6b0d67abfb6899bc0a188f006200a4b006240a471c0310051f88db929a982840ad85f0637c06771d67c23cc0f8642201a4c7784
              else
                if i < 53 then
                  0xb3980081803ee7f886a60f96028ec26da0f39d1ef79c1a06d42bc0fdd2ac06c601fdc06be01fccd1ac1fc449862559cd58360407cf012d007cb017f807c70abcabcdbf8073807b3340b8009e580b8009e38173d384300fb0a6ed00fe00f062256dac573b41f4a03af82f749d86b12231803d983a0e51f0f3a6f126324cd8d818de4c4f8c99f6b8688eb8963bce17a59efc2916558609d704b7c0d55e5780e13f8ee0b4039de373f6c6f01db10e01db11e1956538000194c4098c69ce9b99f55b984f012e09260513c4c15c3e5ac1c5cc779c6310e090523c7418c49297e78c4c1f0861f2260e2ae3bcba0bdd15c4b89ccee5c6251dcf0285638c86246a2c4b2005b085b3dca82f2c0539831840539809f64799d85873837670890e861c207a9280e2d7b5f5b1e76e722202c214630d0363c63126f189318931279ee3f899585c9260807c631890e761cefceb6b146ca802316e139a71a3d1e7121e4f0b4e00e7911dab03c709e0bf01b666b82ad00b9f2d1e726f9cdda29e5a157a05bb9f9edde06f076dad614816b603c709e785a9c1f023d4473c155605a19f582eb816765f77d8a847a8767a73a8cd4175c0b17062d93b10e71727f5bae67e2f8c481470460555015be12c972efeae160a2b8e028e13cc97cb5e3efa037011966f041a9f01c405535eaf6f97e2eabead028e05c028e02c028e05cbec3bf9b0b21814701e7f52858705570146605510145e5b48e3658be7bbe84f7163eafce01d607cccf45d26e8be044f2d78b2b41f25de7f4181c4e85454d786037613913ddf6d1a3b0ea4301bb01cf8f75b189d6288005e0c9ae7950231507b10260f809762acf0ae3d8a05cbfc111e0001bc26ff4037a0944480d42a01e2a02641291091e35407585778773f3df743f8e6aa7f19cd14c55800d504b2bb8245e10973e5facf8afbf4bc8be0cafe773499181afb7d81d53f80d50131501b0c3c1b96f93d6732a00e636a8078034a0383dcb6034a0396b01e7020be02a0362a03e3fbcc48207e040727a2a0162a02651726b399500707b758550f0100e043a0201cf2e04039e5cc4a68660485e0487668082333bd414e5bd9717f509c4a98100e36920409831423182ff2159538d0103e74e8b8a82be0af887a0100e4acc04038130201c12f69f49c9e8aef7500205c72f2512eb17591b2a64e13601c407be1c4c9c0a743880f7c38826a438993b2992601226032652601205ca012260826501a40a902d90d2029d0d2099f0d209ae0d209a40d209a10d209990d264e1596024ca09a00999b3be70b3960b38e0cc3836785b1de50dcf57e75a358a55e01c3ed2aae978070fb4d62171c024ca62510ae3012658afdf95595d197958d62170e024cb605e3012188a052a984389f6b109c87caf0df5b123e119e0ab5e97feff06eb01fb0090f8260505e157937
                else
                  0xb134076b16f755eb70263cc068f2f41087165d2f7404039a462de8eb4bd0202c4b0ac01e828e8080b350040594debb7588b75eb28102629bd03e9b4ed5ac2e910a376dd9bf6f1e16da6dd42ad7d3d6f960192e8da2dad60b4eb68040589cb4d2eb5a20d49bbf404b0b5d36434b0b5a50f0119605655eb67e31f495e5f94de001e98428080d1fa07061000cc0d3615add57bcbd2357dd68eb69ab4d92fdcbd6f040c183887a61a6d3c3fa00d2132609d98ca132409d58136409d38ca05b21e413621e4c9cc84ea0271604ea8270e04e9827062ac81ef87932702d90f2029d0f264e15020648bdcf9b0ef01f9c0b90064b5ed793fab817200c8b3f0bb56c51b223700c465d542c2dc80e465d38766c62710df011c240610f700e100f0660c131d45c3b30ae7695d6c5111b11bc44dc30244a8024a33b4880c76bc07a60cc4a5312aa46ff0620fe20980fe2118aa624c4b17260d04a2224628d9d32816c879014e87904d387932709ab0f2650af71fcc6c857f81f2605c501f1e626b2c9c26bc3c826943c9940f680722de81ec9fde71bce7189b076800e1663a029d0f205ab0f264efaf7d7c2bf597f86ea1b17d93bac49817638c0b31c07ce1e546f817281608be7303f202232022d6c45ff080163ebc45f117f48f4e05ca038f9c0b9407030affc4b80f9c3ca8df02e504c18f88be22fc01f90111901108bf0e084fdc2e26c6d015181102ec81c461481100e101c3601f387932703b503c03b504c09c20f26546503f2022320228f580ed40b13c8076a03889049b58d90061c05d929c05de28cc4560407187c9d82a64089c1464e627409762384dbc8c768364cdc4d8919f2dade6c49b41530044152e044e64f884d987904ce8793282ef1be620b561e4c9c546f1cfafa3909b90f209bf0f2ed650a800222702b1c0ec3ba0f27bb73430f6b2f9da0b2b2c0205e000029bf7421d97eeb01e274e42165758d882d5079329481104ce07904cd87904e2879327b3d811067112904ca07932bd811148111da8e0a80c763815531c331e0b81b2fe031087891054c76903c9f0038e0a80c8e38270c3c826f03c9939901172bf350754739c1427c258a51848100cb63bc0ee57f00e2488063f1c4c4bfc1100c7e3806d52f02c9c964eb1fc958f0d64f430b270b925c62fe01c7dacd2503c9c7ccb8a07eb7e8f06ae3e2742029818a40b590361d086013a0e28907415804e838eb7a8a92fe164fa2758879cca4a2062c9d9605403c004813ed676ca137a1e4c9d94924628c0f0919e3718dcbfd5ff0afc024a6b27c7c4c32e204924938dc7995098250958fec9e8df425cf823408158001e7dbf6d20203c1d92630201c31e2a1fc593e9709f610203cdb7ea6ff0164ee5c84da8793964e109b60f265758d65102a54657a13ac0b4580bfc4184866aa26121bc685813ba0
        else
          if i < 59 then
            if i < 56 then
              if i < 55 then
                0xd6545ee9bbeec53fa7d1147188e9877ad86503e64725ec27b7607b9d6b281f2a392f7db452118350851bbeee07d2378c207bc90869fa6d16b0d6fdc9ffbc88a25fff869b0c2505b2472d6f5b0f5ad372a2bec6241158625e84dd6c7de03003fc0eb70dab5a6b6edd1002d312c554469b800a74d29ba6c211586251e001cc3bff8d0a6eb7ed6f5b0013c46d80fb9b2dd7a81c28ce7f9614da6f910a22207b23d9f3c4308bd5ac281df97ad22cb4d869b44ba0a6910b6bae8290631a5c1df48c691d62034c60e3757142eb5a1806902a4ccdd3fa98a00d3a76c169813349a4ba76f58b67e21220c7d8152616e0b4d52c3a808013169353103a749ac421458ffb37d254c7e980e55f0607a42296502983c2503c2793c202993c24f3c201903c201a93c202db3c25ea40f19bc34d4a9f93c75c2f87aa868e1d19d801a40eb0887eabaeae0e13602004650d5fea1a1806902a6342df181d1be98ebfd3d9a6ce3be9a4d176c211693e5c67e93bbae103a6b6af92f55b1cda24fe9ddd73587b48a693758842b43ead16ef1e20c7a3c2fc23c40147bb15c0f1a9e809db50f90d69f67db9735b8f87fa18241f340b4c059a8d05358a536888011cc1b9086664866659bcb830842106fa6fd0dc138121b9a090acd01f21992f75b38b175aa9dbac5b81b34cabd0905cd46b41d629d34f4aeb7ada790c5f080240ebeb5f9f5f4d853618da6c30600092d6216d02fd2c2130004900071348e105006902a53a6ca665a1e29834da19a39594debeb735536b701a5ac57a36a3408d22a431381e50353c325005262a502bda2a4313a1e41dda178300d20000446440f3190205262a51e31c0f13b89806902a40e9302d30903cefc7fd1f9ce6eec4bc34b0ce999416d4a090ca080f94a097b45ffd381ee75aca05ae4e4864e4031e4e4bd01df0620004201a4077c1c800089334d5fc180d205481d209482d2606a4c0f4a4e7fb2a7beb66eef429db62de07c84441370444bd517cd3e69f350fd5f85c185b56b080d28810a204c05481d21404a4c0b481498310a7e65ad307ababaa18431b20d0c2810992730a7db453e938a7dc7332dcee6e3e68b7a01978c0630205129b4430406902a51d6214710b2b08b1278b13d0b1218b1016d0b12f43a0e28eb10203c49d55c5c8595845893c589e85890c5880b685897bac4288b70e22dc213202c413582c4109ad1620842ca045d8862c4035ad6b0800de204006300610015c4d6229c28b6b67ee3eb7cbb9ad7ad6dce3ade214c1e0c2c6fd0c0615eeb6b5f2d23412318030201c65e5810163280dceb404039a0201cd0100e74c081b19796891af72f58e91655e874cbad071021ecd1170ee1dc003b807b93fd6e55c70f6bdb14e074a682528a214418e111c0c01016077f0102e66e3e5ac86040d8040592be0efe85f7c4a8408471b82
              else
                0xbd04082042020622a027604902760496b681a6ce02490c86a04bd5afa7882d22b8a1e48a0000e660c410f90c6d10146cfe7b3d620f48bc393122645eb1537840f873a02afc09cfb3ed9da5b9138e0920374ce80a9b01350c6366e886cf13027f5ac8775c34f9e07000198c0726806e8801fe1dbeb5d6b25b7600718808dc33d6b01f7a4e668d80e5b84772de5b823a33772dde00ac30127cd799d7fc97b4f3b8b7e5b977cef3ad65029a5026d50201e75025e9c04924d1dcef9ddb1afcd38092a6d6b376a685220249b5409b54093517cf7ce1418f840f4957bad8800fee00b779b4f5baf7c1609b61240310124ed8af341dfc5b82c136c24829029121258b37b2f35b579ac2cbeb407682481940b5d4093d409e940807a9408063d4097a0fd4124187801d3c001da092d72db796b58b401f91d00d5600be082e347f6a03b4124435af5b41a8e4020807d8092300f528105b57aca1084c03d4a04112fd6b80065c0064c8306968947f69d4d10e807a940b10eedaca15ed674407682493635b6cfdc84cb5d2b6be7ad7f509b75024b4dd8ee62aeefc0c229e5be229f1318c665c74e5c99181d1084c1ddbbd4773071084281ebd089e78491ae6bdc56b6dc77857a147a6145d603f3c4289a063ef8ab5c0e9b340e02b5f1df466716f45357b16b53443a1f7a2cabd5adca3771f39fd1cbf4407cb1f7eb607601248de2076012407601241c514aca034a0394daf62a5e9e28ad6b590d1471a6d0210a183c8befc9781a021120c965b89796f6e838992fce070c76a0af30814180692dc77a1a592f65406918852528a5b8f2a7dd97a680d38e8c05481d26f4621dc137c63ef1378f8f8e89e3d69a195411c806411c806a51c97aa08e40b4993d1ca87ad8587ff57166e136806a51c97a2bd01642bf0037b800d4804590a103fd8a1045918903fd81e4e04781e9aef8c1bc74d693112f13c0fc1ac714086b602a9ad332a8239014ca3927a39016da392f51d231a4758fa310ee09be32ae34078c27888ae3178fda7db0abc5edfc7b556f6feec793155a4ebf7e3b6bdbd083ff1e13f4f7ab4d0ca05308e4a08e4f28e49e8e403528e4bd0ba4529dd12f3432816c23901f023900d3a39016fa392f713e66966733f5b5c7d8fb109b40b0205938829e05a643320228c0b0f034b0c02c0815f602c0815ee16a6b6901557c286445694f7db64be4bd9774d06d0c52334e86a91ba7d19cc6cef25f4da1b588e523d495d28d6e289ad6d6a30cac28e4031e8e4bdade59ad6d6d6c32b0a393d23921a3900c7a392f5e91c9270997eb5aa81adabc2d6c5bc063d1c97a868e4868e4003000186c8f21a396eaf7a78ad688f0d7a00037b973475b0f2e8643801df0190c01df01b3c86dc77c76b6c5be22de10a1e3be86805ae8e4034e8e4c28e4f48e4868e4031e8e405b48e4bda
            else
              if i < 57 then
                0xe06d2007ac04df262000132153b270161bd64b7ea1a1a00012f5d6afce3527db3982ed32bcb6902dc3692f4004c8deb95e00264047c4e001323427fc2f87c00264447e4ed04e0b69328aa0138579dc0047234da5faf32d8009900c413100c49313926b5a4d27a03c9412764cc936df50db1b2b8c6d6d26ed06203481d911e01d906909c41310470a9178004c80ec838813444c823854cbc09a22640b6cda56305b66d207b026207b0262432ff5b9a6aa81d906e045d079026889903e413102d12a1782e908a70c281cc11742240b44aa5e00ca4004c85508809449c88453859026f9290000e10aa213806904a7c03483f2021000890b5c8310bc01190cd0a31003f2029099110122938c034800f90aa1938137c88835b81418202452701231393b19990d243818222472700d20549b17139125178e13b88732d3625e910e302520b480123938069224727454f5b5522472748d0b98be10980024ae66a72ff15c98670418822742264ef407c601a40a903a4129805a4c000607c81a205a24a2f167e0c2772305103983438001a61006904a42a97047603669180d05144dac603de6fe87df87780f1bc88b72982c340586a3800125ddd1a9d2fbb8ac31d9f2e33f4034e3a8cfc749758967c67c67c67d6a54a3a1e48448f03f509179052d848b1f466a31e70fd8e88f8007cd02a734a610c3f9780ec89124fe8cd0e2894c0048bf5fb5794c0764488004880cca0530b24a0b24f2b249eb240354b24bdc5a3cb8cfe4f8b736bc83c500903c50193ebcda02df56234fd6d27f174de9d3fb5e7796d36029181e5880d3ab1222f5942881446537806903a5108e5032f527ce611ca085e49b6aa958c266f1ae225a40446f00d34da184ef808bd8e83ea6fc604d605232f8ee82b66eca86a64bd04d9032c196a07a1a992f6d3f0d50d7b065fadfb60312f80f026b031026b0396fbf9be0f4026c819026c8194eeb78313bc0c2848b9efbf6dc3a14e00064003481538ea9b85ac2ce7f5e318ffe6c024180696505ba50205bb5027a5025250201e95025e9b513eb2fff42932125a36265f897e4b0001cecc50b3f819940fa5409e940807a54097a053ca05db8b444a48249964bda63a20c98be03479a1f3a038fc7cfc9ff0880f4a81094404924e668c018016b303aa3a1002b6c139e09210038cc01048c5f0187cdcebe05b7820070f8f0092b92abe03039f37cebefd8d37ce20778bef59ea0bed1036c04d44fc03c574cd0f92df3e298a28e38dfb420746e131049a3ac71bd6cce75544063040c700f155b041af00f14065b2b4075a034a05ab80ca0b74a040b76a0407d2a040322a04f4a04a4a0405c2a0403d2a0407cca04bd02a40e904a513af92fd21856ca05baa04bd49c23bf6a288746cd47d41134628901162299e453c027604956a0780c7a812f4063d40a86
              else
                if i < 58 then
                  0xe2ddbe2cc763f2c2c0482c049258f03e9c04b5ba6d3975bc9ff2e9bd6e003f5804be6922f91e7c82d93e1537d31a8708c4d822fed865500923f3d6fe708ad7adc974ab5d37d38091f27eb59517a0b66f84bdd5a68e62b12fbac2c0487627b9a2c29abd23c7a6b6b582480e63a45245b1b57ab5897fb68d85cf1e5d6a7688787f442e9ada04200d8809248ee38f016024922790ea134fd369209962fbebe35b84d5ac06c40496b0c23adad6901602416024185af5dfd77c21e6e17c6e31c0e9b8bf03a2101c7edb8b3344207865f897ff372059c918128f8420384b01b282d8be12f406fdf09e5f080645f080b75f0816c5f097a126d8059cc5812c3812eb9a210ec7ec2ffc01a30edf6e15ca5803260031e2d7b369f2e9bd5cc28b8f73652101ce5af6964203876fb9090cc081670d6048ce01671160490e10ad6002ce69c9080e04d1d1081658e75e8b6b2857a12859a2106c755ed36130e88407111d1082e46cef0c3a40f457ba09090e56f2f75ddf8ce8ad63eff69c079df0b67c30a2d74db9537c30ea85fad7a6fd36960788b5aa7a404896688407397e2103c2101cb4f5b4309083e6b615f9765ff4d96874421782b53784bfcbe5ebe74dc6838bac034814dbd9293d92f40a6dec983f223927180a6dec949ec80b71ec97a00124a2684e6c7b2617b202dc7b25e8004945028608200092513420189342763a153b2707b58e3e3076b871000717af978684f240caa6b5c35881d2ca0536f64d8f64c2f640b6ef64bd4406fdec949ec97a0a1440a444e04a422909a43a921a4d29b3a2a6da7e83d0143069111a164f421f02d8838c4c0a1a40a6a4e01a7c606b10527167e043ec0cbc761a4050c1a403106640312664e3328143061111b138240f353b14c40b345df58a405942dd11de4769c53c08c20597b340620c4888ec9c99eedd8cd0505202b60520006200062cda1b8c2a784e02900bcd220f160f901af5443c6441e2c0b11f226d6203487821e01da302f5cdc773bc6d78c337c1981de00a583000a2f42d551b0d62d1460d8bdf7a3af03f098103f09815f663dd027947581ddc0a421ea3a5abd1cdac4ec28854f89c054e918d23ac40e940711bb79957e0e00e940710bf103a501cc5180a01d300f100840d801440ddc14403920a480d803a4074a0580ddc3a480f103a506700ea021028291d85100ea051000e9000e90aa110121939942655dc80a6ddc806fddc9b1dc985dc949dc816dddc97b8a21e90fe83bc078df9f798c6b0e960c4fe44481f50b0bc0320e6421840c40fa85842596585e3b06215402700d20a384e02db7125e807b460a52d0066f620348152074e2098a2e4098a2e5e804c717204c7172cd8d62138ed0c2066502987127971201aa7125ea301af1b58ff7dfd68ff1c34098a284098e284013ebc7506d2506d202e06d202
                else
                  0x310004900d888100e488119c0e08405f60a405540a405f60c407040c405540c400124001240362204e62040392204665b00f300c5900d400c593600c59014c80c592f6cba4f40d4c08407221c4600dd302244375004b41b66044880d380c392d7add828cb64758838611984061883fd02c83f902cac0334164603910a2300cd05101c8851180e44288c0506144e61446c4069769dba20e0fd90a20cfd0320fda0a2440008800088133e1fe0145880cd0515b7443fbc2891abc21cb9f4d5a29bcbe5f2c06e4066828a73e8863b4c633e98ddff833745de3014185139851199406fc0614984061480b500614948061497a054db41887d80497911358a20520119a0a151d234b21a3ac412c420812c420812c420824a7133e2d562f8624f9a4412c02092c670c4a7341f44104e0905cd025804107f684107c2841392a50bdf082e586348758c7f6bfe31fbb6134a1b5b535310ecd02580412211e14595948708518ce8eb1028308273082300d20d49bc61ac62eb58868231c621111011b00d3a0ceb0623af06bb0183c49dbb9d7c5ed15fb102a40e9d0253a12a842c177d2f97cb1de5e831b667eb961f980a5e0fee062c62eb5880e2e3a4bc3c0a748a1e353b887e583133700f4fdbbcf9a15d7068bade3f4b7c2ff2f701a2f10fd8052f07fc03122093e7841f3a0c51de31f4fa6e7fdde58a78049f3d289f58bb1f5cbd72e763965efe5a46205a69241e10fd27239a6e2103f83c153ffe9dcfd3ee5343dd3045d66501a7018124f018125e87d88213846245091f1823ef3e737710fcef2fbbdd7e5808c3891162ee380b51f08074ce70b1db006e4073b1ca0f84a0f840964024037203af8e029e7c2c9c3bceb9080ede64db5f096b3ce49f745c400871b3800fe0600945ccfeef78166c072b1c13c9e4f5bc9a63a079111214b915201b901d5c703c88996e9a7ce61d841e4334403a58011382c44203a38ef0a490a1233a5bcb530b1a09640249453edddfb1de5a17d72f76a7cb358aea7cb118a3221abb01c75c1c32a83e127be100d4be12f611e5c68330004914758f2ce67dc0fe4d42f2cfbe5816b2bcbe127be100c83e100d53e100d4be12f4229043024273521e9ef4878643d022900f2114dd26b1e1e83be0e27383b690eff66a27f2d355317aa03bdc9db1c5eac0eeb03bd2c236c3b0236c3f3966b01e3a90fa378c0e8dc232de3b871eef05f897d77a1eb96036202496fc17f41fc6ae4070cbe338c648413bfff2e868ca0530f84a0f84f2f849ef8405a8f840320f840352f8405b6f84bd0036c6d656ddd0031c01b10124d3192d377596245fd874d09ad7bc00e362342b4c412c80482270608967ddaf4eb6b655b7669eeebab836505b57c203e57c25e87621a928be69fa185205ee064919d491bcbb7a4bbe6ebbbf16fe731d777d25c32b775a7ad
          else
            if i < 62 then
              if i < 60 then
                0x8e0d6c4652a035e244035e245ad8056b0fac65ac287c1bf4e996d05d588122133403384132c03384ca1bf8d98e442eb840b427c4bf8e44561814ac0d0c204880d400ce104e500ce1328b4da9e38523418ac1b9ab3865557c0db556cf2205ea205ac43a848482e8c4080bd4408963a115268df9da45b8124440b560c971023000810779819077a01958c2be0045e440be44091f1c1ac2104064964b1bc05ea2040918205a6501a6019c279019c25ea5e1bade6ce33281f500ce12f7405ea205a048c102d00d2ca053c03384bdadb58c3132085e0fff0327682ea840806bc409103a71243f6c08bc034b920016e406649946ab8bf06aad5b3061a06860d2440690d015203ea1a5a05b90199265d6f6b8b8d297f2bcd99cb6c1a02d50199202de019926503a7b42c601aa019921aad0c20f0a00c6e5955fb20a00c4660f33f44fb508d0341869017c86922234c2782b722b9a6502e0019925e800ee017000cc9065306901fd8696f673d9800ae00fa86969276c70f280cada03324bd02f40d256d477d8dbea8e03405f21a488a5e9d600fa869682edc3480ee4248fb04a619406a0066480fa8066480b7c066497a034e0332421ec884038b2f7a79a6c1a568be003ac14de20c0038c068f0d202a80d201982eec3485ec48c81a3c3480aa034b417701a5ad03468690d542f94c7d8e0b4ee7c2ff59f0a32816c00cc901f000cc900d400cc900d380cc901f500cc9016f80cc902d980cc92f41a903b90a2d07500f128c29ac3f947883a7c789c6630600aa034b42a5b665029a019926d019925e81dc859682290cb60d206910d245c3eff2aa888539d832f338f5f2aa00772065da6b14dd042d1c7f74fec702fe8780d30cada03264bdad01a62b7eb96c3ca5da6c32816b00c89016a80c8900f380c892f40a903a5c62d8017814fae2df73f2057aa30985c694decd6b0f902018d04d7435ea53691bb6dd335f5e8034c0ec7f7139a8ed8c12fad70695a6c29ea6e540fe40481c448c0e224603f901230388900cd0891995b0063097ad803184bd070b2300d20b483520f4855223492092c224034e22d349648b80a904970920ced10247da2aff4ea678779df6b1001024d0a4cbb80081617e3453f991da31927fd01862092e12425262648b28382101c102901c10310004939881180bec1880e081880a0c409cc408da1f3afb5753500cd709299824b8493c7e65e93e884019103a4c1b8a12500d322f358a7cd71ae082da62dcc0b4c7417fe0858c5d6b148002f9042884404437f818910db4052d36a28eb1199004cb6fcb61c3cb0f38561c4892b5070ebe0f77cbe587def3ab80c19d40c4e620467310231c7e1afa39ba02aa0520009201c91023621d0e0e405062046a4fe9a627be665885f408106610811bbe33e33e33d2a52d0f03821015502908d604101550
              else
                if i < 61 then
                  0x57388174d87e985e30211a57ce0a830620b8b0720b9110287042171ac492f49a25e03dc04403dc36588e8112203801443a344880f705162133c034a412119a0491192d06e50097f61bd00241b6c025c30c921920c85192c407980694816f0069497a60cda09c0dfb012b6817cc64b16c01a520eda042118e052b2203492210e03c58210203c38eb064b0c118006081ae4a481ae4a4830076700bd060823e4373345bc0271f38d5c05e78fa619d4ee46f9c5bccf9bdaef588c60817bc60817bc608586080614262fe8059a5c23cd43a78a483a88a4823e1c0d6a031e40d6a032042c3041194039c3dcc232807233fa758cca034e03484a003484bd0901201d6022d32bc80d212f4006081ad8a4a02c463041465758c0918305a01a40a965029e01a425e80c800d2106db80c560c4c029784200061f1da02f4182c40e904a41a901f518202a8182d016f00d2102da00d213280d300d2100c880d21016e80d212f424b30254b342bc4418ea039da8dddd4070fb9d55d05e40c13a82e05e90c101639460030e58fa091ac815cf22c89c29ba6505af01a4205b001a4201a601a42019101a4202dd01a4203e401a425ea3a80e1f611afad8656d01a425e84986699428813500348403ce0348415e81540c1682f1c609d41f02f3c60913f41f0a60b0ea059ea7ddbd5d407234d70ea05995e186502d601a42029e01a4201e701a425ed0c1a5060aa61c05881557c290ea0b8b5a582e045e0392585623a80e0508bc07c4b06c47507c07a526b5f675ac291a0694182c5c8c5adf5edf3bd100e4f01a120bd315281c2f445482f4054b359406a8068497b60b850520eae2620491152d118a902e902900e4b8cdb0f82e90297827f414ac3f730b32a800d092780d09016a00d0900d500d092f4c12239a04ff09c003ec01f5142d04886682698068080b780680826f8068099407d450b4233a46413920340405bc03404cbd1feb0b01a4006a80680827180680813fc870b4064006808271c0680843c9df837ccfc0fa0068080fa0068080fa0068085fb03b06aa8570b40bd850b35ff43c0bd85080bd8509b47535575dd5b218d5603e08c88110d53819087901107ee0112a99701c6aa4073fdf33f56c3ed80895434198828589d7f3e7caa8778971077917909e898162462444624405708b8057089919be8b9a1003dc0e6a6facca1330033c4034c033c41340033c49e033c403d4033c4bd02b830cadd9b6da817b0916b135ffbfe9c0f73eefddeb5940fa4067880644067880f98067897b64297db497edf4d45f34faa80f09158bedbd3b9897d69abeaa15ae96b5e82de2312202b825cf00d7891015c0a67806bc48806bc4885aa0230005f023d88b3c46244462441b6f011ec419eb9f27edbadcaaa80d789122d6435ad23c035e244e3846b80c59046b80c616a556b083
                else
                  0x55201b8202dc01b825efa8cc2201c0d483d20005b81a3dfe7e3d80013e386611615ab10c01dd11c131cc809c001b825e8989e406714ff96c1bfadd7eb96c9058cc969498b9850290b5e36901e56e1b8ef517dc1602e101b825e8385e0d7a10565f5120cef5b3ad6312feff8f3bcae96e0a5ba277058271006e0a77cc004dd80dc132992c1b671a284d3d8517ae8186ce313e7c0a2320a201e801b825e83b4e03bd619b006e080a6406e0807a006e097a07f28f86a1fc78a5be3b280f400dc12f457a8f722b1bf5bd9f94e2df9dd1dfc18cdedb16ff3b8ea4ca6cae01a801b826c01b82029901b8203e301b825ed8d01534144f614563d8f01a0027bc69963baf8de677d4284a428820e51800978107f9018bc15d0018ac4d33280d400dc102d600dc13600dc100f400dc101f180dc12f5f0288c82880b7006e09ddf2c0bc70394e18290fadc222f5b845a5368018700de8f61ac0b680370431f73f7c7abfd7512f60a9ab62180c780dc12f6057a417087199fd2a0c8695d1601bd03c440a419ec288a428b16cab384829b282cab3e180a6806e09b006e098406e094806e0826e806e097a4b40f4a6c253f1f5b29dccd08e719223f41a1a2d56b7037adb90bf870986bd28517e3b9c617f237ca6cc109a2cf61445214488891db9bbafea803f56bd5537bafbb73517da52f86ad6e3d9f9ec288a4289123543680cacaa2d2bd356b0f189c74034a2c7587e4d41de43385ad6aad6b6d41d7abda6dc8ed6c069f1d3c7701530f9ee5adc03de2443a4440bee4448b281f080d7101f100d7100f300d712f4741c87424807bc24916501e601ae25e84e68092203dc10403dc24415942458b280f300d712f406902a5105c60820ac609205db0920acd12205dd12201ef1220e94252442b842480bd08882ff488b11d0721d08205ea01a4c0a8207205c908205ea12205c9082069122245d60b9b2220a890820ac71220cb72226ee0748253cb0057c1d0721d08205e80190c0afb018fc080f789102f409102d215fa24417e24448bac62322223222050ec70569891064891105fb911220bbe2440bc424468d153cc7056e89105fd9112215a412415a82441162be46c445638d357b0e17624448f4c17d088ac60d4a39ba6af959dedcd0bb522295379c2c4442c4441768444176644460cbd222693dce99a0cdf9e7d57dec00d7355d5d52eee0c6af06486ae868b1ace8d99544bd115886af49fa70176444417604440be844460a860820a2150a1041c4080b12310e82fbc88910ae51220ad91220bb622205df1220ad51220b97275e105e21220adb12233ac4b281f080d7101f100d7100f300d71016b80d712f41e908a42b3848b101ef1220ad609205f3222c407bc48817dc889109a44a922a6c85e1109681718188176c1c8177440bd3eada8aba8aeae0dd6305740390
            else
              if i < 63 then
                0x3c03c7814d51dc1e25940b6006e880f8006e8806a006e894006e897ba0d8424c7c0c2320c20a8a0c20a9f0c271e74b747550306d90b1205458613b74d459d8fbbc36aeea0626c13540374405340374405aa03744bd06b12bc71800d8639954806e897aa403744bd0549c73e0610384e1807508f00187144068b1cf818464184a2033d8fd2d5acb4b754cf6184315a030f8fda585773d8611486166ad76b0b18fb8c480c800dd109c000c2e096600c2678c0060b1deb63f51ef56035403744035203744bd0bfa2e214850827c0c20af45df03092f975ac33ad693837da87a86772ef9f3a3ef5ae078df82ae4b880ba40880b8406e8905b2c288402b0e837005a75988571024806b030806b0088d6da93d37b1f39d6b1ec233641640d8374d9c236250f39f0308c830807a006e8955f0723c30a6114605ad8b7878eea4f817e2dfba006a006e8816f006e8807a006e880f8c06e897af8184641850bffbb5361e3bee6dc77ad605b403745a2fe3ef5ad06aa037a0795a435aeb60cf61845218429faf5ededbadaaa0c57fc93dcf618415acb42626da47101a6c8652a3205440258815117662173043800034f80bf0025886741c908df1d10acf9d96b43a1cbb3fe038f68e5a6396d837fb2d72ceda65300d300dc900c880dc92f4905f8012c42be0748c158016417d87c462594069806e497a0b54037256dfda09c801b920d4f5e70151859000593a21c180bb5611b61ac3087f1a901518590005966bab6d9b6873bfae750db4ca034c0372405ac03724c203724f40372403d403724bd14952620ec526202c608c6d01b925eaf6875ae563c2ffc0c4fd06c1bfea686b6efb936ca07bc0372413460372405ac03724da0372403ce03724bd0ec62a214962a2c5d17f4d868fab39f6c7ac058c139c1faf73776563169e0a016302e14d1dfa057acabd0a016300e2f57a1402c601c08634627101a5102a30a201c02c20d822d20ed604cad2d7185e48131c034b8a73be5ee3120e064603a44634109c09c40840776178604a44c1b2222d61d3c01360a8e0a2c4427d2c9d16b101e4eeaddc00b498c627cf8144641440e098620048dc4b199f451e0c631a000100f00c60f138b281ef00dc102d600dc1014d00dc1016a80dc12f40a8c2880028a120cd9c62780b1b3b67936017da7a5e6501bf01b82019101b825e85598510557851799406fc06e08064406e097a15f238413ec1440b8e1440b8e1458bb1c7b618668af2ba336282cd52d09f488b1c382b101c80d605100d6051251ab0302169e0d219e70e2b5808d4d0790799416bc06e0816c006e0806fc06e08064406e0816e006e097aa40370433a6c1c152a14491fb8b5954806e08064006e0807a406e097b60a960a2189b0181284fd4d06a840608a1954806e080b8406e0807a406e097b14de433e577ec0f1b6
              else
                if i < 64 then
                  0x84398840b590063181b2de48f0228fa2ce2b03c4482b02c480b8362b04c8f051cb9b1580e458ac071c12b03c0851c1b005d01e2b06c2b0bc2b07c2b0ecb2478210147201778ac1b1d673ac812b01c42b01c4b05de4b07c8056158e620031101444c4eb1b2a32054413803dc07c38a6505a801ba203e101ba202d801ba25e85768149e620b5c03744ca09f8598e44bdfecfcb68f94e8df33dc0de03b8a2dd8c5d12980ee47b74745fe7f2fc076fccfdaf162c50bcef2ae03b17fcf0d7c2a376400065b03fa8c2f9743ca71008ccd9cf61c7de09c0e7711b375c7dd345b8fbe6f0dc0534797c1f94e9797e6cab7fd9360386c698375de2c13f1af111b221f4ad16e88fb9a8002f660408130007a9b76ea0403888100e2288102e010160102e72dedf8b79e2d6bda604058e6f3c7bbac60005cecb0fc686a8e2c6dac78b151763587ec962dac7b5ad6b5378fb39d72e1079e0142a78321cb8ad69edc600055b963702cb06d59fb3a84ce46cc17b4da6942c54511f7c1bac000b138896816017d5f9d2f1d0ac44b41327623f93450b4073575ee8d9b18279413cf2760113afd2f051d8c8d909e804e6c119f6ec280ac0a1bc03f7b4db3e5a6aad99460021983df54749ce6a30a0fc0c596ab6d30af3b0013cfab791ff3bd0c7dc21e762480c223600c208600c23a600025c6798031e7c2615ceb189b28c6705a23a094d82be2604b361eb666c382e1824fe20d874f7c0d1b13640611bf0126143012613f007474dbcef9358d39ff44bed765e2b65a76da46daaac9706ed7fbb5c058c494cb4a7660bc67280f3c88e769b6db68a594be62d908ef01cb211de039ab6f38c139e07b388a2ee0388d941515e1bb816167e2a05dc070d52c62427a40f1311a4f302e181e060b533d922dbc3ce7aa99b6caa7e8fa0c88ce3be11f68a2906b38909e103a6c01840dc09e703a4c6f0c2479d2796ce7c54018823c018922c778a3c06100b006100b1c796ce06b103ce0a0ec00aa70c201c10c201c10c20a9b0c22804c9d018401c9d54e9001018401c59aa77043d6c740b5c03744134403744ca15e41a415d81a417ca1c5a6509b401ba203e201ba203de01ba25e8151017360151099000a1064e1710c7381e10fbdc67bedbb815281102ec06158fbb89fe0290a5a029015281105440610bd000e45b1a0ec485798a919061016684e3827d430a173be9dd50de1fd6371360a118981187c51838538e050ec598a519b633befb0017c1c26c618a4d8ee04c1427166c9febb2d4a6bab14df13ce1f2d6d8ec62b121b82bb61996335737710c906213f703202a50220abc0c2ab7e9de0bb01856302fa19ab4b59df7db8e054a045634d1d31ec6038cee021067ec6eb13a6501a601ba25ea215e82e423c830423c63e5f5fd72df6f82b04049c4e03db84e03d98141581e3f1f8fc700
                else
                  0x41e6f00ba01e6b0285f01f41e5f0285701f41e5300ba01e4f11201c82e703c6e02e603c6658c67231340bdf9067582108789d628824f3be026400cd669112f706cb05e4837964006580377e79103a310c301ff8375601d18f618533c2b3c0f3c036380f3c0385819620dc78005e40dc390817e60dbd80888f6816de03f4836c611836ce07c20157e096f80e0e403806501b4f11c803280d9f831f409ad8ef580718067b03a68069f02320273c03280d8d81f000ca03616096f00cfe228808f9c17ae0d73817c80d7185403881482a03c75811d62a01c40a401ff8353602fa8352e02fe0352602fd8351e03458351603420350e0346035061502600154834ee5a0a807111c9b034b61501e3902a90693c442a01c40c226275e739de303f18965823ec13020030064832101e183e3128632279000c640430509b222702138e0f3a01c1e440bf8173f01e3c0a8b1d101e088f029bc085c6241c3f01c830c8c015385642225d233890005fc0b6d80d7e0b6b808895902d8e02710e600c61061910f381c270c1b0c0b5188c2309011e709f18c67a23c8900255a0b279ef79c140a2e700f080e39c8989b038ee03b3e181c2301c0af70cb0178293405758034205af8612f404f7cf2300215a05318258609e39e070fc5747c570293c01a102e4c30000db6391d6f220ebf8612f504e1cf001e603817ae181b9806a30426c0a071ce10dc01a4c75bc00035387a09a78607901ac079019c00019bc3d04cec028904cdc3581bb0065b04bec13272c034205ed860804c5cb39815e104c02d202f3c30977025f618c8901e000182c15c901f4c88f000025867910001df006840b530ac0bbb0c88400c4e581cc30c8a400000e3e244078000a4712203c25f809258e72108eb00ec0245659123c8a079114f4028ac709f401fee022099007f588879c0f5ac99673604560e701ca2091100883e281f263843d00f8b01d6045609b00636c0ebb2115821c07288022900f2ae980deee78e41d648728a23910df67c004441403bbc4040c78c253e0767829e4e38e3d03b0c318cef03db01d56000ce03e281d46391f47a003c898f40e730c05a4055786f422898de070227a071b86738c89e81c3e19c6045c9a1c1144078e318c8901e7478046140bbf01354431c0f6a05d980f6a05d7888842222239de44f40b7700a240b730d60a04c08008782298c303e45c08a28c39011103d640f440390c20aee3de0c418159e40583c1e40f051cc7ac88a208800f203603810201c100800900009e800f43ac1146c189684521d608a626c4800f39011103c880d100f3e793d680018c7392ce844759211d6f392ce42148470af1b66259ce422fe6038188eb59d08b83c8fa11f439105821dc462ce7c8a391728f9111759d64453ce440a296445103673e721ef792122c1188f9881e800443c8
      else
        if i < 76 then
          if i < 70 then
            if i < 67 then
              if i < 66 then
                0x3ce318e05fd3151535d5018c14c81a07ff0fa71befeacc2719f4eb2df5ad685dfdda77ae180f080e2cf403c20382b937e2626c3e19884099ea2bebddcd5263dbac126d9a1f34c4a002992dee784f7dff57c7b44bec3c112a158960d6f5e1edf38676dc87558cdc3d8e7e586f7b2e03fa03398fddcfd8fdac26b905a473c5aeb5d6bcc7fb9d0eef587c2707c0f07c470f0cf33407580fab10719878c87c1fd556839e086045b8861e16600f117e004578e6047a01e06e6e697b9a71f15c19c0cf2619dabe5742675b43bf5441fca561cf06700788772547c1f07c1307c2b07c37034fde33f1df41bb6aac660b4adf8e47b26c3434d38f8160f8361878cd800ca62b60a539a5f8681ea80c96251f01cf2e3e03855c67fc072d603da1f01cdf7f95595f0480dae687ca70980845f913f8f7eb3a3763f9a55f8bfe0b4a77812aff094e017ce0ce8136030d9c0bd705ad89b3fae7397d4f29fe4cfcc770584f840633006800783343e4d82a19a1372f5ae3d84781ba7875c148719bf7d41633040cc06b7f6bb9f95e3df52f419ea8cc543d61f08c1f04c1f0dc9d3f7cb66b19f8f3de66eaabcaf2de361a1a1bea3e15896b54bc3b6c7d9bdb4347c1707c0f07c1307c13163f9356cf3f8b8f81e0f81e598655d1d7d05387217a0eb0c16115efd83e0b8e08f408c714e22a4405c61f1acb2681577eb98689fcaf169166c47117e5ef16c7c4fb91363f35fcfdcfb4b648faa6045688e045695e58fff85f2d3b05a189f1fa2b189ff1cef9c6cd3b0fd2be4c624c6f18627f13f934f391ab508c71897007e27c2e0e27d212c0b7b80d4e72817db785fa0575400bfc05fe3572f093ca49b57fccfd9cc2b92773e638402c097758341705bcd1f01caf01d87006f5df0c8c2981a0988c3180e2380e2d9e5194301d3f01d970c1a1381a1d81a3581a2581a3f83116158a380ff2aa1dae8c258589b88cbf9030a05a01788c1d80e91805a0b59037198d7d8b2da3ae97f2cf68c5b80e8786750d04c0d05c0d05c2db1698d4b0c31b6a6c30d07c0c4cc43ee753b572e5861a0386be30d01c558681e06826068163f62e2c34070e7fe6610d07c06d38656f97b80de90e02c340714bc341303413034170340f00754f44ff4ae750d01ca6ff0707c81850d01c0dae176b98342720de9b5ebdea73ddce27fcc4eb146ca8cb2854903fb62207e20fe98b80f825580fdf88901631483f5e1483f56027b056594c1f9f12de5307e3c5307e2c16dd01dac877a1c8cef837c60cdc00ea603c219603c318e3ac6240fc41f4f01c4f0c0ba00fa180ba20f9f8640f9d8640f9b80e23861223cb025c90e025c0ae0273a4659c8e75bc8eb79881eeb1f81ee72c1840f19881ec71f81ec310c640d81f80af1de720b9e0f4b80b9a0f4980baa0f478c40f458c40f438e5f81e7f1f81e7b0106b01f
              else
                0x40000442a144e0f15cacfcb08cf11ce616406907207620451027900456b035f830d094581103d781103d7811078260463019107fa01ecc0881ecc08bd08e504a44149030650152e05a6c41f2dc87f83c1b337861e8c4400b052e00c80062c30806e03083c07007e811fb0dc0f0cc0f2cc100ac20ff21772f6dce80d3e500a0191801959f479fe880162b86af40803e01530531a850e254000c58690801600dc0697a7ddd7c200593ef838c4281e0991ddb7b5c4c3c073755e1003c0f01cb550780e2903c0715e801da032f0806600d106e0c4a8510003e0c5905940780e568d460b97a01f280c80400f1100162040822f84090062c3c806e03c8383711020316244031626403162a40370244037026403702a40392064274c064275c065e058814208be142483657e0e00690f04c04a5518a4078262a7c1aa11120c0b48781e1aa62134f920281e1381e1981e2b8154e28afc2e9547ab6b550e9fa3f42eea8558a0780e05f2406521f48852254f8077c2302202140842108428613a5c034878260782671be635042618cd03c0f02c08e601c019a006930428154e03be098034a18260851a43883843103c131bb6ec3a02a40e9418dc0920983c073140a078160781e14d3109a021e03955e01e038230a3a7a07360348152810401a5020131c06481e178040b8ddd90bb7a559b3ac4081b03c140c0101e0100e7a141179f16c0f15c0f1bc0213c677e04b00e2a18ff0187156a77c034c60081300807154f7fd21b0a82001380419901e0581e0595ba301a50021e039b58478083b02054843c07026810f01c01843c070069065200d21322035c4bd03a59380d20b8a0d8d809a0118bc29860baf06c2c0c9506c1cd0c7e836784de0d120d799a068306bac51c9bdcfd721ab1efd51803448357e0662835766827f81ab304b218f33740bec0d5180bf20d4f817f20d4d98826804605fa8351e0bef8de0a8aa5b5d56185cf034de05df834d60645034ce0659034c60b034be00e300c8e0b034ae065f034a621761e65f399ce353b158df4cbee7fbab6b1a9b150765e02c090fcd2f04e064702fde2ced7261aa3e18487e69780f0cbd470bc138460bdb8fdb57e86efbf286a8dc8b4380c8e2f01e3915a0018ec5b7d6af02e2f0162f0260685537d46bc0387dc681714174b017d817470322c1743032cc173f017e4173b0323c1737032e41733032f0172f03304172b032bc1727313128e767dbe7c57a3ff3e42f84f800b673107eb02afc07eb02b1c148602aac168502ebc4f7487fc487ecb2f6b02d78054d884098619db02a4c704c4e857c6a13f1e83ef4167f340586859e370ac3103fa04c0747c99eabf31fc80eb302c937c018c43c37f5dd301d705cf48fe69df2be7c1c3b0c85c77d73f39877177f3e4d787cb88c8567bfa1ec6c7d9fb57971d9c0feda7b94
            else
              if i < 68 then
                0x5a451b0f0f7278af07bcc07100c94e0df01f64dd1545bf07bccb75407100c956dd8d5b6691afd110d22822374eab50bb3f9e172d7fb55294e9e0346c2a7f7862110a9bb5054a09f4307d08553875eb2a5f64329c0c94bd4bd12327bb01407100c9488a02288850366c8501a400c812280c95e7ed53c4e3602827879cc3804f86e1232705e63e83859abd6d0580d03b135c03b135c03b135c8b364301e5576a9e26cb47784bc370294e6591386c21eb64ec80e201944c13c22c871ee56e7b50447dbb38fd5b97bc2ee80d94a1570ffa8360f8edb86e261c8ff686c3da8d7d74cf80e2019291f998cd541aedf23640a980c8006f0780c82030f38e3d21b977f3d1c71bfa3129902bbc169f08c539bb08421d0789c0c80a980cbe7f39f7d182b50955ecf6cfbba780014fe281dde4dd1de8efe521c3bbd1de8ef44875950693d53842010875eb138191381922f80c7624e14039581604018fc0048f032018a01c0c44208c30811c4eedd5422bad9da6bb81f0d591e0321e0325f6dc2e01dac0b023ae00f0190f01920b2e0500dc6008026381bd6c5811f30032300c9e6a69856b4cd7f3bb7f0eef6f69987824501928bdeae9a2277be8468dd9b1ec75003b6401c7f85f988d076df50def82e019dc026f66f7025087d7f6b4af86f937732a83f0f832bf8240f0190f019462dc1237d22083dc008d9c9e0da5b723e57d4baab8b9c302c19520648dc00f9819034801928e3e1b8ad5a816810d26ed4ddd9d1ddbee8aecb5870a76dca5f33fd2c193e0641906064a20f40c8d0320bf003202f64a023102a38f45457a9ca3954578600780c8780c941b087f9f4b3a2120f5682dd85db0e9bb39aae94a9f4ed9c7a3bea6175ad67283f9b2edba6f60aad655691d53e83c49933e49fe540f03c019a06236203340c460f76c11fd73c745d2b48d94b1a526e9110e30ac17d954c0e800a0c189cc188c0348152a457847a445640331dddc6be7f1d3af3afc3767aff0165148881d3a2fece3a7d34514523e92aa54f86fbe7d1de02f782582f7a239113d2670e9dae6e0ed057bc2e146c8ac782e3a04701a4d68103fa094a9743ad48fcd842006c41880724188d8d81b9018806e4331c2df41c4803620c41e038031ba2241e059cbdafd01faa0c41e0781e0993b23fb7b1c3c0736bd03c07227001e3597dff5aa9568faadbd5a26bddf804901cb0f4b292039a34d04298a48460781e48788c03c072d4203c0b038a043c0f03c173b52ce2145783c0b0389081e02d2180f01cacff82119a0f81e0d8119a1981e1781e2384205890420d813b213d071d6ac8741c41b90188841303fe4188840f03ecc18920840702a758c0d4922fac04566cc8780c2034e60a4620f1b7ed344655a766243d254633c08b50e60840392084620ff4b0f01ccaf41009c150627029a63a23c2fae0e
              else
                if i < 69 then
                  0x30a9f96c5c8ec7c09dea19621c24625aaf96514e168c6f02bc08c098b4b82e7a7eb3b8a130ef06e564c2a0579c04e9d3e10a83c3f53b0d41a4e02c861c6951018d897e11a2915cd90f1a1b821c41223501887bf8b2aea1a057d2691c98a83f1ff0f0ec629c0713414a8546a78d2224625a0386aeba9cb40724dfd290b40f003d00b40702885a078a0d26b4a0716816202636322643ddf053f81333ba5e1d2be03c6f8fc69a01e4d9b4888e0031279c8e818fe15c6a982b3c6c9fcf64aff883fa1a8ffb34eed2365170b14ee07c7476f315bb12c4b6b1b9addfa7d58eedb4db6f06eb18e4132c2b6d5d8c5b39eb4555657de7eb69d6867441fe85b2d642de1106199ca11062192b8376cb4e4432c4b8390dcb79e1c6ec5873e9183a1843633b415b8bb8a2710f1ac09019fcf376ed87563000390760869096887906b62c720d9608c680b1055386c6762234a0f810f02cb6c069eb11839118390cc284e781a281c83c072763c2f881841087d630e856223a338881ea0c6221ecf815c4cd81c600edc071100edc0b3db48440edc0735ac40f502b11d63ac40edc0731d63a46cb94487a3600d3e4d566e1ffd9e8326da598a8bd98766ac497727fbeb7c9b37aa64f2795f182ef41088c1c9bdcd49739c4db48a8339c0b0325010b40d140e4a0b830420de4e6b35e37a0ba70420cab04247c174c08417020640d0e085a068507251ac81520748253883d2642b780882ef00c943a1188800d602c7106220bb40240bc00241720024a0acc0120ae40120b9301271ce7e6e739f62faf3734fe89d8cfaa9f8044176804817800482e500494181a05678090573009057e009736a9fa1a02ce80e2ac0b3a058e3f1aa991b3a240ed0430d6643c1a83723bb6d36dbc1bac6e1c3d66d5ceb788c1482f0014a43e1c1085d6312a10c611cb59cd86fceb72f2a5bc23b5bce244fb40c9561e1653eab988ee5fcabacd82ea0089561e95d671d6e738eb75bd6655fb61eef589c148103b00123c14806285302166ad850be00ac2a718880c25537353d738d5d6009aaa726d4104fb3ad83c49b511f704ddab221926025653c8938093ada7e9aa6ebc8875631c7cc07ba1fce9a8d878321804acdac4078c729e4c1b56c2c83438096832401081a141094624000cb5a6efce718c1173cc35a0e576cdda46c9223aa084a01a5c33152436afe7603001f30327ec1c1d600b899003e60656b01d5e0b7f96b09008ce93c3337f7556e965101f303214fd0286c17de028ec0d09f30292ac29a40b90b85a229d66d442a02d15a9179a800a95051134570dab48facfa63f31ff38330c0c956bf7d6800e201929140a06c82450192bda0c9e032f28fa35e6091e0640388064a758780c8f79bd039d00510ed80510eb8bd9c7c36aa176e010ebd6b245fe0f48a26825be80113f48a85e540b35e5
                else
                  0x5cc06405cc06487580c4936391dd0ec3b759f5b62a943ce0a10c07203da06403da0641a8358f5bff54e09feed90e76002e553cb6a9c21eb2b5880d26427e00c80ae4071f0de381d73c0edd92eb50de1a8e3eb321e0b36fb8ef62800ad8895a1558f81f4806031c16093b8bde4cddfbb7d1ffbd7ea04531355416a6e28b8b1ab1d03bcc4a246b006d0cf04bb19301f118f107e01b42ec71001fee2457c5790e0eb90f1512003f3c958a1bb9b41a38d90d27abc03723d8e48e0fd83fd17c137ca7094b00cd616776c21353831258781f101f1c1a4f52a1c40078b8112003219cdd21bbb6d07090a424fc7de14e0890018cc76dd11b0318edb90e401ed02244444409fa02248c6c608fc02c0f6e0eaaf4840d8dcff7422462078e0b99351a8203add4078e038140a01e380e201e380e04298f9bb2d81dd6a5f442ca8349b0c4210e208bb8e7bfb7c6243eb9c3df54040eb9d7b8b3ddec14d7628cebac126d41dabaa7582ada9495c2310d4b24e7f8c9b4505028baeb2290210a63e1a2ac699ed9c8f85748f10eb1ad2c4d1000ac89c594a37ff71390f5404ec4ea389b1ffd8ffaff0d862685eea0f0d06e0d0360d09605e723c36ead61ab7cdc3cd9f08983687b96b6550634099cbcaa41a01c0f37b290344398b2cf7ed468b7695bbf36dbcdc76ae8babcdbb3cf07fe8a8f878f79580d95848b2aaf0d0260520f081a11c456dbb56f6695dbb6edbd99d76ddb76da595c1db743481a02cb2811a02c6ed21434319e48060fe17e8bf6dd3795ca1a0bcf225f78bdc542907c2ac347f803da04443e67d286e0e9525551e683ffb79b541af9bdd8b6d6ba8c24000f681123cf7df1f70544e7de09003da04492b60fcfa0446a6f7ba837bc11152e811e1a03c081d212e22bc0f83a0d83a39888e8a62234098af01d20de2234038884681b3cae8787427111a01c6d6d50d01e2f76a146c10a2340981d8f0a3671313a17018bc507f98f663ebeadafc5e7407183f1b75b14b19dc2462e44c421d5f0100e462eb221daa1d8959fdbb57f79815081e6ad1611fa6ff83871807080b3b007080b3705e443f1c07ea059583a0542038e6f80701fa8161e01fa8161607660542039b34537e0542038e6f447ce31205424d988c5e98e63645e30ab31019b02c4b8b80c4310041c0a8f40c15d71fcc4066c130066c233870ef83d0bf870ed671b639babc066c0733bb5019b01c0ee00066c0f0066c170db9cc2663e6c2631510066c073161019b01cd5871b28d95a27cec7ce05199109c51d056800f262837400787315066600ef662177c67819126581bae03b581bf203b39899293a0efbb158302ceafeed021d050169c07137cf5c02d382602d38260f66aeaeae558d8c675ceaa4a5751ef371ab9c900db001accc6da08994dc098556cb41788ed009662b8aa113293833869781
          else
            if i < 73 then
              if i < 71 then
                0x7b4d4e834360e020071d2dc28100b012bba004103c102589653e53e5b96d5521d7dbedebce5f76cdd160801cf540807c0809caeee601dcefb3b21ec100387ef807d0a029101cd6e55cc117a50ac029109c02910dc0807ca185147f5a390200713d1fd7014880e2cc26e0a0522038c330405e12e0fae361029101ccec1d65236758f8eb6fb63ceec6adc0adc0733b401a40a904a41695ec02693e64c3006ef203738c7311e3bc07ac0b899e75cc13d4065c9ff2f09801fc18d704c8599db3f0f02f60f01ec03201ec032f0f3af0afa67f2bfff797fbe3312134159b35c0ee007b00c85e183718730f0b19cc07e00657d4a06fb5d4e9a03939c0fc00c9340b18733a98e64d05c4d02c4d04cdf7d67f2dc674d01c80fc6d076d2424037bcc7b5bf27adf9b786836e30a8e01e30fc725f4e06f7cec3f3a9cd4c4fa76db5bd7ea761a0c9bf01f80191283e517bd7a378781c2b0c4a11897d85f51f3ae756094170940b094173f3c28bbe6dea3f75f2501ca1e0c03d80641b00e3d86250dc01ec032ad8a18ba8febff4f3e5bdd085b0c03d80644a098fd7e957d0f2503c2501c71adbe3de1e5e52f72505cf44f7aff90a62758a827ac0cb27f5991870a337d6abe2fb82284f06ef17c1c03ac199152957b4e03ac1d803ac1d8171cb6a34f14d871162da7fec2865587c5ffef3b994653a1bacab49f5990d5468079ec11aa0596b2eebe2fe87ef611aa09879ed65ec6d1aa6ad9816151994705fe2a04718161aba847181614dd4da56249944000f5b0000b17027fc1482b601482e3c149f3922f0a3f8e37cfda11f0304fc81922f551f3d8dfef8db80b9c0c80b9c0c80b9c0ca8bf2736ebf61b926619fe01ca4fe761e44740a7702a101482b681482e54149c648d4d84636926bd786ce755d7f3218dca89e4c0385e181640131201c130c0b20058e7199c765cc0b2005886251b38e9473719a4bc9bc5c4a82817005607081e070f3ac41ff7b171bc683c7c4b0001cccf31566118c40198c4dd4eec6cae8f09d8a76c5c602f7cf7cf05c7b61d2e0365869fa25682d41d3203579e6239b48badc7e2f53b2e85d4675800066b194066720ca51c97df6d60d49fd7bd94a5d49d56a1e87d413b62e243773caf8957ad6ad70d1ecab9a751aaffb96efaa375ff780fa2f8d879b3c02a80580e303ca40d118437743546f1c7a574b030cce66f9ea0f04fd81904ac0bdd86602f0bcf6a80f8ecad842af128910eb391ceb36780f04007b4bf82f958f5bbd1469005ce0644c130088884a7274250290ac51d5901ac012b37ce7bb6aa1e0bb68a9c9f3ac18fb8140f803a2ae073ab83d64517c6f7cfa57fd5f9f3c31d8a16db876e6f1bf93867075f22eb002be0173019017301924f5efeea0e8c250ec751f5b5f5aee078dc12f73c6cefa110aaaeb4b3727346a41b1b5546ceb20
              else
                if i < 72 then
                  0x2c07f0067c5b01708067b0002f343fdfa79d27aaa1ffe7c92d2b8c22c01b1c689f64f947fa38e57c033e0581556fd019f01ccf79a0a42c8a42c8067c072c77ec2c780cf82600cf82e0be106152e1bb9cc067c0f0067c070f3b8ea3e131213ccd5813e6d38e018d15c018d23c018d2fc18a221c019f20c018d03c6f7db696ef07608259b3be84e25745c270e018d01c85ab7018d03c018d01ca2e46f0897f72a2c402b13037166031a0383d80c682600c6826487f7545b5bfbb661d541db48d9c54485f8034a813bc532c07e816407e61647b2b54fa40be794a1628c7c80e061bc1bac07e816407e6164a03f40b203f30b25124e82a742c82b0c2c95635903a43f141c83f101c967eb2157c164a07a4c8e21749901a4c2dd006431fe1056240f2c1b0919c2042b0b718110c720395823b4073b6c4e8069f121d5808405485bbc0e90f3bd3cb4b4069c97c27e1b82d23f4220701e2236a40590abb0420ab6042500d21a802a6203c734069c01f0cd02fd0260e01d18ce1817c812fb0900f0900f0ebcb396717fd01e7c75b008dd8146e120362c7b8ecc1744417e812b30326812af05a2407730327412a715e02ba02c08c701269815d00900d20b3c0780b3c039e09fce46ca401202e12076427e8e08a9790f005740381082e1088559024361b0242e01548242640f024160f0240e017902406017901ffe4205f901fe6029c9502640078a8071121454238d3522d350157a2890a3603e1c3af54790536c8b01fe087023c0c3112a03c240cc2430c441fe027023c0c7112a01cfaea654039aa90542194b068e03c7c69a09704f21fae3d6dea30ef71f71ea872540581e0a8a8170870b6051500e79412a03c5040a8072969012a03c821ff0a364c4e853cc5f1c48038a9f8f389000fc2402c44b3854e12c909c712016167d19200e16754389007346848038f1f42401c78ff9c49890331112e606c08c710c46067b43f11002b702202a40e95015b816400015b80e6a75005063dc0f016780b00adc0733b52366c643189f06c28165e06c601656034f8164e1200e4ec182625c0e358602c93bc018c46c31201e2259cfa480588b8d2401c257e0a70388618900f0211069f02a9c485120166ac69200e167f2890170901b0902313ce0a884b3a79de7391c1451905350a3090070b3e0e0900b112ce14500c607e182d3b2848098480984809995e881784215395e700f081622af0f86e03c2039edd1b2626ce4917b1106e539c088577c441b94db02215ff1146e2d4a0387da362541021846f9af18fc6c18df59f6fff441bbfc8de882ac101b888d369b89471cbee08e76bc46ce420071c69c2007034310011cee788abce420372c7be93e6fb2dea776e82c10563a2c100f810078101197d26fb9ddb53ea74b4b648401625921410098081e00801c00f056e684c2023
                else
                  0xf44d19f50625509e661d84e73c3bd7d73bc6fce15990a2178a0e23aee0a1e1ca7d7bb0fdfd31dd009ee498e12d3012ed55a38c4aafa3c864bb5700e0a99a921d9a7afae77034424995d9bbc03403241a385ab00d3880d2225d931f39f8ac12139f878269080aa4987005d219487810448104c81fa3de2c369040ec00ea4079023003e904102010a446912a5004e9150f58442f0441b044573ca0078d6b5fcecee0ddb667e3bab8c17a9f96e5b2434368beb507031110c4b59d663fc875edf5da82bf01f536d70882e0881e0882608826136e26d5b01103c1103c14a587b372e50440715b75f40ad2222c42d48e53a01a4441b0440886240a727793830c0a91107c1105c1106c1107c1107cc9a8dfa843a8d5b0d0d34e22098220b82211926fa28ec5edf5a068881e0880e2d7fac15f472e5d400638148169018e0dc018e10c018e16c300c709600c701e00c701e4cecab6180c7026469ac6ea031c09865aef9f606a4c0f4989808e2012f2e17ff29ba8bf4727b634a6e3000d2961a9803206f43247be4ef9f4395840a9b38396cffc1c0482624088c141b039c571c203c802403c80a403d8f6fd06afab35441ee27b000c604e112750d5860b0c024220b8e08f308c704e02910171844bf2c141f0001255c03f5d67317055f85a480491dab725a2d15361fb0bc385e6a8e421f0bc86895ddfa9654d6c625d633400d2e8a5bc1f435f4280216073bfb8d159ff18c5282978ce63ae83f7c275bdee6260003d1674c07a0139ea84c02011130093242e46adc1f2203d1eb01470152e318c4b89779c603a4129805a6c0df74b7d3fcd077a9bb4d2efe6cec1c0ddbbf8e037c785e803afd9af2d17cc0322f7fbde326e1eed43c1b3a09a19ae3f8fce46a70371c625cee5f187b7def1b82153fa43816f801255aaebdcd4287d006a60c129dfc4bf454cc12454c493e5566babf6ae09726858400700e76433097870682e00de9a6039ae0380c5600de80d5e19186b034131187f01c5f01c771119cb01dc701c065f0c1a1f81a2b81a4781a3581a538e8b7d46021fe3e77445a4041185b00b39770b1c711806330caa05a01b88c23805a0af80ed7805a0030d867198c6fec7aa03706a088c8f80ed7860d03cb252d0d02c2c05c70680e7970d01c2d0d01cf2eeb230ce038c606816160de0434070b434072a6e0d01c6db18342f043c30e335cca76380fa9a068160e9834072de30d01c26dcb9618681e06826068162ae2eb434071fb3d9821a1d814462fc3c37f7af4b85b790cb067006f4bf0c1a0396a1a0b81a0d81a0f81a0b8f9f94dd16aba50d01c2d0d01c51dc1a0781361d834072ade0e138608680e07a786d2b69cc1a198ea888a30837b422a798911b216c44170806d7027c806d3056dbf8f648f0b4506904570690457071045981631bd021166038c6f4f682
            else
              if i < 74 then
                0x49023417701c8a1febb8163d71505601ab8adaf0ddc048069c5dc07053e2ee0598c5d621c4296d446b1c6315f770f88d358cfc397521c544fed62ba57da72ad56ab71b5e24476c07a304f301f123423b203c7884ebce9d95caf403203099023b803ad823b403ab89023ba03a59a5cf487407b172ad56ab71b5ec513f8b3b15d2be307e800908eb00db62626f381e8c06c300006bf03edc0483e6804a1203f7c04b13243a03c4887fa6603ff80cee6bc1f8e91973d6bc0e0941c04e14fc04e171c07ff0190cd048b6692c7d5f813844334eddc5d8e9a4b96f4aaa5ae0e8156ab55e80936b562904259e825dab1e27427c7f1fc7d79c12422351e0c681d2bd4269da848488d04ae5bf80c60f90d76030263752dc8701ab1c666c431349a577e8d2438136920c96e01c263191bb0e4e08c841314c8130ac8358431109a44856fa756ae7b92031b0480f4e084d0257601c98256e00d001168444b108233d4eb9afa826a0162102e307d4dd413500720df81e36eb04a766845330465c172c0b1eddb3a1c9f5089501c05e36eb02817c62577ad4cc0dcc7ccf3bd508e230c03fa01c5c06eef1cef94ee9dc8730005979cce99d202c699f54162434bd51c26205e3018b1120d472c380b918e303a0c4ee36fa5b8fe99e20090812dd6f0884e08826088961e1061e21601e02e1e0f61e20e03ac740fb9d6c782f8116e318787b803c483800b0c5381db807699f9c3428bf3653fb0c26083b0206223b82adbfe3dc0f6fd1ecd5c1b45f2da122d2c9d8db3efc3bf510f18e002e1c19a502e0c98f5f7fa5b8f09700788af00442b0441b0443b0444b1d934bff26c4fa83096bb81fc8489c83f9099368f6ad82d28a139caf95ec1a9dc368be53fc0c441b044330c3d023fc0ae701b618cd88a92b657fe1518f6e72e422a220b8220d822098220b8220b8e35aefd71a8c440718b9c00902be220380d90c3da13d601d8c13d501d7c15e0032f08c10162e23bd3b8db9315f3e76e3782458b422056d8e471bde9ff5fd3fc1a305a73800eb40480006bb01dfe3237c3c60eb7f4dc68d180eb404800067b313f4be97d9a0c00066309bb84f900a331cbb35c0ef0abbc73869bc481d68090000c3e0000c366770104b60182c0c07b4ce025d39afe0309f29a60019e36f8da02401bb01f4004b5ad402220087b80901d68090030e025b30626a4691ad4420018ce444071f0c0e09860703c304263182627ce0071806300b0c8e31288674798a14c25de0349993d5868685768c4897380900a00cc66a92828032988276602504c0062dc2b962041e45290549d15b9dc00a00c06200a71bb601a80d00d1068d96bc0b0c33813e8e13fb4796c1ed004a63f13ccb99573efe33d8ccbfaa58c53e807107d4fc9c86e001a99052018e0528f03da0097d735f5093af31e9663cb6c61f57f7
              else
                if i < 75 then
                  0x420069c0501d5c0501d4c40ff4becdc8697c1bada0769d6230220001c3c0001c2ced7767d53518b30729aff37575bc8b7035c00d9e62e2a20785650075b1c8b638813947fdaa80b5a8170e035c00d1e7478001ef60001eee75748a0e46698448673c0b5f0f00f0321768d3c03bec3c03c0c728c3588e85d3acaeb1019d02c02ae2c045fd019d3dc94f8d4724376bfb1a01f9ba019d07c07ad2bfdebf9f9c29ee2442bf22440586d3800d1827a6cf885ee9db5f751d0c406747312eb58ba3cfe77ceeedd45c41abf6bfbd2dcb6d4f1fcf6ef077807181480718248224430854d75880ce9d67a35ddd6708c30d208b513c059632cf00ce9867b971c6abafb81798110461871045a8460009e02cb12e78e78a7707305961ecf39aae1c099c3e355f57eb5350ad10120ba5022731af54d0bf8000b232e7e0002c5c15a17937b38160e000160603ac36558076803c587803c381205719ae531eb8b869e00ece6a1ceb20be78b1210e01c8a670a905d025e00c5e7c7d574dd025e00c367ce8704bc0183c0db50bca14071e0953c03b479c03b465c16bf0187c0963c0975c4b0184c14da01b1c02c701b0c3101c9cd0d816048a6686c2300bcc0892827a9ce28cd786123d9a1b09c48d0b93739fa4dc0d8963918810f214e102cfef9d5e180e21faa96ce6d64d555723607836078e512b46c1b06c0b06c1b034577c07472ebff36348636099656ee3f5b1a815b83457e15bac364d836258366f8460451ed984f0fffa77a471e9afc9f0eb438c406471eb91bac17480446c0459a62031b9added4fff9af2b1eedf727f57fa90d5efdfcb67eb0e9babe02c72dc317bcd0d9560179811587f88d4ecee0f3b01ae5e55f7b50d0cb502203c66fc000bce551f4e013f84c8285bfe9f36fe902f1628481fd967ed45fbd7302fef8f0d87e3f42eb06a42af8dd6518684206c1306c0b06c0f037354636039d9c2360b9abfd47581b0bc73fda72a367faed6d7bdd55c8d81639d1c55f8d81e0d80e06e685fac361936361f8360b836259da134d61b9d6aeec1fe5b8f87ce6dfda8c2360f81fd85870fd3c3ac4c4a8337458956b1016d620e398602ba04c00fc5eae80ae807003d2202c0fce03198601a5c05481d2e7217350750f58075c1b1665ba04a71f00eb87e02d388381a901d709c31a17001d70a29cf8382a9f3b5889876479c9c179013861c470eef3be3d873b03f9d1103f9c163768686d3ade83fb6b7dec9b8d0006e7283bc9bf4e1c2b7c2641d487d3ab0791c214b87a1ceded2e234d9dd342db3af3d1caefd2e254eed80225c4c8225c4ca341de01ca935c0df26fadc56e7ade2bf9da3113a4c48ad22d4a91035e447783c000440ef00eb811785b9c0cbcbee034b806902a57ddcc439b1f57ed62013b880d2054b942f0159ddf2ff0f0b45a10ebbf6ea11dc1705fe
                else
                  0xc039c07b99ad9f6e4fda14833ec09df01236e2b36eb3d1c561e33a340d7c078f9a0e9803c5c74692bb40e839bb505376b47401fc03b2c44adb58bc3ceea0dbbb411582df0093281d1668000e830fba5b9f01cc56e35890192012019201275bc6758c484ee0093aceb22dc81006f120fe00375805c80246958492503000e11864070dc338ceb39b218c647189f0a81a878d1427b0f39c8eb18972f9f6b096ff2aa0840b868cd358c48383618c6b532189f03f83a63918f26ec4443785281b30343d00eb2278c0e473ade02e4012f31e49ef6bc60c0de7279c602e40120d9980e0384f337059ca20581ce778dcfdb1bc05c80240b82024076c8d8076c95869994e000078f028130ce212e5a73efffa6e67e66e613c04b9055ac7029460280e6638954f095bb3c0a2387c4387c95838032d8e050189c050196c73a120c0a03758e341238031b81a860705c318288860d0d4313e718ce320e09052bc70830602bee3894ff3c6883e16c3e57c1c7ac73926096e01e0bdd15c84b89cce4b9718949f3c0a1d8e4805bf01205bf012048089a36c088035cddf56c72a7911013ecab353f82c39ce8706ece1121d0c384024394f3d0397c80d222e30dce44405843ec61a2479ca40224020418c49a98c624c60939a4f92090f4ee3f891985cb924c9ca880dc6a7cef97c1243de0badac5151901a40a9f279d6307650961203f2dbcfac63905cb3378b78363391d6f39d60b07b17583103f701f4cc7ce016e209cb622dca198ec52310c5202c18dd788380fdc076b00fdc0767231b45d71096c600c4e941dc4bb8214a37960b1ac1e4b79c074840592bc3c1691964b401b4480cb1fe077193645897025248003922687f0b7b4002f80ef583c482d3ab0acb2ce09e584e0cf22b63002e0585b515b1202de70000c060c96e0381e925ce8d08e93b608e9bae43a1d64874078c001b832cd9e01960ac01962dc1933cf206c07ae5f9e034728018e3b2b67901d94b3ceca19e95c7b4901e80f5a23c0007d889e0b7a0c032c1396844800832402e998e40784c67223def0502aa4970174c93006580f22def2400cb00e124f806580f112113c148d4e032c058032c05901f03b151908a42690aa4ca229020256f380364cdf380698f3ad6712321980dc40b4f836030986d08e200f5e075282d1647934ff39ecfc238603a38070a059d9c9df86fc13e6a14674c072300e140709deeb2b83d18064c9f0c1d70358033a77836032586b075202c264e817c973a2b7588c08bde8eee9d3d6700c98279e03710279608dab460d80d1e1b110fa02afc9d80000f69c053d0179811557d9ebd8ba33b174bb5d2e670d4d7ad80700e30197d729f4c1c2c04411220c500fefbb0114369f4ec6c03e6044b3b5c9b83546e2302261b936e1bfd73f635d587bee4d8682eafcdc059a078e4f9f9d637
        else
          if i < 81 then
            if i < 78 then
              if i < 77 then
                0x62c40bacdb3413c40d9880d262433d4ef3417b2bb8b4b980900b780d4a0c44b9695f012015b01a9418890c9953c11f603c0879541880123ce0bba47c0bfe46c158201c424010b1c8020601ff1fe3903fe3dc402eb0620dba0620dbc0624d58d88001901526c4000cb148084880b18903a40bac1880018852002b2c000e41bda0c4171200d5a0c41b3c0c5886d883105e503105e583121214260909280d5a0c41b760c41b840c41b300c58d8da06a515793de758120004bc9e7580693067c011077780906fc01162034d833e40480bac2309027ce09201b5e02588ad490e5890ebb1bcd03de1665b1004dc4807074009a40580e04d202c10be01efcf026900e407cc1ee40620071809de030d9640713e779c4f9c4f89738635173235880b5c0460620798139e109d01cac03cc0bcf638c40124924e92006f7067bc2310318e3111101e75bde712884e2e7180c63180240694f39d1881538b812314004a609f138849c498f39209738c21204e200e58492492124204a6200cd811c80384847200e6211a8f3a3144d4124849242127405a0d9e4f7bce09682e16816168267bce73bc5a039a405a41a9d1248490849d03d30ed0492d02cd129111e2d0ac0a3901024841680e13a2d01c2425a0985a0585a078101ad78b40b0984c6c6c609c5209c512000698044250217720dc18006b960f25bce2432601b5b000af02b24ab032e01b4f070231c352a0959890e0ac822c18d501d4c085d624da09da0120192012f72bbcf9d609d901215f20621c08c70d4781d9624380fb804867841c82175b462417c00a0b01dc70064804827600484a8807bf120f3ea7d317e0a462fb53c486f880f760b470f623ade0aeb60f088901e02ec0684c07406aec1bca05cf8082580825960f13001e11c201bfc169003c5c18870420d580e90e0f82c740f44403970400fec176b000bb0176300bb0175f1c9382eae00030ed6b007c4e8d881f780901f780904a166920021eb00c900907e902dce00e702dc668c483836181f9c370c17420441b9805359a019201201ce05accd18064804812480a4f01aac0a4b036700a47348147701c0e9dc0723dab1890f3bd0001e758c48491e691c067189b066980f5e79c1e7ceb1846801492394c2f36030f9c337a6680b48b38972331a07801809c78113c326c0f027311e3a0090f02730e6380ecc83007dc06ff0371006fb1c60708c306dc80dce02ca88e180006db007dc06d7121cd6a4e9a99caa9a342b89b68333c4b120c0d561d80d9c033b8603c20286cd5920021eb01d10144e683cef400079d6d00e7024ce680fb804816480a07342f4805138317c03ff9a18bc0282c15c00462e007f334eb180fb80480738121b3500680d0503600a81b41350f3ac0007e58892dc3cef3807380fa734604b403e6c12980828ee1e320c570140e69
              else
                0x4a0579c0f23def224039c06718907182e025cc0af282e439d0e7224079c81f580906ec061240c5000f167807600a432563c2805198280517885327071101e07b60281c72804fa0c4926b44f52500056cc93066f49700c08492631830e42e42910833e0ed91e758203b1c0680a018ec07002390758135487013545301ff4ff0104b01077104f3010f7022e1430a13f028060f00205b0202702073020cf070131d0eeeeeb014f80921203c8f980e728e74580a7c0483d61c1bfa184eb39029f012029f0120512c7392744f5455721307aa239cc3ad048401641800330118b0020270207b098b2458108b022d688b0014644391d1680b800770627d130006f0295300200f12d0100d89644487210038833e8264100388172e5020071200200f030e0803c0801c35890840660402e0406e0408e04933b3b7390d9ceb04c1724a042e092e4a60804c0810c2db3ac35401e564b59ccb7116f2e721003848400e4397210f23ac6c80d2054a8169322748a53654a95e85eb291026b966727fcbc26002f02c2cc09ee139e3dd0ec23143b187ab7858d30580d2603db98645f363cec2a680e4e70706cf54d02c61ccea639934171340b1341328bd67f2dc6a680e46e3683b6847314cb5741f1c04c0d0a3a55fe371a5cda2f9ac3f39d9ad171526d5d9db0d064df81cc3053653b01fe5371093b0c4a0f9a390f3d8781c370c4a17989f4efcce5db47fb4d3c5b0c33033fc3f82b09708940739424a0b84a0584a0b9f9e145df9affee9de4a03943c1857ac970742d4c2d8c34947b29df4efdaf33d1c879ecd062d7e05d1679f5a1cbe41654930c4b855dd9ef3bbdbe33c2fa2d0c941303434abcf7beefd44fdb3b0dd76b937cbca5ee4a0b9e8b7af98785313ac51b2a0cfc5421515ad71bd74d7c23aeb01bb7c2be05f6bac052e0f9e029706cf007f9af83deeebe712887692c90a7f7589b5ae84f8283b00283702c14198183c0504e056c005d608421e4758a8276d44b8de9a9aa38c7c00e71bede76863ac4f057f3998ac07d59c4f91516aa01c1d0f79df6ffad809a99806ec07166601bb01c5592c249abaaa7badac40eec6f0c07763386c4caa18c018d83072701e441a1cb3716d22009b01f7a892262cf00f007881301b3fae76c3f5137e361ed1e70eb53e2b51f52d80c928901accc231bc279a27c0324a253a141b6cf832edb3bafa38dfcb717d4d824c1a0981a0b88c0785817866d364dc60e05866d30680e1ab8cc4eb152364c85cb8464244078c489fd84e1903ce379c1e700ac51a607fd95627bce313a5a08c24338c5b0c0dc23d809dc558480d2e09e30323703cb593d6f19c4c122f5c2196705c304904f2019589b589f38c054b867e4472c063904cb459d6340582c60858361c249c10672e52d6088c02c4b592d64313ac518b58ce0b3ac603fe69c0ccb
            else
              if i < 79 then
                0x56e696d3df0bae57d030d60314e031be7ceb7f398dac53b09d68e860c61336862784e1c7312486b3da70a4adbfd97e2f8e21f3d5e94daa485d6291f9d55c6968390c9b530303e3ada7cd79af66f4ee60604c837c0793ea0c0780c03979eaded3c2031521d831501b80c0780c03841fb19ebc3e0603c16c2648300e07818130180b0180f31b302fbe030602c4ee5420c039ea0c0381e0606c0603c0606c0606cced0b983b0f48c180f0180f2b39a5b0bac67abcbb72e60180735392c14bb1c0c0980c1780778558e25c639818ce2414171c2dc078d7100e0803bc12c74393813204c17202184eeff48f24058272c0c8a41b43027dc1b3f04ffc632ca60d99813262ce0aeb082f3804bd9db0b13313ceb086383e5856100e0b11202ca60d698a60d6782d9403bf900e872119ae01d9c10eb35c10ef34c0b1267205c402405c402405c402405c40240e5580ea5865727c3d4fc319034ce19034c6038661848832c09723d8097021809ce8b9611ca072475bcc40d158fc0d13810c2078cc40d038fc0d0182d061c4a60bfd886705dea96f3902e301202e301202e30126205f0c6205efc72fc0bdb8fc0bd98083580fa0bd3805d00bd18142f80fa0bcb8142b80fa0bc5827ba056f88900e40a800480a800486ac8408621807db2ce4d067582108789d628824f3ce026400d2e6917219f41445429860bf605becf0b02de6065102dde27bceb221b100571807463d8672237a16419680b5f960cba05adcf065082d5e3ad6f2223d8054380fd205f78460b47895201c05c60248e401940599c18fb0296c77ac2c0b2982c0b2781190139e01940590c0f800650163300650162f1144047ce0ec7042149704201eb0122a03c75811d62a01c47214803ff04f3c05f504f2c05fc04f1c05fb04f0c068b04efc068404eec068c04edc2a04c002a904eacb41500e22393604e3c2a03c72055209c1888540388e4308989d0bea81c0e39cef181f8c572c11f609810018032103e1920c84098676e1f18987191c886321bc8006320218284d9172053e0241f3209379e7130001e72205fc092180f1e03318e880f044780c8e042e31203d6024231e0a403d602405fc090181b1607ff84983c4835f81fce024004e6009220ae118e24126241d064202c338c4c7bde0b81c81f580901f5809393793de0f13e425109f05092623c0e46c03d602403d602403d60240e3038c002996b1809080ec80b0ae70ee40247a84300e72054002405400242d162242f0424414bea404016424244207820b72c000d80dd85596308c0ad60a7882638467806af12003ce318cef0bc98167927ed778c0f180331879f63f8460006530460c064f01e30064b123c01ef05c6b1210030b995feefc0ce168452cf03f43e678c270805a18006f82908ef8006b80fd0eb9e244640208c4818c8627ce40a80
              else
                if i < 80 then
                  0xbf1c75487e02cd66c7030be09f3826137df62c0bfb17ddd0bffac252d49c742905bebe001dd0ac8015b007c0606c060cc01dd04c03d11dcf2034cb66301dd18c491a501dd14c00602c480602c8cae054800ee85603026030160301e5e7df753da78300e2d740604c0602c0603c20fd8e2b41807203ce17f71bc94f98f3fca7e5b09e53f29f96c5b0610c42427efca7f11cf29f806f8845554931b431ec0780c05811dc0392d8300e21735f3ac0748280d0e000960281f860281fd638183b01893018061b05a60069706a4806b317df0002a6c25a6aa989050189c0501bcc768e63cfda7f98307678d56f1f97be5bfdf757ac401fb001f70400f3701413631c0588f38058805539e1d0d36ced6cbbdbecbbb46f26d02cc7c5cf80edb0069013071c17c7918b60abd80003db87c075b935c069012df1d8c4e3807c181a131d0dd0b7730dc6ab92c008b09645e9aaae16a415c18e223c0ae0003a380003a1999c22740e3f0700f3b1c6103ac0001c9c3e0389c5f0388c01a40493c70000e2603bf5583bf092c16804f0c0a59800037787c05f780348090d8e0001b7cd5f1c16801b0c2de283b83f04cd4c0a3380003518113a05d18034807e78e2418330163a79f9bbe2705fcf104f24cc002c401c2cf030160a6000e2e0016200eb67815571c0c59809f4059f829b8059d935d3bb4fb4f66fe9f342e7a5763a9009f4057f93b4b0d7706ad14e001dac059703c2c018a472cc4faedcfe70c56c0497e8f12cc4830660ae5015160be880d36727dd64b6e575ae4b9080607c03d115c15aee2b371df50601c5ae3514fd80c0b80c0580c0b979feaadeb387769e0c038b5e005b0406833c0c0d82b1803f79ebc9e11684f833404fa01f5c15d901f4c060ac0606c060bc060fc324e07c6dd5f71cd1efe76005c5ba5d2c9b4f3d7845a09e260965a7a03046030864d75f7d87f56f95f2bcaf27e6ce7fb1e2be933d7c27d2d3c180b0180b16be7610e0620c0062cb4f0d04f202c8c059702c7c0a00b99d1e00b5809e4058580b2e0583809387a879070027e58c01c3f02bb0c01270e72d80236046c015760120c11807a281855dfb3a1aa5f1ea0c0b807a22d8953b8f50601ccae4b0605c0603c149d30c0604cbcff502c42cc0eed3c193f0180b0013716b8d4122e438180b2f3f70300e0765a7af70303e03026030360303e07779feaadcb715f0ec4befa7af0603c0606c81cb56bc0eb1fc16a0030364e80791c01dac703076727dd64e6ad7f5ff2ed6b87be085ed47007471c80c0980c0980c0b81ef86579cfa0300e2d7a585a783aba2fb7d3d78304e030660307e030a672e2be36fd87eeb0d5c1b20fcb62d2a035f953e596c9dfd4fab69c9f50602c04ff02d7a238100c0580c0592de5708d8019bc00602c19cb60c0780c03979fd5f69e86a00348031d8ef4b6da6
                else
                  0xf12fdd5cabc00c300b3f3be8700ce03e462e37fbfd465131cc0c190a3284c9aa0502cbc5e29ec6f93700338099c35afc8180a04d61009d621d189f807069d8070603eb8e0601ddc78ffae6128e04b3c4a94b7b7421f2031f935f2d8b7dde9de44fbd62aeeffcdaeaf84a3c12770135c12730009f0eba1bf801267d75cf731b8afedeee363dbf5f405862d8002b8cafc0f5887067a4077b3c618801e6058393d6dba10b460c0897e323cd1323c03c401b8c3401d6c7184f50af3b7c707b103f0c6ef0bf1c5b15950299c40fe53e078c17865e319ae008b92de6be933c67eef14f7491b994feec76be074c03929ff5e338add3f6be074c038c6feeaaa6701d335e0a7500df6386dfeba3f93f1e8c070607798e0fcf072730114a1791e6d4c25e91f362fd50c93a261395b086b884d42e0f0001cee45c5a383c09ae072d9e3fafa03c610c21c6305e1bdff66bfc7eeb8b35c23a0066f3c6400e5dde29ee923577e47c3f3a1b4000bdb33391bfecdab847400c6620fa3f52be9ff9dd627d205d39e9f0e93dfe7c3eee45f95038302dfc13a402dec13ad02ddc718915dd76c060cc30b5082e7908f20ec31cdc3e11e40d86c6fbd9a9ab8fe4b5d4d4da060dc065fc169301c7caec742c1c82c1c8669c20a6b817d4c212d8462815a6000ae7570013c8cffddbf663778adeb91ca790f10f8707231d0e47014303d880d264b7e58ce25f8e3e6fe0cc0803358cdefb7d040196c040195cdf7df6d43ceb58bd62d9a743c172356c0b867ad3dfd4c1480f240bc180f861bbe878d67bafe3f4312f0f8b774c483046267bad339b35d3989061fcf8f81e200e5578803793f7e99e83f105b9a07880797dace195d54b3cc9ef1e7cbaaf570240f104b0180b33b00603c9af39c018130180b0180f2f3efba9ed3c180716b8403690390583900ec84905839030460302e0303e030460304e4c7fcbf96e57133337eb3ea7bedf4f5e0c0980c0b80c158d1fc727cae4f27857dca0fea0c0780c039edab7b4f872e5d43c6811803468381291812bb896c5812cf80346d3896d39a01a335c0934c01a338c0937c094dc01a359c01a352c0951c0956cd3a8bd196605f395e1a00e16cac5e8833012182f012184f01219030d0070996cd017094a5a12259a3407c27d5f0fa90727535090fcd54cd0072a6680395324d00b25613404c7251f2d6dd1a01e2681fd0a668d01f24bfbdebdfdf3c068cb712cb73e66803925e680389dd26680391a6803996f9a00e2a78483e00d189e00d18660485e0488600fc11fa340dc3406c340ec0a156b84896681bf36a952c37341387468139dadbeafdcd33f4cfed3d4f58bac6446c0288c83d2ca880d22f28059ec6fdbe75b87066074cb2b8c8de2990c537806976079b74def07b82b663818270185704f686b12fb56624149b1c1acfe95240b2d46
          else
            if i < 84 then
              if i < 82 then
                0xd9c0ee1cfa7ea7aae942a555f3ac0b52b3864495f0341648392ccd56627de7efbc1362fea130378c4ccd261d878100b3b1f404806b004a1543830768fea33472f9a624c4f27cc4b8172c049164fae4c3b6ae19bc5e2990094cfcdf7c87693720a051b97d0d8f66143bbefa8cd6831157ead0eef584a089f00af49b00af5170048430481f0487b0168517334672c330673883337d4424807c31c3ea3b9d832be351fd7472d72f18fc90af0d85ad03b00af44705ab04700af4c701684e300487b347b02c9d4e43987b61c464cb583f93d8e52024e28fb6baa4d1d934c5815e8f602d091e4a9817e39224118240982413824218adfab6e77e399a4c3bdce0db9247b56f7db0901e09046607f6ce9dc381fc172c0483b0d1201c198900e1ac48071b38cfe00e5ac078c8901602d4814161914e9028ac3224030d8f5f73e4cbb5502e80120aa8012adad007bcad8ad2d7ec7e7f1bd340e99c70b5ebf8c67a007fb03dc2abdf603c5e5c06e32fdedb2b4a65e94639407db0cd90c98cccff5e13457b5f3b6f99fbff81e36e33e4ce8e6793c57d561c57b58af6b2d8763a2b541f81ed432915c90ee75fe760e62a818bd9d2c212d0c521b983dd5f09266fa5f200da095e0152609d90151e19a1ae7ec303a9029ec7aef5f7b4b7231d20e40752052f8f5ccc57a181d48149601d48148e6f4c1da5bc246f914c840993399fe7f9fa627cfdf12c5fd60c627b63c88843873901c1012058350ccec87f5f50ec160d2b0160d273376b9570be324cce4c0bd50593160432c01208c1204c1208c1209c042fcd9880860216e002136000f206600903e09066298097e7e4b4af041cc010fdcfff7c4e61f2a8240f824078240f8241188993b3f6a3c941203c724da8900e0dbdd55674480f048070d3c4e1e1206cd4ee0d4eef02016056a0205687848c7356f5debdabf9321f9ebd0c2a78049c17ae97d2436e76aaec5c383b186d9ecbde76ced9c8643fd7faed9db3fd6b1ee65bdf7beb8f5b84f5f6cee7521c02236009056090360905e0906609066020d60221e0080c60220e00214e0215e0141f600090460906609096298095cf07041dc0424c0128107c1778803e3a7d99a7a99e7b9a97edbc0c3d890260902e0902e3f5c6fd71ab624038e3b1c5ea03b2d4480b1c611204c9edca57b68900e6e8900e1775380397c48170480f04813048132fac30ed53c48073871201c71cecaf8cb2eb1441a7408ac034981a74330c137e99108b032f2e033281d3608c023cf5f7b6c63294499e65b597b078d7d9ee679fff2dc024e642deb647e0e0cca0e3be8199ef579554ccae396efa64c1e4f593c1b2783c6713ad9f9f5f81f29fbafe27b27d99bfdfea535d5b00ce1b61e79c7c1692af832005d80d4c32832b2957ff781faefe94b6c55f3b060b2990880f2d73b17d81f11e00036c
              else
                if i < 83 then
                  0x347b27d47b4557873ed33f9af7f9e19219b7dc5a00245b7a5ea70853c630f61d5a094586318c4f9a19893124ea82c90af35e7e6f6e9ac0f686a8d9d6473f1ead46cc1a3c167c625c0b1c138899755044163827118a865d3fb1a334e1928d9b014481eee1b8bcb62f3251868b28839162c1562b80fb600d0814261842a407cf0ac0a130c88cd20141e191bea37d896ed5180f590763c338de45c646c8400c4e583c8d9e58451b2ae818ae039780342053786c2fa2167fbb1d8c11323fda31643b7406e70216b0200e4f01f300e4b2dfdfac05444623b796057e070b88990bba57d9125826100d060161017de1bc70edf019cc69895d017b65a86b933cecf36985192f4b3e0844cb03896181f300b8f2c8eb202367c234805b385a1e703d69ce59603f0120532427023e02f001e55bf01bddbb2738a8a806d98702346cb810d154a1e32364ac076f0d35e8a28d935b57877a4f02d201d5c3780eb80aa7000d300a341f1b43c603ae02a2c002dc1d316dcc3ce07d23cc700d080e9e1833fa4fe2d040f8f38b28d91290028dc46ca365108a208c02d201c7c3487c87816900e2658e93fa2227d13f1ee41e89fb575550f0400f9e03e680f96381ff427066443300461807b700eb807b302007af05007ab01f3407a7254d400079b02633380f163380f0e0000f061687ac01e4474231147b3a2308d91b2e7591f228a2291661103d402c46c8d98451b229ce030f8fd445e749fea4fd8fa28d27ce7a2349e838b0e816229c3446c8a582620172c8b91b228a288a3165c8bfd0663b74d4b1ecc4f85fa59d8f408511f43816082f36b21c5bcfd79f0d5b44b05043fc86d9108fb598451a4f9af48fdca3663c8782c22439d5a86bad84b2e0f390f78d202e0bb63e88e461a3ac58ac0711b2288e8260e83e22eb0e82623e085172e40e10332c146c8958160bcc07e2256039cb0d912b01c16eb1f09581e158260368d8e8b90d9313ac406902a6cae01e7a7f65729012290125c59c5c58c8d8f0a78a7b94d7d2a8d2aa99c65712711d63190001b7c2808c0a11c0ab805955f2be1bf437ffee86fc2833355700b38b91bf2001a7c8ae6b535c01cb37fd77c55c01c237eeb2b83732ae126094300e4e16f8676807170b783db3990b1ac6cfdde2b832996404873c5f3e655dcbcbe6d423d640492ce74a9555c6b2e2565bb3f8ab9953012108d39cb32b282f464eacfce43a58178f1c13739866dd479a66a3e2bd1bdd15fb7c00a589394eb62bb94c048243d81940a9408846fc109f804a23edefeb3f027b1965ad15d6be2e55dfa2a2a96d757c3a03b9a13001fd0ca7efa39961e2d97943cf98d4b7f3b1734b7e8caa60242b460a515f94cba34bfc3a2be8f8385c0588c000587c65a5845e6807286eb189121bc158e04c71b5653cc0005d580005d38051003b984d57028801
                else
                  0x3ed8e448302815c639205e9c630634c730c4c1898415d301d0c80514c051bc4c26c0538c3e6bc3e01c9c1c01e4c738de7380de7478c483d263120ac18e26014076b1c6f049824c63127c8d83803a78e341290482a7e38265c2085af9b73c4f8206723a1ca3bd081e7213391d110089340738d93718c6487286304c60a0ae91862182e82494e33c0a2b8e4484262fa4846a21a0226933022012f13c90e7c888e510c4a2027d9d60aed1ce390c381ce882436b86b8c890e8884041c72c700e39639071c31ce5dca499c90e5111cb8111016118305fc17f1123c297e20407b810407b810407b8104124c4a418c6242e7c6242498c1318c498c0e42498c49bd0493e24003fef24dfef0be6d339249312624c48513c8818724839f121e0b90f3900f782eb6b101a40e8810b4293c084631806915fe0224758c9010034e918378c4b83b0c2cbc606447189b6910009202a40e904a744d909a710fa4ca9d82b3d3b01eb5ab7c67137dee780a89170688a5f01145867600ca2c6704ea3519bce44069f1bce14bb08203a5466f548003f8052f2632253403686804406903790075980d208900348153643b24a309c1c0bd782e59def38047e00f2a61e554bc009d8a1e704c402e2288f949d1446cd8c481d2e04a4169b364b1bc07a809888aa213546cb9740b074831108940ec07fe1dc44741f114480a20e5cc003ff07e22ba0b9ba121d1085d01cf8ff5efa4405927419ee0248d8ca39b3bf8f08bb0709088850009400603c8b972adde3a10ee47c1ab4594dd6312ec6f1c83658e4172d160862c67221d3603459a26c86ad1653758c4bb1bc296003c582b2203bb91619d601ddc19b501d8c8b19da14ba01e2cd0af780f1e6b48bf1a031602b96f01630aebce4490bc456cd05e2aa603f6814966912417b81e3b017b81e370001e3302e08066b02e340667023ac9b0db847592e4dbe0d6803b780d6803b79c3f389b22093c03c99a00018ac241c9dc1d644870f81d640d4f121b64096c7809f0f6adc1d64480f05ce0369e0f0369606420368e14c98f07de475424110052c019406c2c07ed02bacd1ac96bf6c8f926fc8a217d611c148c8a0d379c03ac2a8f893590f38b5146c836a146036713e1ac09c8478880c0834ae00c0834a602cf3ce828c35fb81f9104e415c4413904f110b9d0685cb222c0d0582b16b5db0d0b580e28c2d6058eb226b24ebcb9106c118034507442440136b3e718980300c6016191c626d13f2f8972beb0503e00503607e7b058bdf60f39180b23ac644233c67e199e601452bc3ec80683013f8b8879b9b6b704f827d1338940f3a03de43c068312350203fb81e44448723606ba01afc06ba01bbcd4ef325e68b312631295f3324c9df3dc3b0eec8f8001397203c84c221f6a09bb8886a4a22a075c416870c28f9729b57e69d61e02f3af
            else
              if i < 85 then
                0x43c0b82464ce035d8ce035b8ce035980003578f5ca71ebea0b32030582dc3d753709df80cfe13a4185eb4d91f82d1403d68aaa625fa91614c466c56e89f5930140981141070f7abf7d167208098000985fd01c87a5b1db38fd676d03399361d55356a8e2e0cd5b6b1a98900f233f78e83fa7ee1ed86ab41c0e98e76a6312ab19d0fe33a1fb00f5d3c43f8d2020b144f80b144d81087d52c0b7a4640b7a4641a0583a60711c306c10d04c0d05c4603c8a6b1b26e30704c3582da60d01cf1cd3dda7093ac51b265948e952f59380d205382441d621844865685138902a6d6825c23ee0b9601e5122b789242c901e4f5ac96f12e3683b6050807944883d603a6c001d8e7580c0338118190214409482d210f03d2e09a49d62154a217b011909101e3684ff4270c81e71bce0f380562d1703fe8c313de71b58848366a2d633832b82480dc0f2d64f5bc67683624270c1fd22780fcc559a8d0bd80ee59c2f7c519618fc27cb5b56b6bce3382ceb1a02c1633867e02f2c063904cb459d63042c9670419cb94b5806ec0b12d64b590dac49f407bc63058069f402780008806984019c02cf42445a006700b1221221000a702080a702080a7020833d84883a7054807dc069300e88072f340ca184848666833bc24833900a7b056480a73003ceb183a3567090fe605c8c34183e5417130904f70fc7067280c5606f100c4e035400c460000c3e0302de6036902dde120d820b738601f70181c32077e02da61219ccf981b58f782b00924f19e30582d5e4427a00079420807942081aa1b3036a5af0c00d38e5340f007dd9b1c9820c0b3189a038625d6d00f284108f500ee6001a607da02c7602491960079d6d01d100e96680f08076734816f066491e07d5827ee07fa827e66b501a0eb56f38c034b9418f301dccd783a9c13a7043cc2f00f080773341d5009cb80c0b86f1bd00b2403b19a75818136b00c078403bb9a0d8004d5c04b404d4c0604d3c6504d2c0004d1c12fa18c701d2094c38360c132b1ce83381b04131310cca098391086870363025d602c900ef66ac482d6841076405908c58610291e3913c07783d8e0503c70a5a84e79201d1e03bc12c743938171381b221ce8488477a02ce475bc613d70486c0078d14c884880f1206260c0625ceb012353a07b99168480b180d0eb58c2d04b9261382b21cba1221d04c25912d0148b043640f00f2841781de7583ce0f82ce45bb5c3057901723de8f791200c29148f86129d45c303ea81ce6000c60004c10ef581697268808a503cb18c64480f58c0e44447585261c7200c2b90838e502c68440db2019d6082780152602780152e02780153619d60002ddc7210f12291c1e407ba10407ba10407ba1043803f98e4702d20f612e3029ce02a760280cae381467014062f01407df1c983180a598987387c030b838
              else
                if i < 86 then
                  0x200ce832245ad0e53ce4440b9c818015854bc8b18222cd3186c3b3ad03508bb818305d04df9de0b9c86d6f5a1cc375823f5a7023f5a73c1300caf60caf67865773df58cade793c144325ac321d807b42589617e349cf1bc137ac32419e41947cf258c9e430c8c679878b160d8c2fc435853b58214088c25c0190acf2347fa1ac2d9039810a3909a013ce63d1ebefee5b08000b909811206a3b5a0c86b1ac680f389d628d931a5407b6664bd32a42bc487114451b5883778be5a5bc00a6882e79247e53ac9001a8b458146273b9198d9de9d653a3c7ebfd1ec2b956d248dd3ae708bd080e0ad4eb1263120a4f535b2bc9ea0239d7d4b9c3c4a41281613104c1280e18c4ab58a3640f6c065082780065497a03274b2765597e15e00448814e09902d689906c70612e03e0ac0021224058c520245202409ec159615fc0324b794c0494c0485bd438a1de872119e20f2078432c078631c758c481f88090389e1817400481744048c8048c80481c470c24479604b921c04b815c04e748cb391ceb791d6f310093f009583081e33100903f1029218c81b03f015e3bce4173c048173404817540498804988049c83f10310ae0041020d603e8090a7d851050be03e809050ae03e80909ed83922403905ce01205cc012b18ce4c335812467582108789d62880d3654644e96534f7187a83cc01600c602e02cd3d01e600716de03c2039e71c0f1b0cc72bc0cc601d7c0faa04bac1d0b21fbabff5827cd4286c680e6e0cfb42db06ed56fbc6616f657cad8618c4925e0d5129e6c7fef6833689f21e00f69d6f1c6a940e4b3d3f4ad7fc1fa8d576f3bde71bc67122ae55aac163d8783a980fd723945ff00aaf03f180b6f0260f581adc0ea301c0b0c2a8631890e8302d8c3181c0b0c39cc625dac7d5be619ab63c7f5fafb837f419b589a7b8c2460f3205805200b9d334f4079901c5b7847600e79c60314e120d9a7269e96a6b0621382dd07c87e14284dcbac6790fc0629dc605be2321de19b462079a31b58bad609eb58848166bfa9ad6b133281c260001c1e0482e6b3ba5f1e027488ca0d4266d2582e188666a4be0c62119ab169ac631b58b890920cd01c980e5e037c00e5678e0fb805bb9af1221ac038980b32039d9af580e4c06ff00680074b350119a137582467340003698fddac55595f78e83db7f37d998cfd41ffa8cdfb176bf82ce73bcad07f1e007882303fb2d01e205c073e384b4547b2187b421566f82584053392375bfaed1ac7eba02882bc40ff2315bbd6240e4dc701be1c313df07dc0283cd781f400a033541fdf4dbbd70efeba6f5982ce5eb030ac76741c868635fe3c8c3c498c4f812d827013991f1c034003219af23be01a00194cd7f6c7318901a00194cd0680ca668e61b34d181664063f056f5e6f762bbcf4779ebc590fe315a87c5b4a955
                else
                  0xd2131e03844c9c16a00bc097a038348177d205fd4acbfffffbfffc0f6c048069475bc292817849807081297003d6f7ac67074302e0acc2c6243acfe092b815ec092982f1c138e17d054c0b801784123705f1ccb03ac80a533c9e758c0384090980384090786e159611a212c709c38ae09c60560a681663bce04480b02f081f96078163c5b2de88073f81f463f81f3e279c1e77bcef79c9e0b80a54073ce5cf9d6313ac741e4d79d642fd1c4fb48e713e25c1ef4007821cef13a27c1a080e83ce48d22690233c4735e484d46802101a00921d246820301f3ac65a1dc2433840bcb2c23ca13809dc03398487febc61a1203c0dc2e3809dc035184999ee19684b09006cc4806067c0879c1da805ad881e75847acd30c1d9eb381faeb181da2af90b19a341cf5803b4d4703e3d432d656d1200b03110316059f01cb02cf81639b39b1bce2412ec0abf0904ba02adc001ec16ea01a7c40f38904ba02a5c0016c16ec019fc2494253ceb08ec014d609e684e0bd680c361364b59063b0060709f383b900a37012e80a330cc0a2f03ba00a2b3c02fa8f78482660142e026601426000141e42005ad6b5824f9c680f1bce14fc09c4f3ac215ef1821c4ef96345ac6448088b70c8d484e1bac930c00c8a678211e1904cf224247bc9e440c3bde70580a3423111
  else 0

noncomputable def units (i : Nat) : Nat :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        0x62c0b178097e0c3a162e012fb18382c59825ce3048584284b6c6040afa609670bfa15e6212cb17b82bc4425882f08575b04aec5d40ae7509598b8e15c58128b17002b37c25142d98566d840905ae093d708108b421278a1015166824c901ffc2c88491703f4c5880909607d60b0211e760f5415e822e201cac2ba841328393456c081fb07200ac61032c0d6b15781de341ad22a783bbd035a05400777606b38a660eee40d2214b01d2001a14292839d28312051d06c2705060a2c0b1c20a0b140c1635813c227f02bcc8277c4f30578d04ee09d00aee409d7137c15d1c13ac26802ba00274c4c30572104e9096c0ae3a09d1129415c3c139a24d02b730272448f056c104e409000ad78080911e4117801010234022ed8201c45b045ce0402889c08b8208001104116200ffe219022bf01ff84230456e03f688380898e07ec1044112f00fd62030225a01f9c3ff0448603f307e0088f807e40f94111c00fb41ee021fa81f103d30431903e187940861407c20eec10c080f6e1da0215f01dec3af0405503bc874c0808207780e7c100e00eea1c90200d01dcc3850400b03b886f007ffc076f0dac0ffd40ed61af01feb81da035103fba038c86980793206fc0d140ee9c0df619d01dcf01be833303b9903688658073d806710c940d9c00cdc19001b21019a431b035ec0309062c065ea06030c3c0c9bc0bf61840192181724303030ac02e405ec0614805680bc40b71c0aae176016a9814f82e702c9a029085c40577c051f0b640aeb40a3c165015d2814142c502aef02820568055ca05030a9c0ab540a0414d01568813fc29102abc027d05100553004f909ec0aa3c09ec13a01541013b426d02a26025204d004fa404a3097c09f340942127013de00d9424701d7001a88484039d4034f08e407360069c11900e6980d3422701ccf01a6042c0398c03490824072bc068810000e4480d001f501c6d019e03d4038aa033b07740714006720e800e2380cdc1c301c35019b036c03862032806bc06f3006400d400dcd00c7c19b01b95018f031803718030d061406b8c05f60bf00d2480bcc177019e8017582e00331402e505a4064f405b80b200c7180b5415d01896016a029c0310e02d10514061dc05a009b00c3900b3412701859016402340306402c4043c06068058208000bfc80b000f1017ee015701cc02e7802aa036405c50054206900b7700a800c5016e90141818002b56027a02ec05598049a05b009ee009300ab013d701258140027a00240026c04db0046e04b0098e8083c091011c0010481140230c0202020c044d403fe03e0088e0079c0770106c00f280d8020bc01e3017c0412c03c4029008210077c0470102700ef00780204401da00cc0401403b2017007fe0056802900c6d00a700440182400040068000540002007800028000000000000
      else
        if i < 2 then
          0x42089888bd4188201310179e30ffe26092f2861cdc4c025de8c37d89704bb6183fc12da975e3075225a12ea060c284b3c5cc8c17f09668b92182d812ba17163023825452e185fbbc4a6c5bf8bf2f09480b7617d5e124a16de2ee16248d2d905da8849185ab8bb4e8920cb4c1760c123f968e2ebba24522d085cdc4489659e8b994890b8b36171d11212965e2e2de241a2ca05c3e847f458e8b7b008f3cb1216d6011e0961a2d96e239f2c185acdc46ee5808b4bd08dbcaf81694a11b695de2d270236c2ba05a4d046925708b3ce08ca4ada16624119195a62cbd822d82b3058dd045ae55f8b1b808a48aba15fe21144955e2befa22782a9857a7842ca5508a8a5084f0a9814fdf109a151629f4e1fdd2a10508243fb45398a0f807f5ca66141d80feb14ae283a81fd32928507003fa251c8a0d707a74a32134980f499452267b41e7828784cafc3ce850a89937079c4a06132210f3793f2264001e4c27b04c1bc3c8c4ed897f3079009ca12fc20f1e936a25f601e3c26784be943c6c4c689792078d098212f0b0ef092ee256721ddf25c04ac603ba24b4895408773495e12a380ed292ae250a81cf125484862039e04a0890c207398936121420e60925a23ebc1c71249846fc838b048f88d928707891a1189c0e08121a2303e1c08240845f38380e47b88be286fe08ee116de0dec91ca22bd41bd823604577c37364698898b06e608c6112fd0dc9917a225a41b8f22d844ad0368245888799069708ac105d50d22114e209701a41227841284347e44a88246868ec88c104530d1c110a208801a2a21f040ef8342243a881408682086e102270d0010ce203aa19f121804053833d842d8808686784854100a40caa109e1f2de194e21183e4b0326442087b6d8648083a0f5ef0c42906a1d726188220b03ad5c30ee411875748600c81c0e5ee0bfd10261cb0a17f91ff0395f02ff03f4872bc05f607e00e4630beb0fa61c89e17cf1f2838ec42f783e18716105edc7bc0e2790bd88f6e1c46a17a11ec0385e42f103d48701885de47a40dfae0ba60f3e1bb7016d11e60363802d303c986b5185a587840d6960b4a8ee61ad1c16631db0351f42cc43ab86a3a059487500d3f90b238e921a752162b1d1034a642c5239c86947058907320d26d0adb0e5619d8c15621c9832ecc2a9e38f8657d8551871a0ca860a9d0e2a19420152e1c30325ac2a0e382863f20540c6fa0c7b20a2c0dea1817214221bb82fb90283e37285f5b850746d80bea80a0d8d9617d3214181b002fa2427c235c85e0784f686b20bbaa09eb8d4e176e213d61a482eda0278c34585d3f04ee46860b9b609d80cfe172ec139919e02e0f8270c33985bc404e1066e0b77509be0cce16e6c137919702dc7c26ee32b85b7f04dbc6520b68e09830c96163b4130019082c64c25fe31d858c584bf4
        else
          0x5309421c3c916a55279387802d4924dc70ee859dc49a4e074cb3b492d1c0e096765253381bd2cec24887037059d648d4e0694b3a29131c0ba96735219381532ce624247029659cb47f4e0508b3948f51c09c962811e5377232c4fa3a86ee3e589e4714ddc58b1328de1bb78158d51b53606e2b19a3446c0c256324634d8174a78c8c41a34094f15171346792987a2d467c08506a458cc8ae4a0d28a71915a14179147322162818228063fe8502c44e4c7e6ca04e89918fac13e8112d31ae427cd22446356c4f96445cc6a849ede88918c5513dad107318892792a20462b584ed343ecc49cc9d4a87b1880e13a8d0e931008275121b8620024e4d435cc33349c968651865d939290c330cb32724a164619564d6742acc10489ab4851181d61354109730327269aa11c6045e4d284224c07709a2684218072933fd07d3003e267c20ec600324cf641a4c002499ea82e18001133a10552ff562672209c5fdfc4ce1410cbfba4996881e17eb01327d0352fc282632a0605f4a84c1740a4bdadc982480e97b38925550162d99923a1a022592b247224020b20bc8e427f89641591c30fe42c76f23859f9258ed4470a3eb8b1d948dae7d2962e811140f9e2b3ab22271f225673044493e28acdc888867bf959a991104f6a2b347221d9eb25664a44383d20acc48886c79a95983110b4f242b2c7220f1e2e56472441a3c18ac860882077a958db90fa8ee62b0b321f21dbe560b441aa3b68a6ffc7fb876a9467c0ff58ecc28cd91fe59d7a5190c3c243ae09ab8c7786759933890ef00eaa266e41dd11d424cc043a3f3a60969a4747a74592d2b8e8e4e8425a341b5d1cfa47c22368d39e08f3986932738915ce8cdf4e6a2220719bd1cb6443e6337239488872c66ae725910510cd58e382209d19a89c524410632b13888870c4655e70a90e138c89ce0e217c419131bfa42f80321f37d885e28643c6f390bc28bf94de02062a17f19ba240c382fdc3720817f85fa86df902ea8bf4cdb0205d117e89b4e40b722fcf3678816c45f9c6c8902d68bf14d882055817e11afa40a982f9835d8810ec5f2a6b4902130b3ecd621de0516789ab63baf82c9c35507641858c66a78eb2c8afbcd481d13e15b51a82393fc2b6134d87269456b86938e4bf0ad60d181c95015a91a123924a2b4933f8721f4559467c8e1298aaf8cf21c1cd155999c6382c22aa03358701e855206648dfef0a97ccc41bdb2152b196a37a642a4932986f248548864e8de188a8f4c961bbfe1517191e376b2297132286c7d44eea6428cba989da8c76196df13ad98d232c7227593158658904ea86228caf509d04c3e194cb139e9866328f4272f30b064f344e086128c8eb89bd8c201913b1376982a3218826d3303863ec44d7a6038c76509980c0218ace132097f6312f8263c2fa8624dc4c4a5ee8c
    else
      if i < 5 then
        if i < 4 then
          0x214a7651350d3ea945ea25d1a745276f44b9b4c6a4ed6872f69714446d0e40d26a883021c3da3e50fc0437a346aa1d5686f3688143a890de4d05a874ca1bc59f650e90437833bea1d0e86ee6731439c90a58ce2a8015a14a99ac500164294b34aa001c852866294000d0a4acb9a7ffaa148d95c4ffe8428bb2929ff0e851664b93fdf10a2ac89a7fba2141d9004ff05427c31da9fcea84f463613f96909dec61a7f15213698b04fd854260b13e9f96c84a162693eeb90940c48a7dcf212798884fb88424e30fe9f6e8847f61b93e9d908f8c33a7d2da11c185a4f9f2419cb0a69e216833561193c3950666c1da786ca0cc98304f0d440eab0529c72a81d3606938e0903a2c09a71bba073580a4e335408a30069b9de81075fe13721501f0bf6a6e09201b17e64d6d440332fba9acf6805d5f51358f500b8be4a6b1ca01517c04d5fb40002f729a6ae7ff95ec934c18ffdabd5a693f9ffa97a64d2513fef2f429a3967fda5e7134654ff8abcaa68431fed57904d00f3fc9af1699d9a7f925e0133b20fef0bbda66e61fddd7724cdc73f88aed6994d67f0b5d9132930fe0ebaca65179fc1574e4ca1f3f822e82994347f035cd13283cfe02b93a64ff9fc0171a4c9fa3f782e269932c7eed5c2932618fdd0b81a64b39fb9d6f44c95e3f732dce992b27ee35b693250cfdc4b66a649f9fb856be4c9343e34ad5a965ca7c645a712ca98f474b4ba4f4e9de11692482703bc12d0e904ba77635a0120458eb46b3da39339d61d670471a13ac12cb68e2d87293595917350e522b21a2e659ca3d62a45cbe39412c368b8e2727f585917140e4f8b08a2e219c9e560c45c3737ff2c0a88f606ff157e111d38deccaf52204c1b2915df426b43601aba8841026bfa571d08148d692ade20cce9a12d5b13fe8334252b307fcfc66f6564cfccd8cde2ac31f98d19b8157d3f2a333692ae87e48666be55acfc6f0cd7aab01f8dc199215593ee1e33202aa47db566406552cf6068c30caa21e0fc184bd53f3be9830942a5c77c82611c5474ef6e8c22aa861deb09842d4fd3bcf13084a9d4779c861085354ef370c05ea671daa29808d4c13b4de30092968768686011526ced0b4c020a411da129803546d3b403300628cc767f6600a513cecf8cc012a1a1d9eb17f7542b3b2552feba83c764325d58505ce7830baa2a051cedb975413f739daf2ea427dc73af65d394f94e7450b9cc9ef1cd29172f53d7399042e5e2788731f65cac4ed4e6184b9569d21cc2e972993973981b2e4fa71472faa5c9e4dfce5f28b93a9ba1cbe197261369397ac2e4ba6b072f505c8f4d1ce5da8b91499c1cba617221323397422e43a61c72e745c7d4bf4e5b74b8f89731cb69971e52d5396b62e36a58c72cd25c6c4af4e5994b5a895b1c4bf16b4d2a3389762d4ea53c70f5c5a994a4ce1e5cb
        else
          0x36bdda8529cb19d7baf09fb96192f6ca13272a915e96c256e486abd2b8469c90a57a45088b91f8af47a100723b65e89c1f2e45aebd1083c9c8ac179cf076b907caf3820e4720d75e6cc1b2e4142bcd38339c8131789b063b8c8faf1120c2718955e1c417ae2f62bc3482e1c5dd97865058b8bab2f03a0ac715eb5e064146e2ba4bc098269c56ad7811049b8ad3af00e08c715735df9410ae2970bbed81e9c528177bf038b8a01aef7206a713ed5ded40c6e279abbd58171c4eb177a9027b89d42ef4a046713965de8c07ee2724bbcd80e1c4d8d76ad019b87922ed3a02870ede5da6c02ae1daebb288041c3551761f005b86212ec2a00270c245d643ffae12c6bac77fb1c254d758cfedb84a5ae181fd66ef1d5c2d3f96ddde4b8547f09bbb657096fdcb774b2e105fb06ee425c1e3f4addc04b83b7e69bb7e97070fc7b76e62e0d5f886edb15b173f02db442b62d7db9b68596c4cfb0b6cf8ad891f546d9df5b11be9adb3acb6207cf1b67016c38f97b6cd12d865f226d9815b0bbe36db2e4b6157c51b65956c26f81b6cadad745efc6d6cb5ae03deadacb0b5bf7ba1b59516b4ef70b6acd2d691edc6d57a5ad13daadaad4b59f7b39b55416af6f63b6a112d535ec06d2d25a7a3d72d9fe8b4d67ac1b3ba969aaf52b67712d351e9a6ceda5a67bd16d9d68b4cc79f1b3a85698cf37b673dad309e626ce695a533cb2d9a48b4a07949b33e96934f24b665cad21de446cbe55a3ebc7ad96a8b47778d9b2b8968e8f17b6561ad1a9e2a6ca535a32bc46d9440b45d7871b26c168b0f0ab64bd2d155e0c6c95b5a2a3c06d92acb45377e1b253968a2ef8b649fad0d9de86c8605a173bc2d904cb4247769b1f1d6830ee9b63b3ad059dca6c75e5a083b86d8e7cb2b276f1aebb96560ed7b5d71acabdda26bade59573b26d75aab2ad7611aeb416556ebbb5d612caa5d6a6baaf581d3ab4d4132ad8d7555a13815af8ea4341bcab405d4167e7555e6ba74ce474ab7e74d59bfd956f8e92337f1aade9d1d66fd855bcba08cdfa6ab7873bd9bf3d55b0e75335292ab5dcd166a4d5537b998ccb5eaa14731598b2d51d4e5f32b32aa061cae64e625336394ec7912a41b72898a2314368e4eb07ce27d31c965f63f4f33b91ebdc4e9d4a7221793d53a7ee3daf24ba74f9c665e48f4e9eb896bc9069d3c70c9791e93a70e0eaf231274d9c085e4504e9ab802bc8989d336fa9790fd3a5ede9af20d274b5bbc5e4114db7376aba49a9b6a6e99748dd36d0dc8ae914a5e3db865a6c74afd36f6b2e9e95e36d9965a492bc2daaacb40a5781b445967c490eb672ae82c92196c895cfbd242ed8dab9ee24851b00573c34909b5caae77e8f356b71561411dfed6aaab8723bcdaca556b34777b56eaad328eee6ac155a55196ed54aa23722759aa252a2444e6b526a53ca89cb6a
      else
        if i < 6 then
          0xf525f28044ed78a4824fb11dacd48cc9f23bb1ae912935cb751cd21723aaee9bfa41246231d2eb47ec8a663a59e8f69144774ab51df2274ce955a39244e89d2a946dc89cd3a5428d09135574a7d1832269ce94ea2ca44d11d299452c899bba52e8949133074a551072264ce949a1ca44c85d28d432c8972ba516854912db74a1d08b22590e93ea0e244a91d27b413c89503a4f281691296749dd00b22518e93a9fca44a1dd1e53f5c88233a2827e490dc9744ecfb321b5ce8799f52431f5d0e13e6c861eba17a7c690bba7414cf8321486e76d9eea40571cd673dac7bb239ac67a28f7517350cf371ecb4e6969e123d7a9cd2b3bbc7aef39a5276a8f5d67349ceb71eb9ce67c9d2a3d40dcce73a0c7a64b99ca7348f4c07338ce4f1e978e42c9c8236fcdc857381c6df53909e6ea8dbc672114da31b710e41d9b0e36d1dc5e335e4675d384626b58be1e6f6c4d6115480dd579aa626d79b879351447db3700a69988c8e6dc04d2111082db479a1e21949b0b333f435fb3615a66b86bd46c2acca90d7a0d759993618735ae9d31f430b235cf262f860a86b9dcc2d0c132d73a97f618241ae6f2f34303635bee5df85db16b7bcb990bb14d677970e15b2daced2db42b5fb59d25ab856b26b11cb490a83ad614967614d79ac1f2cb4299eb583a58d853386b06caf50a65ad5e995ce14739abd12b3428e4b579655b851a56af14aa10a306d5e1950e145fdabbd29a428b5b5776523851616aed4a2d0a282d5d9943e144f1abb12844289c3575e4fb851346aeac9dd0a244d5d493a614475aba326e4287cb55e24d584da46abbc99109b3ed57692ee1366daae3255c26a3b48964a48257f6715c93eff9a2cad09269f4c959441246be53631f4e4867afdd63e8c8daf5f8cc7d09199ebef98f99228bd7d131f2243c7af8763e3c846f5efec7be9041ebcc58f691febd770b1eca3f67aed063d847def5d82c6dd8f91e839d8db71ebbd06331ade3ca79f17635b475af3e1cc6b58e41e7c258d691b9bcf80b1ace35079ef563574692f3d3ac6a98d09e79158d1719dbce0ab169e33478e6362d0c64af1c74c59c8c59e38918af3186bc5e0b14d2304786936297c5eef0cd6c4ac8bb9dfdb1895116bbbfa8b10ca2d0778ea6217457aef16cc42b8ad9de2a986e7156bb6ceb0dc229c76d8161b5451aedac0c3638a01db4b586bd136bb66fb0d6e25a76cb861aa449aed8c0c3538909db161864f11bbb551b0c9622c76a95618fc44eed4dac3068889da6c1860910cbb4cf30bb221276835610d4416ebbd4c21787e1d774584290f6baeca3084e1d875d90610043a2eb95cc1fa8729d70d1835f0e1bac37306921b47582160ae435aea966c1598699d5249816d0d0ba755b02ca19074e686057c2fee9caac0ab85b9d38fd81470afba6f9af90e15a732115efe42a6e5c
        else
          0x8a6a5e7f59e2714c9bcf2b38da244b798d5ba0c3d2ef2ca999f87855e2f52e6b0e90bc42a4e421d1d77bd49c3c3a32edea937e8743dd93526cd0e85bad2a4d4e1d07757d49a5c39fae9aa931c873edd27526310e6cba02a4a8a171773cd3b7042e22e6ea76b185c35ccf4ed210b85b9429da2e170971cd3b4342dfae2aa764985bddc474ec7b0b7ab8329d8e616b3700d3a9742d32deaa74d985a1dba34e9370b34b6e29d05a16336cfd39a342c5ed92a7334858b5b174e65f0b10b6129cc06161b6bed397ac2abad6ea6f9d85565ac34def70aa3b5529bcfa153d6a1d3791c2a5ad36a6ee785465a534dd4b06abb47a9283a0d51688d24f5c0d4ad0aa249e8024da07403a70041b3c28060a0073675d00a7400becd8a0107801559a3401c90029b2c28037e005164ad0069bf472c8a9da767e8d58eb3b4c0fd14b18a76899f9c962dcec533e646c489b4db7cc3d877368d6f7e8b0da68ffdeef3614cd02e3ddd6c149a0497bb7d80334058f702afda669fdedf95f0ccd313dbdabcc99a2e7b7a577f33436f6eeaeea666b9edc55d9ccc95bd776ba89912c7ae8d737321e4f5cfae2a64381eb9d5c1cc86e3d736b70990d87ae5d6bf3219cf5caad3a64329eb9359dcc862bc996b3497094789fd65b2cdfaf13dac5259b71e27557bcb3673c4e2ad8966c4789a557f2cd5cf132aa8a59a71e26354dcb34bbc4b2a809667d7740d4eb28ffcee7fa9aa51f75dbaf52fca0f53b74aa4c941d476e7547728384edcca8a2506e5db93509ca0ce3b7229fa9419776e0d3d32826cedb7a79250381db694efca068bb6ce9d6940cd76d5d38728112eda9a6f2501e5db4f4daca030bb69699e9404f76d2530f28096eda3a5c250109db434adca017bb67e9469402676c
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
  if i < 5 then
    if i < 2 then
      if i < 1 then
        0x4e000029bc0005368000a6900012e2000259c00049580008ee00011d200022d000045800008ae000115600022a400043400006740000ce400019c000033400006670000ae600015c40002b4800056700009e800013bc00027680004e9000096400012c000025700004a900008cc0000f9c0001d5800037000006de0000dac0001b3800033300005dc0000bac00017480002b400005600000ab400015580002a900004cc00009940000fa00001ef00003da00007ac0000f380001b0000035e00006ac0000d38000168000026800004c8000098000012f000025c00002a8000034000006600080e800101cc002039000406f00080da00101b0002035800406900080ce00081d0001038800206f00040dc00081b0001035800206900040ce00041a80006738000c6b00014e600029c4000533800097300012e000025bc00047a00008f000011de00023b400047580008e7000116600022c800045880008af000115a000229c000433000067300009e600013c800027880004f000009d6000139c00025a00004b3000096200012bc00025680004ab000094e00011a8000234000037300006e40000dc400017a00002ef00005da0000b9c00015980002b200005620000abc000135000026800003e400007c40000f800001b2000036200004cc000098800012d000015800002a4000054000006a0000058000000c001039800207200040e000081b400083a000107200020e000041bc000837000106700018d200023cc00047900008f100010de00021b8000436000086a00008e000011b800017980002f200005e20000bc0000153800026e00004d800009ac00013480001f3000036600005b00000b5000016900001d800003a800007480000e800001cc000039400005700000ad0000156000029c00005300000a500000dc00001b00000348000067000006800000b8000015800002a000005200000a0000012800107300020e200041b4000836000106b00020d2000319c00043a000087300010e400021c4000438000086d00010d600021a400023a000047200008e200011bc000236800046c00008d600011a400013a000027000004de00009b4000133800017000002de00005b80000b6800016b00002ce00003b800007580000e7000016000002bc00003a000007300000e000001bc000036800006b000006000000bc0000168000027000004c0000010000433800047300008ce00009cc000139000027100002e800005cc0000b9000017100001e800003c000007780000ed000016800002cc00005900000b100000e400001c40000190000031000000a00003cc00007900000f1000006600000580000040000006000002e0000030000005000000900000280000040000007800000e000001a000002c00000380000190000030000004c0000090000011
      else
        0xa1b4001434800247100048d80009198001137800226c00044cc00085cc0010b8800216a00042cc00083d000107980020ec00041d200082cc00105900020ad000415800082a8001053800206400034de00065c8000c5980018b100030e400061c0000c37800186b00030d200052c8000a3a000147300028e000051bc000a37000146d00028d600051a400097780012eb000255e00049cc000936000126700023e200047bc0008f6800117400022dc00045ac0008b5000116900021e800043b000087480010b0000215800042a4000854000106500020c600039ac0006b38000cf200019e000033ac0006390000c7100018e000031b80005978000aed00015ce00027cc0004f800009ef000136000026bc0004d3800096e00012d800024d000049680008ec000115800022a800045300008640000de40001bb4000353800066f0000cdc00019b400033500005660000a6400014b400029580004a600007ca0000db00001b4000033100006600000cb8000195800032700005d40000b9400015600002aa000054c0000a940000f700001e800003ca00006a80000d480001a50000254000038c010036802006700200e800401cc008038801006f00200dc00401b4008036001006b00200d400401a000403a000807300100e400201c4004037000806b00100d400103c4002035000406800080cc0010190001437000286700048e000089cc001138800226e00044da00085c00010b7800216d00042d800083b800107580020e7000416200082c000105780020ae00040d00008194000c39800187100030dc00061b0000c33800147200028e200051b0000a33800127200024e000049b8000936800126b00024d400045cc0008b9000117100022da00045b00008b380010f200021dc000439c00085a00010b3000216400042b800085680010aa000214e00041900007348000e6700019d200031d00006398000c6f00015de00029b80005360000a6b00012e800025c80004b6800096b00012d200024cc0004990000931000125e00024b800043280006e70000ce200019ac00033480005740000ae400015c00002b7800056e0000ada00015b00002b580005680000a6600014c400027600004ac00008ca0000fc80001f580003e900006e80000db40001b4800036500006640000cbc00019680002ec000055c00007b00000f500001e9000036800006b40000b30000165000025800004ac020033801006900200ce00201c0004037800806d00100d800201a4004033800407100080e000101b8001833800227200044e000085c800107900020f100041e000083bc001076800206a00040cc00049c4000937800117000022de00043cc00087880010f000021de00043b400087580010b1000215e00042ac000834000106600018da00031b000053a0000a720001
    else
      if i < 3 then
        0xc40004da00009b3000136400026b80004d6000096800012cc00024b000049380008a50000ee60001dc80003b8800076f0000ed20001da00003b380006ee0000dd80001acc00035900006b10000d560001aa800035480006a60000ccc00017d00002f980005f00000bde00017b40002f580005b20000b6000016bc0002d7000053000009cc00012a000023200003f000007dc0000ed00001d9000036a00006cc0000cb000019480002e600005c60000a8c00011a0000233000045a00006980000d18000164000024a0000390000051820007201000e002001a0020133804007300800de01001b4020036004006900800cc00811a801013480200e700400e000801a8010034802006400280cc00409a80080b8801007000200cc003019c005037000a06c00109d40020ab0004136800826b00102e600205b40040b4800816800101e400203b400407500080e9001015e00202b000405580080a700100c600121c4002437000486c00088cc00109b8002136800426800084ce00105c00020b7800416a00082d000103cc00207700040ec000815a00102b0002055800347100068ce000c1c4001838000306e00060da000c1ac0015790002a7100051e4000a1d0001439800286c00050cc00093b0001235000246700045e40008ac8001158000227400044d2000899c0010f900021f000042d600084c800107500020e6000415600082a0000d390001a7100032ce00063bc000c3a000186600030ca00059c4000a7980014f100028cc0004ad00008b300010ea0001ce600039c80007388000d730001ae400035a40006788000ca700018cc00031940005b98000b6f00015e60002bc80005788000af000015d20002ac80005588000aaf000155c0002a9c00051680009ee00013da000279c0004d8800096a000126000023a800047300007330000de80001bcc00037580006e90000d5a00019b00002f900005f10000a58000149c00027700004ea00009d000012a80001f980003f100007600000ebc0001b7000036300006680000c940001740000230000044e000078c0000d700001ac0000252000049c0000328000023000000408001a4080037010006701000d802001a4040033804007200800e001001b8020034002007300400e400801c4010037802006e00400d800801ac010034002006600210d8004039c008039001006400180e400301b0004238000826c00104ce00205bc0040b6000816b00101e200203c0004073800806800100cc0020194004032000606e000a0e800141c8002439800486f00090d40012198002239800446d00084e400109c0002137800426c00082e600105c800207780040ea00081ce001039800205900040af00080ca000c5bc0018b380030e700060e8000c1c80018348002c7400052dc000a1c8001438800287000050de0
      else
        if i < 4 then
          0x34810006601100d6020119c040058808007301000e402001bc040037008006d01000d60200198030037006006900c00d001201bc020834004086900810ce01009c0020136804016600800d601001a8020032003006900500d000901c0012036802207000440d80088198010836002106900410d800811ac010234802046800405ce00805b80100b6002016700401d400803a401007300200a600400e800601b800c034001806500280e600501c8009037801206700220e400441ac008834001086f00210da00421a8008433801086600208d800411ac008135801026700203d000403cc00807300100b3002016200402bc00805680100ac0020156004029c008032800c06f00180da0030194005054800a06f00140d4002819000483700088f300111ce00221b8004436800886b00110d4002219c004279800847100108d4002119c00417600082ea00105ce0020ab8004138000826900103e400205c80040b8800816a001025e00203d000407580080e8001016800202c400405800080ad000c4de00185d000303a000606c000c0d0001819c002834800506800092e200123bc002458000487000090d200112c8002239000447000088de00111b8002235000446900088d00010aa8002135800426a00084d200109980020f680041ec000836000105b80020b6800416c00082d600105a40020b3000412900081e800103c000207680040eb000816200102a4002053800406300074d8000d1d0001a36000326600062e6000c5c80018b800030f200061da000c2cc001853000307300060d8000c1980018328002cf100058e6000a9c000153780029f000052e0000a3cc00147880028ee0005164000a2b800145480028a700050d6000a1a800137900026720004cce00095c80012b8800256f00049e400093bc00127700024b200048e800091bc001237000246900046e40008cc400119780022f300045e00008bb800117600022af000455c00089a800113400021f100043dc00086c80010d780021ae00042e800085a00010b38002130000416800071c0000e368001b6f00034d60006998000cba000197000032da00065ac000c7580018ad00030da00061a8000c3400016720002cd200055bc000ab5800156900029e000052c0000a56800146a00026e20004ccc00097980012b0000255800049d0000934800126800024ca00048b40008f980011ee00023d800047ac0008f480011b3000236200046b00008b40001165000226600044c8000898000112f000225600044a00008730000eb20001cdc00039b00006ba0000d710001ae000035bc0006b58000d6a0001a5600033d00006770000ced000196800032c80006580000cad00016e80002cc80005970000aea00015600002ab40005560000aa900014d400029a00005330000a31000146000027
        else
          0x800000080000da20001a4200836840006d04000de040059c080056010007302000e404001c008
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

