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

/-! A power-of-two cycle in every graph on three through twenty-one vertices with at most two degree-two exceptions. -/
/- A graph-growth program uses only natural-number labels, positive edge bits and a finite neighbor budget. -/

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

/-- These implications express exactly which physical extension must exist in a realized graph. -/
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

theorem check_sound (bound : Nat) (minimal : Bool) (allow : Allow) (program : Nat → Instruction)
    (realizes : Board → Prop) (rules : RealizationRules bound minimal allow realizes)
    (fuel : Nat) (b : Board) (pc : Nat) (accepted : check bound minimal allow program fuel b pc = true) :
    ¬ realizes b := by
  induction fuel generalizing b pc with
  | zero => contradiction
  | succ fuel ih =>
    intro real
    cases node : program pc with
    | invalid => simp [check, node] at accepted
    | high x y =>
      simp only [check, node, Bool.and_eq_true_iff, decide_eq_true_eq] at accepted
      obtain ⟨⟨⟨enabled, hx, hy⟩, edge⟩, dx, dy⟩ := accepted
      exact rules.high b x y real enabled hx hy edge dx dy
    | shortage x =>
      have h : x < b.size ∧ count (allow b x) b.size + (bound-b.size) < required x :=
        of_decide_eq_true (by simpa only [check, node] using accepted)
      exact rules.shortage _ _ real h.1 h.2
    | forced x y next =>
      simp only [check, node, Bool.and_eq_true_iff, decide_eq_true_eq] at accepted
      obtain ⟨⟨hx, hy, few⟩, child⟩ := accepted
      exact ih _ _ child (rules.forced _ _ _ real hx hy few)
    | fresh x next =>
      simp only [check, node, Bool.and_eq_true_iff, decide_eq_true_eq] at accepted
      obtain ⟨⟨hx, few⟩, child⟩ := accepted
      exact ih _ _ child (rules.fresh _ _ real hx few)
    | named x next =>
      simp only [check, node, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at accepted
      obtain ⟨⟨hx, few⟩, checked⟩ := accepted
      obtain ⟨y, hy, yes, no, child⟩ := rules.named _ _ real hx few
      apply ih _ (next y) _ child
      simpa only [yes, no, Bool.not_true, Bool.false_or] using checked y (List.mem_range.mpr hy)
    | branch x next =>
      simp only [check, node, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at accepted
      obtain ⟨⟨⟨hx, few⟩, named⟩, fresh⟩ := accepted
      rcases rules.branch _ _ real hx few with ⟨y, hy, yes, no, child⟩ | ⟨room, child⟩
      · apply ih _ (next y) _ child
        simpa only [yes, no, Bool.not_true, Bool.false_or] using named y (List.mem_range.mpr hy)
      · apply ih _ (next b.size) _ child
        simpa only [decide_eq_true room, Bool.not_true, Bool.false_or] using fresh

end W402.GrowthProgram

/- A bounded matrix placement extends by a known or a previously unnamed graph vertex. -/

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

/- A single depth-first search records the endpoints of all simple paths of a given length. -/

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

/-- The visited mask includes the current endpoint. Each recursive extension sets one fresh bit. -/
def endpoints (neighbors : Nat → List Nat) : Nat → Nat → Nat → Nat
  | 0, v, _ => 2^v
  | depth+1, v, used =>
    unionMasks ((neighbors v).map fun w =>
      if used.testBit w then 0 else endpoints neighbors depth w (used ||| 2^w))

/-- The list contains the vertices after the starting vertex, in order. -/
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

/- A single depth-first search records the endpoints of all simple paths of a given length. -/



/- Every bit suppressed by the simple-path search excludes an actual closing edge. -/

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

/-- The labeling need only be injective on the finite set of names used by the search. -/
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

/- Count admissible neighbors on natural-number labels before constructing a graph extension. -/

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

/-- The loop runs over exactly the finite names less than the size. -/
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

/-- If removing one named vertex leaves too little capacity, that vertex is a neighbor. -/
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

/-- Too few admissible named neighbors force an edge to a vertex outside the embedding. -/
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

/-- Every set flag represents a distinct actual neighbor under the name embedding. -/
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

/- The natural-number capacity flags cover every actual adjacent named vertex. -/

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

/-- The two directed known-edge bits allow the statement to cover any encoding whose positive bits are sound. -/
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

theorem endpoint_degree_bound {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : Fin n ↪ V) (known : Nat → Nat) (saturated : Nat → Bool) (x : Fin n)
    (sound : ∀ u v : Fin n, (known u.val).testBit v.val = true → G.Adj (names u) (names v))
    (full : ∀ y : Fin n, saturated y.val = true → ∀ z : Fin n, G.Adj (names y) (names z) →
      (known y.val).testBit z.val = true)
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    G.degree (names x) ≤ flagCount (allowedAt known saturated x.val
      (forbiddenEndpoints (namedNeighbors n known) x.val)) n + (Fintype.card V - n) := by
  exact degree_le_flags G names x _ (all_neighbors_allowed G names known saturated x sound full free)

end W402.EndpointCapacity

/- Verify saturation of a named vertex from its two marked labels and the independent high-degree set. -/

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

/- Realize each finite graph-search instruction in a graph with two marked vertices. -/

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

theorem checked_board_impossible {minimal : Bool} (w : World G a b minimal)
    (program : Nat → Instruction) (fuel : Nat) (g : Board) (pc : Nat)
    (checked : check 21 minimal (allowed minimal) program fuel g pc = true) :
    ¬ Nonempty (Placement G.Adj a b g) :=
  check_sound _ _ _ _ _ (world_rules w) _ _ _ checked

end W402.GrowthProgram

/- A quota at one pivot can be met by a single batch of pairwise distinct
neighbors. The batch records existing labels separately from new vertices. -/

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

/-- Exchange two ordinary vertex labels in an already placed positive graph. -/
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

/-- Equal positive-neighbor rows permit a simultaneous transposition at both
endpoints of an edge. The ambient graph need not have equal neighborhoods. -/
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

/-- Reordering equal rows preserves an injective placement of the entire
partial graph into the same ambient graph. -/
def Placement.exchange {V : Type u} {adj : V → V → Prop} {edge : Nat → Nat → Prop}
    {order a b : Nat} (p : Placement V adj edge order) (ha : a < order)
    (hb : b < order) (symmetric : ∀ x y, edge x y → edge y x)
    (rows : ∀ z, edge a z ↔ edge b z) : Placement V adj edge order where
  label x := p.label (transpose a b x)
  distinct i j hi hj same := by
    have eq := p.distinct _ _ ((transpose_inside ha hb).2 hi)
      ((transpose_inside ha hb).2 hj) same
    have backwards := congrArg (transpose a b) eq
    simpa only [transpose_twice] using backwards
  edges i j hi hj present := p.edges _ _ ((transpose_inside ha hb).2 hi)
    ((transpose_inside ha hb).2 hj) ((transpose_edges symmetric rows i j).2 present)

/-- The new representative takes the old image of the chosen neighbor.
Both marked vertices and a pivot outside this class keep their images. -/
theorem Placement.exchange_representative {V : Type u} {adj : V → V → Prop}
    {edge : Nat → Nat → Prop} {order a b pivot : Nat} (p : Placement V adj edge order)
    (ha : a < order) (hb : b < order) (symmetric : ∀ x y, edge x y → edge y x)
    (rows : ∀ z, edge a z ↔ edge b z) (pa : pivot ≠ a) (pb : pivot ≠ b) :
    adj ((p.exchange ha hb symmetric rows).label pivot)
      ((p.exchange ha hb symmetric rows).label a) ↔ adj (p.label pivot) (p.label b) := by
  change adj (p.label (transpose a b pivot)) (p.label (transpose a b a)) ↔ _
  rw [transpose_fixed pa pb]
  simp [transpose]


end W402.RankedAdvice

namespace W402.GrowthProgram

open W402.RankedAdvice (transpose transpose_inside transpose_twice transpose_fixed transpose_edges)

/-- A swap of two ordinary vertices with the same positive row preserves the marked placement. -/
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

/-- Repeatedly exchange members of one class. The image is independent of the
ambient graph into which the finite positive graph has been placed. -/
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

/-- Any distinct choices inside a class can be renamed to its initial segment,
in the chosen order, by a permutation generated inside the class. -/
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

/-- A sequence of equal-row transpositions transports a marked placement of
the entire board and preserves the original image under the composed renaming. -/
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

/-- Any realized choice of old neighbors from one twin class is realized by its
prefix of the same length. The pivot and all labels outside the class keep their image. -/
theorem Placement.realize_prefix {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} (p : Placement edge a b board) (group targets : List Nat)
    (distinct : group.Nodup) (unique : targets.Nodup) (subset : ∀ i ∈ targets, i ∈ group)
    (valid : ∀ i ∈ group, i < board.size ∧ 2 ≤ i)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (rows : ∀ i ∈ group, ∀ j ∈ group, ∀ z, z < 22 → adjacent board i z = adjacent board j z)
    (pivot : Nat) (away : pivot ∉ group) (chosen : ∀ j ∈ targets, edge (p.name pivot) (p.name j)) :
    ∃ q : Placement edge a b board, (∀ i, i ∉ group → q.name i = p.name i) ∧
      ∀ j ∈ group.take targets.length, edge (q.name pivot) (q.name j) := by
  obtain ⟨rename, shuffle, mapped⟩ := prefix_covers group targets distinct unique subset
  obtain ⟨q, agrees⟩ := p.of_shuffles shuffle valid symmetric rows
  have fixed (i : Nat) (hi : i ∉ group) : q.name i = p.name i :=
    (agrees i).trans (congrArg p.name (shuffle.fixed i hi))
  refine ⟨q, fixed, ?_⟩
  intro j member
  rw [fixed pivot away, agrees j]
  apply chosen
  rw [← mapped]
  exact List.mem_map_of_mem member

end W402.GrowthProgram

/- Disjoint twin classes can each be renamed to their chosen prefix while
retaining every already required neighbor in the other classes. -/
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

/- Enumerating simultaneous neighbors of a deficient vertex. Each class consists
of interchangeable named vertices. The last component counts unnamed vertices. -/

namespace W402.GrowthProgram.NeighborBundles

def bundles : List (List Nat) → Nat → Nat → List (List Nat × Nat)
  | [], capacity, needed =>
      if needed ≤ capacity then [([], needed)] else []
  | group :: groups, capacity, needed =>
      (List.range (min group.length needed + 1)).flatMap fun chosen =>
        (bundles groups capacity (needed - chosen)).map fun pair =>
          (group.take chosen ++ pair.1, pair.2)

/-- A canonical choice uses an initial segment of each class. -/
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

/- Complete a deficient pivot with an exact canonical old-neighbor bundle and
distinct fresh vertices, after normalizing all twin choices simultaneously. -/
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

/- Disjoint named classes exhaust every selected old neighbor. Choosing a
prefix in each class therefore gives one of the enumerated complete batches. -/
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

/- Real neighbors of a deficient vertex yield an exact complete batch.
Every allowed partition into interchangeable classes contains a realizable child. -/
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

/- Equal positive rows form disjoint complete classes of interchangeable labels. -/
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

/- Symmetry, existing edges and vertex budgets persist through a whole neighbor batch. -/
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

/- The genuine graph supplies a realizable canonical neighbor batch once both
marked vertices have their two known neighbors. -/
namespace W402.GrowthProgram
open SimpleGraph NeighborBundles W402.EndpointCapacity

def branchLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  (List.range board.size).filter fun j =>
    decide (2 ≤ j ∧ j ≠ pivot) && !adjacent board pivot j && allowed minimal board pivot j

theorem mem_branchLabels {minimal : Bool} {board : Board} {pivot j : Nat} :
    j ∈ branchLabels minimal board pivot ↔
      j < board.size ∧ 2 ≤ j ∧ j ≠ pivot ∧ adjacent board pivot j = false ∧
        allowed minimal board pivot j = true := by
  simp [branchLabels,Bool.and_eq_true_iff,and_assoc]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem Placement.allowed_neighbor {board : Board} {minimal : Bool}
    (p : Placement G.Adj a b board) (world : World G a b minimal)
    {pivot j : Nat} (inside : pivot < board.size) (named : j < board.size)
    (edge : G.Adj (p.name pivot) (p.name j)) : allowed minimal board pivot j = true := by
  let names : Fin board.size ↪ V :=
    ⟨fun i => p.name i.val,fun i j same => Fin.ext (p.injective _ _ i.isLt j.isLt same)⟩
  have small := p.small
  apply all_neighbors_allowed G names (matrixRow board) _
    (⟨pivot,inside⟩ : Fin board.size) _ _ world.free (⟨j,named⟩ : Fin board.size) edge
  · intro u v bit
    have positive : adjacent board u.val v.val = true := by
      simpa only [matrixRow,adjacent,Nat.testBit_shiftRight] using bit
    exact (p.holds u.val v.val (by omega) (by omega) positive).2.2
  · intro y saturated z adjacent
    exact saturation_covers world p y saturated z adjacent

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

theorem Placement.world_bundles {board : Board} {minimal : Bool}
    (p : Placement G.Adj a b board) (world : World G a b minimal)
    (symmetric : Symmetric board)
    (fullMarks : ∀ j, j < 2 → 2 ≤ count (adjacent board j) board.size)
    (pivot : Nat) (inside : pivot < board.size) :
    ∃ pair ∈ bundles (RowClasses.groups board (branchLabels minimal board pivot))
        (21-board.size) (required pivot-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let labels := branchLabels minimal board pivot
  let groups := RowClasses.groups board labels
  have labelShape {j : Nat} (member : j ∈ groups.flatten) :
      j < board.size ∧ 2 ≤ j ∧ j ≠ pivot ∧ adjacent board pivot j = false ∧
        allowed minimal board pivot j = true :=
    mem_branchLabels.mp ((RowClasses.groups_perm board labels).mem_iff.mp member)
  have partition : groups.flatten.Nodup := RowClasses.groups_nodup board labels
    ((List.nodup_range board.size).filter _)
  apply p.batch_children_cover groups pivot (required pivot) partition inside
    (p.required_degree world inside) world.cap symmetric
  · intro group member i selected
    have shape := labelShape (List.mem_flatten.mpr ⟨group,member,selected⟩)
    exact ⟨shape.1,shape.2.1⟩
  · exact RowClasses.groups_rows board labels
  · intro group member chosen
    exact (labelShape (List.mem_flatten.mpr ⟨group,member,chosen⟩)).2.2.1 rfl
  · intro j named unknown edge
    apply (RowClasses.groups_perm board labels).mem_iff.mpr
    apply mem_branchLabels.mpr
    refine ⟨named,p.unknown_ordinary world symmetric fullMarks inside named unknown edge,?_,
      unknown,p.allowed_neighbor world inside named edge⟩
    intro same
    subst j
    exact edge.ne rfl

end W402.GrowthProgram

/- Remove only requested endpoints, stopping a traversal when its target mask is empty. -/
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

def sweep (step : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [], targets => targets
  | vertex :: rest, targets =>
      if targets = 0 then 0 else sweep step rest (step vertex targets)

private theorem sweep_keeps (step : Nat → Nat → Nat) (last : Nat)
    (one : ∀ vertex targets, (step vertex targets).testBit last = true →
      targets.testBit last = true)
    (vertices : List Nat) (targets : Nat)
    (kept : (sweep step vertices targets).testBit last = true) : targets.testBit last = true := by
  induction vertices generalizing targets with
  | nil => exact kept
  | cons vertex rest ih =>
    by_cases empty : targets = 0
    · simp [sweep,empty] at kept
    · exact one vertex targets (ih (step vertex targets) (by simpa only [sweep,if_neg empty] using kept))

private theorem sweep_removed (step : Nat → Nat → Nat) (last : Nat) (closed : Nat → Prop)
    (one : ∀ vertex targets, targets.testBit last = true →
      (step vertex targets).testBit last = false → closed vertex)
    (vertices : List Nat) (targets : Nat) (present : targets.testBit last = true)
    (removed : (sweep step vertices targets).testBit last = false) :
    ∃ vertex ∈ vertices, closed vertex := by
  induction vertices generalizing targets with
  | nil =>
    have gone : targets.testBit last = false := removed
    rw [present] at gone
    cases gone
  | cons vertex rest ih =>
    by_cases empty : targets = 0
    · simp [empty] at present
    · have tail : (sweep step rest (step vertex targets)).testBit last = false := by
        simpa only [sweep,if_neg empty] using removed
      cases after : (step vertex targets).testBit last with
      | false => exact ⟨vertex,List.mem_cons_self,one vertex targets present after⟩
      | true =>
        obtain ⟨other,member,closed⟩ := ih (step vertex targets) after tail
        exact ⟨other,List.mem_cons_of_mem vertex member,closed⟩

def prune (neighbors : Nat → List Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, vertex, _, targets => eraseTarget targets vertex
  | depth+1, vertex, used, targets =>
      sweep (fun next pending => if used.testBit next then pending
        else prune neighbors depth next (used ||| 2^next) pending) (neighbors vertex) targets

theorem prune_keeps (neighbors : Nat → List Nat) (depth start used targets last : Nat)
    (kept : (prune neighbors depth start used targets).testBit last = true) :
    targets.testBit last = true := by
  induction depth generalizing start used targets with
  | zero => exact eraseTarget_keeps targets start last kept
  | succ depth ih =>
    apply sweep_keeps _ last _ (neighbors start) targets kept
    intro next pending remains
    cases blocked : used.testBit next with
    | true => simpa [blocked] using remains
    | false =>
      exact ih next (used ||| 2^next) pending (by simpa [blocked] using remains)

theorem prune_removed (neighbors : Nat → List Nat) (depth start used targets last : Nat)
    (present : targets.testBit last = true)
    (removed : (prune neighbors depth start used targets).testBit last = false) :
    (endpoints neighbors depth start used).testBit last = true := by
  induction depth generalizing start used targets with
  | zero =>
    have same := eraseTarget_removed targets start last present removed
    subst last
    exact Nat.testBit_two_pow_self
  | succ depth ih =>
    let step := fun next pending => if used.testBit next then pending
      else prune neighbors depth next (used ||| 2^next) pending
    let closed := fun next =>
      (if used.testBit next then 0 else endpoints neighbors depth next (used ||| 2^next)).testBit last = true
    have one (next pending : Nat) (before : pending.testBit last = true)
        (after : (step next pending).testBit last = false) : closed next := by
      cases blocked : used.testBit next with
      | true =>
        have gone : pending.testBit last = false := by simpa [step,blocked] using after
        rw [before] at gone
        cases gone
      | false =>
        have hit := ih next (used ||| 2^next) pending before (by simpa [step,blocked] using after)
        simpa [closed,blocked] using hit
    obtain ⟨next,adjacent,hit⟩ := sweep_removed step last closed one
      (neighbors start) targets present removed
    apply (member_unionMasks _ last).mpr
    exact ⟨_,List.mem_map.mpr ⟨next,adjacent,rfl⟩,hit⟩

def pruneCycles (neighbors : Nat → List Nat) (start targets : Nat) : Nat :=
  let used := 2^start
  prune neighbors 15 start used (prune neighbors 7 start used (prune neighbors 3 start used targets))

theorem pruneCycles_keeps (neighbors : Nat → List Nat) (start targets last : Nat)
    (kept : (pruneCycles neighbors start targets).testBit last = true) :
    targets.testBit last = true := by
  have final := prune_keeps neighbors 15 start (2^start) _ last kept
  have middle := prune_keeps neighbors 7 start (2^start) _ last final
  exact prune_keeps neighbors 3 start (2^start) targets last middle

theorem pruneCycles_removed (neighbors : Nat → List Nat) (start targets last : Nat)
    (present : targets.testBit last = true)
    (removed : (pruneCycles neighbors start targets).testBit last = false) :
    (endpoints neighbors 3 start (2^start)).testBit last = true ∨
      (endpoints neighbors 7 start (2^start)).testBit last = true ∨
      (endpoints neighbors 15 start (2^start)).testBit last = true := by
  let first := prune neighbors 3 start (2^start) targets
  let second := prune neighbors 7 start (2^start) first
  cases atFirst : first.testBit last with
  | false => exact Or.inl (prune_removed neighbors 3 start (2^start) targets last present atFirst)
  | true =>
    cases atSecond : second.testBit last with
    | false => exact Or.inr (Or.inl (prune_removed neighbors 7 start (2^start) first last atFirst atSecond))
    | true => exact Or.inr (Or.inr (prune_removed neighbors 15 start (2^start) second last atSecond removed))

end W402.EndpointMasks

/- Remove endpoints of simple paths using only bit masks for the available neighbors.
All removals are justified by the existing path semantics on a specified neighbor list. -/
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

/- Byte-table population counts for the bounded adjacency rows. -/
namespace W402.PackedDegrees

/-- The number of successful tests at the indices strictly below a width. -/
def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally p n + (p n).toNat

private theorem tally_congr (p q : Nat → Bool) (n : Nat)
    (agree : ∀ i < n, p i = q i) : tally p n = tally q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, ih (fun i hi => agree i (by omega)), agree n (by omega)]

private theorem tally_empty (p : Nat → Bool) (n : Nat)
    (empty : ∀ i < n, p i = false) : tally p n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [tally, ih (fun i hi => empty i (by omega)), empty n (by omega)]

private theorem tally_add (p : Nat → Bool) (a b : Nat) :
    tally p (a+b) = tally p a + tally (fun i => p (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change tally p (a+b) + (p (a+b)).toNat =
      tally p a + (tally (fun i => p (a+i)) b + (p (a+b)).toNat)
    rw [ih, Nat.add_assoc]

def byteCount (v : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*v)) % 16

private theorem table_checked : ∀ v : Fin 256, byteCount v.val = tally v.val.testBit 8 := by
  decide +kernel

private theorem byte_correct (x shift : Nat) :
    byteCount ((x >>> shift) % 256) = tally (fun i => x.testBit (shift+i)) 8 := by
  let v : Fin 256 := ⟨(x >>> shift) % 256, Nat.mod_lt _ (by decide)⟩
  change byteCount v.val = _
  rw [table_checked v]
  apply tally_congr
  intro i hi
  change (((x >>> shift) % 2^8).testBit i) = x.testBit (shift+i)
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight]

/-- Population count of the low 24 bits, evaluated with three independent table reads. -/
def low24 (x : Nat) : Nat :=
  byteCount ((x >>> 0) % 256) + byteCount ((x >>> 8) % 256) + byteCount ((x >>> 16) % 256)

theorem low24_correct (x : Nat) : low24 x = tally x.testBit 24 := by
  rw [low24, byte_correct x 0, byte_correct x 8, byte_correct x 16]
  simp only [Nat.zero_add]
  have first := tally_add x.testBit 8 8
  have second := tally_add x.testBit 16 8
  calc
    _ = tally x.testBit 16 + tally (fun i => x.testBit (16+i)) 8 :=
      congrArg (fun value => value + tally (fun i => x.testBit (16+i)) 8) first.symm
    _ = tally x.testBit 24 := second.symm

/-- Clipping the input first gives the exact degree among the named vertices. -/
theorem low24_cut (x width : Nat) (bound : width ≤ 24) :
    low24 (x % 2^width) = tally x.testBit width := by
  rw [low24_correct]
  let test := (x % 2^width).testBit
  have low : tally test width = tally x.testBit width := by
    apply tally_congr
    intro i hi
    change (x % 2^width).testBit i = x.testBit i
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have tail : tally (fun i => test (width+i)) (24-width) = 0 := by
    apply tally_empty
    intro i _
    change (x % 2^width).testBit (width+i) = false
    rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega : ¬width+i<width), Bool.false_and]
  change tally test 24 = _
  calc
    tally test 24 = tally test (width+(24-width)) := by rw [show width+(24-width)=24 by omega]
    _ = tally test width + tally (fun i => test (width+i)) (24-width) := tally_add test width (24-width)
    _ = tally x.testBit width := by rw [low, tail, Nat.add_zero]

/-- Wider inputs retain the direct specification used to count arbitrary predicates. -/
def countBelow (x width : Nat) : Nat :=
  if width ≤ 24 then low24 (x % 2^width) else tally x.testBit width

theorem countBelow_correct (x width : Nat) : countBelow x width = tally x.testBit width := by
  by_cases small : width ≤ 24
  · exact (if_pos small).trans (low24_cut x width small)
  · exact if_neg small

end W402.PackedDegrees

/- Exact degree and saturation tests for the named rows of a marked graph. -/
namespace W402.GrowthProgram.FastDegrees
open W402.EndpointMasks W402.EndpointCapacity

private theorem tally_flags (test : Nat → Bool) (width : Nat) :
    W402.PackedDegrees.tally test width = flagCount test width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    cases h : test width <;> simp [W402.PackedDegrees.tally, flagCount, ih, h]

private theorem tally_named (test : Nat → Bool) (width : Nat) :
    W402.PackedDegrees.tally test width = count test width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    cases h : test width <;> simp [W402.PackedDegrees.tally, count, ih, h]

def rowDegree (width : Nat) (rows : Nat → Nat) (v : Nat) : Nat :=
  W402.PackedDegrees.countBelow (rows v) width

theorem rowDegree_eq (width : Nat) (rows : Nat → Nat) (v : Nat) :
    rowDegree width rows v = visibleDegree width rows v := by
  rw [rowDegree, W402.PackedDegrees.countBelow_correct]
  exact tally_flags _ _

def boardDegree (board : Board) (v : Nat) : Nat :=
  rowDegree board.size (matrixRow board) v

theorem boardDegree_eq (board : Board) (v : Nat) :
    boardDegree board v = count (adjacent board v) board.size := by
  have same : (matrixRow board v).testBit = adjacent board v := by
    funext i
    exact Nat.testBit_shiftRight _
  rw [boardDegree, rowDegree, W402.PackedDegrees.countBelow_correct, same]
  exact tally_named _ _

def markedOrHigh (width : Nat) (rows : Nat → Nat) (minimal : Bool) (v : Nat) : Bool :=
  decide (v < 2) || (minimal && decide (4 ≤ rowDegree width rows v))

private theorem markedOrHigh_eq (width : Nat) (rows : Nat → Nat) (minimal : Bool) (v : Nat) :
    markedOrHigh width rows minimal v = highOrMarked width rows minimal v := by
  simp only [markedOrHigh, highOrMarked, rowDegree_eq]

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
def saturatedWith (width : Nat) (rows : Nat → Nat) (mask v : Nat) : Bool :=
  let degree := rowDegree width rows v
  (decide (v < 2) && decide (2 ≤ degree)) ||
    (decide (3 ≤ degree) && decide (rows v &&& mask ≠ 0))

theorem saturatedWith_eq (width : Nat) (rows : Nat → Nat) (minimal : Bool) (v : Nat) :
    saturatedWith width rows (flagsMask width (markedOrHigh width rows minimal)) v =
      saturatedAt width rows minimal v := by
  simp only [saturatedWith, saturatedAt, rowDegree_eq, intersects_flags, markedOrHigh_eq]

end W402.GrowthProgram.FastDegrees

/- Candidate-directed path pruning preserves every genuine unused neighbor. -/
namespace W402.GrowthProgram

open SimpleGraph NeighborBundles W402.EndpointCapacity W402.EndpointMasks

def initialLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  let rows := matrixRow board
  let high := FastDegrees.flagsMask board.size (FastDegrees.markedOrHigh board.size rows minimal)
  (List.range board.size).filter fun target =>
    decide (2 ≤ target ∧ target ≠ pivot) && !adjacent board pivot target &&
      !FastDegrees.saturatedWith board.size rows high target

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
  let labels := initialLabels minimal board pivot
  let remaining := pruneRowCycles long (namedRowBits board)
    pivot (unionMasks (labels.map fun target => 2^target))
  labels.filter fun target => remaining.testBit target

theorem mem_initialLabels {minimal : Bool} {board : Board} {pivot target : Nat} :
    target ∈ initialLabels minimal board pivot ↔
      target < board.size ∧ 2 ≤ target ∧ target ≠ pivot ∧
      adjacent board pivot target = false ∧
      saturatedAt board.size (matrixRow board) minimal target = false := by
  simp [initialLabels, FastDegrees.saturatedWith_eq, Bool.and_eq_true_iff, and_assoc]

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

/- A whole canonical neighbor batch can be checked in its original edge order. -/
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

/- Replay a marked graph expansion with references to previously completed
subtrees. An earlier subtree enters the table only after every child has
been checked. The reference must supply a separately verified embedding. -/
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

private theorem seal_safe (p : Program α witness) (real : α → Prop) (start : Nat) (x : α)
    (s : State α) (closed : ¬ real x) (safe : Cache.Safe real s.cache) :
    Cache.Safe real (p.seal start x s).cache := by
  cases keep : p.retain start with
  | false => simpa only [Program.seal,keep,Bool.false_eq_true,if_false] using safe
  | true => simpa only [Program.seal,keep,if_true] using Cache.put_safe real p.depth start x s.cache closed safe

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
      (forest (p.visit fuel) children ⟨s.position+1,after,s.cache⟩).map (p.seal s.position x)
    | some (.reuse source image,after) =>
      match Cache.get p.depth source s.cache with
      | none => none
      | some old => if p.embeds old x image then some (p.seal s.position x ⟨s.position+1,after,s.cache⟩) else none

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
        change (forest (p.visit n) ys advanced).map (p.seal s.position x) = some t at ok
        cases out : forest (p.visit n) ys advanced with
        | none => rw [out] at ok; cases ok
        | some done =>
          have cert := forest_sound real (p.visit n) ih ys advanced done safe out
          have closed : ¬ real x := by
            intro live
            obtain ⟨y,member,existsY⟩ := children_cover x s.position s.offset ys after h live
            exact cert.2 y member existsY
          rw [out] at ok
          have eq : p.seal s.position x done = t := Option.some.inj ok
          exact ⟨eq ▸ seal_safe p real s.position x done closed cert.1,closed⟩
      | reuse source image =>
        cases old : Cache.get p.depth source s.cache with
        | none => simp [Program.visit,h,old] at ok
        | some previous =>
          cases valid : p.embeds previous x image with
          | false => simp [Program.visit,h,old,valid] at ok
          | true =>
            have closed : ¬ real x := fun live => Cache.get_safe real p.depth source s.cache previous safe old
              (copy_sound previous x image valid live)
            have eq : p.seal s.position x advanced = t := Option.some.inj (by
              simpa only [Program.visit,h,old,valid,if_true] using ok)
            exact ⟨eq ▸ seal_safe p real s.position x advanced closed safe,closed⟩

end W402.MemoProof

/- A positive marked subgraph inherits its realization along a checked injection of vertex labels. -/

namespace W402.GrowthProgram

def validCopy (small large : Board) (image : Nat → Nat) : Bool :=
  decide (2 ≤ small.size ∧ small.size ≤ large.size ∧ image 0 = 0 ∧ image 1 = 1 ∧
    (∀ i : Fin 22, i.val < small.size → image i.val < large.size) ∧
    (∀ i j : Fin 22, i.val < small.size → j.val < small.size → image i.val = image j.val → i.val = j.val) ∧
    (∀ i j : Fin 22, adjacent small i.val j.val = true →
      i.val < small.size ∧ j.val < small.size ∧ adjacent large (image i.val) (image j.val) = true))

def Placement.ofCopy {V : Type u} {edge : V → V → Prop} {a b : V} {small large : Board}
    (p : Placement edge a b large) (image : Nat → Nat) (ok : validCopy small large image = true) :
    Placement edge a b small := by
  obtain ⟨two,order,first,second,inside,injective,edges⟩ := of_decide_eq_true ok
  have cap := Nat.le_trans order p.small
  refine ⟨fun i => p.name (image i),?_,?_,?_,two,cap,?_⟩
  · intro i j hi hj h
    let ii : Fin 22 := ⟨i,by omega⟩
    let jj : Fin 22 := ⟨j,by omega⟩
    exact injective ii jj hi hj (p.injective _ _ (inside ii hi) (inside jj hj) h)
  · rw [first]
    exact p.first
  · rw [second]
    exact p.second
  · intro i j hi hj bit
    let ii : Fin 22 := ⟨i,hi⟩
    let jj : Fin 22 := ⟨j,hj⟩
    obtain ⟨ib,jb,known⟩ := edges ii jj bit
    have ib' : image i < large.size := inside ii ib
    have jb' : image j < large.size := inside jj jb
    have bound := p.small
    exact ⟨ib,jb,(p.holds (image i) (image j) (by omega) (by omega) known).2.2⟩

theorem impossible_of_copy {V : Type u} {edge : V → V → Prop} {a b : V} {small large : Board}
    (image : Nat → Nat) (ok : validCopy small large image = true)
    (forbidden : ¬ Nonempty (Placement edge a b small)) : ¬ Nonempty (Placement edge a b large) :=
  fun ⟨p⟩ => forbidden ⟨p.ofCopy image ok⟩

end W402.GrowthProgram

/- Apply the postorder cache proof to the checked, marked positive-subgraph embedding. -/
namespace W402.MemoGraph
open W402.GrowthProgram W402.MemoProof

def program (depth : Nat) (retain : Nat → Bool)
    (decode : Board → Nat → Nat → Option (Action Board (Nat → Nat) × Nat)) :
    Program Board (Nat → Nat) := ⟨depth,retain,decode,validCopy⟩

theorem impossible {V : Type u} {edge : V → V → Prop} {a b : V}
    (depth : Nat) (retain : Nat → Bool)
    (decode : Board → Nat → Nat → Option (Action Board (Nat → Nat) × Nat))
    (cover : ∀ g i k ys after, decode g i k = some (.split ys,after) →
      Nonempty (Placement edge a b g) → ∃ c ∈ ys, Nonempty (Placement edge a b c))
    (fuel : Nat) (root : Board) (final : State Board)
    (checked : (program depth retain decode).visit fuel root ⟨0,0,.empty⟩ = some final) :
    ¬ Nonempty (Placement edge a b root) := by
  have transfer (old next : Board) (image : Nat → Nat) (valid : validCopy old next image = true)
      (live : Nonempty (Placement edge a b next)) : Nonempty (Placement edge a b old) := by
    obtain ⟨p⟩ := live
    exact ⟨p.ofCopy image valid⟩
  exact ((program depth retain decode).visit_sound (fun g => Nonempty (Placement edge a b g))
    cover transfer fuel root ⟨0,0,.empty⟩ final trivial checked).2

end W402.MemoGraph

/- Restrict graph expansion completeness to an invariant preserved by every child.
A sealed cache entry always carries full impossibility of its graph. -/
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

/-- Check completion without placing the final cache tree in the theorem statement. -/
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

/- Read the original byte streams without projecting from a large structured array.
Every decoded reference is subsequently checked by the marked graph embedding test. -/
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

structure Cursor where
  pivotBit : Nat
  referenceByte : Nat
  previousReference : Nat

def Cursor.decode (packed : Nat) : Cursor :=
  ⟨packed &&& 1048575, (packed >>> 20) &&& 1048575, packed >>> 40⟩

def Cursor.encode (cursor : Cursor) : Nat :=
  cursor.pivotBit + (cursor.referenceByte <<< 20) + (cursor.previousReference <<< 40)

structure Reference where
  source : Nat
  permutation : Nat
  nextByte : Nat

/-- The caller has already read the delta naming this reference's current position. -/
def reference (word : Nat → Nat) (position afterDelta : Nat) : Option Reference := do
  let (distance, afterDistance) ← varint word 10 afterDelta
  let (size, afterSize) ← varint word 10 afterDistance
  let (rank, afterRank) ← varint word 10 afterSize
  if size > 21 then none else do
    let packed ← permutation size rank
    pure ⟨position - distance, packed, afterRank⟩

def pivotWidth (count : Nat) : Nat :=
  if count ≤ 1 then 0 else (count - 1).log2 + 1

def pivotRank (word : Nat → Nat) (offset count : Nat) : Nat × Nat :=
  let width := pivotWidth count
  let position := offset / 8
  let bits := byte word position + (byte word (position + 1) <<< 8)
  ((bits >>> (offset % 8)) &&& ((1 <<< width) - 1), offset + width)

theorem varint_example : varint (fun _ => 0x0784) 10 0 = some (900, 2) := by
  decide +kernel

theorem permutation_example :
    (permutation 5 5).map (fun packed => (List.range 5).map (image packed)) =
      some [0, 1, 4, 3, 2] := by
  decide +kernel

theorem cursor_example :
    (Cursor.decode (Cursor.encode ⟨462287, 76510, 169647⟩)).pivotBit = 462287 ∧
    (Cursor.decode (Cursor.encode ⟨462287, 76510, 169647⟩)).referenceByte = 76510 ∧
    (Cursor.decode (Cursor.encode ⟨462287, 76510, 169647⟩)).previousReference = 169647 := by
  decide +kernel

end W402.PackedMemo

/- Concrete decoding of the compact graph certificate. Only complete canonical
neighbor batches and independently checked completed-graph references are accepted. -/
namespace W402.ConcreteMemo

open W402.GrowthProgram W402.MemoProof W402.PackedMemo
open SimpleGraph

def Stable (board : Board) : Prop :=
  board.size ≤ 21 ∧ Symmetric board

def highPair (board : Board) : Bool :=
  let high := (List.range board.size).filter fun vertex =>
    decide (4 ≤ FastDegrees.boardDegree board vertex)
  high.any fun first => high.any fun second => adjacent board first second

def deficient (board : Board) : List Nat :=
  (List.range board.size).filter fun vertex =>
    decide (FastDegrees.boardDegree board vertex < required vertex)

def splitAt (board : Board) (pivot after : Nat) (long : Bool := true) :
    Option (Action Board (Nat → Nat) × Nat) :=
  if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
    some (.split (guardedChildren true board pivot long), after)
  else none

def branch (word : Nat → Nat) (board : Board) (cursor : Cursor) (long : Bool := true) :
    Option (Action Board (Nat → Nat) × Nat) :=
  if highPair board then some (.split [], cursor.encode)
  else
    let choices := deficient board
    let ranked := pivotRank word cursor.pivotBit choices.length
    match choices[ranked.1]? with
    | none => none
    | some pivot => splitAt board pivot ({cursor with pivotBit := ranked.2}.encode) long

def decode (pivotWord referenceWord : Nat → Nat) (board : Board) (position offset : Nat) :
    Option (Action Board (Nat → Nat) × Nat) :=
  let cursor := Cursor.decode offset
  match varint referenceWord 10 (cursor.referenceByte + 2) with
  | none => none
  | some (delta, afterDelta) =>
      if position = cursor.previousReference + delta then
        (reference referenceWord position afterDelta).map fun earlier =>
          (.reuse earlier.source (image earlier.permutation),
            (Cursor.mk cursor.pivotBit (earlier.nextByte - 2) position).encode)
      else branch pivotWord board cursor

def program (retain : Nat → Bool) (pivotWord referenceWord : Nat → Nat) :
    Program Board (Nat → Nat) :=
  ⟨18, retain, decode pivotWord referenceWord, validCopy⟩

private theorem splitAt_shape {board : Board} {pivot offset after : Nat}
    {children : List Board}
    (checked : splitAt board pivot offset = some (.split children, after)) :
    pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
      children = guardedChildren true board pivot := by
  unfold splitAt at checked
  split at checked
  next ready =>
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact ⟨ready.1, ready.2, equal.symm⟩
  next => cases checked

private theorem branch_shape {word : Nat → Nat} {board : Board} {cursor : Cursor}
    {children : List Board} {after : Nat}
    (checked : branch word board cursor = some (.split children, after)) :
    (highPair board = true ∧ children = []) ∨
      ∃ pivot, pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
        children = guardedChildren true board pivot := by
  by_cases high : highPair board = true
  · rw [branch, if_pos high] at checked
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact Or.inl ⟨high, equal.symm⟩
  · rw [branch, if_neg high] at checked
    let choices := deficient board
    let ranked := pivotRank word cursor.pivotBit choices.length
    change (match choices[ranked.1]? with
      | none => none
      | some pivot => splitAt board pivot ({cursor with pivotBit := ranked.2}.encode)) =
        some (.split children, after) at checked
    cases selected : choices[ranked.1]? with
    | none => rw [selected] at checked; cases checked
    | some pivot =>
      rw [selected] at checked
      exact Or.inr ⟨pivot, splitAt_shape checked⟩

private theorem decode_split {pivotWord referenceWord : Nat → Nat} {board : Board}
    {position offset after : Nat} {children : List Board}
    (checked : decode pivotWord referenceWord board position offset =
      some (.split children, after)) :
    branch pivotWord board (Cursor.decode offset) = some (.split children, after) := by
  let cursor := Cursor.decode offset
  cases tag : varint referenceWord 10 (cursor.referenceByte + 2) with
  | none =>
    simp only [decode, cursor, tag] at checked
  | some entry =>
    obtain ⟨delta, afterDelta⟩ := entry
    change (match varint referenceWord 10 (cursor.referenceByte + 2) with
      | none => none
      | some (delta, next) =>
          if position = cursor.previousReference + delta then
            (reference referenceWord position next).map fun earlier =>
              (.reuse earlier.source (image earlier.permutation),
                (Cursor.mk cursor.pivotBit (earlier.nextByte - 2) position).encode)
          else branch pivotWord board cursor) = some (.split children, after) at checked
    rw [tag] at checked
    by_cases reused : position = cursor.previousReference + delta
    · rw [if_pos reused] at checked
      cases old : reference referenceWord position afterDelta with
      | none => rw [old] at checked; cases checked
      | some previous =>
        rw [old] at checked
        have impossible := congrArg Prod.fst (Option.some.inj checked)
        cases impossible
    · rw [if_neg reused] at checked
      exact checked

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem highPair_impossible (world : World G a b true) {board : Board}
    (closed : highPair board = true) : ¬ Nonempty (Placement G.Adj a b board) := by
  let high := (List.range board.size).filter fun vertex =>
    decide (4 ≤ count (adjacent board vertex) board.size)
  simp only [highPair, FastDegrees.boardDegree_eq] at closed
  change high.any (fun first => high.any fun second => adjacent board first second) = true at closed
  obtain ⟨first, firstMember, rest⟩ := List.any_eq_true.mp closed
  obtain ⟨second, secondMember, edge⟩ := List.any_eq_true.mp rest
  obtain ⟨firstRange, firstHigh⟩ := List.mem_filter.mp firstMember
  obtain ⟨secondRange, secondHigh⟩ := List.mem_filter.mp secondMember
  intro actual
  exact (world_rules world).high board first second actual rfl
    (List.mem_range.mp firstRange) (List.mem_range.mp secondRange) edge
    (of_decide_eq_true firstHigh) (of_decide_eq_true secondHigh)

theorem decode_preserved (pivotWord referenceWord : Nat → Nat)
    (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
    (stable : Stable board)
    (checked : decode pivotWord referenceWord board position offset =
      some (.split children, after)) :
    ∀ child ∈ children, Stable child := by
  rcases branch_shape (decode_split checked) with ⟨_, rfl⟩ |
    ⟨pivot, inside, _, rfl⟩
  · intro child absent
    exact (List.not_mem_nil absent).elim
  · intro child member
    have preserved := guardedChildren_preserve stable.2 stable.1 inside member
    exact ⟨preserved.1, preserved.2.1⟩

theorem decode_covered (world : World G a b true) (apart : ¬ G.Adj a b)
    (pivotWord referenceWord : Nat → Nat)
    (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
    (stable : Stable board)
    (checked : decode pivotWord referenceWord board position offset =
      some (.split children, after))
    (actual : Nonempty (Placement G.Adj a b board)) :
    ∃ child ∈ children, Nonempty (Placement G.Adj a b child) := by
  rcases branch_shape (decode_split checked) with ⟨closed, _⟩ |
    ⟨pivot, inside, ready, rfl⟩
  · exact (highPair_impossible world closed actual).elim
  · obtain ⟨placement⟩ := actual
    exact placement.guarded_children world apart stable.2 pivot inside ready

theorem check_impossible (world : World G a b true) (apart : ¬ G.Adj a b)
    (retain : Nat → Bool) (pivotWord referenceWord : Nat → Nat)
    (fuel : Nat) (root : Board) (nodes finalOffset : Nat) (stable : Stable root)
    (checked : (program retain pivotWord referenceWord).check fuel root nodes finalOffset = true) :
    ¬ Nonempty (Placement G.Adj a b root) := by
  have copied (old next : Board) (image : Nat → Nat)
      (accepted : validCopy old next image = true)
      (actual : Nonempty (Placement G.Adj a b next)) : Nonempty (Placement G.Adj a b old) := by
    obtain ⟨placement⟩ := actual
    exact ⟨placement.ofCopy image accepted⟩
  exact (program retain pivotWord referenceWord).check_sound_on
    (fun board => Nonempty (Placement G.Adj a b board)) Stable
    (decode_preserved pivotWord referenceWord)
    (decode_covered world apart pivotWord referenceWord) copied
    fuel root nodes finalOffset stable checked

end W402.ConcreteMemo

/- Positive embeddings may exchange the two marked vertices if the graph hypotheses are symmetric in them. -/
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

/- Verify every positive edge of a finite graph by enumerating the set bits in its rows. -/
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

/- Check a finite vertex injection with one seen-bit test per label. The original
positive-copy proposition follows from this check and the sparse edge scan. -/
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

/- Marks may exchange roles in a verified positive copy. The current board supplies the permutation size. -/
namespace W402.OrientedMemo
open SimpleGraph W402.GrowthProgram W402.MemoProof W402.PackedMemo
open W402.ConcreteMemo (Stable highPair highPair_impossible deficient branch splitAt)

def readReference (word : Nat → Nat) (size position afterDelta : Nat) : Option Reference := do
  let (distance, afterDistance) ← varint word 10 afterDelta
  let (orientedRank, afterRank) ← varint word 10 afterDistance
  if size > 21 then none else do
    let packed ← permutation size (orientedRank / 2)
    let remapped := if orientedRank % 2 = 1 then packed - 31 else packed
    pure ⟨position-distance, remapped, afterRank⟩

def orientedDecode (includeLong : Nat → Bool) (pivotWord referenceWord : Nat → Nat) (board : Board) (position offset : Nat) :
    Option (Action Board (Nat → Nat) × Nat) :=
  let cursor := Cursor.decode offset
  match varint referenceWord 10 (cursor.referenceByte + 2) with
  | none => none
  | some (delta, afterDelta) =>
      if position = cursor.previousReference + delta then
        (readReference referenceWord board.size position afterDelta).map fun earlier =>
          (.reuse earlier.source (image earlier.permutation),
            (Cursor.mk cursor.pivotBit (earlier.nextByte - 2) position).encode)
      else branch pivotWord board cursor (includeLong position)

def orientedProgram (retain includeLong : Nat → Bool) (pivotWord referenceWord : Nat → Nat) :
    Program Board (Nat → Nat) :=
  ⟨18, retain, orientedDecode includeLong pivotWord referenceWord, sparseEither⟩

private theorem splitAt_shape {long : Bool} {board : Board} {pivot offset after : Nat}
    {children : List Board}
    (checked : splitAt board pivot offset long = some (.split children, after)) :
    pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
      children = guardedChildren true board pivot long := by
  unfold splitAt at checked
  split at checked
  next ready =>
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact ⟨ready.1, ready.2, equal.symm⟩
  next => cases checked

private theorem branch_shape {long : Bool} {word : Nat → Nat} {board : Board} {cursor : Cursor}
    {children : List Board} {after : Nat}
    (checked : branch word board cursor long = some (.split children, after)) :
    (highPair board = true ∧ children = []) ∨
      ∃ pivot, pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
        children = guardedChildren true board pivot long := by
  by_cases high : highPair board = true
  · rw [branch, if_pos high] at checked
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact Or.inl ⟨high, equal.symm⟩
  · rw [branch, if_neg high] at checked
    let choices := deficient board
    let ranked := pivotRank word cursor.pivotBit choices.length
    change (match choices[ranked.1]? with
      | none => none
      | some pivot => splitAt board pivot ({cursor with pivotBit := ranked.2}.encode) long) =
        some (.split children, after) at checked
    cases selected : choices[ranked.1]? with
    | none => rw [selected] at checked; cases checked
    | some pivot =>
      rw [selected] at checked
      exact Or.inr ⟨pivot, splitAt_shape checked⟩

private theorem decode_split {includeLong : Nat → Bool} {pivotWord referenceWord : Nat → Nat} {board : Board}
    {position offset after : Nat} {children : List Board}
    (checked : orientedDecode includeLong pivotWord referenceWord board position offset =
      some (.split children, after)) :
    branch pivotWord board (Cursor.decode offset) (includeLong position) = some (.split children, after) := by
  let cursor := Cursor.decode offset
  cases tag : varint referenceWord 10 (cursor.referenceByte + 2) with
  | none =>
    simp only [orientedDecode, cursor, tag] at checked
  | some entry =>
    obtain ⟨delta, afterDelta⟩ := entry
    change (match varint referenceWord 10 (cursor.referenceByte + 2) with
      | none => none
      | some (delta, next) =>
          if position = cursor.previousReference + delta then
            (readReference referenceWord board.size position next).map fun earlier =>
              (.reuse earlier.source (image earlier.permutation),
                (Cursor.mk cursor.pivotBit (earlier.nextByte - 2) position).encode)
          else branch pivotWord board cursor (includeLong position)) = some (.split children, after) at checked
    rw [tag] at checked
    by_cases reused : position = cursor.previousReference + delta
    · rw [if_pos reused] at checked
      cases old : readReference referenceWord board.size position afterDelta with
      | none => rw [old] at checked; cases checked
      | some previous =>
        rw [old] at checked
        have impossible := congrArg Prod.fst (Option.some.inj checked)
        cases impossible
    · rw [if_neg reused] at checked
      exact checked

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

theorem decode_preserved (includeLong : Nat → Bool) (pivotWord referenceWord : Nat → Nat)
    (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
    (stable : Stable board)
    (checked : orientedDecode includeLong pivotWord referenceWord board position offset =
      some (.split children, after)) :
    ∀ child ∈ children, Stable child := by
  rcases branch_shape (decode_split checked) with ⟨_, rfl⟩ |
    ⟨pivot, inside, _, rfl⟩
  · intro child absent
    exact (List.not_mem_nil absent).elim
  · intro child member
    have preserved := guardedChildren_preserve stable.2 stable.1 inside member
    exact ⟨preserved.1, preserved.2.1⟩

theorem decode_covered (includeLong : Nat → Bool) (world : World G a b true) (apart : ¬ G.Adj a b)
    (pivotWord referenceWord : Nat → Nat)
    (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
    (stable : Stable board)
    (checked : orientedDecode includeLong pivotWord referenceWord board position offset =
      some (.split children, after))
    (actual : Nonempty (Placement G.Adj a b board)) :
    ∃ child ∈ children, Nonempty (Placement G.Adj a b child) := by
  rcases branch_shape (decode_split checked) with ⟨closed, _⟩ |
    ⟨pivot, inside, ready, rfl⟩
  · exact (highPair_impossible world closed actual).elim
  · obtain ⟨placement⟩ := actual
    exact placement.guarded_children world apart stable.2 pivot inside ready (includeLong position)

theorem check_impossible (world : World G a b true) (apart : ¬ G.Adj a b)
    (retain includeLong : Nat → Bool) (pivotWord referenceWord : Nat → Nat)
    (fuel : Nat) (root : Board) (nodes finalOffset : Nat) (stable : Stable root)
    (checked : (orientedProgram retain includeLong pivotWord referenceWord).check fuel root nodes finalOffset = true) :
    ¬ Nonempty (Placement G.Adj a b root) := by
  let real (board : Board) :=
    Nonempty (Placement G.Adj a b board) ∨ Nonempty (Placement G.Adj b a board)
  have covered (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
      (valid : Stable board)
      (decoded : orientedDecode includeLong pivotWord referenceWord board position offset = some (.split children, after))
      (actual : real board) : ∃ child ∈ children, real child := by
    rcases actual with forward | reverse
    · obtain ⟨child, member, placed⟩ := decode_covered includeLong world apart pivotWord referenceWord board
        position offset children after valid decoded forward
      exact ⟨child, member, Or.inl placed⟩
    · obtain ⟨child, member, placed⟩ := decode_covered includeLong (exchange_world world) (fun e => apart e.symm)
        pivotWord referenceWord board position offset children after valid decoded reverse
      exact ⟨child, member, Or.inr placed⟩
  have copied (old next : Board) (image : Nat → Nat) (ok : sparseEither old next image = true)
      (actual : real next) : real old := by
    have original := sparseEither_sound old next image ok
    rcases actual with ⟨placement⟩ | ⟨placement⟩
    · exact placement.eitherCopy image original
    · exact (placement.eitherCopy image original).symm
  have absent := (orientedProgram retain includeLong pivotWord referenceWord).check_sound_on real Stable
    (decode_preserved includeLong pivotWord referenceWord) covered copied fuel root nodes finalOffset stable checked
  exact fun actual => absent (Or.inl actual)

end W402.OrientedMemo

namespace W402.MemoData

def chunkBytes : Nat := 1024
def nodeCount : Nat := 115300
def referenceCount : Nat := 10138
def pivotBytes : Nat := 38221
def referenceBytes : Nat := 69387

noncomputable def pivotWord (index : Nat) : Nat :=
  if index < 38 then
    if index < 19 then
      if index < 9 then
        if index < 4 then
          if index < 2 then
            if index < 1 then
              0x01800c0e038ff0e82cd82bb9ec0e921f75bf4b10091814a00e0478b6c64c2dbe761661180b84007f165526190f0038100189fbfdb6c77fa1a22444403c103e6d3e68e014016a015c105a8536a32e237187e2fa1e0ef6db59a4df38db0e31c1b038ef76e85977cc6a5a8176cb21524012c535004d0041ae51a50a50c39a900c65a14240dc0d86e721021224855fa16eb8b62432480805c350048d72405396d662313d6608e00d8607f81519be187231d8762f98001c9e737d092ba8440c3964c0777013fed145566b05ab700c34ef0906a14ca000c80080001d804a201800d20819c18507178492ca2490bc01630d87e3df5c0270c1a4d85fb6c1dc637709efbc8c3bfe3dbd2d88181c7b888000451020600e607038222002214e90281e7870e000700660219999ab0a18266b99ad666077077091833b56c920e4044c36701242a22b5bb06c1e82082d927c8ae9090030544d1244b378672284134014d385d4804ebb496c2cc8dcd523b6db0e7ff1fbde490ca8b829a40169b8c4674130010c345a400c0ac574e1b6200500d263c0145bfb6ae2460061b396643496db6e6b5a0599def3785736716fb881e7b77be8db42dda2923ba81e373d32a9529b6424f61761b339bef7ebbfe30a265697b3a2db9bfbe762ba15d806668c813fed2000a044b0512329b988637a5adb2f6a49ef6dfcb24b83ba5dab783818a36dec9c7d27fbb6ee6e3af67dde758f2b01fb1bfadbf21b6cddc26923b0a43a1f7d0c22f8f59feceee14a5a92ef2f838c785ff6d111100603e95161c4246ce4040c82e34e0307280346a02d951cb3eb1149c15b4102d2b47e411f4d6c014814dbe8dcbe4987486cc70171bd8cffa07dbe7d33820b69b01268b4ec6c0d2a2d023a40a0ecc0b06208c0fedd75ef4de78da59129848b5cb05b687b5555547f475fbc598dddc812480600f080be45c3033dddf5c699f3bdd873bb5481db57433b6db6db7e20800b691762981324912269a4940041140a25cc01bf77dd775ab3cee593604fffba072c3b34747c6ce38ffc7fde14f7877df23522b5a056c091d72b0de62baddaeba1e886e16adeaf6db7ff0200495f8f82f7e0a6fadf57ed1f4336a26b439f86c362e6406d891dafb6c4968c25db7d04e01ffde08c7d1c56888205dd6166612da118224608d86a00d9f0e1fa002219889080ce0cb9cbdf178522000079d2a667081d3b6fa8aff356866f3c7d0c10d3111e146ecad30aeee3bbd006c07d81b6b86171dc5dc70f05c22221c0b877702ecea81ba1e4ba20c000694180090910bcba12330a00f19001000828f9c1437f7654000401df6a072fc6cd00584e1c12403d232563480324d0209680e003b90080ce41f6a3b81d10f6ed63f01282e764a5e24e0c91bad5c9d2488f6817458808e023bb877184691e00446000881228011300ee0000
            else
              0xefbf0940bba4505f6cdc007000abec82ffb7d75cbc8b6d22eaeed4217edc2badbf57ddefc67df7efb5b9b77ff3beb6ddad0d37600b039b6d36c376b00815b8da6eba0016e6da0c37639306db75d93095984e21801c73b8dfe10346b33ff9c9e5118004462805a00848c4442e45531ccd2b50c818842e8028005d481182f42cd2fcfb0e08fef66b72d689d840ca1407118684b971d0a9115020056326c087bb48052638073389d78279cdc8a90188645418cc81dd02d1c00acad30d37302a9104745a1800188dc4815e788833634b252b6238307e56175a0da2d2492a9a6ba8926da56cb3c8875800005196092c04c66f4cf904517e86a00ced02f9521a71ca17121599b3581a4da21bf4b418f5cc0984a4007d20c86a7498891142012c96f2a98d48240c7f8663f6c417f42a4381aca2f62599f409916f400896c9706802930d0387d78756d11e75bffed5b5aca5a2b6ea05d3edbfa7d122a72499eadd0c36f56fdadc1dd79ed1dbed5d25fec7341aec36dff737ba3eb7f11f311f491c686502f68a3fa8456fe1b0787468655369a69b62a6e3b5ca11925b62275945b1cd24b68b64b3c030d76c00b993c7a471c1b0ca06054780eba9080fc0074c0106c398300600048a59da002937680080350446dc682000f002c96dfd7493c020824b0380e32c152943c00a0011ab6dac002e1b17284c224974d7123837b0bac0058a8d41fb5ada8965c2b72d800a33798b4c945b6c106b75b6db68b6d1b5bf5b5ccf68e5b680044a611b79493c16db4092111b6db0db59a64d9d16d745b6db6db6b124918db6aa4e569c9b3b6d76fb69fffbf8c036bec3a6dc6cf35db6b87db6daecdda1780240c497b6850280d0005db0c0080013c1cc6c06b80e071b7c1b8030b92020a2d818186000030c301bfdf0030d9ffc3060cc0071fc459ed25e6edb67d40a2862580412370831d6649636db6ec1b61ecd5eaee100b1936b1150209192496d93256b4bb3d6e049cb61b5d68db66cee6e6db6776776d712379b6ff7c771a1ff9e9b47dab1b80fbed1b4329248e38f284888862223a09b64a4983e9f2aa499ff1b6fe1ddc5cecdf607b0fe1fc8ef0eef2456d44c961a00d4222456d5b6d2da35aff388b70c18186f40798410d369c28884b15a2b9fbc12f56efabeffa87e0822828000a09a32c48d841035406c460bc821a304222d8e6c00168e3a5aec39f83f2b1ec6b780e942da1291600e682b96949b7952c18e081a92576550b1252c4a28a8a96c682305b15ef4d2481903d05884345b6b23625ec4e5b6d8c9a833654e04ef985bf910ac2145d40a78039cdba4f000246c71b436c870075602901b1f380371f7e03d1a4e6c3c0e271c3dab659236d5327b306a369542b9757e494ab652c92cb49843934006db6c76d827b7ffcb859adac707ad096dc34970050419b7842202
          else
            if index < 3 then
              0x8aa8a259651111771c08cbd17805e83c9252d8c4440c82aae02eb940964822b430001d81f1b6d91c375b248d2a8aa96cb2b45b6d076b73140145908aeda369b082890489718638b4811f51ff9b4cdcdb618603edf8c00a2f3f49c6006e7a95fa001620a4b1053ab825504410060958863315d10e308db6c6d48ec00424cb1d924b65807303c241a2d24b401aea00b86008b32991b82186d851071c8da5a903161a7674411b885a2d0dc236092bfe1c7bb041b99049220230dda1db463303206f649a087090ce240d048cd798c2802d86d225a2e0230c31b5ba2a36d60070238bb8b5d830a35b86dfd1fdd6038fbbb88eec2390160029b6bf8a009018809abedb9bdfed212c24739bc1878c20e00c0066c11eb1aedf60deb70110b331b5000c4038e5752a64b74c80080a8251c221a0c15a215a0ddb49249aca4c8e324905194d024a146e33c7a80068a49b0da00a432171c92a644a33ca1d6126eb0284eb81a49b61a20c78fecb25d824120028aa490a2a790836b8e3f5e37e9700b4260557161cdd2605f278aea4394e86ecdb0da3605f6dc038edb4012dd6da2d006db203ec41c0070244469a0206b10c60c49a498449923cad6db6d03150200c016cb15b69804203676db4012d8f9d18055af720801c02c3f233bbfb9edd70443088ffd512b3aa249035ba6d94852d92492201000840a4484062c94201b1001011931403054809012dc544a2924496437d1aeb75d36d769e6a983d50c06a8f29fe970e06dac07eeefb6fddd72e677fa6240b9a79274d774892db4651ebb6dfdf710bd04994125aa4a45dcf12702fbcbf924bb2d6cfb7bf67bd5f5f677e3bbe119cd5b60050c0a0482004da09061b0da123ce54530d8ccc6808c1e9af1d0a6018685fc0502859831041c818206185a00b6003a0c0a28058901d012e060c0a1730fe0903c7db2c18056304a946b082489396626081e0e434b2cf1b1f07932060aefca3d46065144341c744846c504d7b34da4c0a3602ab722b0cfc76bc049c524494285a8171a8d186dc81d2946d4138c92c6281a1458246dba06288d280a3946d18cf0d4412042ca1d1246e3b1a45caedaf371c9c1b60351042643fe4018fac3e3e919f424924915b148d2ad4504c8502c0124f3d50cb0012c00806db693c4865c6c3e043ae368a0904300332000086c62566c0270400011131852c01810400c5ba1275bb6b413b9bca0da9bbf73097bde1f79c7645603cc68f96ecb1a72987277a2071b8e1c78879a01896c96db6b0018c427522db4215bdb0d924e5b65d6d927e30546d22001236c804808119213941874033081101535080e06e301a16061871b0db649494888646d1bb2375e71d15c99c35b0cc0186f1400386014492594ed21b61a95d75d6d24ff6ff6db61066184a6ddae26fbd7d83c540b30b06b3212500b5b5da41
            else
              0xa9230d4187961ccb7c0b84b000cb628f5b0100d40764f455908c01c46512ed36a2b8f6d2d32ca26b9e78312524508ed8d6f599d406cdeee40de67fdaffbb6cf96f50f56357ff819c18ad8ae36db01cffb7db8cdf5f91bdeff478dbe702803774a189719806eeacfb9b8220edfad67f4bb6c2efd2fb64d5e1a4c38809af43f000800398702db6fc481e8157f7780a4f220c1c40944023b8811aad58855011d44802ad1c3d09221de22201a39ad91144332364e9601b50d849071b8000c3d50620ae5a0c421b89b29d48600062b6b0546102324068511281b6f474000361b6c1c8223452cd6c9283400100a064b011371a50b092b608f02f0b7441acdffa0248024884b6464016da049009a2c0495c8e691b40550216480ad8310071b2194dd01c96d976c0192824a01a8192044c11438d2120b65c418e9070485c16b8a812975c96d22469e915a360400602c192aa0b2ae76d4309b3885c369a0db6df6db22cc91a142122012481c8e47699266b2125744a24b6596c8d8806d2800201c4a25640e370d948ad079d2e2924b6592a4f5336db6df53440f090505481ca6c96c95a49d8d498ca64d2a966a643918b6144a213c4dd2e388b5013db80018a851a05070271e35c8e8409260013844410ae0b20b0166090536882e331db08269b634c8eda30a267a1082628a850f36df60661c2c849a2102d34c82d4886930d80ecba34a3549865bb146a5707902156b6c528b662a2955b20824124572ff5b8ddfe36d07125ca20c75165b10086222dab1b134ac5245b033290494a412276da9e1019a5292ae546dc415b62153616f08801c60a8fe0d8046e375b8dd35ab271530d832200492681c82308499594bc40b17da22824b4e39c43880e94692000db49b4a3918c9269b101d92490db5a6f0ad4120e569257071b001a82048892496c058ad783d5ec190f7c1b54455d56495fd27cd01b46d9b706854ee192cc10e1b482761b3433161c2e024441a4ec6f198034104724924f268d6ea924bc92dd564680e21841708a9075403c905028c10555059e56484aae996dae5b869661270fc1a1a50c0ff894e55be8cd1060c0120b64192b6f4061071c6c8182d4b431aeb63828b43100b0482cc04220b6e974b4bfa8060044924150c24d67937b226a2d942cf04910928086c6cb1c93da2c1acf3497e56252e37684042249134921861004190526a711601300128011045a0010165d54049a9412800c10a4500402a2db685838a3d1c0e542824a64ac7157601468802d9056c126d8002e4184a929904ae35ea147857aed863db8dec34d92424aec8dba4080048b64a1923151a127116510a818039c52a345150db1b5c548859c4417000176808a190780b6d36c02db6dd65db6c36db6d0a6dd6e036392ba210608c0300fc72788c780064204462c90284058db16c02016
        else
          if index < 6 then
            if index < 5 then
              0x1300124212001b4096a18e109a59020961100c6a008a4500142a00241b103048000a8360aa6918104d50d36d4eab75a01a2926d26da0542d0081b5d964126db29240e44223da06a00031685d146e5d5b424ba0b9c3eb38e361ace48db4f00f3949376fd6b796722492b9c4bbdd37e08c26553a9e76edbffde1c03fbe01b10fed0dc800c361b6d801d7580fbc0db50ca5405448add96ea7554b625220bb6a02586c9206288cb01a11b2a2001a8a24a2a48f42a0149240d29a01925b42170441d08182e20e3b024220170aa8080402b820f6808534402409108074864db24c7041c6b9514e37288ba3248e49188a0a03908006351e0605191001b3480e472100932440422c0241b68019849a495807026a08824d40284048309d490a91ad3cb2023aed90424d932d2386486dda5597e9bc10d2c16d2c24adb50ac12524020cb12c8d82620c481b91d81c01b6edc71cfb7181f436dc80155c44eca960142100916b2684b1c0514b11da2ece0b1eda10310293c01590ebcdb7953f22d9db6d175d5b19e1b0443c1e02a2c3d8362b01fcff77809a7db6f80e8001e03ed8a11d67b695e68b108479875c8c3806968a08a2d124936d34a32f974a41068000a5471c882a0a24e70304f38c8840900428002014c2369480522310015bb23724081180480da040b006dd169248b420268833008c281800c01438d086988321c8151218e36dd0804114c91811022c0241b680198483492b2800844bb2720e44c5860204904906d252a4924100d86d892cb6d120b253aea059b6d8011bb0a64a0c06de7436ef9306dcf25e27ddc49a5b245b643608b051b616db6dc3122db75ac516db640bac4921c0e1b6a28986800336235dfbfb68d56ecb3fab6beac04fa4c0bd62c2dd408436f2510a9449249428330014821b61450232432991801e79b71ab59383b5699db68198006273b86186d6db341b6db0a0408d0db612c8550dd0488eb900095125c4d9889895a00bb5d81a6bcda6020001181544120a97100030483446a84a5c63b05362cb357608bb6bb6e698cde478f5a201b2001848365a4db92d01d1644a39036010c97031480db9452cbd016480dc20bb22442d8034394d91a49d911a0678412daff39e0c3e069382241628d5a4cb159355185004165658c1341c1c2198dedb410e4b2d8de90520a8b14b8d801c304ac06200859b36c521b9ab82d30120519e1851a410256503d0521ed2a12620242250db8044d8755c19000030d40c0a0001a32d98461c0d8a17c47124c085838b0d1b8246a2426db241994a24700803419a62315334903685ba4a0c4a40bc93cb1edb6a2dd68da831eb00d9f793c35b575774b28e2550cae96a8a3aad492492b854912bf428ffbfdbeb4fa6c4daebfff6fb0d3491c13b7887000649205a80b5a59a9260869702892564494d80182224
            else
              0x00516da4a6da2e8658a00600862d0d384469cc42a6b7ae4602ccfe383c1301b00171b0e34005024d860d6a70017a381c02650db6007038a0336b00181a8a06176d383001c02d00038b034fc703a86d8ac15c5c06b8903c620628d0b4cb106684a8154b9059d1ad44ca04881129b682d10714716202701066104358ad1043696e90cd249c03a42802858028223c01919001d1250e172396badb6dd64524b45173b5120205c9257193368ee44932d51410436a2eaa0016b588d90024480168166c95144926cabd0c20016db80a95b5275b6455aa4a302b6f6c8502aadab76cd9810914d74983180ff96b4bb6d20b6d540b629c482e36c42490a137036e841035c35324190c369030c1c86c0848c49224c102c92d0341a54da4d248016a92c96eb2c91244b002a64884a9c2505512360b05b65a6dbea90a0a490b5281e140c1d404db11a02aada8eb815a86834a92936961b46c69b6a3248620c602eb6da65a44d0f21860099cca4d09411085ae26c5b562e550162e095db4cbdb8edaf2f33be50011516f3f412d942bb6cdb7b2c502f15d86da4edfe1880d48fc01fc924c9278262296705ceb88947416daa9960892a624d5a9d91e79122db6a48629326de6801c00a302ead56cc654152da2936c549425e791a29321809a96d6e86838cc64b767b61c856c8609fdcbf1d80d986cc5a1ca1472a45d8a65e736de67fab10477e8ac00c0e050028b36323104a00c1240b383bbb21d761d4d4a55b5f838dd5bedf63f093f8dc57f0ee3c58202881cd32001be5390581e17e8802637c21d6010037825f0ff2239fa1f8777707b208b493684d1ec88225c0802f2ef8c80504858248b6db33605ae0b55b5b6d8183cc0a2da3582b00c037806034c9250110c3a9048280016d4cb6be5841b0aae45e5b6e5a036f904924911c9223245029100248ada480240e4804118c7fba0a9d881d874e00198e2c09c410e8e82db6bd82072e8b21b606b486dd804b6da1b32c90049142448104976d00e152c72c718290800001724d00aa88214042d693c08cdd6668022b0c0a8896d120a40408380d66d36d492500822480524083528e456495ca2cd96d1300c2a9a4c45200c495896384d29ba89b52de326333782c070ae2e71cb01f0002916ecb3248868f6d30e1d2420f09044854a409c8a640612e21920c461b7640e879bb46120b000051b61704968465923d0728031a1b715b6db482032c6db571c9168e3addd5372405c86dd4d629924b20b996e5869ac1b5b6df97f81ffa8ec2e56c5b052f0a16a6d1049c1cadd7865b48b3ba4aa75810bf828080402817c0c26854910abadb61399b71529b620a244e4214a1462048c559d9c493384ada793fdda6b58ccdbf1e9bc711d36d16aad28ab4f35ba3429905f450b6591d09b0d97240cb9225134c37abad15864b6031db6c026
          else
            if index < 7 then
              0x00c16d80392266452496eb106125186edb40ae89582d496081c35aa49a4aa0da69240209422688d12c0adb822b45798bb5d951431a28a490e92589249249696486d36a13650103f0a19499291756a2f8d28ac55150ebaa23c004812b5493493669e8a243473497cd2660052c829489900960a92451b09212a69391329349010b44c8d4d80d3df03764ee4fbe805e6786e41826807246dd72476a49a40b00491b8aeb74cdb24adb6de949a5498e41241960911c42613800b15ae229824b14b9e92ab32c94cadb25dad334d476c5d50fadb6dd2ca6ed49356edb44806e8658824181811184915b52bb4ec7075b6db6686eb8eb4b59b01b9406683e1c2181c31402c75b6ed64e49b7914c65a4c2db6dd526a0f75bad52dbf6b2b552db236dd980895da0020df61f6e237c0492506492710a2556b185cacd24892596104a24920020000a82b80c99b00c1723ebb799efb0dea8d928135ff7bffadf6a6a5aad96d5b6b8884db59b7fb61c699b00061b6c36fb71bedfe180cdbb4340120001ecd36df49404090309e1880ccc00018846a10724402cc00d8025b4446cd64bf544920a13003801259491f424420124924876436510c2049294b2db071b29c22036e1745114146c9b00ab89d202d28049e00200e0504362b7a88814041c9383a00b250a90c472304000928f90012a4ad8b92db6f51451c807189759199248482045248da0403190725604444a3512b12ca2ac08504722521325b606ed6e36dc6c5b6e524d12d2393c901964525b521adb7a808960c2d389f182950d0e12221216d97495990aa4d1369489802054a56514a950c52049202a943202480e8a591040c504b0ebadd09549869491a75b5921278e0924a20b2d16cba191208adb6d34c75052a469841b24b6da85c4ae249246930b6db8a8603ae256b84d2dc8dd92baf68db02449538902d942534cb5c478142810d5ac39bb5b71b61349badd8d0720034cb6d24130c8a26e38cb71c6cda2ba29b86133089db3ab7d6ed8a7aada62127526c44c571b09b2f36e0149124941310a401369ba490948a044aa9704b084b6a370b85c29ca5eda488c0150a40c49207008c015000602db01801a1c8500d4882a48a110e848371406400161809d1662322182e4ae875b2f368dd06ba8028163b4502d305a3f445a476041684081124641820121917361a941ae30c925965b8a6969da58915084b5424b4a49c464814b01b03b6db6d2494aaa8954db6f38c2805248e0a0094000984451185b2d8b6d90b080aa9154db7a0db62d6fa4924924824b260369240048038301740341549341cb5a52a4dc692954e42007206c405b2484a436986d6092338158cd920115bb5a048243b6d21be00f41700e30e2a94148240942ed0ab69b8c20105cda6c56d5a2d12516492489ea259648a4b64ae3738d2ae269256d
            else
              if index < 8 then
                0x4a4400428c815d822370c34a626e48dd7b66d456cb297a59224ddad484390bd2d8c0c6ab4258d469a2a0a8d145a361586de135b420967fb6ec512286806ed6e84a0aa10bab900c30b2848954d34c810b3449128d54b3c02cf6da6d2d51aa480629600aec764036e331b6e0a1039b6d24caa55ca451ecdeceb71d559d9d75805e7624e296db5b79377400e8f0fce797fedf9e946d0103efde62712725ba48d40d308082a2848060486c20b004801c2d6211b8c7e1e0ac549060f3cbfbdfaad259ac2dc96db7c46ca25517a096f702754271240bc5e6d86d86f36cbc1b6d86f36dfec93edbc8b54da58bad176db6f725fab9c9df5ce29f7aeef5b7a1eeaeffeef73c61649182719882460128b6456e096a8069168415b46c09d9771c5b3db33d8124524060181da0500c888c02b2d6586db84230001315d9a4200641b61b71380e30b8d22115c882155b6d000b69d92d6da44a85116102871ca8a700904b40026000024a114eb6f16ed406b48b744c34c5d813afa95d6e74096e00370ba2e6c9182be7b98adb4f336008ddac6d9804c6d44e223a945d2b91436aa00b8d029c36db6da48042299361813bfc58034db51b86d46596176d75f091c2c5bfefdf89b37033bf0be015d90122ac97736c35f192645b34b14012492d92c9ae92db6ff7b6926b6db6dd846f7bacafddd9dfd523d0a2916dd1a6532b64642e57597afdf007f611b46d0cdc23f379d6dbe8679a4945dee5e361c785b28b65d75da2adaecd8624f375f748cb2d2202a3503c45caad1a344133040de4d0cca21052002436d224924874922b6ab85d63b6ed363921b6727cba5f7f010124a491441503649052c9a41ee9244242049200937a6960d762eedb6db6a525680a9a05186234900036db5c80f85922ba6fff7f74edfda26110de7f817efde3bbe963aa1315cd00d0a9b8cac5b8046c5adc101ec0b6c9249b4da7b2436ead516db4056442da05c00d6d005ba64a6b668e5f6b271a17daf53221a61837004b6d568126d6882803316c8b5181203e3fe5ff36c82db6cc2ab35d68aeddc4bbf9f5ce2e1687b6c95d14530516dd80bb1449c8636f3ced70840179df0a1c7d92fcf4a122d52f1b6816df30868b48c01db1037ff6d9842ff1fe7c6fe6f02de50db0d1004406ab64150d46d5b5adb52b7335282482ebf7dc92dee7b6e008124aa42bdb3401127c6378389401c31c8e09860904490560c477f110edec926d24b57f6bad78388678c06bb0a93c8156b7aada2ed68c2b7deda36d98ad2a92eb49b5868175b68beaba0df99a2c088502dd7f9fff0fd75c3fd04fc1443c14a2233e1080c36e83c4382710190d011a20f77695454071639e2427bf42bbbbbbbbe4fdde15556248ad42801122b28847531a17b94bbac8000008100bcd950be4a0823600080042f7b6f149225051c5248db6e2
              else
                0x215250312490e4612464305920216917a0002a251089aa084006540a95400b32280204a14d536cc64180236c2a3321285a004de324014841155b6a7410204d28c86027219248248a6e05565a22d094416075b84012490096daa0923a560a480082db6d499206ca6950406030da090b4649512bb61015245435ac01b24173c91db51b68122d96da6907034ca8a02aa4d37135c724360c4029b20258209032c19104e0015a844200a82e4aab02340271e017823d401badb60421b7836e069869105174368379d6db19270428ad71c49b10391cd6d76d59638d790b7a6e58ab2d814235da9276b245d64145d2eb438e335b32e5630a3923d63563532cd94e2975b6c2f24024b2d7b719b5db2894015232d12402d380d3693243ee9b7a0031dda08080ae99914d7bf8b5b65e68dfc49a7c783804447703b8384b6b4928b3c9810374251216b621c054e08318261824705114924820565b259209240c152040486482da0c0ac800c08360112a9a90abb29244da725915d25b1a8e5809862be359aa818292c63cac06c804d502a808aa03424040d463228c9338a1449001209c005a282b0008201065b6de6086dbd4430071860496496c9249cd37247a6a48d4919872309216c96da8008268b06db0e46e36d182200dc71021cbc924920904926000443cf48bd4aac9220251015442088241280d49245969504452819428222204259200eb000128b0851248a0441240040adb6a4c3038c3b1cb1c32631495c16c20ab48aa016576e84ab3447d33b6a3a012492a32410a35241490018602484c50008096d00a775b690fdb1549ac955aa4a102890024182252d752d1278d8002005029a453b65b106a1b6daa5a000c051815ff4e38adb6da29176da2b0782d3c56b2b41264a0800b30056980432dbad9952c1851c78c800384b0e2368882b6d021f20c50144998320924900124b80c2481442aa11c449952040324b244b40d4a37249214540a46d1126cb48098c804c90411126d841001222a12852122180160300a836c9124a65b63cd3a9449415008c48404b900345498b80b8124254012692452c9036cc9000e98a4061b00160402ca005236d11b924920228175b91da1b653a4ae4c29480a9860d004791a700003249242078204c3a6486d821af2c810d9269c00a36052b80b5c74db6d44c96446128aa304056ab6db5294e310d36ab6db6bb6a8440049249a496a12494e81ba368c6adec8459192492404410c8234a3845b269868007f05de1f0380e06d8ff8654024ca6da6d16db58200f62a6d4380c0b30904924126d200204454400723901af6951ac115391e4f092480940d08e288c10c72a32a0e80b1096201361242001286a49a3d9b4bbb6472691d033f27476805403b400a3d95483628ab44b6cd6b2bca2c01c97e9a50aa89049101575b6a379b8e25
      else
        if index < 14 then
          if index < 11 then
            if index < 10 then
              0xff111d0f10a2519f0e74f2444449b043691a03a1a238fcbf17ea910f2400468221b6e0014fb724106800062ac801ce8980620800f3442a0082002a19646db7986d8815005a8c124061b00312da0cc0620c70646d82d02b120804021400136e40020c053829521040201008b20142a0c6608124924a82093880b5b8009001e000901c0969b492588c80229955212a69a8ab6ac509012525808206d42e0a940a3825555ad36948800309006244c60b25060054268da4924ad4aa3862a092255a48b0b82d555244c1aaab52295a545085495d529b71b9146637a2500b1031304490e24bc06024892500129100b226d5b6d6924d00d0cc2a410106e895ba8361c895c24af0b580def69fab921224d232640041874c104b8d0a01af320c808110b05054924964080000214149249340c6dfc10fd00842402b4934d88c305b19b0410e37b204a5b6c014124192c8e8cea20100082814101d5248249167aad2c05b40275282d906000d85252a8db0520a432db6a71db16da21c0dc8cb52491124e492481a75ba204916da0280359800940de0180058a88a481c07502cd4e8a0491b6a82416d1253b0b2256d00c16da0038332056432eda13480a3b6daedb44b28da51b5d21121a244a55abdb6c0d4006e8609869adbceb6ed6c13492443490942a931850090401210520416950000600000a2111b02cc00a420040006083309549a0aa489090dd40800824053261a0809b8d374c600010c8a930124e0d01b24d2c94dc65ba6414434d055060469251ab1b18430280c0a964275a412a8370a2c730a204826d0ab020a2da694a930b9152061a122481b64d26ac9aaa20c98032c14db26492126492da001450422211504d9b4ad80c4910592635c581997462126902400c91032b64b24934924941202bb2294ab814ad541340495b40180a536e575b180badbc0feda19111213b1476daa0204861ba920db6db451462300042dc2db2012d804824826d375b6f7eda524816c31db688240a08c8a2bb68868b4916db6d314824c2020d3b136816cb6a169755aa80705c7b6a22d70001e62902da05a548c0890381c924b4bb37438edb6d02db52cb2a03768040860ac60c9d9d7b216bd87f8783a925185408c08045446241318906640906d1065201c882c812949458ecb9e92a6c92832d06eb962843d28b6d84a002c2448dc2478178e827a4683f6db9349eed56428744d126db4310795cd1e0c0c28da8db6005032e027700b98c367cef5ff2ff53d1b43b6bff7779dde6344980a4a02a4186db16b74402aa0854a1b11bac4c04880c27288380092480014c6c80493493692352412492496d605164b6d040db6ab6f14490f48516d4954ab9b442187364c924888924862aadb49b24924924236d958e8031a2e142c81066c9018a130927926c25f0380c10db6f1b79848228a
            else
              0x5259621221144485b7219bcc7ef2200633dfbcd8e1f2187fc820959892492d9ca49249249248b4db692748491b16c698a014801b4894810280038f410c00496c42362b761d8005d964810c16aa9c15b82c7986dd8d862870a2d04010a0118b600ed099ac36ed8002190c66038b24900db8e10da0a402aa15ae81b3ac3b9370ab9c6032e4cd9ab36af8fbd1154c091b0e3c0e391b6e46143022006081e52112984a96c909556494900140a28c0016c3206dc02c92062590016d17088648c69b806d44c00c20c05036235db0db0cd01b5002600556814a96db72806d70002668296a2a0964924a04b640415a48124bb5c52592c92caa5b25b15cb6d96d6dbb456e4eeb15b6dd758d614db45baddb5d6ddb5db5daaad002b8de7b6db2d955aa4db3488121604228340b42b73cf559b6e07992f42aa4ff6c34cde10e361930804b926e46e404476da2085016561a008031231a2000092dd0018aa01496d86db3723db10b79336ee7b3db6d00180a00d4084001b71b852970c12d96d30030e0e36d8a004a00ac0250d4a858b0b800ac212b90b46840c00169d65a0bd98c2886402075860325a69c30068576dc4ebadb1c0459483ac340103005ac0b16b86006e71181dee2dbe19da8bc6a001c7a06d366da2e28f3b6dbb6673e4e1f9c6e402810b349c800a0540286ebc0c7e6f97d096df21f40db4374408db0364de086f6db78528a49024ea51461049b526c272349a6da96c030ba48f5b6db6da361051f772d965b3a4840364a64069105ad248048a4fe79627d26c35d139e2424a5596db56491e52d2896c5453f7444449051225159aae48001218448a2324922924b64d5292db65520a08b701901012242816d124896cf26e22ad96dd6d6d2dad6db15b1766d693491012c6a5966c0c9224a09269a449b49302eaa1ba06c97937d6db76ba49244d67921fa012c8a6c9e44fd5346c090342d01c49b804a9a02b8c575b9ad4c971c454c06286964d1a95b585935fc904a1aa5d24376b65845c76c06876afedf592db4582497992b70c49ad964926c1106db1b125c4a96e93e904cf4825a74800f26d26f27918992eb91b592dd76b16ee6db17dabed558bfaafa11423f21d124186b45e1ac5c0e46deeee52432f6dd70d5a5b27aa559562985f242927535b24b984b6eba1549b69baa6bae069ac5d08a4ccc4c85520140c00186840c0078d6ec5101c08be15bd9ecf4db6dbb7fe1bda6e78feabd368dc01b5b9711bb04e5562ee01a523803d9e261248bddbc5f9c068b04141aacc46d8072376db6eac0c00172958d86c36dbecf7df7436e8dff9ba94f12bf04eaa1dd58dbc556c6d1fd87292d96e946b64b3df16da97b562d85fc6c622ce6d5d0efa4d3a2d2382f41c40e4ce8447964557800032a000f3841415a4fc0200008010128aa29cb9be5ffc4bfceef34d3
          else
            if index < 12 then
              0x75b6b6c22480241c048a4c492080adcac26240d874388548001501241101b0d5505005120928958000925a95965b65b6ed303300a04ada92365c2692eb76badda6da207124d49202804d800800a2845aeb6c043049636ea10ca80d40008ab4541309a49352216540035481091c6c51b8e390410db75b6589218ecb48c1a9336240012c528ec2bc041ae725b86c70d826c1fbb936c34976f75a4eae2aa58da9265259cf5375d5896c494c967d2ca34a3b6a49556ed129867facff91dfb671944a2a01523124905a010a80296df8d8c890c9091412d8206910c8e126d08c14896d005486200c00009d85152db2449030080d06a3762c928a556a8dab34aaa755b209619765b05992186bda974bf5d24b412812b6a4140e901b76d15924b75ba1c91149212e0f8e210002892da9512d96d9408409667b4da4db6db46dbb6d1b20393664908b0d024a5892432416656b600c29443dab1648a873010db62482812ca6dd36124c2bcd91a41b0180636c311a90332cccc5b6c0eda16d9ef40e36180ff0b524944000ad175a0596c1800bfdaffadff56fecdacd7fffbf16dc36d5e846a618e28c5b97e43f5d014807ae522bafe52fd22eaf4ba209329a49ad926e12c9bce1282e9d2a289010613b0ddade05094a90352003112401c1426190001129b92492a4d0862554246002f6db0928c125248514400016d5157441249551a8d88485b5b0e58db600c92d30551496d922ac691269251c92db14564a3591369397395c900b6302b900b6b81a202b255348c06e876a0018010550b45b0a7492a2b69215b726d09ae4b66924b3db4020034464d24104ae75e3680051100939816402812141005d0b3026c2aaa1edbc51102491b04a5541540db786400052492252c8800050231aa9a74d605ac06436eb75426487692164b693538c84d52aa21c90291c900adb69b6ddacb33650992db0992c8ac99dd36c968f4db692eb2585754a817a575194001448d80804443952c081499186e9ae0888a10308db91a495a9349d163083ad08f24d0a001401e00b038db76d7036cd6a5a15525552b2d8829b28842ec91d06350c428002e1089b5c0dd92b0ebd9da06d356460304c96172c319a2ca0392d6c5cc0ba046990cc6199a00c964a43a75099f95b143188948d16dac075004b0575bad2174d9aaa5a648dc228a0b6cb2d85cb6c550c308115544a4924600ab084554550c30c16824a0200084914d1b06b49247209261acc00920a3e49c96d7b156c001146db6db6db5d76c0c986da100a32a0f6c9ec454bf7575f27ac0d895398991a51acb76d56fa956a3aac924008e64d2c4aa5374db13698c0b21589ba3d8d930925532d26c800570083070a0c00181c82481ec6c9849215225b0990da5b15e15b798160d942013924103002080a63044929038eda5b60492482c5464065
            else
              if index < 13 then
                0xfa6737fa7e4b68a84ca24d34200c49242b008d4005b5016d82096eb220a2e9247b4b55d80130a2e12a309ca481495254496d4aca6dadd2045d1758e1ce4c929acd54331556d1b602c97dfda926c9076db6c705b28306dc1050c9aa11455d9431b55eaa5270c64e816a02400010041a1bc36e0018204900249c6a491c906d2923adb355c24880c001460420081056e80acb6649dab0b78915b6e92860d59981549217474009c4a0694c31b70a36d000d9e2db1186d5d219266db9ad7201aef3a4c92521b5ea6836db6ab5e6d4a9a01000094402b127e0b1049125836284a64ac82d96dbadbffb4024934928d4db1419155846294d526eb6d75db6db76d42bada0d92a89549252c902520a96b74484a12005745c00a9576e5b28a65a6dc00327207faf475f00884436d030952a2cb0d925ec6402d05582205aa0808001cd148c2846c80cc0196d9369501269a2e84d306086db78dbe1818b249640c4924a0464144282b320024b2201360d8649700008983219070010008051e1c80f38643026c22020e49c5110246c82555001036de43004a8d3aa259208c80904a8b282d3218400410692914f2d8c825853215b64984c259590306802106080d14511001ba104a10ad408842d10dbadb626a35953428ca800c786db0921c880824b02010daaa90dc15c6db0e91124e21204a55251852326ea8027c29011860c430924878209049203048400029200921517036ed75bb6d6da76eae3400c0061b702a82008682e29146018acaaa8d59192c0c14092953aaad9c645146d994ab4122626e00138c0a86d7251c1428db08574106aaf0a00ac289d89e552d7555d3b1449b6da12957f6b714615140011418c01009b6f50b0f7b748a2a92183d030009161ee48226124ba375a4a0a0a140501c92369c9248db24da920a1743a8435bcedb6b8312006dbcdb0122e40a2083036db49bc148a730001a10821001200040c001652c64029daab6292a4b90ad6e11a80502b66c910125b5b49381b0e36e481c71b75d3b49149a499eda416e891523920064961901000a01818a198400803a6025165385449114285849146272c97694a54e624a8e449ba42892aaa408201b80d261000212904836526c34c4868822b2e16d89245441d3586c41a51a092722c2450c3695d44160618008140b4002db5204a42201608a94a04e80192922826dbb25340cd84dd0848255194e39a319102582e74936802db6da14894dba4834a0523121b49224007209186c0c14a402848912498edb6b2c96e8a006ca14ab000980060aeb2d42a14412d985c64ae4ae3985605125ac6b6e976140b35b7cd34cfe1a5db10d5799301ab4a10d9dd29d8d392081b12cb4945204484d491c920b204b6922492966d98482ab26a99ac9a4ca4914aaab72925924b9ddbedf6db4ba46daa490a52490c1227
              else
                0x0c80e258601404740a4a4b1e806491cbe5c49351b721121209164152f039258ac14236002aa480a49409868548b859b681418822c04188d0a0c6105b4661896b00872498a243441b2d49284aedb244d0000db8130e3a4556b8dc1232196682dc0044452946d3b29d693ac010380a00512c851200514812500001e503a6e412491901b0003048134c20b211218e45059061b06080dbe81b00362d0daa88403879501b502591aa0020201246cc921869921009009431930c301b28a2c900b5eb22bad591c45b9866da1b742c405362386597238e48c5b6f37248546c116535d053029db1ada843400524a81c8490594532514c3071c01c1427149253988650cd10334a288a2062012c80c901d004ce16090546da8c96a028b4db454d576c2808e970d11c52cc254dc05b0290d9b6908aa63b6db6db0dc04423345b59dabdb0a40180dac842a6e388080b56036db6d9bdb1af6d8eda9161880a8d70924924244c9408c016d72d254346a0bc40857cd0857876da29386206434026389375c71b5137229124db6ebcdc6e296272b6a5b5bab36e4add6a6ad555b72491c7015518aeceada8af2b7e5915dc9225e944924a8000dbd508096e36d1a19000610a02058110d82a081002da9b7456fcaf22a80492400801009492292b9644dbcc3923a949248edb4aaed1582965550a4caaa9c8484d46c2068282a6b15b22db5da2a58a72455a4e4449a82ca2950c9266094844d4db4d244c95b2c9a4c930246920652519289250122000b65b75b8db25b799842a283c806e8218c94414a2025536024a850921b445a8251088b273419a85b686c44996c44900e01185830d8c702e50ddb4202b76da6d041b68caab400f82e40db768649d23020930201c60064126c348241664a480cb352c80a4a4a820b4128a24a426075269dae2415c556134960580e050dd6f8243a48db25b1300929509024251500a0600000800d07801050c10ca40082492402102d72401935623632004395b6a5d25140c1492495a82dae50a4305b6c6d371a49a8a48941028ad1b4525695b68995b6e031db6136a946ca71024849208688003401492a2b0880128226dbcde06181006c5281f246a390032591a7885a48e489a6280000e3b410403b2b6d215aada9569ad5bb9556db695ad4141a756b2a81100c08704416ca524420d55acb22c936821e809220022052492c91c2ce37a01822021449050811208860070909008890ca450301a0d0d9399a2c8c52602c0642006019a1c32506860444daec01912dba62252830e98d473072026896c02981da9501c68d343768d580709061800601400034133892b628ab8104a968a2db765b2c00191e48034188800142446050110bc315c4c20a38244a3a6db6d4430c2c9828b688045414a5848102490c96b849a1004024adda2dd9dcc3648674d01
        else
          if index < 16 then
            if index < 15 then
              0xbc3f6db7c7b58012a800281550985b3236e3406f6dbc01402100008aaa900a2917bdb800d9530d00551aa802f110943648b654028904820107824933872191445544800249056949440204695b00017182404001428122495b25043ea4c2db6db25124d4c95000420083b10490800100800145ae36ca4e444518744848d80900a4499ca648232e9304028028a9142a49200542818434b4a300094379351370424036d6ec002a10a92451c920164936da39a00ac66fd920b02090216848482db5cb1a48109205502ac0a4a02134a01259494ab21b25990432492076594003352d1db25ce9835900940da80000300049110086db78dbe33024945102aa9281892482002182db21c8c248c8609248084348ba4a9505040a24a0692841aa0a4a492c806dbc43d042801c200210c9504229a4d2800a00022901145100918a02b5a82491b9b559ec0402986db8026dc1451863936fdba41165743809adc90449270b0290e891090adc724605ae4b5876b4e47458f6720020b2db5405315d4069b00254888c48426108db64c840c91c36aa89261a14a99b558c82ac2841654e9b45d6688ae7af274938a13032d0b91b0240609249249249258b2b6ec89496c6db315b6b6a491968386db6b949a06a6d7b6720405002c10086dd6b80012824a2e086504510286db4c205b05b6db6db5c605b5926184a144b4b50082d51b838ed8546f3cc5010300490492d88215315b52220008271492440009415d808000099252a93650d5c79d0a884008114a0eb6db763b6dacb24884938d16ddab6432636c574b2488edaf524d9b3926db62322335a6d7140138f249241033b47b7675e16d6934a4476db2494223b6d746c210f069502d52d715b65573914b6d5b4ca4f979c2000016d92c9056d8002ac2203adb610000118a3469bb1c6c5249693c12d246dd16ebbcb9249251479d4238e3b5459cadd49296349ab71cada6efb6992f3b5ff396d52dbb0c060c82400aa8560339508f0db0e416a60530d95924240a65302259264b7a1473cf89c99f48c4adf80ed2394da9ad19c0d90c960891b1296da4693141232074626d1490ed63144e080b00ab8a552c90096355a72a692b6cb76db6d1daec826910972cc003b7097d069cb6f24492480b41560000b58ced10c824743621020d74821924b760ab1ad02a1300181a9280202518496014ecc92051a4d644a2da2b62e9a80637b0623a2402db6802c8286284f5b46c83a003b1082d002580307a0a7803e002556da56309e621c1327a16540d001ffb1b407eed976cbfa2003ab1db2b80a271d2e880270095a85e9b7928df41c0003fe89009f7115a94002a50612c1908835524224944081ba83cd1015032c90006003446d86c62b8001406c1894b2090441db0d8001059052412080868683c2241208043a02205659321011a080
            else
              0x65130925c40c1e73ffda4da689308036249b488ea20c2db7dd68fadd2c82db6aff619ba840c81461041040051ad8b2deeda3c9a0921927492480446c34d512074dadc944d9e59b0884dd0705064de4aa3580e862267b43872000d8126fc720082800ee3c11e340080effe89356dc8251a63fbf03e0977d82edb69400f3a321b402dd7fee44f022427a71fc6f9b0ea1d45112df0b10824508268df8d80688400406a001d82003a845c87880800c1f4999d0748b6cd9a459b6483af3c5cf974be927ece8bc01463e0ed103f0ff8d82e209840a0e2c9892958c99289c8e26db8005ad6800938927f39c16490cb209001a416a6803b4a2812ebab160b4424e7a01a89461a6bf4978f68dbbb6c4f2db0b78e29d280f258a078bcb8367c3d5d7b07bcda67254d093f6147fc943dc8a515ed9d077c3b7bde24d839fb86f8bc71860416083fd0fc28450cbac7dabc43b7c024e2c586a0714224948ab6c6e3973aae3b24c533249a0e36db6edb6176c46d9b96aaddb6d1dd2b0c7c062b39bbc69efcc10c80cc00ea6f37f85ad7320f350032c01f08ffe2698382895424b0252c49b48b76cc7b58584844942b335f3f9d785da777f142036d95b0fa68382d9c30182216c81ebbcc0004257dd0e500428855fcfa14a639291b6ef8938ebdee77506cc09805112f22849d1c029770841800058431882d0029700186022e360820000d8b68104a6a9490f8e3aad2495504405a1d49555da80005a402040e441285820a408a002a1a45928022110805915b55b6debda95404400010350002051068365514804803240184191240d88a484c6548aa26d129055449c4924ed4aa2914b54905642946d2e449db12528148a14915547154a2424e9c5248e4ae24a389d9b955c4711491a53066022a80092c9289a4a800018d80c50c8c0000021804200403f0202002c830808c49040ab0b2e504b6cb6e411c9b692090c2998100a9208400011814010a0602c44520010028c0000228b08574a28d86030aa8890d241800810081a0503010c8000075341802d7210040c01248a480591e922002090208300301924853521936d2444004800062b0180e208a52496e9431b0ca5112920c2c8ed36db64080001542232b5ed6eaeddb6b5469a2445800940a541012010b935464c24a0c0c02491409408d0a6c4934951050050c0011000209604a9492e26e26dd46fa123040a1600850800a85946680401802cb217044245229690a481402492370442076b1249268a54e332602892921924d86906002448405c00256da09c80520452012510c145568a10b6dc2863531692924916154124a00826840b66480c8002050022200248929248b8aa12924adb09249388056855585282364018122db6b45349251a4d492c9a50e485e3460492dc940945a0390371d684100adb6d8adeaec92db6
          else
            if index < 17 then
              0x01a0e112738de10f1350981000d8a050a090a2a7149213644124361925cd140048940a2ad0643490caa03c81a2365301204b52a52000016a4c04d2cd6c981b18ebd86d938940000a074451241a4a9b6249255240151322c324a8000242d5b2aa00058800b2a2800040021a53503709a01add002a9282a190600ecb68005388203204c46426206c900c002e80046526361b08000388000c31501a25c004c811c102a00382401c300b8c140304009a102000164000820924000a02118a00a8015158103558040091bb00803724ac4c03880824924b00104a825a398ca1ca580069900300084a44322104824444a491a6226935041800124008c4908944506bb5710020b705b0db4b65a31c0c5b28960b70d64960a069b59eda677c25522b68314940001a20b6d811a3516d5ab8ad1b67b61bedb4a9d512801056408070cb82529200552196cb2641c725ef522a04a238e6a0cbae0625993c896db26bc94d38c1d9e797dd26cbd7441249172b1056c55475b7536db76b4bf6d2545001a05b8da2ac966b271810200810414809a180826413024824c511649d54d400608312607c7240091412098893104101d0d82920980327430a820a385ab4ab456eb2d2adb6d0ffb5c8142aa02000812b149d880591481048001459030d8000ac0a0015d745d938ec51a6ec8d8c0607dbfc4d54a289641f52c300402059006941094690516e406208229964401a8b24d368142004815b6e028c01c0899835021912c8b1ead070492015894ea8db780798118496c040000041475206b8d59494100144207292d36cec1c7444dbb6c99c8476a2f2c1984b0735572edb11415181d80001815a55a62b55045aada000006c202930d05c7280000013b5b6b3462082a8250d56b72f5734b70a24e080115ad0c11b8c5640812400042292462d975166ca2505003007020030145c26fb1a00028c0000051006d39247909256eb60342b0dc8c5000a2391c6eb8a4f36a6ae876dbb50b6da8c36c37fa512cdf66d0110875b89b6f40c0085a053b00492b6945bb64932ec0a5d5806cd66128030400b5b240a01a8c02572dbbfd6eb4451aecf0830dbd1214b0b2648005240c2e26596d02d164d85ca07a39ed18482e608020a87009600230dbd1bd83830c02e02a0d0051f68204938127e24100f606c8436c23201001a21324c348b059b655a6da52242d3224324ae02af6ffd3ac6800000b4b6de711ed94b941f68d3436c8a4c34934d913031249e5426f003ce92499d4100f2a864437fae956ddb457b0130006e117bb4182cac5182cae3900cee62492c6c071d904b092c012830561cb5e765758fec24fd82c1898238c38dad2c713a1259450cc84ea64120976db04db48f0271e2cd81381e09aa11650d2e451056146163c024c12289b502456491227812020e2874a00aa48769609001
            else
              if index < 18 then
                0x210c26d94b16db8e67801b26d0901c6cc15b805000a409202596c800361280201215420e20a49b825103c4c4d2403b4ba6a484a20949490370cd2536346da8ca9b071c96f4929a18c8648451b3312525500ddd9011024e36a6490644812d139d620c6920e2a9a80007e4a45a6c842c40a224142538104091804130f240d86dd140200015b008a0608030929348a4a12c412b6cec82925264c4a4ca49489480506c8120424a031229406dc648964b8c10026b22b6084090ada2dc691a4d8520f16961b16492506db1495a6100038185524a968948024824a6ab64b480253d52ac8905d6d16fa1228a648b8dbf92b6c1244249c4944ab4191c74379c094caa44d44db0d04e557448d40e6129130c52209b0ca6d926ec492c00d80cc36181990c661b2d049b40d45110b6da66926938f116b27912fa6492d55d169b6cc4e448e2496d93892dd05a8cd34870946dcca749a693ae85b8f1460406dc8ad34369404f091a85a70c36214c322db24581c01008085a60030c0822c01e510cb5982074c8689009200b6644009adc6230828409153196d936d88dcf38c9a6b24376b24e6f66eda0535014412582e14200048010a9049d94b13a45b2922da41249248288fd929a91448596191b674d3214a084016d25d6de6eb265b49a70c69b980d926484e4c0906d95a4bb89449a0b32485ea5dcd5b6e327a31939fd3d44a00b041581411941c900c0014d1b6db0962180644e7365b7dfe5ed8ecc926d6c04c34008d87c0840a828031b01190d74230fd77f47dc00c4f208f2491a251b34224625038d009775c061fb873fc573c877521242636400030348011b60080055504a6a824911910a28001336a4a0048a4eda51d92014922ea13493492b62da54920a40320808932da4d26a38c472db1bd12c00c10562b4603046459708f0200492480480040033412003549a4004028039d2da712b61c0026801448a0a2965592496246015cc269b603648180266698da1b5bfc102802815db5be8ed0e52494c2b32d04536fdb20a600f6c321b6dc6d92e586b39a03340000040823924852498924a28d8c06c49258259b5990150a0094c1c2dc64a88084c309713f29c02801b6c092d0286d569ba92492d50c0649288410aa9b8244826f38238db6f00a8240c06331c27195422e3ad2512b048112000d8486cd24ba03b60ae3058825b8490012696892091c82c9849a8da6b0c04e1c9200ee5b0441a2a804ed89b64002386a31741d57db63aed8a1b0fb1aadc69e012487e636030d968b604e05b6da371885f2a6a2a8d901524dbd4089031180e0a806c400a490b605009b91e7094c800200a4914d06810696616204280021d25e004aa000069b4e0e1012034cd0112900238c00a32401234e31102a4280b422e50282b4970e391210b90e2400104c01a4009a2904927243201
              else
                0x59058249b69a87b367cbea00905430c90d869082916098468616b4b6faa744961b76d6d9b66ec6d819c2d245d8062a456a762154125d20608b5b12dba8adecd2760d41828ae0db8d68164025186db69bea767696a5c5d0d93790000956249244a38b6c9000d040652a05455e5a49001bad90dab5b4586463e80e08244951044885406dc44900364d64c90c949921ad90e2b2204125212b7a5a4674b54e159d2492509644925024849601400890b74103586f00f8248000146a80620ded2a00810487036f06490c70016400dc92514c016851a849bb5c0009f319859a049000061080320824106db0f236db704486d2504536116a0334a492400124844c0d827100491349850ad362a000600010805920a00100040218b5a5228a449410482c12a5301098c3000186c1bc1091c8085d1238002140cb6a21429076e41d380a80a2b48390436d785036108a964160311450309372065c74248214c1008180806484836c2f8d28c06e36ea528a426100801705b4659758aeb43148ec041b55314c69b710a24d800d16ed9090c24554a934134e489982412d0832936aeb487a3b268a314e140320841434808101149136ea41b11815daaa6d788ab03b56a825a180810642f349353f162b8c7d180f83240027b8e38c24106e20e8045b4116d3726c9c28d68c32031204100b46d40a30c18240228db65697964717b728b5202b555a240014002280000a81820a0dba00200a00402a0dba9538408a4343703880008190600c1206d001a0ac0885804120b08108250000000e3000db604c5546f54894a803092512712493b52a82aad50892027040196a7286a92599231802408c000810f0b0b2065c0a02c14551c092b000090499a89b8122004144ec692a03b5414499094a491b495e449da224a2a05225214920aa4ab8658a3112aaa4c24243274e29238e24a4883b372ab1c4244a4896d2504818d06022a804b04b24aa52695146cdd24e3040c402925118e80a0009b8dc29d0d849c6c00801c0c476a65b64d8348a02dd8dbb29a95532400a409b80010e8ded00004028000042c90a04941a5150880b128e36135137247658d24d0004000291a054a280e001d820128049074b240e096a63000c00100aa82419683448d4b2a4926d2559464555aaa0b0554b2000e5814b608502c4810924024132ab9c01c1641c048a8023618903148708c3604000b01b182412d800000010040d1222760524b55559a42054da24a5158b5c90480a92c204812492c4192ce6030198d8027889492d18e03009244908924ad4e264a4c95486183498162c29d812077000c04924b76d219612f1564c98c4922609292eeaeea4bd6a6edb6e92dcd34dbf26cdb1da68761769bfef0c876fa6b202b04d630b46e272f3cc96c88694809912518491a1924a76db5dadeeca0f0b08db6cd268
    else
      if index < 28 then
        if index < 23 then
          if index < 21 then
            if index < 20 then
              0x8bb06d9088f23068222326d8da69b5158166aab1c4e238d4804b4087404813405070452222c00403586936dbec2b12475b55dbb4aa59201b00389524c072080a105cd3d66b711c76ff123aadcedb75bb27edac05ce8d901f0e000624a2db659209208c01b0506d813d773fe2db3496eb75badbfdab34913c92880c804a04b94ba4592224d200a5b6f506188db81a028000800012449202d251800600504a89a356314012482848285a8959b0496c096925b229a40c901040005124936da6c4a95d80610c012c4964e87ac973908a44042026249216a5d0251969049490b926c34903290ca5209240d4b684000028036dc6d80402a50515712495b20858442a08484db6c36c1800a4896db688ecb438a54e2924924bad72d925b6899015400a5844441c102d28492a9b6a10271a71589d6dc6a14852950805134c2694a81181b41a4a4443912924b28008244b68b6aa1ad25d4db6dd2dab3d76da5d405240000004db630014240c00060401492000083a102590006631002000028a51b92644d901aa909092124019224064006448242818080500b4a603110280111080a32052e48e369148074b8809bba11381a848000005000483487528504800020092d4090012400a1202501cb200225a3624a234cc89600242a00600000000b6c800d60371bc044901249240d811b71c80376d0581281b000004b4201200a4aa49291132126a402924a242d4d356b550a4c3aa3ad6469c4e3d40810a8bf49baa4eeced4e9e5861225f48043ca2804a994e4066324af081475bb482d96a4a1baca4dedc6f5b54f061b8850db8de02a0062404c35238246060db9099202a0260088282854120b1c124a02922402501e21498456dd8644906d391a45a6c95a94060a9ab4b5a4400571c648c0c395d8030180c8960c03842956d56b4adb050930284004490f5d76a100b6031002da4b6595948010064f1c00615168a148924920286492a008056234da0df080136db60645105d30cbb2031220c410002b450d34a314236ddac2151a35aa6304c1041224b2c92144759c60c4c8a402b124384d219e24da8926db492c6d46a2a0565525a68421249249049260067124a4826924806283268800d9c5dc8044369a09b56b04804225289541c62801c8c189002801d1188057432124843500f01b225b29a28a1516d276a413ad549ab0996cbb4c23029030098e00c470c058040712a6f724769b0b8e4892d230c10a0b65a8db580c1d22184991c2390464a25a1202486d540072c4d09020108ac100010826924c96b6081c9401588108aa12a5e4a7ee186409c96a865bb4386d3b0e7846e2405b480083d004aa492804ad4a0cc21ab01e8289b70c822a9d124224a641654aeb018890db71c1232254465cd24001c2db409209461546e5018b0615383170c092b2dd5b72d00a92576
            else
              0xdfffb5001462b920cf21228d01510c9200863663662c4136c445556d7224620040048e0a804102408ec218600028000b40c000a292252c91c92a56e5961c6a331c0c38e128831401520a0211d56da1523987000a1b0017040209248607441a90020c04342075cb23a06b2420c25289d7896dcda20db922222a2c8406ec92496409202009b6204adb6dae2124a08db696db41894625915cc436db23834c38e0f9d24122b6c54c024892492b2d6735125fadfebd47dd25436582435182198c2af0220010480004805a3616db6cb5904ec98c308cd035fcf095b438004a184828b6dba1d805b40cd8a4300d10221080495ce08834d2d324d0992cb3692382291105eb44a6d76dc1c8e07003d012da004062081c100610061431b85fb6e3d01041488a263310126ca220089f0da0cf4130a05b24c9e6b6cd6cf8717d926997800800001f00189048ff81001005b006d4121000030d245022480840360014068028442811003210014413862d54007370d360784c90b6624f068255b4620669efa0e0552b65500b200a210e016c0eb6c904e80588c40e87859836e160fb8293f2a8b6e19a2555470d45566db602046a0528be413e89252b6db6db6db84871120192595b30d45b5040a661860a660cd611a80315109805b6bd69109ac0090710151a9b6c005b26170926024929802870056db6a66492330810c96840600194c16dad81ad129d6c261b4d145d0e2c5db6da991dae99a33349243124b2b24036ed6932026db753a3fe82adb6df980065a0024326924330eb8e024b53412825904104d3658e0e100030c9237599a1596244272111321d3f467f2d67113c267fa13cf4e02392b4da02192037d4d9113363bee659f7ffbc2174964b25922461a14b92a711b05bae22685db7a4010a74cce7f24e64b694e3821004930a065ce6edb1fce246db809e702cf7a536d1cf3c00b5b019809912c01a3193594cd26806d34905bd6aa6545a12614b104e85b6c096482482636c25c48d3222cc523b49b6dbfff6a2620cec0120271dab5bfbb6b9ec402424904175b68b45b49644db6db83396b19572480345907f24cb461689a14f0686832476d24b6e48e40d87a4b1d9bc8d2b94470a52c54326d2eda8c3b85c8ffde11e91395c71ad2d51cb8865e294003964a0010802dd411092c6049d413a492c8e3d3c77125ce7c1009949210599210588d269b379e8f0c59f0001c524ee3c0d9804682610f84089afcc76c6001021243282f64820220461609048280295564501151855b60462ce1b40001f8002ab2200250d05a610908a00746cc00a2886d4d00702b103b76cf0924924964b76b6cc065d13e2dc203129649489163f00090069156d6dbb200f02acfe7c01800192d95e924d104b08111b4d6db864c002a19f5ce0030c861b26f20d80064b160f0832cad58e9f
          else
            if index < 22 then
              0x00201069686db7a4561a48a4d495d6997284d2ce8d92000820024a3001b02292b296d26d76db24967b03048003800e42c8836dc0200c00c345814006192184002888000826808d16a9510803447960529211203611cba5088104805c85a05b689236c372d465000024b404c502a6f6cad90200020364d2934908636008c480202006548980c00104817570001ec230283684493800815292890a5232d249280a0360862092800012c8810eb605212142d40920040d20c300a0c08422c9280c58d802480063e00202c2012092a89a06099380200921a8e01e01261bc7da0006df46c75fe87a80dc400824d683b901809208020049189200a5284944b681ad435130c3502e1b9fe1a8048860001136c4092adda95b6d52e944922cb14a419504022628158a093225214602c144a3208000cf00a840043663a202054058da0849008a1560360ac212309261180054520d9a8311b740424b50d0b0dc6124e010362006482c9222646e29240012001409843891c7439124090db1100106c014008310021980b32226412220da0b6494900036db09000044040148b22da0102e0e3802a444920d8a0a190603913c824a0100c0811060a90003828b6d06c405020944000430a36db003054a24e345b6d24902893688494006e14c12db0922948ab6da7564490604811c100c01208a4cc768162920069416acc101623424100b65a49b46104bada0003228012305e0900e00b5593240929140460002420100b034015680a1312291872010549200d00500620566b5211b16512dd308012492494589460aa4c9140011680a800406db8136008040801225424d8000aa88b65927cd984836db6c89b66381d91db6db6d800a71da35a6db2692a04082b6d02134aa12319c4d4c90737ad3fdb4260026d05580082000c8a011891c9b49021a036c36143fee1254dac644106db76c89400281e0000de451535904d2493b3321c4e19864921bb0d6427f3244fb6c30400283100496c1d0a53014019b21a19006814c90e32421c8e4803708624924b46bb241004000d925b6c8060121ca0252db6d0ca48998aab721b66d10808b58b41d4ca74d2dc7690a4354d630daadb8cb85c89048376b6f674372b62b6db1226757810124361d313aad229428971b49b755b52ca4952c8ba384d2b69976207c9248e38c01414925500267426f14db6dd86bceb00672e76da95b6ad4492003e702f01c42080236d4da4180000800a036aa014cc341240022d81408000eb6db6d57b36dc023903a040e8b000d927f32096c81ca050e2000b2ca84000010a3524a454b9061a40d44b59b0a60968940b6da241181b0740baf407b4026c800440004001220014441000164041a100a804806e145200e093f170940036a4061010084aa0c042ca360060042a4000289d3200e252891491a91da2db6
            else
              0xa28436bc60301d8dd8b873e5d830c0459d46ae6acb0350dc35d01d61b16b176d236f6d6161da44a300349a61a0e51452606038d8713483d1b4fe703063fcc29c5aa41105f7c420c7ff3f7009f8e175f21dff88607c7009f4ec501743c9d0800b6c1acc72c00c00f85d050c10c576580280ce05375ee6e9b6df36b6c6edcabb4e543073577c36c074cf99d96e2757516e7c5416114c3ad0a81690c57320808aa2b2492ededb2c36ffe4aadbee7ee3bc4314bedff9a7d3ff16199da9c8c1969fa734a3944925aa3524126a2912291c92d30336b65b52912914bac9849bcdab124880b6c418a83a2d61bdb00240236dbb6800296450ed09460028a000009d49a687ff06fb7f36fb6f22bb6dd9ffe2acd267db69cfd236df1c861d76b0e540b68a051f8a2db681a4824df708c688b90b60740d4010482eb0d7610c5091ca00383d7ff0c361a6186bc7e28c8e99b08ea00e80f8c027788d98df6c347d828c1a6df48fb224168dec3683b04bf5f44426da3fadbff079a68b5d775061e104db4d6ced6df488773a9c72bba3aff313f32c02fa592afbb14d74953aaffa6e1dc1ee9232260be48cca3e4eeeb460460780c71b51ff00a7104db4f020986192b00d9ed86dac01180c4723a8294440ba6d185101ebfeb39d7e92ca8c5630b2ff931f38253b9982266666614b4da33480ec99c1b695aada0dd6a49ec97fe1d2e74c5555de69ee8e1348e220c984881480cf236c4e19802018a6b297a69f9d4c2affe3269b55653aedb49d69cab8007e54ed13f7df3f17f3ce0a3a48fa75d378756d52818a01c580000d80088020085519010c01001d0cc0804900030c0801272400000cd0120c000100a040a2061870001241d500000603803e002501c700a0b400400240a00c08400a145904426420149c48389272ab4e30180129204a28c8000000015406062a80028a1240060534d20dc4ad43938f61bdb30881446a4301b6a08136c0a1a02aa432f52f49a6a14d45389b6a26a4ac25638049602f240441655301372441b0ea41a0238e005d9b5c0000440525a6715710106871b8db8daad3aadb69b15b6d97591a4820596d356d000852245b44032341a4e4924694f95c90d6835ac9361180dc000884d68b00552b81558a20d18b4090000ac218b429425383c9021c6c14b1c82d28182304a0092a18e8a84d580828ab60a084c49a4b424a06d84a1cdbb75b1820aa24a1d2111aa20250061354926d5ba90b6e1647a4030a691410201180dc118140a0518e01b2e492070b94214540522000c00531514d31442246c10ca158ae081802149120b60a04034080340902064b501a80881a147803203604b784c710028d24614ca65240224a8c0b62c94492392187bd6482462c98553695480200208ad12451252493690695214a4002a08159a15200c00c006cc762264b2c92
        else
          if index < 25 then
            if index < 24 then
              0x2371d74bac47250e392395b72b9290c121b5868c560390570212880386db6db604802186c00104a149250513104608018507006618c5b08a009589506a96e921a69a12804802895982598c88dd81803312c56502d67126d934445d2461ec30c4a2cb2526c899cd8459b6e19c830ac022816d1609251d71803316d136c369b6db0c8eda054a62064b65812032ca36cc21d7210921603b6da19526900534ea91275148d4ab4d3000e36254b69540c461b7456535249249ac924b74ba9866b6a75a322499a527226e474b6e81709249531190c4b250249804048288148a0c0d8904894a60c5420580a81452a48251a8a595229256390b9d484d64db91c9e4246c58e370025941a2492613094a330806460585b04daed0d536b96bb55820820b3338c6290d8264c2806e8254a2518924964b6a84a85001a2150930c076816202c84c61800586e42c945966d601a0c00da47698259b694876209091b682005503705906230180d8c796968b00da4e01018b1983b42860202512db6549b594a96b35882c24476315b496722914cf6d9ed46a2080617eb6eb77dbc140bb6e7f3bbd60a4b0401572a492b6556b62ddb5bbab6cbb56d58e93be718b57d4924c540ed1b2584937137138995720001a1010200120070441040888b4e2719489733aab6c0a9c752ba840553b4b6f05da922a22e14ed50edb00164a997344bb11892472dba4536d8e0dc8031241241048c48040240aed6d1c304352135d86936e4acb81c6ab6833525cdaed6d03507ff40c0d670b764975a0168028c126ee3611ebba48fe33d13a49292429c24bfa9373bff81d68060a32756b92cad18d36e87910689b2d0220a4d0a801b5302ad004005c9226a4cdb6d56da5c0a60320975ba03cdc2d17b3af04a90e4923b2c7abcf0db11830c5018d66585b70f4774360f1259ffdcac100b104d3030f9a5dbb6412c076d28365b0cb8cba8aaa822100a2b4e102ed20b501ad946819b86b45cc66041021b6cc6b80bc5006df5bf5f7b0808412e80f36610692268a2dbb652f5aeecd9cdd7809453b6d0d981d05c29cc0141bce72c042c0492372000092a0a9c46180066d4e9fd8736dc618f7b6d8934e38ffffde0a6c7b57986e6601a6904db6dadc40d369bad276345a4002a16baddb7016d0f66693b6db469cad552409812b6193659438d907590887135dceeaeb76704979d9b7df498bcc6db6ccd3069348c49481b6d68024d28905647192484ecee65e4d841c304acd805ba6da18830cbad16824280e4a90070cf1a1db70d51440805824a532514c40025550184820206924b01024d28aa68240ab1c41092d68805c09289491c46c763b9a92a4b246249249a4926c78e2a93bdba253d9670801bffffedf734d80009160e92b14612d930ca982d844f0480e828c153ae8c6c3105c444b0036e8e8720b65
            else
              0x81269b09d5136c855a6ea76f693df7080610470926103407554bdc65e5a25fe2e2475c0379a4d01460e82fba8de7d820e228122a637680f590869b6b4e6fce58de6c029b35c1db4ca896092552cc92edb8e4b24b5d7a665b62b6c56d8adc8dcadd61d84024246a652126b300290c0c2d98790492411c6d800328164141900a648042cd8443424b44134db600682c74300848000a4495018b136aa4ac890645673c908ea428422124391400120020e408402590091bb2ca5c8d8058244249addb58b83623b73b2c786174b048e30f0cec8d0d2499cb456c200320924d8dd8db74904b74960186b2f36068048509000c1240934924d9b8cb4128926216040c0301ac222db09544a926c926a1109236086db01904d01bb4016561d163b6d203b5c6f57647804c125b6a00ba1460ba192a49144adb12c4e941d028d936904c6dca888c9104d1b6ddcdbb60215124d249238e5a82634efe6e40049f4cce934db6d285006c492db4276a1aa69b6481080416eb6c91522d5041288049b712c0d8d81500807e005186ea5051618494b0408ed661a882d920084848b60000000c248a0006025145000b1b429a65124d7016594a205289a3690d800920b2eda2d2810dc261b283710493156c83092813a881910995bc0424924964930f8c89094408e31096dda507236dbac90005100b76d1a5422690e096311c0a5a2c7767a6d8d00411c2019013b090d9ac82da2c904035a28b308041b0f23ac0e2602cd1b06190534d0f57000200098409092680e0a056c441425804c74d39805b8cd24492dac0c4138d824b24ca01712492f90304d149500a6e12dc00d049a092c95890582d136daec36d98c363861769800880414361c6c300500401cb6d46935ed2396eb8b31d6140a2b6d7490005100b2ed16492325a042cc9a12c95a804a912ec8b334b64adb72499d8ed4ddcedae56e301ca4a4e07236ec30945db1b9996ee9b0266adf24824f9d8d5ebd818463e822613929532edb32936cb64220024a2cbc70da4d20cb57007a575edb015d2e36de15bf468cdd609e3d88a4b65985e8b1b2ddb4a9a237dd8fe4023eb99041340463450004b4002801db584821096fb03612484fa226d3649aeb36dec2f2e6dc9dc35d890925db6a71280000042524040051a517469c013b5a015b50282400014a308100eb439a11145175ba1c6d815bda499b0b3143684052143276ceb7247b4609e668cb91ec2c20d3660fc36840380003c004520144928970945135d6315184927127524967554d124c4c229355aa9561445251259345a4535902b4b60324921b6ad649249149015a4931b525b4d34127bb4b43c2a965aa4964c2685b1710359fe8d82ac965d2552e960994ff4b6c924bad851cd07149cdf606f32f5a806cd0092db0406db202741924305b4c20b0120a993096db9249249
          else
            if index < 26 then
              0xc04758d85870bb01a8d30b64da5dc0c2dd371f5ebf6bf44b3d1e40f4b947a2eba259708a38b222817048b21b5ff6995ca75fa5cbfe8f229424da901d1b51dc81016e4936596d9a11096ab104d04acf28d249252a447c8c400e344911549462ac8d95d532491b86c8965899376012483132524802065c6c81a41200699ed0ea0f3a1b045608241249a4331b6e016936b050c24d2493692088e22482992192491532c36446900e22cd24924924964924b2a416edae855b40a99756d8f6052011cfe0084121ed85d5749521e011a4ba600d8328a0d1c24805d74e60b834811a49cced029b0d3403897236400dc801980600282888152400d83c60f61c4c37e006a916f872071910a0040820514080201c6066000080010800006c30cc5013492400dec5a04d2a446924ca6bb75ccd249c493c910c749c4b933c7284dc2849082c51831ea59265c40863724a04ae882db6d14934dbee43f4703c693eb6db5d58439135f9369369259c6ddaa472a7b56be795594ff5cfa27d02bf2646e125a45249c6db22316d66aaee8b52b2494967f1fd744915c51e485201210e16e04000b24d360245fff9129728ba2c10246e47b30c1988ae2b2401e8a4169a1aa24b6abae9dd39a4962714923979b6c0a38fff7862204c8962492222b8206004380496db0640a00010ec24744184bec906ca03061c0a06143001824624510101502a550f0840c5fc7226c026134406a0d00090624293a18496068cd161b008681015840a8556098606c36a07235686c416d48471b8dc02500c809b6de8048030fb6d96fc3720508293edb511b488490400d82965841c31c92bb09020a5e1c51436c10d12489a080010a5452410426c84b6c4b2e36c466401812040542482590014bcf019990e9590e426ab24b65d2a86ba64175866040019acd30150452a4bb4200060306920936d685a06aac34ec6d57550c328b3544164d9510812ec30a61a309c0eb736f1d3860835144e2db7df604091a380df105828045891a0002d0581a4a9a751006000f9ff75e86c5028220a32526d6db74402da64a4aa485b604d24915938c492a6dd6d04924008944515d0280db1690210146db0e1186a43019180486cc904128682024a8c92000102400042e892db10a2d0088ac824011111145429a4a21d92588864900a2124000504d369b800b53746c35d40a0c2c0099805848224100900101202a9a48a000123240000a894497422b6469b75d805a1801b00086da11158889920824b2566a100088104ac40001048050006080e202d92924cb0e0061b6d75032c508f5275248345606a03210740c70a0534edb6a8eaaea7096c512912ca09248f3d27376b889016d006db2b6d1241652668e2c1a1516824e54226db6cb28066a926a19413b132d1414101d7125649a6cde74293501495a944abae9b75d6db
            else
              if index < 27 then
                0xb1c0a0010020164110a028aa9448248cd823604a03302600a11d91cae6910282cd6d0cc1790f273398298e4200d3002052a9761d43b6aaf24f2dfc8c036498a39190934a276a16dbadad2d9e0bc89f256c55349882d2a3828a0a11816c921b011c3000aac2813b0978dbb6c6a62db450e8010340a6dd80c45041d0cb66a29805800901a04c90d45124500604023018a10848140e42a8c13008800711b0c20a716de572020c0617110c80ba13b925f26c8c52800088292402b9601080029281801361463b4920a656d36d206a8768f642bb8399e30e9bdf92ad502d5415b55566a20524d6ceef8ebb6db7c08a1acb40bc0d801e2094a4875c8c6edf6c3668175a19d09674506c08124aa68081b6db7138cada08b6410dba76c180e304196492238ca2318c52484c544d241637a6880064e0806c0040060971d2630db004750000001318921b8015e91810824046d218304124b9cb298686c0669a32aadbb6c8d44d9058a4b2012490910470c125252bae1a49289a6240a46c761c0e7e2dbd7cef93918c9d8e2cecc81b77cfedfeff7dcc80080010608d8a809240070002a00086001a4da4dbb9800d6e915920902004084002104a95289375c6010cd04d15c046c2c6ecb61185965b2b86d96b6ca2580120e4028000140e492332b80086d810000a2d4ad6f6d8322eb40010008d80cc9205244b0009c520600920925b00019a012c4a1b76bb5e2066de75b7448e470131834470d68c6022588db724903004b2590cb45b2d92496b8008412c5adecf6db6cdb62b61a60815c7758de11bbadd652c1ba8a50add9256dcd657460ee871d09114c410080076d8631804e8fe58a00007c601a29b5c136e408326c899871e0249e352604aab322569a4aa2511629cb65d880407abb48c89b69389008236789201b55d6da30db104627f000113092bfe240e7f0092494a2824000009a41b61935820804826c848020a03000721a21a1a0d3925824a9b2db1281028e24024240a4143b6c9a87093b66041a8b59276baeb6482db68d46935b5bac3dd7ccd0802830c0b5b4262b75c71c0c4a3079c65c6fc49646036dec06c10dc018dc6dc91b8e86e0f62024db68124104af576bcedcc5984b4000b81000e11b1b81892402596db43b84b6892db6da1aa19b08704225b40d0c8261381b0935307f6ca2db4975880b00009ab1a6e3cdc819b4b0081002280992a5025a24914a6886e98c460492d28b83618e2cb724724865b65ae1a456b175c8062dc62d79d005783323b58120041ca61b000821db25af0824402dae58e22ed703ac48337860200057abd9bcf3adb7a8a2b30800dac3cb66ee7de62003604da8a52cd4e967c349effff7e4d452001b02b55452549453ca74a9371279c99452e4b0492a58b689b807fded000630fb00031751f7fffe0aefe5314b36a402dd1a6
              else
                0x6025639169a61b6e3703a9141b6db04075d77562434c02d46801a596c520d80095420620405b4c0a4576c124ac549b70d214988806db90996a9ac8896cd34caac32ac67e92b421b18bacb6c86c49279009206108121a882c158223570384515b11414c0a8d528da0100ab410742c80c315c8e4c920c08528b638e46ed0e4980db46228ead1dc91b1dba94c38d51b864a5b46b9616a4b6da4432f76d82361a55c6d271392a8f326570c6236a8a4aab52a95b6e31015b72421fcbc9e752eb6db6eb757202de91b52a9e4fc20818047082812100ae018843d812154544da8ab155520814120000e00404854124901c0100064b0ed80b6da192701d71010331991b028a68741428c40c1b13f0080924101a2186801c144a244c092024554531a5c9648d3125d270102532492696510cb21864669b6399c3a6849724e673e482925800c0623400140068002723904a94164b059249b014b16582956531d4ea730c8c149928a65720820d31d759543b3b2db2e82911c120b681421b61b1db8492500c3830522b012785198c08500e07546ed3848e0d50a281b61b61a632c0d3b6576b8ed26c26d8012080d2745186fb683308ce82595781241b01b15b011002380401100c80064315426540a6404694105110db4db05a7c1243000418921c02c02860d49510304618480450861028b444db60180016896984556db75b6d0017128500002045edc61a52c800000b451592c92dadb292116d921215b2c2916a81241c4edab3cd400d96810102d822b0203100a4137556cba4400c4888d9644ac222a0213014425002cd40b252a2d058a8992020280789884c4600250085048c9204d0152904a2824a00c21109b9228c0892288ad00ab0994106cd36d7186048290c4610720145b6d4840008894521280218600686014094256016d82c990044186395b20584d8a2b68ae4004905a10215586b6d8922cb6cb0e338416102d969a5809011444c6ad3a9c1006dc76c76db0eb6c761b621b6db6db01ea612d6950284d198e2ac950509021a4c0c38d800321c9142e4186708109a5961931001168012310450c9368510180488171bf000438906c36e4938c00170c79899024a9c02a1006057560484d810bc16cdc390092484371b7000dcab1b0614da2daa000c90c04095b66c3055430da4d2028b68541145d86d89c46bb34ca549935924a51205b7626433c3a491b3f49e1430101084981056009ca66312452d520161da48546e1b34920130825889292232c8ca350842d0480c1412002694b25965809364b2418e925866db8dc10083b9aa95beed8e452857c19248a2654600010556e2862122d6dc9a16d5759b13ba4bd4122ad41291d510b92015caec65aaadaa480722a987a6ae4b729146dab5c4eaa806104401312b446c016d528ad8d803503b0670db10108037581
      else
        if index < 33 then
          if index < 30 then
            if index < 29 then
              0x1800408c250a23155830c9240ca91009164bc03b5331400002da64864924061e64861264485b21d6d80020d47027516d000028e3d24b34eb4624ff69086b6d04a031fff3fb94a12118ad16482203418b0362a1db696c8a00f3011100092636852412d806012db76d6db48300d6e4800049859294b1b6d80c1271581089ad800126b12d80410502db73145b7ef758c0005b8ca2db349f7c0797703ff6db6fb56d60c9090e49249241e485c3206221901900381690414185c0dd0d985b24924940120a1485349200479d90516db592092458e98620406dd0dd6592c5b6d214a910dac90259486db0c375b1440d8aeb24b76dbadbad1ad62db76db5da99002815fb200828adc8c38e562d85b040f60392a45d95c725924400b6b7412a9240e872948009809b6db66d820154a450951355920a4a020009e3600a0834b40365b76b05884da2d804a99249b0a020124b6592cd5492446482d926d6dc362c938a656ca9386cb2924926bc4bb1ff2fb0fe510a91b61689a5b5b82caec48861b16d8dc41802a4c2ca320605b25b04b0d1410f51b0940129005144888c0012d643760701685824916b20bb34c62db62316d106174da363414482db00800968100b1c73988c14dadd41a135d7082ca56d94021008b700100ea31b26d010841884200ab6c50b4f3fa4b65d3d9e43120718ecf0e7a64d30c36236b38d2c958086f5ff049a699611e801949199a071276211ac06e914030a0c50008641460800041014b3c0d38019e8703b004098aa003a012fc89c312755b54310b1b59b88a286402a10e4820db0acea581aa2b2217ab3b85876d80a304799363b008a351075c3036f410e98849024a44d7996f9dadb1d876d8e6db6db6998c260c4d2552768a10c47000041249a1e041860169216094a1bf19460a92416cb3401512a5502a2000695a907036d989470b924576909d88252828e32143dc845c080922d4d3498aaad202dc8a3628906934a16311a4ca5033588a4a4248149148612d3734ae140b203b0d951f6f9658d18d396c70e0527a20825c25f0839425c768400a31995ad301b240601b8d476c76d951c003b63b0114c40245b96d7bfbc1b6b26ab36d60b6db0db081985960920a6494034ad76bb6b5189242db861c02149255288d992eb6ea01238035554b5255012306cb44b6480c124165c4076d21d3885d64a6110541e66c0668cfb603a4004034cc1b9b9e211fdcf9117334941408822cb06db6f89012814a80211a54106413020929082502b4a04100901828400009c0c8002b145108228940595aa5a040c980919889cc44c8a26169c41a92412596ca04944025b4b741a69b81c12db4850db4100600a05b480ec921acb27002912b6b36ea4c9aa8047488a08880a510c91b02849268014a812001254510ce829218902380643004860f92445249a
            else
              0x5b821ed49321835032480aa610d90da90c9b690c2170adb496a6edb558acc936a49130310002d00106166d04900054b6e221c3a2884909e324880c96ea54940245432486d661249b6b24d2198db775d4800432c161a28025b5b145b6dd8345a71c698965ba6c85c00d80fbfc9b4186d4ddadba150143000416f0900005bf6db6d92a4db49e3924900720004b048001208200056d80d802549a0125360a2a08c7b66e4543d028959484a100c4322666492484102032486974966dbc14a20a6e36db6eb64a10506a928b4924222905aa4a005b498b188a859a490094099b92481ff2492072247048a4c366092282d6542918614d20949108a8ab5581289aa24212a5b512596ad4adb6d45b5582da482d2a0913a2322c41452056d963b1cb66b65040624a08c894d175a85a226d54837424926d24b2b46520a403c461c0dbaaca69a493432ada940142092016dca234dbc2b6e88e0e389470ca849258aad64d2012b64a086c5bb2492409862a16db62544286d88dc9236db09301925924d3c4236d811c8ebad500a81ace37010dd991236cd4e94a065169b76c920045800a92b512436d79a4ad00922b10381b749c83cc41e0945d4043c29e6ed003229280b0e32c90058c4825a0831884891da412ed835c71b84460000b003805a480284a49268c2019b2e38e196cb2c515b2d8ae896b46b167d2496ab6db6c566d84038d8409a6361296a49b49251ad2e925826d682566d35727f84bb64b0b4040041480018b40b800e4bb00000120005402a82002260430f0d1480586c8011140608540401a0089d0d002172398009b2106288e65201d42c1309a0130096000388c1c5b5aa9ad80f32d940426a161861c80a6da524c03802589760098003213434790f119e0cebf3e80593d92e9002509bb31c63b127282926f55733461ad1158aadb6c8411811b212341361802b5544191c9b08622311ad1756892a555a978b96a5744d25caf5676dbbedb6db6db48e484c1e49204544de22db3ad1245cc4249a414000508008c0160085c900105489000412dc029914092483db1460d8c2d9050de746b5800001a0936923020000124925b6db40028eeb687240f20001207832a8101adc60904501b9188102b0a249098a95269248a4929032096040ed304c65920aedb6c088b6980502d144db40a4ca4912ab64c8b1041c90025688694480a90300b9248b49ba9255534d98536d8015562db24e0375bd82835720ff818924907821c72416db6482bb40c2db6dd6b8000804080210080392490624924907a2c80c8221a886e374001c6486edb6d2086ed028001181ab0d206dedb76590901351839381271c9526095528020dc80384b04249002860ca16dd2252020d80c871b01b723b80d5aa087734f392496ed1801e02c82ab681aaac0c01c6d3cd42b72cb784005c712b9
          else
            if index < 31 then
              0x1c88a252480c000280110204a111028450ad0aa9e845428843db624a92925549a803690022514461c4b120386dc4831d00244d49c8e4901b24052a6126944a36db4224a06825106db40ba451241001c8885430db509a18180011462b12d734d489b9a63b2320203aa5004c5124306105202c0c0003722694529414e400052928d0092aaab649926946d2494743000ad80b372a520a003adc434800051b260641096a906b72a82b40faa2415851806cb2352b0c000000000002021088900000000025052908110002218d610402a00646012192609200241420a001186050ab506131000950a8802840020154a4944000801021684093260055008e91101110151b01c20010b4d26927238db3249930b0d245b5008d80e10000900c3208d860092a922da9236e070115c96d62454720a2cc070e40126d50000346e5dae49492280401b445002a224991389249492c924a0517596c934a6372c92baac8da6dbe19ed8b6db7b2622d452a90071293452415028490600000005ed4008228808149ab408a8e480004102276169849a278125b52535a4f024800a06002b2592a024968049c0496516ddc062c978002d88aa0061a842a6db6e88a452d52200adb4a030c924845b6c008511b26e02d85b6d809318323d8624134da0e00aa95cadb64b6db8e38db9246c51aed880647c9d61030c002515090e211cb8074001cda728b4449a6d0a2362804b224c631fd90105355d73002acca45b2cd0aef5669981561982240686d382200009038a62894802a71b2c46fa16e49636c8c4002264b609c80a000aa6d4936ad29b02366d048dedb6fceb321911200832070049b40a693b2984908104c47a4cb4990970c4052919013000c24d0008003100051422510a920018e04a82252f98d9a12d09a75938dee37e9c9223212020c0e0586eda29a4f859642ccaa5289a6926c2643248642e93b01312c60a4db8691480422036042525936934934cc913a56aaecce4524db7212924a5aa6a825200559b0588222ae606d4a35414a0e3b21e43215ac2659230aaa4d12001325b0ca0c2ae1ac9140c2a41049a050ad086068955425590100055b4da801b2c80d8c4723f9bd28ae0e240880c01024382204a683083008384170c30d0016d820086289265021997194624a9095107458245b6d7000b218923840e4912a9424824006a31cb5a6dd268071af3c4b6e841724922d889034518600a2430ad3400e8911cf219249461870406ec652a5034b05b68b627249c8e12db740a6212192124d4d921371209d2821b24b14c849a92bb56ca2ad3016da0154c46ed28056da4928db4c141ad2386db8d62ad10a29a7129850deca3441a8303a6d8093a101ec08cc10220000510c6894ea12d24b6545144016d294325492b3248009495406b4408b81a41854a6032490cb22d2484d93
            else
              if index < 32 then
                0x29d451b703fdf80e34236c36dd02c8805108db8d81a482102b945000d23203025784485644804d45c00cfb007085ad000110c0ca4486e939c9051588008208b6d9db120287aa0c010448096a02db00e57d3feec2036dc885c748e4dba16dfb0175982db2fbd6e3a0842003444821a6d995a2403a6bafbbc8896d9a4b00320a48a2a40506db8026412dae30e3c28b5e965d000e4165da49ac9ddb1419ec5816016c34c40a1550030f108072d6e0504d20c000b487d3b8180180fb2e9cb03c002e4385d76ad611903fb248c1120321846da568c92c92498592690511248eab627a1124af1c7ee2491111717111b4aa370824ea8748779ab453b678e18e39bb801564554b36acd384031d16921b6db704b9eda044bd314204c05c69bac422d346284a000258006284090702f12442781c96e0b5e6f5af01db03b7763d27b4003c01b411f176f580fc3f76fb787d20d0601da3d25c061ff84afb6d028c2d14440bb586c522bdb342dbb2de60be17a9beb236412e911972936ed016ddadbf5f66eed7546a3011090145cb68b6b95cab6c66b75d36d36fa0924cf68bcc54690610cd6082696416c1a099ee00145c060bed175baedb6cff47ef5deed3c40623aa2c119bf2c3be77bb4d3ffdc442f4bc187f0a6fdd69c2c6efdfe2058c01aec3815c68071affefffd75dde3c44444444293d30499dbfc3ab848b6f603ec3b1e37730121376a05bcd658f17c4f1dd5b500820004080c180444324000291000300002410110c1704020140a000aa00064021070062c0a04365820303c02300140a84602900b043c49a8501307080b400300500436f010603021b6c02480c136d6c0000029284854589c0d852a7218252845e9c02a9524807824920009450600600124924960540094dc6cb60a008058a3405745a1094a9b4d84dbec2584220c6049204e5024454090010492551b5b72480935d000009d4b6de1b11b1246c71c91d29a8a491a8c10b6dedb7a4f92c938008474020450ac98181b7e152b6948e070050dedb7d2adaaf006dc650302a8410e1c9280aa4020163061b1215108820d19048db72471b9632aa280638c08882110022ab012b905000020e952dbf55928c6954881c9248010cac94a306a84a6dd6c100501b149123126dd9658d84928d4b10a030da71b69b71badb75d2904106828022922424508984c064804980324921160344640300243874085084076024982252510c1252e36ed6ccb32b68242db8896c98ca00b2a48dc14456880eb29a152921228e5aa940105920a541147239249412a40aa1c03000062003052040010004029b91c11b80e26248d3684492715890288041880600002148380042d8071a4c0c401c6e862a900000015a484a0160140a6a478002969189328a109204081375244a1400e41aa934a48d04990da6820224924923
              else
                0x011400b2a249169c4e906b4ab6cda062002b201502436001e010080021032286f7be242838106130c80944800c804105b600120a000050454f51008c6120000628002c64023468301bf090652128b62d820c32493c00c049212312624155402f6590406d10e3000241490050b00918906c010410000068a048e493482114c20c021a00124b2500022e24ec21db44954939249245259b2dac145bb6a30c37d813a2c06498e2a48da49aa9b8492a44db49201aa87c550415880582030d25d2aa81cb082a40207046d892c9400c5258a25925449b22041b6de59f6c1f0009b482a14e3c36b587492cc010428021cc11d2585e4a82289a6e08a1140b5185897004a3406e448aa830b30ebade41d0056f0d8856d16081a79daf6db6d86d9c8c3636b30776cdb17643fdffeef1a293486ebffbd42616000b0814e5fb4ab790a806f2005cde782587fb86f8fff778021b1237b1484352045b621a018662dc0095b16d82eb6eb361f82fdd09108054280903048e5b20b4dd92a4004000b20db0dcec2c2849148aa90a589a24ac34319bb1eb06a98168b580adb6482882002ec66aedd801a8b90b75e44864450d9d80dc4fe7fe22e48228880000a241240ed1b2503650006d875b6dc882db3230086dece60706db000b6d30615e187b09c005122adcb85daf9c03440d86e81b0026d892832020504192360c646a50a0d341c0a0940048201654880ce2649a8c4027618938efafe0084b74480920220910211a410c36deb2d08516f62d3280493f61b5422bf9891310800306d41660823a41b520e092adc0f6cc8b5423b7630254a40a4520b0c1ba00f86488ab4c066cad830e03acfc17b609036d6d8e39b91803a00e32c9dddd4c0010f5fe054e4058ed056a02104014000add54d40043001001512448a405095269252c924c2870881b8db1148a2922122db2515118089c9b7ad6ff3dbab07a492492d9ff9200061b61b020000800010185902494041a441980260002535da69a288418081690190100063c6058e07e0954497232011060920826501b2110d844840080c88043b0000a06344781b522360300052240282c015600500040821928b45270c21b2db6cb75008040d2cb40c790f2e40b442850142551b112512316d9250d22836dbae06e46068501a2e2555600a912922942d871cb6b82bb737664081b6dde8a1c3ced71a00220004a2492856236402e862001012ba24015050c9940934492448d3050dacaa2cc429612442cab905b2d801b28175c16b6edb6da89284f81806868a000602e30500412c76db45b6da60428a0da8501ab43746161000b46db0009a4809449072c500b6e030af404812861b2480a374c2cb005d5eca3210168804680068240f30800101a721b43120193403b1378631518619c206000270bac380180e351f9ea961cdb3d6cd3ec
        else
          if index < 35 then
            if index < 34 then
              0x520dd6e200a6da4435284b4aa03385604606d80224d34dc4934c25184a248200044080d6a480ac2a12141a06d040090c02042494004000d14a2286dcc5d2a3acd800809ae89b0005030d924d369e000006a94d9201f001249208048e48000003136d3e529ba40bda51b4956a492450291c91491d01c6da92c55ad2c106a9381c9288246b0a00108186a1624a40012c6b612ac4605810b2490521c26f20810124128a056a476476db76b6e16d01c0eda2000b078045800002804300084b45443006009a201048014242c0404b8650046c8838013ab5291895a9448124855129238d551a212540b2c0c3110ac0b00311144822e844a4090671a1107222d261032c8205a480d8460309c004c37042940ac18c2b024e430834922864b350e544a006449610352c03e48c7c614a24102c3c0dc6492493212692da5584bb6b5253004055ef8441903852e714c7f14dc10a0494a8a802518401144d4515480408c30d2ed88852200049255a4924ab4d508807027127608a000c804930c2d04803651ddb046dc5c000c2b4d271248911349b28cd40000480c002c5030120c36e2e127636e11b0c4e371cb046db6ac9252d8b40c0000226a312c544953ae69a5139169a84f2491040794a009400f204a0c8b084083a4103829164622600004a8db8030320440b0d070ca02492b040c31b02c89432d41244ab212ab928da4c29524236000082137c944d009455b49596a926028ea8a1b005148288008249405669d10c89414126a0596e62540001d1ac8e812089808145505034805435d00455b901f5a55360a28423ac120519aa1b1ada3412e00005045ad056c1b0d03600110c49c20010b6c182c32186c90818049a62d4c32a02a2608f13680cf279a400800008010d004006e37286d88000020611000244c1a000daa5b75b7c202702692a6986102888828376cb2882e1a021b124921494425b6db6d0dbadc2404d00000c0123a0314484990da506d8276d5822ec155aec554adb755b6dbed808b75000029a80154200a624804f6d85000002da0e83ac4a54924b6dbada1b6eda0000442480002cc28329d8ad76a01368b01200192c0b0c31c59adf1f25b6c46dcb18183018005630c1b70e34e80000612402fe009aa24a240496bcdd6c0120c36e1692b43618a93386492596c1d781980d83c4f25fdc109004022dd3150027605a834148220b0618c404412d019ac20d97ec806604002aaa0004060055b09a49249a4183c666585d75f72da8936440009aa8e960b02526980463ea967b464893110b81c34404b60da0ab04969b0dd28376d86aaa8780480d854941a0cd14601b400a31885a180048761a8a0004a8a92d22b100104021400800a0994090108204280103428924886006a912d14b100768092800a1c0470a401704304766e056382600000e44a49b0004
            else
              0xa51a49b71c95713722914924964923650d01415492a2896a8142d34a24535189a40a0002ca04d403810a004090a1170a5a29621622092923800a09ba0a274a4017036aa8224800c38d728906dc2286e600000014044a49b00014c044061642548356d4800922891a8a49264b6d20536c4536000084cb6db6c8305000b84d9202c4010641224e3b5506db546c1a1b718082120340001154181b50c00d1e72bd32146a00c00184000014a95022a1393b248024080583008886200014880003030004820220b820100a05000180626854d4db95b72109d5128d856d82ab6dd5201000242ea131849d0324351549469210402d810a1423000001bdb6daa000525088404181c0d9536df0201a03cc9212220d8160b0310510b7200685218880921a225b7249000da7900000000980483a1301b64925b7600db6db6c005a406c40d90c88c892484981609b1b90948416936870c019241a6c103044a62505869349d89aa24966924c6828028d80b10841d1c72292d329074b0066e0d8005c2a1300050120085aa130014048031e0dd224a23040555425520514a4948c5b8936d9890413124800154084024200c00314242a8a700abe08211122344436fdb82d94320940800062002001600f400186d8a8a494495414dc6e6c006e40000f6db0c14440d810c2aa29008000301302b81c0458951112a8002409400a8524e282841600040000248523000003200920801824e4920600a0200054a4099000320e0134d3010080000004000000264d0c801100964101000800a4094945050100032092048000010402490654902442e027eac14b0300002483bb84000006db700729b42f018280e381495af6647093530021b600880c005b2022000000302a9990260008484a2cc04404ca4a01c925148e2922413892893955a71892e51a4a481292391c91c7000c8000a185204aa03031c9600d6092c90001180226000c8a4f820965b00c2425004902236500344c60c1252242a4061812a805c2c1a80a8103602205952408e2497007295125e54a00204a06e471a91c9111401292d33e271369a6e3493020d0d534936e472369d4b6dee2924925924dad8e4b4996db65b4cd2c011b900b151028450e6afd8ba488c990d290500040004822a0d4812aa1ea842500200000081800c48ac12a048482a285400565821752add001ba7ce726d040301444048003600426051c21fdb31e402b54b094c98a2b9006e80009b9024a0c11406d44e06d4892a8a81002a6d8184026905000040a855f7f11d00c30cb4908dc64c6da9c7580574384980009692dc009c9214d40520408081212a5002060064c80a48884c071d34a46d02ea56275c0c933624322222225b83110230e4919710b2334034c8031c2c3c94b0470092c20bc0008d200492a80192492c02829404b654922541ed9
          else
            if index < 36 then
              0x92c80b1aab200aa2241512a828a85a268d6995136d28060b09124832408a21420950a4c84915254a2cab6d4494060e51b9ad6d2704a284034048a5aa032490490c92d92596c9a4b34924984960d86176dc161ea2fdbffb3e494500dbc0000590c91e4120c5020082d92140021c70ce7400b49b51284aa7080448042a4492312b1303d2126517a8dc88735d36a46c575c937136e46e375ba9a742481244810a68014c292b5275c4cb040c414439224364923b0b663b2b79a34acb642e22ed8c586c640aa0030434cb524904800120824934959000151ba804adad481cce8006194a92093a914925224db6834da0e471a50c85a2e5a518925120912226924c233480608200142400c960b68184c30389041470483645b68583c700f0120122694a35604d2349cb25b1d6e4cdb72c921aa2ac814dd246e2b0b45e4e592408904a651abc22b746b53258a92208c69a49b49a86492db2ed659b7fb5dae6d0c86cb36c4e451824b128058010012580bda893adda80515440a001860a44064d0c00840400a43922b15525952b124a249bcd26aab2a8a256abb282d4d3488ad25146d26e48a3894122698a21249114480480a99248a4b64554924b2c9255154920146d4aa5b0db29045c9126562dda6297448259a569d9127115374d0832b16ae84960851a89d4a48d3adb494ad26d16944954a3718786dc2d14dc8a2a6029508122b0add6496009391882ca2315d866991305daca9ad5b6934c491b89946c86292554824ee8890000292c396914c92e1b46303659b440ba0cb2c789353b1328e899f0b522741161c8835210dc240150c1100000540320300230506142f5000ca400c000000190000002a055c0880868e95402030b8153cf205241028920a1a28275d4a86000e37a10e2c1545500143847949384112653a30000a10800000c6a804194291003a518112132649000814aa0ac002080491c91202c84d135549234a292c40436de1c921322524894b240003d88100320011002a200122a2f621308a8180951444589b668008196d4a460d49206a2a84036dd81d809084041092400040360b00602a80a50e2071605000200040030010d960b03e4dc4d8281508c05c17c9350a0040618443a001a1a1b7a08325a1b6c0248609b6b6000100164945010a1000829f5390c12915908bd00e01524807824920009614c00c002492492c0a804a6e364360b400c086c02851a02ba2d084a54da6c02844924136fb0972492040001413bf1c81c800e60001b4aa8922a2490504815a0369a1c822c200064500000654daa43636dcb4c92cb2590000054000338102522542f0a0402011850881c80101060972a4dbe100036252e4dbf0b7cba8268292a694094614012402344a8012c76b6db4914d4944932924a26aa5615128922d251c49490c94b3626930cc460e7d1
            else
              if index < 37 then
                0x24024694b134a30c926ab6e3eae50a92489c91b7648c16003a0224000a40808a00002a0000b0106f506a3480010068d4960683592492c900356a8084410010890020b0dc91908114850282944a4900124900904b4481800000041928b4948aa4a249082c10054a4836dd6d882152102a94106804a9096082498592417216816da1500060822440860003050810014b6d80d90c3c80890101a060680c20a04000011606a390224228c5843101c49600256df86d01188aa52c1004120020470524360e20204052d80d90c361530036a4922da014d861440c0c001016810c742c30008a84ac365b524921c00282004aa25369355378a2000a240c0c20c6c00003b12954492804a4922300100001208402118040143550402b8050db6e88830da100205ad51596938dc8e9b6b00600017000060320a9189038047408a3612503900b9e6c6400948605058010adbb2d880000018689204040006900e00000f66540000808000c00450896db05900b24d8980dda1360006120500024000d602030385934a9318112a5244a292452d91b4e2ce5910089005002951536e249d6daa94600400144a52240a96491b4e36d052481052d552a967a48db640744000000405168800018000a0018400148550aa8029008000c051b6828c36db1510b53662d56dab2191800481624e4912b6db026db56d552b155754000000b6000c0003100fc20e12510201000051426c849bc8493c84919048189248791424536002094001e1b74b683800000600601849190582001008000670c91804934803b102002000000f04000c00040320200069b6a2b4000402088364002001800002200200085b118512928b6b4292a8592480700192134e220191487482c8000288080036404d1010004200490800620c8966c0090801a9442460b00014a02030057036c01249108c006812072b9491056300f0c25724824015a961b119b61b29d524b2c904205028120a2214080374320208aac4a000222aa6d5695b95036c7203102018f800000d8006700000a40030e00186c8200000831bda4a4b4491292cd6f1101020c94dc8e4a45129248ae2a210a40d8218000c0023c0914045a4c08209a006dc96c9494928001812910928a0c9220953104ec236c924a54a504270d04d375028a80019492510001437a5171437800805828143db8010404234a4094926a365c6aa8d92e361d51200402db803f81094b93700009a1800d0014988a20c47248009391b91fcdb91b491adb4846ac82a81c000148b50049101002428a875141013fb71b76d96560402c76800249318354343105819b0f0273ac0048009209802e92489b4e001002341349b0000c0aa4895939452c4e57a596c4921451ad3240e0725b2cb229051aa955485956ddcde723699652c9bdb49125248aa165b0e79b802492532c96
              else
                0x035500320041e00316050368180086cb0407804600281508c052016087893501707080b400300500c0603036d804900026dad8152a0454272764900804060c02212043240002910009040018180044305c100805028040042064a704175500404492450000066012aa29a4a44e490c92592c00308c1120916000058408008003c14002a14248181000102001b2093ce89b805404028002814000cb023051003499000200728400048060406400e06df2391b81a000083021063703314912130002a4348896a551b4d28d351a52495391182013b6db788184012722924031286601239247048a452d8ad5642310003614b936f00c0674c0a3356007000dbf0332484a88c0921318468440ad84030088841280519356f005b01912400c84c20388000801902008440d10200b54431e26d035930c8548940631b50888000124020160905304a490404a4326a29149
  else 0

noncomputable def referenceWord (index : Nat) : Nat :=
  if index < 68 then
    if index < 34 then
      if index < 17 then
        if index < 8 then
          if index < 4 then
            if index < 2 then
              if index < 1 then
                0x0589c3e4a9c0090c4c8ef89d9880020a09c1eefefac48003060589c3e4a9c014154c8ef89d9880030d4c8ef89d9880030109c1eefefac480070c4c8ef89d98801d2009c1eefefac480010409c1eefefac480010309c1eefefac480010209c1eefefac480010209c1eefefac480030409c1eefefac480020509c1eefefac480030109c1eefefac48004064c8ef89d988002094c8ef89d988003084c8ef89d9880020309c1eefefac48001044c8ef89d9880030109c1eefefac48005034c8ef89d9880060109c1eefefac480080c4c8ef89d988008014c8ef89d98800b0109c1eefefac4802a12300b01300f1030040809c1eefefac480010309c1eefefac480010409c1eefefac48001052eb2c7e4800298010589c3e4a9c002e9060601d5040601e40809c1eefefac482670b0589c3e4a9c002e7022eb2c7e48002802b0589c3e4a9c002d84909c1eefefac48802e80c0589c3e4a9c002d5014c8ef89d988002d9100589c3e4a9c0243709c1eefefac4861f390589c3e4a9c001b04f00019801b509c1eefefac59c340709c1eefefac484240109c1eefefac4843d0509c1eefefac48421472eb2c7e48024010589c3e4a9c00784010412020e070136180736160c46ebd3d5cf9ae3c505db22069008f04a300b030c0301aa0002af4603bafc8202d22d040742002b018c040431002b0b00320200392a01a01401001801ab0589c3e4a9c003014eec28013041020589c3e4a9c41b01041a010c2f020c070109c1eefefac4b2230132220309c1eefefac48001033036020589c3e4a9c013014c8ef89d98801c110c160e09c1eefefac48002044c8ef89d9880040609c1eefefac480010409c1eefefac480030409c1eefefac48001054c8ef89d98801703029001050c980105029002104c8ef89d9880090d4c8ef89d98800f1009c1f2c7e2b480080103c8e7f080070209c1eefefac480010209c1eefefac480050909c1eefefac48001034c8ef89d98803e0802900a130c9801050290020b029005060290070e09c1eefefac4800301002e0609c1eefefac48006010c9802060c98030509c1eefefac4800a050c9802060c98040209c1eefefac48001030c98070309c1eefefac480030509c1eefefac480080b09c1eefefac4800c0202900205029002070c9801034c8ef89d9a901b014c8ef89d98801a0109c1eefefac4803e01029018200c9801020c9801020c9801020c9803010c9801060c9807080c9803040c9803054c8ef89d9880020109c1eefefad0980b020c9802030c9809024c8ef89d9880030109c1eefefac480050109c1eefefad09803080c98280109c1eefefac480010309c1eefefac480010309c1eefefac480050609c1eefefac480020509c1eefefac480010309c1eefefac480060809c1eefefac480030409c1eefefac48001110080
              else
                0xd3d5cf9ad88d1b890146ebd3d5cf9ad88d1b89102eb2c6b5c21b820f0e15a90e029402c8010cb802c80346ebd3d5cf9aef951af5042eb2c7e480390f03c8e7f1ae15941034390201fc580201fe64170589c3e4a9c013100589c3d9baac14d8040589c3e4a9c00a01002a010589c3e4a9c81bc90409c1eefefac4e01be2054c8ef89d9880060709c1eefefac480010309c1eefefac480010509c1eefefac48002050589c3e4a9c0090a4c8ef89d9880020501fc250109c1eefefac48002054c8ef89d988005024c8ef89d98981b9a0609c1eefefac480010309c1eefefac48002084c8ef89d9880030109c1eefefac480050409c1eefefac4e01b860b0589c3e4a9f401a5013401a40101fc02a0020589c3e4a9c001ea53000448002207000b02021b011e0185016e0194010cb401821c07fa1798160be60b124c8ef89d9880130303c8e7f080050203c8e7f080050f09c1eefefac480030509c1eefefac480010309c1eefefac480110d09c1eefefac480070b4c8ef89d98800f0109c1eefefac480200c019e100504021209c1eefefac480030109c1eefefac480030109c1eefefac48005040ce8030209c1eefefac48001072eb2c7e48005ae2c46e291e6d0a088b10e9a0946e291e6d0a0a0a50f816646e291e6d0a09ff50ec82436075f00120102161a4c8f9ea6bae20cdf390405190202863316dfc68993d7b8be041116dfc68993d7d0a41d1016dfc68993d7d0a4226016dfc68993d7d0a41b11040a0504fe8010b21a1de38bc19e8aad0bb00103f8f1b3b7dd9c9b0bbf0600128e392eb2c7e4800d0e4c8ef89d988001064c8ef89d9880080a09c1eefefac480020109c1eefefac48002062eb2c7e480140c3606093011020589c3e4a9c006014c8ef89d988007040c06044c8ef89d9880020a09c1eefefac480010b0589c3e4a9c00a014c8ef89d9880191a4c8ef89d988007084c8ef89d988001054c8ef89d9880010609c1eefefac480010509c1eefefac480020109c1eefefac48003060589c3e4a9c00d0301a0138a0300500109c1eefefac4826a03004d044c8ef89d98800201023b02004b01025702068e13a801020481024c8ef89d9880030109c1eefefac480050409c1eefefac48203e8060589c3e4a9c0191a09c1eefefac480010509c1eefefac48003060589c3e4a9c00d0e0589c3e4a9c0030509c1eefefac48001064c8ef89d9880030509c1eefefac48001084c8ef89d9880030109c1eefefac480060709c1eefefac48001060589c3e4a9c002a501a102160104172b0009905b4c8ef89d988002060589c3e4a9c014154c8ef89d9880020316dfc68993d7b8cc020301a1e0c1e3c8c49a0f0116dfc68993d7b8cc12034c8ef89d988004014c8ef89d9880050109c1eefefac480080a09c1eefefac480010509c1eefefac4800105
            else
              if index < 3 then
                0x06014c8ef89d988007034c8ef89d9880050e09c1eefefac48001044c8ef89d9880030409c1eefefac480010401a1e0c1e3c8c6a22980090589c3e4a9c002040589c3e4a9c004014c8ef89d9880050f0c2e95022688d8c0018a0103c8e88aa014c1013604111de38bc19e89e50da0071de38bc19e89cd0d89141de38bc19e89cd0d8e0103f8f1b3b7dd99c70d96110ffd9082a9a30ce0350598c60abd0f01eef09b8594890cf2030ffd9082a9a30c880204188d0a362da7032eb2c6b4c418ab200c20060e0b010e0e040c16080408070ca42cf82809c1eefeffba8007cf0b0404340cd42caa0d6e1308040307040a0f3082d0e783dd8f9922880202902c83020875030cd42c810302750402902c801b02902bee0c1de38bc4d985dd0cfd0b02902be8060cd42be5040cd42be30602902bdf010cd42bdf630cd42baf4e0ca42aef56362ab31d362aa81c362a9a1702902a9033029029ed032eb2c7e4800d064c8ef89d988612410cd429e120029029c9010cd429ca018004f68205b76e0c9a289d060433030ca4289a40029027e806029027e80b029027e206029027e027028427c21116e987f89691fae40116029027b4180cd427a2330c8e16c30216dfc68993dcbb8416d00b50dc17050581d613040665030bd4019805000193536e480b0cd426b1360bea25cf0c6e2004041809042102040501040805040e0504151f46ebd3d5cf9acb8b0abd020589c3d9c6f426b90201eef09b8595f50aa1011de38bc19e94ef0abb013626b001029026b81b04260a0cd4269f4601eef09b85949b09bd011de38bc19e8aa709da011de38bc19e8aa70994011de38bc19e8aa50aef0103f8f1b3b7dd9bf30b982a2688d5a20298121de38bc19e89dd02d31546ebd3d5cf9ad68524814f01eef09b85948b03ed201de38bc19e8ad323c9111de38bc19e8b83239d0103f8f1b3b7dd9fc5239e7203c8e7f884014e46ebd3d5cf9ab89502018f16dfc68993d7cfd0039f0a16dfc68993d7d08a03e44916dfc68993d7db9c168b0116dfc68993d7db9c168d0116dfc68993d7db9c1693181de38bc19e8ad31fc05d46ebd8df92f3eccf1edd02058284280746ebd8df92f483a503be0546ebd8df92f483eb038f050bde1fb2040582981b02058298183546ebd3d5cf9ad6d91fb60609c1ef82b5cc8608a204361ef701029020d80303c8e88aa0191a0589c3e4a9c0020a0589c3e4a9c00f144c8ef89d9880050109c1eefefac480070d03c8e88aa02b300589c3e4a9c0040609c1eefefac48001070589c3e4a9c0494a4c8ef89d9880040509c1eefefac480010b4c8ef89d9880040109c1eefefac4800a1003c8e88aa002e5522eb2c6b4f41cdf053401ff030589c3d9bc9c1cd81f1de38bc19e8ae31cba0903f8f1b3b7dd9e951cb41246ebd8df92f3eb9101ae650c043746eb
              else
                0xe4a9c00c0709c1f2c7e2bfd4010403c8e7fbd612020589c3e4a9c0020409c1eefefac48001074c8ef89d9880020109c1eefefac480040b4c8ef89d988001074c8ef89d9880020409c1eefefac48001040589c3e4a9c026030cd433f81603f8a5a4bfc0d3a53ca50846e291e6d0a580ad3c9e064c8ef89d9880020409c1eefefac48001030ba80dbc0409c1eefefac48001034c8ef89d9880060109c1eefefac480090f03c8e88aa006ca04029033be2b3633af410ca433890192040e48003e114c8ff0cad69015ad0200440104370e029031fa2510028817040b0404080d000f870916dfcb92d7b0e4d42c9304040a98010e0fa6022688d6c033e2641dde85c6a1d1870ce41103bafcb803e47403f8f1e1eaa3cc973c92170583841b834603c8e7fca40380250cec19e6010cec19ea1603c8e88aa017150cd42fcb030589c3e4a9c00203362fc80102902fd1020589c3e4a9c00b0902842fbf010cd42fc9044c8ef89d9880040109c1eefefac48005060bf42fb504058d948feea808f3010589cba7e48808f2014c8fcac2809a1e9b022eb2c7e48001840e16dfc68993d7c2e82fe00516dfc68993d7c3982fdd5009c1fa9df4f8ee27b7022688d49a27bb0103c8e7f0e627c11f2eb2c7e480050103c8e7f0a01c8f0203c8e7f0a41bf20303c8e7f0921d8b024c8ef89d988002072eb2c7e4800e0f03bafcb676054c8ef89d9880040516dfc68993d7c29004cb030589c3e4a9c0030509c1eefefac48001054c8ef89d988001044c8ef89d9880060709c1eefefac48001050589c3e4a9c046470589c3e4a9c0030401a1e0f0968ef49a2ccb0109c1eefefac48001040589c3e4a9c0050809c1eefefac48001084c8ef89d988006014c8ef89d988007014c8ef89d98800b0109c1eefefac4800e0903c8e7fc980a0816dfc68993d7c2842cd90109c1eefefac48001050c0588012eb2c7e4800d012eb2c7e48025010589c3e4a9c002f72109c78098f1b2d216f30209c1f6d58d89922c92572688d68a0a93140c980abc16001c190434a40101a2acd0dbe5d8ee020116e987f892d1e894020316e987f892d1e8940142028c0dcf3d1de38bc19e8a8515ea0138129b0103f8f1b3b7dd9c9b35e42301a00910029015a1074c8ef89d9880060a3629ce0102902bb4044c8ef89d9880020d09c1eefefac48001072eb2c7e48007084c8ef89d988001074c8ef89d988001040589c3e4a9c0040809c1eefefac480010603c8e88aa0040a2eb2c7e480030a4c8ef89d988001050589c3e4a9c006010407064c8ef89d988001034c8ef89d9880020109c1eefefac480020803c8e88aa0240103c8e88aa04f502eb2c7e48002080589c3e4a9c005064c8ef89d988001034c8ef89d9880020109c1eefefac480020c0589c3e4a9c002090589c3e4a9c004010589c3e4a9c0
          else
            if index < 6 then
              if index < 5 then
                0x3b86024c8fcac2808a020109c1f6d58d89963aef0201a1e0c1e3c8c0ec020509c1f6d58d889c060101a1e0c1e3c994bc24a00116dfc68993d7c2b43ae70501a1e0c1e3c8c0ec030216dfc68993d7a490033d0c368c013636a20e03f8a5a4bfc0848145951346e291e6d0a087f5458e17029036a0170cda369c0b0284369b010cd4369c0503f8a5a4bfc0848144d60946ebd3d5cf9acae541ce0546e291e6d0a087f544d10804f68407cf012ca68e07e1022688da8c0893021dde81fdb9e0e744d70346e291e6d0a087f544e72801eec1e8bdb087168e0146e291ea9987e2b3169e1101eef09b85949940f4011dde81fdb9e0e743cc1b1dde81fdb9e0e742f80202903785030cd437840246e291e6d0a087f542f5030bd41abb0150f41abf0f2688d6900fc9020bda25a003029036fa0316dfc68993d7a490010b4c8fcac2808a0d0a09c1f6d58d899037870209c1f6d58d899638ba0209c1f6d58d889c080109c1f6d58d889c121309c1f6d58d889c020716dfc68993d7a490010609c1f6d58d889c070109c1f6d58d889c030101a1e0c1e3c8c0ec070801a1e0c1e3c8c0ec010409c1f6d58d889c040516dfc68993d7a490010501a1e0c1e3c8c0ec010409c1f6d58d889c040516dfc68993d7a490010501a1e0c1e3c8c0ec060116dfc68993d7a490010616dfc68993d7a490020116dfc68993d7a490020501a1e0c1e3c8c0ec030116dfc68993d7a490060b01a1e0c1e3c8c0ec03061de38bc19e8aa34394011dde81fdb9e0e743930103f8a5a4bfc0848143e1042688d8c003012688d8c215e001042aa60203c8e88aa415f9010415f8010e2acd032688d8c005010589cee2e0860db4020e168101042af3020589cba7e4820dd2020589c3e4a9c0020309c1eefefac48001084c8ef89d9880010509c1eefefac48001020cd438c1082eb2c7e480763f0c12e6011de38bc19e8aad47d5370589c3e4a9c0101309c1eefefac48001040589c3e4a9c0161709c1eefefac480010409c1eefefac48003050589c3e4a9c00b0e09c1eefefac480010709c1eefefac48001054c8ef89d98800a0c09c1eefefac480020603c8e88aa07f0f09c1eefefad08618c4714cbdfd89e48a0ae7014c8fcac2808a0ae60109c1f6d58d889c0c8a0109c1eefefac48612020589c3e4a9c00c180589c3e4a9c059540d8421d3064c8ef89d988003044c8ef89d9880030709c1eefefac48001094c8ef89d988009014c8ef89d98800b0109c1eefefac4800e1603c8e88aa0300f0581b20fb42402903586020589c3e4a9c00a0504f68e0a0909c1eefefac480030703c8e88aa031020cd434f709308c8dccbbc3acb943a7040bf434e81109c1f2cb9dbce01abd1203c8e88aa03a2501eef09b85e2fd3aac0846e291e6d0a58b853d8f102688d5fc1a022eb2c7e48005010589c3
              else
                0xe38f8a85fac528de080601cb011201dc5103f8f1b3b7dd9a910585490589cba7e48019fd0303c8e7f0ec1d8c052eb2c6b4961d8c1416dfc68993d7ace028ed0409c1f6d58d948025c20346e296f093f9ae8932922e4c8fcac2808a1cad020192d1d5d8c107800101a2e0d0efba8907d3030ffd93bda5a307b00f03f8f1b3b7dd9a9102f20646ebd3d5cf9ac0d502e817149c8ba8acd89d0b3846ebd3d5cf9ac0d502950c0af3c4dac5a127dc0101a2e0d0c3948b28e4020ffd9082a9a125b8011de38f8a8684fd020146ebd8df92f3ebc13bc60346ebd8df92f8ce91010601eef0c18de8993a91021de38f8a85faa53a810346ebd8df92f3ebb53bbe041de38f8a85faa53bb20103f8f1e1eaa3cbf33bbd0301eef0c18de88b26a3020c05c0013805d1020c05e90100449f022eb2c7e4804cd8010052871004081b02d790f1d494db8d1997032eb2c6b4904f9c1914a194ec918ce1438e0a2688d49c39aa0103c8e7f0d824ed0103c8e7f0d825a5012eb2c6b38e25ac1703c8e7f1cc3ab10103c8e7f1d039810b2eb2c6b3d424ca282ca7a201c1100027013082cbddc083de89078a023082cbddc083de8907814f09c1f6d58d888050de0416dfc68993d7b8d850f22414a194ec91829916f20503f8f1b3b7dd9fe301da0146ebd3d5cf9aed9d01d80f1c370302d790f1d494dbbf17ff5114a194ec9181c146c42402d790f1d494dbd516c301308c8dccbbc3a7f916c304308c8dccbbc3a7f317af39308c8dccbbc3ceed46b4031de38bc19e89f3090a1de38bc19e89f30c1103f8f1b3b7dd99f5030146ebd3d5cf9abfad040546ebd3d5cf9abfad021146ebd3d5cf9ac099521b001c2646ebd3d5cf9ac099181a46ebd3d5cf9ac099020346ebd3d5cf9ac09901282688d8c008be09303bed0a50e02c8a1301a1e0c1e3c8c4803edb0416dfc68993d7b7f43ed80701a1e0c1e3c8c4803ed506363eb6034c8fcac280885c0e09c1f6d58d88a45c230589cba7e4823c014c8fcac28088650d2ca68c15fe0d50d82bd3030c3d8e02323d8e0102923d901a2ca68e11b9600cd439a6019b4c8fcac2808a0a0209c1f6d58d889c151301a1e0c1e3c8c5e43bf60116dfc68993d7c3943c860516dfc68993d7a490010316dfc68993d7a490010509c1f6d58d889c030101a1e0c1e3c8c0ec04010cd83c830416dfc68993d7a490010416dfc68993d7a490010401a1e0c1e3c8c0ec020116dfc68993d7c2b43be10401a1e0c1e3c8c0ec040101a1e0c1e3c8c0ec050116dfc68993d7a4900503040a0404070516dfc68993d7a490010801a1e0c1e3c8c1d00a0b16dfc68993d7ceb43bd62434258a2f2ca68e09b71d0589cba7e4b824b1014c8fcac2828a24bc024c8fcac2808a06014c8fcac2808a030109c1f6d58d889c0701323af30209c1f6d58d89963aed030cd8
            else
              if index < 7 then
                0x2b0609c78098f1b1f63e0901a2acd0dbe5da903b290589c799a4b019ee020589c3dec6a4548c0b09c6f8c2d3f89426b73000582000763709c1f6d5928a925eea0201eec28ef2aa971bfb184cbdfd89e6863dd1261de38f8dc0f68f22a70103f8f1e290ac9ee322c30c300d020c081303c8e7f0b0070530060c0ffd9082a9a50bd8022ca68e08ca0501eef0c18dea83179b051de38f8a8685d350e60201eef0c18dea831ac1062408061de38bc19e89c708c81503c8e7f0a0170d0043022688d6860ecd072ed8d0b89c49880f2ed8d0b89637d704058d8ccc9a8e37e10f09c6f8c2d488ce6281080ffd9082a9a50bc53f01eef0c18de8971f9001c6308c92d5ff9ce2b95f82340589cba7e4822388040589c3dea2d418062eb2c780f015034c8fcac2808a2384022ca68e02e10103bafcb403880101a1e0c289d1e69022f5020002db0e01a1e0c289d1e6b422ef0c2eb2c780f001072eb2c780f002040589c3dea298012a09c78098f6b396123a0e0a0201a2acd0dc92d2e860a0050e061701a1e0c1e3c8c1e421f1524cbdfd8ab2f633bb0503c8e7f0a401b111300f020c081503c8e7f0b0070530071501a2e0d0efbc8711cf034cbdab8ff2b057830709c6f8c68ef9e456fd1403bafcb63687012688d680368e3c2eb2c785825df40316dfcb92d7b0c9e020bc21308c8dd084ab97a31bc803308c8dd084ab99931bd702308c8dd084ab99931bd6124fc016f70602943c04383b084c8fcac280881fde0b0589c3deab8035a70d16dfc68993d7cb901ff90204fa8446db0238431d09c1f6d58d88a81fe01c01a1e0c1e3c8c1e41fd51c30111a0baaa5c5f9512201a2e0d0c394830d9e1f14a194ec9181c90d840f649eacf0c10d88020ffd9082a9a1311401eef0c18de89143a80603f8f1b3b7dd99912b87060e150304090404060b01eef09b85948104011de38bc19e89c10a0136170346ebd3d5cf9ab4b5020536140236130201942b96012dd4588e0246ebd3d5cf9ab481020103f8f1b3b7dd99952b920246ebd3d5cf9ae1d558890303f8f1b3b7dd9881030146ebd3d5cf9ab481060809b02b8e0246ebd3d5cf9abdb12b8c091de38bc19e89f307971a46ebd3d5cf9ac0d506e90502d790f1d494d8a527d80146ebd3d5cf9ac0d506e72646ebd3d5cf9ac0d506df0316e987f892d1e6900bb0144cbdfd8ab2e60dd40201a2e0d0c3948327b80716e987f892d1fbf448901909c78098f6a7d00da80416e987f892d1fbf447fe4c16dfc68993d7a28810df0c0589cba7e48210dd020ffd93bda5d302fd0246e296f093f9a7fb52c20446e296f093f9a6e552c31646e296f093f9a7f550da0446ebd8df92f3ebfb51c20746e296f093f9a6e550d20b46ebd3d5cf9ac0d50493090589cba7e4b010ac014c8fcac281fa10be4046ebd3d5cf9abff50697091d
              else
                0x8ef89d9880040109c1eefefac480060b4c8f9ea5ecf2598a012688d4f259890103c8e7f4ba59ff024c8ef89d9880090a09c1eefefac480010309c1eefefac48002044c8ef89d9880130b46e291e6d0a589f545f30503c8ecf0a263fd0409c1eefefac480010409c1eefefac480031709c1eefefac4800c114c8ef89d98800b0109c1eefefac480241d46ebd3d5cf9adf915dfa0809c1eefefac480010509c1eefefac480010309c1eefefac480010703bafcf801e20201eef09b85948709a21909c6f8c2d8dc904c8c0646ebd3d5cf9abb85078c021de38bc19e89e507f20103f8f1b3b7dd99b5098a0303f8a5a4bfc0879102cd25300b0502ae04bb031004b92a03c8e88aa6059a02649eacf0c306ce1401a2e0d0c394a506c60602d790f1d494e1b106c304058d948ff9f24799023606200e050a0880091601a2e0d0c394a506a4030192d1d5d8c106a80714a194ec9181f506a30102d790f1d494da8306a6021de38bc19e8b8f06be0a09c1eefefacfe225030ffd9082a9a106a8014c8ef89d9a900307308c8dccbbc3d7c106c71602d790f1d494da9105f1443082d0e780a6f29b69bf4301a2b2c484848121f60246ebd3d5cf9afc8107ad0746ebd3d5cf9afc8507aa1d0bc0062f01a2acd0dbe5dcb406b10116e987f892d283c606b12803f8f1b3b7dd9ce105ea0103f8f1b3b7dd9cdb05f00146ebd3d5cf9acfa105f23246ebd3d5cf9adaa105cd0246e296f093f9c2976d832601f6070b0ba60b040ba60a23300d050ba60f130ba6052809c1eefefadea0011046ebd3d5cf9ab6a902ef02308c92d5ff9cb5c129a1120e021101a2e0f6cbe8832dd70714a194ec9182a1058e011de38bc19e8aeb01970103f8f1b3b7dd9ed101a3040af3c4dac5a9068f0303bafcf81ea34416dfcb92d7b0c3822d85044c8fcac2809204f50109c1f6d58d88c004f71716dfc68993d7e88004eb0616dfc68993d7b4a0049e101de38f8a8685af40d81a0801be201a2c0101802f091a280101802906308c8dccbbc39ec93dfc0a000198264c8fcac280a40f4c09c1fa9df4f8a026b20d36092903f8f1e1eacff3f163b20e03bb88b821c30d0404171de38bc4ddfcd90ff70903f8f1b3dde5f1eb12fa0146ebd3d99882c6e112fb1200039807005f1309c783e1d9a1d81b860101a2acff8eac89c01b880446ebd8df92f3d4bd1b80112ed8d0b8923bca020589c79fa6d81bca060589c3e4aad83bb0018909c1f6d58d88d0675509c1fa9df4f8ac19b60116dfcb92d7b0eee43aad0701a1e0f0968ef1a827f60f01a1e0c1e3c8c784070816dfc68993d7c8c0040116dfc68993d7c8c0050116dfc68993d7c8c0030701a1e0c1e3c8c784040116dfc68993d7c8c0060116dfc68993d7c8c0080d09c1eefefac5f60230006f1d4cbea39388d61ab60e16e987f892d1efe2
        else
          if index < 12 then
            if index < 10 then
              if index < 9 then
                0x034c8ff0cad48432a81346ebd3d5cf9ab4bd1dde0246e291e6d0a4e6a523e01e01a1e0f0968ef0d433fc0209c1fa9df4f89035af0101a1e0f0968ef0d435bb0403c8e88aa050010589cee7d680138d184c8ff0cad4821ace1a4cbdd198c9b652f10f09c1fa9df4f89e21d30101a1e0f0968ef18221e70a0002c4024c8ff0cad48a26e2020589cee2e08237b5014c8ff0cad48a3bd302004b820103c8e88aa002011de38bc19e95c15aac020589c3e4a9c002092688d4963abf0203c8e88aa020060589cba7e4b402e60101a2e0d0c3948931b21f308c8dccbbc394831cba0409c1eefefac480440f0589c3e4a9c0590c0589c3e4a9c06a034c8ef89d9880690c09c1eefefac4860c1b46ebd3d5cf9ab68330a90c16e987f892d1efd007e10e308c8dccbbc399f130f20714a194ec9181e530ca0102d790f1d494d99930dd374c8ef89d9882040509c1eefefac484010509c1eefefac4840203308c8dccbbc399f130dd0503c8e88aa003a51b03f8a5a4bfc0d0ad26fa111dde81fdb9ebc926f9021de38f8a8af0bb63fc2703f8a5a4bfc0d0ad26d80301eef0c18dea970efb0203cca386a417d1012ed8d0b8a617e60216dfcb92daf0e68675a62e0ffd9082a9a107081de38bc19e89c1020116e987f892d1efd6080746ebd3d5cf9ab481010801eef09b85948b13011de38bc19e89dd270601a2acff8eacdfa644d9081de38bc19e89dd111a03f8f1b3b7dd98ed040103f8f1b3b7dd98ed050146ebd3d5cf9ab891050646ebd3d5cf9ab891010303f8f1b3b7dd98ed030146ebd3d5cf9ab89103192eb2c784be1cc80a16e98d81d9eb98a21ac92b0053dd0102d6c4e3828097b12db7100cc61c02041907149c8babe7d5b931933603f8f1b3b7dd98c348d40d03f8f1b3b7dd98b948db03149c8ba8acd9b35a950c03f8f1b3b7dd9bed5f930b03f8f1b3b7dd9bff6097031de38bc19e8aa560920103f8f1b3b7dd9bf3609d0301eef09b85948b50fc022eb2c7e480030103bafc925cf3012688d4c25d8702045a014c8ef89d9880040503c8e7f2b25df6032eb2c7e48008040ba40282014eec02ec020c03f802044f014c8ef89d9880070104a84b05199603f5023603f4022eb2c7e480110c03c8e7f8866ebe040c03f6020589c3e4a9c0050709c1eefefac48001040589c3e4a9c00c043603eb033603e9063603e5024c8ef89d9880020909c1eefefac480030a4c8ef89d9880030424b603ab1009c1eefefac48001040c03db022eb2c7e4800c010589c3e4a9c002c60a0402db1e03bafcb603cb2603bafcb60397554eee180104f6b4183a3602931c1de38bc19e8ac55ff80103f8f1b3b7dd9cfb60814c0589c3e4a9c01e1746e291e6d0a093d16fe7084c8ef89d9880030509c1eefefac480010309c1eefefac480010609c1eefefac4b40a013409034c
              else
                0x070e0603360d04360a2101a2acffb4b5afea47a91714a194ec9683a325854902d6c4e2dbf7c1f91306041f0336310e04110636260336242d2ed8fdaee60c8d082ed8d188e65f91310589cba7e48028f80916dfc68993d7a1b429b90709c1fa9df4f8e669a2054c8ff0cad48a41c70201a1e0f0968fc2905df90c02d6c4e38280e6b53ce90309c1fa9df583f45e821604040a0192abcd808324c20203bafcf802880636042d0589cba7e480100e46ebd3d5cf9ab5b507c90316dfc68993d7a0b6020d03f8a5a4bfc080a107c9040589cba7e480030436051009c1f6d58d8880020336070516dfc68993d7a0800108345e9e010589cba7e4b45e9d080e0501360e02040603360c0416dfc68993d7a080011a16dfc68993d7a080010909c1f6d58d8880030416dfc68993d7a080010716dfc68993d7a080010401a1e0c1e3c8c080011216dfc68993d7a080010702d6c5918eeaeca31ecb0d01a1e0c1e3c8c08215210001a10101eec1e8bdb08d7dbf032eb2c7e480020301a1e0c1e3c8c080140609c1f6d58d888619022eb2c7e48002090589c3e4a9c0020509c1eefefac48001044c8ef89d9880010816dfc68cdcbfa88c4baf014c8ef89d9880020109c1eefefac480020703c8e88aa001dc0809c1f6d58d8880020e149c8ef199cae11df81c3025c7010589cba7e4b025c6010589cba7e480030e16dfc68993d7a080010601a1e0c1e3c8c08001261dde81fdb9e0b1699b11183c960109c1f6d58d88983c95124c8fcac280801c1001a1e0c1e3c8c082280b14a194ec9684a11cf330044d0101a1e0c1e3c8c080010501a2acd0dbe6a6ec01800101a1e0c1e3c98eec7f044c8ef89d9880020409c1eefeffbab0018e0104f6b0018d032eb2c7e48009012eb2c7e48013010589c3e4a9c033010ba4150409c1eefefac4b001840c0442130e1c0116dfc68993d7a080010516e987f892d1e4b6480116dfc68993dc96b64a0a4c8ef89d988001044c8ef89d9880070809c1eefefac48001050589c3e4a9c00d0107d472f50101a1e0c1e3c8c7d472f40c01a2acd0dbe5d880050101a1e0c1e3c8c08004012dd472e8014c8ef89d9880020316dfc68993d7cdd472e40609c1eefefac480020501a2acd0dbe5d880120101a1e0c1e3c8c08011044c8ef89d9880030416dfc68993d7a08017024c8ef89d98800d1009c1eefefac480010709c1eefefac480050a2688d8c02d0616dfc68993d7acd46bf50a16dfc68993d7acd46bef040589cba7e48032e6150589cba7e4b459b4014c8fcac2808c6bf4020589cba7e48035f5020589cba7e4803af1012688d8c06c0401a2acff8eac89c025880700080346e291ea998cdd8502b0031dde81fdb9ec8379dc0746e291e6d0a594b579d9040192abcd808d24910401a1e0f0968ef4806c8f1016e987f892d1efe205de
            else
              if index < 11 then
                0xfdbee1c11dc30301a2e0d0c3e4f507bb0416dfc68993d7a5d24a941d01a2e0d0c3e4f507930f01a2e0d0f08ae302cd0f308c8dccbbc3c2b50188e8200192d1d5dabf29d2022688d8c010014ee809fa0b03f8f1b3b7dd9df10188cd0326b4fa8c740203bff2841b012eb2c7e48010014c8fcac281f40bb70801a1e0c1e3c98fb00cf30803cca2ecb604fb022eb2c7e480020516dfcb96a098bdd20ea50326b4fa8c620203c8e88aa04f1301eef09b85948b03b40601eef09b85948b12f530058d8cc19cd42a0203f8f1b3b7dd9bf374f70301eef09b85948b62ee022eb2c7e48004010003e1010003f6010004830200049a030589c3e4a9c002090589c3e4a9c019011de38bc1a38b9128b40103f8f1b3b88a90b512a61446ebd3d5d2dab9f962be044c8ef89d9880020104f6b00d023002054c8ef89d9880050109c1eefefac480070e03bafcf801be0102d6c5918ebec897079b0603f8a5a4bfc0d8912ec80703f8a5a4bfc0d8992ff51209c6f8c2d987a02f9e0e0ff9c79aaad11aa71002d790f1d494d9f172f101308c8dccbbc39fa972f80514a194ec9181f173e1030af3c4dac5a361c1020ff9c79aaad11ad80716dfcb92d7b0e8e41ed50301f6050a01f6070d01a2b29dfbb29506c90209c6fc8efbe8e02c931f00133101eec1e8bdb2952dcc032688d8c0220d46ebd3d5cf9ad7950185d4164c8ef89d988002062eb2c7e4800c0f4c8ef89d9880030402ac08ad042eb2c7e480020901a2e0d0c3948126e90101a2e0d0c39481068d0114a194ec9181c1068e0801a2e0d0c3948106900101eef09b85948126d8012eb2c788b427880714a194ec9181e53df30303c8e88aa0770f01eef0c18dea971eae022ed8d0b8a627811501eef09b85948b0fcd3303f8f1b3b7dd98c359e01a03f8f1b3b7dd9bf371a70301eef09b85948b5fc9022eb2c7e480380616dfcb96a098c2a404f80303cca2ecd405a10f36051546ebd3d5d2dad6a50183da072ed8cfd6b431b0022ed8cf87d440e30309c1faa1aff4d406be014c8ef89d9880070909c1eefefac48002050589c3e4a9c006072ed8cf87d447dd0201a2b29dfbb1fd2afa012ed8fc80d824a901058d9081b19024ab0e01a2b29dfbb1fd04fd08149c8ba8ace3f53eae020589c3e4a9c01e011dde81fdb9ebd12af60903f8a5a4bfc0d2b50fa90d03f8a5a4bfc0d28558f90346e291e6d0a596a56eeb0303f8a5a4bfc0d2b562ec024c8ef89d9880020104f6b00d023002054c8ef89d9880050109c1eefefac480070330070509c1eefefac480020803bafcf803c4011de38bc19e8a9116ca0403f8f1b3b7dd9ba716c807201bba07201bf613001dda020ba6eac9b115e00109c783e5949df6041526b4fec221c50f00190f03f8f1e290aced9506c90b1dde85c9e1c2cf45de0103f8a5d3988f86e345f9
              else
                0xdfc68cdcbfa3f854c1034c8ef89d9880040109c1eefefac480080216dfc68cdcbfa3f254e30216dfc68cdcbfa3f854cf0516dfc68cdcbfa3f254ff0301a2e0d0c395fd38b20146e296f3e09c8ea504b20301a1e0c289fe90d82fe51603f8f1b3dde6c2f553cc0501a2e0d0c395fd10c70346ebd3d5cf9fbef149f207308c8dccbbc394b76ede06308c8dccbbc394816ed809308c8dccbbc3acd56ecc0a1de38bc19e8aaf6ec30703f8f1b3b7ddeafb018583010c050e2eb2c7e48032010589c3e4a9c001d80c1de38bc19e95b96f970201eef09b85968d7ab20109c6f8c2d491fc01ef0446ebd3d5cf9fbf816fc80703f8f1b3b7ddea9f6fc60603f8f1b3b7dde9bd6fb00d46ebd3d5cf9fb9b16fa90146ebd3d5cf9fb9b16fa5041de38bc19e959137df0103f8a5a4bfeca98906f71a03f8f1b3b7ddeab5098e0146ebd3d5cf9fbdf3098e1403f8f1b3b7ddeab51a980204f78035cf331de38bc19e94e101948a0103f8f1b3b7dde9996eeb1603f8f1b3b7ddea8562ea021de38bc19e96ad7ab70246ebd3d5cf9fdaa578da0946ebd3d5cf9aefd975be1e0589c3e4a9c0170109c1eefefae8b038030589c3d9abae06070589c3d9abae030d03c8e7f0b210010589c3e4a9c0080b09c1eefefac480020809c1eefefac48001054cbdaae3c9f406014c8ef89d9880050109c1eefefac4800b012eb2c6b1f4030b0589c3d9abac040209c1eefefac48001052eb2c6b29009014cbdaae3ca900d012eb2c6b2900c020589c3d9ac980f014c8f9ea5ec801e012688d4801d0103c8e7f08022034c8ef89d98800403058d8cc19c98570303c8e7f080280109c6fc8bbbe0983201058d8cc19c9831024c8ef89d988013012eb2c6b2900e0c0031070589c3d9ac9801042eb2c6b2900a020589c3d9ac980a0c2688d4802301058d8cc19c982a0103c8e7f08029024cbdaae3ca9007014c8ef89d9880060109c1eefefac4801a012eb2c6b29004050589c3d9ac9801020589c3d9ac9801020589c3d9ac9801050589c3d9ac9803010589c3d9ac9803050589c3d9ac98010909c1eefefac48001030589c3d9ac98050109c1eefefac48002092ca6a001a0010581a002ab0203c8f2f9c001810726b4fa8001cc0103cca2eca44efe0c03f8f1e290aca38501d30d01a2e0d0c394a509861601a2e0d0efba93049c0301a2e0d0efbc8747ea062eb2c782a2698511308c8dccbf83b4b50189bc0303cca2ec8001be1c0192d1d5d8c32c91030af3c895c1a907ed020ffd9082a9a929bf0304f684299a020ba6efbf8107e90207ddf7cfc12aad0203c8f7fae04a020ffd9082a9a7228a020581a0460309c1f6d58d88b60a150192abcd808122930203c8f2f9c00acc0203bafcf8018b0801eec1e8be80d71dbc0a03f8a5a4bfecf5e11d850946e291e6d3dfe6e11d8a0d1dde81
          else
            if index < 14 then
              if index < 13 then
                0xf0e03ca2011de38bc19e95c13ca1010001890246ebd8df92f8ca8101040589c3d9c1e83c990146ebd3d5cf9fcbe93c9801380180060ffd93bda5a372d6020ff9c79aaaa126f9080589c3d9c8e42bfb0301eef0c1ba90950b890201eef09b85969509cf021de38bc19e95913cf801308c8dccbbc896c5149f0403f8f1b3b7ddecb13cf0041de38bc19e95f13dbb06308c8dccbbc8ace113ff0602d790f1d495acd114ae03308c8dd087eb9ee50cce0a01a2acd1829ba6d039c215188c080504141e308c8dd084b0a2c90ca00701a2acd1829ad9b46dd40502d790f1fa9e81e50d9e0a0bb80199a20701f002130ffd9082a9d53c9b0101eef09b8596953d83032688d8c04e012eb2c6b29002fd120589cbacda8457ad074c8fcac280844c930103c8e7f0b602fb034c8fcaeea68e57a50103c8e7f0b602fb06149c8babe7d4e70f8d030ff9c79a9f830184024c8fcac280820ce30101a1e0c1e3c8c0920ce90e09c78098f1b1cc3eaa0509c78098f1b1d83ea70101a2acd0dbe5d8e63eac0809c1f6d8c88fc030a20101a1e0c1e3c990b23fff030589cba7e4804fc2014c8fcac2808a4fed030589cba7e4800cec0103c8e88aa0330716dfc68993d7a7f241c1130589c3d9acd402ee1a0589cba7e4805792014c8fcac2808a57e50203c8e88aa032020ffd9082a9a34daf0203c8e7f0b602e3030589cba7efd832cd030589c3d9aca402e3052eb2c6b28402e1022eb2c6b28402de010589c3d9abf402df0901eef09b8594870be50601eef09b8595ff71ba020ffd9082a9a34cf30101eef09b8594894d8403649eacf0c113a50946ebd3d5cf9ab4c33ae50301eef09b8594894ccd03649eacf0c14cb1010af3c4dac5a34da40203c8e88aa001b90303f8f1b3b7dd98a13b90021de38bc19e89c33b8b080ff9c79a9f830aac0c01eef09b85948b09880201eef09b85948b0cd50201a2e0d0c3948112e40114a194ec9181c312e60202d790f1d494d88f12d6032eb2c6b28403c0010589c3d9acd403c1030ffd9082a9a11d960101eef09b85948b1dd80203bafcb439900302d6c4e38280958306c038308c8dd084aba6dd0da50701eef09b85948b04011de38bc19e89dd0a0146ebd3d5cf9acad37cd10a1de38bc19e89dd0b280ffd9082a9a170b8011de38bc19e89d3658c080589c3d9aca403870401eef09b85948765f10201eef09b8594997c96051de38bc19e8aa77bde0103f8f1b3b7dd9bf37dc30301eef09b85948b71e4022eb2c7e4804c030589c3d9b4f010f30b01a1e0c1e3c8c08054b318508202aa0101a1e0c289d1eaf46fc00446e296f097b4bca5631246e291e6d3db9ca5018ee51016dfc68cdcbf9ca009db024c8ef89d9880020116dfc68cdcbf9ca009df0216dfc68cdcbf9ca009ed020589c3e4a9c00c0d09c1f6d8c884800188be0116
              else
                0x01ee01149c8ba18aba89028e019d3082cbd684f09dbb03c81c1a018c03149c8ba18aba81080102d6c4e28cab9c810c0e3082cbd684f09c8101053082cbd684f09c8101053c64023082cbd684f09c8101040f885d060aeffbe880a1562f0001f71d149c8ba18aba85018a01149c8ba18abb9d791802d6c4e28cab9c81070302d6c4e28cab9c8105013082cbd684f09c8105013082cbd684f09c81050e040a053082cbd684f09c81013b01a2b29d9deecb68101c1b18040654241c0402d6c4e28cab9c89038c1104840487160202da0104049b0b02d6c4e28cab9c9704a502019c03c20601a6f003fe140c04db043802f50703c8e7f08405060589c3d9a0b4031d3003a601a6360395513602e16f01920288063082cbd684f09d9302860b360281416692070d3601c83e36087104023126b6aea00bc601268a88800bc50103c8f2f9c00faf022cf58014014ee0130104f68001f8022ca6a014010baaa5c5f93cb3021de38f8a85fa9102f50201a2b2c484d4d702f7030192d1d5d8c33cbd0307ddf7cff53ce90203c8f7fae05a0203c8f384e010d9020baaa5c5f93c960204f68003d90203bafcf852010aefffadc2d9169a0204f6802d0303bafcb8290f01a2e0d0c3948575a4041dde85c6a6d2a102e3030ff9c79aaad93cec0c01eec28ef2faf50cf4020ff9c79aaad50ba60101eec1e8be80f50bae0201a2b29dfc80f51680090589c7a4a7f874f80601a2b29ea8a6df0fcf0605d201a0e30a1dde85c6a6d2c502bc0103f8a5d2f2b3abe502d20301eec1e8be80f53cf90303c8e88aa005010af3c4dac5a117970101a2e0d0c3948950ca0201eef09b85948950c4024c8ff0f6fa8c3b0203c8e88aa0280103f8f1b3b7dd98a13cc90801eef09b85948110fe0c01eef09b85948b21c80509c1faa1aff4b6370501eef09b8594876ba1041de38bc19e8aa701819a0103f8f1b3b7dd9bf30182f90301eef09b85948b74f7022eb2c7e48002050589c3e4a9c0020103f8a5a4bfecf891509c0b0589c3e4a9c02e011dde81fdbee1d13c930d46e291e6d3dff5f104c61046e291e6d3e092950182c4114c8ef89d9880020104f6b00f023002054c8ef89d9880060109c1eefefac480090430070609c1eefefac480010703ccae81d80abd0103c8f384e00abc012eb3a9b6e211ec0203bafcf801f5010192d1d5d8cf3cc7020192abcd81f126f3010589cba7e4b251f3020ffd9082a9d93ccc0309c1f6d58d88860db90901a2acd0dbe6a7f243da0401eef09b8596953d9e024c8fcac2808858f10209c1f6d58d88880da10101a1e0c1e3c8c0a00db00501a2acd181eeb58029bf1a01eec1e8bdfee126de0109c1f6d58d88a458ed030192d1d5d8cf3ca5010ffd9082a9d93ccc0201eec28ec684810d94011de38f8a85f9e50fbb030ffd93bda5a31ff60203c8e7
            else
              if index < 15 then
                0xb881123509a002821536060236052b0004a91703bd91840edf0b000936300d0530090630040d0001bd1a0ba20316040c08360f5a040f0a3617222003ab420ba2034b302f237ca221020ba6202a538a8cf10ce601880012a0342001b6200601ec0d7d9401c21d0cd46b060bc45d06042a020e140836018c0236018e0b36018d023601a1160bd616060bd6080301fc0f010bd612019e02900208029003080c98012d00322d3608019a36065c3082cbd684f2aff101bd2d040e023082cbd684f2b08d04c3020e0c180c540504340701924e04364c020429100e241f3ad00d2f0002bf0101f6090601f607080bc0010601f00a040ba2031a01f009020ba203483082d0dfc8cbd18901f0053082d0dfc8cbd18902aa0d3025083205107ca226020ba6252f0aeffbe880bf14c40503c8e7f08005080190200f0589c3d9a0860b1001a2b29d9defa5149b0f0e018d0101a2b29d9defa5148e01149c8ba18ac0a514910102d6c4e28cabccb1148e0102b201ab02149c8ba18ac28914880d3082cbd684f2ebd113ff0104ba019b78362f03364902364b023082cbd684f2f391139911149c8ba18ac0a5138a2a02d6c4e28cabd9c112d52402900608029002070c98011301a2b29d9deea54e0b02d6c4e28caba38503de050aeffbe880a503df013082cbd688abf2b708a5053082cbd688abf28108a0013082cbd688abf28108a604360a0201a2b29d9dee8f03d70902d6c4e28caba08503cd090aeffbe880a9180c0aeffbe880a10395223082cbd684f0aa83039510360b02360a220ba60a020ba609300aeffbe880a101dd0101a2b29d9dee8301e302970e0251149c8ba18abab54201023f016e2c013082cbd684f0a7d70302149c8ba18abac12b02083a010498272f149c8ba18abba50b01149c8ba18abba50e04149c8ba18abba50d0e149c8ba18abba505073082cbd684f0c0b1012c07ddf7b79107fc080407020e031402d6c4e28cab9cb70301c703e6291c01900c8a6b361d030413020e06010e0b03361b0336190636152e0001e1018604040a040afa020aeffbe880a50cbc028d08807c0d2fae705808802410281d04019c1b06040f01042302021b0104271304150a040c302ca6840a010c1a020e0805040d1f040c2102d6c4e28cab9ca501ee0c02d6c4e28cab9c8f05851b01a2b29d9dee8301d101c3149c8ba18aba8701db1202d6c4e28cab9c8d039d0102d6c4e28cab9c8f0399013082cbd684f09cbb039d2b02d6c4e28cab9c9308ba2604062604079e063082cbd684f09d8308992603bafc840920000b063082cbd684f09dc104c03401a2b29d9dee8107fa093082cbd684f09dc104f60c0c0b070c0a0e149c8ba18aba8303043082cbd684f09c8d010502d6c4e28cab9ca102013082cbd684f09cf9030701a2b29d9dee8101b90101a2b29d9dee81
              else
                if index < 16 then
                  0xf48006820509c1f6d58d918007e50309c1f6d58db2e00f9a0205bac006d20301a1e0c1e3caedf00f9e0116dfc68993ea9e800fa10301a1e0c1e3cad5c00f950116dfc68993e8b1e00f960116dfc68993e9cfa00f9a07268a888008d1090282630309c1f6d58dc9d004ad1301fc020a0589cba7e4800ef60101a1e0c1e3cc8bb00f8d0316dfc68993f48a800f8b0650d6040b09c1f6d58dc9d0048b290589cba7e4800ebf0d16dfc68993f48a800ecb0a03c8f2f9c001de0303c8f2f9c603ca020002c6010e4f032cb1d602070e4c032cb1d604022cb1d603080cd4670c57e066370bd603133801d72e01f6070a2ca6b0090101f02a0430150801f2040501f2120530081d4001c0010ba03a024ee6390a02b001ad030ba032020dce01aa0403be93ae2e044ee62b120dce0191094ee617025ca80188200bd605170ac0ec050201f2151c0ba6204401fc0916029001020290010730080209c1f6d58d8df004c80216dfc68993dcb18004b10216dfc68993e2aaf417064eec030104f6b6030c3005020d95a004ae0916dfc68993e2aab8030216dfc68993e0c1e004a30e0589cba7e48809ad014c8fcac281ba09bc040603890c361a030cd4180201a1e0c1e3c8d4d009ae0516dfc68993dbbc8009b61316dfc68993d8f5fa099509029002050c98022a0c980103029002030c9801084ee6041f4ee6061b01a1e0c1e3cad58401ee0809c1f6d58db2b009b40101a1e0c1e3cad58402f6030589cba7e5b404f5014c8fcac2878409c10b2dbac003ce0403c4a6b003cb0d4c8fcac281e203e608058b9003c60c000d1e16dfc68993eeb7e002a7130802f60109c1f6d58d8ce0039a0516dfc68993d8d8e0039f0201a1e0c1e3c8dba003a73809c1f6d58d8ce008ab0216dfc6899799e1a0059d0216dfc6899799dbd005990116dfc6899799dfb0059c0c16dfc68993f2fcc004fd1916dfc68993e5a88008f70a2586331c01a1e0c1e3cc8bb008db050006ee083806e50902900204029002060c98017e01a1e0c1e3cacc9007d83801a1e0c1e3cc8bb007e203360826000c1b3680673d2dda86063501a1e0c1e3cc8bb006d20c09c1f6d58dbe8006dc2801a1e0c1e3cc8bb006be0a01a1e0c1e3cc8bb006c31616dfc68993f9808006b021007e5a16dfc68993dcc0e803cd0e3c0b064c8fcac286d405803601a1e0c1e3cc8bb00592054ee0150e001b0438160e03bb83840106361f0901fc010634050101fc020701fc012d0002c107360d310282063c36094104041d0001d5010410020e070436180436154501a1e0c1e3c995e4020116dfc68993dcbec0020416dfc68993dcbec0014609c1f6d58db2b001ff01d70ba23a2109c1f6d58db0c01f2504060e03bb96a02ef40107cef9c509cb0107cef9c511e71236082036081501a2b29d9defb512033082cbd684f4
                else
                  0x0c0116dfc68993d7a0800e090ba0080601a1e0c1e3c8c080030a16dfc68993d7a08001060589cba7e480664716dfc68993dca2d42c2301a1e0c1e3c8c080010302d0059f054c8fcac280801d0754059c04038005990907f005900c09c1f6d58d8880060109c1f6d58d8880080101a1e0c1e3c8c0800a0b0582d4140216dfc68993d7a080010316dfc68993d7a080010516dfc68993d7a080020416dfc68993d7a080010901a1e0c1e3c8c080020901a1e0c1e3c8c080030116e987f88ec9a5f80e0301a1e0c1e3c8c080030116dfc68993d7a080040109c1eefaf285f8090409c1eefaf285f2370309c1f6d58d88802e2c4c8ef7e8ba8c0d0109c1eefaf285f6120901a1e0c1e3c8c080030116dfc68993d7a080080b16dfc68993d7a08002070203fb010404a30301f006020ba2020c16dfc68993d7a080010801a1e0c1e3c8c080040101a1e0c1e3c8c080050116dfc68993d7a08006010ba00f020ba011020ba0040316dfc68993d7a08001030ba00a0416dfc68993d7a080010416dfc68993d7a08001064c8fcac2808039014c8fcac280805a014c8fcac280806c0109c1f6d58d888003bc03058d8cc190b201b50303c8e7f0b203ab310ba00d0201f006020ba202100ba0031f040482450589c3d9a08001d93a16dfc68993d7a0b603de019238744909c1f6d58d888011120ba00d0201a1e0c1e3c8c080040101a1e0c1e3c8c080070116dfc68993d7a080080103c8e7fba0060e01a1e0c1e3cb88c4070102c8c4060114b3fc120201a1e0c1e3c8c0800b0416dfc68993ebd3fe010614b3fc090216dfc68993d7a080010516dfc68993d7a080020716dfc68993d7a080010516dfc68993d7a080010216dfc68993d7a080010401a1e0c1e3c8c080161c16dfc68993d7a080010409c1f6d58d88803c3d16dfc68993d7a0b40901340801340b0201a1e0c1e3c8c080040116dfc68993d7a080070116dfc68993d7a0b4050134090716dfc68993d7a080020116dfc68993dc96fa4c05042e06043b0601a1e0c1e3c8c080060101a1e0c1e3c8c0800d0101a1e0c1e3c8c080140116dfc68993d7a0801e0103c8e7f084140104340403c8e7f0841301041a0503c8e7f0840205021d0104320e16dfc68993d7a080010301a1e0c1e3c8c0800b0904f7860d03041b0416dfc68993d7a080030116dfc68993d7a080060816dfc68993d7a080080916dfc68993d7a080020d4ee014a60204f6f8030162bd9114a30104f68643970203c8f2f9c003a5014c8fcac2878406e40309c1f6d58db0e407b40208080109c1f6d58db0d408840101a1e0c1e3cad584088b040589cba7e5b408d51001a1e0c1e3cad5840bff0616dfc68993e897840ca60201a1e0c1e3cad5840cf1034c8fcac287840f92054c8fcac284c005f10209c1f6d58da2a005fa0101a1e0c1e3c9
      else
        if index < 25 then
          if index < 21 then
            if index < 19 then
              if index < 18 then
                0x030116dfc68993d7a080030404f682139e184c8fcac2808001b00b0ba21b0d058d90819ca804d07e0ba0122116dfc68993dc96b016f20309c1f6d58d93a014a4190ba20b202eb3a8e88036012eb3a8e88055012eb3a8e88002cb010589cba7e4800acb0109c1f2c3da81800fbb0401f6070409c1eefaf286820edc0803c8ece6a00fd10316dfc68993dc968610d90801f01102300a0201f204010ba60e040ba60b1204f6ca0cc80303c8ece6b60d022ca6800cb20103bafc820cc5140c0aca01300d9d0216e98d859b8ab5f604094cbdfdb5a9a25f192eb2c783a00e9c0109c1eefaf285c00ec40209c1eefaf285c00ec91204f6b003e30509c1eefaf285c60aab0d2eb2c783a00dfb012689a38403d30509c1eefaf285c00eaa1009c78098ebb8a419644c8ef7e8ba80098b102eb2c783a20cf9010589c3deb0a60d911809c1eefaf286820d921f14b4820f801e16e987fbd7b68c820aaf054cbdfdb5a9a201ca0f14b4820ed41501a1e0c1e3c8c080033f02c8c40e820114b4820e8613041205040205040a0404080d0bc0060b16e98d859b8fac8409850416e98d859b8ab5f6030209c783e58ea59008022488054d0002ae0607d005f70603c8ece6b002a22003c8fca4a00ea5181c150a6e0c04040a03040e0904061b0c0d03040501a4041707180cb802041c0b0ba4180204170904140b040b340397ac3b2e3ad00531003c7802c8c4088812040a801104f6ce06f00301a0040704f6f00cc1034ef60a913702c8c407a70114b3fc07ca1b2eb3a8e8804f300c0e05320c0601f60f15300386022eb3a8e880262703c8e7fc9804f00201f6090201a1e0c1e3c8c080030409c1eefaf2868203ad070589cba7e4801a014c8fcac2808045154c8ef7e8bc8203bc024c8ef7e8bc8203e30303c8e7f0b00a0101f023063014090ba604020ba6160a0ba402104c8fcac28080060104f6d203a70801a1e0c1e3c8c080030109c6fc87b3a1cc04950701f015010ba0200209c1f6d58d8880050109c1f6d58d8880090101a1e0c1e3c8c0800e012688d5f009010ba01c0501f011060ba2060416dfc68993d7a080020401a1e0c1e3c8c080030816dfc68993d7a08001050589cba7e480019c0b001d060055280c10030407020e022f45e004af0103e5d004af1f0ba00a050ba0060b09c1eefaf291a20187074c8fcac28080150b0ba6080b0ba0120209c1f6d58d8880060101a1e0c1e3c8c080080401f0070501a1e0c1e3c8c080020a09c1f6d58d93a416010ba4150101a1e0c289d1e2ec420116dfc68cdcc486b04a012689a2ec400103c8ece6b0480404f6b0500309c1f6d58d88802d1f2689a2ec1b0103c8ece6b0220404f6b02b0416dfc68993dc96b6110103c8ece6b6120116dfc68993dc96b61b060ba01b0301a1e0c1e3c8c080040101a1e0c1e3c8c080
              else
                0xd3e00c0e4c8ef7e792dc020409c1eefae7d1d8010603bafcb21c1d0589c3de97f63f0303c8e7fbac21022eb2c6ff9210070589c3de97f65f0a0589c3de97f6611709c1eefae7cb9605212eb2c6b0800c5403bafcb202b40103c8f2f9c001ac6d09c1f2c3e8d8c00ee02309c6f8bec0eb9614e00c0589c3d9a1f0060401f0070d09c1f6d58d8880020336080209c1eefaf3f1e219d80109c1eefae7d0b203da0316dfc68993d7a08001070589cba7e4803e3f09c1f6d58d888002030589c3deaccc16d3010589c3deb29018cc0709c1f6d58d888014030589c3deada216d3010589c3deb29218da0809c1eefaf0e9fe16d2024c8ef7e8c5a418d107040f0301a1e0c1e3c8c080040101a1e0c1e3c8c080070116dfc68993d7a080090103c8e7f084060404080716dfc68993d7a080010703c8e7fbac02de062eb2c6ff9004b0022eb3a8e88012012eb3a8e88033010589cba7e48002ca060589c3de97f604b2084c8ef7e791c004b30316e987f88ebeeb9602064cbdfd88ff920a0c09c78098eb9ff4020309c78098eb9ff4020b03c8e7fbac02f04b4c8ef7e791c003d4014c8ef7e791c003d70109c1eefae7cbda03d80709c783e58e8bf4024d09c1eefae7cc9403a0060589c3de97f603972109c1eefae7cc9403874f4c8ef7e791c002ce0301a1e0c1e3c8c080030a4c8fcac2808010110589c3de97f602c8020589cba7e480391f4c8ef7e8a3c00698060589c3deacc006b6024c8ef7e8a3c006b5014c8ef7e8bbf006ba054c8ef7e8a3e407c40509c1eefaf0e99007c00809c1f6d58d888002030fb015b50316dfc68993d7a080010509c1f6d58d8880110616e987f88ebeeb94010216e987f88ec888b415cd0104f68015cc0709c1eefae7cb960d0216dfc68993d7a080010616dfc68993d7a080051f01a1e0c1e3c8c08001494c8fcac2808015014c8fcac28080200109c1f6d58d8880681736060c09c6f8bec1988c0fa70809c1eefae7f8800fb13109c1eefae7f88c0ef30401900fca0901a1e0c1e3c8c080010501a1e0c1e3c8c0800a0d16dfc68993d7a0800205300e0209c1f6d58d8880050101a1e0c1e3c8c080060816dfc68993d7a080010609c1eefae7ced00fad0121e80f8a0301a2acd0dbafd1d60fa80101a1e0c1e3c8c3e00efe0101a1e0c1e3c8c080070116dfc68993d7a0800a014c8ef7e791d60fa40103e00efa03300a0209c1f2c3cfbed00f9d0103c8e891e00ef30309c1eefae7cce00f9c0116c80ef90116dfc68993d7a08002084c8ef7e8ba8011a50c4c8ef7e8bbf012e60109c1eefaf290e012ec04300e890109c1f6d58d8880040101a1e0c1e3c8c080050916dfc68993d7a08001050589cba7e480070801a1e0c1e3c8c080030404f6a012ad0301a1e0c1e3c8c080030116dfc68993d7a080050301a1e0c1e3c8c080
            else
              if index < 20 then
                0xc3dec5ac02054c8ef7e9cec0010e4c8ef7e9cec0040109c1eefafbaff2080409c1eefafbaff0132a4c8ef7e7a1a00bb90909c1eefaf5f4c01bcc0909c1eefae8b4e00bb2120589c3deb8c01c9e010589c3debdb01cbb3c03c8e7fbc416ee0103c8e7fbc60bd6012eb2c6fff60bf4054c8ef7e994881bf5044c8ef7e7aeec08d00609c1eefae98ee00bfd3a4c8ef7e7ae960bdd0b03c8e7fcd41bc9012eb2c787e01fbf0403c8f2f9c0019d0216dfc68993d7ceb42f0301a1e0c1e3c8c8c4018d0116dfc68993d7d680018d0201a1e0c1e3c8c98002dc096001af0a09c1f6d58d89b402dd0301ba058a1909c1f6d58d88d401c30301a1e0c1e3c8c98601cb1c01f0041e0e042a4c8fcac2808e040109c1f6d58d88b60d0609c1f6d58d88b618023401940c01a1e0c1e3c8c7c8120816dfc68993d7b2e001983a16dfc68993d7a1b403b22536121a0c9801190ba2061901a1e0c1e3c8c4c0170304080216dfc68993d7bc92110f0ba60508301c0630190501f2181203e88003080ba4021f36080416dfc68993d7c5c067311b8011ec1201a1e0c1e3c8c4c04a2201f0030f16dfc68993d7a1bc6e1209c1f6d58d8888119a0a16dfc68993d7bbbc0a28268a888007a70103c8f2f9c01aba795ac006cd1905d21ba50105d203c91330170e0da015be011014a4160695e815a61d08d3980dff2902bee004905707b8840d83220589c3e3dbe005e0302eb2c6b0c201f72e3005230abbe003c81118b004a5020004ad1e000af50518b00bac05000bc4018e020bbc3b0fb1ba10aa5a0589c3dcb7ae2e57018038010fbd802e1e04982a6608800d1007c004c54104f686023503c8e7f0800b9a030589c3d9a0b80b961902c8c033100602ae014202bd1b2eb2c6b08c0daf0901a0093e01a1e0f0968ef0a410a101d60c13670589c3d9a1a402857f01a2acd0dbb297e019a40e04180100461b04303704080404052e16dfcb92d7b0c980098f15040a100e04b50a383622088026226003fb09019003f21b100bed5d040d0100170f040d1104060b1c040103e0088f1404f68605130e090504081536091b0e6b374ee6035400058f2f0405110294080102842003040f06361d1a07c80905029001020290015f006d5d04e006d0037806d4033f8806df037a06db0104e006dc2004fcd009cd4001f60440038025050589c3d9a080020b1c1c01002502040a0504060c09c1eefaf2d4d016fd0d040801ce04f686020e01a016240589c3ded28014f60201a00614088c03220589c3de968017030589c3de968004020589c3de968003090589c3de96800b0c04f6800d0104f6800e3503c8f2f9c003a80609c1eefae7cae605103605174c8ef7e791b2371c09c1eefae7cc9445134c8ef7e791a60a4d4c8ef7e791c0020509c1eefae7cbd802080589c3de9880201c09c1eefae7
              else
                0x841fbe1003c8e7fbb422bc014c8ef7e7aee420ec032eb2c780c422c20201f02e020589c3deb5f626a3050ba62b023012044c8ef7e8dbf0269a054c8ef7eba2a026a80409c1eefafa85dc26932e0007e3020589c3de9d841ee90e4c8ef7e7aee4209a032eb2c780c421fc040ba61902300e272688d69029a80103c8e7fca429b60236081e0007820101f606104c8ef7e7bc801dfe1132050c03a9e806824809c783e58ea9904baa542eb2c785f2259d1b03c8e7fbc62180082eb2c6fff821864b4cbdaaaddee41cea032ed8cfd4c41dde02058d8cc6bcb01dd702360c02360b0809c6f8bedd91a01dca2c0589c3d9a1800bbb020ba605040589c3d9ad800bb50e0e030c2ed8cfd4941ee2022eb2c787e023c10209c1eefb8dde802485190c22020e05020e0a010e102c4c8ef7eba2a023e1240589c3de9bf0198f020589c3de9bf01991164c8ef7ebbae001930e0e0703360f192396b003072396b003700589c3ded0d0022f09c1eefb8ddea025b812001a01001d0404051b1c3032040508040a0604062916e98d81d2bea6a02eb52109c1eefb8ddda025960a4c8ef7eba280259d040e2a0a09c1eefb8ddda02595110589c3dec19024e4054c8ef7eba2802587070282e81d010cd445050cd444032c06b402029a17010cd440030c4402042005039a06a5040b89f6020538080a3643250589c3dea090248a154c8ef7e7cda019820409c1eefb8dddd824ce1002900204029002090c9801170589c3ded7d024f30201a2acd0dbb0fdec09e82009c1eefb8899d024da044c8ef7eba28824d70609c1eefb8dddc024d711041b07002b0336070f09c1eefb8ddda024df090415140c1102361002360f171c090309c1eefb8de1802cd41b09c1eefb8ddda024b50303c8e7fcd423ed0809c1eefb8ddda024c1030589c3deb0a02383014c8ef7e9b5e023eb0c4c8ef7eba28024b8212eb2c783a022e00b4c8ef7eba2802499132396b003080e0197146e01c506029a01cc0736110204082e00038d224c8ef7e7b59014e61f4c8ef7eba28023fb2665b22f0a4c8ef7eba28028f9160ba60e034f800c1f0e0d0b040b1d4ee005444ee204020ba0073c03c8e7fcd422fc0a0c9801060015043810050003d9013605190803c0612688d69a05d61d2688d69a05c90103c8e7fcc005dd012eb2c784ee212309c1eefaf6b8b6020f0418122eb2c787b0219a010589c3dec8d0219c0c0408220589c3deccb02388014c8ef7eba280238e104ee60a024ee609102eb2c6ffe00de10803c8e7f080040d0589c3d9a086080d1c3401005602040a020e040136130436101c09c1eefb8ddda022f31b09c1eefb88e7a022df03041d01040319301604360d1409c1eefb8f868003ac02d704045c0589c3dec5ac020309c1eefafbaff0010a09c1eefafbaff0012a2eb2c786e0040e0589
          else
            if index < 23 then
              if index < 22 then
                0xa2460401f228010ba642020bac0f01002504300f2d0ba621550db7b00ee61c0db7b00ed10d22e00ec603239c11a10d3609023608541ddaca16ab01028b82fc16ac52085c0b2688d480050b2eb2c6b08609250880450536070236062d30351002c2840c920302c4a40ef1251990e00ec504038fb2158a140001a20336364007c80f0a300d0930052604101132a03e090c085f2eb2c6d8e407c4210ba007123609023608100009ef5e2ca8b222102ca890017d01f9d4190c2ca69403123633043630400590d00b060582b84b012cfad04d0205f00b1b2fa264010e4c0602c89861014f9001a4022fced801aa0901f014053a9009fc0601f00e0601f0150255e405c7182ca6b606032ca6b6040d4ee65e0a4ee65a152ca7b64725059ec004d70455e406fd1822c7c81c0a22c7c8140a301b0619deb006c80a300c0930050e0002e5050fa0018b023601910614bfba5206045a22360182180cd47416028fc196140b0bd6132601cbf40142029003100290030b0c98060c2cf596040a50f003062cf9a0010505829803052cf9a001072688d48008042dda8001050589c3d9a08c07020590a004092eb2c6b0860b072dda8001062dda8002012dda800256363102019409b00105dc09b20701fc09010bd60b0d01902002019229040bd2022802bb8008e5030589c3d9a0800a020589c3d9a0800902029001040589c3d9a08007050c9801040589c3d9a080092b0ba20328040c08360e15000903380517000c03380801850bd6041e01b6a58202880601b6a99a02831814abc003d6131ba404a60101bd8004a6500ba0560d01f03a023202254ee62f030882922d024ee62c3b08051708800b1d38142203e690045309f209013ad0120a3ad00a01bb01d23a0101d23c0108803e511805e23c01f6042b040d05361e270589c3d9a0800321341a393642010290420502843e03029425080e23450290010302900102029001070c02c4023602c41803bafc84080c0589c3d9abd007120401a2150589c3d9a0a2018a0a2688d48e030703c8e7f0b40216028220020be2241036039d0204690d0290039e010cd403a0050ce04d050cd40399110cd4038d3201dc1b0108ac1d200bd623100bd216200bd20101f609f21f013ad01f3c0290020402900501029003010c9804070c980204029003072ca68035020c9801020c98010702900204029010110c9801020c9804010c980107029003100c980a1103bb96a001a40103c8e7fba811d2012eb2c7809a11e303058d8cc689a405d12703cca2f7ba05ae012ed8cfd3e005b80300262b0589c3de9fa010ec02360a0609c1eefaeb9cc010e72109c1eefaeb9cd8119c064c8ef7e7c8d011930109c1eefaeb9cd811940509c1eefaeb9cd81192152ca68c1ec60203bb96a019c20103bafcb625f8012688d6842688020589c3de9d
              else
                0xd9abd0010246ebc99097c09e810687050401cb111de38485cde5a10693171de38485cde5a106860f03f8f0d2df91a48105fc080589c3d9acd601e0251de38485cde5a105b10103f8f0d2df91a48105e5072eb2c6bbd00f0146ebc9909afb9cd7069a040589c3d9f0e20c150be202840246ebc9909afb9ab706801a03f8f0d2df91a48105bc0303f8f0d2dee4fe8105b70146ebc9909afb9a8105ba2801fc240301fc2d1001fc265300236303f8f0d2df91a481048d0f18cedca0214e2ca68003152688d48006f3062eb2c6b0b806ec08018001a6300784780b2fae0a1d6007e55603bafc80030b0407b92702d601900236018f020ba4040b046701ae3607160baaa5b7852a010baaa5b785360103f8f1b38ae3c29106832e0589c3d9a08603080ffd8ffc97d10b0c36100303f8f1b38ae3c281030146ebd3d1bacdc281070646ebd3d1bacdc281030846ebd3d1bacdc28101372ca680120d03bafc8609280c01ad02047d010e01800b0e01835636671d042d1801fc063f0290010302900205029002072ca680140103bafc80551403bafc8048050589c3d9abc00c0203f8f1b38bc1849303fc1603bafc8054080ba6072c46ebd3d1c1f4d6d103b70203f8f1b38bc1d2ef03b3250589c3d9a0b0332b1de38bbd95cb8106cf011de38bbd95cb8907e70103f8f1b38bc1849b07ea0203f8f1b38bc1848b06da180589c3d9a0b201220589c3d9a0c204ad4904f68e015907f0276e0ba2051b1de38bbd95cb856f0103f8f1b38bc184a57d3a2ca6860a3803bafc80040203bafc80030c03c8e7f0b408040589c3d9abd60e14038001ad420c02c7013002e6022867093a907b06286101019c682d0c039e0203bafc8605113603970830038a0c0c038a0136038b0e3603850704028b073603830b3602fb0c30070a0c02f8113602ee063602ee021de38f85fdbb8762021de38bbd95cb836c02040282426801a10104f6b4031a3602ab0a46ebd3d1c1f4d68d0195013602a10303f8f1b38bc1849b01960203f8f1b38bc1848b070146ebd3d1c1efe09d0b0746ebd3d1c1efe09d09490401830f0001a0180401931a46ebd3d1c1efe1a3019104340401340a0202019102340203340401340604340301964f8001d7012eb2f3abe41d0509c6fc87b19fba290503bb87d6018302402a070dce21024ee606025ca81e0909c1f2c3dfdc80010309c1f2c3dfdc8001040589c799bac002010589c3d9a086060409c1f2c3dfdc80021304f686070204f68606190589c799b7c04b66360b023403130ba020f80204f6f820f6192688d7d202a90a2eb2c895cc029e054f800108029002f505029002f50d038bd015d90c364102000ed2030c3f050bd6070262380605d440020688140e03f0330702802c19380e91040ba6041d30250230110301f04e0701f209040ba647020ae8
            else
              if index < 24 then
                0x2d2ca686030b02081f03bafc86190204f6800b022ca6801b0203bafc860d0203bafc86180c03bafc860f01c64fbbf001a810088da001a2231ea0a27f1846ebb4e688c5e6b3019601b703bafc820b022ca68004104ee0080f2ca68607323b841b04060901120c1011e006392ca680420103bafc8645032ca682310103bafc86480204f6800f052ca6822d0103bafc86440204f680162d03bafc8623372eb2c6ff9604022eb2c6ff96030703bafcb204080589c3de97f607020589c3de97f6060b2688d690080103c8e882f8490a16ea3f1303c8e7fc9808012eb2c9c6a84d022eb2c9c5f851062eb2c783a001062eb2c783a006012eb2c783a003012eb2c783a006010589c3deb0a006070589c3deb0a0011b04f686050304f686031504f6820f162eb2c7e48602062688d8c0102604f68018094ee4080104f680100204f682061201e390d645022eb2c7e48003043640020589c3e4a9c602052688d8c0080103c8e88aa0200604231b03c8e88aa008092eb2c7e48005012eb2c7e48002010589c3e4a9c005070589c3e4a9c001082eb2c7e48005010589c3e4a9c008090589c3e4a9c003010589c3e4a9c0010a02d005e71a3b89c005cb2830170801f208050ba617040ba614043bf06406039fa86012019c069c5b05f1868005ef3201f0020a0ba6080701b6d9f412100bb20185012cabd405a90503bb9ed805b52603bbcb96040804f890030703bbcfa001032cb298030403bbcfa001072d820383020589c3d9a08c08022cc0a0050e03bcb08001040589c3d9a0a001020589c3d9a0a0015103c8e7f080070245c2e43f102eb2c6b08019020589c3d9a0861b0a0589c3d9a086131f2688d480080203bafc86041303c8e7f08029052eb2c6b086282f0589c3d9a0a002010589c3d9a0a00208363a02019401cd026e120301fc0e010bd6100205dc01c9180bd2021101cbf4010201cbf4010201cbf4010409b001af0738a001aa10029005080c980103029001030290040303bafc8004020c9802040290040303bafc840d020c98010203bafc8004060c98044d04110201fc1303362a0f0e020a34011b0290010202900102029002333ad0061003bafc86054136330c0bd4060201fc0c010bd6114003bafc80050f369201e40202b23a0d0ba609020ba608020ba6070e01b46501078401c41b03f8f0d2df91a48108a508069fa005fe034ee6040204c4f1c805f82211a00adb0940cd840acf0604f18bc00aca0a03f8f0d2df91a58107ce0a46ebd2f4d38bb8e1011b46ebc9909afb9a8106a62a03f8f0d2dcaefb85531146ebc9909afba18506f003040c020e0502360f04360c182406360589c3d9a08c011103f8f0d2dda9faa105c503041b2a03f8f0d2df91a5f10d9d0746ebc9909afba5a10d9a042eb2c6b1fc010546ebc9909afb9a81068b030589c3
              else
                0x9803010c9801050290010a0c98030a0ffd84c082b70a1a03f8f09ceaf3bba1130403f8f09ceaf3bba1140146ebc3a5baffe0a715200b8ede91702f54d0610a0ba0030f0589c3d9a0800d0b0589c3d9a080080f0589c3d9a0b0040f0c947001538001ee02058fa801ee042eb2c6b08002032cf9a0010a1de2ffec9aa48111011ae2aa0193060581ac010b0bd209011de2ffec9aa481020546ebc3a5bafad081010603f8f09ceaf2e881030103f8f09ceaf2e881050146ebc3a5bafad081060770420b50f00b0c058298010205829801030582980301058298010550f0010350f00103058298020702845c010cd45c030e030171cc94018203185701028c56041de2ffec9aa481020446ebc3a5bafad081010401fc050346ebc3a5bafad081010346ebc3a5bafad081030246ebc3a5bafad081030803f8f09ceaf2e881020146ebc3a5bafad08102030bd20c0634160346ebc3a5bafad081010603f8f09ceaf2e881050303f8f09ceaf2e881050146ebc3a5bafad08105060bd4100403f8f09ceaf2e881050303f8f09ceaf2e881070146ebc3a5bafad081071d46ebc3a5bafad081010a05b2fa3311029008090c9803010c98010746ebc3a5bafad081010603f8f09ceaf2e881020146ebc3a5bafad08102080c980e0746ebc3a5bafad081030246ebc3a5bafad08103390290060753a0030d0c980b0c53a002010c14032dda8001040e03050590a002042dda8001032dda80010a0baa9c999d1fe3010192d18691811ff4020ba610020ba6140203f8f2a5a4aea6911ff90146ebf9d8f2c3d0f91ffc0946ebd989ad85f68d1fe70946ebe0a9a085b0bd1fef094f80030104f6f8030446ebe0a9a085b0bd1fe40736360236451750d005010581a6060201ecc4048e2227c2f84205038fd2c03e1e53a0021053a003050590a002151ebbfa039d2104f6ca1e304f80020704f6f801120396b405991104f6a0182004f6a0050104f6a0070104f6a004012ca6f806092ca6f802070192d286908127810301eef0c494e08128f90f46ebd9b7f2a4a4a529890901b6c2c807b15f04f6e40aff1f03c8eb90a00af901040a120589c5ecf0880ae52c03f8f2faf7bf8dd31cb7414ee007194ee609074ee6040903f8f0e0ffec85d51f90150ba206014ee61d0201f00f064ee61e018905b7d0039e0405b7d0039c130284038f010cd40397030e0190030bdc03dd062402880157e003cd11529003962f0bf403ac0157e603c011018fbc900a1a19f6e8750401e7f984726123e2028a1b50e21802bf0403170ba0170201f00e040ba0130201f00919029006090590a001041c89d8ae66010590a0020753a002030590a003010590a0010b02900a0b0c98040753a002240c98181e53a002010590a410020411020590a4060104050453a002030409030590a0026503bafcf875
        else
          if index < 29 then
            if index < 27 then
              if index < 26 then
                0x03f8f09ca5a69c812ff22c50f00304058298010450f003040582980102058298010450f0030946ebc39ee7a48dd72fb30146ebc39eee99fa812fb21246ebc39eee99fa812fb2030cade002046ccbb001030cade001036ccbb0010446ebc39ef1d4f6812fac4c1de2ffe5f7b3a12ef7030c98050403bafc80060253a004050590a001062688d4800b0253a006070590a0010753a002050c980f100c9802040590a0010453a0010446ebc39ef1a8d0812eba0253a003010590a0030704a7a0019c0122ba80019c010c98020853a005070590a0010403f8f09ca5a69c812ebe060b8eddbf2981020192d0bfa7b12be7010ffd84b6fd912bfe020ffd84b784d12ee603041202003301003a0336500201eeef9cfd92812efc2c46ebc39ef1d4f7fd2ed90246ebc39ef1d5dd9d2dc5101de2ffe5f7b3a12ed90f03f8f09ca5a69c812ed20d03f8f09ca5a69c812ecd020c9801050c9801080c98030153a0030e46ebc39ef1d4f6812eb9050b8eddbf28c00179bea8b929a9023601ec051de2ffe5f7b3a12fb1120211010401e4010c01e50300170205858801df090582860c250599d801b70d46ebc39ef1d4f6812eec120582980113000b040009010582dc010c46ebc39ed5a8a3c528ca0703f8f09ca5a69c812ec03e46ebc39ed08c91b527bd1403f8f09ca2d398c5288d0203f8f09ca3c8dee12dc30503f8f09ca5a69c812df75746ebc39ef1d4f6812db1190c980803038ba006080ba009140590a0010502900b0e0590a001050590a001070590a0010453a0010453a003080590a0010a0590a0010502900f110590a0010c0c98121303f8f09ca5a69c812c9e07108c9d08cc010401b5010e01c40303c8e7fbd6030a0e01cc0303c8e7fbd6040203bafcc00c03049808070589c3dfcbb401a0040cd40299050cd40298022eb2c7a9d8028f1257e0029d0715e8a8080105b7d002983605b7d002812536d3d001e903069cc001e90665f401de01069cc001ea0336028c023604130ca0561f0c01da070bd60c022d9402a7056201cc0805d401db020688100a03f001d207028001cb018c6cb38604280ba6062203c8e7f0b0100130240101f06b06303c0230230301f0680a01f2110101f218040ba65e023029092fae510201f20a010ba657020ae8a2560801f22a010ba64f020bac130100270430132d0ba62a312eb2c6b0b824010589c3d9a290283d0589c3d9a29001030589c3d9a29003010589c3d9a290010c01f6140901f60d1003c8e7f0a003072eb2c6b0f801040589c3d9a4c001092eb2c6b0f8051401800398073601ae02029467070e6a090e6d060cd401a61f02900192070cd4018d11360196163679010290018b1b0bd6150a0bd6050201fc0c010bd60e1d01b78b94015a02900204029002040c98010302900d0f0c9801020c9801020c9801020c
              else
                0xd8050603c09a90037903dd8205b6180581ca040d03bff88c01060581ca210b03bff88c011716fc04bd0703bff88c050216fc04ce112cfe8011012cfe8002052cfe8c1e010c1d013024040589c3d9a0b0090603c0a7b8030403c0a7e8070130060103c0a7b802042cfe8002042cfe800a0103c0a7b8140830070403c0a7b8032b03c8e7f096700a0858230589c3d9a1f004142eb2c6b0f801060589c3d9a4c001030589c3d9a4c001030589c3d9a4c0012502944013019005875207c004db1f0589c3d9a0800a020589c3d9a08010090589c3d9a080082d0e490106192004f680116901f01c022eb2c6fee402064ee640150ba204124ee4041a04f6a0040b02901b1c0c9814050042100219012dda8004051232082dda80030103c685c0040f0590a00e0f2dda80050603c685c0030103c685c0010803c685c0050c2dda80050603c685c001050590a0070b2dda80010203c685c0010803c685c002060202880203c685c001063801c4022dda80010403c685c0010403c685c0060c2688d480070303c685c00105000b012eb2c6b0840a0203c685c0020a2eb2c6b086160b2dda80020503c685c0010203c685c001050589c3d9a0a003010589c3d9a0a001070c984e2d0c1c05040f050e0c093adc020f53a0020103c8e7f08406020590a004052dda8005012dda8003012dda80050103c685c0050703c685c0010604690303c685c001040e470503c685c001030e410203c685c001040590a011090e35090590a0050738280403c685c002010589c79fa5c22b032dda80020503c685c0010203c685c0010303c685c001030e120138140303c685f634013633092dda8002093631020590a0050903c685c0020503c685f4040134030203c685c002062dda80030103c685c0030603c685c0010403c685c0010303c685c0020103c685c0020503c685c0010503c685c0011413fc921b090ba608020ba6072046ebb8dcf4a081f323fa0546ebb8dcf4a0cff323fb1946ebb8dcf4acbbc723f8071de2f8adcdf8fd23fd011de2f8adce9ae924820103f8efbbf0ffeee1248e0546ebb8dcf18588812491051de2f8adcec7e324940103f8efbbf184e58124980c01eeeecdab9eb724a00203f8efbbf2e39ee124920346ebb8dd82b8e9e124940503f8efbbf2e3aa8124a20707b3c03d020ba6410201f2200904f7b43a0204f7b4391904f6b6020318273304f6f80112018fb3c52c930203bb87d6040203bb87d603090ba0100346ebc39ecfc3b6b129de0604f79c0a0846ebc8a89398d2e12a8e182688d690020900130703f8f0cad4e78ad12ab11103f8f0cad4e78ad12aa50c01eeef9cf8fced29cb020880081701eeef9cf8fcf52a86011de2ffe5d0fae52ab7030192d0bfa6d12f9703367e02019402c10105dc02c8040581d603026e130501fc0b010bd61502
            else
              if index < 28 then
                0xcb010589dac587985ff9012eb4eddce060a5012eb4eddce05ce5010589dac5879862ec010589dac587986180010589dac587985e8f014c90f0d1f8c0678c1c0ba6090203bff2b0010826b4fbf001034f8001060581a611053ad0392b2cf58005092cf5800d1026b4fec0020726b4fec0010b01800907362a040e030b01fc02380c98020702901a1b0001b00153a00f10360a0236090326eb8c80010d029001803c07fc07450c9807140590a003260c98130153a0454653a00f0a4f80010b2dda80040526eb8c8001080590a00b0c03c685c0020426eb8c8001042dda800a0b26eb8cb4040134030226eb8c80020b03c685c0070126eb8c80080926eb8c80010326eb8c80010a2688dfa0170703c8e8bee6150204841d0301de9a9a01b80403c8e8bee6140d1780340216fc360314b3f601a2030ba006264ee6020503c8e8bf8003042eb2cba6f801052eb2cba6f8040904f68c1e0d02c89201ed0714b28801e70f2eb2cd9fb001dd010589c485c6c225032dbe01c70102d6b209f6011591d60a81052eb2cba6881e010589c485c7ba1f0302bda801c3010589c59088e601b9032eb2dae48a01bb010589c590898001bd0201bccee009f40201bccee409e80501bccee409e50101bccec809ea020589c595f0b609e10101bcced809e0154ee01a0204f6861b050ba0041004f686080e1001aa01268996d00d010589c5d0e3e6020503c8ebb6d83806300c0203c8ebb6d80a0b2eb2e2a2e005012eb2e2a2e007012eb2e2a2e004010589c5d0e3e007082eb2e2a2e001031beafff00999020589c5d0e3e001160dc869012eb2e2a2e007030589c5d0e3e011194ee4020b2ca6f8020904f6aa110904f68608092ca6a0010f3d8408ac104eec06022eb2dcdda003094f8001024f80010603bb85a0781703c8eadcce28504ee009074ee0030b01f00a012eb2dce8c240010ba23f014ee65702268989b814090ba0550203c8eadcc0460801f0100203c8eadcc00e010cc0020e2eb2dcdda006012eb2dcdda003012eb2dcdda006010589c59fc480080250d419090589c59fc480011e4ee62b030589c59fc48001032eb2dcdda012022eb2dcdda002010589c59fc48002060589c59fc4801c0a0589c59fc48004010589c59fc48002010589c59fc48003173607d9030589c799d4805b033606022eb2f3aa8c582b03c0b7f003010589c7999bb001c60703c09686070203e008d10116c208d20803d49ba408c90450d80387010582da03ca2e06562603c0b4b00196102cf7ee5d030582dc7f012cfdf8018c3103de88c206bd01040b3e01a0051822bee005f8010216020415032cfe80030403c0a7b8010203c0a7b801062cfe8007012cfe80030103c0a7b8080903c0a7b803180582dc0d0103c09a90010f2cfbd805012cfbd8020103c09a90040503c09a9002042cfb
              else
                0x62d30a0589d3a2e9a03bd1024c90a185d4e03be00216dfd1a7bab6d8e03be20536090236080216dfd1a7bab6d8e03bf20d46e28e8ae486a6815ea0071dde959c8aa9f1639d0603f8a583b0bfd1eb5e990103f8a583b093acc55e980146e28e8ae486a6815e98031ea0ae04060407020e031036160236180301a1e1a9a3ffc3c03cef0616dfd1a7bbbbd0b03cee0409c1fed98288e038f90101a1e1a9a3f0e0e038fa0201a1e1a9a3f0e0e038fd0116dfd1a7bab6d8e038fd0116dfd1a7bab6d8da39800716dfd1a7bab6d8e038fe0601a1e1a9a3f0e0e039a80507dde698a306cb0207dde698a306cb0763f78a9a8906d8024c90a185d0bc3c940803f8a583b093acc55dd10146e28e8ae486a6815dd20930071916dfd1a7bab6d8e03c920316dfd1a7bab6d8e43c930816dfd1a7bab6d8c63ca10316dfd1a7bab6d8e03c970609c1fed98288e03cbb030589d3a2e9a03db7014c90a185d4e03df9034c90a185d4e03e860216dfd1a7babbf69041a6374c90a185d6dc3eec0a0cd401910809c1fed98288e03dfb0101a1e1a9a3f0e0e03ddd0d16dfd1a7bab6d8e03dfc0c4c90a185d4e03ec00b0bd001080bd001070bd001110bd008030bd002030bd0031016dfd1a7babbe4a63cde1c01a1e1a9a3f0e0e03fed0316dfd1a7bab6d8e03ff20716dfd1a7bab6d8d8408d0316dfd1a7bab6d8e03ff41116dfd1a7bab6d8e040ce1302900308029004050c9801080c980309268cf0a051e001268cf0a051f90103c9898db852cf0211ac01e0040bd6021203c8e7f08602074c90f0d1f4c04bfd0109c28690daa3ec4c810316dfdbe8f4a9f6944bfd1e088002810a2689a2e8070103c8e7f0a0100e2688d486080416dfdbe8f4a580ae4cd53b03c8e7f086030709c28690dac3d242840316dfdbe8f4a6ebd441db0c02074316dfdbe8f4ae9dc04ff6242ca6800d0203bafc860c0803bafc86060c01a1e289d1e5a38e50b94a36130901fc031a268cf0a052910146e1fca9bebb87b137900c1c89d8ae082a46e1fd869caa86bb35c1180192aa94da91358d020ff9c5d8a3a1408d041dddf3a8b1d2e135920846e1fd869dafad9135ac0346e1fd869daface135a90703c9898dba5eb2010ba6e182c75ae60107dde698a302010589dac587a040fb0207dde698a327010192abcfdcff42b8010ff9c7b5a98142e2020ff9c7b5a8fd42ea0101eec1eadfe6e742f61503c8e7f080040203c8e7f080032916dfdbe8f4b0a1f042900c0aeff085a5cd1d0303f8a5a788a3c3dd42a20146e292899097dac142a25c0484380816dfdbe8f4b0ae8042a20b16dfdbe8f4b0ae8042cc263082baffc9c2f6e301082eb4eddce05ea4012eb4eddce05ed2012eb4eddce05ec6012eb4eddce05cbb010589dac587985f8d012eb4eddce05fd7012eb4eddce05fa5012eb4eddce05c
          else
            if index < 31 then
              if index < 30 then
                0x1701302405029013020cc81f093082baffc9c2a881010302d6c3c8cdfdd081030402d6c3c8cdfdd08101023082baffc9c2a8810104300c023082baffc9c2a88105063082baffc9c2a88101073082baffc9c2a88103013082baffc9c2a88103043082baffc9c2a881013604100436242c02900102029002164ee6141704f6a002072ca6f8013904211503c8e7f08002160c01b5023601c8390bea01a4010be801a50c0bf601a3040aeff085a5f307030cd401ae0301a2b19d938e8b1702149bffae83ffbd05063082baffc9c7c08501a4050bf401a2053082baffc9c7c3850194130bd40f0201fc16010bd619050bd616040bd6136c3082baffc9c7cea5143103c8e7f08016020290020103cca2ec80220203cca2f898190103cca2ec80180303c8e7fc98170103c8e7f08016020290020103cca2ec8003020c98010403c8e7f08006040c98010403cca2ec800e020290060403cca2ec800a0103c8e7fc9813020c9801060c98010203c8e7fc98040103c8e7f0800302029002040c98030d01a2b19d938c8107b80209c1f2e7a6b9a82adc0c5387f3a10dc1265387f3a10cb5273625290c06120c9802145387f3a10d990107dde698a70ed50b2caea240f6014c9096d3f6e845d90a01a2b19da6e5910ec30101a1e19ec981c7c045d4050ba6170201f2020601a1e19ec981c7c045cf030ba4020118111016dfd09c9ec4e5b045c0064f80010216dfd09c9ec5aec645b90116dfd09c9ec4e3c045b80802d6c3c8cdfeacc105c6033082baffc9c7fba505c4030589ccace3c04f94010589ccace3c84f9a014c8fd4f3d0944fa2292ca6f80108078401b5020ba6090230034216dfc794af9dceee4ff30f46e28eb996d1968b60bb1803f8a7cfa3d0f3ed60ea050ba207034ee61d0246e28ddcb1c591b55ec5072ca6b6040703bafe9001064ee604120589ccace3a45e8c014c8fd4f3cfb45e950203f8a491969af0f143c2040589ccace3b46482061dddf6a589d19143d30103f8a48dcdcbcdb143d8030589ccace3b46488014c8fd4f3cfc0649b0d05f6d7f0350f2396ac2901303507028ea9c094180946e2a7e8e995e4e15edf1a3010051c0e1d3008473601920209c1f7c7acff9465fb0201eec2f8d1c0bf60a8054c8fd4f3d780658f0109c1f7c7acff9465e50c01fe3702019201942001fe1602019273150bd620080cbe653501cbf4010201cbf4023e03bafc80030602900508029013160c9801020c9801020c9801040290090a0c9801020c9801020c98010c0c980a2809c1fed9828da039e80201eec1a289b7f149c50801a1e1a9a3f0fbe039ee044f80011601fc020c029001143616493082baffc9c4e7e507ee0c09c1fed981868c3de80201a1e1a9a3e8ad803fc116360e020e0401360c0436090316dfd1a7b9e9b18c41dd0f46e2b7e2a3d9c6a7
              else
                0xa13b0e0bd6080209c1feff82f5e459da040bd6051f0c98010736200b149bffa8eeb9a101de3303c98db3f46186012eb59588ca61930203f8a5d5baeaa58161800503f8a5d5baeaa581618a0301eec290e8bd8561bf040198178e061dde959c8ac9e1709b023082baf893c3f0933e0b03f8a7cfa3d1cc837af60146e2b7e299b2b3917af71403f8a5e3deb7fcf164b60646e298cca1dbc38b64b70646e2b2aaa395ef9b7aea0146e2b2aaa395efa17ae2100ba6d6c7e952873e03f8a5d983d19b91639b0446e297c18a90eb8b63de3830071436019902045f022cb1d6050a0e5f0936019b020cd401a0020bf40198140290019c0a0cd40195050cd401953101fc140501fe06010bd610090bd60a2f3082baf8928d8ab1032d300a100c98010a0c9803080c980117149bffae849ce501990507ced09902d20702d6c3c8cdff88e151180aeff085a6bb01870101a2b19d9390e1019a063082baffcd93ecc93505149bffb1c4a8a501960202d6c3c8ceace6c94e013082baffcd93ed8d4e02149bffae899f9501910102d6c3c8ceace78701970607ced09904c1024f803a0304f6b2040803c8ece7f6070203c8ece7f6060f03c8ed80a0010503c8ed80a0010703c8ed80a0011f02d6c3c8ce81999101ef013082baffc9dec1b101ef0b1c8780e079021c86f5c07a1004f6f80809059bab8003d70203bb96a00401360b0503c8f2f9c0010405c7e7c003cb0103c8f2f9c0020803bb96a00507268a8880020103c8f2f9c002084f80090102d6c3c8cdffa3c101a60501a2adbfeeee88a801c00b02d6c3c8ce80c181019b0304f6f8060401a2adc6fbdbc5f801c10603bb96a0040703c8f2f9c0010503c8f2f9c0023303c8e7f0a0031c04f6a004012ca6f8052704f686070903bafcf801154cbf96d8e1b204a50109c78edeb3c28004a903149bffae8eb5eb01b619360d020e0401360b0436081d0290010716e99d8ed398daf43712149bffc392828102f01a02d6c3cadbf5988102e81201a2ae94d6d0f5e0490916e99da5c7b8a3cc391001a2ae94d6d0f5e0361503c8e7f080041e01a2ae93baf3afcc0b0116e99d938f9fee980b1b07ced0991d104fd8040e36480201fc1002149bffae83f481080601fc0c010bd6100802d6c3c8cdfdd08103013082baffc9c2a88107083082baffc9c2a8810201019240023082baffc9c2a88102043082baffc9c2a88101030bd2020802d6c3c8cdfdd081030102d6c3c8cdfdd08104013082baffc9c2a881040c01cbf4020401cbf4020301cbf40306301702149bffae83f481060102d6c3c8cdfdd081080b02d6c3c8cdfdd08102013082baffc9c2a88102043082baffc9c2a88101073082baffccfda4b1190103bafcb01801301d0430350202d6c3c8cdfdd081090102d6c3c8cdfdd0810f013082baffc9c2a88114050c
            else
              if index < 32 then
                0xf001033082bb8af0a3c4e701c1013082bb87a7c5b5c101c00c3082bb87a7a5aae501e20b149bffb5d2edc101bd0102d6c3c9a187dce101dd060fffcd4783010fffdb43cc01018edfc74c8203018ee78d6fdd020192aabc8a955bef044c8fa892a28042ad062e9fd0011c0ba618150ba608230192aaeda58365f7030b8a8281718001799491f171c10405d00b820813d8a40af70601b199c00af20901a2b19d9cf8910cf50502d6c3c8d8aec6a90cef0c03c8e7fba001082688d5f0030103c8e7fba6040c04f6861b0602d6c3c8e2dfb8810d83162ca6a0040103bafcf808162ca8aa40a0010b8a82816fde3246e1fcd7eb9bc9b55cf00246e1fcd7eb9bcfc35d900146e1fcd7eb9bcfc95d8c0402d6c3c8a4c2f0a301c8013082bafbdb9dbac101c8230b8a82817385020c15860101a1e09ac3b0838247ac0d01a1e09ac3b0838247a40116dfc1dcbcb281b047a705361e024c8fabbe93d245c50201a1e09ac3b08eb246970216dfc1dcbcb7d29046930809c1f3d8c1948246aa0101a1e09ac3b0df9046b00209c1f3d8c188b246b92c01a1e09acd88b6b046f80116dfc1dda7d6d4c446f81709c1f3d8c188b248a90403f8a4f1c48bfb8562e10301eec1bde196a563b60401eec1bde1969362e2030192ab99cae363c8030ba6e4db8762d1010ff9c3a1e0c162e00101eec1bde198b362f1030192ab99caf3649803799491f374e2035387ef9703fa0307cecfaf01a71246ebc3fc9f8bfbf70bbb1001a1e4b5b6a6b3e471ff0616dfdda2b79fe4c46dea0a03f8a494df84e8d3598b0a36070236062301f008044ee612021dddf6f1988dc95cc80103f8a494df84ed815cca0402d6c3c7feb39ce131013082baf891f8f0a1310b46e2828fe0a5e0f360880701f2010e63f788f2d503a7030192abd4d4d16e98010ff9d2bef3a76eaf031dde82bde8feed7e890103f8a5aad18a83f37e8b0401a1e1acebf7d192589e0916dfd1d5e5b9e9925fda24149bffa6e1d6810203149bffa6e1d681030701fc02073082baf891e9f48101023082baf891e9f4810109149bffa6e1d6810405149bffa6e1d681020f0aefeffaeef70f020aefeffaeef7262a01a2b19cb5e2d10401149bffa6e2ffd90506149bffa6e2ffd90206149bffa6e2ffd902043082baf892c7d0a1011246e2acf2ad81bfa174da07149bffa6e1e1c1320a07dde68091500107dde68091621316dfc89fc6ceeaa054c60b02d6c3c7feb1fbd9010f04f6c20e053082baf892ccb581060f01a2af97fba59dc606d90336060d09c284869ea4e26ed90101a1e4b5b683a8e06eda0416dfd9a48b9692a068f50116dff7dda1aeaec068f70216dfd898f3c3d2f668f10116dfd8f5d8cfe2a068f0054c90d8b3e7e269810109c299bb82bfc06986040ba6d6c7e953d7010192aa99cf8154a6030aefeffaef
              else
                if index < 33 then
                  0x0209c1fac4e1bcda33e60101a1e0f3e6d0c8e033ef0503c8e7f080060c2eb2c6b0800f022eb2c6b0800e032eb2c6b0800c104c8ff490f4e036860501f00b074ee639022eb4b7dce435ff010589d6b2c2d036850202e88d9001a5011c8aa4e001ab0403a5b9d196a0019e0220b99bdc8801a40203bafdf4010416dfd0f9cdd9808037c20116dfd68391dec6a037c10816dfd0f9cdedb3f037c00347da8db6860190044ba2f5a680018c21248283cc8001830504f6a002010ba0140201a1e1d49482d29037b40101a1e1a5e1b198d037b30101a1e1d49482d29037b90101a1e1a5e1b198d037b80116dfd0f9cdedb4ac37b8042ca6f8010503bb80c0010304f6a004052b93ffd2a00186012b93d3ac800185012b93ffd2a00186012b93d3ac8001850104b0d1a4a6800185012ca6f804012ca6f8020103bb80c0030503bb80c001062ca6f806075680e7f2f87c0155fdacf6807b0203bb80c0010904f68824034c909dd4a9c034fe024ee2271303bafdb632162ca68c0a0403bafcb6072d2ca6a002032ca6a0010503bafcf801042ca6a0030403bafcf8010303bafcf8010503bafcf8023f50f0012a0290020353a00103029008090c98010453a001030c98050953a0010353a0010501f9900a032eb2c6b0800d020c98080953a001082eb48bbac23fcb033638020589d2f7e0e038ba014c909dd4c4e03d950303bafc80092203c8e7f0860b110589d2f7e0e0418a014c909dd4c4e044f4071aa1110201a2accd9cccf3d809d00103f8efb8a8ddcc8109cf060192cfdce3e109df010192cfdce3e109d8010ffcfce7e8c109e70379bcf4a10fa11d0284080d029001070ba601800218018d0162018e0a4eec070104f6b61b2901a2acd283c2f48013b70101a2acd283ef9bfc13c30101a2acd2849bc08013c20116e98887e8e6e28013d4022ca89003062ca890050603bb8898010203bb8898010303bb8898040103bb8898020103bb8898030516e98887deb5f9d613ac0116e98887e5abe68013ab1501a2acd2849bc08013b40201bdcdf1d89001030eceedd4e002013082b5f1f0f3d691030201bdcdf1d89001030eceedd4e0030101bdcdf1d890030401bdcdf1d890010416e98887e8e6e28013ae070c120250d4010401f62b0d32020646ebc39ac9d7b4b313a40201a2acd283ef9a8412cb0401f405070bac010c0bc001092caac0050603bb96a00105149bfbe188c5f3250104f6f8131404f6f8030102d6c399eeb98ed104032caac0010203bb96a0030103bb96a0010603bb96a001042caac002013082b5f1f0f387ad030203bb96a001072caac0050103bb96a0070803bb96a0010601a2acd2849bc0801383071080f5559a0204f6f85598012caac658e70463f789d7c101c0030aeff08f91eb01fa0101a2b19debe1a30280060be22e0f50f0030550
                else
                  0xc002012eb697d9a005062eb697d9a0030b16e98f82e0cd9da001c40a16e98f82e0cccec001bd0303c99782c00a0116e98f82e7e5daf601c20b2eb697d9a003012eb697d9a0010416e98f82e7efbba001b2114ee4071c2ca6f8090a03bb80c001142cc0a0080103bcb08020282693ddc0030103c9caa88004162eba94ffd818042693ddc0161c03c9caa88004012eba94f48006072eba94f48001022eba94f48003010bd201030bd20106301c022693ddc00b0103c9caa8800c0f03c9caa88002012eba94f48004052eba94f48001070c980104029001020c9801040290040503bafc800e020290080716e98fb19df0a4d809030c9801030c98040116e98fb19ab59cf0180116e98fb19ab5a8dc0a04029007080c9801030c9801020c98010a0c98050d2eb2fcdbe43ad2032689b9e238f20203c8ee85f03ace0103c8ee85f239e4012eb2fccfd23aee042eb3da85b43e99022eb3da85b4408a0407f008d1010589cf8f93d245f9030582d4440d50e43a010582d43a1001a1e1a29290a4ec41cf1a16dfd0cad387b9b041c30301a1e1a29290a5b441ba0416dfd0cad3e4fbe041bf010581f4181416dfd0cad3e4afa041a70516dfd0cad495cba041a3030581ac010c50f0020450f0020905829801060589cf8f95da44fb1b16dfd0cad495c8d041863a2ca6803d02029015160c9803022688d48601af0453a007082688d4803e010590a00104029006052ca68019020c98030127c6ffa48008bc0306c5eaea9808b90106c5eade8008b8030590a001040c980b0103bafc9c020b53a002030590a0010453a0060153a002010590a0070b0590a0020a01a1e1a29290a4f83ff4020c98480316dfcbc18fae98903eb00116dfcbc18fae98903eb10f16dfd0cad3bd80e03feb3653a0010453a003010590a0030653a0090a0590a001020590a0010353a006070590a001020590a0010401a1e0f3dfc9f4f83f820116dfcbc1908bdc963fad0116dfcbc1908b91903fac0803c8eed4c645930301b45001078475040ba62d06301b030c06190380c3aee06e02039fa801cc0a3003082b93d3ac80710809c1fdc18693e03ee90f4c90939dffbc3ee60201f6050a01f60520360569022b01042f310380c3bcb00e1f0589cf918c9035a1014c8ff49691a235bd0201a1e0f3ea89be8434b92d09c1fac58db18035a90101a1e0f3ea89bda035a90101a1e0f3eaa28dd035ae0116dfcbc28690d1cc35af0300142e03c8f8c38032f6024c8ff490f3f234d80201a1e0f3e6d0afba35cf0f01a1e0f3e6d0afb035bb0116dfcbc1dde0d3cc35c00116dfcbc1dde0dcd835e60501a1e0f3e6d0afb035b50916dfcbc1dde0d3a035ad0a2eb3da9fa033a20109c1fac4e1bcc033d2020c98050e0589cf90bee035f40102902b0101a1e0f3e6d0c8e033d30209c1fac4e1bce033dd
    else
      if index < 51 then
        if index < 42 then
          if index < 38 then
            if index < 36 then
              if index < 35 then
                0xcb0bd602a53346e2b7facae8e89b02b2da0b12968baea415ae040bd601ec0b53a416990753a41684010bd601d80203c08ea806090590ae16831b55a415dd01059c8815e77320b9af89e2464005919e14db0e0bd2015a03f8a7d1f3a7d08102b9800346e2b881b6aff48102b8ff0605a8940aa01846e2b88282c19c8102b8e90446e2b88282c19c8102b8e4181dddfca7df9ce301e6fa0103f8f3df83a0bc8d028c86790380c3bcae03fd2e02e882b0132703f8f3de90e4db8101d9f97003e690082303bafc820401850a062746ebdae88aa985c901d6bf0903bafc800a0403bafc8202028603bafc80032f02030d03f8f1c9c2d9f9bd0284870146ebf9e8f9c9d491028f870701a00a881203e69002f53b002b01002b0105b3b402bb0402d6c78bd898a08102a6dd0d3082ec87ebccac8302a6d63c03bafc8401ce0f46e2b88282c19c8102b0a90446e2b88282c19c8102b0a60800430200424e46e2b2f8bee7fc8102aee8063082e89babcdcc8102aefe053082e88ce2a5b88902a282018903bafc82020e0fdf940f0403e692430f03bafc800f1209c1eefae6fc80060403bafc80052a03f8f3ddfbfda39701cacb29268afcb0062303e690045103c8f8ecda069702028ea9cb9e02041ccab5a79a069131001b1303f8a4dcc6ccddd301da890146ebf9d6c1abb2f101ff9f0c45f2260b03e6901c7546ebf9e8d3c183c10288962046e2b7faa4e09481029cc201ef09c1eef7ac8080140e001d25021e2d02900304029006130290030802900405029011120c9802050c9803010c98011b02903b3d03bafc8018020c9801030c9802060c9801020c9801020c9801020c98061602901e1c0a11030c9802030c9805060c9806010c98020a0290110109c1eefae6fc800a0709c1eefae6fc80040e0c9801080c98020103bafc840a060c9802030c9802090c9804240c9802170c98321a000c210696d402e40136a4a402f30203cca7ee9833024cbdd0b7c0822f32029a11044f8077032caac001800103bb96a601800709c6fc87b3adf601980703bbbdd675084ef0019d012cace06d0103bba3b66d0d2cbdd02f1101a2ac9bbe84cb8c55043b9e8401fb2201a2ac9bbe89bee0230116e98295b6bb9db6231858c8270105b0a829052cf9a2381901f217040ba6610930260604f6f833050ba60d050ba6570f04f6f81e02300a0603bb98c213032caace170401a2aca5a6a9a5a202d90116e98392ab81cfa802d9152caac0013d2eb699c296090e03c997dcd801072cb1ca1d0101a2ad96cfc3ba80451d16fc01820103c994ba820d010ab1d3d601870203c994ba80160203c994ba8209012eb683a5b6140a2eb683a5b60f072ec7d5fbb6710c03bbd4800801268dffb83c06301502268dffb81305028c080416e98f82e79be5f4010c03c99782c0050103c99782
              else
                0x09c1eef7ac8c98010409c1eef7ac8c9802053401f50846e2b7fe93d0d88102d0a83109c1eef7ac8c8004a51d03e690041046e2a884bdafc48302cdc71f03f8a6f4e8929c8102cd810946e2b1e9929bd48302ceba21028c0983140c8e08cb0d361ccc0102901ee10304aa04de1301acd01ee10f18be280601acd01f81010ad1dc1f8e040ad29a1ec90a0ad2981f82010ad29a1ef3030e04a30309c1eef7ac8bf003a30305eed40f850a34049a0401ace01eaa0101ace01e9c010ad29a1ea9030ad29a1eb8050ad2981ee3010ad29a1ed303361ee14846ebeee08ccfebd701eca10903c8f3ca96040203c8f3ca960326268a93d0120303c8f3ca96100903c8f3ca960c110408c11024ca04b436361df73f02901dc70e0cd41dbc07361dbc1409c1eef7ac8cd41db20802841da4130001a4050fd3ba1beb032cab8a06a601361ddf06000bcf01361deb0202f21a0155b01df0022fae180153a80bd801059cf41def020ffc1601020bd60102901def0503bb98f806b20102901def0202901df70303c8f5b8d2019202268a97a406ad010cd41df60202901df7030cd41df5050cd41df2120cd41de31003c8f687b0610203c8f3e0a006820403bb9a9c490203bb9a9c5007268aa4b21dcf020589c794ba9c180104f1f7a81cbf04268aa4941cd202268aa4b21dce0203bb9a9c410103bb9a9c5801268aa4b21dd41d268a9fae1802268a9fae2501268a9fae450134a7ad921c960803c8f4b8fa1ca70203c8f4ba981db60703c983ad841db804268a9fae120103c8f4ba981dae1903c8f4ba981d9c1e03c8f4ba981d8602361be50102901d8d0303bafca00678380ffa141de39edf8cb2bb01e7b9120e022404f6b409b45146e2b7f9fed7c08102b8850f03f8a7d1a3dbac8502bcaf0308807b01020fa401040fa80546e2b7f9fed7c09f02bcac1f180f9b0901fe05b10846e2b2c9e698f88102c68d0f620eff0d03f8a7d1f6e2cc8102c5f81403f8a7d1f6e2cc8102c5ec023ad025013082e7acdab9bc8102b9df090397ae1c0905aa8815810746e2b881dcb8c88102c5d10805a9ac13f006040301040405040e02040f05600ebf02600eba0204080701900eb406028ea9cb90570d028ea9cb9001840418cede9001981f03f8a4dcecd4f7c301f4a00146e2b7eb8fa89c8101f4ce0f028ea9cbba7304028ea9cbba701e40dfa004ce2a40dfa004ad0104f282bc04b6072cad9405910103bba5ac05a252019e11952401fc079f010bd0079f250bd60789082ca69e04ff1f34068e0101fc06fd0a01fc06f44a0bd206ac370405330004b11f03e690044b20b9af89e21940068006c62502b4b3df941a0e019213eb240bd603f30b46e2b7faf0f1bc9902b4af0303bbb39c05ed0557a011820105a89411820a05a894129a02268bd6d211c60a0bd603e00d0bd603d601
            else
              if index < 37 then
                0x0403c8e7f08404be0d028423f5040cd423f2060411e8010c24920502d6c6af9994948102cfc8050290249f02149ca281ccfa8302cd831903bafc86070e0cd017fb02059cbc2e870803f8a6c6b290f08d02d0db0646e2a3d7b8dab0b902d0da0801f823d801028423f6010cd423fc04069a11ac01300fad020c15ca080c23f6030cd423f62f0c9823cf073623f1093082e086f2a6c7c102c7010002c6053082e086f3d8b0c7020c03bafc8602120cd423da060cd423d70b0bfa13e80c069a109e0f3623bf024c8ef7bae28203e3170589c3d9a0b60aa4022396b007ad0246e2b7fcfbb2fee502ccc2083623a8073623a70b029023a2032ca682050303bafc86090e029023970e0290238c010cd4238f051c041f0cd422f6140ff9d2d1f1a102aa8d020af08bbdd5a102aa8b081809c1014c8ef7bae28c09c00d3082e1fb83cfd0b102dccf013082e1fb83cfd0b102dccc1c020eaa010415ab023623f7022ca6860b0301a2b3acaaa585070a02d6c691fda7bcf1021a3082e0888af68eb50e3b3623d8124c8ef7bae1fc01074c8ef7bae1fc010309c1eef7ac8bd0010817d611b40309c1eef7ac8bd001034c8ef7bae1fc02030409034c8ef7bae1fc030109c1eef7ac8bd0030104070509c1eef7ac8bd0023203e69004210589c3d9a0b416d8263622dd010290238b092eb2c6b08e03a704029023820402902381070589c3d9a0ba07a0120cd422ee0324e80c85090e0bf70101fc109f0701fc10a2083623cc1b0cd423bd240bd60bf4020cb80bed010cb80bee25149c8c9bf7ec9f02979501149c8c9bf7eda50295ea0102d6c4edc49b87850295f40c02d6c4edc49b8183029884013082cce9ecbeb4df029889050290238002268aedd00a94150c3b02303b6d0ca422ae2216dfc0ae91d2c9c609b54f4c8efaa2e4a8049b0e09c1eef7ac8be2018a032eb2c6b08e03e6120589c3d9a0b6048a1505aa8827e50b03c8f9e1f201d5060403083621d00603f8f3e09888ece902b0dd023621d11339b21aac060cd421d3093417a5013621bd01028421c30509c1eef7ac8cd403b40a029021bf010cd421c40809c1eef7ac8ca403a0150ca421a21246ebef83e7c1fbc102aabe060cd421f43c3621de02029021de070ffc650102905801380da2013621db01029021df15029021eb042411e8010cd421e8030c9821dd1003f8a6c38fb1d48d02d3ec16029021cf010cd421cf120cd00cca07029021bd010cd421c50202d4e820fb0a040301040407041104020601040e06040a0f01a2b3ccc4d88302c4fd01149c9bbfc9be8502c5811b149c9bbfc9c9a902c588011dde8eacafdfa102bcc80102d6c6b384caab8502c58d430589c3d9a0b6503902d6c6b2d7cb908302c5984b4c8ef7bae290030409c1eef7ac8c98030109c1eef7ac8c9801044c8ef7bae2900306
              else
                0xa102dcfc0514a1a0d1ceaae3028c86020af087d5e4c102c3b51d03f8a5a8dbaf90a102d4a70801eec2c3ce9c8102dcf40a18d401ad0503bb97863da504268babb008cd066e01a301268aa4b03da0030426cd0346ebf9efe590ded102c6e51703f8a697d686f08102dcb13603f8a7d1a3dbac8102dc8e140e28a1280003db05047b060e5e2b0458019d04f7ae1ce80101fc01e00b1a21a9016821ad0d059b90219f050bd6740603c8f893f022f402558023850c268ae8a03aa70701fc01fd010bd604e30203bb97863a8b1203bafc8604073a9c1ad80350dc01080bd604d20750f004d50a0582d404c70617e221e9070582d404bf0a04f6fa1beb012cacf41bf9010bd604da022caac41bd8042d8018c60103c8fd88d404d70203bba4841bf20150f004d6032caba81c981b03c8fdb69026fb013082e7dcc7de87f501051dddfca7df9ea30293a00103f8f3df83a0bcb102b8bd05268a8bf0398b1503c8fdcb962acd070897d409f20303c8fae69011934746e2b2c9e698f88102e6ce1046e2b88282c19c8102e6f70302d6c6c0dcedc3b1110c3082e48ad2f491dd03193082e5968bbcbdb9030702d6c6cbb7eae3b30e013082e595efe5ac9d0f1d3082e88cf3ba97f90103058a940aea0a46ebf9cff98fafa10283cd7246e2b2c288b7f0a502d3c10246e2b7f9fed7c0a502d48523101d940150d401d01346e28a848e94a9a10290f90246e2b88282c19c8102e4e31d46e2b88282c19c8102e4c0043082e7ded5e7dca502d19c023082e7ded5e7dca502d1992002d792f5dfced19d02b49501308ca9e9f18ad2c102b4960702d792f6abe0e18d028cd10a05a6d41cb10a3082e88d88ae8ca502d1ae0146e2b2f8bee7fc8102e3fb0e05a6a41cf52603bba48417cd0f03f8a4dcd7f3afb30291960146ebf9d7ffd6d2b102b5f5060196a416fe07268b879017c2030581ac26020581ac25080581ac1f0f06980196151cf0c4ecb83ba4020587c421fb027421fa011cf0bfe9a83b94030581ac19080581ae09360581ac01040bd216180581ac24010581ac25030581ac14020581ac13060581ac040850d40d0e049c25d80e09c1eefae6fc80430309c1eefae6fc80410350f0010209c1eefae6fc803e0250f0030503bffe985e0103bafc805d010582980104058298020550f0030450f0050409c1eefae6fc800502058298010205829801042ca6803f012cf6f06c012ca6806b0103bafc807f0250f0130609c1eefae6fc8019140582980104058298010303bafc80100203bffe981e0103bafc801d0103bffe98260103bafc8025010582980508058298010450f0020803bafc80430250f00607058298010450f0050b50f0221b03bafc84030603bafc80120205829801030582980301058298010505829807090582980b180cd424830f0c23fe040cd423fb
          else
            if index < 40 then
              if index < 39 then
                0x24a50705a6a83fe1050588881cb90105a5cc3fda030bf824a50746e2b7f6b5efd08102edf0020cf031c40156f431cd02528424b607308c998bd59e9ffd02999c1605a89450830105a89450830105a89450830653d64cb5050ca43b8c0153da3b91192ca680420103bafc804e0a03bafcb0580203bafc800c0103bafc800f0103bafc80110103bafc801f0103bafc80230303bafc80460703bafc80350c03bafcb03d0203bafc80070203bafc80300703bafcb0330e308ca7dec2aad39d02a0e40303bafc800e0403bafcb0030603bafc800a2004f6a0122a0ba02c014ee22e1103bafdcc12082ca6a0370503bafdb4350304f68637042ca6a0354f14b3fc270101b6e8b601b9183622a1010bdc439706058f9639bf49028021f30452fa42e60e0584904aa72101f01702300d0201f0150430090201f0110201f20913019c908be04ce1020589d1f6fcd40c01019c908bd04cd403019c90889837ae040ecd90859611020bde37aa0653804cc80253904ccd03058faa4cce05058fa84cc7074c8ef7e78680230203bafc8068030ecd9089a001090ecd9089a001050e9ddcf004060ecd9089a0010404f68031012ca6804308019c8ef49801050ecd9089a0010509c1fdc7f785a2030109c1eefae6fc8202010ecd9089a001032ca680100103bafc80160303bafc821a0109c1eefae6fc821c020ecd9089a00104019c8ef498020603bafc8030020ecd9089a001072ca680140a019c8ef49802040ecd9089a003070ecd9089a001090ecd9089a001030ecd9089a001040ecd9089a0010903bafc860b01c9361e9d1546ebf4b894faa4a102e1b1111c89d8ac460102b4b294a0691302d6c6aea3bfeceb02e2c21f0cac1582150c02200c050b2ca686080c03bafc86390304f68018022ca6820a0103bafc8635022ca68034022ca6b2210103bafc8632052ca682220103bafc86330203bafcee090404f6800b2003bafc860f1e03bafc8604190bea32bf3346ebf9dba2b5ec9502c1990557d426e40105aa883592090380c8d9c42ab0142ca6b00a0103bafc800d0103bafdf01b0203bafc80070803bafdf0123e03bafc800805059ee411981105aab429bd0603c984d29029930b09c1eefae6fc80060303bafc80070103bafc800b0303bafdf0052a0589c794bbfc21b80501e38ff805232396a0570e01a2ac9be9f793b0089f0718cedbf01831268babb00ac80403c8f49af221bf06268aa4b03f8c036c31ea0d049031df110589c3d9a08035cc0346ebe3b7e7a7e4e113862801eef1c0f0b78102bfe80346ebf9da8a93a1e102caea181de39ee8e8a79502bfdb1314a191ea9beca502a9bf1203f8f3defcaac4a502bfc7081dde88cac6dce302dd920901eef0e8a4b9a302d9a40201eec1ecdae48102d4d70803f8a5a8dbaf90a102d4d4070c060b0ff9cfa5d7
              else
                0x526303bafca0010303bafca002091c22b82e22c8a224a43246ebdac3e8e6a5e102d3bb1946ebdba0cdf385d902d3a70514a191c2b5da9902bdea014c8ef7bbb6f005a70146ebd9b8d19395a302d3ae0246ebdaf29bacd68902d39f1546e288ace593e29102afa1170397ae051d03f8a6c5e2c4cc8702ef9b0146e2b7f68fe6fca102ef9b0c01eec38fb3a5d102f5940203f8a7d0fa97dc8102ef9c0746e2b7f68fe6fc8102ef980304f6f801a30203f8a7d0fa97dc8102ef8c03058df418e4030c9251eb04268a88e822d6062caac422ce0103bb96ae22d109268ad8d018ca0d1dde86c08a908302e8fa092688d48013ca0103c8e7f08213f5072eb2c6b28003ec0f01a2e1f0e9d9a302ecc7074c8ef7bbb390049a0e4c8ef7bbb3c004930303f8a6bb888cfc8102edee0301eec2e5efce8102ee8a0201eec38fb39e8102eed00219ab862aef0911d8dcd009c60201eec38fb39e8102eecf021dde95afe79e8102eed00503f8a7d0fa97dc8102eecd0303f8a7d0fa97dc8102eecb0146e2b7f68fe6fc8102eecb1146e2b7f68fe6fc8102eebe0303c983a9a41bf6060288189e010c861a90090c9250d113058ee641c10203f8a7d0fa97dc8102eea003068e0a010bdc51de015390558c030c45070406010e0d010e1b01363f040c3e0204230246e2b7f68fe6fc8102ee9a040e12043637020c3a020c9a40a0070e05013638053634090cca408a060591a03db2160591a04fe6100591a051eb050af084aa99a102eba5022eb2c6b09a34c60114a19d88e6baf10297a3020af3ccfdee9f02cb9f010af0849ae8c302cabf010af3cd8cd0df02cdc9010e27b5071dde89bce0d88502ebaf010589c3d9acb201dd014c8ef7bbb4d201e2030ff9cfa0e1a102eb810101eec2c3a1f68102ebf0026e1ee70101a2e1a98481a10297de0114a19d87b4c6c30297e1022ca686050901a2e1aa98998902cff73f0ce026fd0404f6fa1fef01088006010c9a3ccc0155b04ee80b03bbadf215e201268babb215ea032caba820b30201a2e1aba283b302d6ba0302d791ddb2ceb8a702ccc80214a19d9df8a2e502d6b80302d791ddb9c4b1bd02cce003308c99a1d981ede102d6b80801a2b2f8dff69102d3ab01149c93da99f2bd02d3ad61024a010589f026db081fc4f2c62a9326308c9995e6a1fbf102ce871709c1eef7b1a894281609c1eef7ac888251d7034c8ef7beb9941bf51a01fc0488010bd8048d0201e38f9004a80111d8dcb404ad0201c299fa864f980701c29b97964f911b1dde91e7abd48102edf20246e2a8d9eae3f08102edec0a03bafc82040b01a1e08de8ecc2a808b70a03bafc801a0c01a1e08de5b1c6a808a10503bafc800b154c8ef7bae1a016c1024c8ef7bae1a013c70409c1eef7ac869216bc0a46e2b7f6b5efd08102ee9a24028c31d4010be4
            else
              if index < 41 then
                0xe2b7f2ed8cdd8502e5832c16e98299c08f98840b281c84a1821da40416dfc0aac8e39886670203bb90d03de8014989aba045f50203c8effc9c46b80403bb90e8409f0403c8eff9901ee50316dfc0aac8e398865d0203c8eff7b424d50403c8eff7ac24b9042689dcc0409d2506c9ed801d9c0522fa99801d9f0322fa99801da10816dfc0aaebce92a01cbc0106c9ed801d931606c9ed801d830216dfc0ae91d2bbd03fbd0d0ffd94cd92df02dbbd0203c8e7f0b005f20102d791e3cb8dd18102cc93032eb2c6b1f80eef1404f6804fb9044ee0618e030c0d263442f8010581a250ab030bd051920201fc529e010bd056fd030c0c0230200401f61e1350f060d00746e2b7f6dbf8a48102fae8054ef25dce014ef060c30104f6c260c6192ca686060d2688d48c2adf044c8ef7bbb0e452cf0109c1eef7b182d452d0073622020c9644b9100be244a91751925cf9010583d25ff9052688d48c06c30103c8e7f0b20ca1032688d48e06ce070af3ccd0f9bd02dc99022688d48e0a8b0103c8e7f0b60a92024c8ef7bccca62ab60301eec299d9b08102f9fe03149c93b4919e8302f3850601a2b2f5a4fa8102f38401149c93b4919e8302f388022eb2c6b2800d99010589c3d9abe20dbc033441c70230348e06058fb45fd22701f6051101eca039f90226e882a23c9e0103d098f0863ca20a0bde46c704058fe45f93193082d6f8b8f0b88b02c1f0190380c3bcb0233b02d791d9e6aafbb502ede401308c98f2b49cb8f502ede4042ca68607024c8ef7bbb0d001093082d783b9b49e8102ffaf0514a19cf7c3a8a702edd50209c1eef7b181a0010601a2b2f5a0848102f0e804041f92021c28bd0503bb9cd64dc00936060c02d6c5bef8e491a101053082d5f78dd3ab812c850103c8f5b6b02c8425059b84598f0202c8c805010585a446f70d268adcd21fe60103c8f8929e1fe80103c8f8929e1feb052caba429c0032ca686050901c297eab410cf470bea48a65616e98299c0d9e5b00eb81303bafca0060b09c1eef7b181d604090589c3d9d8c425f81909c1eef7ac8294409e1205a6a617f70703c8e7f0b411c0014c8ef7bbb5804dc6064cbdd0eca5a03ba00604051201c297f5a40ed9011295fab8e20edf022eb2c6b28411b90909c1eef7b1a6ac4da50604061411d8dac00df70201c299aba258ef0501c29b96e258ea1101a0110d2eb2c6b2981183010589c3d9acd4119e122eb2c6b0881da9010589c3d9a0981ea5063082d88eecbbbfcd0dff1551e845e50e09c1eef7b1aa8448990309c1eef7b1aa884ca93903f8f2c1cf8cb49302d4930f1de380dfeaaeb702c09c0201a2e08793b6e702bff8022eb2c6b5d823f6010589c3d9abd607a50303c8e7f0b603d9022eb2c6b5da23f8010589c3d9abe207ce0304f6860f1a04f6805d024ee03b1f2ca686
              else
                0x0116dfc0aac8e0b08008ea1f01a1e08cf2bbaf9008d61e03c8efa78c3af90303c981c5de1fc60801a1e08cf388c6d827c60116dfc0aacec4cca027c6011c8983841bff0a16dfc0aacaef8cb007ba0816dfc0aac8e0b08008ab1616dfc0aae4d7cca2279d04040506040b02040b0604070e12e00df81a0589c3d9a0a02a8b032eb2c6b08829f1010589c3d9a0a02a8c0d03f8a5cc8e94f1d706990403c0a88803c2053082cd8fa59b8cd111f70f3a900db50316e9829d88f78ef411d82a46e2b7eed88ec89902ef942b3082cd98c594f9a902cba01a3082e5828ec8e3a502a7e50802d6c4f182d281f102d58b0e02d6c4f189c7fb8502d4d32903c0a888028f0519aaa801a609149c8cbe99a78102cdf22b4c8f9ed298ee14c60701a1e08d98c587e429ab0f16dfc0ae91cb8ee214c41b149c8cbd94aec502cef82e2689dbb848cf3603f8f2d3e4d7b48702e5ff0146ebf9da8a93998102e5ff0646ebf9dbc8bebee102dd980f0ba20a014ee60c0a4ee6052701a1e08d98f1c88401b50226b79c9401f00103ccb4bd8407ad042eb2f2d8d8178f0a2ca8d82cb4022ca8d847dd042689b9c40cec0f03bb8ba416ff022689b9c045b30203bb8bb84e9b0203c8ee8cf026bb0503bb8ba42cab0203bb8ba447cb081c030b46e2acf3c586efb102aa8c1705c4e1801c8c0205c4e1801c8b070ba012074ee0192216e9829d8cbdada47b0103ccba9aa803aa3116dfc0aae19d9ea821f61803f8a79edc9cb3f102e4d92203ccbfdef405be142ca9b415a90101a1e08cf4f4f1e221aa062ca9b845ef0303c8efa6f42aad0103c8efa6e42ac30203c981bb942f800303bb8f8445fb1001a0070e02d6c6d1f6cfb8e91ec60d3082e5eaf9bcb1811ee72516dfc0aacef1c0a020ed4501a1e08d98c5a9c410f32446e2a8e5b7b5bc81038ab1184c8f9ea5f2982e0109c1f2c7e2d8b2300309c6fc8bbbf8b2030416e98299c08defac010509c1f2c7e2d8b2341c01a1e08cf2bbcba63a315403da1416dfc0aac8e1f1c604870b01a2ac9be9f6c3d001d50201a1e08cf2bbe3d003ae024c8f96ffb4b2550101a1e08cf2bbe3d0029b0216dfc0aac8e3988001ef0809c1f2c7e2dcc002aa0f46e28ef1d7bad9e702bfd60409c1f2c7e2dcc001d90109c1f2c7e2dcc001f80101a1e08cf2bbe3d2029d0946ebf9da8a9398e102e0a80201a1e08cf2bbe3d00391020380c5928048d71916dfc0aac8e3988602fe0502d790c5e49ee58133a10701a2ac9bea9ed080019e0846ebf68885ebc3f557862d2689dba40bfc0103c8eff8f20bfc4046ebf9dbc8bec4a102d7bc3109c1f2c7e2dcc04b024c8efaa28ad81e9b0416dfc0aacec59aa01dfc011c84a1821e990616dfc0aac8e3988601db1309c1f2c7e2dcc0450e46ebc1c691d6e9e102c5840a03f8f08facaeddc502c5900346
        else
          if index < 46 then
            if index < 44 then
              if index < 43 then
                0xc8f8e080010403bba4c0181203bafc8601fc0703bba4c0080703bafc8601e704268ae7d0010203f8a58bd6cba6e102deea0103f8a58bd6cadf8502dee9092ca680310103bafc88430103c8f8e080010303bafc8601d60603c8f8e0800103268ae7d0020603c8f8e080010303c8f8e080010503bafc882a0103c8f8e080010403c8f8e080010203c8f8e0800106268ae7d0010a03c8f8e080010504f6806c0603c8f8e080010403c8f8e080010603bafc8601b00203bba4c0060103bba4c00b0c03bba4c0020503c8f8e080010403c8f8e080020503bba4c01819268ae7d00203268ae7d00207268ae7d0040103c8f8e080070c03c8f8e0800109040207268ae7d0050203bafc84050103ccb3dc840c0103bafc840d0203c8f8e080010203ccb3dc840a0103bafc84090203c8f8e0800a13268ae7d00103268ae7d0050103c8f8e080050304060303c8f8e080030603c8f8e080040903a6c6d4c02bc30103c8f8e080010303c8f8e080020303a6c6d4c02bbd0106efb09ee02bbe0103a6c6d4c02bbd0103c8f8e080030e03c8f8e080010503c8f8e080050e09c1f2c3daeba00f97093607020589c3e19fe014f20609c1eefcf0e08814eb0e63f990c7a102ebb51c01eec19fbadeb702ccc40446e287feb2ccd38702ccd20603f8a4cafd92c99102ccc0040589c3f2bd9815810246e287feb2ccd38902ccc20746e287feb2cccdb702ccc00563f9b381a102e9fe1e1de384d9e4bfa30384b7060589c7999db210fa1f01a2b2f882b48302f4ec0203c8fcb9f837862d2396b0100503f8a4cc98f0d8f102d5bf0146e2888cfbf986a102d5c10703f8a4cbd099e3d103879e0704030a0589c799bae00b830126b78ed010c1071de2f5e28dd8b902201de39ee8bc819902effb0103f8f3def8efc89902effe0246ebf9d9e48ac5c102effe0b04f6d41cff052ca9b83edc0146ebea99e6fe9eb90392e1090ba607020ba6060a2ca9883ecb0403bb90f43ecc0201f0090304f18cae21f8043bd7a021f50f2cfbe608a80309c1f2c7e2d3c009e10901a1e08cf2bbaf9009e2034c8f9ea5f19409fe1109c6fc8efbf0fa0886024c8f9ea5f19409f80d01a1e08cf2bbaf9009f25003ccb9b2a40efd0103ccb9b2d60eea1109c1f2c7e2d3c009be0409c1f2c7e2d3c009be0101a1e08cf2bbaf9009c10d3082d5bb81f3e6e1039c0216dfc0aac8dfe1a009b71b01a2ac9c8fffe7b033f30b16e98299c089b8a2163901a1e08cf2bbaf9008f62c09c1f2c7e2d3c008e50246ebf9d9e48ac5f302ed95021c89d8ae01aa0701a1e08cf2bbaf9008e1032ca9b61a91024c8f9ea5f0b407810301a1e08cf2bba3f009910116dfc0aac8e0b08209912016dfc0aac8ded5e0010216dfc0aac8ded5e0010509c1f2c7fbd4c62793024c8f9ed298fa1cf21d01a1e08cf2bbaf9008ea
              else
                0x01f802a10f46ebd697d6ab90910382a4084fd801034fd801054fd8010801f031010ba2350301a2b2abf683f102edcc01149c8cc2acf1a102edce0204f68e36150ba607021c88fc8831f70c4ee64f1101eef0cfb8f383038a99091de39ef0e39199038ab10704f68c050101a1e08d98c5a28402ae0501a1e08cf2bbf29402a90816dfc0aac8e3f98408e9040ba2100709c1f1d1e68de44bfb064ee60c0602dab5968231df0a4c8ef7baeba009014ee019050ba00f084ee203060380bdea8031d3020380bdea8031ce1d03f8a7d1ecb1d881039fa9091c301e02d6c6c48dd6e8d11aab013082e4b6fdbcb3851aab0301a2b3dc808b9139d30302d6c6cab6cf9d8139d8023082e589f2ca83a339d71a46e289e7a1c79db502d4eb0246ebf9dad6a4c2dd02f9911503f8a7d1efecd481039ecc0746e2b88190a7a081039ec6274ee0360204f68217073082ebffe7e7c6e102f08c042ca68601a3024ee0300b2ca68601a50201a2b3dfc4f39138f22616dfc0ae9593f3ba010303bafc8c34022ca6840e0103bafc8c320201a2ac9c90ad98fc030116e9829d898882f8310303bafc8c2e0a03bafc8e010316e9829d8cbff3ba010316e9829d8986e3c81c1316e98299c099f2a8090316dfc0aac8edf1b606a30303bafc8c0a0416e98299c09b9cf8012002d6c78bb2909b8102ef821d0c052403bafca0020303bafca0020603bafca0020503bafca0010203bafca0010503bafca0010203bafca0010603bafca0030103bafca0010503bafca0090546ebfdf9b7e4dc95038dce080af085a4f8bd56c5010af086a9d3fd56cb0101a2b390ccd3af56d20603c8f7b7a60c02268acfa00d0303c8f7b7a60b1103f8f3ac8ec0bf8902c38b0146ebeedfc0bec3dd02c5c70903c8f7b7a6040203c8f7b7a6031c268acfa00109268acfa0020103c8f7b7a0020704f7a40d0246e2b880ea9ecc81039bc90346e2a8b5ecccbc81039b9f09268acfa0290203f8a6949495c6ed039cf01246e2b7facae8e88d039cf70503c8f7b7a6180503c8f7b7a6171c04f7a4441346ebf9d7b3c5aae102fca8051fc4d4b0042d268acfa04202268acfa045022cac981a0103bba0b02b08268acfa21601268acfa21a0403c8f7b7a63b0d03bba0b01a0503c8f7b7a6310503c8f7b7a62f0850dc060250de02111c89ccf07a9e0102b4b1c4987a9f0702b4acd8c02dd2122ca68002d20103bafc8602d2024c8ef7e786800185024c8ef7e78682019a0203bafc8202cf032cad840b0a0589c3de9680080203bba4c00601268c88f208074c8ef7e7868201084c8ef7e78682010409c1eefae6fc8401054ee0019d0104f68001fe0202e38cb0018b01268ae7d0010403c8f8e080010503bba4c0070103bba4c00c172ca6827e03268ae7d0010403c8f8e08001032ca682780103c8f8e080010203
            else
              if index < 45 then
                0x1103bb96a0010b46ebd3c6d8ccda8102bc8a21020a13308ca2a2918197b102d8d7034c8f9dc49df01abf0109c1f2c09a9ea21abf030589c794abfe1ac5030589c794ac801eaf012689be8023e30446ebdd8dacc8b0e119a7073082ce979a939ee1538b0401a2e0e2d5bf910397940101eec2c2cea0810394e3011de39eeda889f70397fa0309c6fc8bc180e014c10404c1f881b840af0103cccfafb840b70116dfc0aacca58ff21ff5072689d8d41e970116dfc0aacca59baa259d220ba0400204f6924b040aeffda5bfa102f5e40746ebda99cb9497a30394970203f8f1f097bdf5b303949a0201a2b2adac90810396da011dde95a99dcc810397b90d0ba60a020ba609100ba20b014ee601c70b4ee601ca0209c6fc8bc0f2ea02c00201a2b2d6efe0810396a501149c918b9ac2810396a81146ebdba8d1d7eba30393d10432040e04f68c090101a1e08d98f1c88a0aa10901a1e08cf2e8989a0a980203bafdf4040716dfc0aacc9ef58a10ab710ba009024ee203164ee003074c8ef7baeba00d014ee028024c8ef7baeba00d014ee0260203c8edf6b026d4030ba01b0d4ee205014ee2061b03f8f0a7d3c2ceb902ed8509058d9087a1ea55e2020ffd85c7baa102ebee02649f98cec102fba80209c6fc8ef7868004f20304f686330c4c8ef7bae5d202c40c2ca6a0260d2ca6a0150c09ddece828810b02e38ca80a0818cecee027ee07300a0830030901a2ac9c90abdc8054f50503f8f0a7d3c2ce8902ec92084cbdd0ecf09654ff0c03f8f0a7d3c2cebf02eacc080c98010701f007100af3cda9c5bd0385a7030589c3d9a1f602ae0201a2e1add88b830385ac0314a19db9fc9bb502fcc20602d791e08cd6cdb50385b31f16dfc0aac8dea7940cb81503e690041b1fc3f88034ba0b4804db0203bb96a61c0204f7a004d70103c8f2f9f6051203f8a7d0fa97dc810396e62b4efe04bd0104f78006c80503f8a59a8fa6ee850ac50446e290dfaec4ed850ac4070290020503bafc800a020c98040653a0010701f6230223948c20940102bbcf902096023082c887c5f6dd912093034f920e0203bbcb960d0202d6c4c1f3d4ebf109023082c885bbc8e2fb0b1f3082c8859fbf8cc1020402dab596801ffc013082c8889287f9f11ffb041593d2e00180dc0101e8a090800180dc034fd801034fd8010703bba2a00794021de39ee8e8a7910383bd0216dfc0aac8e893944ace0203f8f3defcaac4810383bc0a03f8f3defcaac4810383b70d46ebd5baa58d869502f7c90203f8f3defcaac4810383b2041c96460a01e8a09bb062b4051de39ee8e8a7a10383be080c06040f9418071de38cfcb4d19d02f9f20103f8f3defcaac48d03839e0430200201f6200d46ebf9dad6a4c2a10383870218ce81f01fa701028ea3f9a01fa70601f6230d02dab596801fa503
              else
                0xab9fe5bab702f9bf020074031de3948af5dba1038aae1003f8f2a58c88b0b1038a910903bb92e225950d03bb89e039b0022caba26cc612028eaaeafc7cbc0100340100360318cef4d04eac0446ebf9d6c1abab8103958e0e46ebe0a6eeed8ad10389ca0946ebe79889b19f890393ac0401eef1c0c491870393b30319a7d792d674d10a028eaaeafc7c8b0346ebe0a6eeed8b810389be3146ebf9d6c1abab810394982346ebf9d6c1abab830394831820b9a9fcbc0184f91746ebe0a6eeed8bb10388c30446ebefc3b9f8eb810393d5062ca680038b052ca680038a0703f8a4d8fde4bed902f0de012ca68003850146e289b4da87ca9102f1ac0446e289b4da87ca9102f1ac0804f68001ab0c2ca68003850b46e289b4da87ca9102f19e0c46e289b4da87ca9d02f0b30446e289b4da87ca9102f191042ca682270303bafc845c0603bafc8602f2032ca68003880204f68077042ca680038c0303bafc8603900503bb87a001e8032ca680038e0203f8a58af992ded902f0860446e28eecd0a79a9102f0881003bafc8602fd0e03bafc8602fa2704f6b0040346ebf9d6c1b0a2f10392e10216dfc0aac8dd92e812a20316dfc0aac8dd92e812a90116dfc0aac8dd92e212b30404f68043020001e0010401e31f03bbabac0a2203bafc84240346ebf9a88ee9f1810391e80103bafc84210646ebf49ecb8bdb810391e10146ebf49ecb8bdb810391e10703bafc84140f03bafc84083416dfc0aac8dfad965ef30316dfc0aac8dfad945ef50216dfc0aac8dfad965efd0116dfc0aac8dfad965ef50c16e98299c08baaf0499e0516dfc0aac8f1c4a44ee22946e28f9b82edca9102eea70a04031446e28f9b82edca9102eea21446ebc5bdac8c8fb702f5830246e28587fbc0809102f0bd0616dfc0aea2e4c9b005bc5b16e9829d88f4beb048981201a2b288b0f1a1089701149c8995efdda1089c032caf80078c0416dfc0aac8d383b412e009149c8995efdda108a30502d790d482c28de102bebb0203bbb0c0079d01268bd2c0079e0446ebeeeb8fedfde1038c960601f007ac010ba00b89032cf59c25f3132eb2c7a0c003e00909c1f2cb9dd6c046bd0201a2b2a7a2bc8102c69a0102d6c4edc7d6839102f59a013082ccea92c7c5d102f59a0709c1f2cb9dd0f031bf034ee611024ee6100204f68c080304f68e021b2689a7a0169a0103c8ed80a01fcb0302d790d4dad2c1e517b301308c8aa69c93dee117b30309c1f2c7e7bec41ae50b09c6fc8bc0e08a14ee0b0ba65e0616e9829d88f99ac00bcc0d03bb87c42a0c01a1e08cf2bb95f011bf0616dfc0aac8dea79411bd0716e98299c08aa7a00ba40701a2ac9be9f5f5f40ba10616dfc0aac8dea79411ad0601a2ac9be9f5f5f40b980503bb87bc010316dfc0aac8dea79411a11101a1e08d98f1ba9a20aa
          else
            if index < 48 then
              if index < 47 then
                0x2801029028050284241c0380c3bcb00a0407c80f241fc4d4b00602308c96f4b3ac8c8102d7920b0af3cae481a102d7e0020baa96ccf102fdb10402d791c78193d58102e78e04308c96ff90f3c2b102e78c0402d6c5b889abfeb102e6d9013082d5909687d0b102e6d9032020a00d01a2ac9beaa3eba00aae040baaaaf5c703898e010192d28ad5e10389ce0204f6f05785012caa9c58810704f6d460c80201a2e087a78ee102fbef021de39ee58185910390980516dfc0aacca9b5f233820536060a2ca9bc0184a70a03bafcf801050011ee2604e011f00b54b2a614011fc4d498150416dfc0aacca3ed802ade0403f8f2c8e0dc9481038f9a0301eef1c0bf9b81038ffa022ca686110418cedca8530303bafc8c010901e2bcc03ba20203c8fbf0e40cd40304f6f416c20203c8fe8f9814b90303c8feb1b413fc0501eef1c0bf9b810384ab0203bb89d2308b0746ebf9d69ba2d4e1038fe21103f8a4dcc391a7d302eb8b0146ebf9d69ba2d4e1038fd90646ebf9d69ba2d4e1038fd60601e4e6b3c00187db0404f7845f980846ebe5b08cbdd4f3038ec60c0e0c04340c04040e0203c8feb1b40187bc1004060d043bca0107e1a9cab102c7e001649ddd86f302fab70203bb8ad01eb90203bb8adc21aa0304f6c01ebc012ca8c41ec70204f6c2208c012ca8ca2380034efc50b00204d25aa3030efbe4018eec0b0efbe4018ee50304f6f050c2012caaa250dc0304f6f86fc20b2caadc0181d60103bb97920181e00204f6cc3bf5012ca8e23cdd0301eef0e6c28381038bb4011de392cc9e9191038bb8030ffd90fdefbd0391b8070ffd96eef5bd038ba4020ffd90fdefbd03919d020192d2ad8fe10387cb010ffd90fdefbd0391e7020af3beb39ea102fbb90103f8f28fd3de94a5038ba8081de392cc9e9199038ba50d0002bc0b03f8f28fd3de94a5038b98030ffd90fdefbd0390e90101eef0a89ccb810391f8022ca6a005034c8f9efeb99009a00f02c8c430e30114b4d474a00214b4d266da0201eef1c0c491870395ff0201eef1c0c491870396810201a2e08add94f102fcf0011de39b9cc5bba10396840201b6efc066cf020e9e87f8018f9601019c91a8f001928602019c8f8fe631c3050c0a02019c8f92b831a6020ecd91c9f0319d03019c8f90c831a1010ecd91c9f031ab030ecd91c9f031ae040ffd97f4b69f038bea0403f8f3ded6a1f0bd0396de1b01eef1c0c491870395860201a2e08b89bd8f02f3c1081de393bee4b39d0387c40246ebe3f6e8acebb7038bf40401eef1c0c4918703958b0214a18ea496baa902f3b41701eef1c0c491870394d9011de39b9cc5bba103958a0403f8f3ded6a1f0bd0396af071de39ee5adaba10396990103f8f3ded6a1f0bd0396aa370c3e090e240d1fc4d4b0203303f8f2a58c88b0b1038ae90b03f8f0
              else
                0x03a185020589c794c4e41bce0201eef19ab6c78103a1910204f7901e9302041a0403f8a4d8faa9b5d102fee80146e289b4b3fe9cb302feea0203f8f3ded2e6f48103a1cb050c030646ebf9d69ba2d4e103a1c40303bba3e61eb201268ae4821ecc030c0a0203c8f9b09c1eae02360a02268ae7f01e9e0346e28a91998afcb302ff830203c8f8e1801ea50403c8f8e1801ea60704f6b05e0209c1f2cba2c5d23ac7040589c79fa6f414ee0326b5cda028fb0203c8ed80a43082012eb2f48a9230b80403c08fc037d40126b6bff038e10f0ba612020ba6110230091a16dfc0ae94fcf5a43a8e0503c8ed80a614e10226b5cda228ca0103cca7fca62a8d0103c8ed80a430ab012eb2f48a9232c70403cca7fcd6149a010e9de1ec3c950516e98299c3c982a22f950246ebc2f79189c2b1419a0416e98299c3cbc8fa2f90070198d6dd8013d3030198d6dd8013e10414b4823c860214b3f0660509c1f2c0998ee424100be21809019c8ee88002d91b09c2818dad9fd203961103c8fca4a041990314b4823be70e2eb2c6b7c86b800402d6c48da2a197d537dc013082c2a9dab29ba537de2009c1eef7c9f2b4018cf8052eb2f2d8822aec032689a2f43edd1703f8a5c59f8df3d11ced071fc4d4b00e061dde84b4b0accf31b80603c8effb807ff70a6e520e19a7d4d7d80180e3154c9185e59bd240ac100001c0192eb2c6b0bc5df4023082c2a9dac68dc530b3030589c3d9a2a65fa003361704367c0204450d3082c2a9ded9d7e5309a033082c299e5bba8a9380702906c0503c8f49ba277de03268a9fb077f40303c8f49ba277f21136680203bb9eb22ff31c1c89f6ba7fd0202eb2c6b0ec5cf5010589c3d9a4905ea50d03c8fb909c0194a40303c8f9e3f45c8f133082c2a9dccc998534cb013082c2a9dcf8bf8935a120029002090290080b0290060c0c98030901eeefa3eeefb502d6b60446ebc3fbb4c2b98502cd80040ffd858fb18502cdec0379c0b6b702d9ed010baaa5e1a102daaf020ba04b0201f018022ca6d007034ee6580604f69467012ca7b47503003c053836082ca6b00b0103bafe9a0b0103bafdf8190c03bafdf80e0316dfc0aac8e3f8a6219403268d808010d20316dfc0aac8e3f8d421940a0ffd858fb2f102d5f30103f8f0b59ff8eae502d5f71201f6090201f6082303f8f0a6fcd99da102cc8d0146ebc6eec9a1df8502cc8e1f04f6a0090e0380c3bcb01e06268d808010a90104f6a006012ca6f80b0f0380c3bcb00a1701a2ac9be9f6f6f009d90416e98299c092d28409d60909c1f2c0aab3a42bf0040ff9c093d9a102c7ce1f181c041dde81f28490fd02c2dc191dde85e0f4d8f102c5b60303c8ece6d443d9154c8ef7baed9279861103bafc86041603bafc82040203bafc800a0303bafc8204180fc08039023639020e221636
            else
              if index < 49 then
                0x0c0946e2aab4bcaff1814dcf0102d79186a5c7d6e10dfa01308c8fd9b285b7dd0dfa04308c8fd9bff1a8990e8d1903f8a6ebb7a495b102e7c30146e2a7bba8dee78102e7c80346e2a7e9dba5978102e7cc1401eec38edad2890398c24e46ebefcbbddfcda502fe803d46e2a7f69a908beb0397830a46e2a8a4ccd6bbc30397c90403f8a7d0b8b7a9e1039adc0146e2b7eff0b1a0b9039aea0209c1f2c2cad38802d23401eef0aadcbf9303b3bb011dde95bdffb49103b1ee1e02d6c6f1e2b6d18521d30202d6c7929ca1f6e10199d1043082ecdd95a488d50199d007002e0a46e2b2cdaf80e88103b7bc6101f412010c1d050413304ee00b0204f6860a3a0589c3d9aba001a20803f8f3dff1feef9d0397960a03f8f1f7ffcff39103988d0103f8f38397a383a30397e70146ebf9e6a2f1a2c3039898063082d8aaa1c5eabd0194fe1402d791e897b5d1c103b4f1032eb2c6b1f00299010ba002a0020ba002c20202d791d9f49691b303b4cf0e14a19e8fe5dff703b4de011dde8a89f6f28103b1c80103f8a697baaf908103b1d1034c8ef7bbaee05b0d50d002e30303e69003463082d58e8fdeccb143dc0204e4cdfee420b5018c769eefd201e504769eefd201e20404f68601df0246e29ecb9eb39c8103afde0806f6939a1bf30504f68601d20402d792c5a2cb85c103b3e0030bd00b020ba02c124ee2211856e0050b04f68403019303d3a1a5e638b61801a1e08cf2e7c8c03eed0116dfc0aacc99fab23eed051dde80decdd98132cc0d09c6fc8bbbdad044fe06308c83dbffb7e39503eb100192d0c98fa102d3bc0903f8f1a7b9eff4eb02db8d0579c0b6b702e4ec1c11d8d7e0110903bafdb40e1b0af3be86f8a10387f10236051103bafcf8011001a2e0879da2e1038a95020ffd92dadee302f1950e03f8f0dd97d8f48702eccc0146e288a99cab8ec702fde80602d7909898a88ab70381a501308c83e4e5f5ade10381a6180ffd948cc5bd039698070192d28ad5e10394c6010192d28ad5e10394a90e0ffd948cc5bd0398b5020ffd9baee3bd039fe10404f6c215bf0304f6c215cc032689a2e01be6034ef21ead04001afe010192d285dfe10392b60201eef0c7afa7810393a303268ae7f01ef50203c8f8e1801f9005001c8a01000ac801000aef01000af60303bb87a41aeb031de380dfeaaeb703878b0214a18df9cdea810387890102d79097eba8ae810387a6042689a3841be801002a014ee6040703f8f0aee59381810386f50502d79097f29ea6b903878401308c83e19d8586890387850501a2e0879da2e10388f50303bba4e415850303bba4e4158e0102d79097b3d28ce102d3c901268ae8e215930146ebf9d69ba2d4e103a1a90403bb87a41ac2010ba41e8e014eee1eb3022689a3841bc3010ffd9baee3bd03a0fc020ffd9baee3bd
              else
                if index < 50 then
                  0x0bed034ee001a20301f041120ba21b060bac71014ee076044f9001850803f8a692f4fce5a1039a9e01018aefc240010ae2bfac08070ba23c0358d3842bec0a01f015080bbc03250184fa8a2bb3010deca9d42bb4144f96101703f8a692f4fce5a10399b60146e29ebbe2f3f7e10399be1501eec1baec80b16ed60101eec1baf5ecb16eed011dddfde3aefbc16ef02303f8a7d0aacbbab103a0fa130ba60b1001f0080b308c8fafacfd84b102febe231de39eefb1ee8903bae5021de39ef0b6e08103b9f30209c1f2c0c48a9a0bc2110e0401360b0436090f0589c794eba20bde03649eb4dcbd15b50801a2b2a4babce1548b040ba6eb99d103a2a9010192abd6f7a103a2cf02069ef0458c1636070236061102d791ddaf9291a903bdb71d0589c794eb96018d020af086feaa8d67c23501eec38fdfc48103bfba1e01d28e0ac92903f8a6f4c289c88103bf8e104c8f9e9c83a44cb2012ca6bc4cb1014c8f9dc8ac90090103f8a6f3f9b39cb103b6f3090183b001b10f09c1f2c0c0a298070b22fbd002a10116dfc0a3919dbed002a0040498c0a04cd30109c1f2c7e7bc804cd20c09c1f2c0c0a298090c01a1e08ca2edffa0050a16dfc0a390ff84a0010516dfc0a390ff84a001080589c794f78025fd020589c794f6f825ff020493c98057c6100c269a0107ddfbe3c54ee70163f8cfade5040502d6c590c694cfa705210c060b308c92dccefbdea148c704149c8eeae6cde1538e011de383d9faa98111f50a02d791ade788adb17989180ba00511300314360f1701eec2bbf5ec8103b4c10846ebf4a8ffb5e1d503b6e7100589c3d9abd00af20646ebf9e0f5d5b1c903b6d4290184f6dc26a6010ab18f9226a6143003430ff9cf9beba103b3ec0214a199cab2fee10398c7024ee602060af080dfecc90398b70101a2b2d1f9e0a10398af0c03f8a68cafbdf98103b2e20346e29d89aaa7b0e103b2e50701eec2c2f5d08903b3fe064ee605280c430b363b290ba0030d04f6b0240e03e690231b040904040b120fb1c840ee010189ed9441bb020693c054f8010b80ca9ed037d60536928876df020b80cce69837c6010b80cce69837c6010b80cce69837c6030addb98037db027cd1b58637e2020189ec8440eb070addb98037ed0203f8a7a39e95bfe103bffc0b0189ec8440e6010addb9c041b9032eb2f4d98038850c0589c7a49cc03fee014c8f9ed296e040810d4c8f9ed296e040c80109c1f2cb9dcba0419b0846ebe798fcac99810205149c8cdf83f5914e990302d790fbf6e6e3c102f6fd0146e2b7eefe979c81039add0402d790fbf6e6e3f702f7800103f8a7a1fbc08481039add0146e2b7eefe979c81039add430af3c4cdf7a10d900102d79186a6fde4f10eb301308c8fd9c3aca4990eb7024c8f9de5fb8004b10109c1f2c2cad38804b31604
                else
                  0xc0efc433bd0109c1f2c88ee6e01fbe0130111804f6a0030704f6a0020446e2a7f5a7f6888303a9fa0346e2a8d28d82f3a703aa930146e2b2e594b5a88103aa92072eb2f3f7a03dc9010589c79e9ec23dcd010589c79ff4a2529f062fae0901149c88ea9cefe120d3073082c7ffb786988120d603360c02360b083082c7ffbb99e08120c90a0192d1dceec102f8c9010ffd9ba2ffc702f8eb0c01eef197a7eee103aac90e03f8f1f3b3a78e8103a9e2094ee6180203f8f3def8eeee8103aac10516dfc0a393affe9809b60b46ebf9d9e485808103aab5101de39afad0a29103aaaa08268fdee027b80901f0200c5df1ac070f01f00e1f46ebf9dad69efea103aa841376838b9802e80f01a001a20101a1e08cebc8daa038b2024ee60e0d01a1e08cebcdd18038a3110192acafb88103a7cb010ff9d2d0858103a7e60201eec2e5c3a88103c58a090589c7b7f4f464d301088213a50104f680120a04f68617210af080ef9da103c4c113068e3e010ba0100201a1e08cebcdd18437bc0404f686180201a1e08cebc8dad437b60104f686162001a1e08cebc8dbd0768d1201eec2ea888c8703c4ab011dde95b7b5e29103c4bd0f047c024ee6210301f0160204f6a0200204f6a01f0204f6a4050104f6a408064ee61a044ee6180209c1eef7ac8c9e01d80d09c1eef7ac8cda01ec0509c1f3dbf9a3803cd20309c1f2cacccb8050ac0e01f9bc05010fbcb609264c8f9ebebb804eed013ad412aa1a4c8f9ebebaf84dea014c8f9dc8e2a006d5061ea3a0128e0101fc0b010bd60e0209c1f2dcc4c8a8019ce3010397c412900301a1e08ca38af0b006c60a028fc8d012820e4ee0680516dfc0aaeedbd7804db0080ba04e37769eefd2310204f686300216e98299e687dbfc4db80204f6862d1204f68403251de386ffc7d2f708a7044cbdd08eda8608b30146ebcdbaa6edff9508a12e029004014cbdd08edc8a07fa014cbdd08edc9007f30109c6fc8499c2ac07fc020ba00c1e55d80405059e90011f03bb87ac058a022689a39204a257058d8ffce6bc2caa01058d8ffcdba00785014cbdd08edcc4078d0302d6c4c1b7b9cdb91ab30b09c6fc8bc0d7d40184a10f09c1f2cb9de6904bcf024c8f9dc8acc00c800301eeeff0858c8102f2b4070192d1dceec702f3d9010ffd90f28bd102f3de024080e81c870109ed802d850f37dccfc01bfd010ee3e02cf5054f8001024f8001024f800107028217086e142801a1e08d98c5efec4b820209c1f2c0c0a4c40cb0020fb1f849e6014c8f9dc8acb40c9c060493cce020d50126b5959a209c0116dfc0ae91dbfaa04afa0501a1e08ca2ee8f800cae0616dfc0ae91d784a04af20522d8108502239410d90201eeeff19ea58103a09f0646ebd082faf9b9e103a094040fb29a41a4010589c794eba20bb8014c8f9dc8acb4
      else
        if index < 59 then
          if index < 55 then
            if index < 53 then
              if index < 52 then
                0x420d3a9801b60101987c010e0a01361c0a0ba00a08360f1779bfb8a5530179bfb8a516010baa9dc6b101830502d6c3d6cbf6f8e141f717149c80c6b1d6f766be100baa9dc6b17b2b04f7f8030e04f890010204f890010b04fac0010704fac0020504fac0011101a2ac9bf0eb83f201b38a0f16e9829a8c95a08801b2fd0a0192d190e5d107010ffd8ae9f6e11f2146ebcce491c3d481020146ebcce491c3d481020346ebcce491c3d481010736130203f8f0f399b1f281020346ebcce491c3d481010634040246ebcce491c3d481010746ebcce491c3d481010a0002980701eec194a2bdb502f1da101dddfa94a2f2f302f1a8021dddfa94a2f8fb02f1ac0103f8a4bfcc98f8b102f1b80403f8a4bfcc98d9f302f1c60146e286eb9793a4e102f1c71103f8a4bfcc98d9f302f1c10146e286eb9793a4e102f1c20846e286eb978fc9f302f1bd070b89f59502f7f30f1de387c6caec9d02ecb50346ebce91e5cdcaaf02ebb50346ebce91e5f4e0b102ecc6051dddfdffaceaa102ebcc113039072688d48603483615270055010ff9c3a2af9902ebe70101eec1bde68fab02ebee047993b8a302eca1020ba6e4dcf702efcf010192ab99d69302f1c1030b8a82a502fcd5017993b9b1038cc30307d3d8b3239d0107cee287239c015388eae123d80304f6b2411324881ffc100ba6e4dcf102ebf31001eec1bde691d30384b10131c01ff8442eb2f2e1a0080146ebc6f6aa8fb4d50396ea0301a1e08ca2eeb3c411c30116dfc0a39181f78411c3080bd2010a380b030e050136130536110b16dfc0a390f9f48001112689a3901e010baa9799e1039daf010192abc1eba10390ee0346e29182b3bb9dd10392f21a0ba6e193b1039d91012eb2f2e1a008070ff9c7bcd98d0392f40201eec1eb9fe0c3038dd1020192abd0d8c7038e86010192d1d9aec3038e85010589c794eae0041a0ffd90a4d4e30392dd010ff9c7bcd9930392dc011dde829cccbeb1038da9050ff9c7bcd993038ffa010ffd90a4d4e3038ff90c01a1e08ca2edac80020116dfc0a390f9f480020801eec1eb9fe0c30392da030192acae9ac7039dc60404f6b207820103c8ecfcc41f920103c8ed80a6209d0102d6c4e998c9f4813ab2012cb2d4030601a1e08ca2f798820781054c8ef7c4ccbc0faa014c8ef7c59e840fa90116dfc0a391d2c08806fb032cb29801060589c794ecfa34b70103c4eab25ac90201f60a1101f20b030ba636023014090ba63007300c190589c3dabdd40ee9010589c3dac9c40ed30101a1e08ca2f7988206e7010ba6170f16dfc0a391d2c08806da0709c1eef889dae80eba081802cb010589c79e88c01ed6010589c79fa5f81fdc0104f68c110203f8a6ecb3eef88103aaad042ca6b60e0a46e2addbd0dc888103aab70246e2addbd0dc888103aab30909c1f2c0
              else
                0xf102b10f01eeeec7c0c98102e70201eeeec7c0cb8502bb011de2f7ecc4c4cd02bd0101eeeec7c0cb9102b6011de2f7ecc4c5c502f90203f8efb5d8aff1a102f80703f8efb5d8afeea302b00104f686040246ebb88bb184b89902ae1246ebb88bb19580e902a90750d004010ba049070ba239014ee6450e01f00e11300a1e4ee6141704f6a0010304f6a001074f800c0104f686040a0ba0380204f6f8360f04f6ee0a1e0ba8740a2caac009012caac0030103bb96a011012ca68c340204f6b4780a04f68411012ca68e11012ca68c2d0103bafcb6300203c8f2f9c6040203c8f2f9c6030603bb96a015132ca68c190103bafcb61d02268a88800701268a88800401268a88800a0103c8f2f9c00d0a24887107268a8880020103c8f2f9c0060201ebdc9f800196020ba02903019201940203c8f2f9c0010203c8f2f9c0010203bafcb20106268a888001064ee001bb0204f6f82b1124883d0623d827050682260d01eeeec794a19101900104f68601e9022caac02617300c1003bb96a0080103bb96a00401268a88800d12268a88800a0b03c8f2f9c0050103c8f2f9c0030103c8f2f9c0040103c8f2f9c0040603c8f2f9c0030103c8f2f9c0031003c8f2f9c6090503c8f2f9c6080b268a8880131e03bb96a059011de2f7e989c9c514011de2f7e989c9c52e220380c3f1ea080f1981c2d9dc28272ca6a0060304f6802d0104f680630104f684790203bff2f8150103bafcf8040103bff2f8190104f680120104f680170203bff2f8520104f680510104f68067022ca6a00a012ca6a00f012ca6a01c012ca6a0140103bafcf8210903bff2f813010581a04e0103bff2f8600503bff2f80e0104f680480103bff2fc5a0d03bff2f82d0104f68043032ca6a004012ca6a0050103bafcf805060581a030042ca6a0070b03bafcf8010303bafcf8010203bafcf8030103bafcf8040103bafcf8020403bafcf801042ca6a0070604f684210203bafcf8010203bafcf8040103bafcf8040103bafcf8050103bafcf8030703bafcf8010204f680070303bafcf8010603bafcf8091225f3028e9d010284f302a0f40304f6b215012ca89004c0031080f502f1f702018fb3c502f49b010b8eddbd0382fd032ca88404f7010b8ed29d02fcea022ca7f013010b8eead90387860103bb87f4069f0179bf82e70392e3040b8ee6a902b802018ee79102f48b010ff9bfbbdbc902f6c40101eec194a7b3bb02f6cd040ba6df9a8302f4db010192aae8c5a702f6e1040b89f5950386f303382e2c0001ab0801fc091f040306387d0e02900406029001020290010302900501029002010c9805080c9802074cbdd0f6889052a6011001aa0501a2ac9bf4a5a6a8529f010dc801a32f4c8ef7c6f9f65d9f084ee0021b0290020503c8e7f0800a020c98040653a001070192d1908fb1
            else
              if index < 54 then
                0xc60b03d4dea4940687041801c1016001c3012cf5960b092d96c801b80850f004052cf9a0010550f003072cf9a0010950f00a0150f005010582980d0525e0e4ead003940905829806072cf9a001042cf9a0040103c08ca0040603c08ca0010e018cac8212020b8eb3c7a6040b04f68603260592f002a8020592b603900603cbd3dc03890627ab9ea00189122de5e002b10601f1fabb8447064ee6262216ca93a2cc2b0b04f6a001070c3e013001aa02300b0101f003c20201f2140112cf8ca803bf010ba603df13302a010ba470112ddc9a02e70403cb87d804dc030ba603cd0b3001830c01f003d50508ac849fa004eb090001d9042dda8c08150ba603c80802bec8f0050104f7b403c30e01f1fabaf802bc0d4efa54040ba6039b014f8003b7030c9801aa02303306000288060002d6101fc5a3802c0b059bf602cd0605a8d87d0553ae01832003e08adeb003f10e50e4018329059bc6019c2304f7b402d40e04f6bc02d5124bfef0032c2ea982028b0104f6bc0295024f8001f30a4f8001fe0103cafbe402880636042516c6d8afd0710302a3e4f6b4d002b11832061d1fc4d4b0640902c8ba284d08801d4903cb87e0060d4f8003044f8002074f80040804f6f8010304f6f801034f80030d4f8006014f800b014f80070104f6f80e0f4f80060804f6f8010204f6f8010c04f6f80a131de2f7ecc4b399170204f6b20c012ca8901e020ffcfccbb7db03ae0201eeeec7c0c8e103a1012ca7f80b0103bb88d4290346ebb88bb4bdfce10c0301eeeec7c199f101f90101eeeec7c0cb9103aa0101eeeec7c0cb9503bc011de2f7ecc4c59503c5101de2f7ecc4c5950390021de2f7ecc9c8a501e9051de2f7ecc4d28f03a70603f8efb5d8b0c98903930203f8efb5d8b0c9b903b0031de2f7ea8e8dc102ee0246ebb887e8a2c1b103fd0804f6b203061de2f7ecc9b29903c3011de2f7ecc4c7b503c20103f8efb5d8b1a5a103cc0304f6b20a0431bc2810268b9aaa01fb012689a3920e0316c601e3026001eb0101eca601f4192ca890020104f68011022ca8900b0a04f680100203bb8898030403bb88980a010ba0070b399801e50103c8ed80a003022689db8001e2032689a7a005012689a7a0020103c8ed80a0040503c8ed80a001042ca68043022ca89008012ca890030103bb88980b012ca680430203f8efb5d8b0c98101fc022ca680430503bafc86430203bb88981b0146ebb88dbf8d85b504850846ebb887e89da9d102c40146ebb887e89dc09102e00446ebb88bb195afd102e50e2689a7a003042689a7a0060803c8ed80a0020403c8ed80a0030103c8ed80a001072689a7a008012689a7a0030103c8ed80a00b0303f8efb5b2a8cf8901e80103f8efb5b2a8cf8901e40146ebb887e8a7d5c901e70746ebb887ebe2e0e702b20146ebb887e8a7fa
              else
                0x31040589c3f48ac401c9120589c4bbd88106070e030123f4ffa7f69402af031801de01028c01dd0101a1dfe5cacd888101040589c4bbd88f0d010589c4bbd8810c014c8eff89a4812e010e0a0b01fc020801fc02063408056201c5041801be010bd00201028c01bc050bd002074c8eff89a481040501a1dfe5cacd8881010401fc030101a1dfe5cacd8881010301a1dfe5cacd8881010301a1dfe5cacd8881010453a40294033415013ad0160157d2730101a1dfe5cacd8881010305aa88720201a1dfe5cacd88810102059bfe0285030397ae0b0157b401fa0105a8f602830101a1dfe5cacd88810103059e8001a40301fc030401900199010cbc01980218019801028c019701041104180193011801940160019601028c019001028c0191010c8c01930205abba01f00105abee01ef020bd00201019001860301900186010cbc01850a09c1efcab3a081040101a1dfe5cacd8881040701a1dfe5cadce795030101a1dfe5cacd888102010fdf9401040589c4bbd88104074c8eff89a481040a03e690040909c1efcab3a081020401a1dfe5cacd8881010404140209c1efcab3a081040501a1dfe5cacd8881010301a1dfe5cacd8881010405ad883a0301a1dfe5cacd8881010501a1dfe5cacd8881020101a1dfe5cacd888103074c8eff89a481030a4c8eff89a4810b014c8eff89a4810e0109c1efcab3a081171801a1dfe5cacd8881010c05b2fa600303e690081009c1efcab3a0810b010290050b029006070c9803010c98010509c1efcab3a291160109c1efcab3a081150101a1dfe5cacd88811b01029013140c9804010c98010801a1dfe5cacd888101030c980c0209c1efcab3a081020101a1dfe5cacd8881020701a1dfe5cacd888101050c980e0401a1dfe5cacd8881010401a1dfe5cacd8881010301a1dfe5cacd8881010d3012e8027901eeea020bd203010583c00696030494adf005b102058ef8078e020583a205b603300a020582981a0226ba86f605aa030ba633022d85f002f9050ba0030c03ccb2ecf4170303ccb2ecf828022ed9ddeb8c271003d08a9b9806b0012ed9deb88811044ee604020495dc808004f71904f6f8020d12e8a7b004b70201ee9bd604ba020bd2070103e6a406dc0703c1a7fc080303bff3f60d0203bff3f60e0c158ee9c002cb060388aedef0ac098b0101e7f4c29002c50103cca3c7c032010d80310d30370212c59ed004ef0201f20f0101cb9990f404f11b301b0801f6061603de94acb408de0905fb99b4028013322e060e0f01362b0a3816050e08013620020c2106361c0436191328c6ede007b40e0284019c010cd401bf0f0bd61802059dfe038f0105918003e3012ddde006b2020bd6270502a1f2a001c30116b69fa001c40128b0eaa002c80c05a9b203cd012eb79402fa0449f8d4029d012da1e201
          else
            if index < 57 then
              if index < 56 then
                0xbf0104829ee2f8d410d5054ee6060304df83efcdb412900803bafda4070201a1dfe5cacd8881020603c8e894b009020589c3e8e7a60d020589c3e8e7a60c0209c1efcab3a081010401a1dfe5cacd888101042eb2c991900fc50703bafc800c022688d4801b0203c8e7f0861a0203c8e898c003012688d4820f0103c8e7f08618052eb2c8c3d001030589c3ea908002052eb2c8c3d0010403c8e7f0860a060589c3ea9080010a2ca6f90bcf0103c8ed8ee403ff0a2ca68015052688d486391203c8e7f08c133303c8e7f0a0010303c8e7f0a0021409c29dfcfaa7e10e2003cba580b9054c0589c7a89cd403b6042eb2f5c78002aa0303a5b9d6e8d62f0f0c2104361e02361e02040b292689a4f0100502800d120ba607020ba606210589eac4b5bf02920e09c29dfcfce0e502880101a1e4ef8ebfa0e102880201a1e4ef8ebfa0e102881e361e0204120c3617052eb2ca85840cd45004481e03d480a408e53904050c3008821903bafcd807fb130408030e02150589c3e0dec007dc0203c8ecf9e802aa012eb2f3daec02b2032688d7c207f64101e8a0eb9206880115dee4e0d006953c09c4e6d1c4a597026427caec98b00a45248284a8ac3701248284a8ac370103d3ec9d98a0375c2fae5d03061621068c06a6022fae413502caec420e0e0e090e410336028707360282030401bc2804019a143601d90a0401906927caec98bc08141cf0b4f88405ec2334084e03bb80c122123008070584c40496020584c404b5020584c405d6060c9404b201538006de02058fa806dd0403c8e7f0801c022688d4800d062688d480090a1eebbbb6a9a001132688eea102921403c09ae43b022cfbe801af1c09c1efcab3f5815b1e03c0a88c77682cf6e8032305a6ca02d51505b7c402bb230589c3ea93a403a4026801d7012eb2c7e880039f020bd6140203e49c02f50209c1efcab3a081040601a1dfe5cacd8881010301a1dfe5cacd888101020589c3ea9ec4038d0101a1dfe5cacd888102084c8eff89a481030109c1efcab3a081040501a1dfe5cacd8881010301a1dfe5cacd888101044c8eff89a4811a0f0581ac01040581ac01080bd208014c8eff89a481030401a1dfe5cacd8881010409c1efcab3a081020509c1efcab3a081030101a1dfe5cacd8881050909c1efcab3a081020350f0050101a1dfe5cacd8881010501a1dfe5cacd8881010409c1efcab3f0f1070109c1efcab3a081060109c1efcab3f0f10c0109c1efcab3a0810b0101a1dfe5cacd8881110150f0020350f0061050f0050150f00301058298040505829801060e09013601fe0204570501fdb001e9020589c4bbd881090a2688d98a370103c8e88cf4390201a1dfe5cacd8881010301a1dfe5cacd8881010636029f022eb2d1b9c11a0f04050c0589c4bbd88103074c8eff89a481040106
              else
                0x1604f68c0c052ca6b00e0103bafdf00e282ca7bc020703bb82f8041303bb85a0020303bb85a0020a078402f40203bafc86320245f8f2800fcc0145f8f2800fcf0106a6d882800fd3035cb28c1f1308ddac89c4880fb00e03c8e7f0b2010b06efaeae800fc40106efaeae800fc60155fd80d0800fc8035d80f0081204f6800b022688d4a0040304f680040203c8e7f0f8020703c8e7f0f8021236051c0ca001aa79383a7536080236072530440919a7ccd7922c0102c8d4ca80d02c3301a1e7b6ecfb91850bc21536131f3acc0c8c013601df100582d401935a0bd6200c0cbc019f1856d001921156d0018e062da06f0404090f6cb386021201cbf405096ccbb001050cade001026ccbb0015e02902b2c0c980d010c98060153a0121753a004050590a00106029021220c9804050c98111653a002040590a002260c98444553a0030203c8e7f0b0250203c8ed80a0070103c8e7f080060103c8e7f0801c0203c8e7f080140253a0040303c8e7f0b01b020590a0010353a0060503c8e7f08009020590a001040590a003090590a0040b4ee0250b01a1dfde92f4e09901150c9801062ca7a40e0609c1eefae6fc8103092688f8b00f022eb2d5f7a61c022eb2d5f7a61f020581d605024c8ef7e78681020401a1dfde92f4d481010509c1eefae6fc81010709c1eefae6fc81010901a1dfde92f4d481010401a1dfde92f4d48101084c8ef7e786812c0201a1dfde92f4d4a3370309c1eefae6fc8730022eb2d7a080020803c8ea83d003020589c4dfcae03f020589c4eee0a002010589c4eee0a0020503c8ea83d004012eb2d7a080080c0589c4eee0a001030589c4eee0a001042eb2d7a08003010589c4eee0a0050c0589c4eee0a001030589c4eee0a0011801a1e4e7d780cd9302b2020589c48b98b2018b04360a02360a0e029001062eb2cc82b201ae0c2ca6bc01f0022eb2cc829a01c0010589c48b9fa201c0120e0501361e0536202b02900208029002060c9801074c8ef7e78ae101ac0209c1eefae797a101f80101a1dfde92f68ce1028b0509c1eefae78ac501a80909c29dadd4afdd01d60409c1eefae7a4e54d0601a1dfde92f6d4c501f70701a1dfde92f6e985630301a1dfde92f7ba8501b90936060209c1eefae7a4e501840501a1dfde92f6e98501c90a01a1dfde92f5a7a102090589c6e4b8e001050589c6e4b8e004010589c6e4b8e004320be84e0155f057090be8490152904b0155f04f083650070290570750d008022eb2e7e7d8051f0e02350589c6b39cd8011053a0010453a001050290030453a001040290030a0c98020904f6a17c014c92c7f1a0e9040f20b99bdc8007800901a1e4ef8eb9a6ab0a1103c8ecf1d607040f8412104ee604224ee610044ee60d1303bafda40f012688db841f052688eea11c0a4ee60a0227caebc0900c
            else
              if index < 58 then
                0x03bff3f001070581ac020703bff3fe07010e06020581ac03012cf59004012da1e002990603bff3f0010650f004052cf9a0010550f012142cf9a0030401a1dfe1b5d3f087340250f0040309c1ef9db4d481330401a1dfe1b5d3f087330203c08ca0010303c08ca0010405829812142cf9a002052cf9a0050603c08ca001042cf9a0030403c08ca0010503c08ca0030912968b8d861d0209c1ef9db4d481010609c1ef9db4d481010509c1ef9db4d481020601a1dfe1b5d3f081010409c1ef9db4d481020301a1dfe1b5d3f081010501a1dfe1b5d3f081010301a1dfe1b5d3f081010301a1dfe1b5d3f08101064c8efaf5dc81140201a1dfe1b5d3f093040209c1ef9db4d487170301a1dfe1b5d3f095160312968ba5b0040719e281f1d2a0010401ebf0bed680020419e281f1d2a0010601a1f9c3b7c5c2c1030101a1dfe1b5d3f0a1020119e281f1d2a0010c0ba0080204f6860b0209c1ef9db4d481020501a1dfe1b5d3f081010801f01d020ba241014ee64c022eb2cba68103044c8efaf5dc81020301a1dfe1b5d3f081010501f013020589c485c681030b4c8efaf5dc81020301a1dfe1b5d3f08101044c8efaf5dc8105014c8efaf5dc81060109c1ef9db4d481081509c1ef9db4d481010401a1dfe1b5d3f081010409c1ef9db4d48102064ee60f0609c1ef9db4d481040109c1ef9db4d481040101a1dfe1b5d3f081040c04f6a0020504f6a001080589c485c681720253a0090c2dda80020301a1dfe1b5d3f0d337034c8efaf5dc877a0209c1ef9db4d48f330101a1dfe1b5d3f0d334034c8efaf5dc877f0303c685c4010653a010110590a00d0b01a1dfe1b5d3f0d76b0403c685c0010303c685c0010601a1dfe1b5d3f0d7730553a00d0a08800a040590a007010590a003012dda80080c2dda8002060590a0040603c685c001082dda80080903c685c001050c020b0590a0121303c685c001032dda80070103c685c0090a03c685c0010701a1dfe1b5d3f0f9010509c1ef9de2aea10a0109c1ef9db4d4a1090101a1dfe1b5d3f0f90d012dda80070903c685c0010609c1ef9db4d4a1010501a1dfe1b5d3f0f9010303c685c00b0701a1dfe1b5d3f0f9010c2ca6b7264001a1dfe1bda2c099011d04f6f8020603bb96a001090ba102be014ee70bb1042ca8902b0803bb88d4250324050401e8a0e8cc290318d422011204082ca89014112ca980380515dee4d1f00e0d2ca890010204f68006022ca89002062ca89005012ca890020103bb8898040503bb889801170ba20f150ba024012cf9a22b014ee22a0104f68637024f8007060ba00a0204f6f808092caac005012caac0020103bb96a0050703bb96a00104029aa29bd7d216044ee0210204f6f80f0e04f68617042caac0040503bb96a0030103bb96a0010803bb96a0050b389b8ce9c0d409f0
              else
                0x010589c3e4a9c003070589c3e4a9c001100589c3e4a9c609050589c3e4a9c6080b03c8e88aa022012eb2c7e480253503c8e88aa001ca2e2396b00a0e02e88dd6074504b0d1aaadea0d150589c3e4a9c86d352ca6a006011eebbbd3a7cc370204f680360104f68001900104f68401b10203bff2f81a0103bafcf8040103bff2f81f0104f680170104f6801d0203bff2f8780104f680770104f680019d022ca6a00f012ca6a015012ca6a024012ca6a01b0103bafcf82a0e03bff2f817012cf6f063010581a0770103bff2f801920503bff2f811012cf5825c0104f680700103bff2fc018b0f03bff2f84c0104f68070022ca6a003042ca6a002010581a005022ca6a0010203bafcf8010203bafcf801042ca6a006020589c3e4a9c00b0503bafcf802010581a01b0203bafcf8010203bafcf8010303bafcf801042ca6a00b0c03bafcf8020303bafcf8010303bafcf8010503bafcf8030103bafcf8040103bafcf8020403bafcf801052ca6a00e0c0581a0190104f6842f0203bafcf8010203bafcf8050103bafcf8060103bafcf8070103bafcf8050703bafcf8010203bafcf8010303bafcf8030403bafcf8010204f680090303bafcf8010803bafcf80c142eb2cba687180d06a3a7b3d005b00102daba99b005af0120b997c0f805b3012eb2f69cd802040589c7b08ee0010503c8eceff222014c8efaf5dcf919110589c797b3ac06094c8efaf5dcf9020401a1dfe1b5d48aa1010409c1ef9dbfc8c703ab010af4d803aa0160d4e003af0409c1ef9db4d8c1010509c1ef9db4d8c1040101a1dfe1b5d48aa105012eb395ebd8039e0501a1dfe1b5d48aa1030101a1dfe1b5d48aa101072eb2f6f6e002010ba02b032eb2f6f6e017012eb2f6f6e025010589c7b5d3d831012eb2f6f6e003040589c7b5d3d8030730120a0589c7b5d3d801030589c7b5d3d803010589c7b5d3d801080bd00a010ba40d020589c7b5d3d801020589c7b5d3d804010589c7b5d3d804104ee502930109c29dd1c4c2d1540101a1e4eb8aa4f3d101930304f686060201a1e4eb88f3d681510209c29dd1c1abe9470101a1e4eb889ab3e90187022ca6a00107361f1050f0010709c4e6a6dcd08101bb0101a288e08ffe98c501bc130c98010453a0010453a0010353a0010a36045204030a01a1e4eb8ee1ffa104cf0901a1e4eb8edcdce304b0280589d8f0d2a405832804040c3602ad020581d6050216c602b8020589d6a3d2b00f020599d002b40603bffe9801050bd6270409c1ef9db4d481030101a1dfe1b5d3f0810304519002930456d002c2014c8efaf5dc81060b09c1ef9db4d4810203518c028c0303c987e2a002800303dd98028c0650d4020109c1ef9db4d48703022cf590010201a1dfe1b5d3f0a1030101a1dfe1b5d3f0a1010a2eb2cba68105010589c485c6810e08
        else
          if index < 63 then
            if index < 61 then
              if index < 60 then
                0x03010589c3deb0a001082eb2c783a00f012eb2c783a005010589c3deb0a012130589c3deb0a0070d04f68604b9090c240250d404052cf590010701f601bc1732091201f407024f98061001f41317040e040e0b25000f420bc0080a4fd8010404fac0020b4fd8121404fac0010304fac00224019001b70c0401b0020407020e022707c00e140408020e031037b591f65a062eeedc090828988aa60a0503bafc92590c2ca680150903bafc920d5d07fe1007068c2102068c20050c18050e08030c1402040a180ba002b4012688d8c0440704f68602c41a03e690050203bafcc20381104ee204a10d4ee203cb0104f68603d80204f68604b60204f68605e4022ca6a0120104f686080504f6b4020104f686050403bb87d001060ba0510203bafcf84f014efc050903bb94bc01053003b20e03bff28201c30b0005b60a1805b2040205c0020405c0080bcc03e3102688d8c009012688d8c0040103c8e88aa0120104f68422012ca68c450204f684050104f68420012ca68c440804f68419012ca68e1a012ca68c400103bafcb6440d03bafcb80e0303c8e88aa01e160bc603a10103bb87f403a0052ca68c250103bafcb62b022eb2c7e4800a012eb2c7e48006012eb2c7e4800e010589c3e4a9c01205229004c903068c04e202248004e104248804e00b2eb2c7e48006010589c3e4a9c00c030bc402f90302f78acbeb80058d0b0589c3e4a9c005010589c3e4a9c006010589c3e4a9c004010589c3e4a9c005010589c3e4a9c005060589c3e4a9c001060589c3e4a9c0010626969fb2028d010dc6f2028c01769dd20398104ee005b50203bafcf802f70a2ca6a005b1182ca69405a1034ee6018c020ba201961d03bb87d6080204f6b4400203bb87d6070c03bafdb4058b1206410403bafcbc04ff1805cabece04f51704f680040204f68003104ee6023101d002b00302f78790ccf002f90c03bb888c01840304f68604c5012ca6a004d60c64b3ded0010f64b3ded0010802f7ebc49ea401800167eedba47f1a67eedaf4720f01cc01b50107f201c80e04f6b60c012ca8801b2804f68603ab012ca6a004881203c8e88aa009012eb2c7e480190d2dd9d3ffade0350d2eb2c7e48007012eb2c7e48005012eb2c7e48006012eb2c7e48007010589c3e4a9c0070b2eb2c7e48004012eb2c7e48005010589c3e4a9c008090589c3e4a9c003010589c3e4a9c0010967eedba4040204f680180104f682190267eedba40d0167eedba4100167eedba4160267eedba4120167eedba4030167eedba4030567eedba4040567eedba4040b2688d8c037170c1801301b05320501321202301403320e1503c8e88aa00b0103c8e88aa006012eb2c7e480151c2eb2c7e48010110589c3e4a9c005010589c3e4a9c003010589c3e4a9c004010589c3e4a9c004060589c3e4a9c003
              else
                0x03bbbdd802ca0203bbbdd202cd0503bb9bf602c7133606192cace002d40103bba3b602d40f428cdaa4068a0603bbbdd602c24801f7c601c4010fb2c001c41004f18a9003fd0c0ba00e024ee60e094ee6090201ebebe9978c03fc0406c6d6efe5b003f3114ee7faeff004c80f03dae801d60d4ee0080304f6800d2b04f686050804f680060a03dae8018e020191d987b00188061582a801863f52b0e2e1e003d903058c818ff9e00da50458c85a0105b0a85e0f14e7b690340e306f0203bb96a6020904f6f801840b0ba601a90601f001a60d0ba6019c044ee0051630330401f0018b0204f6f84a0c0ba601831504f6f82d0230130b2caace21022caed21f2c0ba643010ba6434e2688dfd6040b2ca6b612094ee605200ba809032eb2cbc0a80c140e05010e061201e8a0e4ec462a2ca6f84e010589c4bbd886020b002d15028ea9bfcc740103a5b9d89ca0080203d3ec9fbd90700138050319a7ccd4c0700a04430f0e031c03bb80c00a012688eea03401043a0502943608029aa2849dfa06272688eea00911041b080414020e070203c8e9a48003072eb2d1b9c001042eb2d1b9c0030b0589c4bbd88002010589c4bbd88002090212072688d69001990301a7ac029009088cf001f30103c8e7fbd0020705caa4e801ea010589c3dea1a001072ca68c350203c8e7fc860c0203bafcb249012688d69001ae1603bafcb038022eb2c795a806ff042688d5f61d022688d5f63e0203bafcb673012688d69001ba03079990c002f5251805cb08228405db2d01f603070c05940100791401f207014fc60598070ba60907019f86058a115d80ec01ff022d8805d70602bbdca203aa0e02bba405c40118cedbf8039c012ca68c048c042ca68c048a0103bafcb0048c0d2688d5f4021403bafcb2070807c2059c0103c8e882e6059b1203bafcb21c1d6003eb0160049601228404a90d2eb2c8f7e00496012eb2c6ff92190e2eb2c8f7e00489012eb2c6ff920b120404262688d690330f03bafcb001ef0805c5e9b204ae0605c5e9b603ee172eb2c783a0010241e686b201ee0203c8e7fc98080103c8e7fc9804012eb2f3a9a2019b072ca6820194012eb2c783a0080903bafc8601e2022688d690020104f68017022688d6900b0a04f6801e0203c8e7fc98090a03c8e7fc9812022eb2c7b8800391012ca69c02112eb2c783a003010589c3deb0a003052eb2c783a006012eb2c783a002010589c3deb0a00602028fb6dc72050589c3deb0a004102688d6902c012688d690160103c8e7fc98431803bafc8601a30a03bafc86019d2003bafc8601850203c8e7fc98342209b0029c0738a202a20c2eb2c783a00f110589c3deb0a004010589c3deb0a002010589c3deb0a003040589c3deb0a001032eb2c783a005062eb2c783a00b0d0589c3deb0a002040589c3deb0a0
            else
              if index < 62 then
                0xa0010c04f6f81f222caac0041003bb96a0050d03c99e84b92aaa1501f6070201f6060c2eb6da8a812ac509360e02360d03360c043609110fbd8029d70603bafe90010603bb8580130c01f4010d03bb80c0010303bb80c0011e0e031304f6862c052ca68c030103bafcb6041a03bafcd61b0b01a1f9bc90d3a1e529f4142ca6a0040103bafcf8050103bff2f803010581a00b0604f680020403bafcf8010b4f920809268dcbf6090d2eb68b9ae8400116c80c08300d022cb2981c050ba6340703a5c2d1cd80038c020ba0030c2eb691acf41603428dbdc046010589eaf0db8c26110589eaf1a88811044ee6041027c792af981f0a04f6f8020e049996d9a202bb0204f6b601d8020ae2b4860d0e018f87ce8b96052a4fd85a02300b0a04face5d1403c0adf401c10326b899c001bf042e89d3c2d2cc03ac0203a5c8ff91a803ab0204f6b2030c2ca89002032689a7a001032ca890040203bb8898050903bb889802080581d6030203c084a42e250698f7b4dde00187032eba94f480061403bcb08e07012693ddf601c3072693ddf616020001ba1c0698f7bf9ea8018b1d02942b032eba95a2b4019d03383503058a96e3d2ec01a10b0bd402030bd403040581d0010c36019812058a96e3de806c0503a5c9d7c7de0b030bd60c060bd60b0e06880864058a96e3dea40102058a96e3dea40118029006080c9805010c98020153a0040753a0011553a002080c980a0b53a0010353a0010353a0040153a0020153a0030753a0020a0b8ecdf402ca031584f0150a108bf802ba01018fb2d002c00901f00b0201c29fbf8402b9020ba609021c849ae005ea0601e8a9b0c402af0801d3e6acec09d202159594a0120205c9d680099e0201ebebe9b0b408ab0d01f00a021cf084ffe609bf010ba6090203bead9204e2062e87ddfde2bc09b508019c02e6010401a50104f18a88088f0201b6e69072010fbdc002cf100fe98002c2010b8edec01f1818d8b00181010c12013012090fbd9002a101018fb7c404f40155f9c5dee408c31630021901b6dd92079f0104c4e4a007b0030fbccc0c01019c89fdd0079d020b84d4bc9c510204bebce99007aa0204f7b403b2044ef2250303bb8be6370303bb8c82520503c086a8530203bb8e88510439b387f4c0079c010698a49ea0d0079c060ba603b20230600912f224010ecf99aea00384022ca8d603b40247d6a69db007f3012cace203b40103bba3d003b4050c0a0201f6250201e383c006dd0b03bba3d003bb0801bdc3c09286020501de98bc01e90f04fac0010304fac0011430261606a2a3f8079a0536eca001a80d03bb87d6040203bb89c00a03049807160627044ee206030ba00c1c02c8c003e60b04f7b402d30a0ba602d60e2cace002d50103bba3b602d5030880a0f58d9406b6022caf8002cc0214f5e002d401
              else
                0x84e1c002e10702b485ea9002db0103cca3de80480123c0470e059989980d880201e7fb9bb60ddf0201f2230115dbee86900de1050ba6041c02c8b480cea00db50f30160801f6060a05c5af980cc1051d89cb96d006f90203ce91899603e50905fb99b40287081cee87d3f00efa0d322d060e0f01338f8bc0b2ec0eef02381c030e10010e150136250303ce9187a803b0050e0801361f020c2006361b0436180403c3f2b8039b0a3898d68fcaec0ec50102dcd1f9fc02b811028401a0010cd401cc0407ffe80cd70150f01b022cfde01b0d53a4039f010bd6270305c4e3b00cc21005a8de0382012f889403ef1003d4d0dfd402f4082cf5960c022cf5960c122cfff59c09ed012d80b9d409ec012cf9a0010550f003072cf9a0010a50f00a0150f005010582980d090be001a50505829806072cf9a001042cf9a0040103c08ca0040603c08ca001092eea94a203e006018cac8215020b8eb3c7a6040804f686070504f686043a05929c01c3020592b601ce0603cbd3dc01c706018eeaeeff9408b3030493f5a008ed2704f686020f01f20a1d029004013699f207da013699f807d1010493f79c07e5020c9807010c98040153a00b042d82b0d807d30835c69ff68207f20305e6bdc7f3d807fa0105e6bdc7f3e607f6042d82b08a0899012d82a5c4089801049596e58008a50f53a00f110590a0020306c5c2d4800bfd01528af6fba00bfd062dda80020a03c685c01f04000a0823fa6d010590a6050211a9f680680d26f0a496020d2dda8c0c140c98019a0603da9fa8611003df9c9a8c7f0103df9c99dc7b05069daf8808b20e1c89daac03191ea4f0051005f9aea38208ce0328aab58001f8021c042918cedca42401028ea9c09425142fa801820553a00e0536019c0a0590a006010590a003012dda8007080442012dda8e57010e560136018d0253a0170153a0090153a01e010590a038010ba6040702f6e9d5eb9407e9043201850907cea68ff0e007ee0607fcd8e08ce007e8070ba211020ba012170590a002060c650253a009010590a0210704251628b2f8a045033654020590a003040590a006082dda8001020987f290c480098a012dda80010603c685c001042dda80030403c685c0030103c685c001052dda800c012dda8005012dda800d0103c685c0111b2dda80040103c685c0100507fcffcd978407e60d03c685c0010203c685c0010c01f103b90206edd02ba201019c8d88f0170418d40b0404f6b609040e9dd1f00f0605d42e0205d030062ca890010204f68006022ca89002062ca89005012ca890020103bb8898040503bb8898010604f18ca82aef030ba60419769eefd255022caac0030404f68650024f8007060ba00d0204f6f80b0804f79c0c04098bb9a9d8822ae7012caac001032caac005012caac0020103bb96a0050703bb96
          else
            if index < 65 then
              if index < 64 then
                0x0d030589c3d9a8d201c80b03c685c0080926eb8c8001024c8ef7bafcc2019e0126eb8c80050126eb8c80020103d0b6b480050703d0b6b48001040589c3d9a4ce01c10226eb8c80070503d0b6bfa4360426eb8c80020103d0b6b480020603d0b6b480030103d0b6b480030103d0b6b480030726eb8c800a0126eb8c80060126eb8c800b0103d0b6b4800f1203d0b6bfa413010ba4120326eb8c80080103d0b6b480101203d0b6b480020103d0b6b480020603c685c02d204ee0150e03c685c00a0b03c685c0060726eb8c80010326eb8c80050126eb8c8003010589eac4b0c0310103d0b6b48004030589c3d9a4c02d0326eb8c80030103d0b6b48003044c8ef7bafaa2450326eb8c80020303d0b6b480010526eb8c80070126eb8c80040126eb8c80060103d0b6b480070b26eb8c80030103d0b6b480060a03c685c006050ba601e10203c685c00e0d0ba601d80326eb8c80040126eb8c80040103d0b6b480050626eb8c80010c26eb8c80090126eb8c800c0126eb8c80100103d0b6b480151626eb8c8002034c8ef7bafaa4110303d0b6b480020103d0b6b48002034c8ef7bafaa4120203d0b6b480020303d0b6b480030103d0b6b480010803d0b6b480020103d0b6b480021226eb8c801a0126eb8c80290103d0b6b480373826eb8c80070826eb8c80040503d0b6b480030103d0b6b480010603d0b6b5d20e0101d20d0103d0b6b480030103d0b6b480010603d0b6b480030403d0b6b480010303d0b6b480040103d0b6b480020103d0b6b480030603d0b6b480020403d0b6b480010203d0b6b480010303d0b6b480060103d0b6b480030103d0b6b480060103d0b6b480060803d0b6b480030103d0b6b48003120582d40c034ee6060b0bd2050103d8f06605019dc666030585be2c0103bff3f60a0203cfa4e260060284fa3d0114e2fab001b8070582981b040ba62402300e02058298170201f605100ba61b040ba6181b4f80014007c81120302b02559001c3010590a8610301f20b010ba601d70b279887d2028d034ef6018a080ba601d9020c98500230120200019904380194050592c23b0653ae4c0205a8d03f032ca890130c50ac5d0427f5c38029112ca89001022ca890020904f6bc01c90314bf9c01c9020581d6030218dbb401c50814b48201de0504f6d401b8092797bb80019f022797bb80019e0204f7b4019d072caf800198044f80018d0801b6e8c201ba0503c685f6100604f7b601850204f6d401911d03cafea80b07279887da630b03dae874290880081e028ae1d04e0403dae836072cfb92621830de906f0130de906f0801f0620201f0610301f05f0b300f0101f2130c30220301f04a09301a14300b3b3c0d820103c1a7f6080406885d012cf5961d0a158fc2800e880426b585b0390101f8330a03e6a404c009018abdb079021c
              else
                0x4c8ef7baebf45f014c8ef7baebf460014c8ef7baebf4620526eb8c820a0103d0b6b486100526eb8c82050203d0b6b4860e0403d0b6b486060d2dda80150103c685c0760e228403991a04fe86052f0380e4f48a050f128ed595d001e91103c685c0080903c685c01f020589c3d9a1f4010e2eb2c6b0b203102eb2c6b0b2120103c685c0020303c685c0030426eb8c80040126eb8c80020103d0b6b480030503d0b6b480010426eb8c80020103e601d7026002870103d0b6b480030103d0b6b480010526eb8c80080126eb8c80050126eb8c80070126eb8c80080103d0b6b480090d26eb8c80040126eb8c80050103d0b6b4800a0b03d0b6b480030103d0b6b480010a0589c3d9a29008010589c485c890450103bafc804c012ca68061012ca682660103bafc806b014c8efaf5e8986d0103bafc846d024c8efaf5e898390103bafc8038014c8efaf5e8983c0103bafc803b0103bafc8051014c8efaf5e8985d014c8efaf5e898560103bafc80550103bafc805a030589c3d9a290020103bff28003024c8ef7baec9801030589c3d9a290020303d3f1b08015034c8ef7baec9801030589c3d9a290050403bafc8013020589c3d9a290080703bafc800f034c8ef7baec9801024c8ef7baec9801034c8ef7baec9802034c8ef7baec9804060589c3d9a290030203bff28014020589c3d9a29007054c8efaf5e8982d0103bafc842d024c8ef7baec9801024c8ef7baec9801034c8ef7baec9801024c8ef7baec9801024c8ef7baec98010203bafc8007014c8efaf5e89813014c8efaf5e8980c0103bafc800b0103bafc8010050589c3d9a2900d010589c3d9a29006014c8ef7baec980e0403bafc80120603bafc840d054c8ef7baec98090e2688d48601ce023079020590a009012dda8015017e8c16060c270550d4020801f673022dda80181d03c685f20a0103c685c0090126eb8c80110132071103c685c0020303c685c0020603d0b6b480010401f40a0126eb8c80040126eb8c80020103d0b6b480030503d0b6b480010303d0b6b480040103d0b6b480020103d0b6b480030503d0b6b480011126eb8c80101303d0b6bfc0030103d0b6b48002010bc0010203d0b6b480010b0590a005012dda800c0d0c050d248804060e04020405111c041001f004ee022dda800f012dda80310103c685c001ca013cc001ec0103a2ce01f40204f6800286070c01cc01300285164c8ef7bafaa6070a03c8e7f0a001ae012eb2c6b1a801f2022eb2c6b0f80385280ba604c10c002b0750d225010581aa41090ba604ab100ba60492054ee00182070581a6211404f68269040581a6060f4c9093e2bea40280142dda800c092eb2c6b1a854022eb2c6b0f801e9022dda8002012eb2c6b1ac01ed022eb2c6b0f801ff02305d0203c685c0321d0589c3d9a6be01a81603c685c0
            else
              if index < 66 then
                0xfdb401bb2d04f68601a10504f68601a50704f68601a5022ca6a001a50803bafdb401a0190680018a0123d0018a0403bafdb401921103bafdb401862736040d0c045b2ca6a0020304f68011052ca6a0040103bafcf8050103bff2f8030704f680040603bafcf8010d0581ac03040ab1c9e407b8030ab3fe8007c61526b585a602120e08013612022cf5900207360d0203bff3f0020826b585a0010403cca3bae001070bd228012eb2c6bfb401e5034c8ef7c1cdf801e1252cf590560603c1dea606c53160069d01228406b70703bff3f6373003cfac9005ff0c26b585c0020603cca3bbd8010650f021012eb2c6b0b8041f2688d4805f020582985d1e0402f0394c8ef9c4c5c005c8072eb686bca428012eb2c6b08427010589c3d9a08c49022cf9a011012cf9a0070103c08ca01f014c8ef7bae0b649024c8ef7bae0b80d014c92c3e8d5f821160589ea8fce8e0e012eb2c6b08411010589c3d9a08e11010589c3d9a08c34014c8ef7bae0b63b0203c08ca0211f0589c3d9a08c1e014c8ef7bae0b6240626b6ae80080126b6ae80040126b6ae80090103ccadf5c0101126b6ae80030103ccadf5c0090a03ccadf5c0010203ccadf5c0010203ccadf5c001024c8ef7bae0b2010650f0020103c8e7f08002a8022eb2c6b08602b002058298019d0703e78a06194c8ef7bae184029d0611a401d6074c8ef7bae1b402955e02e2b1c003c0132cf9a03f0304f686043d30390203c08ca0080103c08ca0040103c08ca00a0126b6ae800b0130360201fc170130340632110203c08ca00c0126b6ae80111326b6ae80070126b6ae80030126b6ae80070103ccadf5c0080903ccadf5c0030403ccadf5c0010503ccadf5c0030103ccadf5c001052cf9a006070c020a03c08ca0320a02e8b7ea020d040e1c304a0226b6ae800a0126b6ae80060126b6ae800d0126b6ae800e0103ccadf5c00e01301e013047020bd01c01304505302d0234400326b6ae800a0126b6ae800e0103ccadf5c0140730240203ccadf5f007020bd0070c26b6ae80040126b6ae80050103ccadf5c0050603ccadf5c001034c8ef7bae1a80e0203ccadf5c0020303ccadf5c0040503ccadf5c0010203ccadf5c0010603ccadf5c0050103ccadf5c0030103ccadf5c0040103ccadf5c0040503ccadf5c0010203ccadf5c0010a01f4090a2cb1d6020801f41a1b3823070e244d4fd83b3c04fac0071d2cc0a00411268de4a462012688d484610103c8e7f08c02ae020590a002930b03d0b6b48602302428014c8ef7baeca4029704061b0f0227012eb2c6b0b201e7010589c3d9a290028c0e01b6e6cc02d60302e882b00c160589c3d9a1fc01074c8ef7baebd001092eb2c6b0b601f41202e8b7ea0b1b0589d1f8eba47a1c02e882b0110d4c8ef7baecd401bf164c8ef7baecd401ae0809f20d11
              else
                if index < 67 then
                  0xd4bac002d10b18d2f7b403d30101f002a2021ac6b8a9c003e9080ba6029e020ba6029d040ba823040c47010c5f013001a802301e0301f002970201f21c0401f244030ba602930b26eb8d98210103d0b6bb8425080e9de0ee0b0430230101f22e0c0ba601f71330650401f001ed100ba601e3083051042caac2733c04f6f83d023018102caace2c022caed22a300ba67b030ba67b030ba6791c1cf3bdf3b001b309038191f6eca0028876544f0c0c45010601820b56c7bac0100367c3909cb80c12079e83b4580f0e0420363e040582d405070bd2030d03c8e7f082051336041903c8e7f08604090290040503bafc8211052688d48005100c9805072dda8001164ee606024ee6050b029401ea0f03bafcc002c00105858802bb0303c8e8cca802bb0103c6878002b60657e802c00205b7f002c11616ea1d0126b785e06b0857e002ec0401e38e9802b00111d8d7c002b20c19a9f604b60457e6058a072ed5e002ee0103e1dda002f10426b5e8a0330203cca9c190320203cca9c190310203cca9c190300215c0c7c002970101ebe08280029707028402a24c03cee8e2610203c8ea9fa8641457e002df1005d05e192da1e002bf0a03c8e7f0c228132688d4920b012cf6b2050103cca8a584190503c8e7f0c2140f03c0a7b8010303c0a7b802244ee6020e36070236063e03c7a38202b90b04b6d801cb0123a1a801d7162ea8e602991201b1d0b40186010deefb9401873c608f8fb7c001c1302688d48609062688d4860914129d99c4f8360a01f2340b0ba602d1044f8002d00304f6d402cf0e30018a0a0c9801b91603c8e7f08602050ba602da570c98500230130d0592c23a0553ae48024eec170604f6b6120205a8d0351103d5c1c8230b4f8001f80b04f7b401f20306fb860f020581d6030202c8c00b0904f7b401ea0c0ba601e9040382fcc4ec080d4bfef0080104f7b401dc0404f7b401d90f2dda8c1e0203c685f61d0503c685f61a022dda8e040103c685f6180803c685f6130303c685f6121b03c8e7f080081903c8e7f086021d2688d480020a03c8e7f082050f0380c3bcb00c1308800b494f8001052688d480040103c8e7f080070403c8e7f080040f4f80020103c8ece6f80f024f80010504f6f801044f80030104f6f804131eef9802014ee6050415c087e0010204f6a001201593e7c058041593e1f24c0101e8a1a2e254110380c3dad603e61e2ca6f202ed0103e001c60607be9003fb014ee0020804f6b003aa0304f680021d1ea2a802012ca68605041594b0c0010203bafca0010f03bafc86091c03bafc86030d2ca68002161cf0c5acd6020f04f680050d2ca682050103bafc860c0503bafc86080d0ba0320703bafdb401f80703bafdb401f7042ca69201a70f04f68601ee090ba019020001cf1e03bafcb6080403bafcb6052903ba
                else
                  0x0331cc013602c90201fd960b8a0201be8f940b870203b1de04f0010bd2070103d8c802f307019dc602c40303bff3f60c0203bff3f60d0203cfa4e202bd0703cda88ea402b802158fa2a0059f0701e7f89cfc05990103cca3c7c037010d80360d303c0716ec0294110bc002830d301b0801f6061603ce81dee602970c2dadfa02870d32260626d2d8c401fc0136230a2dadfa01ec0103c380a801f4010c1f0426d2d8c401ed01361b0436180403c3cf8401dc0f03ceae85c001d60d1e94080908a7f5a6090d08aafc9ae8480116c81e0801f0060a0ba0030a0cade00b054ee62a0408abb2abb41d0308abb2abb828026b979d8b8c27176b979dd8880b044ee604152ca6f8020c0fdde608d0021fe08402a80d0e091a14eaa608a7114fd814011e95978ee004b51404fac002082cc0a0020c01fba807cd021a829207f301059bc003c2030fe98008df01018cf28008990202cbfe089e0114eaa008db01279887d203f60103bb8ac401c90a04f6b001fd060ba602d1020c98018d02300c0202ca8807ab01059db003ab0102d3b803a90753ae0199022ca890330804f6b633022d82f001e40203c685d204a80326ebddd004a30a04f6b62f0527a1f3e8038f0403d0b6b5b404fd0603d5c38c620503bb9fd802bf04279889ec03990b68e001b20103d0bbbca403f61f2ca89002042ca890040203bb8898040803bb889801060ba602a8022fde02af010581d6050211acb6d002aa0203d3f6b8a433080ba602a20204f7b402a9062caf8002a6122ea98002b2020ba602b50403bbbdd002b3032797bb8002b2023caccd9002b40204f7b402b10b2caf8002ab044f8002ac0404f7b402af024f8002b10702c8c402f60114b48202fa1003d0b6b5b403c3332caf800282040ea285e0058b0814c8c605bd0101bab5c005e00c0c040c248809060e05010e06190880141603f2ee9ffa920499160e0a1c138ba0d19004e80212c2cad1a804b60101f080d2dee004b611028abfc0018b011eef9c050c26eba2d001be0103d49dfdb0351726eb97e00198091c8cc4f00314028ae1d00189041dd1b450112fc0d002cf012fc0d002d00103
  else 0

noncomputable def retainedMask : Nat := 0x1000120000000000000010040220000000000000000880e0002008000102010080000010ac60040204a0010000008000b8bc8080000000000002000000000000202001000004142001040040025001400000000000001c0400000000000020001501000000020010000080000103804800000061531181500000010000000000710a480200109220c20100000402000000000048080400000020c000000000041804201a808200000040260008010000c0010133800c008023600004200040041120200804008100900000030000000000000000000008000000000000000f0010000000000000000001000000000003180288004001988120180900c000100000080000002200000000000000000000000020100002080280000020010004040010000000000205000000000000102000003000000a25884000200100000080006ca00014a0020000001000808002000080010808010c000101180050838000450000000000000000000000080102030008a00000400001001000004000100080c000004000000080004000c00000000000000000000000010000000000000000441804200100008000100814980084008038320004000000800004821540000000000100000000000000000000020000000204200800000080000c00000000000000000200100c0009246000022192022055408000800000000000000000000000000000000000808001000000000080914003c82545260120400284000100080242c0087a816821590f5002148900000380000000080800000000008200000000000080800000200000008000000000000000000242004048100000000080000000000000040000000008020060c52020040002028001480100040000850088800800888e52300b50141300010005108100d44256152a061df5b3e00008205008002000c024860e6390002000105000202080082404040000002000000204000000000000000000000018000000520000010009000020100001a20008050a9101181c0092100030518000000040004848161a192805a0452100020d6000044209061341c0010000002000340840426030287094158600800240800100000840880400310000210000000000000100000001020000404000008001202446400800000006002000601020000800000800200000274464100004032000128000001508000003b2000004000001000000000850000208000200808000040000000205120209380000000005000000400028040840008840a0640188401a8000004000000000000000000022100004000008282000100030910040000130998000020000000000001000a4020000200400000000009084150a4001400201000004a9000220020110248229a05921008400250000000a08850b4004044001004004874800000000038400020000000030000000d80010000410240000000400000500000000400080e12010181600810182044480242a044808220180410000000000044000000020050482010a8214000008018040200180100004000006114000b4008002210020001000020601000421000148000002162600808180a43820000000200a000000402800000000000000800c0002000000004400000000404026001c00292000000248880010404000002010000124004000000000000100008000000000000000000000000000082000144200036000001410000000020100404200de2c00000000000320001000000c44004010800000000002040200022300000000024800410001800b080288e042000082001400000001400003040001c004001801004000002004800000059d000002907018000004408000080000000010080010400100000010080002000802400000000002c040040020000000000020000000000c00800000000000080000000d01200840040104002184a1000000002000010001008180008080000400063b0400446002db0808000050010a01014200602000a30000600010000731010008000005024200000048800020000000090000000000010024000002010000001800000000420010000000000801022e100000000010000000400c820420000000000000000208a010000aa400008090420010200fa080810000800000000000000004800040000000010000030082200200800280000000240008400000000220600000800080808001005000a076028980100c54fa002430024503b20220020000043c7080000088000000004400080808000000802400800000000080000800120000000000000302080000c18101e912a804a90004a40e85c0282ea14a12c0c00000124000002928080a6040440028d050c60000a600004001000c89142c800000000000022200040000000000000028080000004080808218008100129a004212007100a0000084082400002202a2a100820842a4900202393422901d2002500812a0a400514804390220000840010400081024e800010b20909000292020801500948800251080240000000000100000020000000840000002040000542204285a00002000100004022a4404007098410000000001030000001008000481000000000090080020002508000040000000000000000000000000000000000000000000000020100000000000000803000000000000000000003000400000002000000000000000000000000000000000000040000020004040000210a20000000000001801000800000000000020208100a000000000840001022000000000000000000000000022025015143410008400044010801a902119000100981084a2514800020000142000000000040000010200101080008000000000200105018000860000001000100001a6200010084a48240081880118a820100100000004001000280000000000300200801150901518002d11034800000888600001004910008820000008000010000000000000000000000000001000e80000005001800000000000000000000002008100000000000000000000208000000000040000400000000468004800800000002000000000000000000000000020000000000000000000000000020000000000000080400000000000e0000000000000008000000000000000080200020000000008000020000000000000000000000000000000042080000800000800140000100000004000102848000015008000000000000020000800800000008000000200000000000802800000000000000000100049140a9000422085482413500408103a00080212000040415016400429880049010c5105028690042022e00000c08860ad0206812016c14523002488028fc80200084c98000004a8c3b6122500008000204008000040a0460040000100809000000000200010040220000000000002010081109c000000000004000020008028108002210281900c4202a00004000000140000200b00000004040000c00c80000030c080261000800240200100000086080004100210001408000100000000004c000014008004002000020001000000500000c00000002004000c0003101000008444000400000080110000c00012006012010918000b210250008080000108c02000100020000800000402008008805042d0088400000044088c422100420000100000020401004100080010288008901244581011024089a84200860690120a11846aa0802780482000210004430641204000878f000008800002008000020000044000000000284100030c103a416002123a28a1f25258c040000010020000000000008001000000800004a1508000000000000000040000c0804c00000010020210218800200000000000000a010014008088840000000808000004680280c5010000000000000001000000000000040000000000080000000001000000080000000000800000030000000000000002080004802900000000008020100000000001800008002000080002000808000008401000000240000010041000000040018000000000000000100000000000400201000000000000000010000400000010002000000000008003000008040000001102023140001080000000000001000011001000000000000000000010002201080e0100c00000000001002c0000280000000000000000000000000000000000000000000000a800000042000000000000000000000000000028000210040000110000000228000900000000008000000020010000000200060002028000000000000608000000000000000000000000000000000000000000100100000200000004041080000003cf23002000404020004000200040060000400000000000000000100000008000000000000000020000000008000000000000000000000200240000000800608000000000000000000000800000000000000000000000000001080000000000000002000000000000081000080020000000000000000000000004000000000000000000000400000094180000000008108800000818000000000004800040000000000000000080000008000000000280000000002000000000000000000000000000001202200000002488400000000000040000000000000000000003a0000000000000000000000400000024100001000800000000000000000000008000000000010000400008000080100880080000000004300180000002000000000000441000000080800200000002000000080208000000000001800009401200000100000000000012000001000000804000014000000300040201000000820004000c000c0003800320000100020000001000041002400000000000000000000020000000000080000212000000000000040000a0740200000040000000000000000020004000000000002420002804202000200000000010000220802000000000000000000000000000000080000000000400000000000000000000000000000000000000000000001008080000000002000000000000000000000002c0000000000000000000000000000000000000000180000000000000000002000000000000020010000108000000800001000000000e4000000040000000000000000448022004000020000010040821002000000000000022041240800006000880020243000c000000000000000001000020a0000010010001000020000800000000030200000000000000000006000088004001000020400000060000000000001000000000220400900048014086000028000020000000302202000610000000024010500000020418000040205000001002000020000000001040c026800000e8020020024400000004400020010101240200f900001848400000000010094204000080000004024010110840000000000000000002000030000001000000001000054c00000021310040448000000684000000000008005000000024114281800900000980000c000201807000080000000002022000001010000000001000000021080854021040480000010240440220041000222800000100a8002051090451489a1bb401048840000009201104c13050164c903102244080090400000208210000000202002000000000000000000000000080000001021031e04000201040010060000400c004000000000000000000004000000000000043000000000000000010000000000000000000000200000000014000000000000000000000000000008000000000800a8011800000400408001000000008000000000020000000000000018040000008000000000000000000000000100000000000000002000100080e2404004948c00021a00004000220040140000848100000400150001000000a02018000000100981000100000204443100000080100011200000000010003000000030020000800a80000000520002010000008000000020000200000000000121004000000000000000000000000800100000003ce00101004200000101160200808024000000000000003200460200000010000430080200800005c00008800087802186801010032100000000000100000800000000000000000010000000000000000000000000000400000004600400100008d0000000800008000008000000000000000000002000c00200000300000200010a0100000100000000000080000000040000000000000800000000000000000000000000010002000000240000000000000600040000000400001000044104000200002000000000000100000000000000400000100000820c00000000000008080000400000000000000000000001000000008080800114020000890840600002000090000010002020040002000000800000080000000080000000241000200000420000002002040002180000000000000040000000000a000000000000000100000000000000000000000000000224000c4001010e0980e000000900000003004000849000000014852400410000200820810000000204400000000000000010000a2a9000200300040202402210200848942421a8748c0001000000000002000000c0001000000300000000080000000000000000000000010000000000440180000480020000400f080408174a8000100000000000000000000000000004c80018d0000200000080000000445300000000412180c402000000200004000880000100000200000000000480200000200000040040000008800000020008000000020000000000000000000000000000000000000840000000000000000000010000020008000000000000000080000000000000010010081000340000640008008012620824080100a0000800204020004000008000a040004000540408000000000000000000000000000000040000000000000000000000000000000000006100000823400000022e280080000001a000000080800000000200000100004060a500008210820a8000001d110008c422541400040080451e020010000000a8000004a020280000100000000200200000008430010020040040040000000800000000000a802222081000008080000000000800000000000000001883000008020080000000000402048091034800000000000080002000000000000020000000000000000000000000000000000004040008000000000000000000000001400000000000000000000000000848100000000800040000000084002000800a00010000200020080001000000000000000000001020000804000000000000000800800a00102a0000200000002000000000001008000001000040600008000800000000130884000000000000000000000020000000000000000000000000000000000200040080008002000000808040808000000000031000000000000c220220004b0800000600008001ae00000004001220000112000440064004040d0000020000c000000002000000002a4486c0008002000010000000002004000000000010000000008c300c00000000000000000000000000082200842008000000000000000230100002050000c2a001288200800000000004001020a0008102000020302440200c00d0100005000000000000000000000000000000000000000000000004000000000000000000200000000011000000a010000000000000000000000010000040200800000000000100400c0001060002800000200000000000000000001000004000000000000000000000000000000408084104a1010000800000000040180010208001a000000000000820001200000080c0824000101007006000000400c0082080000040904a08008008002c800012000800208e0122004008000100200000000000000002010800001100000902000002040020000a4c040250000000000000800008000001120808800000000048000000000200000200200000000400000000000040000000000010000000000024020004084184060000002000000008000c082000000000a062000000414000604320000000000000000000000000020000001200204080a6080081009005c01ca40000000000010000000080030008001204410002c0010442000a2041885170126080213480101004002214040100050100008400100000000000000000000000020000000900001000000000000000000000010000020000000008610204400482481090c000000018000000007004221503000000122d490458000c208040b00200000010824000000004801001000000000000000a0000800000000000000000100000002003382000120020208002100064440000800100000008208800000010003003080880120854400004008c00020500000005000000200180100280000000002c825340001425222810026301a508040000000000000000000000026000210008808000000000000000000000000000440120110510128248220000000000000000000a0c0054054000000004000100110000004020080001000800020000040000000000000000020000001080008000000000000000000000100000000000000000002000000400003900008010000000000400020084500e400841000000000e2c0060201000002c414820000000000000008000000000140144084800258000008000000008404000100000000410000004000020000080a87000000228684040a09000240140028000008a614a004a000000000004800000400000100000000000021000000000000040000100500001020610c0800000000000000000000000000000000000008000000000000000000000000000c000000000600000000100040200000018040000000220828009000000100000080a41200000000000000008080824880108000100000012000000448000000100000020000000000000000000002000000000000000000000800000000020000080000000000000000000008008004029000080000160800024200010200208000680000000004000000100300520400020300000100004090c418d00080004044100690000000010000800a04000000333000000401008040e0000080000000000000040000000000000280020410180010400080409208849230161088e01219200002061a1500528d2000008000200000080000080480108000008410000000000000000000200800000000000000000000004100010000000804580000001000008000050040021940000000200a0b0a514318000000000000008000000000000000000200800200000000000040200820800000000000000800220000000000000000000000000008044024000000008000000000000209000848000010000000000000000000000000000000000180000000400000012800000300020000404000011500154000020002c00000100000200400020000020000000000000000000000101c0000000030000000814000000022000000000002000000000000000000000000000000000000000808100000980000000000000100000000402802010200008000000000000080208400000000000020000008000000004080000000000000006800000080000000000000008100022000080000000001000500001020000000602000000000000000004000000000000000000000000000000a00000000000220a40000100000000100808411001210040000020000000480400018000448c2080080100402000010100000030500008084008000000001cc020000000800004004401410012400218000a921428001080a100000040454040000000080000000001280000a000cb008020041ab100001008004810022930c2800000001e280001400000000000800000000000604008011106a152201240029864011c00200404400000000100100400014000000000000000000000000000800000004010000400000040220085403c88000010020b204480000000000000200000000000000002000100400020000100080004001109820a2140000000000000004870d0002c248000080020000000000000000800000000000000000020306000000000000020002020080040000000000000000201c402100104004021080000004000020800a08000104d00800a00428040808804012082000452600002000000000800e0848436402010c00008202229000e5a09050c0c4462511000008182400000000000004000000000000000000820000411802001000203000004800000800000200000040000000400090100000014150400000012484000000000000000000010a00160400012440602004808000203000000002020000010002100630000400000000400800000001400004020404a8000000000000000001088004180708000000000000000000000000c008008001108110410048000900000008400800201800000000020000000000000000000000000420202000010000020000100020000000091000000900000002005202080000001402000900000020000121340002484000c00101281a0004000000000084000011800000028211000800000000000000000000000000000010040040002092000280008014000081001000004480012a62002080100000000214000000100000000008000004100200802800048222825000002a31220060260c50300280d8821c01a010000000a4c10301015080000008000804400002482248000000820018200000002800002a189400000100008c0c000008000000200002000020880000000000002001b0904000220000010000000000000000100241010000c000004000000004228e040800000005068808e0820000200200201004000002090000800000000040014000000008000000400080002000010010480000c0000000000000000000000c0800000120000000000000000000000000000a0814202002200008400080420001000008004000000040022000060a00088204c000084200000000000000c08061a80005848400110104002020214188100940100010200000010410e440000006000003000018100800000000000000000809001400000000000010000000000008000000000000080a0000008001044062000008400080020000000002000220080000100000020000040008000882440880020000030100302080000002805680a02001800008204020108200000000060a810801000000804549808981190000412000230000002040030200000000000000000014204000c00000080204220001020000000104084280018045002000002000000000000200000000229000a800000000000022018000003a2020082b8008020648241421c415400802100a00000004630080a08094a400001000100100020000400100008201000a082100050000800212004000e000000008080a8100240442408200800000000000000002000a01081800020000011000014000000000042000008080000000000000000000000000000000500002000000000000004000000000800804010004000000000000040000000000008000000070c0428404000000000400000000000000008000000020000000080000000000000014022000000000002580001000200840000080402b001000000600000025200042000000500102201100102149000f00000000000001100000000000000000004000000080000000000044001000400180000004001108906005000100080020000102000000000100000000000000400002006040000000044580000000004000020400008000000000004000000082000000000010000008004a000000000000400001000000000040608010040000000000000000000000000008000008080000000180808008000001000000000000000000000000048001040040108408000000080000000400000064000010c2466010210280808900002041080100018102010000000051210838020c00000000000000001000081000100010404800404000020000020088000800001000000904048000000050001210000c0000470000210000000300000000000004000000c000210040000000000000000081040020004a0052008001004010000188000c0000000080000000080000100000000000000080000040600000000000100004400000000020000000000200000000080000c000000000004001400000000000008000401000600000000000040000000000100400000000000006001000402000000000000043201003010000022000000000000000020a00000a0001a000000000000000000000000020008020080010900000002008000008000800200804409302c0c0048c00000000c00000000000000009004000204008010cc0083100800040001814400020080018000010c4208000000000000000000000000000400000022d140000000000000000000000001810000200000000000008001000e02002001a001004000000400010000080008000000000001105000000000000000100008000000000000000000030000000000000000024800020000000000000003008220000081300010400400000a0000000400000000000000400020800380001280000000008010000000000082000000000000208000000000000004800621000d002000000480100028000000000000000000400000000000000008000008000000000000400049280181000001070840a020000a50202000450000000008000000000002010100000010000000080000000000000800011000000000000008040000008000008480000004000001000000000000000000000000000000000000000000000000000000000000000000601a8000022026a020000000000102040020000040000000000000000060040020400000000000040000000040a000800800000000000000400044000200000001020014040000800000000080200000004000400000308409000008a04006082001101000000041011800000000400102400000840007008080000000000000000000000000002000000000002040000000200000000000000002000000000000000080060000000201000002000000000000000042000000005000020200002180012410000400000000000205a20000000000000001100000000080011000000000000c000080004001100180000020480200040100042000060000000000000000110000140001b400001000000000000000000082000000000000000040c80004c100000000000400040000a05004000000000020022000108001000000000000000000000000200000000000081008000000000040102000000058820000001c0008012010044c0108021051214001000000000801410200000201040004040002001023400010409910000200008a00000000006000000000001800000000400200000010420c8400e20000000000000000000040a4000002801002a0010400008000000000000080090000c120221000000000a00061000004002000000000c000200400010040000800001020008640000401202000000040020000000000100040020000020402000400000108000000200000000908181404800051008000020806a00210040000000202008102000100000000008480000008000003000400000000000019002000002000020000000000010000040040000100000000000000080400080000200020008000000004214200400001000000200000000000000020000000820482081141040000000d84000c00048840000e1100048a020208a08000211200040102004000000000d8d60a0008a405000b002100502020008040811400004000000000000000040480002000000a0000000400000000000024000202c0010cb10000090000000000e0000000804810000000000000000200040100008000005200000202100140e0806312242208001d09131481011000008000004004c3400800000424000000000000000080801000240008a02040862800018001400141000000050014101000000200800000000a00000080020000001090000000020224046808720000080010004002000000490020020000000000800000000000000000004000080002000020000408424060008000000048000480000004046c84002000980044802000000000040500000001000000000000000008410000000000000000000000000000230800041000000200000048400802802004006501200003023000000800c0600a8a000001308080000340010a02940004420000002840088138000000000022101800000000002000010000010108400204048000000000100000000100000110b20000240210000008010000000018200001000100000000000000000000000000600004000000004408006000000408040000020020000000001002a4040041801000011020000358224008004020025c401200d1308600008c008c000000400000000002000400000400408000040200081828018c000000010200000000808010000000000000000000059000082000000000000000001200000020020c00000000820000000008000004a042040000020101124200104008020482243838014a291ea100002340022400024901010008000000000006280101050092240010080008000140fc3de5400004101040000b0600a400040a404001800602489a4ce6008a08012000800082105200140200548118082020a130020040a100401000020000000210000001041000000000000000c02a1a00100000000400008000020406000010000000000881221800811e013414904280800040880000000aa0822500dc8000020242886800447c0124002000400000000000000000000004000010000000000000800000040060000000000000010204000000020040000020020201084080800000000000000c16040004000c08000200000000040016c000002400a50081800601000000000000018004200000801019400800000004800000000200000000001008000000000000000002020800000000000000200880000000018844000000000004000060000048000000000000000000000042c0004000104401000000000000000400000000500000000200000000001000000000000000000080000002000540000000080100000000000000010010302028810000400041800480000008002008a54030200018500000000002000480100000810006000000008000c80000441000000200000000000000009000000002000108020004800000000100000000000000000080002080081000000080000000800000012000000000000000c0000000000000000000200000000000000e0000000008000000100201000000000000000000008000200800000000000000002000000000000000000000000000004000030000000000800000000000000000000000000000000000000000008000000000000000000000400004000080a20020300000000000004c010000440000000804108000000000000000000000480000000000000000000000000000000000000800000000000000000000000000000000000500000000000000000a0040410500000104500120000011000000000000000000000001000001000000c000040000002080000000000000200000000004800000000000100100080400400000022000000220840000000000010000010040800000000030000000060000000000000000000000000000000000000000000000000000000000000000204000000000200100104e0000000000000008000000000e0003890480000000000000a000080000000000000000000000000000000000000000000040000000000000400000000000000000000000002084089b00000000000000000000000000000000000000004000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000300108a01040e10000000000c010400000400000000000000000000000000000000000000000000000000000000000000008020000000000000000000000100000000000000000000080000010200000012dc0004028004102828000000000000000000000010940020000000000000000040021210200001000000008004000000700101e0004400000000000000004000400240400040000000104000000000100008000000010000220000000000000000000000040000000000000000000400000000000200000000000000080100000100000000100000000000200000001002000009020000100000000000100000000400100000008000022280000400000800000440000000000060000000082000000000048402000002000004900aa010000000000000000000800000000000044000020030000840000600040000400000000000000000008000000000000400000000020010000000000000000000001000000020400400000000000010800000880000000000840028042082e00020000000000004000000000000008000000000050000000008000000002000000000010022010046840142300108400045000a005540c8943810000000002010000000400100004400040010004000000000080100001002000000020000440002000084200000000000001000000841040000812406820102012040024010000001201100040000000004000000840041020098101054800000000000080000480000300020000000080100002400100402281000080000080002480d22000000000004000900000040820004019000000000000000000000000000000000200009000040300004000110000020002000080000000508010015004000204190000410008190801aa24c000801408800020000000002000488100c8983000200000000001001040000000010000000000800042000000200009002000400880008004a028000410084119411132000000000000800004000000000000000000000200000000000000000001024000000000200000000000100030008000000008000000500000028200000000000000000000008000210000080002408000002001010b4300000014000002000100100000000300008006000000000000441001008000082400084010850001000080000000000000000000000000000000000400000000c00000000000000000800000000000000010000002224800580002cc000051e00000004400600280142402000000008000000000002020000000080400900040002001c002004c0000004000000100000000000000000001010000000000000000000002000000000000000000000000000000000000000000001001a4000000001020100000208900000400081000000000200000000000000004000002010080002001400480000000010b9d80040210000008000000040008420002000100400004000000000000000020480040c00000000044200000000000000000000001800000000000019002000000080087024910000000002000010008000000000000010000008200000040000000000000000100291050400000020000800102080120004441000011030000040040000000000000200000000000000000000100000000000000000000000000000000000000020020000000004000000120004048a004000a0000010000040080004802000000110000000100000020000801081010900080200050c2c0040010000000000e0000000004c00000000004280a40184000024c00000000820000000100000400002120000000000188c8808318020000010000005040000000000000000000000000000000000000000000000010040004000000000000000100000000000000800014000000080000000200000000000000000004000100002000000000000010000002400040402400000000000080000020000000000000000000000011000100040000000200044400000000000000000000000040008000040080000000000000000000000000000000818405200000000000000000800000102280000000020040001000000499800000400088420000480480120000000000800000000040000000040404002000040030002800081120c0040020010902a2182c060046080000008800020c00001000040202924022808000000000000800200000400200000400210805001000010000010000000002008008000120000040200482012a050814113044040444085010800000000010000000000400000000014000880000050400220400112060000000000004000000000000000060000881000000000000000000000044420001220840010006000a00042c000044000180c0424000c080001802224849091120004800101240808a80280080008000000000000000000000000000000000000000000000000000000000205018000002000000000008000080200101110006800220000000000000000000000000000000001000000000200000001000006000000000000000008000000000200000000018000849000205010020000000000000000002200000000008210008220912100a00000000000000004089411000a11080002001001000000000000000000000000000000000000001a000000000000000000000000000000000000000000202002004004002858210480405014601000000018000800000090028c0040096008288020a00008011000000102310002000004008001908000800000000004450d100000000014000801008000080804041200000080002800000000000000028c412000001800000000000000000000000000000000042000042000800000400300038000002040000004000008001002000000000000000000000000000000000000000000000000000000000000000000000000000000830104000044060c00400001048050000000000600001000000000401800180874c00000e020000000000000000000a0000000000126230000011132006200060002400044201008000400000800000080000000000001080000000000000000000000000080000000000000001000002000000000090000000000000000004200000084000000000020000100000010000000000000000000000000200003000000000000000000000080000000000103000000000081000024000008024422000100402032000000000000000000442a00206440010800000024001800200a060041481000480040008050440008010104280a0000600200200080400004002820000010010002000020040a410012080888048200000000000000000030050400000000000000060100100014000000002080500890000258018840a20ca0220100000400200000400040040000010000200a000000000200000000020000000000000000842004000000000001292840080209100040200090000c480000400101008008400088e1002800020000000040000002000a001180000280522102001000101428828000900480000002911401730258194080000088000001000000000000000000000000000800050000200000000000000000000818804000920146b480694220010044402100280000444a2414401028244900880049184a45100120002000000000100208c04000100001000002000000000802152900800000a000514000000200000000001102000200800008020000200224120001c234084001000180000000004820001001400402810b80021000010486050000958008501000101000400100100004001000800080000800000000020280000000000002004104441088040000020800820100100000202088220000a02000308000400020082110010010e4c02010860008000000000000000000000000000000031003021504491c24160421808001000021142000020082000888220488048d0c2204248008000402a600446483e1204880850400
noncomputable def retain (position : Nat) : Bool := retainedMask.testBit position

noncomputable def longMask : Nat := 0x30800000008000000100000000000000000000000000000000000000000018100000000000000000000200000000120000000000000000000000040000005000000000000000000000000000060000000410001000048000000000600000400000048000000000013400000000000410004001a600e000c28224000b02009180c040002a00242000000a180388000038800008584000002002000a9010202102220c00840430830f01988b0804400829de0111fc802410000006c088001d1993800800006c19e1800004a53e7b7f9c1c080c1a9a84800185740608200002b000004021008e1177c7db41833a4b9640400401010ea1c043c0205b00d040367f808011170030020000000336660800001ac8031e0e41c240b004085000000010c5001a64effffd294e2015e002f34008010156e34c9d967ef880c0041037680f00e9820800780048400c1f7f7e1e3178b91bf07847d84e3c000c60287e3ff0057336b45c432290a60083766f486ef58e12628401004612c014239be007be2fd7f7784ef87efff828f9624f76fed07c3ff5d1b5f67ce9c1201a21e7f031c27838a53b0897b9f9bf7001379fe802b67c1e52c1ff9c75d5400fd67ddfebbf019ee57ffd17672d9d7f9e78af742744c20827f0f91c008c03fdf80b05e624211fb4adbfff7db0003801e2ff23ed4b590f5c0220c0c4192818087c830cf380000bf7f34a0fd801d00b8c1e00107980800d78f1fdfddee37c85d2c1b7da4dd5afdc45ce41b6249030f4e464bfb5789ede9ffa103267fc03f8e7bfbf3c1bcc7fe8d03806b7cc762879b75e130f40381efe2db388000021b24c26548e4795aa0a1cf23fc00283661adef1801beb40860f4340dfe1b4c058800404400002022007809c179fcc7c037c4fafce97bb3c7a8bdcb8e9ddf61936f46ff87f0007ff2cf485a488db81fd0fd07a9d1f03edec8fffe987fffea9e7bb1febd61b384e0ffcfa246fd8166a70fbdfea0633a9c6b61c3c968771d4ee9f9a7038c04d901a4a0000000000000000000000000000000040000000000000000000000000000000000080040000000000000000000000000000080022440000000000000006002000803080008000018080080000b0018000000100000000000000000100000000000000000000080000000000000000000080000000200000000000000000000000000000000800000000000000000000000000000000000000000000000000020008000000000181990001800010000000000000000129400001200000000000000001000020004a1000000000000000000000001000011004400003b3bcbeab0f71bfffd7971c1fd887e9fefe3ef5fdbfff9e01fa1581982600440003d07c34312670108100c0e047f13b30373fcd805930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000004280000001a180240010000c08000002000000084000000000001000000000000000002024a000000080020059600000000000020000010800801831001c3fe000208907c8803180000000000000400100000014500370804000800028d003f000a130c201f000104100000400c010002005a080000550540c0833103000020103204b8000000d0400000000000880400000000020000102000000010000000088600088008000000000000000000800f8378fcf000f8180800f005e1f98701942fb777e7083b9800b977118073fe8288d84993c786f7f10753db0320c0a68f5595b00d63ca114d8010ae77f107e1f803f0e60ff06045e716810713030a7cb9de7c223c7dffcf07d113303a68afc66f1e3c31b008039000006864100210c6a56800523c20fdc79903a429348cbee0e0569e00dcc8803d1c0000700040383d0000c000000002000800361cf87070670000800182cb104a0802004c01c1b8161916c0410003cee036b16ff2fce3a290f81000340fde5dee3f3803a1cdf936c20fbec0057001c0de182c3e5415c010038c40000004c2200000000001d7c271081119821775dfaf016a9fb5f9e15ec0d87219786056dc0741be80efc5a9c48016b350e22420704f3930219ffdf865f82c30cd1642000f22b10358e7c13b9e8ee780c804010caa773ed6000d700d24c3e10a447a1268000001ba00808aa030a8902912f9148ec0fb086ea64132288019c0220ffff7b3a04d167001dcbb8cd653d60000203fff30407c0eed042c42000447821d0201c404011a3cf0f1e7402a7212611000000c823a1a0100028803308000000001240404003475df80300082008348468490001fa0202000190006d004068048001188105001a00de4000507b980c202801bd016c80001d644100fc7a11b640c09809a832000001020000c81f072006168000001c43327bffc96f7f5587b80efc3fcff01c1743f461f77379dcf0195ce8f1cde2ee0991f50d5cd80013e7a63b698009230c005801b0361066e61a1ef3593f0d6203cc66871ffff920371ee25f14000201ca0002002f1403107ffbe81b079dfbc7a8c00031c703dff0e007fc208c077f04c6677433bbac20743422212706120008048a0308001f0c02ce392226122381000da1dc78ff501de54f610f7fbef6630ffffc04303f149e07e9e7307398d25a2000003066010010ec500200f7c003a51b855000300187fd687c448001000060200040020b00058fc20009c000400000003800420409b014783af015bef806700080d57c8021c100a1a001d401d0201d08000000ffe006f7c337ff829fbecdfc8d26000d8020201801100000020000000000e401257fde3802f5c1c1f8c2e5818010000b173e6c7de5479801a9800019df2964009f110080018c40778858c443802a329c87281428ac051c0bb8037d10f8747513802980a00000888501d9dc054178001821901c0c83000026003041e80c088213fc4dffa2280dfc720412426368000101ec58f42800f19c2f0b3d8487a83e710d08bdd1003c178fdc0600f52200601e0904d1f1280c01406c02bff945b47e5327dd00915bec28c9c2b39604820904501c8a72f03e0301c8080400000000000001082201c0000030067328900031804e3f603b15eeea10c0401a31303ec8010e20ba6000380301e91b6222019004002100140000000034410037380ac00400001800817c2190900cc1e84000420200000000001808818000000c4800408008c6660800000009000001430a0d083040224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103ebcbc3003cf819fa4c93bfebf807e31ff063d00a707e47ff9df8cdc60e01fe02f80177850fc50f9a5f88db907f7dec3a981fc17f22d3eeff4fc05bf02faf9ef21ff3e56aa0f00b1f28e9d80be25fcfde07fffc7787c692e4280add3e3d0bfbfb05c03121e6ac97328801007e8e19de22ae3e5a3b2ea1eace5f80000000000007f7d9f3fff8bdecfe5fabe16e1e01fcc185c3f79685e5830141f981e38c11a00fd7f3f1f802047019bef83f7ffdbfc1d1e384001d884093d408000003ebe2680212c180200020803a720380200800004c070200400001004503f80987f22f40000001fffe3ee010000100370060f980004000000000002000021463ec12008bc27c000111a0003ef0b80b7aec7fbf7ffffe87fbefd802efbafc0cbbf34fbb001e3c01e0c03b07ff9f63df3bff807ba0ff5fee1ffffffc7fddef5801ff077e01fe2f65fa77ef021dfc08075f9f703800e1bf8214988ff7733e2077aa43fff1fffbfe3c06ff3f1e01f375cc9f3fff7fa01f7fef1eafe980428ee3cfe0a1006ebc3e9dec312ef0000008201e204e86426800005066ff00f00efc14a802000a000043c00040400020000ea8a08003c478393bfbfbfb38c37351a7f59dcf800b9ee83f21ec383ff8b7de67fec1e03ca40071400e000212202004224820006aa141001e39c06ae35c691e2543084238801c7fd0e5007785d06000000010030dc27200c1410d00864001540001840ad8200283fe1878c85d0400126100804003cb00c040800002061e18507fc01db0f8cb898184440488287d2161a601208000000201100d00234005c000483280fe4581404003dcf22111003701c020818325d825a68a1429d62387ffb71d00279ee52f00b2939aad093e031ae7f80608bc3b04e2fdf2bc60f91aa23c08c63fde41878cd85040f94590448400370018489400074002fbc3cbfcfe67e376d9e401a79e94f95d808542ffeb81fecf0e49a220800204321cd4005fab0be0055101165f52a6be031b66c1000000f3eff8021f800002000000010014000000080000000c800042000100000400000fd80000000000c0051c000000002829e000210000000001009e06000001534000107f801c900006879c00080000826101002bd9b0198200066809f852435e8397b00800af8968823a1c86760cf8e7d35ff00c6829ffe369cec08033fc7e270380000c060383fc1b7c000000501f9ca40038cfea1cc84003405000008060600600800000000042800080801d60004000040035119e158608027480009cc9001800091000200ec3007761ff883f020018e0016b800000f4074030011c000000220000000001b500008000000329dddea0000000000100040c004410040004029d021068c71c19dc0880c82624282194604090ff9079603e37e07fa781c6080a8034438200f73fbce07aa647f1bfbe50afb97f60044030028d3441f820d401030001080f1738185147785640dee5fdfcdfdfffa667cfd7ffbdff0f30964f5b40dee1fdcac0403986256a66cf08000000602000b4c2976f7fcecc40607000820001b0c060020037e4ca000020080127e90fd3ce077c63200021005d4200002200840202000100040000800880000080020100008000401801000e804002051d80150800c084100003040004000000000008090101de003ff7ff57fbe82fe773efefc7bf1ff37b33bd060380de49e7aba00102077c0e0027d2649ffe9b8ec03740f1c6014ab7f8f17f7213402aee2ed00df7089bf0040e001e002d26200840008d0c00000f000cc1039500e0c5160608041034bef8fdeafdaf006b36d8f007ff8ca8f733cc1d01fb04c07ffdfb9fec045ff6dff7f96efe7fff1e3fddf6804dbfffaa4f0848c1c5200508b6603e0f1eeb7dc67826c07fd9a8e7efedd0f8ff4eddf0ff5ff7001710dbc311f851c5195c240002f83f7f7602b8b0a0503a28efff3c7429ee2013c98410595002201ee9ac87f86d237e7e16488410cf0019971c64c3b008780088300400c0e58608ecb70199130704200c5b7c1efcc0d2035ae140020000000c0a014a06300310000b900000197c03f18f89f0737a4132a9c73d040506507a8b00431082080d57a02ca1684f6405880004f00024475b100078f88f32fc830f805101e44860111cbf01f0000101008dc50000c5c042200300024042424385b2481a4087938005dc97f037fc3e0000070173005483c00800000003220014800006c09104006420024b603845001a5604003f4252280300040081fb8108044524410e21c659700e0c003bf61718eb746191783cca368b16600940022001e00c03f176a25d1cc2225caaca660040a803200de3c0068bb48ff0008af6dc0d00b81fc3407ea8e556b432627f88038a1208f1e3edbe4d3b3f7d329fc0d3e39039033c702ee1e403449b6bccc470d700b94dc00ed202c9a7784f382818f085030000c601202cead40700000004900300084c08000001803102284580060000000161004000000834007031194e001c2400085011c10040c000600040060c0221e62f159c0e2247880001347f83f7203890c3e6e83fa4cc01f7f8047e7404000020e834e114039ae4029a3f8e04c161e0402000000001ae300d2005a4b1308cb024ead40000e200000b800090e2592081cee9ffbfbedf803bf668fefa660212838040480f4e04c3322201002a0100081c0004090250664004000000000e000e0407c5b29f1ef02034010000100e1f0dc6aa0040103380218bcfbf097e7ba2000600000020922f2958bcff10004c004004008016770013c343f8c8c0f93203f91ba9d2a7d52f8eb54d0e0dc1000103000000c4140000100000a7b18e37ebf4703015301101f618cd8100034882097000804002419da3709fb04a007ef02c00000ff0000000407c0e5003c00220bb80ed1aa01040a4a620bfcc960010990800a007ec0001400001870660014421e4112902008e080046608000001410328e206000044c8011c148af8a49404102041c0e4360000000208400080208a4430306e1a05d062340080c6001002031743fb8211100040990829df180101028f2681c8380002c1908009a6014963d300f2300400022000061b7df911fc7e15722334953f8be806065e5adc0643d20efdc03fe40e7d0813fdc057e0403dfe1035cbff00011e800000dbca340029a25f34bec3aeb1de10004240040d0782fab38036fce61b0208a8e801baa563808007820bfb700d41ff2c7c1ef1c0e96310800fbf4e183e01c01fffeff300007818620403ff47938019b3fdf6dc145085aae5f9cd99f5edc027ffef963c4fff9fbb38e4059ad780b0144dec4bfe80d53b2fd81838d06e1d61caa0ae0be76c4e1c3ffe18e0afefff4ffdf8026ebdcfe7127fe4b02f5ca8105b5a33c471008e188ee2807dffe99500f88d02c0720fbb9a7cc11cfc7d807b54406051a50000819100030210c3c8800284067032320b4800018616489e8e56006032c06cf060120814000b90027c000a6aa5026040080526443b710000800001805dc861b0d8a70fa14001e4069100987e80002c1854101123e003f7d7fc0140004000980d03000810c0500e5803cb21d617fbff0f9e42ffb5e433bfaffffffbfdd473fc89079beaf64cbf5bc77f4d4a47e1d3802284a283d5382e8231c642810019c828bc14bf07303cf8339900734c03e438706601003dd42101c0030c6840ee60304901101236024e8ac8020102243097de2182817bffa94bac31e6c146db8fa83d4bc0410048044b0f0000c7e7a01435f104f57411de806c04f02490606dc8bc053d381210210300003063100805002e52a81047000e03dfbf84240040c00000f200040c8fa798a1f028c1e465140df030061eada0f17c307014000204006a1839c1e001c0800659ea7c1b00041248011d16a1d800000b038aaf3af093fc0221187ce919f40003b80506803bbef43d7a981091eff6008801b601ba908d485e011aa008120153a76130c9d8408001400e00097df7fd000019f900920d8081f127c180d61e1cccb801800018000150e04530b8c7cdb858d8124b9600f26373f13c0d847c43fc520549bd8a4ff37ab3dbab9c407f26100c5c7d40200fadfbdee00f70faebff803e1c8311160a00d1a30005e9482df421ce0967d1264f382fff3bf70e7ffcbefbfcefa691d68bf6559faff8355dedeca83ec0468df800f91e1fc2ef57381810164171e623d8fcfed000868109c2487e9b4c45d78a425ce200f0020a4a6201120000a489226200011832da3c3060885220e0112000889a68966c000001484eaf0bee20a0025fe9e00017a04081000b15902801747885204c804a597d19401be7bd3d9f9e042408786b9400008a1a0869f001018904e137a0cd7f30500ec96e7fcffe5df8b3ada164fa4c2624c01370683c170002a1c46af02a30e2509d61dc00dbe4e16c99420d0fd225a66280f9fd4f464e284a16418409073d4005c000e9faa1a0c34affa646bd8400811c300475000138836b1801347f00081385108381004244e7a0f4301380e003344200fb5347067c3fc7fe8b5fdde50a000bf3c0004052bc4e007e0202b2efe6b14e54aaef6e9d5602dcfa5c1621e0700f2411d006a814d9fc1f2d890b07b73a9b0104c2a060000860000c10d62220a048101ae744a13fa46e709201208000e478f0024ca51f34002040291dc7dfe5e8b52f626d10245a6bb000000801000037c0001040e800440e20270510e3c07e0281801e00420400002a100008b18117c0d00032000a00000000bde3b98007f9d3f83e3d07f47dce9de05fcc03ac741f80f36d8011800208040000043ed52fbba7cf934024e229a028e139423f25964800000058ae1cdc095eff5983e7fde077808002cf6a6313d8be003c224207ddff10762303341ba2c3fd62847d6ecdac7ffdfab3e21e1fd45d60000cc22eddff1f93d0038201b06c3bbc204019c029fd710da69fe8fdffe83e8fc234805f1f700d4000fcffdefe2602ff77ffd57d001f331ec67c0284000e7f801af801c01d5c48080e19e24ec002e4f00f5cf9601063dc168bf067fe3457ce3c69232b2151a04f6de39f400114d83b0000ff70f46963f980002000592709f200020009878010e55007fc7f7fbfddff0accac681affe228e82061bf3ebaf71f63bec3ec1e1a710b73fb00000003ffdec04040000001d0fa59c0ffe7c1a000878001f1e4031415106e021069304200007fffe0fff9fda61feffedc00f7b0006c00964c3f07fa49df30080000004e0e01c010000202008012b040c430030000003003f43e3c76d9ca477084000800328500000000208002000224000d80828640180024000000ebbfcebf97404a99d500f83300000001004200212102032020b0ee05e3f810200000020001e30000900004009041a0101011405a04141840000016000040080338800401400702a94c040008007c3fc7a01b00000cc1d81720400d0fb0140203e1f0350a0e060002000213408080024c7e01000000000010000782400e200088102008c00319401c2381802080076313907f0e180022003e8209a640680442005f2f9e8ba611f6ddb89fe9da0e8c1977a75039c9d010060200200022de57cfc76a102080100000000bce7355c6e7a43a6b009a0803b7f1cde38d1f61b4c001020403e1239bcecfa07cf3c8f5a0219b9472bc0a6ac8495f7e000020208110210100003e1c4c6e00e397286d8182f66f0010b44f2820008039800a33e06bc90000000001000800020038f2908be23108a0810261400039c40b0800840083803f07c7002040201c0800000a0823c00c10280400180c915703e37054b8d9a0a3f7e8404460044894ca73c8400004406bddc911fe067453808000401090030b1228004402f2a10e880000b000083402044c0228000000402001f0600046200ae0010200000000013a6000c0c800801d7d7a71ff3801c4023443020680840000888240a31876204082002108100008000574c000003930540c0008000000011ca01004000000038ae000a0038000002000000001808c055982282018007a702198c180011468000100008010000000000001004404019100260140400228420006875e332c0e4646002006c8090000000003c9ff833a4048b88affef5000e7e03c033c26e4b1cbf19909972e41fbfe7c1ff60292018881f20403c10b65f467dee402003d00840a0384e3cbf00ef71d12d117ee976040208c50400544e8100170d0026367efad3ff4fc3f9ef77181fbefdf8700f030ac87ff8010ff6c46c1ee0ae43fa51b9dd37affc3be322bc08ec0703fc15cac247c7c7305d2201d7efe93014b3e6200ee1e013f817db1cc5dfe527d5c1e7be014bfd9ade8ffb380ee81befdfe65f74feeef3fc93eef61e7ff74c77ff9ffbcf7df3ff3fc35bff7821d5c7938ff3813fd0f601c32e1fca7c8ffcb1bbc07abde3d01cde83decff51fba71edc5e2aeb0f0de3090b82ce07be0f18198604ec1ffef87f8fb687e143f9907f1ef95fe20882043fcf4bf30e40cc1c0821301bef46f82b7fe9d7bdfffbf99d37fe597a7f9ff86e078c39f0c1bf3ac63fcac1cc120c1a5ff07129d1727b778eef84f317bad6c282eef80505a002484800f190e39786e4104041003c3f70bb5089f06391072d0020800c64081a62710007c02018008afe25c448e2004b81800000001aa1822328c38001842120000003e07df9f7fffc98fd7ffeff8befffe00087853dfffffffe7675dfe077fdb86e3eb53fff9db2d5dfff4187303e64e17b47464f00f5480000003031a27c720f16001fc80021b8f00001c51f81a8c0b8899ffc305c553d79f7ec67e001bc7fd7fe7fef1f15b3603110c7130c2f4018fe4c4080800ff4fefffda865c128d19e512033c05441edf80000fc02f90e8bffcd0b8f7f97fddfff9ffbffffcdae01397838ffdfe4f573f2ffbf7fe6121de27e3f0efdf7d66dffffffcfffe7ffdffffcb7ff7efff8516f79534a1f01dffbffdf3ffefffffeff7bc03cf3dbcffffcfffd9e78fe7fe8fddfef7fc0707e3f1cffffaff8f7de3947ff01ffdff8fba3efdc4fa7f7cfff7f3ff3cfae06a40e8dffeaa70bc80138d6fee7d1fbf405c9882014d98491a9c3fe3f0566000000056b83a63b540f78a30040000746110241b00000020000010812002400502a260000ec05cc08080410386d028014c0003e478f53800f99c783f86001c5a8c0e0f82012310100680000000384a19a309340000ffbfbf8fff3fefc3fcc00870846000220c0c0004020622c8001092006002182000030167200083340028438000001eb07020fe4c00113bf11be6060301000f844112a2420202000000000101d207818114002a80f791938ac6e1ca8019dc042a39d225ac8d83c198c023ee069e9d038c7f133de42e6279318b018040014e3003ef547a983802253e2481a00085807fcb8047e440005dc00146846ca218430000140f304e6d08000040700001472241601fffffe3e1ca1000c4800800ec7899e80000e40004000020000800004000e3ca402c1906126804000003f88721c3c70408f82203c81c8560463c11b71803600c0902846bc599086e39f0006036482e2044458da0660e2047c110c32f670440840040fbffe7e0b74089275e6c040e03efebfe3fefffbc3ee87ee07fbfdbe0efcff5fc7df5fffefff7f97ffe151e70fc7bff2e87e9e7f9c07dc6de101ef7dc73cfd664f27f00e3fc30739c56391cf01fcc1fb011dc02120200e1030100018380803fba6c8057c75583179ff11e6bfbfdfe3e3efe07d9eefd83c0fbe81cbed5f1d8dc68c0516ffeff61ffaa373ff87f400880c60388000012000000000092020040063100026fe0048106a880104000007e68af000c7c089bcc3e52673e000080000004000e588aa03b5e7d7f8707c3c020e22589f71f8ed95df0c087700224301307c3a70f395145004004e6e88043014016a0bcf872c518c72040c61a7ec4010c1eff005ecbfa65b0217342305abcd9e0fa5693e1fde0191858e7e73de74b085ef80803e80029223fdb0385100042ffe40a0040e280dfcfde6b8d41910404000004712090fdfa0186c008e2801d762441800d83c6c7fbf45583fc3a3723ffd70e97978daf1df7027c0e2080000a72d60014004202108482104001021611e408a13284a000801014424fbf13fe78209000fc6651812840c04014a64086c3a2121008880040450406a4444a08816000d906d000111cb34ee801b3fd12280004881bdf80300ec03c683841b06100000041402084211c0008000001cc733616540c8da0000010040802507a900a010e23eb1108964024067e7e0a8278225fbb401280132079992052a90040c00408700c26030810400908b84200043dc6102026941e040b1872c0024238973eaf3796bf8ac003f3f875114dfda500466001a119301e90028c9510f82c0c843f9ab000001ba3c1a0982100661efc0d06cbd5103d000020270003e0660003673001fc5300044080027afaffe377fe7dc2bfffff916dd57077ffffaf9fffbf7ff997e0947e8000f068d62c358fc00f481ea3ba08003dc513f3cb90c92af83ffffff0890c4c620070108702020808008f03e7cc25700f00805c98050000cfffcffdeffef7fe8ff7ebff0efff9c7dff7fbffbbb7e973e3be4ffffff8e10ffff6fbfebc1c603cfd7c6ab44b729407e0000c1efee7c020d00013800ce024040083a3f524021010c4ff1bc4ff7f23bc0872bf3df38f97e19e3c7e2ff16b735fc9f6ecf7efd7ffc779f7ff7fdee7cff7fbfe064f20ffdfddb677dbff7df7bdff3ffffffe6efffbefff6ffdffff3ff93df7e07f9e63501b93e1344e0ec11fbc40dbffe0fef803c0768ec19101e2fc018280401fbe7fb9ffe009d01cfcf27c0dda440378d008799bf047d62c77900dcc0838103bfc91084e3841a72bc100f8610850594400010401dd87fb1f9e9600fffff94e3e58183bcf1e7da081f007c001ec81e20000080834ed4080018b3003ede1c9011fdae220005cfda790011503fdb2a333c6100023000001210010100277a900c98800a00000000bcc00000280004800427ca2c2d0225801f18738140671928163083b82800403c48e024007fd0d800002011f37cc3f2c002e18830180af193b8607000004040001f0a107dfa90e3d6678f20fb163ff342d103992c31912fc13f83fdfd16ac342fe967df3402a09044381248028cc802b0059cc2688910ed000062f1d68c007f404fffc609ae84822553c628bf00092f06270546fff97efffe00107a30dfdfe75e007fffd1f0523c850b46f654284d17c0d0cbc6d79fefd4947fbf7ff78f7076239e060341041fc274ef6c1e0100382000da0e088130002e00de9fba019244fe2c030e69fff2009058010000af800081065c792844914033bb3822210000074238d26382028040007c28201fe061367c83befc0ebc00000119a1008fe0fd8ef51c041000202000208000200000021880802000d280041f9b88c0a2e041f838821840ff803b1ec080018bf02e011c011e19dc220072808083ff8f330cee5400001c3cbe310cd77127bc38319f3b84b800387800880f000a00346a618007f702847cfe1dc05c02a4055e076a00120c81b002b860811f1019dc4947de7ee66098244f0000e0830411e800220d4643067807009201420103fd8fc0010fc260079d02f00188e2000082603c014fc64540068c4800043a7e00107005e1192086ffdfb911abd9f0b92023feffc359bd34a0dd101f728380df03c253c18243000400d0440880600800580401005090400ee080408031200f21d8d2c51065f01d4408d39dd8ece40295000245c40027e01110f7f7fc3ff7dfeddff9016da01e3ff3fa11e1ffff9383ae82ba3fffc3febe0d967fec3ede1e63b682034c06cbbb3cd73164244643cee5fdc3d994b8fe4201149039c7120020064c34003c210260cc1006ef0703f111a80181ef9fd67c01e7fb1dfcff206fcfb21e3f57e9dc0fdfb65ff3ffbfbb1ebff86fbec1fc9e3fbf9c220c8447ee93f6889e443dbe7fc22771e2e22008c09c52c3b88200a6f856ff1e23ac11d4c80cf8fb9e45df9976b0ce96f6372be2100294397d264fb812fb860dbc65511e87edf6cb990fb70f8a4268012fb07eda9a00c8079f50800c90004040000328b04ecc0da71c437616b87a0fdd0173840ed000438efd2d84179221fedfd6fe00007c9f08b1bac1a326c0a003efdaf7ff79b8440240804dad8f9e9780001c00c235f2037030034e0000244c2915d0250026604c40cc48222c1d8781f1f908e96bfe8cf0000e4d20003080080001f0f63b1c0c780441819c8ff423e60b3213f2624002cd26889000007e3f01f78ff9ebeff09de20000001ffefe7ecffbfb81fd7feb9a53e0e1cc01140005800000802000020800000080286f01a1c7e04107a5af2329c000034711700850cd1801f40000df7edf97790e42fca39806640fe22400008582923046f615bb1c69f71e752e7312a1b7e2b44bba1010844b28031c1000410b850a2c0b99bc480247ce76b20078c878c800005c9a2b8501009a0ab15c07908104000801cfc7a4045240104042000541f1cfcb52c2c8d8c04f70349998731c1000101be737c3cf9ab707efdb1bfe7ff67c1d1595cbb0cc40d37ceffbfcbfdf3bf2c19fb33a7c002400807cf40005084809f99f21918f9817308003e636a70060402678214035dde115be0fd8d3e811d9bd3f900b73ffc06f65bfdc727b4c1b53a9e8fbe3f4d1e0ce6a1088b089959da0fff510c1008b00008f119580c06be2d81e50000004001000de43c302384a03e06c32200f812807eb6500127c0e960012066700200216300404a8005b51d000308000002841485bfc00f8009580063c01e90018fd61fc77c45e4eff57840033cde65e220f1ec60c01cc7700e119eb40f6406e2014230c58e9e0820614c9f0888760141951b374313e65cc02420000010000060110280b20000010050001080310f60280501c0006fcc6fff3ff1f64471ff42c7e2078bd82181a119c4fc103f87f0711aba910129f6641a863adc7fadf4d6cf70e0b8cef40e103a126f810012d38a00ecc20004019809843dbe74360218fb9801d87cab3a0070048061006078039e1c000000080022001ca1e8f3e102110008189ed6f40e07e48bf81080b13797c086520081f539d011d0080b925e541bb91c8cea5efa079b887fed2426e6eefb5f81f709ecc44780e1affe7f7bcf80e36d6001402600000100d98ef8449584400b000008f7a401f93b3b5249aa1b00ed102da0b000c410d121048ee8ce7975221fc7dfc20036ad240005dbf593a048a3020aa140008006584001881db7a8c8eed774ef5bc26a8007001000118017101fa00a0fc700000000b7c300000044007800777efe09ede08f9d739f20e6f000047807cbfc93bbdfeffc7fedfffe1fd7bdb8fffa7e99ede77ff7ff80371aaefeff3fd62ffdc1e7bfff8b49ffb7bffff7ffffc3f9bc03218002000617c01c103403c4146429c460c40687ff0f9da407f6341a0ffb4201780001d4c0708407708c72823e0101e401046fc21e012401f0001000007d73f03e3201203fc84790483a6000008001fc88c00280004020000007012400b81089803888a11f32d413819a02f1d11e5f0cff0501d1e4908ff020593150547dfe03dbe3fdf9dfcb8146f27468f039c08dc92264c66c0072040f7d00da852c2fc40076007042400016001813001f7c3c00020362080001372c2e804104000391af3990019000cf8f000000000802010080000000868000a09081321fbd07bfe7ffe7f8fa4be12540028002000076040240022b700001001d37b7ff05c383c00f90440c300010080300002600005208000838001b223a2309ef2f040ca80fbe7fb3fe00e7e349e007bff091fb5dffff31fe7feffffc34fac2ff87f3f3fdc3fefd8fcf7e47c401f8f53fbe4487eff4bfae008921a00220012e1c01141d797fb300df03c7ff77fbecc80a3ad7fa16f0a5d07584002a02103b6e3c120c93863c840104c0f8730e82120934f0237a0011010000003f1f3ecfb3da9a7e873923af0fbaf8f85a310ca00104a3f1bed778fedf7377f5b5fffffdff3fff7dcffffffeede029f486f7ea81fb2f7c6dcb19c27f71af007dfde31dff3fc1f7e9ff7e7ff7ffff0001e8fd97f43fdffcfdfb80f3e79fe7b60ffe007f01c12821c7d9f1848ec921180668d60001d100c603a1ca9c7200c0000640003fb8be80d30fa700880f61f020010f22f381f8b81c804a0066800992038002033346021a3f24b09a28d8ff47e27c81088240379502196021c9800e0126043f33894011000001bf0200605052108011a76788704851d040000b200100000070f1fe4d45e7fc479349771ef660f43009f82283ca80024804220803a1f2f643e3f8469471c00012707c1e607101061091fa0a003f7ff3a743846118443a400400003d388d499037e2c94783b0ff91adb101e0100049b3164620318c044eb220008c1582c720d0c8fc665e0e4bf3e0ec228101df5816c5d206fad5f701cf9ecf00071e02610800070470162000f200502e7a292f07f2f16e3c71fc3021f63fef9fb78104000420030a08842e15b9030900810020900befd43c007dc00108005003820000000002080000ec00000380007200022db75f8300de08000c3080e406000e280cfffa50a20648a62000081cfbb4300400702080496004ef1391c1400000048500000383c433fd9a70000106010704678002000100720d41c21fb61c13e0883d3f9990880018966d3c833e72856019cc80d878700412d8e36080ae0405d8001108d9e100c012668e51f20000000100c7e4078422f0237007c41b91460003198030e0200234548708000000005108320000000000037bf2e0ffd0647df7ac808101ff8e7201e7fe7ff8bdd8afd010c7200001b00043b84ca00002820000000342079c79ffcc1d4b990d71000780400003c880402c000f840c001da60676e22e20022f4fc40066000800ffe000063f3fbfeef231f0200a1001e2840007a8100008007a3f862448bce00028c0150013c92e43682084a000000088c0ce1c84200f9fce31c00c049f7f9d95d2000201e008006120000000a03d040400580000400bde010570000040c8044007c1b35ff0fff080615f68677008000001976e800bc0f63adf01bf6cfdf87f605e61fda9fb807fc03fbb0f41f03e20ff5f1f67ffcd001bfc3fff800402003c715c3cd3a22f80e0761fe7ff0fdffedfdf7f26fcfd75019b007c7c38f7c981fc1e0502ea00fbf5011ff383e9f08c7fecaf03ecf5f3ffefcf807e43e05ff9f80a00de0008044038f00272000007e00102ff85fc14ccefc2f87ccbdfe05f9f191f590cbd0130411f00e066ff04a4ee0361ffef088fffc1006203480019600003efe7fff748d007fd115c1dfe79bdf07c012181e7088630a0d86a867f0edf9d7701b83f9ead4387a6ea1e17fde07d35812201d0100ffb03c741fe107f1cfb8ff59c480c4700a3787e638e0f2efe81db837c8441ff89c0c0f87e075cfc0104b02818db9d37e920d0fd0fe0068fdfe222f1b9f1a818000fc1e1a70df040104007c4cf8ffc04484f2b7020642440d045e04100000082c0c392c0e000fe65a003ffe7f3a8320e800007df01e1cdc1747010f108cf7fff8f7680400420203f019cbb9c0477c174063a000e0201c0efc829472a0846010de4002f0507ce45aa5f7f7fbeab873faef005bffbbcb992c39b61150913b291c9c783363dff5bf03578e3e07fffe8f0f4d91fc03cc1936091180fed9d648642db2b066b40084216c200a20a2740e74f90071b14002c7ee3106b9feffecb2365d01e035c1e327ff8e20808027006827902044202a811f1fc713248042480208a19004d00c202540880000286851860024144bef018001083fb7dce73e60c1ce121e0145a04262880b00000fde82c4a0e2040160048ae4010aa428824305083efdc3c0f4fcfc71e63f610f8eddd469f26c249828410d1fe5e51c7d8231943ffc250bcb808ff880c005c081389611094492767284103c9f19e00a980000c700d8d72c1f444c140908000b020500120e0c02001c1c386800f17406811c1181c905402c9c02ac367c1e7cf4f83ebeec0f0d9f8f03fdba0eff7fbfdc0e8079b20c640200064070c90c00081c000040041cc11e3bc9fd5e64130b0000ceeb09f91988538361d871c7628080e9fc7727c358000ffc1a0828042000304200400039f3feb869e19ffaffe3fffebdffddfaf7fbfc3e7fcbb83aafd0007a807bec831980101e0ffd00003a0c88081a700581f488f00ab48305f039050400001380040819800004400000003cf1f3fc6fde39fb1fd80fedd07b0cc300180480a2003217e6160853238408309f0041593fdc6d2636447410120eb78eee00e123150bf1f050088ae4a8589032c8ae0e05fbcf2794377e18f2f8c69a34403943cd951e4330fd013a205bb56215000001820943f85e4b7211a491992400000000007fb92fc4a5c00c45e0300000240400080c055f2c46204110126c1100801181042881440110208eb00364e1f976068040cca00c64274004cd009dffd957bea00431430a060000833e63f6200080404040040018818000c011c1c2e10f101a003bc7587a023c2af001fa52415fffe6fec21fbf3f9ffb8003808ca0315169e3f81040429a336003e0ee00a80282f089832b00400403febffcc3d704c02761be7b0878400000000000000e0e4413302400b308cbc324f06badf1dcc060b0880093b0c011a8011f007d003804078a003881800d1b71c38280390cc01738d818000000d0189c3be908ae007f79f81708f17f996cd87bf5484ce99118e982b60e00000c013088f5c551c61d3d98f9b7227d00111e3864f1dd6b7998e3f4f239451dc17860fe00dffa7ffdfed18f7bb84c8ea890638603fddf3b1c0e6f601f28698e8123023f7a75fdc5408fb41898855782c4010dffb11df8ff7e920fa8c1ba4c7471bfdf28bbf7372cb73afe00bb908440fe7ffff97460805e41c1105cb486400080000ec00453c3de43e19f1f021fe7abf052b03bd1671ece44780050eceb841162f344176c7b5e41a07c3eb2c9aba5bffdd85f8503efff832f731f005c1540a0756e86170971d085c09cf8ad4002875a02706a59f01a75fbdba204fabdd4311ed3035cc800a11f818008c5435524503bf38fab9ebfe7fa364d07cc6ee1a0fe96cdf83fd673edebd01fbfbf17f00a39d57e30626107000f8050b8419b947700861f07833d817af853f19fcdfdc3f3ccfc0f71bffe8e8204353003fe70b7ffff07e8087248202fdef86be00180004813a83864804c501700e3064005e63c44c8e232680c1002044104603070f3386008e13017620d0182efe0405847281dd05bf25c27e2aa628080c1c5981223a3484d3003e9f0fd96ad8fd91ffe81ff89ffdbfa48040407500b819a75c7bfe1668403f15e7601fbc5cbf5cb7cc27fd9c7d60bfe5739c2712fcbfcbce72d20c3018abce309000000030c3d055bf75fc7faf7667ffe502417e8a160fc7fbe3e008006001001a14078987509db408478fb15bc650232c20c062012000a610d0039dd1d5bf3f9f8040fcd33eba8007ff06d9dfe7c7e8be18633f933fe5bb71fc90e0159bd26108e5626780efea6ac9ffdc90dff34384157fd83fc1799f7f9ab9b27b2eac2d9998d1bc9be19d68f9efb70cfc69527ffeb8ff62e8ffbce8002094040502308d4f9eec9a252020280000668033a1878004203ff7ff4efbd7ff9fc05e390a7e831ee266d0d9d8fe33e7ddf921c858cba03c38d007931ffee7abc230239f1b783985d0442116a07a200087dfee76028008ffff4501dc0e38340484808003d405a6807ef14085a08398711017650826980a468118209cd1fffe94f0e89835a67feffdf03ff240ae00643f583667e2748030e50202bdc8c1f65066200200664910f20143132c5d189a13838fd16373f3ff8c6fe703f068765888530f61ef800e571849d4fa05e60741d2c1d0c90f1903e138fec9f7bcec4476c84012f7ad12062624520c7000770c008481902074ecec0bf9cd00b0f3eff1058430000501101e1fc1a3a432800902000a42fffa7cf71dac6a0e42392105d113f43fcfef357f59e6ddbf31440ffffc7a304c83e6480e000b9ff7701c57fe18dacc0987f7f42200f6a437d91ee127f411385e84747d77e40a4c14447e6c07fa0a77c0a76870440e0231d02728245ce383c63b86cf67fff39e006a021b10b290d9ecfff91fffc0e81dba2000125a331a3fa110e48608a180f11537240f851f890e1c127e4d0c6428084873e000e2d03a5c798cbddf180070fd049044490284810d1c0651e10260100a819312842061a1e90ecefe3ffbbe2f7e3545258b1162ac12213fa85a1d917308e070000de43bfff7fffc78001624037941800104534af8a95995114411e8cfd8a001de05399001dd80f2a404201df88539c0059483f01ee02cbe0500018000080f3482a491402027adda71040080006007477500c4200040078b308800313000080081200028011c00008181211e9d112000

noncomputable def includeLong (position : Nat) : Bool := longMask.testBit position

end W402.MemoData

/- The complete graph certificate under interchangeable marked vertices at its measured height. -/
namespace W402.ConcreteMemo

open W402.GrowthProgram W402.MemoProof
open SimpleGraph

def initialBoard : Board := ⟨2, 0⟩

noncomputable def fullProgram : Program Board (Nat → Nat) :=
  W402.OrientedMemo.orientedProgram W402.MemoData.retain W402.MemoData.includeLong W402.MemoData.pivotWord W402.MemoData.referenceWord

theorem initial_stable : Stable initialBoard := by
  refine ⟨by decide, ?_⟩
  intro first second _ _ edge
  simp [initialBoard, adjacent] at edge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_checked :
    fullProgram.check 19 initialBoard 115300 126772663926696547 = true := by
  decide +kernel

theorem bounded_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b initialBoard) :=
  W402.OrientedMemo.check_impossible world apart W402.MemoData.retain W402.MemoData.includeLong W402.MemoData.pivotWord
    W402.MemoData.referenceWord 19 initialBoard 115300 126772663926696547
    initial_stable full_checked

end W402.ConcreteMemo

/- The accepted degree reductions with their original statements and proof bodies. -/
namespace W402
open SimpleGraph
abbrev Dyadic {V : Type*} (G : SimpleGraph V) :=
  ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G
end W402

namespace W402

open SimpleGraph

/-- Extend the exceptional set to two distinct named vertices.  Every remaining
vertex has the higher degree bound, including when the original set was empty. -/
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

/-- Any list of names shorter than the degree misses an actual neighbor.
Previously excluded names can be arbitrary and can repeat. -/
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

/-- One edge suffices for a complete branching step.  The additional endpoint
is old, or extends the current injection while respecting the vertex budget. -/
theorem grow_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (xs excluded : List V) (names : xs.Nodup)
    (short : excluded.length < G.degree v) :
    (∃ w ∈ xs, G.Adj v w ∧ w ∉ excluded) ∨
    (∃ w, w ∉ xs ∧ G.Adj v w ∧ w ∉ excluded ∧
      (xs ++ [w]).Nodup ∧ xs.length < Fintype.card V) := by
  classical
  obtain ⟨w, edge, unused⟩ := missing_neighbor G v excluded short
  by_cases old : w ∈ xs
  · exact Or.inl ⟨w, old, edge, unused⟩
  · have fresh : (xs ++ [w]).Nodup := by
      rw [List.nodup_append]
      refine ⟨names, by simp, ?_⟩
      intro a ha b hb eq
      have bw : b = w := List.mem_singleton.mp hb
      exact old (eq.trans bw ▸ ha)
    have bound := Finset.card_le_univ (xs ++ [w]).toFinset
    rw [List.toFinset_card_of_nodup fresh, List.length_append] at bound
    change xs.length + 1 ≤ Fintype.card V at bound
    exact Or.inr ⟨w, old, edge, unused, fresh, by omega⟩

end W402

namespace W402

open SimpleGraph

/-- A disconnected counterexample contains a strictly smaller connected component
which satisfies the same degree hypotheses with at most two marked vertices. -/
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

/-- If all lost neighbors coincide, restriction to an induced subgraph costs
at most one unit of degree. -/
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

/-- Adjacent degree-two vertices with different exterior neighbors can both
be deleted. Their two exterior neighbors are the only possible new exceptions. -/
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

/-- A cut vertex belongs to both sides. Since the original graph has at most
two marked vertices, one of the two disjoint interiors has at most one mark. -/
theorem one_sparse_side {V : Type*} [DecidableEq V] (M A B : Finset V)
    (few : M.card ≤ 2) (disjoint : Disjoint A B) :
    (M ∩ A).card ≤ 1 ∨ (M ∩ B).card ≤ 1 := by
  have sep : Disjoint (M ∩ A) (M ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro v va vb
    exact Finset.disjoint_left.mp disjoint (Finset.mem_inter.mp va).2 (Finset.mem_inter.mp vb).2
  have incl : (M ∩ A) ∪ (M ∩ B) ⊆ M := by
    intro v hv
    rcases Finset.mem_union.mp hv with left | right
    · exact (Finset.mem_inter.mp left).1
    · exact (Finset.mem_inter.mp right).1
  have total := (Finset.card_le_card incl).trans few
  rw [Finset.card_union_of_disjoint sep] at total
  omega

/-- A side whose vertices have no external neighbors except at one distinguished
vertex is itself a near-cubic graph if that vertex retains at least two neighbors. -/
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

/-- A triangle attached to a vertex of degree at least four can be pruned:
only its attachment loses neighbors, and it retains two. -/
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

/-- If the attachment has degree three, delete the entire pendant triangle.
Its sole surviving neighbor loses only the edge to the attachment. -/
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

/-- Once a known subset contains as many neighbors as the degree, it contains them all. -/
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

/-- In a vertex-minimal counterexample the two genuine degree-two vertices
are never adjacent. This covers both a pendant triangle and a four-vertex path. -/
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

/-- Deleting a vertex of degree one or two costs each of its neighbors at most one degree. -/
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

/-- A graph whose only possible degree-two vertex actually has degree two
reduces in order: its two neighbors are the only new possible exceptions. -/
theorem delete_single_defect {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (degree : G.degree a = 2) (ordinary : ∀ z, z ≠ a → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  delete_small_defect G a (by omega) degree.le ordinary ih

/-- If all degrees are at least four, deleting one arbitrary vertex leaves
a smaller graph of minimum degree three. -/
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

/-- In a graph of minimum degree three, deleting one edge at a degree-three
vertex creates a genuine degree-two mark. Only the other endpoint may become
a second mark, and the two marks are nonadjacent in the spanning subgraph. -/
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

/-- If the two genuine defects are nonadjacent, every neighbor of either
defect has degree three in a smallest counterexample. A larger degree allows
deletion of the defect while creating at most one new exception. -/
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

/-- Reduction of the original finite problem to connected graphs with exactly
two nonadjacent vertices of degree two. All remaining vertices have degree
at least three; the distinguished vertices need not have been genuine in the input. -/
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

/-- A spanning subgraph can preserve arbitrary feasible lower degree quotas
while every surviving edge has at least one endpoint at its quota. -/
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

/-- For quotas at most three, vertices of degree at least four form an
independent set in a suitable spanning subgraph with the same quotas. -/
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

/- Composition of the bounded graph certificate with the original degree reduction. -/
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
