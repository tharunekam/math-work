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

/- Candidate-directed path pruning preserves every genuine unused neighbor. -/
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
    decide (4 ≤ count (adjacent board vertex) board.size)
  high.any fun first => high.any fun second => adjacent board first second

def deficient (board : Board) : List Nat :=
  (List.range board.size).filter fun vertex =>
    decide (count (adjacent board vertex) board.size < required vertex)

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
def nodeCount : Nat := 90170
def referenceCount : Nat := 8369
def pivotBytes : Nat := 29671
def referenceBytes : Nat := 56060

noncomputable def pivotWord (index : Nat) : Nat :=
  if index < 29 then
    if index < 14 then
      if index < 7 then
        if index < 3 then
          if index < 1 then
            0x9b784220201800c0e038ff0e82cd82bb9ec0e921f75bf4b10091814a00e0478b6c64c2dbe761661180b84007f165526190f0038100189fbfdb6c77fa1a22444403c103e6d3e68e014016a015c105a8536a32e237187e2fa1e0ef6db59a4df38db0e31c1b038ef76e85977cc6a5a8176cb21524012c535004d0041ae51a50a50c39a900c65a14240dc0d86e721021224855fa16eb8b62432480805c350048d72405396d662313d6608e00d8607f81519be187231d8762f98001c9e737d092ba8440c3964c0777013fed145566b05ab700c34ef0906a14ca000c80080001d804a201800d20819c18507178492ca2490bc01630d87e3df5c0270c1a4d85fb6c1dc637709efbc8c3bfe3dbd2d88181c7b888000451020600e607038222002214e90281e7870e000700660219999ab0a18266b99ad6660770770918e4044c36701242a22b5bb06c1e82082d927c8ae9090030544d1244b378672284134014d385d4804ebb496c2cc8dcd523b6db0e7ff1fbde490ca8b829a40169b8c4674130010c345a400c0ac574e1b6200500d263c0145bfb6ae2460061b396643496db6e6b5a0599def3785736716fb881e7b77be8db42dda2923ba81e373d32a9529b6424f61761b339bef7ebbfe30a265697b3a2db9bfbe762ba15d806668c813fed2000a044b0512329b988637a5adb2f6a49ef6dfcb24b83ba5dab783818a36dec9c7d27fbb6ee6e3af67dde758f2b01fb1bfadbf21b6cddc26923b0a43a1f7d0c22f8f59feceee14a5a92ef2f838c785ff6d111100603e95161c4246ce4040c82e34e0307280346a02d951cb3eb1149c15b4102d2b47e411f4d6c014814dbe8dcbe4987486cc70171bd8cffa07dbe7d33820b69b01268b4ec6c0d2a2d023a40a0ecc0b06208c0fedd75ef4de78da59129848b5cb05b687b5555547f475fbc598dddc812480600f080be45c3033dddf5c699f3bdd873bb5481db57433b6db6db7e20800b691762981324912269a4940041140a25cc01bf77dd775ab3cee593604fffba072c3b34747c6ce38ffc7fde14f7877df23522b5a056c091d72b0de62baddaeba1e886e16adeaf6db7ff0200495f8f82f7e0a6fadf57ed1f4336a26b439f86c362e6406d891dafb6c4968c25db7d04e01ffde08c7d1c56888205dd6166612da118224608d86a00d9f0e1fa002219889080ce0cb9cbdf178522000079d2a667081d3b6fa8aff356866f3c7d0c10d3111e146ecad30aeee3bbd006c07d81b6b86171dc5dc70f05c22221c0b877702ecea81ba1e4ba20c000694180090910bcba12330a00f19001000828f9c1437f7654000401df6a072fc6cd00584e1c12403d232563480324d0209680e003b90080ce41f6a3b81d10f6ed63f01282e764a5e24e0c91bad5c9d2488f6817458808e023bb877184691e00446000881228011300ee0000
          else
            if index < 2 then
              0x3212500b5b5da41efbf0940bba4505f6cdc007000abec82ffb7d75cbc8b6d22eaeed4217edc2badbf57ddefc67df7efb5b9b77ff3beb6ddad0d37600b039b6d36c376b00815b8da6eba0016e6da0c37639306db75d93095984e21801c73b8dfe10346b33ff9c9e5118004462805a00848c4442e45531ccd2b50c818842e8028005d481182f42cd2fcfb0e08fef66b72d689d840ca1407118684b971d0a9115020056326c087bb48052638073389d78279cdc8a90188645418cc81dd02d1c00acad30d37302a9104745a1800188dc4815e788833634b252b6238307e56175a0da2d2492a9a6ba8926da56cb3c8875800005196092c04c66f4cf904517e86a00ced02f9521a71ca17121599b3581a4da21bf4b418f5cc0984a4007d20c86a7498891142012c96f2a98d48240c7f8663f6c417f42a4381aca2f62599f409916f400896c9706802930d0387d78756d11e75bffed5b5aca5a2b6ea05d3edbfa7d122a72499eadd0c36f56fdadc1dd79ed1dbed5d25fec7341aec36dff737ba3eb7f11f311f491c686502f68a3fa8456fe1b0787468655369a69b62a6e3b5ca11925b62275945b1cd24b68b64b3c030d76c00b993c7a471c1b0ca06054780eba9080fc0074c0106c398300600048a59da002937680080350446dc682000f002c96dfd7493c020824b0380e32c152943c00a0011ab6dac002e1b17284c224974d7123837b0bac0058a8d41fb5ada8965c2b72d800a33798b4c945b6c106b75b6db68b6d1b5bf5b5ccf68e5b680044a611b79493c16db4092111b6db0db59a64d9d16d745b6db6db6b124918db6aa4e569c9b3b6d76fb69fffbf8c036bec3a6dc6cf35db6b87db6daecdda1780240c497b6850280d0005db0c0080013c1cc6c06b80e071b7c1b8030b92020a2d818186000030c301bfdf0030d9ffc3060cc0071fc459ed25e6edb67d40a2862580412370831d6649636db6ec1b61ecd5eaee100b1936b1150209192496d93256b4bb3d6e049cb61b5d68db66cee6e6db6776776d712379b6ff7c771a1ff9e9b47dab1b80fbed1b4329248e38f284888862223a09b64a4983e9f2aa499ff1b6fe1ddc5cecdf607b0fe1fc8ef0eef2456d44c961a00d4222456d5b6d2da35aff388b70c18186f40798410d369c28884b15a2b9fbc12f56efabeffa87e0822828000a09a32c48d841035406c460bc821a304222d8e6c00168e3a5aec39f83f2b1ec6b780e942da1291600e682b9692c18e081a92576550b1252c4a28a8a96c682305b15ef4d2481903d05884345b6b23625ec4e5b6d8c9a833654e04ef985bf910ac2145d40a78039cdba4f000246c71b436c870075602901b1f380371f7e03d1a4e6c3c0e271c3dab659236d5327b306a369542b9757e494ab652c92cb49843934006db6c76d827b7ffcb859adac707ad096dc3497005041
            else
              0xc003210223164814202c6d8b60100b4554512cb28888bb8e0465e8bc02f41e49296c622206415570175ca04b24115a18000ec0f8db6c8e1bad9246954554b6595a2db683b5b98a00a2c84576d1b4d841448244b8c31c5a408fa8ffcda66e6db0c301f6fc6005179fa4e300373d4afd000b105258829d5c12a822080304ac43198ae8871846db636a47600212658ec925b2c03981e120d16925a00d75005c30045994c8dc10c36c28838e46d2d4818b0d3b3a208dc42d1686e11b0495ff0e3dd820dcc8249101186ed0eda319819037b24d04384867120682466bcc614016c36912d170118618dadd151b6b003811c5dc5aec1851adc36fe8feeb01c7dddc477611c80b0014db5fc500480c404d5f6dcdeff690961239cde0c3c61070060033608f58d76fb06f5b80885998da8006201c72ba95325ba64004054128e110d060ad10ad06eda4924d6526471924828ca681250a3719e3d40034524d86d0052190b8e495322519e50eb09375814275c0d24db0d1063c7f6592ec12090014552485153c841b5c71faf1bf4b805a1302ab8b0b94e86ecdb0da3605f6dc038edb4012dd6da2d006db203ec41c0070244469a0206b10c60c49a498449923cad6db6d03150200c016cb15b69804203676db4012d8f9d18055af720801c02c3f233bbfb9edd70443088ffd512b3aa249035ba6d94852d92492201000840a4484062c94201b1001011931403054809012dc544a2924496437d1aeb75d36d769e6a983d50c06a8f29fe970e06dac07eeefb6fddd72e677fa6240b9a79274d774892db4651ebb6dfdf710bd04994125aa4a45dcf12702fbcbf924bb2d6cfb7bf67bd5f5f677e3bbe119cd5b60050c0a0482004da09061b0da123ce54530d8ccc6808c1e9af1d0a6018685fc0502859831041c818206185a00b6003a0c0a28058901d012e060c0a1730fe0903c7db2c18056304a946b082489396626081e0e434b2cf1b1f07932060aefca3d46065144341c744846c504d7b34da4c0a3602ab722b0cfc76bc049c524494285a8171a8d186dc81d2946d4138c92c6281a1458246dba06288d280a3946d18cf0d4412042ca1d1246e3b1a45caedaf371c9c1b60351042643fe4018fac3e3e919f424924915b148d2ad4504c8502c0124f3d50cb0012c00806db693c4865c6c3e043ae368a0904300332000086c62566c0270400011131852c01810400c5ba1275bb6b413b9bca0da9bbf73097bde1f79c7645603cc68f96ecb1a72987277a2071b8e1c78879a01896c96db6b0018c427522db4215bdb0d924e5b65d6d927e30546d22001236c804808119213941874033081101535080e06e301a16061871b0db649494888646d1bb2375e71d15c99c35b0cc0186f1400386014492594ed21b61a95d75d6d24ff6ff6db61066184a6ddae26fbd7d83c540b30b06b
        else
          if index < 5 then
            if index < 4 then
              0x9240b5016b4b3524c10d2e05124ac8929b0030444952461a830f2c3996f81709600196c51eb60201a80ec9e8ab21180388ca25da6d4571eda5a65944d73cf0624a48a11db1adeb33a80d9bddc81bccffb5ff76d9f2dea1eac6afff0338315b15c6db6039ff6fb719bebf237bdfe8f1b7ce05006ee94312e3300ddd59f7370441dbf5acfe976d85dfa5f6c9abc3498710135e87e001000730e05b6df8903d02afeef0149e441838812880477102355ab10aa023a890055a387a12443bc444034735b222886646c9d2c036a1b0920e37000187aa0c415cb418843713653a90c000c56d60a8c2046480d0a225036de8e80006c36d83904468a59ad9250680020140c960226e34a161256c11e05e16e88359bff404900491096c8c802db4092013458092b91cd23680aa042c9015b06200e364329ba0392db2ed8032504940350324089822871a42416cb8831d20e090b82d7150252eb92da448d3d22b46c0800c058325541655ceda86136710b86d341b6dbedb6459923428424402490391c8ed324cd6424ae894496cb2d91b100da50004038944ac81c6e1b2915a0f3a5c52496cb2549ea66db6dbea6881e120a0a90394d92d92b493b1a93194c9a552cd4c872316c289442789ba5c7116a027b70003150a340a0e04e3c6b91d08124c00270888215c1641602cc120a6d105c663b6104d36c6991db46144cf42104c5150a1e6dbec0cc385909344205a69905a910d261b01d9746946a930cb7628d4ae0f2042ad6d8a516cc5452ab641048248ae5feb71bbfc6da0e24b94418ea2cb62010c445b563626958a48b606652092948244edb53c20334a5255ca8db882b6c42a6c2de110038c151fc1b008dc6eb71ba6b564e2a61b064400924d03904610932b29788162fb44504969c73887101c01b6936947231924d36203b24921b6b4de15a8241cad24ae0e3600350409112492d80b15af07abd8321ef836a88abaac92bfa4f9a0368db36e0d0a9dc3259821c36904ec3668662c385c04888349d8de330068208e49249e4d1add52497925baac8d01c43082e11520ea807920a051820aaa0b3cac90955d32db5cb70d2cc24e1f83434a181ff129cab7d19a20c1802416c83256de80c20e38d90305a968635d6c70516862016090598084416dd2e9697f500c00892482a1849acf26f644d45b2859e0922125010d8d963927b458359e692fcac4a5c6ed080844922692430c22935388b00980094008822d00080b2eaa024d4a0940060852280201516db42c1c51e8e072a14125325638abb00a344016c82b60936c001720c25494c82571af50a3c2bd76c31edc6f61a6c921257646dd20400245b250c918a8d09388b288540c01ce2951a28a86d8dae2a442ce220b8000bb40450c83c05b69b6016db6eb2edb61b6db68536eb701b1c95d108304601807e393c463
            else
              0x4020140be061342a48855d6db09ccdb8a94db1051227210a50a3102462acece2499c256d3c9feeccdbf1e9bc711d36d16aad28ab4f35ba3429905f450b6591d09b0d97240cb9225134c37abad15864b6031db6c0261300124212001b4096a18e109a59020961100c6a008a450010906c40c13506c154d230209aa1a6da9d56eb4034524da4db40a85a01036bb2c824db652481c88447b40d400062d0ba28dcbab68497417387d671c6c359c91b69e01e72926edfad6f2ce44925738977ba6fc1184caa753ceddb7ffbc3807f7c03621fda1b900186c36db003aeb01f781b6a194a80a8915bb2dd4eaa96c4a44176d404b0d9240c511960342365440035144945491e8540292481a5340324b6842e0883a10305c41c7604840402015c107b40429a29108074864db24c7041c6b9514e37288ba3248e49188a0a03908006351e0605191001b3480e472440422c0241b68019849a495807008824d40284048309d490a91ad3cb2023aed90424d932d2386486dda5597e9bc10d2c16d2c24adb50ac12524020cb12c8d82620c481b91d81c01b6e303e86db9002ab889d952c028420122d780a29623b45d9c840c40a4f005643af36de54fc8b676db45d756c221e0f015161ec1b1580fe7fbbc04d3edb7c074000f01f6c508eb3db4af34588423cc3ae461c034b45045168db4d28cbe5d29041a00038e4415a7198021400100a611b4a40c40056ec8dc9020466d02058036e8b420268833008c281800c01438d086988321c815121923022045804836d0033090692565001089764e4104906d252a4924100d86d8120b253aea059b6d8011bb0a64a0c06de7436ef9306dcf25e27ddc49a5b245b643608b051b616db6dc3122da2db6c81758924381c36d45130d00066c46b6d1aadd967f56d7d5809f49817ac585ba81086de4a21528924928506600290436c28a0464865323003cf36e356b27076ad33b6d033000c4e770c30dadb66836db6140811a1b6c2590aa1ba0911d720012a24b89b311312b40176bb034d79b4c040002302a8824152e20006090688d5094b8c760a6c5966aec1176d76dcd319bc8f1eb4403640030906cb49b725a03a2c8947206c02192e062901b728a597a02c901b8417644885b0068729b23493b22340cf0825b5fe73c187c0d2704482c51ab49962b26aa30a0082cacb1826838384331bdb6821c965b1bd20a415162971b0038609580c4010b366d8a43735705a60240a33c30a348204aca07a0a43da5424c404844a1b70089b0eab832000061a818140003465b308c381b142f88e249810b07161a37048d4484db6483329448e010068334c462a669206d0b74941894817927963db6d45bad1b5063d601b3ef2786b6aeaee9651c4aa195d2d514755a92492570a92257e851ff7fb7d69f4d89b5d7ffedf61a69238276f10e000c
          else
            if index < 6 then
              0x4901d14b220818a0961d75bb15b6da698ea0a548d42e2571249234985b6dc54301d712b5c2696e46ec95d7b46dc49538902d942534cb590d5ac38db08319144dc7196e38d9b45745370c266113b6756faddb14f55b4d2449250245022554b9a8dc2e170a7297b692230054290312481c023005400180b6c082a48a110e848371415d0eb65e6d1ba0d7500502c768a05a60b47e88b48ec082d08102248c8304024322ea0d7186492cb2dc522454212d5092d29271192052c06c0edb6db49252aaa25536dbce30a0149238280250002611144616cb62db642c202aa45536de836d8b5be92492492092c980da4902e80682a9268396b4a549b8d252a9c8400e40d880b64909486d248ce056336480456ed6812090edb486f803d05c038c38aa5052090250bb537184020b9b4d8adab45a24a2c924913d44b2c91496c95c6e71a55c4d24ada00a2db494db45d0cb1400c010c5a1a7088d398b33f8e0f04c06c005c6c38d001409361835a9c005e8e070099436d801c0e280cdac00606a28185db4e0c00700b4000e2c06d8ac15c5c06b8903c620628d0b4cb06b44881129b682d1071471620cc2086b15a2086d2dd24524b450890102e492b8c99b476aa0016b588d90024480168166c95144926cabd0c20016db80a95b52156a928c0adbdb2140aab6addb3660424535d260c603fe5ac86c0848c49224c102c92d0341a54da4d248016a92c96eb2c91244b002a64884a9c2505512360b05b65a6dbea90a0a490b5281e14050136c4680aab6a3ae056a1a0d2a4a4da586d1b1a6da8c921883180badb699691343c861802673293444216b89b16d58b954058b82576d32f6e3b6bcbccef94004545bcfd04b651658a05e2bb0db49dbfc3101a91f803f9249924f05b6c11254c49ab53b23cf2245b6d490c5264dbcd0038014605d5aad98ca82a5b4526d8a9284bcf2345264301352dadd0d07198c96ecf6c390ad90c13fb97e3b01b30d98b439428e548bb14cbce6dbccff56208efd1580181c0a005166c64620940182481670777643aec3a9a94ab6bf071bab7dbec7e127f1b8afe1dc78b04051039a640e4160785fa20098df087580400de097c3fc88e7e87e1dddc1ec822d24da1347b2208970200bcbbe32014121133600300de0180d3249404430e96d7cb0836155c8bcb6dcb406df2092492239244648a0522004915b4900481c9008063fdd054ec40ec3a7000cc71604e208747416db5ec103974590db21b76012db686ccb240124509120eda01c2a58e58e30525bb2cc9221a3db4c38749083c24112152902722990184b8864831186dd903a1e6ed18482c000146d85c125a119648f41ca036e2b6db6b8e48b471d6eea9b9202e436ea6b14c925905ccb72c34d60dadb6fcbfc0ffd476172b62d8297850b5368824e0e56ebc32da459dd2553ac085fc14
            else
              0x2e34884572208556db4002da764b5b6912a1445840a1c72a29c02412d000980000928453adbc5bb501ad22dd130d317604ebea575b9d025b800dc2e8b9b2460af9ee62b6d3ccd802376b1b660131b513888ea5174ae450daa802e340a70db6db6920108a64d8604eff1600d36d46e1b5196585db5d7c2470b16ffbf7e26cdc0cefc2f805764048ab25dcdb0d7c649916cd2c5004924b64b26ba4b6dbfdeda49adb6db7611bdeeb2bf77677f548f428a45b746994cad9190b95d65ebf7c01fd846d1b433708fcde75b6fa19e6925177b978d871e16ca2d975d768ab6bb361893cdd7dd232cb4880a8d40f1172ab468d104cc10379343328841480090db48924921d248adaae1758edbb4d8e486d9c9f2e97dfc040492924510540d92414b26907ba49109081248024de9a5835d8bbb6db6da9495a02a68146188d24000db6d7203e1648ae9bffdfdd3b7f689844379fe05fbf78eefa58ea84c57340342a6e32b16e011b16b70407b02db24926d369ec90dbab545b6d015910b68170035b4016e9929ad9a397dac9c685f6bd4c8869860dc012db55a049b5a20a00cc5b22d460480f8ff97fcdb20b6db30aacd75a2bb7712efe7d738b85a1edb2574514c145b7602ec5127218dbcf3b5c21005e77c2871f64bf3d2848b54bc6da05b7cc21a2d230076c40dffdb6610bfc7f9f1bf9bc0b79436c34401101aad9054351b56d6b6d4adccd4a0920bafdf724b7b9edb8020492a90af6cd00449f18de0e250070c72382618241124158311dfc443b7b249b492d5fdaeb5e0e219e301aec2a4f2055adeab68bb5a30adf7b68db662b4aa4bad26d61a05d6da2faae837e668b022140b75fe7ffc3f5d70ff413f0510f052888cf842030dba0f10e09c406434046883ddda551501c58e78909efd0aeeeeeeef93f77855558922b50a00448aca211d4c685ee52eeb200004080641000844a0a16d80392266452496eb2db40ae89582d496081c35aa49a4aa0da69240209400349243a4960202865264a45d5a8be34a2b154543aea89493493669e8a243473497cd26a50409b692cb0489c0058ad712b32c94cadb25dad334d476c5d50fadb6dd2c56edb4922b6a5769d8e0eb6db6cd0dd71d696b30e10c0e0c9c936f2985b6dbaa4d41eeb75aa5b7ed656a9b766022576800837d87db88df692480080002a4cd8060b91f5dbccf7d86f546cbfef7ff5bed4d4b55b2dab6d71109b6b36ff6c38d336000c36d86df6e37dbfc3019b76862400940409ccc124402cc00d80223f544920a13003801259424420124924876436510c2049294b2db071b24468083927074010a90c47a3e4004a92b62e51b40806320e4ac089a895896515604282391290992db0376b71b6e362db7292689691c9e4808960c2d389f18292444242b321549a26d29120a94aca2952a18a409240552864
      else
        if index < 10 then
          if index < 8 then
            0xd6ccb958c28e48f58d58d4cb36538a5d6db0bc90092cb5edc66d76ca2500548cb44900b4e034da4c90fba6de800c776820202ba664535efe2d6d979a37f1269f1e0e01111dc0ee0e12dad24a2cf26040dd094485ad8870153820c60986091c14452492081596c964824903054810121920b68302b2003020d8044aa6a42aeca491369c96457496c6a39602618af8d66aa060a4b18f2b01b2013540aa022a80d090103518c8a324ce28512400482700168a0ac00208041821b6f510c01c618125925b2330e461242d92db500104d160db61c8dc6da304401b8e204397924924120924c0008879e917a955924404a202a884110482502cb4a8222940ca1411110212c90075800094584289245022092049860718763963864c6292b82d84156915402caedd0956688fa676d47402492546482146a482920030c049098a001012da014eeb6d21fb62a93592ab54942051200483044a5aea5a24f1b000400a05348a76cb620d436db54b400180a302bfe9c715a29176da2b0782d3c56b2b41264a0800b30056980432dbad9952c1851c78c800384b0e2368882b6d02046400492e0309205224ca902019259225a06931900992082224db0820024454250a446242024812692452c9036cc9000e98a4061b00160402ca005236d11b924920228175b91da1b653a4ae4c29004791a700003249242078204c3a6486d821af2c810d9269c00a36052b80b5c74db6d44c96446128aa304056ab6db5294e310d36ab6db6bb6a8440049249a496a12494e81ba368c6adec8459192492404410c8234a3845b269868007f05de1f0380e06d8ff8654024ca6da6d16db58200f62a6d4380c0b309049b4800811151001c8e406bda546b0454e4793c2492025034238a230431ca8ca83a02c4258804d84908004a1a9268f66d2eed91c9a4740cfc9d1da01500ed0028f65520d8a2ad12db35acaf28b00725fa6942aa241244055d6da8de6e38952910010a320576088dc30d2989b92375ed9b515b2ca5e96489376b5210e42f4b63031aad096351a68a82a345168d8561b784d6d08259fedbb1448a1a01bb5ba1282a842eae4030c2ca1225534d32042cd1244a3552cf00b3db69b4b546a92018a5802bb1d900db8cc6db82840e6db4932a95729147b37b3adc75567675d60179d8938a5b6d6de4ddd003a3c3f39e5ffb7e7a51b4040fbf7989c49c96e9235034c2020a8a12018121b082c0120070b58846e31f8782b1524183cf2fef7eab4966b0b725b6df11b289545e825bdc09d509c4902f179b61b61bcdb2f06db61bcdb7fb24fb6f22d536962eb45db6dbdc97eae7277d738a7debbbd6de87babbffbbdcf185924609c662091804a2d915b825aa01a45a1056d1b02765dc716cf6ccf60491490180607681403222300acb5961b6e108c0004c576690801906d86dc4e038c
          else
            if index < 9 then
              0x304092492541049c405adc004800f000480e04b4da492c4640114caa909534d455b56284809292c041036a17054a051c12aaad69b4a440018480312263059283002a1346d249256a551c31504912ad24585c16aaa92260d555a914ad2a2842a4aea94db8dc8a331bd1280588189822487125e030124480129100b226d5b6d6924d0089348c99001061d30412e342806bcc832020442c14152492590200000850524924d00f90900ad24d36010e37b204a5b6c014124010075492092459eab4b016d009d4a0b641800361492db44381b919249c92490510248b6d01401acc004a06f00c002c5445240e03a8166a7450248db54120b689244ada0182db400706640ac865db425cb28da51b5d21121a244a55abdb6c0d4006e8609869adbceb6ed6c13492443490942a931850090401210520416950000600000a2111b02cc00a420040006083309549a0aa489090dd40800824053261a0809b8d374c600010c8a930124e0d01b24d2c94dc65ba648c2181406054b213ad209541b851639851024136855810516d34a54985c8a9030d091240db2693564d551064b6c9924849924b6800514108884541366d2b603138d7160665d18849a4090032440cad92c924d249250480aec8a52ae052b5504d01256d0060294db95d6c602eb6f03fb686444484ec51db6a80812186ea4836db6d145188c0010b70b6c804b601209209b4dd6dbdfb6949205b0c76da20902823228aeda21a2d245b6db4c52093080834ec4da05b2da85a5d56aa01c171eda88b5c000798a40b6816952302240e072492d2ecdd0e3b6db40b6d4b2ca80dda0102182b18327675ec85af61fe1e0ea494615023020115118904c6241990241b44194807220b204a525163b2e7a4a9b24a0cb41bae58a10f4a2db612800b091237091e05e3a09e91a0fdb6e4d27bb5590a1d13449b6d0c41e5734783030a36a36d80140cb809dc02e630d9f3bd7fcbfd4f46d0edaffddde77798d126029280a9061b6c5add100aa8215286c46eb1301220a20c014c26926d246a482492492dac0a2c96da081b6d56de28921e90a2da92a9573688430e6c926c924846db2b1d006345c2859020cd92031426124f24d84be07036f3090451442a4a1c8c248c860b24042d22f4000544a21135410800ca8152a801664500409429aa6d98c830046d854664250b4009bc290822ab6d4e820409a51c914dc0aacb445a1295b84012490096daa0923a560a48126481b29a5410180c368242d192544aed840549150d6b006c905cf2476d46da048b65b69a41c0d32a280aa934dc4d71c90d83100a6c809608240cb06441380056a110802a0b92aac08d009c7805e08f5006eb6d81086de0db81a61a44145d0da0de75b6c649c10a2b5c7126c40e4735b5db5658e35e42de9b962acb60508d76a49dac9175905174bad0e38c
            else
              0x369129020500071e82180092d8846c56ec3b000bb2c902182d55382b7058f30dbb1b0c50e145a08021402316c01da133586ddb00043218cc071649201b71c21b414805542b5d0367587726e15738c065c99b3566d5f1f7a22a9812361c781c7236dc8c28604400c103ca422530952d9212aac9292002814518002d8640db8059240c4b2002da2e110c918d3700da8980184180a06c46bb61b619a036a004c00aad02952db6e500dae0004cd052d45412c92494096c8082b49024976b8a4b25925954b64b62b96db2dadb768adc9dd62b6dbaeb1ac29b68b75bb6badbb6bb6bb555a00571bcf6db65b2ab549b66910242c084506816856e79eab36dc0f325e85549fed8699bc21c6c3261009724dc8dc8088edb4410a02cac3401006246344000125ba0031540292db0db66e47b6216f266ddcf67b6da00301401a81080036e370a52e1825b2da60061c1c6db140094015804a1a950b16170015842572168d0818002d3acb417b318510c8040eb0c064b4d38600d0aedb89d75b63808b29075868020600b58162d70c00dce2303bdc5b7c33b5178d40038f40da6cdb45c51e76db76cce7c9c3f38dc8050216693900140a8050dd7818fcdf2fa12dbe43e81b686e8811b606c9bc10dedb6f0a51492049d4a28c20936a4d84e46934db52d80617491eb6db6db46c20a3eee5b2cb67490806c94c80d220b5a49009149fcf2c4fa4d86ba273c48494ab2db6ac923ca5a512d8a8a7ee8888920a244a2b355c90002430891446492452496c9aa525b6caa414116e0320202448502da24912d9e4dc455b2dbadada5b5adb62b62ecdad269220258d4b2cd81924494124d34893692605d543740d92f26fadb6ed7492489acf243f4025914d93c89faa68d8120685a03893700953405718aeb735a992e388a980c50d2c9a352b6b0b26bf92094354ba486ed6cb08b8ed80d0ed5fdbeb25b68b0492f3256e18935b2c924d8220db63624b8952dd27d2099e904b4e9001e4da4de4f231325d7236b25baed62ddcdb62fb57daab17f55f422847e43a24830d68bc358b81c8dbdddca4865edbae1ab4b64f54ab2ac530be48524ea6b64973096dd742a936d3754d75c0d358ba1149998990aa4028180030d081800f1add8a2038117c30ded373c7f55e9b46e00dadcb88dd8272ab17700d291c01ecf1309245eede2fce0345820a0d566236c0391bb6db75606000b94ac6c361b6df67befba1b746ffcdd4a7895f827550eeac6de2ab6368fec39496cb74a35b259ef8b6d4bdab16c2fe363116736ae877d269d1691c17a0e2072674223cb22abc00019500079c20a0ad27e01000040080945514e5cdf2ffe25fe7779a69ff888e87885128cf873a79222224d821b48d01d0d11c7e5f8bf548879200068070804024100804280026dc906029c14a908201008045900a15063
        else
          if index < 12 then
            if index < 11 then
              0x66014095b5246cb84d25d6ed75bb4db440e249a92405009b0010014508b5d6d8086092c6dd4219501a80011568a826134926a442ca8006a9021238d8a371c720821b6eb6cb12431d9691835266c4800258a51d85780835ce4b70d8e1b04d83f7726d8692edeeb49d5c554b1b524ca4b39ea6ebab12d892992cfa59469476d492aadda2530cff59ff23bf6ce328945402a4624920b402150052dbf1b1912192122825b040d22191c24da1182912da00a90c401800013b0a2a5b64892060101a0d46ec592514aad51b5669554eab6412c32ecb60b32430d7b52e97eba4968250256d48281d2036eda2b2496eb743922292425c1f1c420005125b52a25b2db2810812ccf69b49b6db68db76da3640726cc921161a0494b12486482ccad6c01852887b562c9150e6021b6c490502594dba6c2498579b2348360300c6d86235206659998b6d81db42db3de81c6c301fe16a492880015a2eb40b2d830017fb5ff5bfeadfd9b59affff7e2db86dabd08d4c31c518b72fc87eba02900f5ca4575fca5fa45d5e9744126534935b24dc259379c2505d3a54512020c2761bb5bc0a1295206a40062248038284c32000225372492549a10c4aa848c005edb61251824a490a2880002daa2ae882492aa351b1090b6b61cb1b6c01925a60aa292db24558d224d24a3925b628ac946b226d272e72b92016c60572016d703440564aa69180dd0ed40030020aa168b614e925456d242b6e4da135c96cd24967b680400688c9a482095cebc6d000a220127302c80502428200ba16604d855543db78a22049236094aa82a81b6f0c8000a49244a5910000a04635534e9ac0b580c86dd6ea84c90ed242c96d26a71909aa5544392052392015b6d36dbb59666ca1325b61325915933ba6d92d1e9b6d25d64b0aea9502f4aea328002891b010088872a5810293230dd35c1111420611b723492b52693a2c61075a11e49a14002803c016071b6edae06d9ad4b42aa4aaa565b1053651085d923a0c6a18850005c21136b81bb2561d7b3b40da6ac8c060992c2e5863345940725ad8b9817408d32198c33340192c94874ea133f2b6286311291a2db580ea00960aeb75a42e9b3554b4c91b8451416d965b0b96d8aa1861022aa8949248c0156108aa8aa186182d04940400109229a360d69248e4124c35980124147c9392daf62ad800228db6db6db6baed81930db420146541ed93d88a97eeaebe4f581b12a7313234a3596edaadf52ad47559248011cc9a58954a6e9b626d3181642b13747b1b26124aa65a4d9000ae01060e141800303904903d8d9309242a44b61321b4b62bc2b6f302c1b2840272482060041014c6089252071db4b6c09249058a8c80caa4b2c4244228890b6e433798fde4400c67bf79b1c3e430ff90412b3124925b3949249249249169b6d24e9092362d8d314029
            else
              0xa6db6d4430c2c9828b688045414a5848102490c96b849a1004024adda2dd9dcc3648674d01fa6737fa7e4b68aa4d920edb6d8e0b65060db820a19354228abb28636abd54a4e18c9d02d40480002008343786dc00304092004938d4923920da52475b66ab84910180028c08401020add01596cc93b5616f122b6dd250c1ab3302a9242e8e80138940d298636e146da001b3c5b6230daba4324cdb735ae4035de749924a436bd4d06db6d56bcda953402000128805624fc16209224b06c5094c95905b2db75b7ff6d24a3536c5064556118a53549badb5d76db6ddb50aeb68364aa2552494b2409482a5add1212848015d17002a55db96ca29969b7000c9c81febd1d7c022110db40a8b2c36497b608816a82020007345230a11b203305a54049a68ba134c1821b6de36f86062c9259031249281190510a0acc80092c8804d8361925c0002260c8641c004002014787203ce190c09b0880839271444091b2095540040db790c012a34ea8964823202412a2ca0b4c861001041a4a4c6412c2990adb24c2612cac818340108304068a288800dd08250856a044216886dd6db1351aca9a146540063c36d8490e4404125810086d55486e0ae36d874889271090252a928c29193754013e14808c30621849243c104824901824200014900490a8b81b76baddb6b6d3b7571a0060030db815410043417148a300c5655546ac8c96060a0494a9d556ce3228a36cca55a09131370009c605436b928e0a146d842ba083557850056144ec4f2a96baaae9d8a24db6d094abfb5b8a30a8a0008a0c600804db7a8587bdba4515490c1e8180048b0f7241130925d1bad251246d392491b649b524142e875086b79db6d7062400db79b60245c814410606db693782914e600034210420024000818002ca58c8053b556c525497215adc23500a056cd922024b6b69270361c6dc9038e36eba76922934933db482dd122a472400c92c320200140303143308010074c04a2ca70a89222850b09228c4e592ed294a9cc4951c8937485125554810403701a4c200042520906ca4d869890d104565c2db1248a883a6b0d8834a34124e45848a186d2ba882c0c3001028168005b6a409484402c11529409d0032524504db764a6819b09ba10904aa329c734632204b05ce926d005b6db429129b74906940a4624369244800e41230d818294805091224931db6d6592dd1400d9429560013000c15d65a85428825b30b8c95c95c730ac0a24b58d6dd2ec28166b6f9a699fc34bb621aaf32603569421b3ba53b1a72410362596928a408909a923924164096d2449252cdb30905564d533593499492295556e524b24973bb7dbedb69748db549214a49218244eeb6d6d84490048380914989241015b9584c481b0e8710a90002a0248220361aaa0a00a2412512b000124b52b2cb6cb6dda60
          else
            if index < 13 then
              0x29d99240a349ac8945b456c5d3500c6f60c4744805b6d0059050c509eb68d907400762105a004b0060f414f007c004aadb4ac613cc438264f42ca81a003ff63680fddb2ed97f44007563b6570144e3a5d1004e012b50bd36f251be8380007fd12013ee22b5290890482010e808815964c84046820032038961805011d029292c7a019242e249a8db908909048b20a9781c92c560a11b00155240524a04c342a45c2cdb40a0c4116020c4685063082da330c4b58043924c5121a20d96a4942576d9226800004c38e9155ae37048c82dc0044452946d3b29d693ac010380a00512c851200514812502074dc824923203600060902698416422431c8a0b20c3600dbe81b00362d0daa88403879501b502591aa0020201246cc921869921009009431930c301b28a2c900b5eb22bad591c45b9866da1b742c405362386597238e48c51b04594d7414c0a76c6b6a10d001492a07212416514c94530c1c70070509c52494e621940818804b20324074013385824151b6a325a80a2d36d15355db0a021a238a5984a9b36d21154c76db6db61b80884668b6b3b57b61480301b5909c40405ab01b6db6cded8d7b6c76d48b0c40546b849249212264a04600b6b9692a1a3505e2042be6842bc3b6d149c310321a0129bae38da89b92372b6a5b5bab36e4add6a6ac15518aeceada8af2b7e5915dc9225e944924a8000dbd508096e36d1a19000610a02058110d82a0b536e8adf95e4550092480100201292452572c89b79872475292491db6955da2b052caa55390909a8d840d05054d62b645b6bb454b2ad272224d416514a86493304a4226a6da692264ad964d2649812349032928c9449280910005b2dbadc6d92dbccc215141e4037410c64a20a51012a9b0125428490da22d41288445939a0cd42db436224cb6224807008c2c186c63817286eda1015bb6d36820db46555a007c17206dbb4324e91810498100e3003209361a4120b3225901494950b02c070286eb7c121d246d92d8980494a84812128a8050300000400683c0082860865200412492010816b9200c9ab11b190021cadb52e928a060a4924ad416d72852182db6369b8d24d45244a0814568da292b4adb44cadb7018edb09b54a36538812424904344001a00a4951584400941136de6f030c080362940f92351c80192c8d3c42d247244d314000071da08201d95b690ad56d4ab4d6addcaab6db4ad6a0a0d3ab5954088060438220b652922106aad6591649b410f404910011029249648e1671bd00c11010a248284089044300384444865406834364e668b2314980b01908018066870c941a1811136bb00644b6e98894a0c3a6351cc1c809a25b00a6076a54071a34d0dda35601c241860018050000d04ce24ad8a2ae0412a5a28b6dd96cb1e48034188800142446050110bc315c4c20a38244a3
            else
              0x928303009245025023429b124d254414014300044000825812a524b89b89b751be848c10285802142002a16519a0100600b2c85c1109148a5a4292370442076b1249268a54e332602892921924d86906002448405c00256da09c80520452012510c145085b6e1431a98b4949248b0aa0925004134205b3240640010280118aa12924adb09249388056855585281a29a4928d26a4964d287242f1a302496e4a04a2d01c81b8eb4208056db6c56f576496db5e1fb6dbe3dac0095400140aa84c2d991b71a00028042000115552014522f7b7001b2a61a00aa355005e221286c916ca805120904020f0492670e432288aa890004920ad292880408d2b60002e30480800285024492b64a087d4985b6db64a249a992a00084010762092100020100028b5c6d949c888a30e89091b012014893394c90465d260805005152285492400a850308696946001286f26a26e084806dadd80054215248a392402c926db47340158cdfb24160412042d090905b6b96349021240aa05581494042694024b2929564364b3208649240ecb280066a5a3b64b9d306b201281b50000060009222010db6f1b7c6604928a205552503124904004305b64391849190c1249010869174952a0a08144940d25083541494925900db7887a085003840042192a0845349a500140004520228a2012314056b504923736ab3d8080530db7004db828a30c726dfb74822cae870135b9208924e160521d11215b8e48c0b5c96b0ed69c8e8b1ece4004165b6a80a62ba80d36004a911189084c211b6c9908192386d55124c34266d56320ab0a105950bacd115cf5e4e9271426065a172360480c124924924924b1656dd91292d8db662b6d6d49232d070db6d729340d4daf6ce4080a00582010dbad70002504945c10ca08a2050db69840b60b6db6db6b8c0b6b24c3094289696a0105aa37071db0a8de798a020600920925b1042a62b6a44400104e292488001282bb0100001324a5526ca1ab8f3a1510801022941d6db6ec76db59649109271a2dbb56c864c6d8ae964911db5ea49b36724db6c464466b4dae280271e49248206768f6ecebc2dad269488edb649284476dae8d8421e0d2a05aa5ae2b6caae72296dab69949f2f38400002db25920adb00055844075b6c20000231468d37638d8a492d27825a48dba2dd779724924a28f3a8471c76a8b395ba9252c69356e395b4ddf6d325e76bfe72daa5b76180c1904801550ac0672a11e1b61c82d4c0a61b2b2484814ca6044b24c96f428e79f13933e91895bf01da4729b535a3381b2192c11236252db48d262824640e8c4da2921dac6289c1016015714aa592012c6ab4e54d256d96edb6da3b5d904d2212e5980076e12fa0d396de48924901682ac00016b19da219048e86c42041ae90432496ec15635a054260030352500404a3092c0
    else
      if index < 21 then
        if index < 17 then
          if index < 15 then
            0x20b9820082a1c0258008c36f46f60e0c300b80a8340147da08124e049f890403d81b210db08c804006884c930d22c166d9569b694890b4c890c92b80abdbff4eb1a000002d2db79c47b652e507da34d0db22930d24d3644c0c49279509bc00f3a4926750403caa1910dfeba55b76d15ec04c001b845eed060b2b1460b2b8e4033b98924b1b01c76412c24b004a0c15872d79d95d63fb093f60b062608e30e36b4b1c4e849651433213a9904825db6c136d23c09c78b3604e07826a8459434b914415851858f0093048a26d40915924489e0480838a1d2802a921da5824005944c2497103079cfff69369a24c200d8926d223a8830b6df75a3eb74b20b6dabfd866ea103205184104100146b62cb7bb68f268248649d24920111b0d354481d36b7251367966c2213741c14193792a8d603a18899ed0e1c80036049bf1c8020a003b8f0478d00203bffa24d5b72094698fefc0f825df60bb6da5003ce8c86d00b75ffb913c08909e9c7f1be6c3a8751444b7c2c420914209a37e3601a2100101a800760800ea11721e20200307d266741d22db3669166d920ebcf173e5d2fa49fb3a2f00518f83b440fc3fe360b8826102838b2624a563264a272389b6e0016b5a0024e249fce70592432c824006905a9a00ed28a04baeac582d10939e806a251869afd25e3da36eedb13cb6c2de38a74a03c96281e2f2e0d9f0f575ec1ef3699c953424fd851ff250f7229457b6741df0edef789360e7ee1be2f1c618105820ff43f0a11432eb1f6af10edf00938b161a81c50892522adb1b8e5ceab8ec9314cc926838db6dbb6d85db11b66e5aab76db4774ac31f018ace6ef1a7bf30432033003a9bcdfe16b5cc83cd400cb007c23ff89a60e0a255092c094b126d22ddb31ed6161211250accd7cfe75e1769ddfc5080db656c3e9a0e0b670c060885b207aef30001095f74394010a2157f3e85298e4a46dbbe24e3af7b9dd41b302601444bc8a1274700a5dc2106058431882d0029700186022e360820000d8b68104a6a9490f8e3aad2495504405a1d49555da80005a402040e441285820a408a002a1a45928022110805915b55b6debda9540040d40008140184191240d88a484c6548aa26d129055449c4924ed4aa2914b54905642946d2e449db12528148a14915547154a2424e9c5248e4ae24a389d9b955c4711491a53066022a80092c9289a4a800018d80c50c8c0000021804200403f0202002c830808c49040ab0b2e504b6cb6e411c9b692090c2998100a9208400011814010a0602c440051d842ba5146c30185544486920c00408040d02818086400003a9a0c016b90802060092452402c8f491001048104180180c92429a90c9b69220000c560301c4114a492dd28636194a2252418591da6db6c811195aebb76dad51a6891160025029504048042e4d51930
          else
            if index < 16 then
              0x3340000040823924852498924a28d8c06c49258259b5990150a0094c1c2dc64a88084c309713f29c02801b6c092d0286d569ba92492d50c0649288410aa9b8244826f38238db6f00a8240c06331c27195422e3ad2512b048112000d8486cd24ba03b60ae3058825b8490012696892091c82c9849a8da6b0c04e1c9200ee5b0441a2a804ed89b64002386a31741d57db63aed8a1b0fb1aadc69e012487e636030d968b604e057ca9a8aa364054936f502240c460382a01b10029242d814026e479c25320008029245341a041a59858810a000874978012a80001a6d383840480d334044a4008e30028c900462205485016845ca0505692e1c722421721c4800209803480134520924e4864020341c224e71bc21e26a1302001b140a14121454e292426c882486c324b9a280091281455a0c8692195407903446ca6024096a54a400002d49809a59ad9303631d7b0db27128000140e88a248349536c4924aa4802a2645864950000485ab6554ca8a00010008694d40dc26806b7400aa4a0a8641803b2da0014e2080c81311909881b2403000ba00119498d86c20000e200030c540689700132047040a800e090070c02e30500c100268408000590002082490002808462802a005456040d560100246ec0200dc92b1300e202092492c00412a0968e63287296001a6400c00212910c8841209111292469889a4d41060004900231242251141aed5c40082dc16c36d2d968c70316ca2582dc359258281a6d67b699df09548ada0c52500006882db60468d45b56ae2b46d9ed86fb6d2a7544a0041590201c32e094a480154865b2c99071c97bd48a81288e39a832eb8189664f225b6c9af2534e307679e5f749b2f5d1049245cac415b126db6ed697eda4a816e368ab259ac9c6040802041052026860209904c09209314459275535001820c4981f1c90024504826224c4104074360a482600c9d0c2a0828e16ad2ad15bacb4ab6db43fed72050aa80229020900028b2061b00015814001586008040b200d282128d20a2dc80c29964401a8b24d368142004815b6e028c01c0899834896458f5683824900ac4a7546dbc03cc08c24b6020000020a3a9035c6aca4a0800a210394969b6760e3a226ddb64ce423b517960cc25839aab976d88a0a8c0ec0000c0ad2ad315aa822d56d0000036101498682e3940000009dadb59a31041541286ab5b97ab9a5b8512756b43046e315902049000108a4918b65d459b28941400c01c0800c051709bec68000a30000014401b4e491e42495bad80d0ac37231400288e471bae293cda9aba1db6ed42db6a30db0dfe944b37d9b404421d6e26dbd0300216814ec0124ada516ed924cbb02975601b35984a00c1002d6c902806a30095cb6eff5bad1146bb3c20c36f44852c2c99200149030b89965b40b4593617281e8e7b461
            else
              0xe5563884894912da4a09031a0c045500960964954a4d2a28d9ba49c6081880524a231d014001371b853a1b0938d8010038188ed4cb6c9b0691405bb1b765352aa648014813700021d1bda000080500000859214092834a2a11016251c6c26a26e48ecb1a49a000800052340a94501c003b0402500920e96481c12d4c60018002015504832d06891a9654924da4ab28c8aab554160aa964001cb0296c10a058902124804826557380382c83809150046c31206290e1186c080016036304825b000000020081a2444ec0a496aaab34840a9b4494a2b16b9209015258409024925883259cc060331b004f112925a31c060124892112495a9c4c94992a90c3069302c5853b0240ee0018092496eda432c25e2ac993189244c12525dd5dd497ad4ddb6dd25b9a69b7e4d9b63b4d0ec2ed37fde190edf4d6405609ac6168dc4e5e7992d910929432494ddadeeca69341086136ca58b6dc733c00d9368480e3660adc0280052049012cb64001b094010090aa10710524dc12881e26269201da5d352425104a4a481b866929b1a32a6c1c725bd24a686321921146ccc4a049c6d4c920c89025a273ac418d241c55350000fc948b4d90858814448284a70208123008261e481b0dba28040002b60184949a45250962095b6764149293262526524a44a402836409004800ad8210242b68b71a469361483c5a586c5924941b6c5256984000e0615492a5a25200920929aad92d20094f54ab224175b45be848a29922e0248849389282532a9135136c3413955d123503984a44c3148826c329b649bb124b00360330d86066431986cb40885b6d3349349c788b4db66272247124b6c9c496e82d4669a4384a36e653a4d349d742dc78a302036e4569a1b4a027848d42d3861b10a61916d922c0e00804042d3001860411600f28865acc103a643448049005b322004d6e31184142048a98cb6c9b6c46e79c64d35921bb592737b376d029a80a2092c170a10002400854824eca589d22d94916d209249241447ec94d48a084016d25d6de6eb265b49a70c69b980d926484e4c0906d95a4bb89449a0b32485ea5dcd5b6e327a31939fd3d44a00b041581411941c900c0014d1b6db0962180644e7365b7dfe5ed8ecc926d6c04c34008d87c0840a828031b01190d74230fd77f47dc00c4f208f2491a251b34224625038d009775c061fb873fc573c877521242636400030348011b60080055504a6a824911910a28001336a4a0048a4eda51d92014922ea13493492b62da54920a40320808932da4d26a38c472db1bd12c00c10562b4603046459708f0200492480480040033412003549a4004028039d2da712b61c0026801448a0a2965592496246015cc269b603648180266698da1b5bfc102802815db5be8ed0e52494c2b32d04536fdb20a600f6c321b6dc6d92e586b39a0
        else
          if index < 19 then
            if index < 18 then
              0x4a0a2ae2492b6410b0885410909b6d86d830014912db6d11d968714a9c524924975ae5b24b6d13202a8014b0888838205a50925536d4204e34e2b13adb8d4290a52a100a26984d2950230368349488872252496500104896d16d5435a4ba9b6dba5b567aedb4ba80a480000009b6c600284818000c08029240001074204b2000cc620040000514a3724c89b20355212124248030322412140c0402805a530188814008884051902972471b48a403a5c404ddd089c0d424000002800241a43a942824000100496a04800920050901280e5900112d1b12511a6644b001215003000000005b64006b01b8de0224809249206c08db8e401bb682c0940d8000025a1009005255249484d48052494485a9a6ad6aa1498754469c4e3d40810a8bf49baa4eeced4e9e5861225f48043ca2804a994e4066324af081475bb482d96a4a1baca4dedc6f5b54f061b8850db8de02a0062404c35238246060db9099202a0260088282854120b1c124a02922402501e21498456dd8644906d391a45a6c95a94060a9ab4b5a4400571c648c0c395d8030180c8960c03842956d56b4adb050930284004490f5d76a100b6031002da4b6595948010064f1c00615168a148924920286492a008056234da0df080136db60645105d30cbb2031220c410002b450d34a314236ddac2151a35aa6304c1041224b2c92144759c60c4c8a402b124384d219e24da8926db492c6d46a2a0565525a68421249249049260067124a4826924806283268800d9c5dc8044369a09b56b04804225289541c62801c8c189002801d1188057432124843500f01b225b29a28a1516d276a413ad549ab0996cbb4c23029030098e00c470c058040712a6f724769b0b8e4892d230c10a0b65a8db580c1d22184991c2390464a25a1202486d540072c4d09020108ac100010826924c96b6081c9401588108aa12a5e4a7ee186409c96a865bb4386d3b0e7846e2405b480083d004aa492804ad4a0cc21ab01e8289b70c822a9d124224a641654aeb018890db71c1232254465cd24001c2db409209461546e5018b0615383170c092b2dd5b72d00a9257659058249b69a87b367cbea00905430c90d869082916098468616b4b6faa744961b76d6d9b66ec6d819c2d245d8062a456a762154125d20608b5b12dba8adecd2760d41828ae0db8d68164025186db69bea767696a5c5d0d93780a001140000540c10506dd00100500201506dd4a9c204521a1b81c400040c8300609036800d0560442c02090584084128000000718006db0262a952252a00c249449c4924ed4aa0aab54224809c10065a9ca1aa496648c60090230002043c2c2c81970280b051547024ac000241266a26e0488010513b1a4a80ed50512642529246d2579127688928a814894852482a92ae4622555498484864e9c52471c494910766
            else
              0x72ae001f953b44fdf7cfc5fcf3828e923e9d74de1d5b54a0628071600003600220080215464043004007433020124000c3020049c900000334048300004028102881861c0004907540000180e00f80094071c0282d0010009028030210028516411099080527120e249caad38c06004a48128a32000000005501818aa000a2849001814d3483712b50e5b30881446a4301b6a08136c0a1a02aa432f52f49a6a14d4538901105954c04dc9106c3a906808e3801766d70000110149699c55c4041a1c6e36e36ab4eab6da6c56db65d6469208165b4d5b4002148916d100c8d069392491a53e572435a0d6b24d84603700022135a2c0154ae05562883462d024000300281004920d8a0a190603913c824a0100c0811060a90003828b6d06c405020944000430a36db00300b5591810024924928b10008b4054002036dc09b004020400912a126c00055445b2c93e6e0029c768d69b6c9a48848260026d05580082000c8a011881850ffb84911454d64134924eccc8713866192486ec35909fcc9110295358c36ab6e32e17224120ddadbd9d0dcad8adb6c4899d5e040490d874c4eab48a50a25c6d26dd56d4b29254b22e8e134ada65d881f249238e300505249540099d09bc536db761af3ac019cb9db6a56dab5124800f9c0bc071082008db5300075b6db6abd9b6e011c81d003644b640e50059654200000851a92522a5c830d206a25acd85209b20011000100048800511040005901068402a01201b8514803824fc5c25000da90184040212a83010b28d8018010a90000a274c803894a245246a4768b6db7ffed400518ae4833c848a34054432480218d98d98b104db111555b5c89188010012382a010409023b08618000a0002d0300028a4894b24724a95b965871a8cc7030e384a20c50054828084755b68548e61c00286c005c10082492181d106a40083010d081d72c8e81ac9083094a275e25b7368836e48888a8b2101bb249259024808026d8812b6db6b884928236da5b6d06251896457310db6c8e0d30e383e749048adb153009224924acb59cd4497eb7faf51f74950d96090d46086630abc08800412000120168d85b6db2d6413b2630c23340d7f3c256d0e001286120a2db6e876016d0336290c0344088420125738220d34b4c934264b2cda48e08a44417ad129b5db7072381c00f404b6801018820704018401850c6e17edb8f404105222898cc4049b28880227c36833d04c2816c93279adb35b3e1c5f649a65e002000007c00624123fe04004016c014b6dea0c311b7034050001000024892405a4a3000c00a0951346ac62802490509050b512b36092d812d24b6453481920208000a24926db4d8952bb00c218025892c9d0f592e721148808404c49242d4ba04a32d2092921724d86920652194a412481a96d0800005006db8db00805
          else
            if index < 20 then
              0x924e24ea492ceaa9a2498984526ab552ac288a4a24b268b48a6b205696c06492436d5ac9249229202b492636a4b69a6824f7696878552cb5492c984d0b62e206b3fd1b05592cba4aa5d2c1329fe96d924975b0a39a0e2939bec0de65eb500d9a0125b6080db6404e8324860b6984160241532612db7249249246e3ae97588e4a1c72472b6e57252182436b0d180a94c40c96cb024065946d9843ae421242c076db432a4d200a69d5224ea291a9569a6001c6c4a96d2a8188c36e8aca6a492493592496e97530cd6d4eb46449334a4e44dc8e96dd126010120a205228303604a920946a296548a4958e42e752135936e47279091b1638dc00965068924984c2528cc2019181616c136bb4354dae5aed56012db6549b594a96b35882c240ada4b39148a67b6cf6a35104030bf5b75bbede0a05db73f9ddeb05258200ab952495b2ab5b16edaddd5b65dab6ac749df38c5abea49262a0768d92c249b89b89c4cab90000d080445a7138ca44b99d55b6054e3a95daa7696de0bb5245445c29daa1db6002c9532e68976231248e5b748a6db1c1b900624824815dada386086a426bb0d26dc9597038d56d066a4b9b5dada06a0ffe8181ace16ec92eb4028c126ee3611ebba48fe33d13a49292429c24bfa9373bff81d68060a32756b92cad18d36e87910689b2d0220a4d0a801b5302ad004005c9226a4cdb6d56da5c0a60320975ba03cdc2d17b3af009a6061f34bb76c82580eda506cb6197197515550442014569c205da416a01010825d01e6cc20d244d145b76ca5eb5dd9b39baf0029b1ed5e61b998069a4136db6b71034da6eb49d8d169000a85aeb76dc05b43d99a4edb6d1a72b554902604ad864d9650e3641d64221c4d773babadd9c125e766df7d262f3005375ee6e9b6df36b6c6edcabb4e543073577c36c074cf99d96e2757516e7c5416114c3ad0a802b1154564925dbdb6586dffc955b7dcfdc77886297dbff34fa7fe2c333b5391832d3f4e694728924b546a4824d45224523925a6066d6cb6a5225229759309379b562491016d88002402da000a59143b4251800a280000275269a1ffc1bedfcdbedbc8aedb767ff8ab3499f6da73f48db7c721875dac39502da28147e28b6da06920937dc5c85b03a06a00824175a1239400707affe186c34c30d78fc51828c1a6df48fb224168dec3683b04bf5f44426da3fadbff079a68b5d775061e104db4d6ced6df488773a9c72bba3aff313f32c02fa592afbb14d74953aaffa6e1dc1ee9232260be48cca3e4eeeb460460780c7fc029c4136d3c08201180c4723a8294440c07afface75fa4b2a3158c2cbfe4c7ce094ee6608999999852d368cd203b26706da56ab68375a927b25ff874b9d31555779a7ba384d23888326122052033c8db138660080629aca5e9a7e7530abff8c9a6d5594ebb6d275a
            else
              0xc12e3a4c61b6008ea00000026312437002bd2300540010c00349b49b773001add22b24120400810800420952a5126eb8c0219a09a2b808d858dd96c230b2cb6570db2d6d944b00241c8050000281c92466570010db02000145a95adedb0645d680020011b0199240a489600138a40c0124124b600033402589436ed76bc40cdbceb6e891c8e02630688e1ad18c044b11b6e4920600964b21968b65b2492d700108258b5bd9edb6d9b6c56c34c102b8eeb1bc23775baca5837514a15bb24adb9acae8c1dd0e3a1222988201000edb0c63009d1fcb1424da901d1b51dc81016e49365908804acf28d249252a447c8c09222a928c5591b2baa6492370d912cb1326ed24802065c6c81a412075079d0d822b04120924d2198db700b49b5828612616edae855b40a99756d8f60520100084121ed85d5749521e011a4ba600d8328a0d1c24805d74e60b834811a49cced029b0d3403897236400dc801980600282888152400d83c60f61c4c37e006a916f872071910a0040820514080201c6066000080010800006c301c89afc9b49b492ce36ed523953dab5f3caaca7fae7d13e815f93237092d22924e36d9118b6b3557745a95924a4b3f8feba248ae28f2429009084934d80917ffe44a5ca2e8b04091b91ecc306622b8ac9007a2905a686a892daaeba774e692589c5248e5e6db028e3ffde1888132258924888ae0818010e0125b6c1902800043b091d10612fb241b280c1870281850c00609189144040540a9543c210317f1c89b00984d101a83400241890a4e8612581a334586c0b534ea200c001f3feebd0d8a050440402da64a4aa485b604d24915938c492a6dd6d04924008944515d003019180486cc904128088888a2a14d2510ec92c44324805109200028269b4dc005a9ba36029a76db5475575384b6289489650492479e939bb5c4480b68036d95b68920b293347160d0a8b41272a1136db6594033549350ca09d89968a0a080eb892b24d366f3a149a80a4ad4a255d74dbaeb6dc0934d84ea89b642ad3753b7b49efb8403082384907554bdc65e5a25fe2e2475c0379a4d01460e82fba8de7d820e228122a637680f590869b6b4e6fce58de6c029b35c1db4ca896092552cc92edb8e4b24b5d7a665b6286d800321900a64886849688269b6c00d058e86010900014892a031626d54959120c8ace7920101a0121424003049024d249366e32d04a249885810300c06b088b6c25512a49b249a844248d821b6c06413406ed0059587458edb480ed71bd5d91e0130496da802e85182e864a924512b6c4b13a50740a364da4131b72a2232441346db7736ed80002801db5883612484fa226d3649aeb36dec2f2e6dc9dc35d890925db6a71280000042524040051a517469c013b5a0166e48f68c13ccd19723d85841a6cc1f86d0807000078008a400
      else
        if index < 25 then
          if index < 23 then
            if index < 22 then
              0x1158aadb6c8411811b212341361188d68bab44952aad4bc5cb52ba2692e57ab3db6d23921307924811513788b6ceb4491731092690513005802172400402b005a0d2890152079248b49ba9255534d98536d8015562db24e3e06249241e0871c905b6d920aed030b6db75ae0002010200840200e4924189249241ec90ddb6da410dda050002303561a40dbdd9642404d460e4e049c7254982554a00837200e12c1092400a183285b74894808360321c6c06dc8ee0356a821dcd3ce4925bb4600780b20aada06aab030071b4f350adcb2de100171c4ae46037e0a92401512a5502a2000695a900a38c80922d016e451b484492052452184b4dcd2b8500247284b8ed080146332b5a6036480c01c0016e5b5efef06dac9aacdb582db6c36c0a6494034ad76bb6b518924149255288d992eb6ea00799b019a33ed80e900100d3306e6e78847f73e445ccd25045960db6df120250295004234a820c826041252104a0569408200819198890d492092cb6500255264d54023a445044405288648d8142493400a540900092a288674149000148aed824958a936e036dc84cb54d6444b669a6556195633f495a10d8c5d65b64362492882c158228298151aa51b402015680892363b7528b525b6dbddb608d869571b49c4e4aa3cc995c3188daa292aad4aa56db8c4dcf9793cea5d6db6dd6eae405bd236a553c9f84103008c12154544da8ab155520809f80404920804a244c092024554531a5c9648d3125d270102532492696510cb21864669b6399c3a6849724e673e4829242723904a94164b059249b01488e0900436c363b70924a0187060a4560140db0db0d3196069db2bb5c76936136c009040693a28c37db4198467412cabc0920d80d8ad817128500002045edc61a52c80000389db5679a8b608ac0826eaad974880189111b2c815048544c90101403c4c426230012804282464902680a948251412500610884dc9146044914456805584ca0806db6db6c07a984b5a540a1346638ab254142408693030e36000c872450b90619c206020201056009ca66312452d520161da48546e04494911964651a8421682424004d2964b2cb012684020ee6aa56fbb63914a15f064922899502ab714310916b6e4d0b6abacd89dd25ea09156a0948ea2d556d524039154c3d35725b948a36d5ae27554030822009895a23600b6a9456c6c06042001761d43b56fe46024d289da85b6eb6b4b6782f227c95b154d22a3828a085585027612f1b76d8d4c5b68a1d00206814dbb010c80ba13b925f26c80a4900ae580518ed2482995b4db481aa1da3d90aee0e678c3a6f7e4ab540b55056d5559a8814935b3bbe3aedb6df2cb40bc0d801e2094a4875c8c6edf6c3668175a19d09674506c08124aa68081b6db7138cada08b6410dba76c180e302c6f4d1000c9c100d80080
            else
              0xa95b4a470380286f6dbe956d578036e3281815420870e49405520100b1830d890a88441068c8246db9238dcb195514031c604441088011558095c8280001074a96dfaac94634aa440e49240086564a5183542536eb6080280d8a48918936ecb2c6c24946a58850186d38db4db8dd6dbae94820834140114912122844c260324024c01924908b01a2320180121c3a04284203b0124c11292886092971b76b665995b41216dc44b64c6500595246e0a22b4407594d0a949091472d54a0082c9052a08a391c924a09520550e01800031001829020008002014dc8e08dc071312469b4224938ac48144020c403000010a41c00216c038d2606200e37431548000000ad242500b00a053523c0014b48c499450849020409ba92250a00720d549a5246824c86d34101124924918e44512924060001400881025088814228568554f422a14421edb12549492aa4d401b4801128a230e258901c36e2418e801226a4e472480d92029530934a251b6da1125034128836da05d228920800e4442a186da84d0c0c0008a315896b9a6a44dcd31d9190101d52802628921830829016060001b9134a294a0a7200029494680495555b24c934a36924a3a180056c059b952905001d6e21a400028d93032084b54835b95415a07d5120ac28c036591a9586000000000091120000000004a0a5210220004431ac20805400c8c024324c12400482841400230c0a1504a8544014200100aa524a2000400810b4204993002a8047488808880a8d80e100085a69349391c6d9924c98586922e36038400024030c823618024aa48b6a48db81c045725b589151c828b301c390049b540000d1b976b9240200da2280151124c89c540a2eb2d92694c6e592575591b4db7c33db166063fb2020a6abae600559948b659a15deacd3302ac3304480d0da70440001201015536a49b5694d802252f98d9a12d09a7593830526dc021292c9b49a49a66489d2b55766722926db90949252d535412900260b104455cc0da946a82941c7643c8642b584cb249000992d865061515095640400156d36ac80d8c4723f9bd28ae0e240880c01061060107082e1861a002db04010c5124ca04074100203d8119820440000830c92432c8b4921364d6e087b524a83692d4ddb6ab159926d492260620005a0000086582c345004b6db760d169c71a62596e9b217003603eff26d50143000416f0900005bf6db6d90e492401c80012c12000482080015b603600146520a40198047071c4a386542492c556b26900019149402412d02230000129249a308066cb8e3865b2cb1456cb62ba25ad1ac59f4925aadb6db159b6100e3094b524da4928d697492c136b412b369ab93fc25db2580495040044c000b0d90022280c10a8083144732900ea160984d009804b001002509bb31c63b127282926f55733461ad
          else
            if index < 24 then
              0xd14420c040b480c8080031e302c703f04aa24b919008830490413280d90886c22420040644021d80005031a23c0da911b0180029120141600ab00280020410c945a2938610d96db65ba8040206965a063c8797205a214280a12a8d88928918b6c92869141b6dd703723034280d1712aab0054894914a16c38e5b5c15db9bb32040db6ef450e1e76b8d001100025124942b11b20174310008095d1200a82864ca049a249224698286d655166214b09221655c82d96c00d940bae0b5b76db6d449427c0c03434500030171828020963b6da2db6d30214506d4280d5a1ba30b08005a36d8004d2404a2483962805b701857a02409430d924051ba6165802eaf6519080b4402340034120798400080d390da18900c9a01d89bc318a8c30ce1030001385d61c00c071a8fcf54b0e6d9eb669f614ea28db81fefc071a11b61b6e81644028846dc6c0d2410815ca2800691901812bc2242b224026a2e0067d803842d680008860652243749ce4828ac40041045b6ced890143d50600822404b5016d8072be9ff76101b6e442e3a4726dd0b6fd80bacc16d97deb71d0421001a22410d36ccad1201d35d7dde444b6cd2580190524515202836dc0132096d71871e145af4b2e800720b2ed24d64eed8a0cf62c0b00b61a62050aa801878840396b7028269060005a43e9dc0c00c07d974e581e001721c2ebb56b08c81fd92460890190c236d2b464964924c2c9348288924755b13d0892578e3f71248888b8b888da551b84127543a43bcd5a29db3c70c71cddc00ab22aa59b5669c2018e8b490db6db825cf6d0225e98a102602e34dd621169a3142500012c0031420483817892213c0e4b705af37ad780ed81dbbb1e93da001e00da08f8bb7ac07e1fbb7dbc3e9068300ed1e92e030ffc257db68146168a2205dac362915ed9a16dd96f305f0bd4df591b2097488cb949b7680b6ed6df8088480a2e5b45b5cae55b6335bae9b69b7d049267b45e62a34830866b04134b20b60d04cf7000a2e0305f68badd76db67fa3f7aef769e20311d51608cdf961df3bdda69ffee2217a5e0c3f8537eeb4e16377eff102c600d761c0ae34038d7ff7ffebaeef1e22222222149e9824cedfe1d5c245b7b01f61d8f1bb980909bb502de6b2c78be278eeada8041000204060c022219200014880018000120808860b820100a050005500032010838031605021b2c10181e011800a05423014805821e24d42809838405a0018028021b7808301810db601240609b6b6000001494242a2c4e06c295390c129422f4e0154a92403c12490004a283003000924924b02a004a6e365b0500402c51a02ba2d084a54da6c26df612c2110630249027281222a0480082492a8dadb924049ae800004ea5b6f0d88d8923638e48e94d45248d46085b6f6dbd27c9649c00423a010228564c0c0dbf0
            else
              0xd8aa95b6eab6db7db0116ea0000535002a84014c49009edb0a000005b41d075894a92496db75b436ddb400008849000059850653b15aed4026d160240032581618638b35be3e4b6d88db963030603000ac61836e1c69d00000c24805fc0135449448092d79bad8024186dc2d25686c3152670c924b2d83af03301b0789e4bfb8212008045ba62a004ec0b506829044160c318808825a0335841b2fd900cc0800555400080c00ab613492493483078cccb0baebee5b5126c880013551d2c1604a4d3008c7d52cf68c91262217038688096c1b4156092d361ba506edb0d5550f00901b0a9283419a28c03680146310b4300090ec3514000951525a4562002080428010014132812021040850020685124910c00d5225a296200ed012500a1c0470a401704304766e056382600000e44a49b0004011400b2a249169c4e906b4ab6cda062002b201502436001e010080021032286f7be242838106130c80944800c804105b60012002822a7a880463090000314001632011a34180df8483290945b16c10619249e0060249091893120aaa017b2c820368871800120a4802858048c483600820800003450247249a4108a6106010d00092592800117127610eda24aa49c92492292cd96d60a2ddb51861bec09d160324c715246d24d54dc2495226da4900d543e2a820ac402c1018692e95540e58415201038236c4964a006292c512c92a24d91020db6f2cfb60f8004da4150a71e1b5ac3a4966008214010e608e92c2f2541144d3704508a05a8c2c4b80251a0372245541859875d6f20e802b786c42b68b040d3ced7b6db6c36ce461b1b5983bb66d8bb21fefff778d149a4375ffdea130b0005840a72fda55bc8540379002e6f3c12c3fdc37c7ffbbc010d891bd8a421a9022db10d00c3316e004ad8b6c175b759b0fc17ee8488402a14048182472d905a6ec9520020005906d86e761614248a4554852c4d12561a18cdd8f58354c0b45ac056db2414410017633576ec00d45c85baf224322286cec06e27f3ff117241144400005120920768d9281b280036c3adb6e4416d99180436f67303836d8005b69830af0c3d84e00289156e5c2ed7ce01a206c3740d80136c494190102820c91b063235285069a0e0504a0024100b2a440671324d462013b0c49c77d7f00425ba240490110488108d20861b6f5968428b7b169940249fb0daa115fcc489884001836a0b30411d20da90704956e07b6645aa11dbb1812a520522905860dd007c324455a6033656c18701d67e0bdb0481b6b6c71cdc8c01d0071964eeeea600087aff02a7202c7682b50108200a00056eaa6a0021800800a89224520284a934929649261438440dc6d88a4514910916d928a88c044e4dbd6b7f9edd583d2492496cffc900030db0d8100004000080c2c8124a020d220cc013000129aed34
        else
          if index < 27 then
            if index < 26 then
              0x85480c3025500b858350150206c0440b2a4811c492e00e52a24bca940040940dc8e352392222802525a67c4e26d34dc6926041a1aa6926dc8e46d3a96dbdc524924b249b5b1c96932db6cb699a58023720162a20508a1cd5fb1749119321a520a0008000904541a9025543d5084a0040000010300189158254090905450a800acb042ea55ba00374f9ce4da080602888090006c0084c0a3843fb663c8056a96129931457200dd00013720494182280da89c0da9125515020054db030804d20a00008150abefe23a01861969211b8c98db538eb00ae8709300012d25b801392429a80a408101024254a0040c00c990149110980e3a6948da05d4ac4eb819266c4864444444b706220461c9232e2164668069900638587929608e0125841780011a4009255003249258050528096ca9244a83db2a41badc4014db4886a50969540670ac08c0db00449a69b8926984a3094490400088101ad490158542428340da080121804084928008001a294450db98ba54759b0010135d136000a061b249a6d3c00000d529b2403e002492410091c9000000626da7ca5374817b4a3692ad49248a0523922923a038db5258ab5a5820d527039251048d6140021030d42c494800258d6c25588c0b02164920a4384de4102024825140ad48ec8edb6ed6dc2da0381db4400160f008b00000500860010968a88600c01344020900284858080970ca008d9107002756a52312b528902490aa252471aaa34424a81658186221581600622289045d08948120ce34220e445a4c20659040b4901b08c0613800986e0852815831856049c8610692450c966a1ca89400c892c206a5807c918f8c294482058781b8c924926424d25b4ab0976d6a4a60080abdf08832070a5ce298fe29b82140929515004a30802289a8a2a900811861a5db110a44000924ab49249569aa1100e04e24ec114001900926185a09006ca3bb608db8b80018569a4e24912226936519a8000090180058a06024186dc5c24ec6dc236189c6e39608db6d5924a5b16818000044d46258a892a75cd34a2722d3509e4922080f294012801e40941916108107482070522c8c44c0000951b7006064088161a0e194049256081863605912865a824895642557251b49852a4846c00010426f9289a0128ab692b2d524c051d5143600a29051001049280acd3a2191282824d40b2dcc4a80003a3591d02411301028aa0a06900a86ba008ab7203eb4aa6c145084758240a33543635b46825c0000a08b5a0ad8361a06c002218938400216d830586430d9210300934c5a986540544c11e26d019e4f34801000010021a00800dc6e50db10000040c22000489834001b54b6eb6f8404e04d254d30c2051110506ed965105c34043624924292884b6db6da1b75b84809a000018024740628909321b4a0db04edab045d82ab5
            else
              0x604484c9924002052a82b000820124724480b21344d55248d28a4b1010db7872484c89492252c90000f620400c8004400a880048a8bd884c22a0602545111626d9a002065b52918352481a8aa100db76076024210104249000100d82c0180aa02943881000200040030010d960b03e4dc4d8281508c05c17c9350a0040618443a001a1a1b7a08325a1b6c0248609b6b6000100164945010a1000829f5390c12915908bd00e01407824920009614c00c002492492c0a804a6e364360b400c086c02851a02ba2d0802844924136fb097020000a09df8e40e400730000da5544915124828240ad01b4d0e500000654daa43636dcb4c92cb2590000054000338102522542f0a0402011850881c80101060972a4dbe100036252e4dbf0b7cba8268292a694094614012402344a8012c76b6db4914d4944932924a26aa5615128922d251c49490c94b3626930cc460e7d1a51a49b71c95713722914924964923650d01415492a2896a8142d34a24535189a40a0002ca04d403810a004090a1170a5a29621622092923800a09ba0a274a4017036aa8224800c38d728906dc2286e600000014044a49b00014c044061642548356d4800922891a8a49264b6d20536c4536000084cb6db6c8305000b84d9202c4010641224e3b5506db546dc60208480d00004550606c79caf4c851a803000610000052a5408a84e4ec92009020160c02221880005220000c0c0012080882e08040281400060189a153536e56dc8427544a3615b60aadb75480400090ba84c612740c90d455251a484100b60428508c000006f6db6a800149422101060703654db7c080680f32484888360582c0c41442dc801a148622024868896dc92400369e40000000260120e84c06d92496dd8036db6db0016901b1036432232249212605826c6e4252105a4da1c300649069b040c1129894161a4d27626a89259a4931a0a00a3602c42107471c8a4b4ca41d2c019b83600170a84c001404802130014048031e0dd224a23040555425520514a4948c5b8936d9890413124800154082a8a700abe0821112230dbf6e0b650c82502000188008005803d00061b62a2925125505371b9b001b900003db6c305110360430aa8a4020000c04c0ae070116254444aa0009025002a14938a0a10580010000092148c00000c802482006093924818028080015290264080000004c9a190022012c82020010014812928a0a0200064124090000020804920ca9204885c04fd582960600004907770800000db6e00e53685e030501c70292b5ecc8e126a600436c01101800b64044000000605533204c0010909459808809949403924a291c52448271251272ab4e3125ca34949025247239238e00190001430a409540606392c01ac12592000230044c0019149f0412cb6018484a00920446ca006898c1824a44
          else
            if index < 28 then
              0x81cae5244158c03c3095c92090056a586c466d86ca75492cb24108140a048288850200dd0c80822ab12800088aa9b55a56e540db1c80c408063e00000360019c000029000c380061b208000020c6f69292d1244a4b35bc4404083253723929144a4922b8a8842903608600030008f0245011693020826801b725b252524a000604a4424a2832488254c413b08db249295294109c34134dd40a2a000652494400050de945c50de0020160a050f6e00410108d29025249a8d971aaa364b8d8754480100b6e00fe04252e4dc00026860034005262288311c920024e46e47f36e46d246b6d211ab20aa070000522d401244040090a2a1d450404fedc6ddb65958100b1da000924c60d50d0c416066c3c09ceb0012002482600ba49226d38004008d04d26c000302a922564e514b1395e965b12485146b4c90381c96cb2c8a4146aa55521655b77379c8da6594b26f6d24494922a8596c39e6e0092494cb25a4b202c6aac802a8890544aa0a2a1689a35a6544db4a0182c244920c9022885082542932124549528b2adb51250183946e6b5b49c128a100d012296a80c924124324b64965b2692cd24926125836185db70587a8bf6ffecf92514036f00001643247904831408020b6485000871c339d002d26d44a12a9c20112010a91248c4ac4c0f4849945ea37221cd74da91b15d724dc4db91b8dd6ea69d092049120429a00530a4ad49d7132c10310510e4890d9248ec2d98ecade68d2b2d90b88bb63161b1902a800c10d32d4924120004820924d2564000546ea012b6b520733a0018652a4824ea4524948936da0d368391c69432168b96946249448244889a49308cd2018208005090032582da06130c0e241051c120d916da160f1c03c0480489a528d581348d272c96c75b9336dcb2486a8ab20537491b8ac2d179396490224129946af08add1ad4c962a488231a6926d26a1924b6cbb5966dfed76b9b4321b2cdb139146092c4a0160040049602f6a24eb76a0145510280061829101934300210100290e48ac5549654ac4928926f349aaacaa2895aaeca0b534d222b49451b49b9228e250489a62884924451201202a6492292d91552492cb2495455248051b52a96c36ca41172449958b7698a5d12096695a76449c454dd3420cac5aba12582146a27529234eb6d252b49b45a5125528dc61e1b70b4537228a980a542048ac2b759258024e4620b288c57619a644c176b2a6b56da4d31246e2651b218a49552093ba2240000a4b0e5a45324b86d18c0d966d102e832cb1e24d4ec4ca3a267c2d489d04587220d48437090054304400001500c80c008c141850bd400329003000000064000000a8157022021a3a550080c2e054f3c8149040a2482868a09d752a180038de8438b0551540050e11e524e1044994e8c00028420000031aa010650a4400e94
            else
              0xd5400c80107800c58140da060021b2c101e011800a05423014805821e24d405c1c202d000c014030180c0db601240009b6b6054a811509c9d9240201018300884810c90000a440024100060600110c1704020140a01001081929c105d540101124914000019804aa8a692913924324964b000c230448245800016102002000f05000a850920604000408006c824f3a26e0150100a000a0500032c08c14400d264000801ca100012018101900381b7c8e46e06800020c08418dc0cc524484c869112d4aa369a51a6a34a492a7223040276db6f10308024e4524806250cc0247248e09148a5b15aac820006c29726de0180ce981466ac00e001b7e0664909511812426308d08815b084442094028c9ab7802d80c892006426101c4000400c810042206881005aa218f13681ac98642a44a0318da84440000920100b04829825248202521935148a49201234a589a518649355b71f5728549244e48dbb2460b001d011200052040450000150000580837a8351a400080346a4b0341ac924964801ab54042208008448010586e48c8408a4281414a2524800924804825a240c00000020c945a4a4552512484160802a5241b6eb6c410a908154a0834025484b04124c2c920b90b40b6d0a8003041122043000182840800a5b6c06c861e40448080d030340610502000008b0351c811211462c21880e24b0012b6fc36808c45529608020900102382921b07101020296c06c861b0a9801b524916d00a6c30a2060600080b40863a1618004542561b2da92490e0014100255129b49aa9bc5100051206061063600001d894aa2494025249118008000090420108c0200a1aa82015c0286db7444186d080102d6a8acb49c6e474db58030000b800030190548c481c023a0451b09281c805cf3632004a430282c00856dd96c4000000c3449020200034807000007b32a000040400060022844b6d82c805926c4c06ed09b00030902800120006b010181c2c9a5498c0895292251492296c8da71672c880448028014a8a9b7124eb6d54a3002000a252912054b248da71b68292408296aa954b3d246db203a20000002028b440000c0005000c2000a42a85540148040006028db41461b6d8a885a9b316ab6d590c8c00240b12724895b6d8136dab6aa958aabaa0000005b000600018807e10709288100800028a136424de4249e4248c8240c49243c8a1229b00104a000f0dba5b41c00000300300c248c82c1000804000338648c0249a401c8000003c10003000100c808001a8ad0001008220d90008006000008800800216c46144a4a2dad0a4aa1649201c006484d3888064521d20b20000a202000d9013440400108012420018832259b00242006a5109182c000528080c015c0db004924423001a04
  else 0

noncomputable def referenceWord (index : Nat) : Nat :=
  if index < 55 then
    if index < 27 then
      if index < 13 then
        if index < 6 then
          if index < 3 then
            if index < 1 then
              0xc48001050589c3e4a9c0090c4c8ef89d9880020a09c1eefefac48003060589c3e4a9c014154c8ef89d9880030d4c8ef89d9880030109c1eefefac480070c4c8ef89d98801d2009c1eefefac480010409c1eefefac480010309c1eefefac480010209c1eefefac480010209c1eefefac480030409c1eefefac480020509c1eefefac480030109c1eefefac48004064c8ef89d988002094c8ef89d988003084c8ef89d9880020309c1eefefac48001044c8ef89d9880030109c1eefefac48005034c8ef89d9880060109c1eefefac480080c4c8ef89d988008014c8ef89d98800b0109c1eefefac4802a12300b01300f1030040809c1eefefac480010309c1eefefac480010409c1eefefac48001052eb2c7e480028b010589c3e4a9c002dc020001f90309c1eefefac482670b0589c3e4a9c002e7022eb2c7e48002802b0589c3e4a9c002d84909c1eefefac48802e80c0589c3e4a9c002d5014c8ef89d988002d9100589c3e4a9c0243709c1eefefac4861f390589c3e4a9c001b04f00019801b509c1eefefac59c340709c1eefefac484240109c1eefefac4843d0509c1eefefac48421472eb2c7e48024010589c3e4a9c00784010412020e070136180736160c46ebd3d5cf9ae3c505db22069008f04a300b030c0301aa0002af4603bafc8202d22d040742002b018c040431002b0b00320200392a01a01401001801ab0589c3e4a9c003014eec28013041020589c3e4a9c41b01041a010c2f020c070109c1eefefac4b2230132220309c1eefefac48001033036020589c3e4a9c013014c8ef89d98801c110c160e09c1eefefac48002044c8ef89d9880040609c1eefefac480010409c1eefefac480030409c1eefefac48001054c8ef89d98801703029001050c980105029002104c8ef89d9880090d4c8ef89d98800f1009c1f2c7e2b480080103c8e7f080070209c1eefefac480010209c1eefefac480050909c1eefefac48001034c8ef89d98803e0802900a130c9801050290020b029005060290070e09c1eefefac4800301002e0609c1eefefac48006010c9802060c98030509c1eefefac4800a050c9802060c98040209c1eefefac48001030c98070309c1eefefac480030509c1eefefac480080b09c1eefefac4800c0202900205029002070c9801034c8ef89d9a901b014c8ef89d98801a0109c1eefefac4803e01029018200c9801020c9801020c9801020c9803010c9801060c9807080c9803040c9803054c8ef89d9880020109c1eefefad0980b020c9802030c9809024c8ef89d9880030109c1eefefac480050109c1eefefad09803080c98280109c1eefefac480010309c1eefefac480010309c1eefefac480050609c1eefefac480020509c1eefefac480010309c1eefefac480060809c1eefefac480030409c1eefefac48001110080
            else
              if index < 2 then
                0xd3d5cf9ad88d1af50146ebd3d5cf9ad88d1af5102eb2c6b5c21aee0f0e15950e029402c8010cb802c80346ebd3d5cf9aef951ae1042eb2c7e480390f03c8e7f1ae15801034390201fc580201fe64170589c3e4a9c013100589c3d9baac14c4040589c3e4a9c00a01002a010589c3e4a9c81bb50409c1eefefac4e01bce054c8ef89d9880060709c1eefefac480010309c1eefefac480010509c1eefefac48002050589c3e4a9c0090a4c8ef89d9880020501fc250109c1eefefac48002054c8ef89d988005024c8ef89d98981b860609c1eefefac480010309c1eefefac48002084c8ef89d9880030109c1eefefac480050409c1eefefac4e01af20b0589c3e4a9f401a5013401a40101fc02a0020589c3e4a9c001ea53000448002207000b02021b011e0185016e0194010cb401821c07fa1784160be60b124c8ef89d9880130303c8e7f080050203c8e7f080050f09c1eefefac480030509c1eefefac480010309c1eefefac480110d09c1eefefac480070b4c8ef89d98800f0109c1eefefac480200c019e100504021209c1eefefac480030109c1eefefac480030109c1eefefac48005040ce8030209c1eefefac48001072eb2c7e48005a72c46e291e6d0a088b10e860946e291e6d0a0a0a50eed6646e291e6d0a09ff50eb424360745000abd1300120102161a4c8f9ea6bae20cd2390405190202863316dfc68993d7b8be041116dfc68993d7d0a41d1016dfc68993d7d0a4226016dfc68993d7d0a41b11040a0504fe8010a51a1de38bc19e8aad0ba30103f8f1b3b7dd9c9b0bb206001281392eb2c7e4800d0e4c8ef89d988001064c8ef89d9880080a09c1eefefac480020109c1eefefac48002062eb2c7e480140c3606093011020589c3e4a9c006014c8ef89d988007040c06044c8ef89d9880020a09c1eefefac480010b0589c3e4a9c00a014c8ef89d9880191a4c8ef89d988007084c8ef89d988001054c8ef89d9880010609c1eefefac480010509c1eefefac480020109c1eefefac48003060589c3e4a9c00d0301a012fd0300500109c1eefefac4826a03004d044c8ef89d98800201023b02004b01025702068e139b01020481024c8ef89d9880030109c1eefefac480050409c1eefefac48203e8060589c3e4a9c0191a09c1eefefac480010509c1eefefac48003060589c3e4a9c00d0e0589c3e4a9c0030509c1eefefac48001064c8ef89d9880030509c1eefefac48001084c8ef89d9880030109c1eefefac480060709c1eefefac48001060589c3e4a9c002a501a102160104172b0009835b4c8ef89d988002060589c3e4a9c014154c8ef89d9880020316dfc68993d7b8cc020301a1e0c1e3c8c49a0f0116dfc68993d7b8cc12034c8ef89d988004014c8ef89d9880050109c1eefefac480080a09c1eefefac480010509c1eefefa
              else
                0x6014c8ef89d988007034c8ef89d9880050e09c1eefefac48001044c8ef89d9880030409c1eefefac480010401a1e0c1e3c8c6a228f9090589c3e4a9c002040589c3e4a9c004014c8ef89d9880050f0c2e81022688d8c0018a0103c8e88aa014c1013604111de38bc19e89e50da0071de38bc19e89cd0d89141de38bc19e89cd0d8e0103f8f1b3b7dd99c70d96110ffd9082a9a30ce0350598c60abd0f01eef09b8594890cf2030ffd9082a9a30c880204188d0a362d93032eb2c6b4c418ab200c20060e0b010e0e040c16080408070ca42ce42809c1eefeffba8007cf0b0404340cd42c960d6e1308040307040a0f3082d0e783dd8f9922810202902bef020875030cd42bed0302750402902bec1b02902bda0c1de38bc4d985dd0cfd0b02902bd4060cd42bd1040cd42bcf0602902bcb010cd42bcb630cd42b9b4e0ca42adb56362a9f1d362a941c362a8617029029fc33029029d9032eb2c7e4800d064c8ef89d988612410cd429cd20029029b5010cd429b6018004f68205b76e0c9a2889060433030ca4288640029027d406029027d40b029027ce06029027cc27028427ae1116e987f89691fae40116029027a0180cd4278e330c8e16bc0216dfc68993dcbb8416c90b50dc17050581d613040665030bd4019805000193536e480b0cd4269d360bea25bb0c6e2004041809042102040501040805040e0504151f46ebd3d5cf9acb8b0abd020589c3d9c6f426a50201eef09b8595f50aa1011de38bc19e94ef0abb0136269c01029026a41b04260a0cd4268b4601eef09b85949b09bd011de38bc19e8aa709da011de38bc19e8aa70994011de38bc19e8aa50aef0103f8f1b3b7dd9bf30b982a2688d5a20298121de38bc19e89dd02d31546ebd3d5cf9ad68523ed4f01eef09b85948b03ed201de38bc19e8ad323b5111de38bc19e8b8323890103f8f1b3b7dd9fc5238a7203c8e7f884014e46ebd3d5cf9ab89502018f16dfc68993d7cfd0039f0a16dfc68993d7d08a03e44916dfc68993d7db9c16840116dfc68993d7db9c16860116dfc68993d7db9c168c181de38bc19e8ad31fac5d46ebd8df92f3eccf1ec902058284280746ebd8df92f483a503be0546ebd8df92f483eb038f050bde1f9e040582981b02058298183546ebd3d5cf9ad6d91fa20609c1ef82b5cc8608a204361ee301029020c40303c8e88aa0191a0589c3e4a9c0020a0589c3e4a9c00f144c8ef89d9880050109c1eefefac480070d03c8e88aa02b300589c3e4a9c0040609c1eefefac48001070589c3e4a9c0494a4c8ef89d9880040509c1eefefac480010b4c8ef89d9880040109c1eefefac4800a1003c8e88aa002e5522eb2c6b4f41ccb053401ff030589c3d9bc9c1cc41f1de38bc19e8ae31ca60903f8f1b3b7dd9e951ca01246ebd8df92f3eb9101ae650c043746eb
          else
            if index < 4 then
              0x2eb2c7e48005010589c3e4a9c00c0709c1f2c7e2bfd4010403c8e7fbd612020589c3e4a9c0020409c1eefefac48001074c8ef89d9880020109c1eefefac480040b4c8ef89d988001074c8ef89d9880020409c1eefefac48001040589c3e4a9c026030cd433d61603f8a5a4bfc0d3a53bf60846e291e6d0a580ad3bef064c8ef89d9880020409c1eefefac48001030ba80da10409c1eefefac48001034c8ef89d9880060109c1eefefac480090f03c8e88aa006c3040290339c2b36338d11001f290ca432ee0192040e48003e114c8ff0cad69015990200440104370e029031df2510028817040b0404080d000ef30916dfcb92d7b0e4d42bf804040a84010e0f92022688d6c033c7641dde85c6a1d1870cd01103bafcb803e47403f8f1e1eaa3cc973bea170583841aef4603c8e7fca40380250cec19d2010cec19d61603c8e88aa017150cd42fb0030589c3e4a9c00203362fad0102902fb6020589c3e4a9c00b0902842fa4010cd42fae044c8ef89d9880040109c1eefefac48005060bf42f9a04058d948feea808df010589cba7e48808de014c8fcac2809a1e87022eb2c7e48001840e16dfc68993d7c2e82fc50516dfc68993d7c3982fc25009c1fa9df4f8ee279c022688d49a27a00103c8e7f0e627a61f2eb2c7e480050103c8e7f0a01bfb0203c8e7f0a41bde0303c8e7f0921cf7024c8ef89d988002072eb2c7e4800e0f03bafcb676054c8ef89d9880040516dfc68993d7c29004b7030589c3e4a9c0030509c1eefefac48001054c8ef89d988001044c8ef89d9880060709c1eefefac48001050589c3e4a9c046470589c3e4a9c0030401a1e0f0968ef49a2cb00109c1eefefac48001040589c3e4a9c0050809c1eefefac48001084c8ef89d988006014c8ef89d988007014c8ef89d98800b0109c1eefefac4800e0903c8e7fc980a0816dfc68993d7c2842cbe0109c1eefefac48001050c04f4012eb2c7e4800d012eb2c7e48025010589c3e4a9c002f72109c78098f1b2d216df0209c1f6d58d89922bf7572688d68a09ff140c980aa816001c190433fc0101a2acd0dbe5d8ee020116e987f892d1e894020316e987f892d1e8940142028c0dbb3d1de38bc19e8a8515d6013812870103f8f1b3b7dd9c9b35bc2301a009100290158d074c8ef89d9880060a3629b30102902b990300038a012eb2c7e48007084c8ef89d988001074c8ef89d988001040589c3e4a9c0040809c1eefefac480010603c8e88aa0040a2eb2c7e480030a4c8ef89d988001050589c3e4a9c006010407064c8ef89d988001034c8ef89d9880020109c1eefefac480020803c8e88aa0240103c8e88aa04f502eb2c7e48002080589c3e4a9c005064c8ef89d988001034c8ef89d9880020109c1eefefac480020c0589c3e4a9c002090589c3e4a9c004010589c3e4a9c0
            else
              if index < 5 then
                0x963ac4030cd83add024c8fcac2808a020109c1f6d58d89963ac60201a1e0c1e3c8c0ec020509c1f6d58d889c060101a1e0c1e3c994bc23fe0116dfc68993d7c2b43abe0501a1e0c1e3c8c0ec030216dfc68993d7a490033d0c35ea013636800e03f8a5a4bfc0848144df1346e291e6d0a087f544d817029035fe170cda35fa0b028435f9010cd435fa0503f8a5a4bfc0848144a00946ebd3d5cf9acae541980546e291e6d0a087f5449b0804f68407c8012ca68e07da022688da8c088c021dde81fdb9e0e744a10346e291e6d0a087f544b12801eec1e8bdb08715ec0146e291ea9987e2b315fc1101eef09b85949940be011dde81fdb9e0e743961b1dde81fdb9e0e742c202029036dc030cd436db0246e291e6d0a087f542bf030bd41a990150f41a9d0f2688d6900fbb020bda24fe03029036d10316dfc68993d7a490010b4c8fcac2808a0d0a09c1f6d58d899036de0209c1f6d58d899638910209c1f6d58d889c080109c1f6d58d889c121309c1f6d58d889c020716dfc68993d7a490010609c1f6d58d889c070109c1f6d58d889c030101a1e0c1e3c8c0ec070801a1e0c1e3c8c0ec010409c1f6d58d889c040516dfc68993d7a490010501a1e0c1e3c8c0ec010409c1f6d58d889c040516dfc68993d7a490010501a1e0c1e3c8c0ec060116dfc68993d7a490010616dfc68993d7a490020116dfc68993d7a490020501a1e0c1e3c8c0ec030116dfc68993d7a490060b01a1e0c1e3c8c0ec03061de38bc19e8aa342de011dde81fdb9e0e742dd0103f8a5a4bfc0848143ab042688d8c003012688d8c215be01042a840203c8e88aa415d7010415d6010e2aab032688d8c005010589cee2e0860da6020e15df01042ad1020589cba7e4820dc4020589c3e4a9c0020309c1eefefac48001084c8ef89d9880010509c1eefefac48001020cd43898082eb2c7e480763f0c12c4011de38bc19e8aad479f370589c3e4a9c0101309c1eefefac48001040589c3e4a9c0161709c1eefefac480010409c1eefefac48003050589c3e4a9c00b0e09c1eefefac480010709c1eefefac48001054c8ef89d98800a0c09c1eefefac480020603c8e88aa078010004f00709c1eefefad08618a9714cbdfd89e48a0ae0014c8fcac2808a0adf0109c1f6d58d889c0c830109c1eefefac48612020589c3e4a9c00c180589c3e4a9c059540d8421b8064c8ef89d988003044c8ef89d9880030709c1eefefac48001094c8ef89d988009014c8ef89d98800b0109c1eefefac4800e1603c8e88aa0300f0581b20f9924029034e4020589c3e4a9c00a0504f68e0a0909c1eefefac480030703c8e88aa031020cd434d509308c8dccbbc3acb942f8040bf434c61109c1f2cb9dbce01aa21203c8e88aa03a2501eef09b85e2fd39fd0846e291e6d0a58b853ce0102688d5fc1a02
              else
                0xbff50697091de38f8a85fac528bc080601cb011201dc5103f8f1b3b7dd9a910585490589cba7e48019ef0303c8e7f0ec1cfe052eb2c6b4961cfe1416dfc68993d7ace028cb0409c1f6d58d948025a00346e296f093f9ae8931f02e4c8fcac2808a1c9f020192d1d5d8c107800101a2e0d0efba8907d3030ffd93bda5a307b00f03f8f1b3b7dd9a9102f20646ebd3d5cf9ac0d502e817149c8ba8acd89d0b3846ebd3d5cf9ac0d502950c0af3c4dac5a127ba0101a2e0d0c3948b28c2020ffd9082a9a12596011de38f8a8684fd020146ebd8df92f3ebc13ba40346ebd8df92f8ce91010601eef0c18de89939ef021de38f8a85faa539df0346ebd8df92f3ebb53b9c041de38f8a85faa53b900103f8f1e1eaa3cbf33b9b0301eef0c18de88b2681020c05c0013805d1020c05e9010043f6022eb2c7e4804caf010051d11004081b02d790f1d494db8d1989032eb2c6b4904ee61914a194ec918ce142e50a2688d49c39880103c8e7f0d824cb0103c8e7f0d82583012eb2c6b38e258a1703c8e7f1cc3a8f0103c8e7f1d038df0b2eb2c6b3d424a8282ca7a201c1100027013082cbddc083de89078a023082cbddc083de8907814f09c1f6d58d888050a80416dfc68993d7b8d850bc2414a194ec91829916e40503f8f1b3b7dd9fe301da0146ebd3d5cf9aed9d01d80f1c370302d790f1d494dbbf17f15114a194ec9181c1469b2402d790f1d494dbd516b501308c8dccbbc3a7f916b504308c8dccbbc3a7f317a139308c8dccbbc3ceed468b031de38bc19e89f3090a1de38bc19e89f30c1103f8f1b3b7dd99f5030146ebd3d5cf9abfad040546ebd3d5cf9abfad021146ebd3d5cf9ac099521b001c2646ebd3d5cf9ac099181a46ebd3d5cf9ac099020346ebd3d5cf9ac09901282688d8c008be09303bcb0a50e02be81301a1e0c1e3c8c4803eb20416dfc68993d7b7f43eaf0701a1e0c1e3c8c4803eac06363e8d034c8fcac280885c0e09c1f6d58d88a45c230589cba7e4823c014c8fcac28088650d2ca68c15f00d50d82bb1030c3ce502323ce50102923ce71a2ca68e11ab600cd43984019b4c8fcac2808a0a0209c1f6d58d889c151301a1e0c1e3c8c5e43bcd0116dfc68993d7c3943bdd0516dfc68993d7a490010316dfc68993d7a490010509c1f6d58d889c030101a1e0c1e3c8c0ec04010cd83bda0416dfc68993d7a490010416dfc68993d7a490010401a1e0c1e3c8c0ec020116dfc68993d7c2b43bb80401a1e0c1e3c8c0ec040101a1e0c1e3c8c0ec050116dfc68993d7a4900503040a0404070516dfc68993d7a490010801a1e0c1e3c8c1d00a0b16dfc68993d7ceb43bad243424e82f2ca68e09b01d0589cba7e4b8248f014c8fcac2828a249a024c8fcac2808a06014c8fcac2808a030109c1f6d58d889c0701323aca0209c1f6d58d89
        else
          if index < 9 then
            if index < 7 then
              0x990103f8f1e290ac9ee321b50300098101300d020c081303c8e7f0b0070530060c0ffd9082a9a50ad9022ca68e07cb0501eef0c18dea83169c0203bafcb408d10101eef0c18dea8319c6062408061de38bc19e89c707cd1503c8e7f0a0170d0043022688d6860dd2072ed8d0b89c47eb0f2ed8d0b89636ba04058d8ccc9a8e36c40f09c6f8c2d488ce60d0080ffd9082a9a50aca3f01eef0c18de8971e8e0b2eb2c7e5f007a52d149c8ef194c9c105cc1409c78098f1bea006e43400058429308c92d5ff9ce2b95dee340589cba7e482229c040589c3dea2d418062eb2c780f015034c8fcac2808a2298020005c4010005c30101a1e0c289d1e69022890203c8e7fbd005c00e01a1e0c289d1e6b42283022688d5fc05b0062eb2c780f001072eb2c780f002040589c3dea298011300058c0d4cbdfd89e5fc04ff0109c78098f6b39607020004fc0609c78098f1bd9004f61b0004db030e0a0201a2acd0dc92d2e85fad050e06110004c00101a1e0c1e3c8c1e421ab140004ab384cbdfd8ab2f632e7020001b2010003f001300f020c081503c8e7f0b0070530071501a2e0d0efbc8711af034cbdab8ff2b056ad0709c6f8c68ef9e456a7042ca68e03b00103bafcb635d4012688d68035db1f03bafcb4038f162eb2c785825db40316dfcb92d7b0c9e020a421308c8dd084ab97a31bb703308c8dd084ab99931bc602308c8dd084ab99931bc5124fc016ed06029436043835084c8fcac280881fc60b0589c3deab8034fb0d16dfc68993d7cb901fe10204fa8446af0238390400028c1309c1f6d58d88a81fce1c01a1e0c1e3c8c1e41fc3050001d81330111a0baaa5c5f9512201a2e0d0c394830d9e1f14a194ec9181c90d840f649eacf0c10d88020ffd9082a9a1311401eef0c18de89143860603f8f1b3b7dd99912ae5060e150304090404060b01eef09b85948104011de38bc19e89c10a0136170346ebd3d5cf9ab4b5020536140236130201942af4012dd457d80246ebd3d5cf9ab481020103f8f1b3b7dd99952af00246ebd3d5cf9ae1d557d30303f8f1b3b7dd9881030146ebd3d5cf9ab481060809b02aec0246ebd3d5cf9abdb12aea091de38bc19e89f307971a46ebd3d5cf9ac0d506e90502d790f1d494d8a527b60146ebd3d5cf9ac0d506e72646ebd3d5cf9ac0d506df0316e987f892d1e6900bb0144cbdfd8ab2e60dd40201a2e0d0c3948327960716e987f892d1fbf447e71909c78098f6a7d00da80416e987f892d1fbf447d54c16dfc68993d7a28810df0c0589cba7e48210dd020ffd93bda5d302fd0246e296f093f9a7fb528c0446e296f093f9a6e5528d1646e296f093f9a7f5529f0446ebd8df92f3ebfb518c0746e296f093f9a6e5509c0b46ebd3d5cf9ac0d50493090589cba7e4b010ac014c8fcac281fa10be4046ebd3d5cf9a
            else
              if index < 8 then
                0x4c8f9ea5ecf254e4012688d4f254e30103c8e7f4ba55d9024c8ef89d9880090a09c1eefefac480010309c1eefefac48002044c8ef89d98800d0401a2acff8eac8dd021c00146e291e6d0a589f541d30503c8ecf0a25fd60409c1eefefac480010409c1eefefac480031709c1eefefac4800c114c8ef89d98800b0109c1eefefac480241d46ebd3d5cf9adf9159da0809c1eefefac480010509c1eefefac480010309c1eefefac480010703bafcf801a30201eef09b85948706c90b01eef09b8594a520c8032eb2c7e4a4320309c6f8c2d8dc9047f4040192d1d5d8c120be012eb2c7e4a42a010001c804300b0502ae02ab031002a918058d948feea820980203c8e88aa6039602649eacf0c304ba1401a2e0d0c394a504b20602d790f1d494e1b104af04058d948ff9f243b8023606200e050a0880091601a2e0d0c394a50490030192d1d5d8c104940701a2e0d0c3948d1faa0909c1eefefacfe225030ffd9082a9a10498014c8ef89d9a900307308c8dccbbc3d7c112c81602d790f1d494da9103e1224cbdfd89e4981ede1e3082d0e780a6f29b65d209081eb7192ed9b1c0c01e9e01058d948feea81e9d0201f6070b0ba60b040ba60a23300d050ba60f130ba6052809c1eefefadea0011046ebd3d5cf9ab6a902d502308c92d5ff9cb5c12ccd0901a2e0d0c394991d8e050e020a0ffd9082a9a11cff0101eef09b8594a51cfe030af3c4dac5a906800303bafcf81cf84416dfcb92d7b0c3822bd3044c8fcac2809204e60109c1f6d58d88c004e81716dfc68993d7e88004dc0616dfc68993d7b4a0048f101de38f8a8685af3f8b1a0801b8201a2c0101802f091a280101802906308c8dccbbc39ec93caf0a000192264c8fcac280a40f24000e952209c1fa9df4f8a029f70d36092903f8f1e1eacff3f161d70e03bb88b8209e0d0404171de38bc4ddfcd90ed20903f8f1b3dde5f1eb11d50146ebd3d99882c6e111d61200038f0700561309c783e1d9a1d819e10101a2acff8eac89c019e30446ebd8df92f3d4bd19db04058d948feea40df8082ed8d0b8923a88020589c79fa6d81aaa060589c3e4aad839ee014cbdfd89e4a40de7018409c1f6d58d88d0675509c1fa9df4f8ac189a0116dfcb92d7b0eee438ef0701a1e0f0968ef1a826d30f01a1e0c1e3c8c784070816dfc68993d7c8c0040116dfc68993d7c8c0050116dfc68993d7c8c0030701a1e0c1e3c8c784040116dfc68993d7c8c0060116dfc68993d7c8c0080d09c1eefefac5f60230006f1d4cbea39388d6199a0e16e987f892d1efe22b0609c78098f1b1f63e0901a2acd0dbe5da903b290589c799a4b018d2020589c3dec6a452ce0b09c6f8c2d3f89425942100551f0071010009f63109c1f6d5928a925dad0201eec28ef2aa971af4184cbdfd89e6863ca8261de38f8dc0f68f21
              else
                0xd2012688d8c046012ed9dde6c02a8c010192abcd808d1e8c0401a1e0f0968ef48065e80201a2e0d0c395fd2a850916e987f892d1efe2048c034c8ff0cad4842ca81346ebd3d5cf9ab4bd18bc0209c1fa9df4f88029e41701a1e0f0968ef0d42e830209c1fa9df4f8902fb60101a1e0f0968ef0d42fc204058d97caeaa029c6010589cee2e08029c5010589cee2e082328b014c8ff0cad48a36a2020045b60103c8e88aa002011de38bc19e95c154e0020589c3e4a9c002092688d496358e0203c8e88aa01c010ffd93bda5d529b1010589cba7e4b401f20101a2e0d0c394892c8c1a2eb2c7e48029950101a2b29dfbb1f129940b0589c3e4a9c063034c8ef89d9880620c09c1eefefac4860c1b46ebd3d5cf9ab6832b9b0c16e987f892d1efd006d70e308c8dccbbc399f12be4021dde81fdb9eba128c3364c8ef89d9882040509c1eefefac484010509c1eefefac4840203308c8dccbbc399f12bd60503c8e88aa002c8010027fa010ff9c79a9fb127f90101eef0c18dea970bf40203cca386a4149a012ed8d0b8a614af0216dfcb92daf0e68670be2e0ffd9082a9a107081de38bc19e89c1020116e987f892d1efd6080746ebd3d5cf9ab481010801eef09b85948b13011de38bc19e89dd270601a2acff8eacdfa64099081de38bc19e89dd111a03f8f1b3b7dd98ed040103f8f1b3b7dd98ed050146ebd3d5cf9ab891050646ebd3d5cf9ab891010303f8f1b3b7dd98ed030146ebd3d5cf9ab89103192eb2c784be18a70a4cbea392ba9426d527004f8d0102d6c4e3828097b12989100cc61c02041907149c8babe7d5b92ce5340af3c4dac5d925e00b03f8f1b3b7dd98b9448f03149c8ba8acd9b355c90c03f8f1b3b7dd9bed5ac70b03f8f1b3b7dd9bff5bcb031de38bc19e8aa55bc60103f8f1b3b7dd9bf35bd10301eef09b85948b4cb0022eb2c7e480030103bafc9258a7012688d4c258bb02044f014c8ef89d9880040503c8e7f2b259aa032eb2c7e48008040ba401dc014eec02c6020c03d2020444014c8ef89d9880070104a84005199603cf023603ce022eb2c7e480110c03c8e7f88669eb040c03ca020589c3e4a9c0050709c1eefefac480010409c783e1d9a2a024f40109c1fa9df4f8e024f3013603c4024c8ef89d9880020909c1eefefac480030a4c8ef89d9880030424b603901009c1eefefac48001040c03ba022eb2c7e4800c010589c3e4a9c002ab0a0402c0021de38bc19e95c124b60503bafcb603c10309c78098f1b1f024ae1f03bafcb60391554eee180104f6b4183a36028d1c1de38bc19e8ac55bd20103f8f1b3b7dd9cfb5bdb4c0589c3e4a9c01e1746e291e6d0a093d16bad084c8ef89d9880030509c1eefefac480010309c1eefefac480010609c1eefefac4b40a013409034c8ef89d9880040109c1eefefac480060b
          else
            if index < 11 then
              if index < 10 then
                0xe0603360d04360a2101a2acffb4b5afea409b1714a194ec9683a31eef030aeffbf2bb8501d60103bff28806e41a03cca386a83187010ff9c79aaaa1148d014c8fcac28098318502041f0336310e04110636260336242d2ed8fdaee609e5082ed8d188e65895160aeffbf7b18505e1160589cba7e48022ad020589cba7e48030860509c1fa9df4f8e662b4054c8ff0cad48a3af40201a1e0f0968fc290578b0c02d6c4e38280e6b5369d0309c1fa9df583f457941604040a0192abcd80831ed40203bafcf801f70636042d0589cba7e480100e46ebd3d5cf9ab5b5068b0316dfc68993d7a0b6020d03f8a5a4bfc080a1068b040589cba7e480030436051009c1f6d58d8880020336070516dfc68993d7a08001083457b0010589cba7e4b457af080e0501360e02040603360c0416dfc68993d7a080010e00018b0116dfc68993d7a080010909c1f6d58d8880030416dfc68993d7a080010716dfc68993d7a080010401a1e0c1e3c8c080011216dfc68993d7a080010702d6c5918eeaeca319910d01a2acff8eace0902df011058d8ccca6a02ddf0a00019d0101eec1e8bdb08d76ce032eb2c7e480020301a1e0c1e3c8c080140609c1f6d58d888619022eb2c7e48002090589c3e4a9c0020509c1eefefac48001044c8ef89d9880010816dfc68cdcbfa88c44e6014c8ef89d9880020109c1eefefac480020703c8e88aa001ca0809c1f6d58d8880020e149c8ef199cae118c410058d8ccca6a02cfd08301f9a010589cba7e4b01f99010589cba7e480030e16dfc68993d7a080010601a1e0c1e3c8c08001261dde81fdb9e0b162c2111835df0109c1f6d58d889835de124c8fcac280801c1001a2acff8eac91b02c850b14a194ec9684a117c313058d8ccc9b802be70f044d0101a1e0c1e3c8c080010501a2acd0dbe6a6ec01800101a1e0c1e3c98eec7f044c8ef89d9880020409c6f8c2d99dc02bc9010589c3ded9c02bc8032eb2c7e48009012eb2c7e48013010589c3e4a9c033010ba4150409c6f8c2d4a7c02bbe0c0442130e1c0116dfc68993d7a080010516e987f892d1e4b6480116dfc68993dc96b64a0a4c8ef89d988001044c8ef89d9880070809c1eefefac48001050589c3e4a9c00d0107d46ca30101a1e0c1e3c8c7d46ca20c01a2acd0dbe5d880050101a1e0c1e3c8c08004012dd46c96014c8ef89d9880020316dfc68993d7cdd46c920609c1eefefac480020501a2acd0dbe5d880120101a1e0c1e3c8c08011044c8ef89d9880030416dfcb92d7b0c0800ddc024c8ef89d98800d102eb2c6b0800dca0109c6f8c2d4a7c02ac2010589c3d9e3c02ac1052688d8c02d0616dfc68993d7acd465b40a16dfc68993d7acd465ae040589cba7e4802cc7150589cba7e4b452f3014c8fcac2808c65b3020589cba7e4802fd6020589cba7e48034
              else
                0x1ad10303f8f1e290aca385720d01a2e0d0c394a505ea1163f8a4e6e316d30201a2e0d0efbc873dcd062eb2c782a25ec611308c8dccbf83b4b57ee90303cca2ec800cd01c0192d1d5d8c322f3030019f50104f684209d020ba6efbf8104ed0207ddf7cfc121b0027994998119ee0103c8f2f9c0079c0203bafcf840010ba6eac9b519ea01000ca50103bafc8019e80f01a2e0d0c3e4f504e20b649eadbfaf02be0b000bff01000bfe160192d1d5dabf21a8022688d8c00be601000be501000be4010002a30126b4fa8c530203c8e88aa0400100369c0701eef09b85948b02b90601eef09b85948b0eaa1103cca2ecb00bc11b058d8cc19cd42a0203f8f1b3b7dd9bf36bdc0301eef09b85948b59d3022eb2c7e480040126b4fa8c0b9e0126b4fa8c0b9d0103cca2ecb00b9c0203cca2ecb00b9a030589c3e4a9c002090589c3e4a9c019011de38bc1a38b9120c20103f8f1b3b88a90b50ddf1446ebd3d5d2dab9f959a3044c8ef89d9880020104f6b00d023002054c8ef89d9880050109c1eefefac480070e03bafcf8019101000adc0609c6f8c2d987a026cf0e0ff9c79aaad115860701eec1e8bdb29534fe0302d790f1d494d9f169f501308c8dccbbc39fa969fc0514a194ec9181f16ae5030af3c4dac5a358c5020ff9c79aaad115bd010589cee2e08017f60101f6050a01f6070d01a2b29dfbb29504cc022ed8d0ba9434d51900133101eec1e8bdb29525a0032688d8c009cb010009ca010009c9012eb2c7e480020901a2e0d0c3948128da0101a2e0d0c3948104ca0114a194ec9181c104cb0801a2e0d0c3948104cd0101eef09b85948128cf012eb2c788b41ff80714a194ec9181e535e40303c8e88aa066010033e50101eef0c18dea9717d7022ed8d0b8a61ffa1501eef09b85948b0bfd310af3c4dac5d9339c1803f8f1b3b7dd9bf369870301eef09b85948b57a9022eb2c7e480180126b4fa8c08c1012ed8d0b9fc32fd0926b4fa8c08b70703cca2ecb008b001058d8ccc99f032ec012ed8cfd6b429d2022ed8cf87d439850303cca2ecb008a901058d8ccc99f032e50103c8e7f0b032e4012ed8cf87d4408b0201a2b29dfbb1fd27bf012ed8fc80d81de501058d9081b1901de70e01a2b29dfbb1fd03fe08149c8ba8ace3f536e3020589c3e4a9c01e011dde81fdb9ebd123cb0903f8a5a4bfc0d2b50c8c0d03f8a5a4bfc0d285518c0346e291e6d0a596a566fe0303f8a5a4bfc0d2b55aff024c8ef89d9880020104f6b00d023002054c8ef89d9880050109c1eefefac480070330070509c1eefefac480020803bafcf802c501001b94010ba6eac9b111fa0109c783e5949df6040c04f68015870126b4fec21bc40203c8f2f9c01584010aefffb2ad8507bf0f0aefffb2ad8507b0011dde85c9e1c2cf3ed00103f8a5d3988f86e33eeb07
            else
              if index < 12 then
                0xdac5a340de0203c8e88aa06101003bc9010ff9c79a9f811af20103bafcb42d82010aeffbf7b18104e1094cbdfd89e6943bbd1001a2b29ea7d6a51ad70201eef09b85948b04011de38bc19e89dd0a0146ebd3d5cf9acad370b60a1de38bc19e89dd0b280ffd9082a9a1649d010aeffbf7b1891aa00101eef09b85948759e10201eef09b8594997086051de38bc19e8aa76fce0103f8f1b3b7dd9bf371b30301eef09b85948b65d4022eb2c7e480300101eec1e8bdb08d1a9109508201c00101a1e0c289d1eaf463cc0446e296f097b4bca5421246e291e6d3db9ca50182dd1003c8e7f0b019e10109c78098f1b1f03ab60109c1f6d58d88b03ab50109c1f6d8c884807cd40116dfc68cdcbfa3f848f9034c8ef89d9880040109c1eefefac480080216dfc68cdcbfa3f2499b0216dfc68cdcbfa3f849870516dfc68cdcbfa3f249b70301a2e0d0c395fd2f810101eec28ef2aa8103bd011dde85c9dccdc119cb0803f8f1b3dde6c2f548940501a2e0d0c395fd0be20101a2b29ea7d68d19bd01308c8dccbbc394b7639306308c8dccbbc39481638d09308c8dccbbc3acd563810a1de38bc19e8aaf62f80703f8f1b3b7ddeafb79b1010c050e2eb2c7e4802c010589c3e4a9c001920101eec1e8e9d68d198b051de38bc19e95b963d20201eef09b85968d6eed0109c6f8c2d491fc01af0446ebd3d5cf9fbf8164830703f8f1b3b7ddea9f64810603f8f1b3b7dde9bd63eb0d46ebd3d5cf9fb9b163e40146ebd3d5cf9fb9b163e0041de38bc19e95912e94011dde81fdb9e0b118df0104f7802aed02149c8babe7d48102cd1102d6c4e382809db118cb151de38bc19e94e10188ec0103f8f1b3b7dde99963e110149c8babe7d5c118a50103f8f1b3b7ddea8557e5021de38bc19e96ad6fb20246ebd3d5cf9fdaa56dd50946ebd3d5cf9aefd96ab91e0589c3e4a9c0170109c1eefefae8b038030589c3d9abae06070589c3d9abae030d03c8e7f0b210010589c3e4a9c0080b09c1eefefac480020809c1eefefac48001054cbdaae3c9f406014c8ef89d9880050109c1eefefac4800b012eb2c6b1f4030b0589c3d9abac040209c1eefefac48001050017b3014cbdaae3ca9009012eb2c6b29008020589c3d9ac980b012eb2c6b1f017ae014c8ef89d98800403058d8cc19c98250316dfcb92d7b0c0801b840109c6fc8bbbe0981401058d8cc19c9813024c8ef89d988006012688d48017a2012ed8cf85f017a1050589c3d9ac98010401a1e0c1e3c8c0801af5014cbdaae3ca9007014c8ef89d9880060116e987f892d2a7c037eb012eb2c6b290040516dfc68993d7e3c037e50409c1eefefac48001030589c3d9ac98050109c1eefefac48002092ca6a06f010581a001af020baaa5c5f91ad80101a2b29dfbb0a516fa0226b4fa800d910103cca2eca444ce03
              else
                0x63082cbd684f09d9302860b360281416692070d3601c83e36087104023126b6aea006e201268a888006e10103c8f2f9c00997022cf5800e014ee00d0104f68001a8022ca6a00e010baaa5c5f92dfc0207ddfcc5c106d40207ddf7cff52e9f0203c8f7fae02f0203c8f384e00a9a020baaa5c5f92de50204f68002aa0203bafcf827010aefffadc2d90de90204f680100303bafcb80c050aefffb2ad891dbc020ff9cad59bb9029b020ff9c79aaad92eab020ff9c79a9fb107a7080589c7a4a7f865e80601a2b29ea8a6df09ad0201a2b29ea7d6a51da60201eec28ec6869502850201eec1e8be80f52ecb0303c8e88aa005010af3c4dac5a10f830101a2e0d0c3948941ea0201eef09b85948941e4024c8ff0f6fa8c270203c8e88aa01401003dec010ff9c79a9f811d950409c1faa1aff4b62c0501eef09b8594875cb3041de38bc19e8aa772ac0103f8f1b3b7dd9bf3748b0301eef09b85948b6689022eb2c7e48002050589c3e4a9c0020103f8a5a4bfecf89141d00b0589c3e4a9c023011dde81fdbee1d132a4011dde81fdb9e0b11cef0146e291e6d3dff5f102901046e291e6d3e0929573e1114c8ef89d9880020104f6b00f023002054c8ef89d9880060109c1eefefac480090430070609c1eefefac480010703ccae81d806990103c8f384e00698012eb3a9b6e20af60203bafcf80190010192d1d5d8cf2ea6020192abcd81f11cb0010589cba7e4b243b2020ffd9082a9d92eab0309c1f6d58d888012bf02058d948feed03cfa014c8fcac280884ab50209c1f6d58d888012ba0101a1e0c1e3c8c08012b9024cbdfd89e4803cf4014c8fcaeea6803cf30109c1f6d58d88a44acd030192d281fec131cd010ffd93bda5a131cc020192abf9a6811c960103c8e7f0e02e9f011de38bc19e95c12e9e0100510246ebd8df92f8ca8101040589c3d9c1e82e960146ebd3d5cf9fcbe92e95013848060ffd93bda5a364a0020ff9c79aaaa11cb4010ffd9082a9d105f301308c8dd087eb9ee507bf074cbdfd89e6943cd014188c080504141c01a2b29ea7d6a51bc5090bb8018b900701f002130ffd9082a9d52ec90101eef09b8596952fa7032688d8c010010192abcd80811b9d014c8fcaeea68e49de0103c8e7f0b6018d030aeffbf7b1891b98020ff9c79a9f831b02001b9401058d948feea03be9010589cba7e4b03be8010589cba7e48042a4014c8fcac2808a42cf030589cba7e48011a601058d948feea03be2010589cba7e4803be1010589cba7e4804a9f014c8fcac2808a4af2020ff9c79f95811b87020ffd9082a9a340c3020192abf9f4e104f4010ff9cada91891b82020aeffbf2bb811b800101eef09b8595ff64c5020ffd9082a9a340a00101eef09b85948940b103649eacf0c10d9e0163f8a4e6e11af801649eacf0c13feb010af3c4
      else
        if index < 20 then
          if index < 16 then
            if index < 14 then
              0x1f00a040ba2031200260101f009020ba203470aeffbe880c5038d083025083205107ca226020ba6252f0aeffbe880bf13990503c8e7f08005080190200f0589c3d9a0860b1001a2b29d9defa512f00f0e018d0101a2b29d9defa512e301149c8ba18ac0a512e60102d6c4e28cabccb112e30102b201a602149c8ba18ac28912dd0d3082cbd684f2ebd112d40104ba019678362a0336440236460201901cd30c149c8ba18ac0a511e42a02d6c4e28cabd9c111af2402900608029002070c98010c01a2b29d9deea51b0201a2b29d9deea5300201a2b29d9deea504890463f8a2f1970bfe01360a0201a2b29d9dee8f02cf0902d6c4e28caba08502c5090aeffbe880a90e0307ddf7b79103ed1e63f8a2efa303cf130ba60a020ba6091b07ddf7b791039f0263f8a2efa3039d0a0aeffbe880a9039303000b896c000a9d580e0251149c8ba18abab54201023f016e2c013082cbd684f0a7d70302149c8ba18abac12b02083a010498272f149c8ba18abba50b01149c8ba18abba50e04149c8ba18abba50d0e149c8ba18abba505073082cbd684f0c0b1012c07ddf7b79107f7080407020e031402d6c4e28cab9cb703160001dd01ac03e6291c01900c8a6b361d030413020e06010e0b03361b0336190636152e0001e1018604040a040afa020aeffbe880a50cbc028d08807c0d2fae705808802410281d04019c1b06040f01042302021b0104271304150a040c302ca6840a010c1a020e0805040d1f040c2102d6c4e28cab9ca501ee0c02d6c4e28cab9c8f05851b01a2b29d9dee8301d101c3149c8ba18aba8701db1202d6c4e28cab9c8d039d0102d6c4e28cab9c8f0399013082cbd684f09cbb039d2b02d6c4e28cab9c9308ba2604062604079e063082cbd684f09d8308992603bafc840920000b063082cbd684f09dc104c03401a2b29d9dee8107fa093082cbd684f09dc104f60c0c0b070c0a0e149c8ba18aba8303043082cbd684f09c8d010502d6c4e28cab9ca102013082cbd684f09cf9030701a2b29d9dee8101b90101a2b29d9dee8101ee01149c8ba18aba89028e019d3082cbd684f09dbb03c81c1a018c03149c8ba18aba81080102d6c4e28cab9c810c0e3082cbd684f09c8101053082cbd684f09c8101053c64023082cbd684f09c8101040f885d060aeffbe880a1562f0001f71d149c8ba18aba85018a01149c8ba18abb9d791802d6c4e28cab9c81070302d6c4e28cab9c8105013082cbd684f09c8105013082cbd684f09c81050e040a053082cbd684f09c81013b01a2b29d9deecb68101c1b18040654241c0402d6c4e28cab9c89038c1104840487160202da0104049b0b02d6c4e28cab9c9704a502019c03c20601a6f003fe140c04db043802f50703c8e7f08405060589c3d9a0b4031d3003a601a6360395513602e16f01920288
            else
              if index < 15 then
                0x2c1010e4a032cb1d602070e47032cb1d604022cb1d603080cd4620c019003c8320bd603133801d72e01f6070a2ca6b0090101f02a0430150801f2040501f2120530081d4001c0010ba03a024ee6390a02b001ad030ba032020dce01aa0403be93ae2e044ee62b120dce0191094ee617025ca80188200bd605170ac0ec050201f2151c0ba6204401fc091602900102029001070589cba7e4800d960209c1f6d58d8df00390020589cba7e4b00d92044eec030104f6b6030c3005020d95a002fa0916dfc68993e2aab8030216dfc68993e0c1e002ef0803bb96a00cec230c980103029002030c9801084ee6041f4ee6061b2eb3a8e8a40c810403c8f2f9c80bfd022dbac002e70403c4a6b002e40d4c8fcac281e202ff020589cba7e4b00be8014c8fcac289b00be704000d1a4c8fcac287c00bc90109c1f6d58dcbc00bc8040802ae012eb3a8e8800bc33609c1f6d58d8ce007be020589cba7e4b00b8b014c8fcac289b00b8a0816dfc68993e5a88008a90a00340e09c1f6d58dc9d004e90101a1e0c1e3cc8bb0089a050006ad083806a40902900204029002060c98013e000a8a290589cba7e4b003e1014c8fcac2829409e00209c1f6d58dadc003de0101a1e0c1e3cacc9007aa3801a1e0c1e3cc8bb007b403360826000c1b3680673d2dda86063501a1e0c1e3cc8bb006a40c09c1f6d58dbe8006ae2801a1e0c1e3cc8bb00690050007b61e00755a4c8fcac2829406be053c0b064c8fcac286d404f92e09c1f6d58dc5c006850101a1e0c1e3cc8bb00592054ee0150e001b0438160e03bb83840106361f0901fc010634050101fc020701fc012d0002c107360d310282063c36094104041d0001d5010410020e070436180436154501a1e0c1e3c995e4020116dfc68993dcbec0020416dfc68993dcbec0014609c1f6d58db2b001ff01d70ba23a2109c1f6d58db0c01f2504060e03bb96a02caa0107cef9c508e40107cef9c510c31236082036081063f8a2efa11081023082cbd684f4b8810805000ffa070aeffbe880a10ff31909a001d51536060236052b0003d808000f9001000f8f030005040003a82e300d0530090630040d0001aa0163f8a2efa10ec10d0ba2030b0aeffbe880a10ea904040c08360f5a040f0a3617222003870101a2b29d9dee810d961e63f8a2efa10cf80e0ba2030d000cdd270aeffbe880a10cb608302f237ca221020ba6202a538a8cf10c8601880010bd342001b6200601ec0d7d9401c21d0cd46b060bc45d06042a020e140836018c0236018e0b36018d023601a1160bd616060bd6080301fc0f010bd612019e02900208029003080c98012d00322d3608019a3606570aeffbe880c502dc250aeffbe880c504f5030c540504340701924e04364c020429100e241f3ad00d2f0002ad0101f6090601f607080bc00106
              else
                0x16dfc68993dca2d42c2301a1e0c1e3c8c080010302d0058b054c8fcac280801d0754058804038005850907f004fc0c09c1f6d58d8880060109c1f6d58d8880080101a1e0c1e3c8c0800a0b0582d4140216dfc68993d7a080010316dfc68993d7a080010516dfc68993d7a080020416dfc68993d7a080010901a1e0c1e3c8c080020901a1e0c1e3c8c080030116e987f88ec9a5f80e0301a1e0c1e3c8c080030116dfc68993d7a080040109c1eefaf285f8090409c1eefaf285f2370309c1f6d58d88802e2c4c8ef7e8ba8c0d0109c1eefaf285f6120901a1e0c1e3c8c080030116dfc68993d7a080080b16dfc68993d7a08002070203e70104048f0301f006020ba2020c16dfc68993d7a080010801a1e0c1e3c8c080040101a1e0c1e3c8c080050116dfc68993d7a08006010ba00f020ba011020ba0040316dfc68993d7a08001030ba00a0416dfc68993d7a080010416dfc68993d7a08001064c8fcac2808039014c8fcac280805a014c8fcac280806c0109c1f6d58d888003a803058d8cc190b201b50303c8e7f0b20397310ba00d0201f006020ba202100ba0031f0403ee450589c3d9a08001c520007f010001a00516dfc68993d7a0b603de019238744909c1f6d58d888011120ba00d0201a1e0c1e3c8c080040101a1e0c1e3c8c080070116dfc68993d7a080080103c8e7fba0060e01a1e0c1e3cb88c4070102c8c4060114b3fc120201a1e0c1e3c8c0800b0416dfc68993ebd3fe010614b3fc090216dfc68993d7a080010516dfc68993d7a080020716dfc68993d7a080010516dfc68993d7a080010216dfc68993d7a080010401a1e0c1e3c8c080161c16dfc68993d7a080010409c1f6d58d88803c3d16dfc68993d7a0b40901340801340b0201a1e0c1e3c8c080040116dfc68993d7a080070116dfc68993d7a0b4050134090716dfc68993d7a080020116dfc68993dc96fa4c05042e06043b0601a1e0c1e3c8c080060101a1e0c1e3c8c0800d0101a1e0c1e3c8c080140116dfc68993d7a0801e0103c8e7f084140104340403c8e7f0841301041a0503c8e7f0840205021d0104320e16dfc68993d7a080010301a1e0c1e3c8c0800b0904f7860d03041b0416dfc68993d7a080030116dfc68993d7a080060816dfc68993d7a080080916dfc68993d7a080020d4ee011890204f6f8030162bd9111860104f6863db00203c8f2f9c001fc0103c8f2f9c005fb012eb3a8e8a41180042caac005f60109c1f6d58d918005e2032eb3a8e8a410f804268a888006b0014c8fcac2808005ed0109c1f6d58dcbc010f20309c1f6d58dc9d003c6020589cba7e48005e7010589cba7e4800cb5014c8fcac289b010eb0309c1f6d58dc9d003cf020589cba7e48005e0010589cba7e4800cb5014c8fcac289b010e40503c8f2f9c001d90303c8f2f9c603c502
          else
            if index < 18 then
              if index < 17 then
                0x16dfc68993dc96b016de0309c1f6d58d93a01490190ba20b202eb3a8e88036012eb3a8e88055012eb3a8e88002cb010589cba7e4800acb0109c1f2c3da81800fbb0401f6070409c1eefaf286820edc0803c8ece6a00fd10316dfc68993dc968610d90801f01102300a0201f204010ba60e040ba60b1204f6ca0cc80303c8ece6b60d022ca6800cb20103bafc820cc5140c0aca01300d9d0216e98d859b8ab5f604094cbdfdb5a9a25f192eb2c783a00e9c0109c1eefaf285c00ec40209c1eefaf285c00ec91204f6b003e30509c1eefaf285c60aab0d2eb2c783a00dfb012689a38403d30509c1eefaf285c00eaa1009c78098ebb8a419644c8ef7e8ba80098b102eb2c783a20cf9010589c3deb0a60d911809c1eefaf286820d921f14b4820f801e16e987fbd7b68c820aaf054cbdfdb5a9a201ca0f14b4820ed41501a1e0c1e3c8c080033f02c8c40e820114b4820e8613041205040205040a0404080d0bc0060b16e98d859b8fac8409850416e98d859b8ab5f6030209c783e58ea59008022488054d0002ae0607d005f70603c8ece6b002a22003c8fca4a00e91181c150a6e0c04040a03040e0904061b0c0d03040501a4041707180ca402041c0b0ba4180204170904140b040b340397ac3b2e3ad00531003c7802c8c40888120409ec1104f6ce06f00301a0040704f6f00cad034ef609fd3702c8c407a70114b3fc07ca1b2eb3a8e8804f300c0e05320c0601f60f15300386022eb3a8e880262703c8e7fc9804f00201f6090201a1e0c1e3c8c080030409c1eefaf2868203ad070589cba7e4801a014c8fcac2808045154c8ef7e8bc8203bc024c8ef7e8bc8203e30303c8e7f0b00a0101f023063014090ba604020ba6160a0ba402104c8fcac28080060104f6d203a70801a1e0c1e3c8c080030109c6fc87b3a1cc04950701f015010ba0200209c1f6d58d8880050109c1f6d58d8880090101a1e0c1e3c8c0800e012688d5f009010ba01c0501f011060ba2060416dfc68993d7a080020401a1e0c1e3c8c080030816dfc68993d7a08001050589cba7e480019c0b001d060055280c10030407020e022f45e004af0103e5d004af1f0ba00a050ba0060b09c1eefaf291a20187074c8fcac28080150b0ba6080b0ba0120209c1f6d58d8880060101a1e0c1e3c8c080080401f0070501a1e0c1e3c8c080020a09c1f6d58d93a416010ba4150101a1e0c289d1e2ec420116dfc68cdcc486b04a012689a2ec400103c8ece6b0480404f6b0500309c1f6d58d88802d1f2689a2ec1b0103c8ece6b0220404f6b02b0416dfc68993dc96b6110103c8ece6b6120116dfc68993dc96b61b060ba01b0301a1e0c1e3c8c080040101a1e0c1e3c8c0800c0116dfc68993d7a0800e090ba0080601a1e0c1e3c8c080030a16dfc68993d7a08001060589cba7e4806647
              else
                0xc6ff9210070589c3de97f65f0a0589c3de97f6611709c1eefae7cb9605212eb2c6b0800c5403bafcb202b40103c8f2f9c001ac6d09c1f2c3e8d8c00ee02309c6f8bec0eb9614e00c0589c3d9a1f0060401f0070d09c1f6d58d8880020336080209c1eefaf3f1e219d80109c1eefae7d0b203da0316dfc68993d7a08001070589cba7e4803e3f09c1f6d58d888002030589c3deaccc16d3010589c3deb29018cc0709c1f6d58d888014030589c3deada216d3010589c3deb29218da0809c1eefaf0e9fe16d2024c8ef7e8c5a418d107040f0301a1e0c1e3c8c080040101a1e0c1e3c8c080070116dfc68993d7a080090103c8e7f084060404080716dfc68993d7a080010703c8e7fbac02de062eb2c6ff9004b0022eb3a8e88012012eb3a8e88033010589cba7e48002ca060589c3de97f604b2084c8ef7e791c004b30316e987f88ebeeb9602064cbdfd88ff920a0c09c78098eb9ff4020309c78098eb9ff4020b03c8e7fbac02f04b4c8ef7e791c003d4014c8ef7e791c003d70109c1eefae7cbda03d80709c783e58e8bf4024d09c1eefae7cc9403a0060589c3de97f603972109c1eefae7cc9403874f4c8ef7e791c002ce0301a1e0c1e3c8c080030a4c8fcac2808010110589c3de97f602c8020589cba7e480391f4c8ef7e8a3c00698060589c3deacc006b6024c8ef7e8a3c006b5014c8ef7e8bbf006ba054c8ef7e8a3e407c40509c1eefaf0e99007c00809c1f6d58d888002030fb015b50316dfc68993d7a080010509c1f6d58d8880110616e987f88ebeeb94010216e987f88ec888b415cd0104f68015cc0709c1eefae7cb960d0216dfc68993d7a080010616dfc68993d7a080051f01a1e0c1e3c8c08001494c8fcac2808015014c8fcac28080200109c1f6d58d8880681736060c09c6f8bec1988c0fa70809c1eefae7f8800fb13109c1eefae7f88c0ef30401900fca0901a1e0c1e3c8c080010501a1e0c1e3c8c0800a0d16dfc68993d7a0800205300e0209c1f6d58d8880050101a1e0c1e3c8c080060816dfc68993d7a080010609c1eefae7ced00fad0121e80f8a0301a2acd0dbafd1d60fa80101a1e0c1e3c8c3e00efe0101a1e0c1e3c8c080070116dfc68993d7a0800a014c8ef7e791d60fa40103e00efa03300a0209c1f2c3cfbed00f9d0103c8e891e00ef30309c1eefae7cce00f9c0116c80ef90116dfc68993d7a08002084c8ef7e8ba8011a50c4c8ef7e8bbf012e60109c1eefaf290e012ec04300e890109c1f6d58d8880040101a1e0c1e3c8c080050916dfc68993d7a08001050589cba7e480070801a1e0c1e3c8c080030404f6a012ad0301a1e0c1e3c8c080030116dfc68993d7a080050301a1e0c1e3c8c080030116dfc68993d7a080030404f682139e184c8fcac2808001b00b0ba21b0d058d90819ca804d07e0ba01221
            else
              if index < 19 then
                0xdec5ac020309c1eefafbaff0010a09c1eefafbaff0012a2eb2c786e0040e0589c3dec5ac02054c8ef7e9cec0010e4c8ef7e9cec0040109c1eefafbaff2080409c1eefafbaff013182688d5f844bb0103c8e7fbc444ba0103c8e7fcd41b99012eb2c787e01f8f0403c8f2f9c0019d0216dfc68993d7ceb42f0301a1e0c1e3c8c8c4018d0116dfc68993d7d680018d0201a1e0c1e3c8c98002dc096001af0a09c1f6d58d89b402dd0309c1f6d58d8880069b1909c1f6d58d88d401c30301a1e0c1e3c8c98601cb1c01f0041e0e042a4c8fcac2808e040109c1f6d58d88b60d0609c1f6d58d88b618023401940c01a1e0c1e3c8c7c8120816dfc68993d7b2e001983a0004c42536121a0c9801190ba2061901a1e0c1e3c8c4c0170304080216dfc68993d7bc92110f0ba60508301c0630190501f2181203e88003080ba4021f36080416dfc68993d7c5c061090008b3221b8011c21201a1e0c1e3c8c4c04a2201f0030f0002811209c1f6d58d888810f00a16dfc68993d7bbbc0a28268a8880078a0103c8f2f9c01a900c0001b012268a8880019e2d0071185ac006c61905d21b910105d203c21330170e0da015aa01101490160695e815921d08d3980deb2902bee004895707b8840cef1a0013010589c3e3dbe005d3302eb2c6b0c201f72e3005230abbe003c81118b00498020004a01e000ae80518b00b9f05000bb7018e020baf3b0fb1ba109d5a0589c3dcb7ae2e57018038010fbd802e1e04982a3a0007881f08800d1007c004c54104f686023503c8e7f0800b9a030589c3d9a0b80b961902c8c033100602ae014202bd1b2eb2c6b08c0daf0901a0093e01a1e0f0968ef0a410a101d60c13670589c3d9a1a402857f01a2acd0dbb297e019a40e04180100461b04303704080404052e16dfcb92d7b0c980098f15040a100e04b50a383622088026226003fb09019003f21b100bed5d040d0100170f040d1104060b1c040103e0088f1404f68605130e090504081536091b0e6b374ee6035400058f2f0405110294080102842003040f06361d1a07c80905029001020290015f006d5d04e006d0037806d4033f8806df037a06db0104e006dc2004fcd009cd4001f60440038025050589c3d9a080020b1c1c01002502040a0504060c09c1eefaf2d4d016fd0d040801ce04f686020e01a016240589c3ded28014f60201a00614088c03220589c3de968017030589c3de968004020589c3de968003090589c3de96800b0c04f6800d0104f6800e3503c8f2f9c003a80609c1eefae7cae605103605174c8ef7e791b2371c09c1eefae7cc9445134c8ef7e791a60a4d4c8ef7e791c0020509c1eefae7cbd802080589c3de9880201c09c1eefae7d3e00c0e4c8ef7e792dc020409c1eefae7d1d8010603bafcb21c1d0589c3de97f63f0303c8e7fbac21022eb2
              else
                0x14c8ef7e7aee41db7032eb2c780c41f860201f02e020589c3deb5f622e7050ba62b023012044c8ef7e8dbf022de054c8ef7eba2a022ec0409c1eefafa85dc22d72e000794020589c3de9d841bb40a03c8e7fbc459f4012eb2c780c41ec6040ba61902300e272688d69025e50103c8e7fca425f30236081e0006b90101f606104c8ef7e7bc801acf1132050c03a9e805be482eb2c7848058af1b605894302eb2c785f221e31b03c8e7fbc457c93f03c8e7fbc4578a074cbdaaaddee419d1032ed8cfd4c41abe02058d8cc6bcb01ab702360c02360b0809c6f8bedd91a01aaa2c0589c3d9a1800a93020ba605040589c3d9ad800a8d0e0e030c2ed8cfd4941bc2022eb2c787e020940209c1eefb8dde8020d8190c22020e05020e0a010e102c4c8ef7eba2a020b41d03c8e7fbc455bb104c8ef7ebbae001840e0e0703360f192396b003072396b003270003a43a0589c3ded0d002142eb2c780a05485102453f50d001a01001d0404051b1c2b1a05d053ae13040508040a0604062916e98d81d2bea6a02bbb2109c1eefb8ddda0229c0a4c8ef7eba28022a3040e260a09c1eefb8ddda0229b110589c3dec190529a014c8ef7eba28022910701eca05292010cd42d050cd42c030589c3de9fb052890216c05287010cd42803305283020c5281020c51ff04362f021851f91d6051dc016051db0103e051da054c8ef7e7cda016bf0409c1eefb8dddd821fe1002900204029002090c9801170589c3ded7d022a30201a2acd0dbb0fdec099d2009c1eefb8899d0228a044c8ef7eba28822870609c1eefb8dddc0228711041301002c0136070f09c1eefb8ddda02297090415140c1102361002360f171c090309c1eefb8de1802a8c1b09c1eefb8ddda021ed0303c8e7fcd421a502184ff4010589c3deb0a020c3014c8ef7e9b5e021ab0c4c8ef7eba28021f8212eb2c783a020a0050589c3dec1904fc0014c8ef7eba28021de132396b003080e0197146e01c506029a01cc0736110204082e0002d7224c8ef7e7b59012b81f4c8ef7eba28021c02665b22f0a4c8ef7eba28026be160ba60e034f800c1f0e0d0b040b1d4ee0053a2eb2c785c04cc8014ee204020ba0070e2688d5f84cb70103c8e7fcd420f70a0c9801060015043810050003d9013605190803c0612688d69a05c81d2688d69a05bb0103c8e7fcc005cf012eb2c784ee212309c1eefaf6b8b6020f0418122eb2c787b01f95010589c3dec8d01f970c0408220589c3deccb02183014c8ef7eba2802189104ee60a024ee609102eb2c6ffe00bf00803c8e7f080040d0589c3d9a086080d1c3401005602040a020e040136130436101c09c1eefb8ddda020ee1b09c1eefb88e7a020da03041d01040319301604360d1409c1eefb8f8680039e01830047d20a01c047c801c104041116c045f6460589c3
        else
          if index < 23 then
            if index < 21 then
              0xf30c364102000df8030c3f050bd6070262380605d440020688140e03f0330702802c19380db7040ba6041d30250230110301f04e0701f209040ba647020ae8a2460401f228010ba642020bac0f01002504300f2d0ba621550db7b00e8c1c0db7b00df70d22e00dec03239c10c30d36090236083d01901cc60709b01cbf0138a01cbe5108570b2688d480050b2eb2c6b08609250880400536070236060c241b9f1c302c1002c2840bce0302c4a40ea91707c01ad9051990e00e8604038fb214c3022d801ace0e0001a20336364007c80f0a300d0930052604101132a03e090c085b0008eb010008ea1a0ba007123609023608100009c2350007f7252ca8b222102ca89001190007a92b600b82010016e01701f9d4190c2ca69403123633043630400590d00b060582b843012cfad0450205f00b1b2fa25c010e440602c89859014f90019c022fced801a20901f00c020009cf0101f00e0601f0150255e405c7182ca6b606032ca6b6040d4ee65e0a4ee65a152ca7b64725059ec004d70455e406fd1822c7c81c0a22c7c8140a301b0619deb006c80a300c0930050e0002e5050fa0018b023601910614bfba5206045a22360182180cd47416028fc196140b0bd6132601cbf40142029003100290030b0c98060c2cf596040a50f003062cf9a0010505829803052cf9a001072688d48008042dda8001050589c3d9a08c07020590a004092eb2c6b0860b072dda8001062dda8002012dda800256363102019409a40105dc09a60701fc09010bd60b0d01902002019229040bd2022802bb8008d9030589c3d9a0800a020589c3d9a0800902029001040589c3d9a08007050c9801040589c3d9a080092b0ba20328040c08360e15000903380517000c03380801850bd6041e01b6a58201fc0601b6a99a01f71814abc003ca12180d924e000cc40d01f036023202254ee627025a800c8e180ba00bf61e08051708800b1d38142203e690045309f209013ad0120a3ad00a01bb01d23a0101d23c0108803e511805e23c01f6042b040d05361e270589c3d9a0800321341a393642010290420502843e03029425080e23450290010302900102029001070c02c4023602c41803bafc84080c0589c3d9abd007120401a2150589c3d9a0a2018a0a2688d48e030703c8e7f0b40216028220020be2241036039d0204690d0290039e010cd403a0050ce04d050cd40399110cd4038d3201dc1b0108ac1d200bd623100bd216200bd20101f609f21f013ad01f3c0290020402900501029003010c9804070c980204029003072ca68035020c9801020c98010702900204029010110c9801020c9804010c980107029003100c980a1103c08ca416ad0104f68416ac012ca68c1ba70203bb96a016a90103bafcb622bc012688d68422cc020589c3de9d841c891003c8e7fbb41f80
            else
              if index < 22 then
                0x820101eeefcb83d9e116811d0589c3d9a08c010b01eeefcb83d9e115d9034815d6012eb2c6b1fc010546ebc9909afb9a8105fe030589c3d9abd0010246ebc99097c09e8105fa050401c3111de38485cde5a106860d03f8f0d2df91a48115a8061de38485cde5a105fd0f03f8f0d2df91a48105f3080589c3d9acd601dc201de38485ba8da114eb011de38485cde5a105ac0103f8f0d2df91a48105e0072eb2c6bbd00f0146ebc9909afb9cd70695040589c3d9f0e20c150be202840246ebc9909afb9ab705fb1a03f8f0d2df91a48105b70303f8f0d2dee4fe8105b20146ebc9909afb9a8105b52801fc240301fc2d1001fc265300235d1de38485ba8da112bd0103f8f0d2df91a481048d0f18cedca0214e2ca68003152688d48006f3062eb2c6b0b806ec08018001a6300784780b2fae0a1d6007e55603bafc80030b0407b92702d601900236018f020ba4040b046701ae3607160baaa5b7852a010baaa5b785360103f8f1b38ae3c29106832e0589c3d9a08603080ffd8ffc97d10b0c36100303f8f1b38ae3c281030146ebd3d1bacdc281070646ebd3d1bacdc281030846ebd3d1bacdc28101372ca680120d03bafc8609280c01ad02047d010e01800b0e01835636671d042d1801fc063f0290010302900205029002072ca680140103bafc80551403bafc8048050589c3d9abc00c0203f8f1b38bc1849303fc1603bafc8054080ba6072c46ebd3d1c1f4d6d103b70203f8f1b38bc1d2ef03b3250589c3d9a0b0332b1de38bbd95cb8106cf011de38bbd95cb8907e70103f8f1b38bc1849b07ea0203f8f1b38bc1848b06da180589c3d9a0b201220589c3d9a0c204ad4904f68e015907f0276e0ba2051b1de38bbd95cb856f0103f8f1b38bc184a57d3a2ca6860a3803bafc80040203bafc80030c03c8e7f0b408040589c3d9abd60e14038001ad420c02c7013002e6022867093a907b06286101019c682d0c039e0203bafc8605113603970830038a0c0c038a0136038b0e3603850704028b073603830b3602fb0c30070a0c02f8113602ee063602ee021de38f85fdbb8762021de38bbd95cb836c02040282426801a10104f6b4031a3602ab0a46ebd3d1c1f4d68d0195013602a10303f8f1b38bc1849b01960203f8f1b38bc1848b070146ebd3d1c1efe09d0b0746ebd3d1c1efe09d09490401830f0001a0180401931a46ebd3d1c1efe1a3019104340401340a0202019102340203340401340604340301964f8001d3012eb2f3abe41905002a0103bb87d6018302402a070dce21024ee606025ca81e0909c1f2c3dfdc80010309c1f2c3dfdc8001040589c799bac002010589c3d9a086060409c1f2c3dfdc80021304f686070204f68606190589c799b7c04b66360b023403130ba01fef0204f6f81fed010001fe120001ec010005960b038bd014
              else
                0xa002010590a410020411020590a4060104050453a002030409030590a0026503bafcf8752d2ca686030b02081f03bafc86190204f6800b022ca6801b0203bafc860d0203bafc86180c03bafc860f01c64fbbf001a810088da001a2231ea0a27f1846ebb4e688c5e6b3019601b703bafc820b022ca68004104ee0080f2ca68607323b841b04060901120c1011e006392ca680420103bafc8645032ca682310103bafc86480204f6800f052ca6822d0103bafc86440204f680162d03bafc86232900049a01300499012eb2c6ff9604022eb2c6ff96030703bafcb204080589c3de97f607020589c3de97f6060b2688d690080103c8e882f8490a16ea3f1303c8e7fc9808012eb2c9c6a84d022eb2c9c5f851062eb2c783a001062eb2c783a006012eb2c783a003012eb2c783a006010589c3deb0a006070589c3deb0a0011b04f686050304f686031504f6820f162eb2c7e48602062688d8c0102604f68018094ee4080104f680100204f682061207ffe0098d010589c3e4a9c602052688d8c0080103c8e88aa0200604231b03c8e88aa008092eb2c7e48005012eb2c7e48002010589c3e4a9c005070589c3e4a9c001082eb2c7e48005010589c3e4a9c008090589c3e4a9c003010589c3e4a9c0010a02d005de1a3b89c005c22830170801f208050ba617040ba614043bf06406039fa86012019c06935b05f1868005e63201f0020a0ba6080701b6d9f412100bb27c012cabd405a00503bb9ed805ac0700068b010fb0068a1503bbcb96040804f890030703bbcfa001032cb298030403bbcfa001072d820383020589c3d9a08c08022cc0a0050e03bcb08001040589c3d9a0a001020589c3d9a0a0015103c8e7f080070245c2e43f102eb2c6b08019020589c3d9a0861b0a0589c3d9a086131f2688d480080203bafc86041303c8e7f08029052eb2c6b086282f0589c3d9a0a002010589c3d9a0a00208363a02019401cd026e120301fc0e010bd6100205dc01c9180bd2021101cbf4010201cbf4010201cbf4010409b001af0738a001aa10029005080c980103029001030290040303bafc8004020c9802040290040303bafc840d020c98010203bafc8004060c98044d04110201fc1303362a0f0e020a34011b0290010202900102029002333ad0061003bafc86054136330c0bd4060201fc0c010bd6114003bafc80050f0032010001f2050ba609020ba608020ba6070e01b45f01078401be021de38485ababa101d81303f8f0d2df91a48107cb08069fa005a4034ee6040204c4f1c8059e2211a00a810940cd8409f50604f18bc009f00a03f8f0d2df91a58106f40a46ebd2f4d38bb8e1011b46ebc9909afb9a8105cc2a03f8f0d2dcaefb85401146ebc9909afba185069603040c020e0502360f04360c1846ebc99084e89a811687050ffd88da88d116
          else
            if index < 25 then
              if index < 24 then
                0xb8ede91702f54d0610a0ba0030f0589c3d9a0800d0b0589c3d9a080080f0589c3d9a0b0040f0c947001538001ee02058fa801ee042eb2c6b08002032cf9a0010a1de2ffec9aa48111011ae2aa0193060581ac010b0bd209011de2ffec9aa481020546ebc3a5bafad081010603f8f09ceaf2e881030103f8f09ceaf2e881050146ebc3a5bafad081060770420b50f00b0c058298010205829801030582980301058298010550f0010350f00103058298020702845c010cd45c030e030171cc94018203185701028c56041de2ffec9aa481020446ebc3a5bafad081010401fc050346ebc3a5bafad081010346ebc3a5bafad081030246ebc3a5bafad081030803f8f09ceaf2e881020146ebc3a5bafad08102030bd20c0634160346ebc3a5bafad081010603f8f09ceaf2e881050303f8f09ceaf2e881050146ebc3a5bafad08105060bd4100403f8f09ceaf2e881050303f8f09ceaf2e881070146ebc3a5bafad081071d46ebc3a5bafad081010a05b2fa3311029008090c9803010c98010746ebc3a5bafad081010603f8f09ceaf2e881020146ebc3a5bafad08102080c980e0746ebc3a5bafad081030246ebc3a5bafad081030d0003e5050002cd0a0003d60b0003cb010003ca010003c9060c980b0c53a002010c14032dda8001040e03050590a002042dda8001032dda80010a0baa9c999d1ea4010192d18691811eb5020ba610020ba6140203f8f2a5a4aea6911eba0146ebf9d8f2c3d0f91ebd0946ebd989ad85f68d1ea80946ebe0a9a085b0bd1eb0094f80030104f6f8030446ebe0a9a085b0bd1ea50736360236451750d005010581a6060201ecc403d02227c2f83e05038fd2c03a1e53a0020500710753a003050590a002151ebbfa02e30f0001d40204f6ca1e304f80020704f6f801120396b404b01104f6a0182004f6a0050104f6a0070104f6a004012ca6f806092ca6f802070192d286908124fc0301eef0c494e08126f40801eef0c7d0b68133850601b6c2c806bb450baa8c8d9532ba010192cff1e9e132b90404f6e40a9e010002bd0403f8efcae4acaa8132b00f03c8eb90a00aa301040a120589c5ecf0880a8f2c03f8f2faf7bf8dd31bb6414ee0070d0ffd8a8b82d131940101eeefdca8f0813193024ee609074ee604090ffd8a8b8a9131810101eeefdca99d813180020ba206014ee61d0201f00f064ee61e631de390c4b9ada130920103f8f1f6f48aa88130911b0c2ff6010e0190030bdc03c6062402880157e003b611529002ff2f0bf403950157e603a911018fbc900a1a19f6e8750401e7f984726123e201f31b50e218018803e02cf701a00403170ba0170201f00e040ba0130201f00919029006090590a001041c89d8ae66010590a0020753a002030590a003010590a0010b02900a0b0c98040753a002240c98181e53
              else
                0x142eb2c6b0f801060589c3d9a4c001030589c3d9a4c001030589c3d9a4c0012502944013019005875207c004db1f0589c3d9a0800a020589c3d9a08010090589c3d9a080082d0e490106192004f680116901f01c022eb2c6fee402064ee640150ba204124ee4041a04f6a0040b02901b1c0c9814050042100219012dda8004051232082dda80030103c685c0040f0590a00e0f2dda80050603c685c0030103c685c0010803c685c0050c2dda80050603c685c001050590a0070b2dda80010203c685c0010803c685c002060202880203c685c001063801c4022dda80010403c685c0010403c685c0060c2688d480070303c685c00105000b012eb2c6b0840a0203c685c0020a2eb2c6b086160b2dda80020503c685c0010203c685c001050589c3d9a0a003010589c3d9a0a001070c984e2d0c1c05040f050e0c093adc020f53a0020103c8e7f08406020590a004052dda8005012dda8003012dda80050103c685c0050703c685c0010604690303c685c001040e470503c685c001030e410203c685c001040590a011090e35090590a0050738280403c685c002010589c79fa5c22b032dda80020503c685c0010203c685c0010303c685c001030e120138140303c685f634013633092dda8002093631020590a0050903c685c0020503c685f4040134030203c685c002062dda80030103c685c0030603c685c0010403c685c0010303c685c0020103c685c0020503c685c0010503c685c0010b0284e542c801108c9742c702108c9d08c1010401b5010e01c40303c8e7fbd6030a0e01cc0303c8e7fbd6040203bafcc00c03049808070589c3dfcbb401a0040cd40295050cd40294022eb2c7a9d8028b1257e002990715e8a8080105b7d002943605b7d001fd2536d3d001e503069cc001e50665f401da01069cc001e603360288023604130ca0521f0c01d6070bd6080205d006d8016201cc0805d401db020688100a03f001d207028001cb018c6cb38604280ba6062203c8e7f0b0100102bb8004e50101f06406303502301c0301f0610a13d88004cf0101f211040ba6570230220601eca004c2010ae8a2560801f22a010ba64f020bac130100270430132d0ba62a312eb2c6b0b824010589c3d9a290283d0589c3d9a29001030589c3d9a29003010589c3d9a290010c01f6140901f60d1003c8e7f0a003072eb2c6b0f801040589c3d9a4c001092eb2c6b0f8051401800398073601ae02029467070e6a090e6d060cd401a61f02900192070cd4018d11360196163679010290018b1b0bd6150a0bd6050201fc0c010bd60e1d01b78b94015a02900204029002040c98010302900d0f0c9801020c9801020c9801020c9803010c9801050290010a0c98030a0ffd84c082b70a1a03f8f09ceaf3bba1130403f8f09ceaf3bba1140146ebc3a5baffe0a71520
            else
              if index < 26 then
                0x3ad0392b2cf58005092cf5800d1026b4fec0020726b4fec0010b01800907362a040e030b01fc02380c98020702901a1b0001b00153a00f10360a0236090326eb8c80010d029001803c07fc07450c9807140590a003260c98130153a0454653a00f0a4f80010b2dda80040526eb8c8001080590a00b0c03c685c0020426eb8c8001042dda800a0b26eb8cb4040134030226eb8c80020b03c685c0070126eb8c80080926eb8c80010326eb8c80010a2688dfa0170703c8e8bee6150204841d0301de9a9a01a60403c8e8bee6140d1780340216fc360314b3f60190030ba006264ee6020503c8e8bf8003042eb2cba6f801052eb2cba6f8040904f68c1e0d02c89201db0714b28801d50f2eb2cd9fb001cb010589c485c6c213032dbe01b50102d6b209d8011591d609e3052eb2cba6880c010589c485c7ba0d0302bda801b10103c8e8e0c003e00102bb8011a2134ee01a0204f6861b050ba0041004f686080e1001aa01268996d00d010589c5d0e3e6020503c8ebb6d83806300c0203c8ebb6d80a0b2eb2e2a2e005012eb2e2a2e007012eb2e2a2e004010589c5d0e3e007082eb2e2a2e001031beafff0098d020589c5d0e3e001160dc869012eb2e2a2e007030589c5d0e3e011194ee4020b2ca6f8020904f6aa110904f68608092ca6a0010f3d8408a0104eec06022eb2dcdda003094f8001024f80010603bb85a0781703c8eadcce28504ee009074ee0030b019dc00ebc01268989b8100101eca00eba040ba0510203c8eadcc0420801f0100203c8eadcc00e010cc0020e2eb2dcdda006012eb2dcdda003012eb2dcdda006010589c59fc480080250d415090589c59fc48001060ee2800e87144ee62b030589c59fc48001032eb2dcdda012022eb2dcdda002010589c59fc48002060589c59fc4801c0a0589c59fc48004010589c59fc48002010589c59fc48003173607d9030589c799d4805b033606022eb2f3aa8c582b03c0b7f003010589c7999bb001c60703c09686070203e008d10116c208d20803d49ba408c90450d80387010582da03ca2e06562603c0b4b00196102cf7ee5d030582dc7f012cfdf8018c3103de88c206bd01040b3e01a0051822bee005f8010216020415032cfe80030403c0a7b8010203c0a7b801062cfe8007012cfe80030103c0a7b8080903c0a7b803180582dc0d0103c09a90010f2cfbd805012cfbd8020103c09a90040503c09a9002042cfbd8050603c09a90037903dd8205b6180581ca040d03bff88c01060581ca210b03bff88c011716fc04bd0703bff88c050216fc04ce112cfe8011012cfe8002052cfe8c1e010c1d013024040589c3d9a0b0090603c0a7b8030403c0a7e8070130060103c0a7b802042cfe8002042cfe800a0103c0a7b8140830070403c0a7b8032b03c8e7f096700a0858230589c3d9a1f004
              else
                0x960304f6b2040803c8ece7f6070203c8ece7f6060f03c8ed80a0010503c8ed80a00105149bffae84b7c109f00563f78a9aa509eb0d01a2b19d9395b109de031c8780e04a021c86f5c04b1004f6f80809059bab8003a80203bb96a00401360b0503c8f2f9c0010405c7e7c0039c0103c8f2f9c0020803bb96a00507268a8880020103c8f2f9c0020863f78a9bf1099b0163f78a9a99099a010aeff085a78109992c03c8e7f0a0031c04f6a004012ca6f8052704f686070903bafcf801154cbf96d8e1b204a50109c78edeb3c28004a903149bffae8eb5eb01b619360d020e0401360b0436081d0290010716e99d8ed398daf43712149bffc392828102f01a02d6c3cadbf5988102e81201a2ae94d6d0f5e0490916e99da5c7b8a3cc391001a2ae94d6d0f5e0361503c8e7f080041e01a2ae93baf3afcc0b0116e99d938f9fee980b1b07ced0991d104fd8040e36480201fc1002149bffae83f481080601fc0c010bd6100802d6c3c8cdfdd08103013082baffc9c2a88107083082baffc9c2a8810201019240023082baffc9c2a88102043082baffc9c2a88101030bd2020802d6c3c8cdfdd081030102d6c3c8cdfdd08104013082baffc9c2a881040c01cbf4020401cbf4020301cbf40306301702149bffae83f481060102d6c3c8cdfdd081080b02d6c3c8cdfdd08102013082baffc9c2a88102043082baffc9c2a88101073082baffccfda4b1190103bafcb01801301d0430350202d6c3c8cdfdd081090102d6c3c8cdfdd0810f013082baffc9c2a88114050c1701302405029013020cc81f093082baffc9c2a881010302d6c3c8cdfdd081030402d6c3c8cdfdd08101023082baffc9c2a8810104300c023082baffc9c2a88105063082baffc9c2a88101073082baffc9c2a88103013082baffc9c2a88103043082baffc9c2a881013604100436242c02900102029002164ee6141704f6a002072ca6f8013904211503c8e7f08002160c01b5023601c8390bea01a4010be801a50c0bf601a3040aeff085a5f307030cd401ae0301a2b19d938e8b1702149bffae83ffbd05063082baffc9c7c08501a4050bf401a2053082baffc9c7c3850194130bd40f0201fc16010bd619050bd616040bd6136c3082baffc9c7cea5143103c8e7f08016020290020103cca2ec80220203cca2f898190103cca2ec80180303c8e7fc98170103c8e7f08016020290020103cca2ec8003020c98010403c8e7f08006040c98010403cca2ec800e020290060403cca2ec800a0103c8e7fc9813020c9801060c98010203c8e7fc98040103c8e7f0800302029002040c9803092ca8a003a8aa012ca98003a8a90103bb90d003a8a8012caaf003a8a70103bb9bf003a8a60103bbb2b003a8a501268cf08003a8a41a0ba6090203bff2b0010826b4fbf001034f8001060581a61105
    else
      if index < 41 then
        if index < 34 then
          if index < 30 then
            if index < 28 then
              0x8797ac8002a2104ee4071c2ca6f8090a03bb80c001142cc0a0080103bcb08020282693ddc0030103c9caa88004162eba94ffd818042693ddc0161c03c9caa88004012eba94f48006072eba94f48001022eba94f48003010bd201030bd20106301c022693ddc00b0103c9caa8800c0f03c9caa88002012eba94f48004052eba94f48001070c980104029001020c9801040290040503bafc800e020290080716e98fb19df0a4d809030c9801030c98040116e98fb19ab59cf0180116e98fb19ab5a8dc0a04029007080c9801030c9801020c98010a0c98050d4ef403b8a10104f7b403b8a00204f6d403b89e0104f7b403b89d012caf8003b89c0425fb0ff7020bda0ff50150f00ff4021080f52ff10204f6f82fef012caac633be0463f789d7c1230307ced0a50fe7015387f7e10fe60304f7b469e70104f7b469e6012cace069e503018ee78d49a80204f6d403b7fe020aeff08791e106bb0802d6c3c8dbe9c08106b3063082bb80e1e4f88106ad0901a2b19d9cf89106a70502d6c3c8d8aec6a906a10c03c8e7fba001082688d5f0030103c8e7fba6040c04f6861b0602d6c3c8e2dfb88106b5162ca6a0040103bafcf80816018ee3ad68ee010b8a82814a8d0204f6d403b789012ca9b003b7880279928da103b7860307cecfaf240601a2b19cb68bd104b305018edee103b6f8010b89eb9103b6f70201f2010e63f788f2d501fd030192abd4d4d14b8e010ff9d2bef3a74ba503268bd2c003b6e020149bffa6e1d6810203149bffa6e1d681030701fc02073082baf891e9f48101023082baf891e9f4810109149bffa6e1d6810405149bffa6e1d681020f0aefeffaeae10ded020aefeffaeec103c40203e00de9013003c10401a2b19cb5e2d10401149bffa6e2ffd90506149bffa6e2ffd90206149bffa6e2ffd902043082baf892c7d0a1010900018401149bffa6e1e1c114024c8fe699e08003b5ea0407dde680912d0103c8edb4e003b5e5012eb3c6ac8003b5e40302d6c3c7feb1fbd9010f04f6c20e053082baf892ccb581060f01a2af97fba59dc603ec034cc08acedc800d98040b89c1f103b5b7010ba6d6c7e932f6010192aa99cf8133b5030aefeffaefa10e0b268bd2c003b5a70236200b149bffc2e5dc810cf7330ba6efd9a103b4e70203c98ed1a003b4e5020589ccd8fc8003b4e3010589d789f08003b4e2014c91a4c5848003b4e10303b00cbb010ba6d6c7e9329d010192ac80aa8103b4dc0212e00cb701180cb60436019902045f022cb1d6050a0e5f0936019b020cd401a0020bf40198140290019c0a0cd40195050cd401953101fc140501fe06010bd610090bd60a2f3082baf8928d8ab1032d300a100c98010a0c9803080c98011162ba9101870107ced09901d80262ba9101840162ba9301830107ced09903fa0263f78a9bfd0a
            else
              if index < 29 then
                0x201a2b28499dc8103c8ca0101a2b2aaa2b08103c8c90101a2b39cbcac8103c8c801149c9f8fd3cc8103c8c71503bafc820401850a0623149bfe8e92e08103c78a01149c88e8cab08103c78901149c8cb1b2a08103c78801149c93c382808103c78701149c978be9f08103c78601149c9ec3c2a48103c78501149c9f8fd3cc8103c7840102d6c6e5f987f08103c7830503bafc82020e0fdf940f0403e692430f03bafc800f1209c1eefae6fc80060403bafc80052a03f8f3ddfbfda3970192ae0201a2b1a3a6cc8103c69b04149c89dae4ac8103c6971a268afcb0062303e690045103c8f8ecda05a302028ea9cb9e02041ccab5a79a059d2b149c8691fcbc8103c4d801149c97fe83ec8103c4d70102d6c7f190db808103c4d60803f8a4dcc6ccddd301a0920146ebf9d6c1abb2f101c2ae02149c97fe83ec8103c4cb0545f2260b03e6901c7546ebf9e8d3c183c101cbaa1a149c97b1f2c48103c3ac1a149c97fe83ec8103c3922b02d6c4ba94f2b08103c2e70102d6c5f7a7f3e08103c2e60102d6c5feb9c3c08103c2e50102d6c685cb93a08103c2e40102d6c68993fb908103c2e3013082de8c938bd08103c2e27309c1eef7ac8080140e001d25021e2d0290030402d6c5feb9c3c08103c18b0102d6c685cb93a08103c18a0d029003080290040502d6c5feb9c3c08103c0f00102d6c685cb93a08103c0ef013082de8c938bd08103c0ee170290320102d6c685cb93a08103c0d63303bafc8018020c9801030c9802060c9801020c9801020c9801020c98061602901e1c0a11030c9802030c9805060c9806010c98020a0290110109c1eefae6fc800a0709c1eefae6fc80040e0c9801080c98020103bafc840a060c9802030c9802090c9804240c9802170c98321a000c210696d402e40136a4a402f30203cca7ee9833024cbdd0b7c0822f32029a11044f8077032caac001800103bb96a601800709c6fc87b3adf601980703bbbdd675084ef0019d012cace06d0103bba3b66d0d2cbdd02f1101a2ac9bbe84cb8c55043b9e8401fb2201a2ac9bbe89bee0230116e98295b6bb9db6231858c8270105b0a829052cf9a2381901f217040ba6610930260604f6f833050ba60d050ba6570f04f6f81e02300a0603bb98c213032caace170401a2aca5a6a9a5a202ad0116e98392ab81cfa802ad152caac0013d2eb699c296090e03c997dcd801072cb1ca140101a2ad96cfc3ba803c034cbeb6f0f8c003841116fc5f0103c994ba820d010ab1d3d6640203c994ba80160203c994ba8209012eb683a5b6140a2eb683a5b60f072ec7d5fbb64e0c03bbd480080109c785b8ae9fa002ce06301502268dffb81305028c080416e98f82e79be5f4010c03c99782c0050103c99782c002012eb697d9a005062eb697d9a0030609c785b8b88ba002a30101a2ad93
              else
                0x13610b7060006e0013610be0202f21a0155b010c3022fae180153a806e901059cf410c2020ffc16010206e701029010c20503bb98f803e901029010c202029010ca0303c8f5b8d2019202268a97a403e4010cd410c902029010ca030cd410c8050cd410c5120cd410b61003c8f687b0610203c8f3e0a003b90403bb9a9c490203bb9a9c5007268aa4b210a2020589c794ba9c180104f1f7a80fa604268aa4940fb902268aa4b210a10203bb9a9c410103bb9a9c5801268aa4b210a71d268a9fae1802268a9fae2501268a9fae450134a7ad920efd0803c8f4b8fa0f8e0203c8f4ba9810890703c983ad84108b04268a9fae120103c8f4ba9810811903c8f4ba980fef1e03c8f4ba980fd902360ecc0102900fe00303bafca006783809cd0d0aefefa1d08103d2ab010aeff9d2c48103d2aa010aeffd8dc08103d2a9010af087beb48103d2a80101a2b3efc3cc8103d2a702028ea9cb90570d028ea9cb9001840418cede9001981f03f8a4dcecd4f7bd01afca0146e2b7eb8fa89c8101afc60f028ea9cbba7304028ea9cbba701e40dfa002ac2a40dfa0028b0104f282bc0294072cad9402eb0103bba5ac02fc3701a2b195badc8103d0d90101a2b1bbc3b08103d0d80101a2b39ff7a88103d0d70101a2b3c5fffc8103d0d60102d6c7e9ff8ba08103d0d51d01a2b1e1cc848103d0b80101a2b39ff7a88103d0b701149ca2d8bbbc8103d0b602149c90a0a2e48103d0b40f0bd604ee082ca69e02f61f3403f30101fc04de0a01fc04d54a0bd2048d03149bfeb49bb48103cfa601149c81fd83a48103cfa501149c85c5eb948103cfa401149c8cd7baf48103cfa301149c97b1f2c48103cfa201149c9afadab48103cfa101149ca2b2b2e88103cfa001149ca2d8bbbc8103cf9f0102d6c794abcea08103cf9e18068005c10b149c8da3cc9c8103cefb1602b4b3df941a0e3082dddde0c5a08103ced7240bd603c90b46e2b7faf0f1bc9901ef850303bbb39c04ec0557a008d80105a89408d80a05a89409dc02268bd6d2099c0a0bd603b60d0bd603ac4f149c8fd491bc8103cdad01149c90ecb48c8103cdac0102d6c5acaeeeb08103cdab2902d6c5a8e686c08103cd82390bd602932a149c97b1f2c48103cc9f01149c97d7fb988103cc9e0102d6c68993fb908103cc9d0412968baea40cb6040bd601e80b53a40da10753a40d8c010bd601d40203c08ea806090590ae0d8b1b55a40ce501059c880cef2802d6c68282abb08103cbb34720b9af89e2464005919e0be70e0bd2013e01a2b28499dc8103c9e00101a2b3ec88d08103c9df01149c9f8fd3cc8103c9de0201a2b28499dc8103c9dc51149c88e8cab08103c98b01149c93c382808103c98a01149c978be9f08103c9890102d6c6e5f987f08103c9881502e882b0132703f8f3de90e4db81019af9
          else
            if index < 32 then
              if index < 31 then
                0xb81fbd020587c40fb202740fb1011cf0bfe9a81fad030581ac19080581ae09360581ac01040bd216180581ac24010581ac25030581ac14020581ac13060581ac040850d40d0e049c12e50e09c1eefae6fc803b0309c1eefae6fc80390350f0010209c1eefae6fc80360250f0030503bffe98560103bafc8055010582980104058298020550f0030402d6c4f3a1f0b08103dcc40102d6c4fab3c0908103dcc3013082ceefc7fff08103dcc2022ca6803f012cf6f06c012ca6806b0103bafc807f0250f0130609c1eefae6fc8019140582980104058298010303bafc80100203bffe981e0103bafc801d0103bffe98260103bafc8025010582980508058298010450f0020803bafc80430250f00607058298010450f0050b50f0221b03bafc84030603bafc80120205829801030582980301058298010505829807090582980b180cd411980f0c1193040cd411900403c8e7f084028a0d0284118a040cd41187060aeff9a69e8103daed0101a2b280dee08103daec020af08ba5d68103daea0263f883ec8103dae8020cd4118d09149c9bc6ebdc8103dadd0b01a2b39981b08103dad201149c9bc6ebdc8103dad10b0c9810f507361197093082e086f2a6c7c17b01007a053082e086f3d8b0c7020c03bafc8602120cd41180060cd410fd0b0bfa06fe0c0aeff9a69e8103d9f5010af083d7928103d9f4010af087928e8103d9f30101a2b3c9baf88103d9f2030ff9d2d1f1a101d4a5020af08ba5d68103d9ed020203bd010407c4023611b3022ca6860b0301a2b3acaaa585070a02d6c691fda7bcf1021a3082e0888af68eb50e3b361194124c8ef7bae1fc01074c8ef7bae1fc010309c1eef7ac8bd0010817d606960309c1eef7ac8bd001034c8ef7bae1fc02030409034c8ef7bae1fc030109c1eef7ac8bd0030104070509c1eef7ac8bd0023203e69004210589c3d9a0b408c02636109901029010c7030aefeef5aa8103d7d0010aeff9a69e8103d7cf010aeffce19a8103d7ce010af083d7928103d7cd010af087928e8103d7cc010af08ba5d68103d7cb0101a2b3c9baf88103d7ca0204aa03d50e149c88e8cab08103d7ba0101acd010cc0202d6c6e5f987f08103d7b70718be280601acd010f2010ad1dc10ff040ad29a10ba0a0ad29810f3010ad29a10e4030e03a40309c1eef7ac8bf002a40305eed409970a34039b0401ace0109b0101ace0108d010ad29a109a030ad29a10a9050ad29810d4010ad29a10c4033610d2430aefefa1d08103d6b2010aeffd8dc08103d6b10101a2b3efc3cc8103d6b0030405c7020aeff9d2c48103d6ab0101a2b28499dc8103d6aa2c3610c41a0aeffd8dc08103d5e40101a2b2b198a88103d5e30a029010ae0e0cd410a3073610a31409c1eef7ac8cd41099080284108b130001a4050fd3ba0edb032cab8a03dd
              else
                0x3e7ae020e9ddcf004060ecd9089a0010404f68031012ca6804308019c8ef49801050ecd9089a0010509c1fdc7f785a2030109c1eefae6fc8202010ecd9089a001032ca680100103bafc80160303bafc821a0109c1eefae6fc821c020ecd9089a00104019c8ef498020603bafc8030020ecd9089a001072ca680140a019c8ef49802040ecd9089a003070ecd9089a001090ecd9089a001030ecd9089a001040ecd9089a0010903bafc860b01a263f8b0928103e5a00163f9b5848103e59f0163f9e6a08103e59e010af08ba5d68103e59d022ca686080c03bafc86390304f68018022ca6820a0103bafc8635022ca68034022ca6b2210103bafc8632052ca682220103bafc86330203bafcee090404f6800b2003bafc860f1e03bafc8604190bea188e2c02d6c4cfc9e1d08103e3f502149c89b4dbd88103e3f3060380c8d9c412d9142ca6b00a0103bafc800d0103bafdf01b0203bafc80070803bafdf0123e03bafc800805059ee408f41105aab411e60603c984d29011bc0b09c1eefae6fc80060303bafc80070103bafc800b0303bafdf0052a0589c794bbfc0cc40501e38ff805232396a0570e01a2ac9be9f793b002f60718cedbf01831268babb003940403c8f49af20cb106268aa4b01ce5036c17c30d049017b8110589c3d9a08019980346ebe3b7e7a7e4e109961807ddf3c2c103e1830163f9b9fa8103e1820204f7ae0bfc0101fc01910201a2b3c2c5808103e0fd010bd6630603c8f893f00fda0255800feb0c268ae8a01ca90701fc0191010bd601ec0203bb97861c921001a2b1a3a6cc8103e0ce01149c89dae4ac8103e0cd020bd601ec0750f001ef0a0582d401e10617e20ee0070582d401d90a04f6fa0bab012cacf40bb9010bd601f4022caac40b98042d8009850103c8fd88d401f10203bba4840bb20150f001f0032caba80bd81b03c8fdb69011cc013082e7dcc7de87f501051dddfca7df9ea301bbc10103f8f3df83a0bcb101dde40201a2b39cbcac8103dff001149c9f8fd3cc8103dfef1a01a2b2aaa2b08103dfd50101a2b39cbcac8103dfd40101a2b3ec88d08103dfd30101a2b3efc3cc8103dfd201149c9f8fd3cc8103dfd10202d6c6c0dcedc3b1110c3082e48ad2f491dd03193082e5968bbcbdb9030702d6c6cbb7eae3b30e013082e595efe5ac9d0f1d3082e88cf3ba97f90103058a9406a306149bfe8e92e08103defc01149c88e8cab08103defb01149c8cb1b2a08103defa01149c978be9f08103def901149c9ad4d1e08103def801149c9ec3c2a48103def701149c9f8fd3cc8103def60102d6c6e5f987f08103def50d05a6a40cd22603bba48409f30f03f8a4dcd7f3afb301bbeb0146ebf9d7ffd6d2b101de82060196a409a407268b879009e8030581ac26020581ac25080581ac1f0f06980196151cf0c4ec
            else
              if index < 33 then
                0xdb1011c84a1820dce0616dfc0aac8e3988601b80601a2b2ccf0888103f0f601149c90ecb48c8103f0f50209c1f2c7e2dcc0310e149c8fae88e88103f0e501149c8ffa9a908103f0e40102d6c5acaeeeb08103f0e32316e98299c08f98840b281c84a1820cf70416dfc0aac8e39886620203bb90d019ac014989aba01df10203c8effc9c1eb40403bb90e81ae40403c8eff9900eb80316dfc0aac8e39886580203c8eff7b40fda0403c8eff7ac0fbe042689dcc01ae21102d6c5a1d4b6e08103efe90f06c9ed800cf40522fa99800cf70322fa99800cf90816dfc0aaebce92a00c940106c9ed800ceb1606c9ed800cdb0216dfc0ae91d2bbd01a870d0ffd94cd92df01ebee0203c8e7f0b003c20102d791e3cb8dd18101dcee0301eec29aed848103ef9e1404f68024ea044ee02df3030c0d2663f988de8103eedd010af084afde8103eedc172ca686060d2688d48c13ad044c8ef7bbb0e426a50109c1eef7b182d426a6073622020c961cec100be21cdc1751922ac8010583d22d8b0507de82f3a103edfd0207de82f3a103edfb02040cf8021c13890503bb9cd624ca0936060c02d6c5bef8e491a101053082d5f78dd3ab81149d0103c8f5b6b0149c25059b8428e10202c8c805010585a41f820d268adcd20da00103c8f8929e0da20103c8f8929e0da5052caba413a4032ca686050901c297eab404fa470bea20995616e98299c0d9e5b002fe1303bafca0060b09c1eef7b181d604090589c3d9d8c410c41909c1eef7ac82941acf1205a6a609ff0703c8e7f0b40591014c8ef7bbb580239a064cbdd0eca5a0189a0604051201c297f5a40384011295fab8e2038a022eb2c6b284058a0909c1eef7b1a6ac22f90604061411d8dac002ab0201c299aba228840501c29b96e227ff1101a0110d2eb2c6b29804d4010589c3d9acd404ef122eb2c6b0880ac0010589c3d9a0980b84063082d88eecbbbfcd02aa1551e81dd80e09c1eef7b1aa841ffa0309c1eef7b1aa8821fd3107ddedfde103e9be0107ddf2f3e103e9bd0107de82f3a103e9bc0163f98dd48103e9bb0204f6a0122301a2b2b198a88103e996030ba022014ee224030aeffdb9e68103e98f0403bafdcc12082ca6a0310503bafdb42f0304f68631042ca6a02f0b01a2b2d7a0fc8103e8ec310af087928e8103e8bb0114b3fc1e0101b6e8b65a180af08eb4ac8103e8a101149ca1e6a1c08103e8a00301a2b3c9baf88103e89d3a01a2b39981b08103e7e30101a2b3c2c5808103e7e20101a2b3c9baf88103e7e101149c9bc6ebdc8103e7e002019c908be027f9020589d1f6fcd40c01019c908bd027ec03019c9088981bbe040ecd90859611020bde1bba06538027e002539027e503058faa27e605058fa827df074c8ef7e786801f0203bafc8064030ecd9089a0010802d6c4fdfca88081
              else
                0x9c1f2c7e2d3c004a00101a1e08cf2bbaf9004a30d3082d5bb81f3e6e1018f0216dfc0aac8dfe1a004991b01a2ac9c8fffe7b016e50b16e98299c089b8a2163901a1e08cf2bbaf9003d8030aeff592d68103f69a010aeff8cdd28103f699010af083aaec8103f698010af083d7928103f697010af08483b88103f6960101a2b2fda9d08103f6950412e007bb1a0589c3d9a0a013d8032eb2c6b08813be010589c3d9a0a013d90d03f8a5cc8e94f1d703880403c0a88876053082cd8fa59b8cd109bc0f3a9006f80316e9829d88f78ef4099d2107ddf8b8c103f5aa0163f8b5888103f5a90b0aeff9feea8103f59e0303f8f2d3e4d7b48701f2f10146ebf9da8a93998101f2f10646ebf9dbc8bebee101ea970f0ba20a014ee60c0a4ee605110af080f4e28103f4e90601a1e08d98f1c88401910226b79c9401bb0103ccb4bd8404830401eec29aed848103f4dc0a2ca8d8148f022ca8d81ef8042689b9c4078d0901a2b2efbde08103f4c301149c97fe83ec8103f4c2022689b9c01dd20203bb8bb822f20203c8ee8cf012e90503bb8ba4148b0203bb8ba41eeb081c030b01a2b1aa9cc48103f4a20101a2b2d7a0fc8103f4a101149c90ecb48c8103f4a0050ba012074ee0192216e9829d8cbdada4640103ccba9aa801df0401a2b39cbcac8103f3ed2716dfc0aae19d9ea80ed11801a2b2d0ab848103f3ae011dddffe3e08c8103f3ad1003ccbfdef402c91401a2b39cbcac8103f3890101a1e08cf4f4f1e20e96062ca9b81dbf0303c8efa6f412bd0103c8efa6e412d30203c981bb9414aa0303bb8f841dcb1001a0070e02d6c6d1f6cfb8e90ced0d3082e5eaf9bcb1810d8e0b149c8cb1b2a08103f2c301149c8ffa9a908103f2c204149c978be9f08103f2be01149c9ec3c2a48103f2bd01149c9ee9caf88103f2bc0102d6c6e5f987f08103f2bb034c8f9ea5f298180109c1f2c7e2d8b21a0301a2b28b8fd48103f2b4021dddffe3e08c8103f2b20c00160101a1e08cf2bbcba62c0a149c90ecb48c8103f29b1902d6c5acaeeeb08103f2821416dfc0aac8e1f1c602c1051dddffe3e08c8103f1e90103f8f1999395908103f1e80201a1e08cf2bbe3d001f2024c8f96ffb4b2390101a1e08cf2bbe3d0730216dfc0aac8e39880510814a191ba89d48103f1d90201a2b287d4d88103f1d701149c89dae4ac8103f1d60201a2b1fda3e48103f1d4010380c592801fb31916dfc0aac8e3988601d90502d790c5e49ee58117e40701a2ac9bea9ed0801c0846ebf68885ebc3f529850c149bfca9dee88103f19a01149bfff2c6d88103f19901149c87f6b0b48103f19801149c889cb9888103f19701149c898ed3848103f19601149c89dae4ac8103f1950102d6c4cfc9e1d08103f1940b09c1f2c7e2dcc02d024c8efaa28ad80dd00416dfc0aacec59aa0
        else
          if index < 37 then
            if index < 35 then
              0x3bafca002063082c7fe87c6e08103fbd7013082d79ad2d2c08103fbd6013082dca496abe08103fbd5013082e6e5d0a4d08103fbd4013082e79482eb808103fbd3013082e7f0e7f7e08103fbd2040af085a4f8bd24f1010af086a9d3fd24f70101a2b390ccd3af24fe0603c8f7b7a60c02268acfa00d0303c8f7b7a60b1103f8f3ac8ec0bf8901cb8b0146ebeedfc0bec3dd01cdc7030aeffcb4f48103fbac010af086e5e88103fbab010af087beb48103fbaa0101a2b3a3b2a48103fba90204f7a4351346ebf9d7b3c5aae10280b402149c8cd7baf48103fb920102d6c794abcea08103fb9120268acfa04202268acfa045022cac981a0103bba0b02b08268acfa21601268acfa21a0403c8f7b7a63b0d03bba0b01a0503c8f7b7a6310503c8f7b7a62f0850dc060250de02111c89ccf03ac50102b4b1c4983ac60702b4acd8c012e1122ca680019a0103bafc86019a0203f8a586d2f2c08103fa900203f8a586d2f2c08103fa8e0203bafc8201970301a2b2a3acb88103fa890101a2b2adddac8103fa8801149c8da3cc9c8103fa87024ee0370104f680670202e38cb02b01268ae7d0010403c8f8e080010503bba4c0070103bba4c00c172ca6821803149c8098cfac8103f9dd01149c8be5a0f88103f9dc01149c8cd7baf48103f9db01149c8da3cc9c8103f9da0102d6c4fdfca8808103f9d903268ae7d00107149c90ecb48c8103f9cf0204f6803b0603c8f8e080010403c8f8e080010603bafc867f0203bba4c0060103bba4c00b0c03bba4c0020503c8f8e080010403c8f8e0800205149c8fae88e88103f9a001149c90a0a2e48103f99f0102d6c5acaeeeb08103f99e06040207268ae7d0050203bafc84050103ccb3dc840c0103bafc840d0203c8f8e080010203ccb3dc840a0103bafc84090203c8f8e0800a13268ae7d00103268ae7d0050103c8f8e080050304060303c8f8e080030603c8f8e080040903a6c6d4c012860103c8f8e080010303c8f8e080020303a6c6d4c012800106efb09ee012810103a6c6d4c012800103c8f8e080030e03c8f8e080010503c8f8e080050e09c1f2c3daeba0068d093607020589c3e19fe009e20609c1eefcf0e08809db067992f2c103f898010ba6e0f7a103f897020589c799bae004ec0126b78ed007b5071de2f5e28dd8b9022063f7fa808103f7ed0163f983e88103f7ec010af084afde8103f7eb032cfbe603860309c1f2c7e2d3c0049b0901a1e08cf2bbaf90049c0301a2e0acaf988103f7d9020ff9bdd88a8103f7d70209c6fc8efbf0fa02f1024c8f9ea5f19404ae0b0af08483b88103f7c80101a2b2fda9d08103f7c720149c84adc8c48103f7a704149c92f6f0d88103f7a304149c93c382808103f79f01149c948f93a88103f79e0102d6c5dae1b4e08103f79d0d09c1f2c7e2d3c004a004
            else
              if index < 36 then
                0x810294a501149c918b9ac2810294a80d01a2b2d3e680810481bf01149c90ecb48c810481be0704f68c090101a1e08d98f1c88a05b90901a1e08cf2e8989a05b00203bafdf4040716dfc0aacc9ef58a08e60a01a2b2d7a0fc8104819a1b01a2b18493f0810480ff0101a2b1aa9cc4810480fe0101a2b2d0ab84810480fd0101a2b2d7a0fc810480fc01149c90ecb48c810480fb094ee003074c8ef7baeba00d014ee028024c8ef7baeba00d014ee026023082dddde0c5a0810480e5030ba01b0d4ee205014ee2061b0ba6dbb2c10480b90109c6fc8ef7868002910304f686330c4c8ef7bae5d2018f0c2ca6a0260d2ca6a0150c09ddece814930b02e38ca80a0818cecee0148007300a0830030963f7cdda8103ffd9010af084afde8103ffd80701a2b2fda9d08103ffd10801a2b1d3e0948103ffc90101a2b2efbde08103ffc801149c94b59bfc8103ffc70c03e690040801a2b1d3e0948103ffb30101a2b2efbde08103ffb201149c94b59bfc8103ffb10463f988de8103ffad014efe029d0104f78003dc0503f8a59a8fa6ee8505d10446e290dfaec4ed8505d0070290020503bafc800a020c98040653a0010701f6230223948c108b0102bbcf90108d023082c887c5f6dd91108a034f920e0203bbcb960d0202d6c4c1f3d4ebf109023082c885bbc8e2fb0b1f3082c8859fbf8cc1020402dab596800ff3013082c8889287f9f10ff2041593d2e03db80101e8a090803db8034fd801034fd8010707ddf3c2c103fec30163f888e28103fec20201f01b010ba21f0363f8b5888103febc020ba607021c88fc8815b00c4ee6420e0af080f4e28103fe9e0604f68c050101a1e08d98c5a28401a70501a1e08cf2bbf29401a20816dfc0aac8e3f98404f7040ba2100746e298f787dda08103fdff064ee60c0602dab59682159f0a4c8ef7baeba009014ee019050ba00f084ee203060380bdea801593020380bdea80158e0a63f9b9fa8103fdc9071c1d0801a2b3efc3cc8103fdba0302d6c6c48dd6e8d10ca6013082e4b6fdbcb3850ca60301a2b3dc808b911b830302d6c6cab6cf9d811b88023082e589f2ca83a31b871a0aeff9d2c48103fd94010af087beb48103fd93010af08af9b08103fd920101a2b3efc3cc8103fd91034ee0160204f6820e01005a012ca6867e024ee0190b2ca68601800201a2b3dfc4f3911aea0101eec1cba0e08103fcfa011dddffe3e08c8103fcf90b02d6c6dee7b8908103fcee012ca6840e0103bafc8c320201a2ac9c90ad98fc030116e9829d898882f8310303bafc8c2e0a03bafc8e010316e9829d8cbff3ba010316e9829d8986e3c81c1316e98299c099f2a8090316dfc0aac8edf1b603be0303bafc8c0a0416e98299c09b9cf8012003f8a58a9bdab08103fc990446e28ee480aae08103fc95110c052403bafca00203
              else
                0x83dbffb7e3956d1062b8b10487af0162baa10487ae0107cee3f10487ad02300489012689a2e007d0034ef208e20407cee3f10487a30204f6b01e0203bb889804a00126b5cda00f850203c8ed80a411b9012eb2f48a9211ef0407cee3f10487970203cca7fcd603ff010e9de1ec17fb0516e98299c3c982a211860246ebc2f79189c2b11ad00416e98299c3cbc8fa1181072689ab8004830114b48217f20214b3f0520509c1f2c0998ee424100be21809019c8ee88002a4172689ab8003cb0103c8fca4a01ae90314b48217e70e2eb2c6b7c82ce80402d6c48da2a197d51581013082c2a9dab29ba515832009c1eef7c9f2b43d95052eb2f2d8820f84032689a2f418ad1703f8a5c59f8df3d107ca071fc4d4b00e061dde84b4b0accf10f70603c8effb8033f80a0ff9c9aacee102d8010aeff5d7fec102d7054c9185e59bd21a99100001bc192eb2c6b0bc259b020ff9c9b093c102a702361704367c0204450d3082c2a9ded9d7e50ffa033082c299e5bba8a9380702906c0503c8f49ba22ee303268a9fb02ef90303c8f49ba22ef71136680203bb9eb20fd31c1c89f6ba33f2202eb2c6b0ec24a0010589c3d9a49024f50d03c8fb909c3dff0303c8f9e3f423cb133082c2a9dccc998512ad013082c2a9dcf8bf8912e720029002090290080b0290060c0c98030907cec5f10483bf0107ced1910483be0107cee3f10483bd01538981810483bc0501a2b288b0f1a1049001149c8995efdda10495030aeff9feea810483b307149c8995efdda104a2030aeff9feea810483a90401f003f7010ba005da032cf59c1297132eb2c7a0c001f90907ddf987a1048385032689a7a00b990103c8ed80a00f8a0302d790d4dad2c1e50bf901308c8aa69c93dee10bf90309c1f2c7e7bec40d9e030aeff9feea810482f7040ba62a050aeff8f9f8810482ee0101a2b28b8fd4810482ed0a01a1e08cf2bb95f0099a0201a2b0fd9df8810482e10116e98299c08aa7a005da0401a2b1fda3e4810482dc01149c89dae4ac810482db0401a2b1fda3e4810482d70802d790c98cad90810482cf1103bb96a0010701a2b0fd9df8810482b70101a2b1a3a6cc810482b60101a2b1fda3e4810482b501149c89dae4ac810482b40401eec1a8d388810482b0020589c794ac800ee4012689be8011b00446ebdd8dacc8b0e10cdc073082ce979a939ee127e90401a2e0e2d5bf910294ef0101eec2c2cea0810292be011de39eeda889f70295d50309c6fc8bc180e00abc0404c1f881b81dbf0103cccfafb81dc701308cbc9df1a8f081048293072689d8d40ecc0116dfc0aacca59baa12c71063f8b588810481fb020ba02b0204f692360463f8b588810481f3020ff9c4ce82810481f1020ba60a020ba609100ba20b014ee6620b4ee6650209c6fc8bc0f2ea01cd0201a2b2d6efe0
          else
            if index < 39 then
              if index < 38 then
                0x8dd7010af087eada81048dd60101a2b3a3b2a481048dd5024c8f9e9c83a41cc9012ca6bc1cc8014c8f9dc8ac90090103f8a6f3f9b39cb1029798090183b0018b0f14a198cbd9b481048db801149c8fae88e881048db7043082d3cad992e081048db301308c95b9d0bee081048db2040498c0a01cd20109c1f2c7e7bc801cd10c09c1f2c0c0a298090c01a1e08ca2edffa0050a16dfc0a390ff84a0010516dfc0a390ff84a0010802d04ed8010c09f90107ddfbe3c51ec20163f8cfade5040502d6c590c694cfa705210c060b63f8cfaf914ea40202d791ade788adb131bf180ba0051130030907ddedaf81048c960107ddfcdfe1048c950107ddfdfda1048c940163f8e1ae81048c93020f804deb01004dea0646ebe798fcac99810205149c8cdf83f5911fd60363f8b09281048c82010aeffdb9e681048c8104149c8cdbf59da14dd70363f8b09281048bfa010aeffdb9e681048bf9020af3c4cdf7a105bc0102d79186a6fde4f106c201308c8fd9c3aca49906c6024c8fa0afd0804dcd0109c1f2dcc49c804dcc16040c0946e2aab4bcaff1811fcb0102d79186a5c7d6e1068901308c8fd9b285b7dd068904308c8fd9bff1a899069c040aefedc49281048bc9010aeff0ff8e81048bc8010aeffce19a81048bc7010aeffdb9e681048bc60101a2b2b198a881048bc50201eef0aadcbf93029a8f011dde95bdffb4910298c20c01a2b3c5fffc81048bb60101a2b3ec88d081048bb501149ca2d8bbbc81048bb40302d6c6f1e2b6d1850a9b0202d6c7929ca1f6e143a5043082ecdd95a488d543a40301a2b3c5fffc81048ba80101a2b495cca081048ba701149ca2d8bbbc81048ba60b01a2b3c5fffc81048b9b01149c9bc6ebdc81048b9a3301f412010c1d0504132401a2b495cca081048abd024ee00b0204f6860a3a3b88804bd9010ba04bd80102d791e897b5d1c1029cb6032eb2c6b1f06a010ba071020ba001930201a2b2f2f8dc810489f50514a19e8fe5dff7029cac011dde8a89f6f2810299960103f8a697baaf908102999f034c8ef7bbaee03009149c94b59bfc810489e21b149c939cf9ac810489c701149c93c38280810489c60102d6c5dae1b4e0810489c5053082d58e8fdeccb11af20204e4cdfee409bb22149c87f6b0b48104899c01149c8f8880948104899b01149c939cf9ac8104899a01149c94b59bfc810489990102d6c5dae1b4e0810489980204bfee804af0014ee04aef0302d792c5a2cb85c1029cd4030bd00b020ba02c124ee2211856e0050b04f684031d149c96e5e19c810488bb01149c9afadab4810488ba0102d6c6b7c6c1c0810488b93333f4c48049e00109ec8049df1f03d3a1a5e614a51801a1e08cf2e7c8c017d60116dfc0aacc99fab217d60507ddedfe85320263f7cddbc1300109c6fc8bbbdad01bbc06308c
              else
                0xe998c9f48112ef012cb2d4030601a1e08ca2f7988203cb054c8ef7c4ccbc069c014c8ef7c59e84069b0116dfc0a391d2c08803c5032cb29801060589c794ecfa0fc60103c4eab221eb0201f60a1101f20b030ba636023014090ba63007300c190589c3dabdd405db010589c3dac9c405c50101a1e08ca2f7988203a3010ba6170f16dfc0a391d2c08803960709c1eef889dae805ac08538a9ec1049298032eb2f3f7a013f0010589c79e9ec213f4010589c79ff4a21da80601a2b285fc84e10abd023082c7ffb78698810ca603360c02360b083082c7ffbb99e0810c990a0192d1dceec101d5c2010ffd9ba2ffc701d5e40207dde79bc10491f10107ddf2f3e10491f00163f888e2810491ef0301a0320101a1e08cebc8daa012a0024ee60e0d01a1e08cebcdd1801291110192acafb88102818b010ff9d2d085810281a60207ddfdfda10491c80163f8e1ae810491c70201a1e08cebc8dbd02fd00c0af08ba5d6810491b9020af08ba5d6810491b7020478024ee6210301f0160204f6a0200204f6a01f0204f6a4050104f6a408064ee61a044ee6180209c1eef7ac8c9e01a50d09c1eef7ac8cda01b40509c1f3dbf9a38014980309c1f2cacccb801db40e01f9bc05010fbcb6091c01a2b3efc3cc810490dd064c8f9ebebb801c98013ad405cd1a4c8f9ebebaf81baa014c8f9dc8e2a00285061ea3a005b10101fc0b010bd60e0209c1f2dcc4c8a83ee5010397c405b30301a1e08ca38af0b001f60a028fc8d005a50a3b888051f3010ba051f2060ba02910149c87f6b0b48104908201149c93e98ad48104908101149c94b59bfc810490800102d6c5dae1b4e081048fff0204bfee8051d70116e98299e687dbfc1b970204f686281204f684030733f4c48051bb191de386ffc7d2f702cf044cbdd08eda8602db0146ebcdbaa6edff9502c9110aeff9feea81048fb20f029004014cbdd08edc8a02b0014cbdd08edc9002a90109c6fc8499c2ac02b2020ba00c1e55d80405059e9001070aeff9feea81048ef40403bb87ac65022689a3922f010001ed01058d8ffce6bc0bd5010ffd8bb9d6a150c50101eeefea85bac150c4030693c050c1010050c0014c8f9dc8acc0039a0307dde2a5c1048ee20107dde79bc1048ee10107ddf2f3e1048ee00163f888e281048edf0301eec1baec80b12ca60101eec1baf5ecb12cbd011dddfde3aefbc12cc01863f8ab9c81048ec2010aeffdb9e681048ec1030aefffc3ca81048ebe011de39ef0b6e0810298f50209c1f2c0c48a9a03b5110e0401360b0436090f0589c794eba203d103649eb4dcbd0886020aeffcbbb2d14feb0101a2b2a4babce120b104538a9ec1048e8c020ff9caebae81048e8a190589c794eb961d020af086feaa8d27e7160aeffcb4f481048dd9010aefffeff081048dd8010af087928e8104
            else
              if index < 40 then
                0xa68c2d0103bafcb6300203c8f2f9c6040203c8f2f9c6030603bb96a015132ca68c190103bafcb61d02268a88800701268a88800401268a88800a0103c8f2f9c00d0a24887107268a8880020103c8f2f9c0060201ebdc9f800196020ba02903019201940203c8f2f9c0010203c8f2f9c0010203bafcb20106268a888001064ee001bb0204f6f82b1124883d0623d827050682260d01eeeec794a19101900104f68601e9022caac02617300c1003bb96a0080103bb96a00401268a88800d12268a88800a0b03c8f2f9c0050103c8f2f9c0030103c8f2f9c0040103c8f2f9c0040603c8f2f9c0030103c8f2f9c0031003c8f2f9c6090503c8f2f9c6080b268a8880131e03bb96a059011de2f7e989c9c514011de2f7e989c9c52e220380c3f1ea080f1981c2d9dc28272ca6a0060304f6802d0104f680630104f684790203bff2f8150103bafcf8040103bff2f8190104f680120104f680170203bff2f8520104f680510104f68067022ca6a00a012ca6a00f012ca6a01c012ca6a0140103bafcf8210903bff2f813010581a04e0103bff2f8600503bff2f80e0104f680480103bff2fc5a0d03bff2f82d0104f68043032ca6a004012ca6a0050103bafcf805060581a030042ca6a0070b03bafcf8010303bafcf8010203bafcf8030103bafcf8040103bafcf8020403bafcf801042ca6a0070604f684210203bafcf8010203bafcf8040103bafcf8040103bafcf8050103bafcf8030703bafcf8010204f680070303bafcf8010603bafcf8091225f3748a010284f30186c30304f6b20d012ca8900485031080f501cad802018fb3c501ccd9010b8eddbd01dae10301b48904979e020b8ee6a9029c02018ee78104979a02382e2c00019b0801fc091f040306386d0e02900406029001020290010302900501029002010c9805080c980207000ec6264c8ef7c6f9f622f8084ee0021b0290020503c8e7f0800a020c98040653a001070192d1908fb10de90d0aeff1be90a10ddc01019876010e0a01361c0a0ba00a08360f1779bfb8a54d0179bfb8a510010baa9dc6b17d01000dad15149c80c6b1d6f726f3100baa9dc6b1762b04f7f8030e04f890010204f890010b04fac0010704fac0020504fac0010607dde8ece10cb00601a2ac9bf0eb83f24ace0f16e9829a8c95a0884ac10a2ed8ff99800c91010ffd8ae9f6e1130163f7a0bdf10c8f0105d055b71346ebcce491c3d481020146ebcce491c3d481020346ebcce491c3d481010736130203f8f0f399b1f281020346ebcce491c3d481010634040246ebcce491c3d481010746ebcce491c3d481010a018ee7810493a1010b8a81d10493a00207d3d8b30c9b0107cee2870c9a015388eae10cd0030b94ed049399010b89fd0493980162bda10493970204f6b203cc0103c8ece7f00ff2010010940102d6c4
              else
                0x70112ddc9a02e70403cb87d804dc030ba603cd0b3001830c01f003d50508ac849fa004eb090001d9042dda8c08150ba603c80802bec8f0050104f7b403c30e01f1fabaf802bc0d4efa54040ba6039b014f8003b7030c9801aa02303306000288060002d6101fc5a3802c0b059bf602cd0605a8d87d0553ae01832003e08adeb003f10e50e4018329059bc6019c2304f7b402d40e04f6bc02d5124bfef0032c2ea982028b0104f6bc0295024f8001f30a4f8001fe0103cafbe402880636042516c6d8afd0710302a3e4f6b4d002b11832061d1fc4d4b0640902c8ba284d08801d4903cb87e0060d4f8003044f8002074f80040804f6f8010304f6f801034f80030d4f8006014f800b014f80070104f6f80e0f4f80060804f6f8010204f6f8010c04f6f80a131de2f7ecc4b399170204f6b20c012ca8901e020ffcfccbb7db03ae0201eeeec7c0c8e103a1012ca7f80b0103bb88d4290346ebb88bb4bdfce10c0301eeeec7c199f101f90101eeeec7c0cb9103aa0101eeeec7c0cb9503bc011de2f7ecc4c59503c5101de2f7ecc4c5950390021de2f7ecc9c8a501e9051de2f7ecc4d28f03a70603f8efb5d8b0c98903930203f8efb5d8b0c9b903b0031de2f7ea8e8dc102ee0246ebb887e8a2c1b103fd0804f6b203061de2f7ecc9b29903c3011de2f7ecc4c7b503c20103f8efb5d8b1a5a103cc0304f6b20a0431bc2810268b9aaa01fb012689a3920e0316c601e3026001eb0101eca601f4192ca890020104f68011022ca8900b0a04f680100203bb8898030403bb88980a010ba0070b399801e50103c8ed80a003022689db8001e2032689a7a005012689a7a0020103c8ed80a0040503c8ed80a001042ca68043022ca89008012ca890030103bb88980b012ca680430203f8efb5d8b0c98101fc022ca680430503bafc86430203bb88981b0146ebb88dbf8d85b504850846ebb887e89da9d102c40146ebb887e89dc09102e00446ebb88bb195afd102e50e2689a7a003042689a7a0060803c8ed80a0020403c8ed80a0030103c8ed80a001072689a7a008012689a7a0030103c8ed80a00b0303f8efb5b2a8cf8901e80103f8efb5b2a8cf8901e40146ebb887e8a7d5c901e70746ebb887ebe2e0e702b20146ebb887e8a7faf102b10f01eeeec7c0c98102e70201eeeec7c0cb8502bb011de2f7ecc4c4cd02bd0101eeeec7c0cb9102b6011de2f7ecc4c5c502f90203f8efb5d8aff1a102f80703f8efb5d8afeea302b00104f686040246ebb88bb184b89902ae1246ebb88bb19580e902a90750d004010ba049070ba239014ee6450e01f00e11300a1e4ee6141704f6a0010304f6a001074f800c0104f686040a0ba0380204f6f8360f04f6ee0a1e0ba8740a2caac009012caac0030103bb96a011012ca68c340204f6b4780a04f68411012ca68e11012c
      else
        if index < 48 then
          if index < 44 then
            if index < 42 then
              0x9bfe0285030397ae0b0157b401fa0105a8f602830101a1dfe5cacd88810103059e8001a40301fc030401900199010cbc01980218019801028c019701041104180193011801940160019601028c019001028c0191010c8c01930205abba01f00105abee01ef020bd00201019001860301900186010cbc01850a09c1efcab3a081040101a1dfe5cacd8881040701a1dfe5cadce795030101a1dfe5cacd888102010fdf9401040589c4bbd88104074c8eff89a481040a03e690040909c1efcab3a081020401a1dfe5cacd8881010404140209c1efcab3a081040501a1dfe5cacd8881010301a1dfe5cacd8881010405ad883a0301a1dfe5cacd8881010501a1dfe5cacd8881020101a1dfe5cacd888103074c8eff89a481030a4c8eff89a4810b014c8eff89a4810e0109c1efcab3a081171801a1dfe5cacd8881010c05b2fa600303e690081009c1efcab3a0810b010290050b029006070c9803010c98010509c1efcab3a291160109c1efcab3a081150101a1dfe5cacd88811b01029013140c9804010c98010801a1dfe5cacd888101030c980c0209c1efcab3a081020101a1dfe5cacd8881020701a1dfe5cacd888101050c980e0401a1dfe5cacd8881010401a1dfe5cacd8881010301a1dfe5cacd8881010d3012e8027971fa020bd203010583c00696030494adf005b102058ef8078e020583a205b603300a020582981a0226ba86f605aa030ba633022d85f002f9050ba0030c03ccb2ecf4170303ccb2ecf828022ed9ddeb8c271003d08a9b9806b0012ed9deb88811044ee604020495dc808004f71904f6f8020d12e8a7b004b70201ee9bd604ba020bd2070103e6a406dc0703c1a7fc080303bff3f60d0203bff3f60e0c158ee9c002cb060388aedef0ac098b0101e7f4c29002c50103cca3c7c032010d80310d30370212c59ed004ef0201f20f0101cb9990f404f11b301b0801f6061603de94acb408de0905fb99b4028013322e060e0f01362b0a3816050e08013620020c2106361c0436191328c6ede007b40e0284019c010cd401bf0f0bd61802059dfe038f0105918003e3012ddde006b2020bd6270502a1f2a001c30116b69fa001c40128b0eaa002c80c05a9b203cd012eb79402fa0449f8d4029d012da1e201c60b03d4dea4940687041801c1016001c3012cf5960b092d96c801b80850f004052cf9a0010550f003072cf9a0010950f00a0150f005010582980d0525e0e4ead003940905829806072cf9a001042cf9a0040103c08ca0040603c08ca0010e018cac8212020b8eb3c7a6040b04f68603260592f002a8020592b603900603cbd3dc03890627ab9ea00189122de5e002b10601f1fabb8447064ee6262216ca93a2cc2b0b04f6a001070c3e013001aa02300b0101f003c20201f2140112cf8ca803bf010ba603df13302a010ba4
            else
              if index < 43 then
                0x2ca6f90bcf0103c8ed8ee403ff0a2ca68015052688d486391203c8e7f08c133303c8e7f0a0010303c8e7f0a0021409c29dfcfaa7e10e2003cba580b9054c0589c7a89cd403b6042eb2f5c78002aa0303a5b9d6e8d62f0f0c2104361e02361e02040b292689a4f0100502800d120ba607020ba606210589eac4b5bf02920e09c29dfcfce0e502880101a1e4ef8ebfa0e102880201a1e4ef8ebfa0e102881e361e0204120c3617052eb2ca85840cbf5004481e03d480a408e53904050c3008821903bafcd807fb130408030e02150589c3e0dec007dc0203c8ecf9e802aa012eb2f3daec02b2032688d7c207f64101e8a0eb9206880115dee4e0d006953c09c4e6d1c4a597026427caec98b00a45248284a8ac3701248284a8ac370103d3ec9d98a0375c2fae5d03061621068c06a6022fae413502caec420e0e0e090e410336028707360282030401bc2804019a143601d90a0401906927caec98bc08141cf0b4f88405d72334084e03bb80c122123008070584c40481020584c404a0020584c405c1060c94049d01538006c902058fa806c80403c8e7f0801c022688d4800d062688d480090a1eebbbb6a9a001132688eea102921403c09ae43b022cfbe801af1c09c1efcab3f5815b1e03c0a88c77682cf6e8032305a6ca02c01505b7c402a6230589c3ea93a4038f026801c2012eb2c7e880038a020bd6140203e49c02e00209c1efcab3a081040601a1dfe5cacd8881010301a1dfe5cacd888101020589c3ea9ec402f80101a1dfe5cacd888102084c8eff89a481030109c1efcab3a081040501a1dfe5cacd8881010301a1dfe5cacd888101044c8eff89a4811a0f0581ac01040581ac01080bd208014c8eff89a481030401a1dfe5cacd8881010409c1efcab3a081020509c1efcab3a081030101a1dfe5cacd8881050909c1efcab3a081020350f0050101a1dfe5cacd8881010501a1dfe5cacd8881010409c1efcab3f0f1070109c1efcab3a081060109c1efcab3f0f10c0109c1efcab3a0810b0101a1dfe5cacd8881110150f0020350f0061050f0050150f00301058298040505829801060e09013601e90204420501fdb001d4020001cc0136029f022eb2d1b9c11a0f04050c0589c4bbd88103074c8eff89a48104010631040589c3f48ac401c9120589c4bbd88106070e030123f4ffa7f69402af031801de01028c01dd0101a1dfe5cacd888101040589c4bbd88f0d010589c4bbd8810c014c8eff89a4812e010e0a0b01fc020801fc02063408056201c5041801be010bd00201028c01bc050bd002074c8eff89a481040501a1dfe5cacd8881010401fc030101a1dfe5cacd8881010301a1dfe5cacd8881010301a1dfe5cacd8881010453a40294033415013ad0160157d2730101a1dfe5cacd8881010305aa88720201a1dfe5cacd8881010205
              else
                0x236072530440919a7ccd7922c0102c8d4ca80d02c3301a1e7b6ecfb91850bc21536131f3acc0c8c013601df100582d401935a0bd6200c0cbc019f1856d001921156d0018e062da06f0404090f6cb386021201cbf405096ccbb001050cade001026ccbb0015e02902b2c0c980d010c98060153a0121753a004050590a00106029021220c9804050c98111653a002040590a002260c98444553a0030203c8e7f0b0250203c8ed80a0070103c8e7f080060103c8e7f0801c0203c8e7f080140253a0040303c8e7f0b01b020590a0010353a0060503c8e7f08009020590a001040590a003090590a0040b4ee0250b01a1dfde92f4e09901150c9801062ca7a40e0609c1eefae6fc8103092688f8b00f022eb2d5f7a61c022eb2d5f7a61f020581d605024c8ef7e78681020401a1dfde92f4d481010509c1eefae6fc81010709c1eefae6fc81010901a1dfde92f4d481010401a1dfde92f4d48101084c8ef7e786812c0201a1dfde92f4d4a3370309c1eefae6fc8730022eb2d7a080020803c8ea83d003020589c4dfcae03f020589c4eee0a002010589c4eee0a0020503c8ea83d004012eb2d7a080080c0589c4eee0a001030589c4eee0a001042eb2d7a08003010589c4eee0a0050c0589c4eee0a001030589c4eee0a0011801a1e4e7d780cd9302b2020589c48b98b2018b04360a02360a0e029001062eb2cc82b201ae0c2ca6bc01f0022eb2cc829a01c0010589c48b9fa201c0120e0501361e0536202b02900208029002060c9801074c8ef7e78ae101ac0209c1eefae797a101f80101a1dfde92f68ce1028b0509c1eefae78ac501a80909c29dadd4afdd01d60409c1eefae7a4e54d0601a1dfde92f6d4c501f70701a1dfde92f6e985630301a1dfde92f7ba8501b90936060209c1eefae7a4e501840501a1dfde92f6e98501c90a01a1dfde92f5a7a102090589c6e4b8e001050589c6e4b8e004010589c6e4b8e004320be84e0155f057090be8490152904b0155f04f083650070290570750d008022eb2e7e7d8051f0e02350589c6b39cd8011053a0010453a001050290030453a001040290030a0c98020904f6a17c014c92c7f1a0e9040f20b99bdc8007800901a1e4ef8eb9a6ab0a1103c8ecf1d607040f8412104ee604224ee610044ee60d1303bafda40f012688db841f052688eea11c0a4ee60a0227caebc0900cbf0104829ee2f8d410c0054ee6060304df83efcdb411fb0803bafda4070201a1dfe5cacd8881020603c8e894b009020589c3e8e7a60d020589c3e8e7a60c0209c1efcab3a081010401a1dfe5cacd888101042eb2c991900fc50703bafc800c022688d4801b0203c8e7f0861a0203c8e898c003012688d4820f0103c8e7f08618052eb2c8c3d001030589c3ea908002052eb2c8c3d0010403c8e7f0860a060589c3ea9080010a
          else
            if index < 46 then
              if index < 45 then
                0xef9db4d481010509c1ef9db4d481020601a1dfe1b5d3f081010409c1ef9db4d481020301a1dfe1b5d3f081010501a1dfe1b5d3f081010301a1dfe1b5d3f081010301a1dfe1b5d3f08101064c8efaf5dc81140201a1dfe1b5d3f093040209c1ef9db4d487170301a1dfe1b5d3f095160312968ba5b0040719e281f1d2a0010401ebf0bed680020419e281f1d2a0010601a1f9c3b7c5c2c1030101a1dfe1b5d3f0a1020119e281f1d2a0010c0ba0080204f6860b0209c1ef9db4d481020501a1dfe1b5d3f081010801f01d020ba241014ee64c022eb2cba68103044c8efaf5dc81020301a1dfe1b5d3f081010501f013020589c485c681030b4c8efaf5dc81020301a1dfe1b5d3f08101044c8efaf5dc8105014c8efaf5dc81060109c1ef9db4d481081509c1ef9db4d481010401a1dfe1b5d3f081010409c1ef9db4d48102064ee60f0609c1ef9db4d481040109c1ef9db4d481040101a1dfe1b5d3f081040c04f6a0020504f6a001080589c485c681720253a0090c2dda80020301a1dfe1b5d3f0d337034c8efaf5dc877a0209c1ef9db4d48f330101a1dfe1b5d3f0d334034c8efaf5dc877f0303c685c4010653a010110590a00d0b01a1dfe1b5d3f0d76b0403c685c0010303c685c0010601a1dfe1b5d3f0d7730553a00d0a08800a040590a007010590a003012dda80080c2dda8002060590a0040603c685c001082dda80080903c685c001050c020b0590a0121303c685c001032dda80070103c685c0090a03c685c0010701a1dfe1b5d3f0f9010509c1ef9de2aea10a0109c1ef9db4d4a1090101a1dfe1b5d3f0f90d012dda80070903c685c0010609c1ef9db4d4a1010501a1dfe1b5d3f0f9010303c685c00b0701a1dfe1b5d3f0f9010c2ca6b7264001a1dfe1bda2c099011d04f6f8020603bb96a001090ba102ba014ee70ba9042ca8902b0803bb88d4250324050401e8a0e8cc290318d422011204082ca89014112ca980380515dee4d1f00e0d2ca890010204f68006022ca89002062ca89005012ca890020103bb8898040503bb889801170ba20f15058afab6800f90014f8007060ba00a0204f6f808092caac005012caac0020103bb96a0050703bb96a00104029aa29bd7d216044ee0210204f6f80f0e04f68617042caac0040503bb96a0030103bb96a0010803bb96a0050b389b8ce9c0d409ec1604f68c0c052ca6b00e0103bafdf00e282ca7bc020703bb82f8041303bb85a0020303bb85a0020a078402f0020002df0245f8f2800fc80145f8f2800fcb0106a6d882800fcf035cb28c1f1308ddac89c4880fac0e03c8e7f0b2010603bafc8002b10106efaeae800fc40106efaeae800fc60155fd80d0800fc8035d80f0081204f6800b022688d4a0040304f680040203c8e7f0f8020703c8e7f0f8021236051c0ca001aa79383a753608
              else
                0x12ca6a015012ca6a024012ca6a01b0103bafcf82a0e03bff2f817012cf6f063010581a0770103bff2f801920503bff2f811012cf5825c0104f680700103bff2fc018b0f03bff2f84c0104f68070022ca6a003042ca6a002010581a005022ca6a0010203bafcf8010203bafcf801042ca6a006020589c3e4a9c00b0503bafcf802010581a01b0203bafcf8010203bafcf8010303bafcf801042ca6a00b0c03bafcf8020303bafcf8010303bafcf8010503bafcf8030103bafcf8040103bafcf8020403bafcf801052ca6a00e0c0581a0190104f6842f0203bafcf8010203bafcf8050103bafcf8060103bafcf8070103bafcf8050703bafcf8010203bafcf8010303bafcf8030403bafcf8010204f680090303bafcf8010803bafcf80c142eb2cba687180d06a3a7b3d005b00102daba99b005af0120b997c0f805b3012eb2f69cd802040589c7b08ee0010503c8eceff222014c8efaf5dcf919110589c797b3ac06094c8efaf5dcf9020401a1dfe1b5d48aa1010409c1ef9dbfc8c703ab010af4d803aa0160d4e003af0409c1ef9db4d8c1010509c1ef9db4d8c1040101a1dfe1b5d48aa105012eb395ebd8039e0501a1dfe1b5d48aa1030101a1dfe1b5d48aa101072eb2f6f6e002010ba02b032eb2f6f6e017012eb2f6f6e025010589c7b5d3d831012eb2f6f6e003040589c7b5d3d8030730120a0589c7b5d3d801030589c7b5d3d803010589c7b5d3d801080bd00a010ba40d020589c7b5d3d801020589c7b5d3d804010589c7b5d3d804104ee502930109c29dd1c4c2d1540101a1e4eb8aa4f3d101930304f686060201a1e4eb88f3d681510209c29dd1c1abe9470101a1e4eb889ab3e90187022ca6a00107361f1050f0010709c4e6a6dcd08101bb0101a288e08ffe98c501bc130c98010453a0010453a0010353a0010a36045204030a01a1e4eb8ee1ffa104cf0901a1e4eb8edcdce304b0280589d8f0d2a405832804040c3602ad020581d6050216c602b8020589d6a3d2b00f020599d002b40603bffe9801050bd6270409c1ef9db4d481030101a1dfe1b5d3f0810304519002930456d002c2014c8efaf5dc81060b09c1ef9db4d4810203518c028c0303c987e2a002800303dd98028c0650d4020109c1ef9db4d48703022cf590010201a1dfe1b5d3f0a1030101a1dfe1b5d3f0a1010a2eb2cba68105010589c485c6810e0803bff3f001070581ac020703bff3fe07010e06020581ac03012cf59004012da1e002990603bff3f0010650f004052cf9a0010550f012142cf9a0030401a1dfe1b5d3f087340250f0040309c1ef9db4d481330401a1dfe1b5d3f087330203c08ca0010303c08ca0010405829812142cf9a002052cf9a0050603c08ca001042cf9a0030403c08ca0010503c08ca0030912968b8d861d0209c1ef9db4d481010609c1
            else
              if index < 47 then
                0xc2ca680150903bafc920d5d07fe1007068c2102068c20050c18050e08030c1402040a180ba002b4012688d8c0440704f68602c41a03e690050203bafcc20381104ee204a10d4ee203cb0104f68603d80204f68604b60204f68605e4022ca6a0120104f686080504f6b4020104f686050403bb87d001060ba0510203bafcf84f014efc050903bb94bc01053003b20e03bff28201c30b0005b60a1805b2040205c0020405c0080bcc03e3102688d8c009012688d8c0040103c8e88aa0120104f68422012ca68c450204f684050104f68420012ca68c440804f68419012ca68e1a012ca68c400103bafcb6440d03bafcb80e0303c8e88aa01e160bc603a10103bb87f403a0052ca68c250103bafcb62b022eb2c7e4800a012eb2c7e48006012eb2c7e4800e010589c3e4a9c01205229004c903068c04e202248004e104248804e00b2eb2c7e48006010589c3e4a9c00c030bc402f90302f78acbeb80058d0b0589c3e4a9c005010589c3e4a9c006010589c3e4a9c004010589c3e4a9c005010589c3e4a9c005060589c3e4a9c001060589c3e4a9c0010626969fb2028d010dc6f2028c01769dd20398104ee005b50203bafcf802f70a2ca6a005b1182ca69405a1034ee6018c020ba201961d03bb87d6080204f6b4400203bb87d6070c03bafdb4058b1206410403bafcbc04ff1805cabece04f51704f680040204f68003104ee6023101d002b00302f78790ccf002f90c03bb888c01840304f68604c5012ca6a004d60c64b3ded0010f64b3ded0010802f7ebc49ea401800167eedba47f1a67eedaf4720f01cc01b50107f201c80e04f6b60c012ca8801b2804f68603ab012ca6a004881203c8e88aa009012eb2c7e480190d2dd9d3ffade0350d2eb2c7e48007012eb2c7e48005012eb2c7e48006012eb2c7e48007010589c3e4a9c0070b2eb2c7e48004012eb2c7e48005010589c3e4a9c008090589c3e4a9c003010589c3e4a9c0010967eedba4040204f680180104f682190267eedba40d0167eedba4100167eedba4160267eedba4120167eedba4030167eedba4030567eedba4040567eedba4040b2688d8c037170c1801301b05320501321202301403320e1503c8e88aa00b0103c8e88aa006012eb2c7e480151c2eb2c7e48010110589c3e4a9c005010589c3e4a9c003010589c3e4a9c004010589c3e4a9c004060589c3e4a9c003010589c3e4a9c003070589c3e4a9c001100589c3e4a9c609050589c3e4a9c6080b03c8e88aa022012eb2c7e480253503c8e88aa001ca2e2396b00a0e02e88dd6074504b0d1aaadea0d150589c3e4a9c86d352ca6a006011eebbbd3a7cc370204f680360104f68001900104f68401b10203bff2f81a0103bafcf8040103bff2f81f0104f680170104f6801d0203bff2f8780104f680770104f680019d022ca6a00f
              else
                0x58c818ff9e00da50458c85a0105b0a85e0f14e7b690340e306f0203bb96a6020904f6f801840b0ba601a90601f001a60d0ba6019c044ee0051630330401f0018b0204f6f84a0c0ba601831504f6f82d0230130b2caace21022caed21f2c0ba643010ba6434e2688dfd6040b2ca6b612094ee605200ba809032eb2cbc0a80c140e05010e061201e8a0e4ec462a2ca6f84e010589c4bbd886020b002d15028ea9bfcc740103a5b9d89ca0080203d3ec9fbd90700138050319a7ccd4c0700a04430f0e031c03bb80c00a012688eea03401043a0502943608029aa2849dfa06272688eea00911041b080414020e070203c8e9a48003072eb2d1b9c001042eb2d1b9c0030b0589c4bbd88002010589c4bbd88002090212072688d69001990301a7ac029009088cf001f30103c8e7fbd0020705caa4e801ea010589c3dea1a001072ca68c350203c8e7fc860c0203bafcb249012688d69001ae1603bafcb038022eb2c795a806ff042688d5f61d022688d5f63e0203bafcb673012688d69001ba03079990c002f5251805cb08228405db2d01f603070c05940100791401f207014fc60598070ba60907019f86058a115d80ec01ff022d8805d70602bbdca203aa0e02bba405c40118cedbf8039c012ca68c048c042ca68c048a0103bafcb0048c0d2688d5f4021403bafcb2070807c2059c0103c8e882e6059b1203bafcb21c1d6003eb0160049601228404a90d2eb2c8f7e00496012eb2c6ff92190e2eb2c8f7e00489012eb2c6ff920b120404262688d690330f03bafcb001ef0805c5e9b204ae0605c5e9b603ee172eb2c783a0010241e686b201ee0203c8e7fc98080103c8e7fc9804012eb2f3a9a2019b072ca6820194012eb2c783a0080903bafc8601e2022688d690020104f68017022688d6900b0a04f6801e0203c8e7fc98090a03c8e7fc9812022eb2c7b8800391012ca69c02112eb2c783a003010589c3deb0a003052eb2c783a006012eb2c783a002010589c3deb0a00602028fb6dc72050589c3deb0a004102688d6902c012688d690160103c8e7fc98431803bafc8601a30a03bafc86019d2003bafc8601850203c8e7fc98342209b0029c0738a202a20c2eb2c783a00f110589c3deb0a004010589c3deb0a002010589c3deb0a003040589c3deb0a001032eb2c783a005062eb2c783a00b0d0589c3deb0a002040589c3deb0a003010589c3deb0a001082eb2c783a00f012eb2c783a005010589c3deb0a012130589c3deb0a0070d04f68604b9090c240250d404052cf590010701f601bc1732091201f407024f98061001f41317040e040e0b25000f420bc0080a4fd8010404fac0020b4fd8121404fac0010304fac00224019001b70c0401b0020407020e022707c00e140408020e031037b591f65a062eeedc090828988aa60a0503bafc9259
        else
          if index < 51 then
            if index < 49 then
              0x2eb6da8a8129de09360e02360d03360c043609110fbd8028f00603bafe90010603bb8580130c01f4010d03bb80c0010303bb80c0011e0e030e04c4e4802f84042ca68c030103bafcb6041a03bafcd6130404e4c5bc802ee1132ca6a0040103bafcf8050103bff2f803010581a00b0604f680020403bafcf8010b4f920809268dcbf6090d2eb68b9ae8400116c80c08300d022cb2981c050ba6340703a5c2d1cd80038c020ba0030c2eb691acf41603428dbdc046010589eaf0db8c26110589eaf1a88811044ee6041027c792af981f0a04f6f8020e049996d9a202bb0204f6b601d8020ae2b4860d0e018f87ce8b96052a4fd85a02300b0a04face5d1403c0adf401c10326b899c001bf042e89d3c2d2cc03ac0203a5c8ff91a803ab0204f6b2030c2ca89002032689a7a001032ca890040203bb8898050903bb889802080581d6030203c084a42e250698f7b4dde00187032eba94f480061403bcb08e07012693ddf601c3072693ddf616020001ba1c0698f7bf9ea8018b1d02942b032eba95a2b4019d03383503058a96e3d2ec01a10b0bd402030bd403040581d0010c36019812058a96e3de806c0503a5c9d7c7de0b030bd60c060bd60b0e06880864058a96e3dea40102058a96e3dea40118029006080c9805010c98020153a0040753a0011553a002080c980a0b53a0010353a0010353a0040153a0020153a0030753a0020a0b8ecdf40295031584f0150a108bf8028501018fb2d0028b0901f00b0201c29fbf840284020ba609021c849ae005910601e8a9b0c401fa0808d9e020910104f18a8020900801f00a021cf084ffe608f0010ba6090203bead920493062e87ddfde2bc08e608019c02bb01047e0104f18a8807c00211d888801ff1010fbdc002a4100fe9800297010b8edec01f1818d8b05a010c12013012090fbd9001f601018fb7c404a50155f9c5dee407f41630021972b01f8b0106edc01f8a01305c0904e4c5bc801f800101ebebd0b4801eff022ca8d6038c0247d6a69db007cb012cace2038c0103bba3d0038c050c0a0201f6210201e383c006b50b03bba3d003930834a0ea801edd0101de98bc01e90f04fac0010304fac0011430261606a2a3f806f60536eca001a80d03bb87d6040203bb89c00a03049807160627044ee206030ba00c1c02c8c003c20b04f7b402af0a0ba602b20e2cace002b10103bba3b602b1030880a0f58d940692022caf8002a80214f5e002b00103bbbdd802a60203bbbdd202a90503bb9bf602a3133606192cace002b00103bba3b602b00f428cdaa405e60603bbbdd6029e4801f7c601a0010fb2c001a01040cce01c820104f18a801c81094ee7faeff004c80f03dae801d60d4ee0080304f6800d2b04f686050804f680060a03dae8018e020191d987b00188061582a801863f52b0e2e1e003d903
            else
              if index < 50 then
                0x72021c84e1c002d60702b485ea9002d00103cca3de80410123c0400644f48039c501059989980cce0201e7fb9bb60da50201f2230115dbee86900da7050ba6041c02c8b480cea00cfb0f30160801f6060a05c5af980c87051d89cb96d006cd0203ce91899603b90905fb99b40283081cee87d3f00ec00d322d060e0f01338f8bc0b2ec0eb502381c030e10010e150136250303ce9187a80384050e0801361f020c2006361b0436180403c3f2b802ef0a3898d68fcaec0e8b0102dcd1f9fc02a5110284019c010cd401c80407ffe80c9d0150f01b022cfde01b0d53a402f3010bd6270305c4e3b00c881005a8de02d6012f889403c31003d4d0dfd402c8082cf5960c022cf5960c122cfff59c09b3012d80b9d409b2010494f9988037bd0150f003072cf9a0010a50f00a0150f005010582980d090be001960505829806072cf9a001042cf9a0040103c08ca0040603c08ca001092eea94a203b806018cac8215020b8eb3c7a6040804f686070504f68604224ee08036c90d05929c01a6020592b601b10603cbd3dc01aa06018eeaeeff940888030493f5a008c2012cfecc8036aa2204f686020f01f20a1d029004013699f207b3013699f807aa010493f79c07be020493c88035d70e53a00f110590a0020306c5c2d4800bef01528af6fba00bef062dda80020a03c685c01f04000a0823fa6d010590a6050211a9f680680d26f0a496020d2dda8c0c140c98019a0603da9fa8611003df9c9a8c7f0103df9c99dc7b05069daf8808a40e1c89daac03191ea4f0051005f9aea38208c00328aab58001f8021c042918cedca42401028ea9c09425142fa801820553a00e0536019c0a0590a006010590a003012dda8007080442012dda8e57010e560136018d0253a0170153a0090153a01e010590a038010ba6040702f6e9d5eb9407db043201850907cea68ff0e007e00607fcd8e08ce007da070ba211020ba012170590a002060c650253a009010590a0210704251628b2f8a045033654020590a003040590a006082dda8001020987f290c48008fc012dda80010603c685c001042dda80030403c685c0030103c685c001052dda800c012dda8005012dda800d0103c685c0111b2dda80040103c685c0100507fcffcd978407d80d03c685c0010203c685c0010c01f103ab0206edd02abb01019c8d88f0170418d40b0404f6b609040e9dd1f00f0605d42e0205d030062ca890010204f68006022ca89002062ca89005012ca890020103bb8898040503bb8898010604f18ca82a88030ba60419769eefd255022caac0030404f68650024f8007060ba00d0204f6f80b0804f79c0c04098bb9a9d8822a80012caac001032caac005012caac0020103bb96a0050703bb96a0010c04f6f81f222caac0041003bb96a0050d03c99e84b929c31501f6070201f6060c
              else
                0xc685c00d030589c3d9a8d201c80b03c685c0080926eb8c8001024c8ef7bafcc2019e0126eb8c80050126eb8c80020103d0b6b480050703d0b6b48001040589c3d9a4ce01c10226eb8c80070503d0b6bfa4360426eb8c80020103d0b6b480020603d0b6b480030103d0b6b480030103d0b6b480030726eb8c800a0126eb8c80060126eb8c800b0103d0b6b4800f1203d0b6bfa413010ba4120326eb8c80080103d0b6b480101203d0b6b480020103d0b6b480020603c685c02d204ee0150e03c685c00a0b03c685c0060726eb8c80010326eb8c80050126eb8c8003010589eac4b0c0310103d0b6b48004030589c3d9a4c02d0326eb8c80030103d0b6b48003044c8ef7bafaa2450326eb8c80020303d0b6b480010526eb8c80070126eb8c80040126eb8c80060103d0b6b480070b26eb8c80030103d0b6b480060a03c685c006050ba601e10203c685c00e0d0ba601d80326eb8c80040126eb8c80040103d0b6b480050626eb8c80010c26eb8c80090126eb8c800c0126eb8c80100103d0b6b480151626eb8c8002034c8ef7bafaa4110303d0b6b480020103d0b6b48002034c8ef7bafaa4120203d0b6b480020303d0b6b480030103d0b6b480010803d0b6b480020103d0b6b480021226eb8c801a0126eb8c80290103d0b6b480373826eb8c80070826eb8c80040503d0b6b480030103d0b6b480010603d0b6b5d20e0101d20d0103d0b6b480030103d0b6b480010603d0b6b480030403d0b6b480010303d0b6b480040103d0b6b480020103d0b6b480030603d0b6b480020403d0b6b480010203d0b6b480010303d0b6b480060103d0b6b480030103d0b6b480060103d0b6b480060803d0b6b480030103d0b6b48003120582d40c034ee6060b0bd2050103d8f06605019dc666030585be2c0103bff3f60a0203cfa4e260060284fa3d0114e2fab001b8070582981b040ba62402300e02058298170201f605100ba61b040ba6181b4f80014007c81120302b02559001c3010590a8610301f20b010ba601d70b279887d2028d034ef6018a080ba601d9020c98500230120200019904380194050592c23b0653ae4c0205a8d03f032ca890130c50ac5d0427f5c38029112ca89001022ca890020904f6bc01c90314bf9c01c9020581d6030218dbb401c50814b48201de0504f6d401b8092797bb80019f022797bb80019e0204f7b4019d072caf800198044f80018d0801b6e8c201ba0503c685f6100604f7b601850204f6d401911d03cafea80b07279887da630b03dae874290880081e028ae1d04e0403dae836072cfb92621830de906f0130de906f0801f0620201f0610301f05f0b300f0101f2130c30220301f04a09301a14300b3b3c0cc10103c1a7f60804068856012cf5961d0a158fc2800dc70426b585b0320101f82c0a03e6a4048d09018abdb0
          else
            if index < 53 then
              if index < 52 then
                0xf20d114c8ef7baebf45f014c8ef7baebf460014c8ef7baebf4620526eb8c820a0103d0b6b486100526eb8c82050203d0b6b4860e0403d0b6b486060d2dda80150103c685c0760e228403991a04fe86052f0380e4f48a050f128ed595d001e91103c685c0080903c685c01f020589c3d9a1f4010e2eb2c6b0b203102eb2c6b0b2120103c685c0020303c685c0030426eb8c80040126eb8c80020103d0b6b480030503d0b6b480010426eb8c80020103e601d7026002870103d0b6b480030103d0b6b480010526eb8c80080126eb8c80050126eb8c80070126eb8c80080103d0b6b480090d26eb8c80040126eb8c80050103d0b6b4800a0b03d0b6b480030103d0b6b480010a0589c3d9a29008010589c485c890450103bafc804c012ca68061012ca682660103bafc806b014c8efaf5e8986d0103bafc846d024c8efaf5e898390103bafc8038014c8efaf5e8983c0103bafc803b0103bafc8051014c8efaf5e8985d014c8efaf5e898560103bafc80550103bafc805a030589c3d9a290020103bff28003024c8ef7baec9801030589c3d9a290020303d3f1b08015034c8ef7baec9801030589c3d9a290050403bafc8013020589c3d9a290080703bafc800f034c8ef7baec9801024c8ef7baec9801034c8ef7baec9802034c8ef7baec9804060589c3d9a290030203bff28014020589c3d9a29007054c8efaf5e8982d0103bafc842d024c8ef7baec9801024c8ef7baec9801034c8ef7baec9801024c8ef7baec9801024c8ef7baec98010203bafc8007014c8efaf5e89813014c8efaf5e8980c0103bafc800b0103bafc8010050589c3d9a2900d010589c3d9a29006014c8ef7baec980e0403bafc80120603bafc840d054c8ef7baec98090e2688d48601ce023079020590a009012dda8015017e8c16060c270550d4020801f673022dda80181d03c685f20a0103c685c0090126eb8c80110132071103c685c0020303c685c0020603d0b6b480010401f40a0126eb8c80040126eb8c80020103d0b6b480030503d0b6b480010303d0b6b480040103d0b6b480020103d0b6b480030503d0b6b480011126eb8c80101303d0b6bfc0030103d0b6b48002010bc0010203d0b6b480010b0590a005012dda800c0d0c050d248804060e04020405111c041001f004ee022dda800f012dda80310103c685c001ca013cc001ec0103a2ce01f40204f6800286070c01cc01300285164c8ef7bafaa6070a03c8e7f0a001ae012eb2c6b1a801f2022eb2c6b0f80385280ba604c10c002b0750d225010581aa41090ba604ab100ba60492054ee00182070581a6211404f68269040581a6060f4c9093e2bea40280142dda800c092eb2c6b1a854022eb2c6b0f801e9022dda8002012eb2c6b1ac01ed022eb2c6b0f801ff02305d0203c685c0321d0589c3d9a6be01a81603
              else
                0x2903bafdb401bb2d04f68601a10504f68601a50704f68601a5022ca6a001a50803bafdb401a0190680018a0123d0018a0403bafdb401921103bafdb401862736040d0c045b2ca6a0020304f68011052ca6a0040103bafcf8050103bff2f8030704f680040603bafcf8010d0581ac03040ab1c9e407b8030ab3fe8007c61526b585a602120e08013612022cf5900207360d0203bff3f0020826b585a0010403cca3bae001070bd228012eb2c6bfb401e5034c8ef7c1cdf801e1252cf590560603c1dea606c53160069d01228406b70703bff3f6373003cfac9005ff0c26b585c0020603cca3bbd8010650f021012eb2c6b0b8041f2688d4805f020582985d1e0402f0394c8ef9c4c5c005c8072eb686bca428012eb2c6b08427010589c3d9a08c49022cf9a011012cf9a0070103c08ca01f014c8ef7bae0b649024c8ef7bae0b80d014c92c3e8d5f821160589ea8fce8e0e012eb2c6b08411010589c3d9a08e11010589c3d9a08c34014c8ef7bae0b63b0203c08ca0211f0589c3d9a08c1e014c8ef7bae0b6240626b6ae80080126b6ae80040126b6ae80090103ccadf5c0101126b6ae80030103ccadf5c0090a03ccadf5c0010203ccadf5c0010203ccadf5c001024c8ef7bae0b2010650f0020103c8e7f08002a8022eb2c6b08602b002058298019d0703e78a06194c8ef7bae184029d0611a401d6074c8ef7bae1b402955e02e2b1c003c0132cf9a03f0304f686043d30390203c08ca0080103c08ca0040103c08ca00a0126b6ae800b0130360201fc170130340632110203c08ca00c0126b6ae80111326b6ae80070126b6ae80030126b6ae80070103ccadf5c0080903ccadf5c0030403ccadf5c0010503ccadf5c0030103ccadf5c001052cf9a006070c020a03c08ca0320a02e8b7ea020d040e1c304a0226b6ae800a0126b6ae80060126b6ae800d0126b6ae800e0103ccadf5c00e01301e013047020bd01c01304505302d0234400326b6ae800a0126b6ae800e0103ccadf5c0140730240203ccadf5f007020bd0070c26b6ae80040126b6ae80050103ccadf5c0050603ccadf5c001034c8ef7bae1a80e0203ccadf5c0020303ccadf5c0040503ccadf5c0010203ccadf5c0010603ccadf5c0050103ccadf5c0030103ccadf5c0040103ccadf5c0040503ccadf5c0010203ccadf5c0010a01f4090a2cb1d6020801f41a1b3823070e244d4fd83b3c04fac0071d2cc0a00411268de4a462012688d484610103c8e7f08c02ae020590a002930b03d0b6b48602302428014c8ef7baeca4029704061b0f0227012eb2c6b0b201e7010589c3d9a290028c0e01b6e6cc02d60302e882b00c160589c3d9a1fc01074c8ef7baebd001092eb2c6b0b601f41202e8b7ea0b1b0589d1f8eba47a1c02e882b0110d4c8ef7baecd401bf164c8ef7baecd401ae0809
            else
              if index < 54 then
                0xbac002cc0b18d2f7b403ce0101f0029d02189ce4800e97030ba6029e020ba6029d040ba823040c47010c5f013001a802301e0301f002970201f21c0401f244030ba602930b26eb8d98210103d0b6bb8425080e9de0ee0b0430230101f22e0c0ba601f71330650401f001ed100ba601e3083051042caac2733c04f6f83d023018102caace2c022caed22a300ba67b030ba67b030ba6791c1cf3bdf3b001b309038191f6eca0028876544f0c0c45010601820b56c7bac0100367c3909cb80c12079e83b4580f0e0420363e040582d405070bd2030d03c8e7f082051336041903c8e7f08604090290040503bafc8211052688d48005100c9805072dda8001164ee606024ee6050b029401ea0f03bafcc002c00105858802bb0303c8e8cca802bb0103c6878002b60657e802c00205b7f002c11616ea1d0126b785e06b0857e002ec0401e38e9802b00111d8d7c002b20c19a9f604b60457e6058a072ed5e002ee0103e1dda002f10426b5e8a0330203cca9c190320203cca9c190310203cca9c190300215c0c7c002970101ebe08280029707028402a24c03cee8e2610203c8ea9fa8641457e002df1005d05e192da1e002bf0a03c8e7f0c228132688d4920b012cf6b2050103cca8a584190503c8e7f0c2140f03c0a7b8010303c0a7b802244ee6020e36070236063e03c7a38202b90b04b6d801cb0123a1a801d7162ea8e602991201b1d0b40186010deefb9401873c608f8fb7c001c1302688d48609062688d4860914129d99c4f8360a01f2340b0ba602d1044f8002d00304f6d402cf0e30018a0a0c9801b91603c8e7f08602050ba602da570c98500230130d0592c23a0553ae48024eec170604f6b6120205a8d0351103d5c1c8230b4f8001f80b04f7b401f20306fb860f020581d6030202c8c00b0904f7b401ea0c0ba601e9040382fcc4ec080d4bfef0080104f7b401dc0404f7b401d90f2dda8c1e0203c685f61d0503c685f61a022dda8e040103c685f6180803c685f6130303c685f6121b03c8e7f080081903c8e7f086021d2688d480020a03c8e7f082050f0380c3bcb00c1308800b494f8001052688d480040103c8e7f080070403c8e7f080040f4f80020103c8ece6f80f024f80010504f6f801044f80030104f6f804131eef9802014ee6050415c087e0010204f6a001201593e7c058041593e1f24c0101e8a1a2e254110380c3dad603da1e2ca6f202e10103e001ba0607be9003ef014ee0020804f6b0039e0304f680021d1ea2a802012ca68605041594b0c0010203bafca0010f03bafc86090f03d8c01a820503bafc86030d2ca680021622ba8019da0b04f680050d2ca682050103bafc860c0503bafc86080d0ba0320703bafdb401f80703bafdb401f7042ca69201a70f04f68601ee090ba019020001cf1e03bafcb6080403bafcb605
              else
                0x331af013602c90201fd960af90201be8f940af60203b1de04f0010bd2070103d8c802f307019dc602c40303bff3f60c0203bff3f60d0203cfa4e202bd0703cda88ea402b802158fa2a0059f0701e7f89cfc05990103cca3c7c037010d80360d303c0716ec0294110bc002830d301b0801f6061603ce81dee602970c2dadfa02870d32260626d2d8c401fc0136230a2dadfa01ec0103c380a801f4010c1f0426d2d8c401ed01361b0436180403c3cf8401dc0f03ceae85c001d60d1e94080908a7f5a6090d08aafc9ae8480116c81e0801f0060a0ba0030a0cade00b054ee62a0408abb2abb41d0308abb2abb828026b979d8b8c27176b979dd8880b044ee604152ca6f8020c0fdde608bf021fe08402a80d0e091a14eaa60896114fd814011e95978ee004a91404fac002082cc0a0020c01fba807bc021a829207e2010184f28012c3030fe98008ce01018cf28008880202cbfe088d0114eaa008ca01279887d203ea0103bb8ac401c90a04f6b001fd060ba602ca020c98018d02300c0202ca88079a01059db0039f0102d3b8039d0753ae0199022ca890330804f6b633022d82f001e40203c685d204970326ebddd004920a04f6b62f0527a1f3e803830403d0b6b5b404ec0603d5c38c620503bb9fd802b804279889ec038d0b68e001b20103d0bbbca403e51f2ca89002042ca890040203bb8898040803bb8898010601ddbe8011a9022fde02a3010581d6050211acb6d0029e0203d3f6b8a433080ba602960204f7b4029d062caf80029a122ea98002a6020ba602a90403bbbdd002a7032797bb8002a6023caccd9002a80204f7b402a50b2caf80029f044f8002a00404f7b402a3024f8002a50702c8c402e50114b48202e91003d0b6b5b403b2332caf8001f60413d880108f0114c8c605b30101bab5c005d60c0c040c248809060e05010e06190880141603f2ee9ffa92048f160e0a1c01ddbe800f8d0f028abfc00186011eef9c050c26eba2d001b90103d49dfdb0351726eb97e00193091c8cc4f00314028ae1d00184041dd1b44b112fc0d002ca012fc0d002cb0103d4
  else 0

noncomputable def retainedMask : Nat := 0x400048000000000000004010088000000000000000220380008020000408040200000042b18010081280040000020002e2f20200000000000008000000000000808004000010508004100100094005000000000000007010000000000040002a020000000400200001000000e0120000001854c4605400000040000000038852401000849106100800002010000000000240402000000106000000000020c02100d40410000002013000000800060008081c006004010a00002100020020890100402004080480000018000000000000000000004000000000000000780080000000000000000008000000000018c0144002000cc40900c04806000080000040000001100000000000000000000000010080001040140000010008002020008000000000102800000000000081000001800000512c42000100080000040003650000a5001000000080040400100004000840400860000808c002841c0202280000000000000000000000400810180045000002000800800000000800406000002000000040002000600000000000000000000000008000000000000000220c0210008000400008040a4c004200401c190002000000400002410aa0000000000080000000000000000000010000000102100400000040000600000000000000000100080600049230000110c901102aa0400040000000000000000000000000000000000040400080000000004048a001e412a293009020014200008004012160043d40b410ac87a8010a44800001c0000000040400000000004100000000000040400000100000004000000000000000000121002024080000000040000000000000020000000004010030629010020001014000a400800200004280444004004447291805a80a09800080028840806a212b0a95030efad9f000041028040010006012430731c800100008280010104004120202000000100000010200000000000000000000000c000000290000008004800010080000d10004028548808c0e004908001828c0000000200024240b0d0c9402d02290800106b0000221048309a0e00080000010001a042021301814384a0ac30240012040008000042044020018800010800000000000008000000081000020200000400090122320040000000300100030081000040000040010000013a232080002019000094000000a84000001d900000200000080000002140000820000802020000100000000814480824e000000000140000010000a00210002210281900621006a0000010000000000000000442000080000104000c24401000004c26600000800000000000040029008000080100000000002421054290005000804000012a40008800804409208a6816484021000940000002822142d00101100040100121d20000000000e10000800000000c000000360004000104090000000100005000000000080e12010181600810182004000242a044008020180410000000000044000000020050482010a8214000008018040200180100004000006114000b4008002210020001000020601000421000148000002162600808180a43820000000200a000000a00000000000000200300008000000000080480000042400000049110002080800000402000024800800000000000020001000000000000000000000000000000006c000002820000000040200808401bc58000000000006400020000018880080210000000000040804000446000000000490008200030012100011000000010400280000000080000608000380080030020080000040090000000b3a00000520e0300000088100001000000000201000208002000000201000040010048000000000058080080040000000000040000000001801000000000000100000001a02401080080208004309420000000040000200020103000101000008000c76080088c005b610100000a0021402028400c04001460000c00020000e6202001000000a048400000091000040000000120000000000020048000004020000003000000000840020000000001002045c2000000000200000008019040840000000000000000411402000154800010120840020401f4101020001000000000000000009000080000000020000060104400401000500000000480010800000000440c0000100010101000200a00140ec0513002018a9f4004860048a076404400400000878e100000110000000008800101010000001004801000000000100001000240000000000000604100001830203d2255009520009481d0b80505d429425818200002480000052501014c080880051a0a18c00014c000080020019122859000000000000044400080000000000000050000000008101010430010200253400842400e2014000010810480000440545420104108549200404726845203a4004a01025414800a29008720440001080020800102049d000021641212000524041002a012910004a2100483000000000200000040000001080000004080000a8440850b400004000200080454800000c13082000000000206000000201000090200000000012000040004a10000080000000000000000000000000000000000000000000000040200000000008001006000000000000000000006000800000004000000000000000000000000000000000000080000040008080000421440000000000003002001000000000000040410201400000000108000204400000000000000000000000004404a02a286820010800088021003520423200020130210944a2900004000028400000000008000002040020210001000000000040020a0300010c00000020002000034c40002010949048010310023150402082000000080020005000000000006004010022a1202a30005a22069000001110c00002009220011040000010000020000000000000000000000000002001d0000000a0030000000000000000000000040102000000000000000000004100000000000800008000000008d0009001000000004000000000000000000000000040000000000000000000000000040000000000000100800000000001c000000000000001000000000000000010040004000000001000004000000000000000000000000000000008410000100000100028000020000000800020509000002a0100000000000000400010010000000100000004000000000010050000000000000000002000922815200084410a904826a0081020740010001010540500010a6200124043144140a1a4010808b8000030a2182b4081a04805b05148c0092200a3f200800213260000012a30ed84894000200008100200001028118010000040202400000000080004010088000000000000804020442700000000000100000800200a0420008840a064031080a800010000000500000802c000000101000030032000000c3020098400200090080040000021820001040084000502000040000000001300000500200100080000800040000014000030000000080100030000c404000021110001000000200440003000048018048042460002c84094002020000042300800040008000200000100802002201410b402210000001102231088401080000400000081004010400200040a20022404911604044090226a10802181a4048284611aa82009e012080008400110c19048100021e3c000022000008020000080000110000000000a104000c3040e905800848e8a287c94963010000400000000000200040000020000128542000000000000100003020130000000400808408000200000000000000a01001400808880000001000008d005018a0200002000800020000800202000002100400000000c000000040000000200001102023140001080000000000010000110000000000080011008020100c0000000400b00000a0000000000000040600020280004000000000000080080000000000080821083cf23002000400008000400080000800000000000008400000000000000012830000000001021100000c000000000000000000000000000040000000000808800000009221000000000000000000000000000000000c0000000000000200004000000000022080004001000000010000000001040000180000940000000100000000000012000001000000804000014000000200040201000100002006000084000000000000100100000000000000000000018000220010000204000300000020048002400a043000000040000000604404000c20004000040204103009a000003a008008009100004025080040000002012008088420000000010000040202084c0404480000002850000000008005000000024004000026000000000000000020000000421010a8042080900000088010400005221a20010488410260a02c992062040881001208000004100040000000100100000000000000000000218000000000000000080000000000001800000400408001000000008000062000004908c1a00000000400002000000010004400000000a02018000013000002000004088862000001000000002900280000100000008000000000484010003c2001000800058080002001000000000000000c8000100000008000218000100400002e00004402020064200000000000200000800046800000040000400000400000000000000000000100060010000018000010000810080000080000000000040000000020000000000000400000000000000000000000000000000400000008001092000000a42920000010008100000002044004000800c0010009008840802122509086a1d230000400000000000800000300004000000c000000000040000801e1008102e1500002000000000000000000000000264000c680001000000400000002229800000002090c06201000000100002000440000080000100000001000000000001000680000c80010010024c40200008008000a04000400054040800080000411a000000101140000000000d0000000404000000001000000800020305280004108410000000e88800462112a0a00000040228f01000800000054000002000000000000100200200200000004000000c4180000401000000000000020102404881a40000000000004000100000000000000000000000000020008000002020102020000000200040000030000400000080020400002240008800c8008081a000004000180000000040000000054890d8001000400002000000000400800000000002000000002080200000000001000408280020408000080c091008030024040000000000000000000000000000000000000002000000004020080000000000000400c0001020002800000200000000000000000000400000000000000000000000000000408002840400020000000000000000400000680000000000020000048000002030209000040401c018000101001001000580000240002000040080000000001020010000526020128000000000000400004000000800081014c10010201200b803948000000000400000002000c002000481104000b0004110800211084049820084d200404010008850100400000400000000000000000000000000200000000000000000000000000004000008000000002184080002410000000000000000001088540c00000048b52411600030820102c008000000420900000000120040042000000000000028000200000000000000000040000000800ce0800048008082000840019110000200040000002082200000800180184044009042a2000081400000014000000800600400a0000000000a0094d0000509488a040098c069420108010000000000010000040140000000084200000000080000400000002208280090000005209000008080004801000008000000100000030000000800000000000000000000080080040290000800001608000242000102002080020002006008400000000000081218031801690000000010000800a04000000012000000000000040e0000080000000000000040000000000000280020410180010400080400208849220160088a01219200002061a1500528d0000008000200000080000080480108000008410000000000000000000200800000000000000000000004100010000000804580000001000008000050040021940000000200a0b0a514318407000000414800002000000002010108200004200800000400000008000000100008118000000000000000002000000000000001010801000000000000040000000000008008802800024800430001520200000210142000000008a80800000001000000940000500025004010020d508000080400200801040861400000000f140000000000000000400000000000302000088010a910020004832008e0010800200000000008008000000a000000000000000000000000000400000002008000200000020110042a01e440000080105902200000000000000100000000000000001000080200010000080040002000884c1051080000000000000000400480016124000040010000000000000000400000000000000000010181000000000000010001010040020000000000000000100e2010800820020108000000020000104005040000826804005002140204044020090410002293000010000000004007042421b20100860000410111480072d048286062231281800400100c0000000001000000000000000000000000021010100000800010000080010000000048800000480000001002901040000000a0100048000001000004800009210003000404202800100000000002100000460000000a0844002000000000000000000000000000000040100100008248000a0002005000020400400001120004a98800860040000000085000000040000000002000001040080200a00012088a09400000a8c4880180983140c00a0362087006804000000293040c04054200000000000248224800000082001800000000280000200010000001000880c00000800000002000020890000000000002001b080000000000000000020000000000001000000000000000000280000000000100005000400400402000000000000000000000002000000000000000000004000020000000000800000000000000000000018000000024000000000000000000000000000000000200000400080420001000008000000000040000000060a00088204c000084200000000000000c08061a80000000000000000000000000000000000100010000000010410e40000000200000300000000000000000000000000000000000000000000000000000000000000000000000008020000000000040000000008400080020000000000000220080000000000000000040008000880440880020030100300080000002805680002001800008204020000200000000060a04008000004022a40044c080000000000000000000102001800000000000000000000a0000002000000001000100008000000004084280018045002000002000000000000200000000228000a800000000000022018000001a0020002a80000004482414218005400000000000000004630080a08014800000000010010002000040010000800000080820000400000002030001c000000020044000120221200100400000000000000000000500840c100004000004000808000000000000000000000000000005000000000000000000040000000008008040000040000000000000400000000000080000006000000800000000000800000000000000010000000040000000000000000000000028044000000000000b000020004010800001000054002000000c00000040000084000000000000402200204292001a0000000000000220000000000000000000800000000000000000008800200080030000000800221000c0080002000000400002040000000002000000000000008000040040000000000002000000000080000008000000000000000000000001000000000000000000100094000000000000000002000000000080c100200800000000000000000000000000100000001000000003010100100000020000000000000000000000000900020800802108100000001000000008000000c8000021848cc02042050101120000408210020003020400e000000a24210f0001800000000000000002000002000000020809000000000000000800001000000904048000000050001210000c0000470000210000000000000000000000000000c000000000000000000000000000000000000001000200000000030002000000002000000400002000000000000004000002030000000000008000220000000001000000000000000001000018000000000000000000000000000100008000000000000000000000401000000000000018000001008000000000010c80400c040000088000000000000000082800002800068000000000000000000000000080020080200042400000008020000020002000802011024c09030012300000000200000000000000002401000081002004330020c4020001000060510000802000600000030002000000000000000000000000000100000000900000000000000000000000000604000080000000000020000020080080060004000000001000040000000020000000000004014000000000000000400000000000000000000000000000000000000000092000000000000000000004000000000204c0004100100000000000001000000000000001000082000e00004a0000000002004000000000020800000000000082000000000000001200080400340000000012004000a0000000000000000001000000000000000000000000000000000001000124a006040000041c210280800029408080011c0000000000000100002200000000000040200000040000002000000020000000000000000000000000000000000000000000000000000000000000000000c0000000000040004000000000020408004000000000000000000020040020400000000000000000004000400000000000002000220001000000102001400000080000000008020000000000400000000008a00008004404400000000000000000000040900000250001c000200000000000000000000000010000000000010200000000000000000000000010000000000000000400300000001008000010000000000000042004040000430000080000000000000000000000000000000000000220000000010002000000000000180001000080022003000000400004000802000840000c0000000000000000200000000000000000000000000000000000000000000000000000000000000400000000020002000050280200000000001001100008400080100000000000040000000002000000080000030042008000484000000000000200400000000080410000010000800408d00000002644000000002000000000040000000000018000000004002000000100000000000000000000000001029000000800000080001400000000000000000200000002000000000000000000c200800000000000000100004000000200800010000020000000800008000000000000000400000000000000000000000000040000000000100000000000000000100020010000a001000000100d40042000000000802040000040000000000100000000000000800100000000000002400800000800000000000000000000000000000000000000000000000100020000080008002000000000000000000000400000000000000000000000000000000020000010000000000021000300000010000780400120808002280000004400010000801000000000120182000001004000c00840100808002000204500001000000000000000000100000000000280000000000000000000080000803000432c400002400000000018000000000000000000000000000080010000000000000000000080840010200000c080008000030244812040000000000000000000000000000109000000000000000020000000080000280010008000006000500050000000014004000400000000200000000280000000008000000420000000008089010a021c8000020004001000800000100008008000000000200000000000000000000000000000800000000002109018000000000002000120000001011b2100080024001120080000000001004000000040000000000000000000400000000000000000000000000008c200010000000000000012100200a00800000100480000408800000200201802a28000004820200000d0004280a50001108000000a1002204e0000000000000004000000000000000040000000000000010100000000000400000000400000442c8000080084000000004000000006080000400040000000000000000000000000180001000000000100000000000002000000000000000000000400a80100106000000040000000520000000000000000000000340c20800021000000000000000000000000000000000000000001008002060a00000000000000000000002020000000000000000000000020000000000000000000000004800000000000000000000080000000020000012810810000008040449080041002008120890e0e00528a47a8000000100089000090404040020000000000018a00404140248900000200000000503f0f795000010404100002c1802900010290100060018092269339802282004800200020841480050080152046020808284c00801028401004000080000000000000000004000000000200080800400000001000000000100000000440000000002004886002047804d052410a0000010200000000000008840372000008090a21a00111f004908080000000000100180000000000000810200000001000000001001010084204040000000000000060b02000200060400010000000002000b600000120052800c00100840000000011400800000004000000000000000400000000000000200004000000000000221100000000000000030000000000000000000000000085800000002080000000000000000008000000008000000000000000000000000000000000000000000000000008010000000020000080081810144080000000000000400000000010000000181000002000000000000002000800004080030000000000006400002208000001000000000000000048000000010000840100000000000000800000000000000000400010400438000000400000004000100000000000001800000000000010000000000000070000004000004008040000000000000000000200008020000000000010000000000000000000000000100000c0200000002000000000000000000000000000000000000000000020000000000000000000001000010000202880080c00000000000013004000110000000201042000000000000000000000120000000000000000000000000000000000000200000000000000000000000000000000000000000000a004041050000000450012000088000000800000000000004000004000003010010000000820000000000000080000000000000000000000040000002002000000110000001104600000101040102000000000180000000000000000000000000000000000000000000000000000000010000060000000000000008000000000e0003890480000000004000a00008000000000000000000000000000000000000000000080000000000000808000000000000000000000004108103400000000000000000000000000000000000000008000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000600211402081c200000000018020800000800000000000000000000000000000000000000000000000000000000000000010040000000000000000000000200000000000000000000100000020400000025b80008010008205050000000000000000000000021280040000000000000000080042420400002000000010008000000e00203c00088000000000000000080008004808000800000002080000000002000100000000200004400000000000000000000000800000000000000000008000000000004000000000000001002000002000000002000000000004000000020040000120400002000000000002000000008002000000100000445000008000030000220000600002080000121008004000009201540200000002000000000000800040180010000100008000100000008004080080000000001080000000000800840004000000000080000000000004000002000000000000000000080110080234200a11800420500a08512000000000000000000000000801000100000000000080000000000000000108208000102480d0480000000000100100100000000010000000104100000000800000000000000000000008000004000000000000001240691008020008000200c80000000000000000000000000090000403000040000000004000000000000010a0040014010000000240001040020640002289310028110000400000000000240080644418801000000000080082000000000800000000000000100000001200400080110001000940500008201002328201000000000004000000000000000004024000000002000001000300000000000000000280000014100000210000080002408000002001010b4300000004000000001000000000003000080000000000000044100100800008240200842800080004000000000000000000000000000100000000300000000000000000200000000000000004000000889200160000b3000506000000044006002801424220000000010100004000040002000000040010006000002000000080800000000000000000000000800d2000000000810080000000080000000408100000000000000000000000000100800000000020024000000000858a8002000800000000000080000840004000200000008000000000000000000000000000000000080000000000000000000000400000000000002400800000020021c0926400000000080000400200000000000000400000208000001000000000000801480080400000100004000800090002220800088080000200200000000000001000000000000000000200000000000000000000000000000000002000000000000400000012004048800400001000080000090040000000000001000000000420404240020081858008000000000000000000001040000000000400900000000010000000020a000000040000100000048000000000062322020c60200000040000000000000000000000000000000000000000000000000000000040100000000000000000000400000000000000000050000000000000000000000000000000000010000400008000000000000040000008000000009000000000000200000080000000000000000000000044000400100000000800111000000000000000000000000100020000100200000000000000000000000000000002061014800000000000000002000000408a000000000801000040000012640000010002210800012012004800000000020000000001000000001010100080001000c000a0000044810010008004240a8860b018011820000002200000200000400010080a49008a02000000000000200080000100080000100084201400400004000004000000000802002000048000010080120804a814205044c11010111021404200000000004000000000100000000004000220000014100088100044800000000000080000000000000000c000110200000000000000000000008884000244108002000c00140008580000880003018000800181000030044490921222400090002024810115001001002100000000000000800000000000000000000000000000000000000000205018000002000000000008000080200101110006800220000000000000000000000000000000001000000000200000001000006000000000000000008000000000200000000018000849000205010020000000000000000002200000000008210008220912100a00000000000000004089411000a11080002001001000000000000000000000000000000000000001a0000000000000000000000000000000000000000002020020002858210480405014601000000018000800000090028c0040096008288020a00008001000000100110002000004008001988000800000000004450d100000000014000801008000080804041200000080002800000000000000028c412000001800000000000000000000000000000000042000042000800000000200038000002040000004000008001002000000000000000000000000000000000000000000000000000000000000000000000000000000830104000044060c00400001048040000000000600001000000000401800180874c00000e020000000000000000000a0000000000126230000011132006200060002400044201008000400000800000080000000000001080000000000000000000000000080000000000000001000002000000000090000000000000000004200000084000000000020000100000010000000000000000000000000200003000000000000000000000080000000000103000000000081000024000008024422000100402032000000000000000000442a00206440010800000024001800200a060041481000480040008050440008010104280a0000600200200080400004002800000010010002000020040a410012080888048200000000000000000030050400000000000000060100100014000000002080500890000258018840a20ca0220100000400200000400040040000010000200a000000000200000000020000000000000042100200000000000094942004010488002010004800062400002000808040042000447080140001000000002000000100050008c0000140291081000800080a14414000480240000001488a00b9812c0ca04000004400000080000000000000000000000000040002800010000000000000000000040c4020004900a35a4034a1100080222010801400002225120a2008141224804400248c25228a0002000000000140208c04000100001000002000000000002142000000000a000404000000200000000001102000200800008020000200224120001c234084001000180000000004820001001400402810b80021000010486010000958008501000101000400100100004001000800080000800000000020280000000000002004104441088040000020800820100100000202088220000a02000308000400020082110010010e4c02010860008000000000000000000000000000000031003021504491c24160420808001000021142000020082000888220488048d0c2204248008000402a600446483e1204880850408
noncomputable def retain (position : Nat) : Bool := retainedMask.testBit position

noncomputable def longMask : Nat := 0xc20000000200000004000000000000000000000000000000000000000030200000000000000000000400000000000000000000000000000001000000800000000000000000000000000030000000208000800024000000000300000200000024000000000009a00000000000208002000d30070006141120005810048c0602000150012100000050c01c400001c4000042c200000100100054808101081110600420218418780cc458402200414ef0088fe4012080000036044000e8cc9c0040000360cf0c00002529f3dbfce0e04060d4d424000c2ba03041000015800002010804708bbe3eda0c19d25cb20200200808750e021e0102d8068201b3fc040088b801801000000019b330400000d64018f0720e120580204280000000862800d3277fffe94a7100af00179a0040080ab71a64ecb3f7c6002081bb478074c104003c002420060fbfbf0f18bc5c8df83c23ec271e000630143f1ff802b99b5a2e219148530041bb37a4377ac709314200802309600a11cdf003df17ebfbbc277c3f7ffc147cb127bb7f683e1ffae8dafb3e74e0900d10f3f818e13c1c529d844bdcfcdfb8009bcff4015b3e0f2960ffce3aeaa007eb3eeff5df80cf72bffe8bb396cebfcf3c57ba13a2610413f87c8e004601fefc0582f312108fda56dfffbed8001c00f17f91f6a5ac87ae011060620c940c043e418679c00005fbf9a507ec00e805c60f00083cc04006bc78fefeef71be42e960dbed26ead7ee22e720db1248187a72325fdabc4f6f4ffd081933fe01fc73dfdf9e0de63ff4681c035be63b143cdbaf0987a01c0f7f16d9c4000010d926132a4723cad5050e791fe00141b30d6f78c00df5a04307a1a06ff0da602c400202200001011003c04e0bcfe63e01be27d7e74bdd9e3d45ee5c74eefb0c9b7a37fc3f8003ff967a42d2446dc0fe87e83d4e8f81f6f647fff4c3ffff54f3dd8ff5eb0d9c2707fe7d1237ec0b35387deff50319d4e35b0e1e4b43b8ea774fcd381c6026c80d25000000000000000000000000000000002000000000000000000000000000000000004002000000000000000000000000000004001122000000000000000300100040184000400000c0400400005800c0000000800000000000000040000000000000000000020000000000000000000020000000080000000000000000000000000000002000000000000000000000000000000000000000000800200000000006066400060000400000000000000004a50000048000000000000000040000800128400000000000000000000000400004401100000ecef2faac3dc6ffff5e5c707f621fa7fbf8fbd7f6fffe7807e8560660980110000f41f0d0c499c04204030047f13b303fcd8059300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000a000000068600900040003020000008000000000020000000000000000404940000001000400b2c0000000000004000002100100306200387fc00041120f91006300000800200000028a006e1008001000051a007e00142618403e000208200000801802000400b4100000aa0a818106620600004020640970000001a0800000000001100800000000040000204000000020000000110c00110010000000000000000001001f06f1f9e001f0301001e00bc3f30e03285f6eefce1077300172ee2300e7fd0511b093278f0defe20ea7b60641814d1eab2b601ac794229b00215cefe20fc3f007e1cc1fe0c08bce2d020e260614f973bcf84478fbff9e0fa2266074d15f8cde3c7863601007200000d0c82004218d4ad000a47841fb8f3207485269197dc1c0ad3c01b991007a380000e00080707a000180000000040010006c39f0e0e0ce0001000305962094100400980383702c322d808200079dc06d62dfe5f9c74521f02000681fbcbbdc7e7007439bf26d841f7d800ae00381bc30587ca82b802007188000000984400000000003af84e2102233042eebbf5e02d53f6bf3c2bd81b0e432f0c0adb80e837d01df8b5389002d66a1c44840e09e7260433ffbf0cbf058619a2c84001e456206b1cf82773d1dcf019008021954ee7dac001ae01a4987c21488f424d000000374010115406151205225f2291d81f610dd4c826451003380441fffef67409a2ce003b97719aca7ac0000407ffe6080f81dda08588400088f043a04038808023479e1e3ce8054e424c22000001904743402000510066100000000024808080068ebbf006001040106908d0920003f4040400032000da0080d009000231020a003401bc8000a0f730184050037a02d900003ac88201f8f4236c818130135064000002040001903e0e400c2d000000388664f7ff92defeab0f701df87f9fe382e87e8c3eee6f3b9e032b9d1e39bc5dc1323ea1ab9b00027cf4c76d3012461800b003606c20cdcc343de6b27e1ac40798cd0e3ffff2406e3dc4be28000403940004005e280620fff7d0360f3bf78f518000638e07bfe1c00ff841180efe098ccee867775840e86844424e0c24001009140610003e18059c72444c244702001b43b8f1fea03bca9ec21eff7decc61ffff808607e293c0fd3ce60e731a4b440000060cc020021d8a00401ef80074a370aa00060030ffad0f88900020000c04000800416000b1f84001380008000000070008408136028f075e02b7df00ce00101aaf900438201434003a803a0403a10000001ffc00def866fff053f7d9bf91a4c001b0040403002200000040000000001c8024affbc7005eb8383f185cb03002000162e7cd8fbca8f300353000033be52c8013e220100031880ef10b18887005465390e502851580a38177006fa21f0e8ea27005301400001110a03b3b80a82f00030432038190600004c006083d018110427f89bff44501bf8e4082484c6d0000203d8b1e85001e3385e167b090f507ce21a117ba200782f1fb80c01ea4400c03c1209a3e250180280d8057ff28b68fca64fba0122b7d8519385672c09041208a03914e5e07c060390100800000000000002104403800000600ce651200063009c7ec0762bddd42180803462607d90021c4174c000700603d236c44403200800420028000000000dce02b00100000600205f08642403307a1000108080000000000602206000000312001020023199820000000240000050c283420c10089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040faf2f0c00f3e067e9324effafe01f8c7fc18f4029c1f91ffe77e337183807f80be005de143f143e697e236e41fdf7b0ea607f05fc8b4fbbfd3f016fc0bebe7bc87fcf95aa83c02c7ca3a7602f897f3f781ffff1de1f1a4b90a02b74f8f42fefec1700c4879ab25cca200401fa3867788ab8f968ecba87ab397e00000001fdf67cfffe2f7b3f97eaf85b87807f30fde5a17960c0507e6078e3046803f5fcfc7e0047019bef83f7ffdbfc1d1e384001d88127a810007d7c4d0042583000000fbc2e02debb1fefdfffffa1fefbf6003c00f0600007fc1df800e000214988ff7733e2077aa43ff1fffbfe3c06ff3f07cdd7140fbff78afe980428ee028401baf0fa77b000000005cf74003ca40071400012410003550a0000e3fe8200ef0ba0c0000030dc27200c14010c8002a80000005c03001ee7910888000c690300bf0c1f2354478118c7fbc830f028207ca2c822420000002f8bfcfe6000d3cf4a7c00c87350017eac2f8015440426be031b66c100079f7fc010fc00000000000000002a680083fc00e48000000400004130808015ecd80cc100012435e8397b0000af8968823a1c86760cf8e7d35ff00c6829ffe369cec08033fc7e270030000001b0c0600000107e800021005d4000020008000100000040002000100000e804000ec00a800000000000404808007feffeaff7d05fcee7dfdf80c4840020000dd03c718052adfe3c5fdc84d00000003c0081ca8070628b030402080fde80359b6c7800026027f845ff6dff7f96efe7fff1ffdf6804dbfffaa4f0001422d98003e3fd01febfee002e21b78623f0a38a32b84800000ae2c28140016002201ee9ac809108219e00332e38c9876010f00110600000000302800000001f809f0737a2200283283d45802188410406abd01650b40008dc50000c5c042200300024040640024b6038450004003f42520060008002011149104388659700e0c003bf616e8c322f079946d162cc01280000002f1c341fe00115edb8002e00a3955ad0c989fe00390390300bb8126daf3311c35c02e537003b480b269c279c140c784281800063009016756a0380109810000003006204508b0003060110f3178ace071123c400009a3fc1fb901c4861f3741fd26600fbfc023f3a02000010741a708a01cd72014d1fc70260b0f0201000000000d718069002d25898465812756a0003f78160000000000080072801e001100768d5000a4a620bfcc96000061c1980051079044a4080238200119820000005040ca38818000113200470522be292501040810018c002004062e87f70422200081321053be3002020340e41c000160c84004d300a4b1e98079180200011000030dbefc88fe3f0ab9119a4a9fc5f403032f2d6e0321e90007c1ef1c0e9601f7e9c307c03803fffdfe600403ff42145085aae5f9cd99f5edc005705f3b6270e1fff0c7057f7ffa7fefc01375ee7f3893ff25817ae54082dad19e23880470c47003efff4ca807c4681603907ddcd3e608e7e3ec03daa203028d28004061905a40000c30b244f472b003000000400000c02ee430d86c5387d0a000f20348804c3f4000160c2a080891f001fbebfe000053d0040840c0000c18c40201400b94aa0411c00020647d3cc50f814601be0600c3d5b41e2f860e02800040800d4307383c00381000cb3d4f83600082490023a2d43b000001607155e75e127f8044230f9d233e800380025f7dff4000067e40248360207c49f060358787332e0060002a1c0806dc2c6c0925cb007931b9f89e06c23e21fe00003e1c831160a00d1a30005e9482df421ce0967d1264f382fff3bf70e7ffdcefa691d68b6559faff8355dedeca83ec042003e4787f0bbd5ce060405905c188f63f3fb40021a04270921fa6d31175e2909738803c00829298065b47860c110a441c02200005213abc2fb8800ba3c42902640252cbe8ca00df3de9ecfcf0212043c35ca00080102386008ea00027106d63021fc00204e14420e040109139e83d0c04e03800cd10803ed40f871ffa2d7f779428002fcf0001014af13801f80805dfcd6152abbdba75008781c03c9047401aa05367f07cb6242c1edcea6c04130a818000200006080090201d1284fe91b9c2480482000391e3c00932947cd0008100a4771f7f97a2d4bd89b4409169aec0000020040000df00004103a0011038809c14438f01f80a0600780108100000a8400022c6045f034000c80028000000021dcc003fce9fc1f1e83fa3ee00eb1d07e03cdb6004600082010000010fb54beee9f3e4d009388a680a384e508fc96592000000000007c7900c505441b80841a4c108000000800c00003f43e3c76d9ca4770840000000000000d808286400000004a99d500f8330000000004009041a0101011405a04141840000016000040080338800401400702a94c04000001983b02e400fb00407c3e06a141c0c0080024c7e01000000000010000782400e200088102008c00319401c2381802080076313907f0e180022003e8209a640680442005f2f9e8ba611f6ddb89fe9da0e8c1977a75039c9d010060200200022de57cfc76a102080100000000bce7355c6e7a43a6b009a0803b7f1cde38d1f61b4c001020403e1239bcecfa07cf3c8f5a0219b9472bc0a6ac8495f7e000020208110210000793ff067480917115ffdea001cfc07806784dc96397e332132e5c83f7fcf83fec0524031103e408078216cbe8cfbdc804007a0108140709c797e01dee3a25a22fdd2ec0804118a0800a89d02002e1a004c6cfdf5a7fe9f87f3deee303f7dfbf0e01e03ffc0087fb62360f705721fd28dcee9bd7fe1df1915e04760381fe0ae56123e3e3982e9100ebf7f4980a59f31070f009fc0bed862eff293eae0f3df00a5fecd6f47fd9c07740df7eff32fba7f7779fe49f77b0f3ffba63bffcffde7bef9ff9fe1adffbc10eae3c9c7f9c09fe87b00e1970fe53e47fe58dde03d5ef1e80e6f41ef67fa8fdd38f6e2f15758786f18485c16703df078c0cc302760fff7c3fc7db43f0a1fcc83f8f7caff10441021fe7a5f98720660e0410980df7a37c15bff4ebdefffdfcce9bff2cbd3fcffc3703c61cf860df9d631fe560e609060d2ff83894e8b93dbbc777c2798bdd6b6141777c0282d00124240078c871cbc372082020801e1fb85da844f831c883968010400632040d31388000007e017c8745ffe685c7bfcbfeefffcffdffffe6d7009cbc1c7feff27a9f97fdfbff3090ef13f1f877efbeb36ffffffe7fff3ffeffffe5bffbf7ffc28b7bca9a7c077fefff7cfffbfffffbfdef00f3cf6f3ffff3fff679e3f9ffa3f77fbdff01c1f8fc73fffebfe3df78e51ffc07ff7fe3ee8fbf713e9fdf3ffdfcffcf3eb81a903a37ffaa9c2f2004e35bfb9f47efd01726208053661246a70ff8fc159800000015ae0e98ed503de28c0100001d18440906c0000008000004204800900140a89800000c0080386d028014c0003e478f53800f99c783f86001c5a8c0e0f821231010068000384a19a309340000ffbfbf8fff3fefc3fcc00811800088303000100800200180086080000c059c80020cd000a10e00000003810002277e237cc0c0602001f08822408080800203a40f030228005501ef2327158dc3950033b8085473a44b591b0783318047dc0d3d3a0718fe267bc85cc4f26316014e3003ef547a983802253e2481a00085807fcb8047e440005dc00146846ca218430000140f304e6d08000040700001472241601fffffe3e1ca1000c4800800ec7899e80000e40004000020000800004000e3ca402c1906126804000003f88721c3c70408f82203c81c8560463c11b71803600c0902846bc599086e39f0006036482e2044458da0660e2047c110c32f670440840040fbffe7e0b74089275e6c003efebfe3fefffbc3ee87ee07fbfdbe0efcff5fc7df5fffefff7f97ffe0f387e3dff9743f4f3fce03ee36f080f7bee39e7eb32793f8071fe1839ce2b1c8e780fe60fd808ee01090100708180800380803fba6c8057c75583179ff11e6bfbfdfe3e3efe07d9eefd83c0fbe81cbed5f1d8dc68c0516ffeff61ffaa373ff87f400880c60388000012000000000092020040063100026fe0048106a880104000007e68af000c7c089bcc3e52673e0000800008000c45501daf3ebfc383e1e0107112c4fb8fc76caef86043b801121809803ce5451400016a0bcf872c18c72040c61a7ec010c1eff005ecbfa65b0217342305abcd9e0fa5693e1fde0191858e7e73de74b085ef80803e8052447fb6070a200085ffc8140081c501bf9fbcd71a83220808000008e24121fbf4030d8011c5003aec4883001b078d8ff7e8ab07f8746e47ffae1d2f2f1b5e3bee04f81c41000014e5ac0028008404210904208002042c23c8114265094001002028849f7e27fcf0412001f8cca30250818080294c810d87442420111000808a080d4888941102c001b20da0002239669dd00367fa245000091037bf00601d8078d0708360c2000000828041084238001000000398e66c2ca8191b40000020081004a0f52014021c47d622112c80480cfcfc1504f044bf768025002640f33240a5520081800810e0184c061020801211708400087b8c20404d283c081630e5800484712e7d5e6f2d7f158007e7f0ea229bfb4a008cc0034232603d2005192a21f05819087f356000037478341304200cc3df81a0d97aa207a0000404e0007c0cc0003980044080027afaffe377fe7dc2bfffff916dd57077ffffaf9fffbf7ff997e0947e8000f068d62c358fc00f481ea3ba08003dc511e19255f07fffffe1121898c400e0210e0404101003c0f9f3095c03c0200c0000067ffe7fef7ff7bff47fbf5ff877ffce3effbfdffdddbf4b9f1df27fffffc1fffedf7fd7838c079faf8d56896e280fc000183dfdcf80409c006701200e8fd49008404313fc6f13fdfc8ef021cafcf7ce3e5f80f1f8bfc5adcd7f27dbb3dfbf5fff1de7dffdff7b9f3fdfeff8193c83ff7f76d9df6ffdf7def7fcfffffff9bbffefbffdbff7fffcffe4f7df81fe798d406e4f84d1383b047ef1036fff83fbe00f01da3b0644078bf0060a01007ef9fee7ff80274073f3c9f03769100de34021e66fc11f58b1de40373020e040eff2442138e1069caf043e1842141651000041007761fec7e7a583ffffe38f96060ef3c79f68207c01f0007b2078800002020d3b50200062cc00fb78724047f6b88800173f69e4004540ff6ca8ccf1840008c0000048400404009dea403262002800000002f3000000a0001200109f28b0b40896007c61ce05019c64a058c20ee0a00100f123809001ff436000008047cdf30fcb000b8620c0602bc64ee181c000010100007c2841f7ea438f599e3c83ec58ffcd0b440e64b0c644bf04fe0ff7f45ab0d0bfa59f7cd00a824110e049200a33200ac0167309a22443b4000125e0c4e0a8dfff2fdfffc0020186feff3af003fffe8f8291e4285a37b2a14268be06865e36cff7ea47fbf7ff78f7076239e0682083f84e9ded800200704001b41c110260005c01bd3f74032489fc58061cd3ffe058010000af800081065c79284019dd9c1110800003a10693014020003e14100ff01367c83befc0ebc00000119a1008fe0fd8ef500410000080002000862020080034a00107e6e23028b8100e2086103fe00ec7b0200062fc00470047867708039404041ffc79986772a00000e1e5f18866bb893de1c18cf9dc25c001c3c0044078005001a3530c003fb81423e7f005c000241903600570c1023e2033b8928fbcfdccc130489e0001c1060823d000441a8c860cf00e012402840207fb1f80021f84c00f3a05e00311c4000104c078029f8c8a800d1890000874fc0020e17864821bff7ee446af67c2e4808ffbff0d66f4d28374407dca0e0341e129e0c121800200682204403004002c020080284820000091710009f804443dfdff0ffdf7fb77fe405b68078ffcfe84787fffe4e0eba0ae8ffff0ffaf83659ffb0fb78798eda080d301b2eecf35cc5909103cee5fdc3d994b8fe4201149039c7120020064c34003c204c0803778381f86a00607be7f59f0079fec77f3fc81bf3ec878fd5fa7703f7ed97fcffefeec7affe1befb013c7f7f384419088fdd27ed113c887b7cff844ee3c5c440118138a5877104014df0adfe3c475823a99019f1f73c8bbf32ed619d2dec6e57c420052872fa4c9f7025f70c1b78caa23d0fdbed97321f6e1f14804bec1fb6a6803201e7d42003240010100000ca2c13b30369c710dd85ae1e83f7405ce103b40010e3bf4b6105e4887fb7f5bf80001f27c22c6eb068c9b02800fbf6bdffde6e11009020136b63e7a5e0000700308d7c80dc0c00d3800009130a45740940099813103312088b0761e07c7e423a5affa33c00039348000c200200007c3d8ec7031e0110606723fd08f982cc84fc989000b349a22400001f8fc07de3fe7afbfc277880000007ffbf9fb3fefee07f5ffae694f83873004500016000002008000082000000200a1bc06871f81041e96bc8ca700000d1c45c02143346007d000037dfb7e5de4390bf28e6019903f88900002160a48c11bd856ec71a7dc79d4b9cc4a86df8ad12ee84042112ca00c704001042e1428b02e66f120091f39dac801e321e32000017268ae140402682ac5701e4204100020073f1e90114900410108001507c73f2d4b0b2363013dc0d26661cc704000406f9cdf0f3e6adc1fbf6c6ff9ffd9f07456572ec331034df3bfeff2ff7cefcb067ecce9f000900201f3d00014212027e67c86463e605cc2000f98da9c01810099e08500d7778456f83f634fa04766f4fe402dcfff01bd96ff71c9ed306d4ea7a3ef8fd3478339a84222c226567683ffd44304022c00023c46560301af8b607940000010004003790f0c08e1280f81b0c8803e04a01fad940049f03a580048199c00800858c01012a0016d474000c2000000a105216ff003e002560018f007a40063f587f1df11793bfd5e1000cf379978883c7b18300731dc038467ad03d901b880508c3163a78208185327c2221d80506546cdd0c4f9973009080000040000180440a02c80000040140004200c43d80a014070001bf31bffcffc7d911c7fd0b1f881e2f608606846713f040fe1fc1c46aea4404a7d9906a18eb71feb7d35b3dc382e33bd03840e849be04004b4e2803b308001006602610f6f9d0d80863ee600761f2ace801c01201840181e00e7870000000200088007287a3cf8408440020627b5bd0381f922fe04202c4de5f0219480207d4e7404740202e4979506ee47233a97be81e6e21ffb4909b9bbbed7e07dc27b3111e0386bff9fdef3e038db58005009800000403663be1125611002c000023de9007e4eced4926a86c03b440b6810434484123ba339e5d4887f1f7f0800dab49000176fd64e81228c082a85000200196100062076dea323bb5dd3bd6f09aa001c00400046005c407e80283f1c000000000000011e01f2ff1ddeff7fe3ff6ffff0febdedc7ffd3f4cf6f3bffbffc01b8d577f7f9feb17fee0f3dfffc5a4ffdbdffffbffffe1fcde0190c0010030be00e080687ff0f9da407f6341a0ffb420007530003b8463807900411bf0878002000fae40f8c80480ff211e4120e980004000fe4400000804000000e024801702113007111423e65a827033405e3a23cbe19fe0a03a3c9211fe02a3eff01edf1fefcefe5c0a3793a3439c08dc92264c600390207be806d429617e2003b00382120000b000c09800fbe1e000101b10400009b96174020820001c8d79cc800c80067c7800000000401008040000000434000504840990fde83dff3fff3fc7d25f092a001400100003b0201200115b80000800e9bdbff82e1c1e0020600020100600004c0000a410000d91d1184f79782065403fd9ff39f8d27801effc247ed77fffcc7f9ffbffff07d617fc1fee1ff31f9efc8f87e3d4fef9121fbfd2feb802248680088004b870045075e5fecc037c0f1ffddfefb32028eb5fe85bc29741d61000a80840edb8f048324e18f210041303e1cc3a084824d3c08de8004404000000fc7cfb3ecf6a69fa1ce48ebc3eebe3e168c4328004128fc6fb5de3fb7dcddfd6d7fffff7fcfffc7ffffff766f7ea81fb2f7c6dcb19c27f71af007dfde31dff20fbf4ffbf3ffbffff87a3f65fd0ff7ff3f7ee03cf9e7f9ed83ff801fc0704a0871f67c6123b24846019a3580008806301d0e54e390060000320001f800fa7003d87c0807e2e07201280200347e49613451b1fe8fc4f902110379502196021c9800e0126043f33894011000001bf0200605052108011a76788704851d040000b200100000e1e3fc9a8bcff88f2692ee3decc1e86013f04507950004900844100743e5ec87c7f08d28e3800024e0f83cc0e2020c2123f414007effe74e8708c2308874800800007a711a93206fc5928f0761ff235b6203c0200093662c8c406318089d644001182b058e41a191f8ccbc1c97e7c1d8450203beb02d8ba40df5abee039f3d9e000e3c04c210000e08e02c4001e400a05cf4525e0fe5e2dc78e3f86043ec7fdf3f6f0208000840061411085c2b720612010200412017dfa87800fb80021000a007040000000004100001d80000070000e400045b6ebf0601bc1000186101c80c001c5019fff4a1440c914c40001039f768600800e0410092c009de272382800000090a000007078867fb34e000020c020e08cf0004000200e41a83843f6c3827c1107a7f33211000312cda79067ce50ac0339901b0f0e00825b1c6c1015c080bb0002211b3c2018024cd1ca3e400000002018fc80f0845e046e00f8837228c0006330061c0400468a90e1000000000a210640000000001be0647da02039c8079ff917bb15fa0218e4000000000a0803c3cffe60ea5cc8001e010000080000000001fd77900142003c5080001003f862448bce0002a005c8041094000000060670e421001f7f8574800080004003090000000501e8202002c000200010000880081aff87ff80c2bed0cee01000000fdf87f0bc353f70007c41febfecfff9a0037f87fff00080400f34e8880e01fe7ff17ffb7f7dfc9bf3f5d400fe0f02800fbf5011ff383e9f087fecaf00befc8002ffcfc05006f00040220000005ff00a6677e17c3e65eff00c8fac8011f00e066ff04a4ee0361ffef11fff81880d20006580000fbf9fffdd23401ff4457077f9e6f7c1f004860110c6141b0d50cfe1dbf3b80dc1fcf56a1c3d3750f0bef03e9ac09100e80807fd81e3a0ff083f8e7dc3890188e0146f0fcc71c1e5dfd03b706f90883ff1007c3f03ae7e0030e74dfa481fa1fc0000fc01a70df007c4cf8ffc04484f2b703212206822f0208000003ffe7f3a8320e800007df01e1cdc1747010f108d7fff8f7680400420203f019cbb9c077c174063a000e0201c0efc829404230086f2001781697dfdfefaae1cfebbc016ffeef2e64b0e6d8454244eca47271e0cd8f7fd6fc0d5e38f81ffffa3c3d3647f00f3064091180fed9d648642db2b066b400840c073a7c80380163f718835cff7ff6591b2e80f1ae0f193ffc71040401003413c81021015400c000841fdbee739f3060e7090f00a2d0211440007ef416250710200b002457200855214412182841f7ee1e07a7e7e38f31fb087c76eea3e4d8493050821a3fcbca38fb0463287ff84a1797011ff101817020e25844251249d9ca1040f27c67802a6000031c03635cb07d1130502420002c08140048383008007070e1a003c5d01a04704607241500b2700ab079f3d3e05f760786cfc781fedd077fbfdfee003cd90632010032038648600040e000020020e608f1de4feaf320980019dd613f2085380761c71d8a0201fc7727c358000ffc1a082804200030400400039f3d711f5ffc7ffd7bffbabdfee3e7fcbb83aafd001efb20c6600407800007419081a700581f488f00ab48305f03905040004e001020660001100000000f3c7cff1bf78e7ec7f603fb741ec330c006012028800c85f9858214c8e1020c27c010564ff71b498d911d040483ade3bb803848c542fc7c140222b92a16240cb22b83817ef3c9e50ddf863cbe31a68d100e50f3654790cc3f404e8816ed5885400000608250fe1792dc846924664900000000001fee4bf129700311780c000009010002030157cb11881044049b0440200460410a205100440823ac00d9387e5d81a0103328031909d0013340277ff655efa8010c50c281800020cf98fd88002010101001000620600030047070b843c406800ef1d61e808f0abc007e949057fff9bfb087efcfe7fee000e023280c545a78fe041010a68cd800f83b802a00a0bc2260cac0100100ffafff30f5c13009d86f9ec21e1000000000000003839104cc09002cc232f0c93c1aeb7c7730182c220024ec30046a0047c01f400e0101e2800e20600346dc70e0a00e433005ce36060000003406270efa422b801fde7e05c23c5fe65b361efd52133a64463a60ad8380018026111eb8aa38c3a7b31f36e44fa00223c70c9e3bad6f331c7e9e4728a3b82f0c1fc01bff4fffbfda31ef770991d5120c70c07fbbe76381cdec03e50d31d0246047ef4ebfb8a811f6831310aaf0588021bb11df8ff7e920fa8c1ba4c7471bfdf28bbf7372cb73afe00bb908440fe7ffff97460805e41c1105cb486400080000ec00453c3de43e19f1f021fe7abf052b03bd1671ece44780050eceb841162f344176c7b5e41a07c3eb2c9aba5bffdd85f8503efff832f731f005c1540a0756e86170971d085c09cf8ad4002875a02706a59f01a75fbdba204fabdd4311ed3035cc800a11f818008c5435524503bf38fab9ebfe7fa364d07cc6ee1a0fe96cdf83fd673edebd01fbfbf17f00a39d57e30626107000b8419b947700861f07833d817af853f19fcdfdc3f3ccfc0f71bffe8e8204353003fe70b7ffff07e8087248202fdef86be00180004813a83864804c501700e3064005e63c44c8e232680c1002044104603070f3386008e13017620d0182efe0405847281dd05bf25c27e2aa628080c1c5981223a3484d3003e9f0fd96ad8fd91ffe81ff89ffdbfa48040407500b819a75c7bfe1668403f15e7601fbc5cbf5cb7cc27fd9c7d60bfe5739c2712fcbfcbce72d20c3018abce309000000030c3d055bf75fc7faf7667ffe502417e8a160fc7fbe3e008006001001a14078987509db408478fb15bc650232c20c062012000a610d0039dd1d5bf3f9f8040fcd33eba8007ff06d9dfe7c7e8be18633f933fe5bb71fc90e0159bd26108e5626780efea6ac9ffdc90dff34384157fd83fc1799f7f9ab9b27b2eac2d9998d1bc9be19d68f9efb70cfc69527ffeb8ff62e8ffbce8002094040502308d4f9eec9a252020280000668033a1878004203ff7ff4efbd7ff9fc05e390a7e831ee266d0d9d8fe33e7ddf921c858cba03c38d007931ffee7abc230239f1b783985d0442116a07a200087dfee76028008ffff4501dc0e38340484808003d405a6807ef14085a08398711017650826980a468118209cd1fffe94f0e89835a67feffdf03ff240ae00643f583667e2748030e50202bdc8c1f65066200200664910f20143132c5d189a13838fd16373f3ff8c6fe703f068765888530f61ef872b8c24ea7d02f303a0e960e864878c81f09c7f64fbde76223b6420097bd689031312290638003b86004240c8103a767605fce6805879f7f882c218000280880f0fe0d1d2194004810005217ffd3e7b8ed63507211c9082e889fa1fe7f79abfacf36edf98a207fffe3d182641f324070005cffbb80e2bff0c6d6604c3fbfa11007b521bec8f7093fa089c2f423a3ebbf205260a223f3603fd053be053b43822031d02728245ce383c63b86cf67fff39e006a021b10b290d9ecfff91fffc0e81dba2000125a331a3fa110e48608a180f11537240f851f890e1c127e4d0c6428084873e000e2d03a5c798cbddf180070fd049044490284810d1c0651e10260100a819312842061a1e90ecefe3ffbbe2f7e3545258b1162ac12213fa85a1d917308e070000de43bfff7fffc78001624037941800104534af8a95995114411e8cfd8a001de05399001dd80f2a404201df88539c0059483f01ee02cbe0500018000080f3482a491402027adda71040080006007477500c4200040078b308800313000080081200028011c00008181211e9d112000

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
    fullProgram.check 19 initialBoard 90170 99141922746244913 = true := by
  decide +kernel

theorem bounded_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b initialBoard) :=
  W402.OrientedMemo.check_impossible world apart W402.MemoData.retain W402.MemoData.includeLong W402.MemoData.pivotWord
    W402.MemoData.referenceWord 19 initialBoard 90170 99141922746244913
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
