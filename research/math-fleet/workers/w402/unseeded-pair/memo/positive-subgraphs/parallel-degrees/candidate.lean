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

namespace W402.GrowthProgram.ParallelRows

open W402.EndpointMasks W402.EndpointCapacity

def degreeAt (board : Board) (word vertex : Nat) : Nat :=
  if board.size ≤ 21 ∧ vertex < 21 then W402.ParallelDegrees.slot word vertex
  else count (adjacent board vertex) board.size

private theorem count_adjacent (board : Board) (vertex width : Nat) :
    W402.ParallelDegrees.count board.bits (22*vertex) width =
      count (adjacent board vertex) width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    simp only [W402.ParallelDegrees.count, count, adjacent, ih]

theorem degreeAt_correct (board : Board) (vertex : Nat) :
    degreeAt board (W402.ParallelDegrees.counts board.bits board.size) vertex =
      count (adjacent board vertex) board.size := by
  unfold degreeAt
  split
  next h =>
    rw [W402.ParallelDegrees.counts_slot board.bits board.size h.1 vertex h.2]
    exact count_adjacent board vertex board.size
  next => rfl

theorem degreeAt_visible (board : Board) (vertex : Nat) :
    degreeAt board (W402.ParallelDegrees.counts board.bits board.size) vertex =
      visibleDegree board.size (matrixRow board) vertex := by
  rw [degreeAt_correct, visibleDegree]
  have flags : (fun i => (matrixRow board vertex).testBit i) = adjacent board vertex := by
    funext i
    exact Nat.testBit_shiftRight _
  rw [flags]
  exact (count_named_flags _ _).trans (flagCount_eq_card _ _).symm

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


def tag (board : Board) (word : Nat) (minimal : Bool) (u : Nat) : Bool :=
  decide (u < 2) || (minimal && decide (4 ≤ degreeAt board word u))

theorem tag_correct (board : Board) (minimal : Bool) (u : Nat) :
    tag board (W402.ParallelDegrees.counts board.bits board.size) minimal u =
      highOrMarked board.size (matrixRow board) minimal u := by
  simp only [tag, highOrMarked, degreeAt_visible]

def saturated (board : Board) (word high vertex : Nat) : Bool :=
  let degree := degreeAt board word vertex
  (decide (vertex < 2) && decide (2 ≤ degree)) ||
    (decide (3 ≤ degree) && decide (matrixRow board vertex &&& high ≠ 0))

theorem saturated_correct (board : Board) (minimal : Bool) (vertex : Nat) :
    let word := W402.ParallelDegrees.counts board.bits board.size
    saturated board word (flagsMask board.size (tag board word minimal)) vertex =
      saturatedAt board.size (matrixRow board) minimal vertex := by
  dsimp only
  simp only [saturated, saturatedAt, degreeAt_visible, intersects_flags, tag_correct]

end W402.GrowthProgram.ParallelRows

/- Candidate-directed path pruning preserves every genuine unused neighbor. -/
namespace W402.GrowthProgram

open SimpleGraph NeighborBundles W402.EndpointCapacity W402.EndpointMasks

def initialLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  let word := W402.ParallelDegrees.counts board.bits board.size
  let high := ParallelRows.flagsMask board.size (ParallelRows.tag board word minimal)
  (List.range board.size).filter fun target =>
    decide (2 ≤ target ∧ target ≠ pivot) && !adjacent board pivot target &&
      !(ParallelRows.saturated board word high target)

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
  simp [initialLabels, ParallelRows.saturated_correct, Bool.and_eq_true_iff, and_assoc]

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
  let word := W402.ParallelDegrees.counts board.bits board.size
  let high := (List.range board.size).filter fun vertex =>
    decide (4 ≤ ParallelRows.degreeAt board word vertex)
  high.any fun first => high.any fun second => adjacent board first second

def deficient (board : Board) : List Nat :=
  let word := W402.ParallelDegrees.counts board.bits board.size
  (List.range board.size).filter fun vertex =>
    decide (ParallelRows.degreeAt board word vertex < required vertex)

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
  unfold highPair at closed
  simp only [ParallelRows.degreeAt_correct] at closed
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
def nodeCount : Nat := 69806
def referenceCount : Nat := 11104
def pivotBytes : Nat := 21255
def referenceBytes : Nat := 71087

noncomputable def pivotWord (index : Nat) : Nat :=
  if index < 21 then
    if index < 10 then
      if index < 5 then
        if index < 2 then
          if index < 1 then
            0x5152d8d0460b62bde9a4903207a0b10868b6d7b6272db6c64d419b2a702730b7f22158428ba8e00e736e93c00091b50db21c01d580a406c7ce00dc7df80f46939b0f0271c3dab646daa64f0351b4aa15cbabf24a55b2964965a4c21c9a0036db1db609edfff05b6b1c75a12db8692e00a36f0844040300181c07f0e82cd82bb9ec0e921f75bf4b10091814a00e0478b6c64c2dbe761661180b84007f165526190f0038100189fbfdb6c77fa1a224444103e9f34700a2d402b820b50a6d465c46e30fc5f43c1dedb6b349be71b61c63836071deedd0b2ef988b9642a48966a009a00835ca34a14a1873524b428481b9c84084892157e85bae2d890c92020170d401372405396d6624f5982383fc0a8cdf0c39000e4f39be908e1cb2603bb809ff68a2ab3582d5b8061a77848350a65000640040000ec025100c0069040ce0c2838bc2496512485e00b186c3f1efae013860d26c2fdb60ee31bb84f7de461dff1ede96c40c0e220001144081803981c0e0888008853a40a079e1c3800cc04333335614304cd7335accc0ee1232480182a26892259bc33914208029a70ba9009d7692d85cd523b6db0e7ff1fbde490a2e0a69005a6e3119d04010b15d386d8801403498f00516fedab89180186ce5990d25b6e6b5a0599def0ae6ce2c2079eddefa36d0b768a48eea078dcf2a9529b6424f61761b339bef7ebbfe30a265697b3a2db9bfbe762ba15d806668c813fed2000a044b0512329b988637a5adb2f6a49ef6dfcb24b83ba5dab783818db7b271a4ff76ddcdc75ecfbbac79580fd8dfd6df90ee13491d8521d0fbe86117c7acff67770a52d497797c1c63c2ffb68888845848d9c8084171a701839401a35016ca8e59f588a4e0ada081695a3f208fa6b600a40a6df46e5f24c3a4366380b8dee81f6e99c105b4d245a7635a16817302c1882303fb75ef4de369644a6122d72c16da1ed47f475167d92480600f080be45c019eeefae2f761ceed520757433b6db6df882002da45d8a604924489a6925001045028973006fddf75dd6acf3b9363ffee81cb0ecd1d1f1b38e3ff1ff7857877df23522b5a1b02475cac3798addaeba1e886e16af6dffc5efc14df5beafd0cda89ad0e7e0362e6406d891dafb6c4968c25db7d04e01ffde08c7d1c56888205dd6612da11824608d86a367c387e80088662242033832e72f7c5e14880001e74a999c2074edbea2bfcd5a19bcf1f430434c447851bb2b4c2bbb8eef40c07d81b6b86171dc5dc70f05c22221c0b8777bb3aa06e8792e8830001a50600242442f2e848cc2803c640040020a3e7050dfdd9500401df6a072fc6cd00584e1c12403d232563480324d0209680e003b90080ce41f6a3b81d10f6ed63f01282e764a5e24e0c91bad5c9d2488f6817458808e023bb877184691e00446000881228011300ee0000
          else
            0x5d10e308db6c12403e8b494618022cca64775a6bbce3303206f649a0d61b48968b808e8fbd77b0b0dd9b617db700e3b6d16eb6d168db6407d883800e04888040d6218c1893493089324795adb6da062a0401802d962b4ef3a300ab5ee79f67544920dd36caa5b2491008004205224203164a2806a4012dc42524cb21be8d75b801aa3ca7fb81ac07eeefb6fddd72e677ef25225b68ca3d22ee7893c9765ad9f6f7faeefc777c0e6adb0028605024109061b0da123ce54530d8ccc6808fa6bc74298061a17f0140a1660c410720605a00b6003a0c0a28058901d012e060c0a1730fe0903c7db2c18c609528d6869659e363e0f2640c15df947a8c2881c508e826bd9a6d2605155b91585012714494285a8351a38e94a36a0e062c6dd03144695ca368c6786a209021658db48b95db5e6e393836c06a2084c87fc8424924915b1255a40249e7aa0eb8da280d990000436312b17424eb76d6de71d91580f31a3e6cb1a72987277a246e383cd8b25b6dacea45b6842b7b609272dbadb24fc644408ca008c909c1875985015350c60342c6f691c74572670d6c330061bc5000e187690a575b7ffedb6cc3094d83c5acc2502ee914170380055e45b6d77642fd82bf57dadcdbbff9df5bad100581cdb69b61bb5902b71b4dd740b736d061bb1c9836dbb263030038e771bf9446001118a0168021231110b9156d4320642e815e859be7dcb971d0a9115020056326c087bb4a638049d78279cdea406a8319d02d1c00acad30d37302aba2d0c000c58902bcf11066c6964a56c47060fcac2eb41b6924954d35d44936d2b659e443ac000028cb0494c66f4cf904517e86a00ced02f9521a71ca17121599b3549b7e96831eb9cd69064353a4c4488a100964b7955e198fc7ec0d6517b12cde80112d92e0d10223ceb7ffdad652d2dd40ba7db7f4fa2454e4933d5badebed6ebcf69a4b66fbdd1d995954da69a6ea6e3b6846496d889d6516c73492da2d92cf00c35d80b9f1e91c706c3282a3c075d484069858730600c02452ced052d411692dbfae9278041049600e21e00500096db404492e9ac37b0bac0058a83f5adad800a33798b60835badb6db338e5b681261249e0b6da049088db6edacd326ce8b68b6db6db6b124918db6aa4e5726cedb7db4fffd01b5f61d36d9e6dae1f6db6bb37685f2092f6eec38d837db801c7f116bcdd4591b91d6658dbb06d87b5dc208c9b588ac64925b64c95ad2ecf5b81272d86d68d9b3bb6dae246fbfdd492471c7942444431111d04db2524c1f4f955237f0eeeecdf607b0fe1fc88777922b6a961a00d4222456d5b6d1fe7116e183030de80f30821a6d385110962b4571e1eaddf57dff50fc1045050001413465891b08206a80d88c1790434608445b1ec0016a5aec39f83f3d8d6f01d285b42520073415cb496006a57655451
        else
          if index < 3 then
            0x7f911cfd0fc3bbb834116d09a344112e04017977c60102521874b7e58c2aa5b7406df20924920724153b103b0e9c00331c58138b648b471d6eea9c80b829924b20b9960bc285a992dd7865b0a20014042aeb6d84e66dc6c414489c8429428c4462acece4ada6ff75bf1d2186c36db63295015122b765bb554b6012ca2940481a500c92da042060b883890880054908521c931c1c7951c6e4c7248c8006320364071c88116012006612692571049a8140c2740610d2c16d2c58db9002ab8b654b245af5043af36de76db45d756c3c1e02a2c3d980fe6f30e01a5045134a32fd2900001e4415a7198021400100a5b48002b7646e481023160145a101344198046140c1c669883323081160120066120d24ac0200920da4a549248201b0db00a61bbe4cdcf25e27de696c9160c146d85b8616d16db64124870386da898636d1aad7f56cb013e9311616eb288550600290436e356b2706b4cedb6c1b6db0a0408d0db690a7408eb9025c44c48d2458d24ec8a3fce7830f81a4e08900c9314011f086637b6d04392cb637a414a8b14b60070b0188859b36c521b82d0f0c28d20a0a43da4a161601b91a8e8e010068d3118a99a4810902f24f2c7b6d458f5806cfbc9203fefc09205a80b5a59a9260868c3996f81709600196c51e80887b6a65135cf3c18929228476c6b7accc0dd86f33fed7fddb67cb7a8786afff0edf59fd2edfa5f2686930e203a1f8004001cc0b6dbf1207a055fdde0293c8830710251008ee11aad588550751200b1c3d080dac808600041518408c901a1444a002b650680020140c960246942d2b608f02f0b74ff404a12d919005b6cad01540859202b60c401c6c8653740726d8032504940350324089a424c63a41c2e0b5c54bae422469e915a360400602c192ab6a184da2170db6fb22da142192481c8e574496cb2d6201b4a0000e2512b2076522b79d2a4b6bc66db6fa9b6d07125ca20c75165b10086222dab1b134b033290494a412276da9e1019a46eb75ab271530d83201249a07208c21265652f102c5f688a092d38e71101d28d36203b2486dad37856d841024602cdabdb7c1b5557559257f49f3406d1b66dc1dcc10e1b48d86cdeb754925e496eab2340710c20b9520ea807920a051820aaacf2b0955d32db5cb70d2cc3f83434a181ff129cab7d19a20d20b64196de80c20e3745a2016090598084416dd2e96fd44924150c24d67937b228b650b3c124424a021b18e49edb3656252e37689244d248c229353880011045a0010165d54049a9420429144a8b6da1610395024a64ac715769056c126d8002e4184aa8c7e49091b74a49432462a3424e22ca20639c52a345150db1b59c45c0176a2907a0b75976db6db68536eb701a5118b300b4554500c82975ca0c9234aa2aa5b2cadb41d1b9b6c37dbf180145fa4e063d4afd0
          else
            if index < 4 then
              0x94229d6de2dda80d6916e898698bb0275f52badce812dc0370ba2e6c962b6d3ccd802376b1b6611528ba572286d540171a05386db6db4900845326c30277f8b0a8dcb2c2edae848e162dff7efc4d9b819df876122ac97736c9322d9a58a04926b6db6dc237bdd657eeecefea91e85148b6e8d32995b232172bacbd7ef803fb08da36866e11f9bcdb7da4945dee5e361c785b28b65d75da26bb361893cdd7dd232cb4880a8d40f10aad1a344133040d0cca214121b691249243a4915b70bac76dda6c72436ce4fd2fbf8080925248a20a81b248296483dd2488484092401bd34b06bb1776db6db5292b4054d028c311a48001b6d901f0ba76fed1379fe05fbf78eefa58ea84c57340342a6e32b16e011b16b70407b024924d3d921b756a8b6da02b2216d02e006b6802dd32534d1cbed64e342fb5ea64434c306e0096daad03d905b6d985566bad15dbb8977f3eb9c5c2d0f6d92ba28a60a2dbb5d8a24dbcf3b5c21005e77c287d2848b54bc6da2df30868b48c01db1037ff6d9842ff1bf9bcde50db0d1004406ab64150d46d5b5adb52b7335282482ebf724b7bb8020492a90af6cd41c31c8e09860904490560c443b7b249b493b5d69c433c6c2a4f2055adeab68bb5a056fbdb46db315a5525d6936b0d02eb6d17d5741bf8110a05baff3ffe1faebfe827e0a21e0a51119f084061b741e21c13880c86808d107bbb4aa2a038b1cf1213dfa15dddddddf27eef0aaab12456a1400891594423a98d0bdca5dd640000800320800409485b694925bac02baa692a9a69240281a490e9250209499291756a2b154543aea89493493669e4868e4be69352903496584e002dae254cd351f543eb2c924495da407926de4a0112bb0df37d24900100005480c1723ebb789b7f8799b00061b6c36fc6fb019a192808120d80222a249050981c0092ca4884924921d22184a5b60e36488810724e0c022447a04a92b62e5001903492264b6c6ed6e36d4d12d2393c9012382924b32154d13694890559452a5431049202a9424901d6441031412c3aeb762b6db5235712b8924912db6e2b01d84d2dc8dd92bda36d80c1144dc71965d22677d6ed8a7aada5249405022554b9485394bdb49100a8520023005400180b6808190608048645ce30c925965b8894b4a48cb01b03b6db6924a8954db6f18507022a9154836c5adf4924925936d249008addad082e01c61c51082e15b5249244f512cb249b4d86070017a36d801c0e336b00181a8185db4e001c02d00038b01b6246102624911b24b7495369216a92dd65921225416da6dbea8a0280b680aab6ab9a4a92936943180bad2268c31339949a4f6ca07e1880de782db0189356a76479e448b6d432a6801c00a32a40b6936c549479e44c860296d6e32589761e9adaff1bab7dbec7e127f1b8afe1de403c28f3ac01bc12f8
            else
              0x348381a65450155269b89ae41880536404b041206583027000d088401505c9556046804f00bc11ea00dd6db021b78361a61a44154368379d6c649c10a2b5c7126c40e47adaedab238d790b7a6e58d814235da9276c828ba5d6871c66b665cac614724aaa9966ca714badb61792012596bdb8cdaed944a00a91968920169c069b49921f74dbd0018eed04040574cc8a6bdfc5adb2f37f8934e70088881dc1c25b5a49459e4c081ba12890b5b10e02a704310c1238288a4924102b2d92c90492060a902024324102a00c08360112a9a2aeca48da72457496c6a39602457c6b340c14963cac06c804aa022a80d202069926714284e002d14158004100830436dea218038c092c92d921c892b100104d160db61c8dc6da310038e20439792492412093000221e7a45ea556491012880aa21044120940b2d2a088a50328504444084b2401d6000258428811049024c3038c3b1c32631495c16c20ab48aa016576e84ab3447d33b6a3a012492a32410a35241490018602484c500080968053bad21fb62a93592ab549420500120c11296ba96893c6c001002814d229db2d88350db6d52d0006028c0affa71c568a45db68ac1e0b4f15acad04992820b30056980432dbad9952c1851c78c800384b0e2368882b6d020190492e030920449952040496489681a4c64026482088db0800911509429118908092049a4914b240db324003a6290186c802ca005236d11b92492647686d94e92b930a44791a70000324840f0409874c821af2c810d9269c00a3605602d719b6da8992c8a8aa356db6a529c621a55b6db5db54024924d2412494e81ba368c6adec8c924921904694708b64d30d000fe0bbc3e0701c0db1ff0ca894db68b6dac1007a6d4380c0b249b4800811001c8f6951ac115391e4f092480940d08e288c10ca8ca83a02c4258804d84908004a1a9268f66d2b6472691d033f27476805403b4011ecaa41b14689595e51600e4bf4d285544824880abadb51bcdc712a52200214640aec111b861a53137246ebdb36ad2f4b2449bb6421c85e96c606355a12c6a34d1505468a2d1b0ac36f09ada104bf6dd8a2450d00ddadd09415421757201861650912a9a69902166892251aa960167b6d3696b54900c52c015d8ec806dc6636dc1420736db2a95729147b37b3adc75567675d60179d8938a5b6d801d1e1f9cf2ffdbf3d09c49c96e9235034c2020a8a12018121b082c0120070b58846e31f8782b1524183cd5692cd616e4b6dbe236512a8bd04b7b813aa1389205e2f36c36c379b65e0db6c379b6ff649f7916a9b4bd68bb6db7bfab9c53ef5ddeb6f43dd5dffddee6164918cc41202516c8adcb540348b420ada3604ecbb8e2d9ed99ec0922920300c0ed028446015848498ac0641b61b71380e30b8d200169d92d6da44a85102050e5453828004c00004
      else
        if index < 7 then
          if index < 6 then
            0x7062e84526662642a9281800343800f1a045f03faaf48dc01b65c46ec17700d291c01ecc917e701a2c105aacc46d8072376dbab034ac6c36fba1b746ffcdd4a7895f827550eeac6de2ab637f61ca4b65ba51ad92cf7c5bf8d8c459df49a745a4705e83881c99d088f2c8aaf0000654001e708282b7008000200404a2a8a72e6f97ff12fddde22144a33e1ce9c44449b043691a03c71f97e2fd5221e48001a3a082400402500db920c052a4208040045900a1506304092492541049c405dc00480f00003812d36924b119114ca90949a8ab6ac509012560204e251c12aaad69b4a458480312263059283002a1346d249256a54a812ad2457149835556a452b4a8a10a92baa536e37228cc6f44a588189822487125e030124004a40b22b6d692680449a46401061d304b8d0a01af320c808110b0505492496408000021414924d00f90900ad24d360871bd90252db600a00803aa4904922cf55a580b6804ea505b20c001b0a4b6dc0dc8c924e4920a204916da0280359800940de0180058a88a481c07502cd4e8a0491b6a82416d124895b40305b6800e0cc81590cbb684b9651b4a36ba4224344894ab57b6d81a800dd0c130d35e75b76b609a49221a484a15498c2804820090829020a54000180000288446c0b3002910001820cc2552682a9224243750200209014c98682026e34dd31800042a930124e0d01b24d2c94dc65ba648c2181406054b213ad209541b851639851024136855810516d34a54985c8a9030d091240db2693564d551064b6c992492496d000a28211108a826cda56c31ad2126902400c91032b64b24934941202bb2294ab814ad541340b460294db95d6c602eb6f03fb686444484ec51db6a808121ba920db6d145188c0010b70b6c804b601209209b75b6f7eda524816c31db688240a08c8a2bb68868b4916db6d314824c2020d3b136d96d42d2eab5500e0b8f6d445ae0003cc5205b40b4a9181120703924969766e871db6da05b6a5965406ed00810c158c193b3af642d7b0ff0f07524a30a81181008a88c48263120cc8120da20ca403910590252928b1d973d254d925065a0dd72c5087a516db094005848f02f1d04f48d07edb72693ddaac850e89a24d0c41e4d1e0c0c28da8db6005032e027700b98c367cef5ff2ff53d1b43b6bff7779dde634501520c36d8b5ba15042a50d88dd62602441441802984d23524124924605164b6d040db6ab6f14490fa2da92a9573688430e6c926c924846db2b1d0063450b20419b2406284c24f24d84be07036f3090a28854943912464305920216917a0002a251089aa0a032a54aa0b4500250a736d906008db0a921285a1378521045553a081026946a6e059688b4252b70802492012db5412474ac149024c9035410180c368242d192544aed840549155ac6c905cf2476d46da04cb6d
          else
            0x34a3b6a49556ed129867facff91dfb671944a2a014c4924168042a14b6fe1908a096c6910c8c9b42225b40152188030000276141240c020341a8dd8b24a2953aad904b0cbb20b32430d7b52e97eba4968250256d4829480dbb68ac925badd0e488a495c1f1c4200051254a896cb6ca04204b33da6d26db6da36ddb68d901c9b3248681252c4921920b32b5b006021b6c49050259b092615e6c8d20d8063119966662db6076d0b6cf7a07c301fe1100ad175a0596c1800bfdaffadff56fc5b5e846a618e316e5e3f405201eba2bafe52fd22209329a49ad926e12c9bce1282e9d12020c2761bb5bc0a1295202862248038449a10c4aa848c005e1251824a490a2881455d104925546a3621201cb1b6c0196982a924558d224d24a3925b628ac946b226db02b900b6b81a202b255348c0060041556d853a49515b490adb9349259eda01001a232495cebc6d00a2201260590a10a0802e8584d85543db78a22036094aa82a86de19244a59146aaa6b0190dbadd509921da48592da4d4e34d52aa21c90291c900adb69b6ddaccd94264b6c264b22b33ba6d92d1e9b6d25925d46500050d808044404c8c374d704445081846da76340003c01636ddb5c0db6a4b620a6ca210bb247418d4428002e1089b5c164ac3af67681b4d591896172c668b280e4b5b17302e81a00c964a43a75099f95b143188956dac075004b0575bad2174d9aaa1923708a282db2cb6172db1543085550c0156108aa8aa186128080068d839248e4124c35980124147c9396bd8ab68db6d76c0c986da100a32a0f6c9ec455fbabe4f581b12a7313234b65bb6ab7d4ab51d56492362c698a014b6912808140123618a1c2a0118b600eb3586ddb00043218cc04a2236dc8c200c912aaca4800a28c0015b70492062502da00a06d76c36c33406d42c0a56db72dae08a05692052db25b11b68b75bb6bb5db5daaad002b8de7b6db2d955aa4db348812184506816856e7aa78438d864c2012e49b91b90176da20850162008031231a20000d00180292db0db6216f266ddcf67b6d8421c6db140094015804aa542c585c05a34206000b4eb2d05ed8510c8040eb0da70c0edbb5d6d8e022ca41d61a0081802d6058b5c30037388c0ef716df1e8d36673e4e1f9c6e402810b349c800a0540281b686e9e086db78529024945184126da96c96c201b253203488920124fe49225159aae48001218448a2324922924b354a290516e0320202448502da24912d9e455b2dbadada5b5adb62b62ecdad2202352cb369125049349b02e86e81b7df5b76bbc90fd009645364f227ea9a360481a1680e3804a9a02b8dd6e68a603152c91a95b585935fee965845c76c06964b6d82497cd6cb24936b63624b8952dd27d2099e904b4e9001e4da4de4f231325d7236bff921493a9ad925cc25b75d0aa4db4dd535d
        else
          if index < 8 then
            0xb232602c0642006019a1c325068604aec01912db8894a0c3a6351cc1c809a25b00a6076a01c68d343758070906180068000682671570254b4516dab65801a0c44000a122302885e18ae261470489474db6da886185930516d1008a8294b09020492192d7093420080495bb73b986c90ce9a03f49bfd3f25b455268cc6dc1050c9aa11455d0c6d57a8632740b50120083786dc00304092004939247241b4a48eb6cd54922030c0804082b740565b324ed585bc48adb7494306accc0aa490ba3a04e25034a618db851b681b3c5b6230daba4324cdcd6b900d779d2649290daf5341b6db6d79b402001100abf0588248b06c5094c95905b2dbadbffb69251a9ba0c8b08c529aa4d75db6dd42bada0d92a89549252c91482a5add12942400ae8b80152aedcb65969b70327207faf475f008b6d02a2c36497b608816a800038a4614d901982d2a024d345d09a60c10db6f1b7c305924b2062492502320a02b320024b2201360d86497000898321907010014c80f38426c2020e49c51101b20955400436f218025469d512c9046404a8b282d321840041069290825853215b6492cac81834012003742094a811085a21badb626b654d0a300036d8404125810086c86e0ae074889271090252a928c291936013e14808c30621c921e082406090800052401242a2e06ddaeb6d3b757180300186dc0aa08021a0b8a4518062b2aaa356464bc1409282851b610ae820d5450056144ec4f2a96baaaedb684a5f6b71461140011418c01009b6f50b0f6e9150c1e8180048b0f7240d25d1bad251246d392491b649b524142e8761badb5c1890036ded8902841b69365398000d08414000818002ca58c805555b14954856b50015b2da49c0d871b7240e38dbae9da48a4d24cf6d2000c92c32020010200e980945945449114285849146272ed294a9cc4b9126e90a24aaa9020806e03498400084a4120d949b0d3121a208acb85b6249151074d61b1069a092722c2450c3695d44160618008140b4002db5204a422c11529409d0032524504dc94d03361374676802db6da14894dba502918120039048d818294805091224931db6d6592dd1400c0182bacb50a2096cc2e31c95c73092d635b4502cd6df34d33f86976c4355e64c06ad28436774a7634e4820696928a408909a923924164da48924a59b66120aac9aa66d265248a5572925926777fb6da5d236d524852924860913badb5b611240120e024526015b9584c481b0e80880d86aa828028904944ac000492d4acb2db0d974975bb5d6ed36d1038926a49014026c0800a2845aeb6c043058dba8432ad40008ab4541309a49352216540035481091c6c51b8e390410db75b6589218ecb48c1a9336240012c528ec2bc041ae725b86c70d826c1fbb936c34976f75a4eae2aa58da9265259cf5375d5896c494c967d2ca
          else
            if index < 9 then
              0x79d0a884008114a6db6ec76db59649109271a2dbb56c864c6d8ae964911db5ea49b36724db6c464466b4dae280271e49248206768f6ecebc2dad269488edb649284476dae8d8421e0d2a05b5c56d955ce452db56d3293e5e70800005b64b2415b6000ab0880eb6d8400004628d1a6ed249693c12d246dd16ebbcb924925167508e38ed5166ea494b1a4d5b8e56d377db4c979daff9cb6a96dd860306412005542b019ca8461b61c82d4c0a61b2b312c93791cf3fc99f496992c11236252db4c98a091903a31368a4876b18a2704058055c52c90096355a72a692b6cb76db6d1daec826910972cc003b7097d069cb6f24492480b4156002d633b4432091d0d8840835d20864b760ab1ad02a1300181a9280202518496014ecc92051a4d644a2da2b7a6a018dec188e8900b6da00b20a18a13d6d1b20e800ec420b4009600c1e829e00f800955b6988704c9e8595034007fec6d01fbb65db2fe8800eac76cae0289c74ba2009c0256a17a6de4a37d070000ffa24027dc456a5204184298023200328601404740a4a4b0806490a49a8db908909048b2a5e0724b1582846c0055490149281868548b858da05062603428318416d198821c9262890d10612bb244d009871daad7196e00222294a369d94eb49d600800a0144b21448014520494081d37209248c00609020b211218e45059061b006de30037686d05409646a8020200d98699210240250c30cb28b6482bd6eb5647116e619b68014d832cb91c724628d8b29ae829814ed8d6a200292540e424b28a64a2991c01c142714b0ca24b20324074262c120aa8c968a9aaed85010d11c52cc2546da4231db6db6d86e022119a2daced5ed8e02d580db6db66f6c6bdb63b6a45551ae1249248489800b6b9692a1a3505e2042be70af0e8a4e18819094dcada96d6eacdb9015518aeceada8af2b7e5915dc9225e9449249402404280816044360a82d4dba2b7e57915402492005492292b9644dbcc392355390909a8d840d015358ad916daed0ab49889356514aa66094844d4db4d25256cb269324c091a481949464a2494002d96dd6e36c96de6610a83c806b251052880954d8092a142486d116a0944222c9cd061b11265b1124038046160c3631c0b96db6db4da0db46555a007c17206dbb4324e91810498100e3003209361a4120b3225901494950b02c070286eb7890e9236c96c4c024aa120484a2a0140c00001001a0f00286086520041239200c9ab1c6400b5256adae50a4b5a49a8a4922bb4520995b6e031db6136a946ca7102486800d00525456110025023781860401b14a07c80192c8f10b491a6980000e304100ecada42b55b52ad35ab76db6eb505069d5acaa04403021c1105b29491083556b2c8b24da087a02488008814924b2470b38de8880851241420448221801c2222432a034364e668
            else
              0x75379bfc2d6b99079a8019600fbfe269838289552c094b126d22ddb31ed6161211250accd7cfbaf0bb4eefe28406db2b4d0705b386030442d903d779800084afba1ca008510abf9f4294c725236ddf1271d7bdceea0d981300a225e45093a38052ee108008863105a0052e0030c045c6c1040001b16d02094d52921ee3aad2495504405a1d49556a0001690081039104a1045054348a9016456d56db7af6a5500103500020500610644903622921319522a26d25538924ed4aa2914b5491642946d2e476c494a04924a38a50491492392b8e2766e55711c4524694c19808aa0024b24a2692a000063603143230000008601080100040400590602055859412db2db11c9b692090c2998100a9208400011814010a0602c440051aba5146c30185544486920c00408040d02818086400003a9a0c5ae0818024914900b23d24400412041060060253521936d24400018ac0603882294925d28636194a24830b23b4db6d902235b5dbb6d6a8e891160025029504048042e4d51930928303009245025023429b124d25441401430004504b0255c4dc4dbaa12040a142142002a16519a0100600b2c85c1109148a5a4292370442076b124d14a719930144948649361a418009121017012b805204424a21828a10b70a18d4c5a4a4924584940104d0816cc901900040a00462a84a492b49c4155614a068a6924a349a925d287242f1a302496e4a2d01c91d684100adb6d8adeaec92db6bc3f6db7c7b581280028150985b321b8d00040280045554805021b2a401546aa06c916c0289048201078249338721914455448002490569494402043000170480800285024492b64a087d4985b6db64a26a64a8002020ec41242000402000516b8db2939111461d1212360240291267299208cba4c100a00a2a450a92480150a0610d2d28c00250de4d44dc10900db5bb000a842a4914724805924db68e6802b19bf6482c0824085a12120b6d72c6920424815702928084d280496525321b259821924903b2ca001a5a3b64b9d306b201281b50000060009222010db6f1b7c6605102aa9281892482002182db21c892321824920210d22e92a541410289281a4a106a8292924b201b6f10f42801c242192a08454005000114808a2012314056b504923736ab3d8080530db7004db828a30c726dba08b2870482249385d21d11215b8e48c0b5c96b0ed69ca2c7b390010596daa0298aea036004a48420846dc20648e1b5544c34336ab1905585082ca85da22bc9d24e284c0cb42e46c0901824924924924962c89496c6db315b6b6a491968386db6b949a06a6d7b6720405002c10086dd6b80012824a2e086504510286db4c205b05b6db6db5c64986128512d2d4020b546e0e3b6151bcf314040c0124124b620854c56d488800209c524910002505760200001252a93650d5c
    else
      if index < 15 then
        if index < 12 then
          if index < 11 then
            0x6426206c9000174002326300388000c31501a25c004c811c102a00382401c300b8c14182004d0810000b2000412480014042314015002a2b0206ab00801237601006eb1300e2024924b00104a825a398ca1ca580069900300084a44322104824444a491a6226935041800124008c4908944506bb5710020b705b0db4b68c70316ca2582dc359258281a6d67b699df09548ada0c52500006882db601adab5715a36cf6c37db6953aa250020ac8100e19704a52400aa432d964c838e4bdea454094471ca0cbae0625993c896db26bc94d38c1d9e797dd26cbd7441249172b1056c49b6ddad2fdb490168ab26b27181020081041026860209904c09209314459275535000418012282414498a86d04c0193a18541051c2d5a55a2b752adb6d0ffb5c8142aa008a40824000a2c8186c00056050005618020102c8034a084a34b7214c880351649a6d028400902b6dc0518038113112c96b6f00f3023092d80800000828e835c6aca4a0800a214969b6760e3a226ddb64cc8ed45e58330960e6aae5db62282a303b0000302b4ab4c56ab6ab6800001b080a4c71ca0000004ed462082a8250d56b72f5734b70a24ead6860918ac810248000845248c5b2ea2cd944a0a00600c051709bec68000a30000014401b4e491e4248dd6c068561b918a001447238dd7149e6d4ae876dbb50b6db0db0dfe944b37d9b404421d6e26dbd0314ec0124ada516ed924cbb02975601b35984a00c1002d6c902806a30095cb6eff5bad1146cf0830dbd1214b0b2648005240c2e265b40b4593617281e8e7b46126608020a87009600230dbd1bd83830c02e02a0d0051f68204938127e24100f606c8436c23201001a099261a4582cdb2b2242d322492b80abdbff4eb1a000002dd94b941f68d3436c8a4c34934d913031249e5426f0f3a49264100f2a864437fae956ddb457b0130006e117ba0c165628c16572019dcc49258d80e3b20961258025060ac396bcecaeb1fd849fb058098238c38dad2c713a1259450cc84ea64120976db04db59b02703c135422ca1a5c88ac28c2c780498245136a15922278120874aa4876960900165130925c40c1e73ffda4da689323a8830b6df75a3eb745fecde0800a35b12deeda3c9a0921927492480446c0023580ee1c3be283bc0080efc7c12e08909c0df8d8000ea11721e183e9333a0e916d9b348b36c9579e2e7cba5f493f6745e28c7c1da207e1ff1b05c41308141c5931252b193251391c4db7000b580049c493f9ce492196412003482d076140975d58b05a21273d061a6bf4978e3676d82de38a74a03c96281e2f2e0d9f0f543de6d3392a684ba2bdb3a0ef876f7ec037c5e38c3020841fe87e14358fb578876f8049c58b0d40e2844929156d8dc72e755c76498a6649341c6db6e1711b66eaaddb4774ac05673e34f7e6086406600
          else
            0x325264aa43069302c5853b0240ee00180924976d219612f1564d1325a4bd6a6f496e69a6df9366d8ed343b6d37fde190edf4d6405609ac6168dc4e5e7992d9109294929bbbb29a4d042184db2db4e67801b26d0901c6cc15b805000a602596cd401215420e20a49b825103c4c4d00ed2e9a9212881240dc33494d8d195360e392de9253521921146ccc4a24e36a6490644812d139d18d241c55350000fc948b4d908588144482838104091904c3c90361b7450080001293526c82924989499492912900a0d9024010504856d16e348d26c29078b4b02492836d8a4ad308001c015492a5a25200920929aad804a7aa559120bada2d091453245c048849389282489a89b61a09caae891a81cc2522618a44136194db24dd8925801b01986c3033218cc20442db699a49a4e3c45a6db9016a334870bae3c518102441b4a027848d42d386c42c5b648b88085a606181045e510cb5981d321a24024802d990016e31184142048a926db11b9e7196486ed649cdecddb40a6a028824b05c2840009002152093b2962748b65245b482492490511f94d48a084975b79bac06c9324272604836cad25dc4a24166490bd6e6adb7193d18c9cfe9ea25020a2823283920180029a36db612c4300c89ce6cb6fbfcbdb1d9924dad809868011b0f810815050063602321ae8461faefe8fb80189e411e492344a3668448c4a071a012eea30fdcff15cf21dd4849098d90000c0d20046d802001554129aa0924464428a0004cda928012293b69592014922ea13493492b62da54920a403208065b49a4d47188e5b637a2580010562b4603046459708f02004924804800400304800d526900100a00e74b69c4ad870009a005122828a595649249a6d803004ccd31b4fc102802815db5be8ed0e52494c2b32d04536fdb20a600f0c86db71b64b961ace680cd00040823924852481b124960966d664054280253070b7192a202130c25c4fca700a006db024b40a1b55a6ea4924b54301924a21042aa6e091209bce08e36dbc02a0903018cc709c65508b8eb4944ac1204480036121b349360ae30589849001269689209351b4d618392401ed8220c0249b64002386a31741d57db63aed8a1b0fb1aadc69e012487e636030d968b604e07ca9aa364054936f89031180e0a01b00a490b605009b91e129900040129a0d02696616204280021d25e004aa000069b4e0e0d334044a4008e30028c900462205485016845ca0505692e1c722421721200082600d2004d148249392190080d0708939c6f08789a84c001b140904938a4909b220921b0c92e68a00244a0515683212195407903446ca6024096a54a400002d49809a59ad9303631d7b0db27128000140e88a24844924aa480293221925400012ab6554ca8a0000021a53503709a01add002a9282a190600ecb68005388203204c4
        else
          if index < 13 then
            0x848600030029240001074204b2000cc620040000514a3724c89b20355212121200c0c890485030100a01694c062205002221014640a471b48a403a5c404ddd089c0d424000002800241a43a942824000100496a04800920050901280e5900112d1b12511a6644b0012150030000000b6c800d60371bc044901249240d811b71c8ddb41604a06c000012d01200a4aa4929120149251216a69ab5aa85261d511a6e3d40810aa937549dd9da9d3cb0c244be9008650095329c80d925781475b20b65a92d6526e37daa061b86e37a91c12300db9480a80994142a09058e09250149120a03c429308adbb0c8920da72348b4d92b5280c15356910015c71923030e57600c8960c03842956da56d8126004490f5d76a100b6031002da4b6595948010064f1c00615168a14892490a1924a80201588d36837c2004db6d81882e9865d901891062080568a1a68508db76b085468d6a98c13041224b2c92144759c60c6402b124384d219e24da8926db492c6d46a2a0565525a68421249249049260067124a4826924806283268800d9c5dc8044369a09b56b04804225289541c62801c8c180074462015d0c849210d403c06c896ca68a28545b49daeb5526ac265b2ed308c0a40c026380311c30160101c4a9c91da6c2e39224b48c4b51b6b0748849908e411928968480921b55001cb13424080422b040004209a49325ad8207250056204550952f253f70c3204e4b5432dda1c369d873c2371202da40041e8025524940256a506610d580f41441154e89219254aeb018890db1232254465cd24001c2db4092094651b94062c15383170c092b2dd5b72d00a9257659058249b69a87b367cbea00905430c90d869082916011a185ad2dbea9d125876d6d9b66ec6d819c2d245d8062a4a9db25d2b76dcdecd276830515c1b71ad02c804a30db6d37d4eced2d4b8ba1b26f00004000150d41b740040141506dd486e0710001033036800d0560442c020905840800001c0036d81319522a00d28938924ed4aa0aab54224809c10065a9ca1a49664802408c000810f0b0b81405828aa3812560001209335137024420a276349501daa23212946d25791da224a2a04944925189549848491491c72441d9b9558e21225244b692906022a804b04b24aa5269546cdd24e304100a494463a0280028dc29d0d849b0020070311da996d9360d2280b7636eca6a554c900280010e8ded000100a8592820d28a8456251c6c26a2923b2c6d0004000291a054a280e001c1009402483a5920704b531800600080554120cb41a246a5952493692aca322aad550582aa5900072c0a5b042816240849201209955ce00e0b20e02454361882b8461b00580d8c12096c00000008020689113b02925aaaacd2102a6d12528adc9202a4b081204924b1064b3980c06636009e2252248449256a71
          else
            if index < 14 then
              0xd19a40764ce0db4ad56d06eb524f64bff0e973a62aaaef34f74709a4711064c2440a406791b6270cc0100c53594bd34fcea6157ff1934daab29d76da4eb4e55c003f2a7689fbef9f8bf9e7051d247d3ae9bc3ab6a9423604010040c1008c0809c9000668090600008050205130c3804907540000180e7001280e38050500090280302285164110990805270389272ab4e30180129228a32000000005501818aa000a2849001814d3483712b50e5b308944721b6a08db028680aa90cbd4bd269a853514e240441655301372441b0ea41a0238e005d9b5c00009c55c506871b8db8ab4eab6da6c56db65d644820596d000429122da20191a0d27249234a486b41ad649b08c0004426b45802a95c0aac51068c5a048000604209241b1414320c072279049411060a90003828b6d06c405020944000430a36db003034302004924925160011680a9b040801225424c00288b65927c0e31ad36d93492601b41504100064500902511464924eccc8713a490dd86b213f9922229b186d56dc65c80376b6f675cad8adb6c49810124361d313aad229428971b49b755b52ca4952c8ba384d2b69976207c9248e38c005249540099d09bc536db761af3ac019cb9db6a56dab5124800f9c0bc0206da9801d6daaf66db8047207400d912d90394016ca84000010a3524a2a5c830d206a25acd85209b20011000100220014441000164041a100a804806e145200e093f170940036a4061010084aa0c042ca360060042a400028999007129448a48d48ed16db6fffda800a315c90679091510cac4136c445556d7224620040048e0a047610c3000140005a060005149129648e4952b72cb0f466381871c251062802a40108eab6d0a91cc380050d800b8209248607441a90020c04342075cb23a06b243094a275e25b7368836e48888a8b2101bb249246e292db22b9886db30e383e749048adb154924acb59cd45fadffee921b2c121a8c111855e044002090000900b70b6db65ac82764c61846681afe784ada1c458a43824ae7834d2d84c9659b491c1148882ed129b5db748e07003d012da004062081c100610061431b85fb6e3d01041488a263310126ca220089f0da098502d9264f35b66b67c38bec934cbc00400000f800c48247fc0800802d80296dbc46dc0d01400040000922405a4a3000c00a094d1ab18a009241416a2566c125b025a496c8a690324041000144924db69b12a57601843004b12593a1eb25ce42291010809892485a97409465a4125242e49b0d240a5b4200001401b6e36c020152828ab8924ad9042c2215042426db61b60c005244b6db44765a1c52a714924925d6b96c92db5400a591107040b4a124aa6da8409c69c56275b71a85214a5420144d309a52a4606d06929110e44a492cb550d692ea6db6e96d59ebb6d2ea029200000026db1802
            else
              0x3a20c25f64836501830e04c0060918914401502a550f0840cc184d101a83400241890a4e8612581a334586c0b616d14954a04d24915938c492a6dd6e4920044a228ae80c064024366482094044445150a6928876496221920a2124000504d369b82d4dd1b014ed55d4e12d8a2522597376b8890006db2b689209499a3889ca844db2ca66a9286504ec4cb450501d7125269b379d0a4d405256a512aeba6dd75b7024d3613aa26dd4ededefb84030801d4b96897f8b891d7349a028c1d05f751bcfb041c45024546ed01eb210d36d69cdf9cb1bcd805366b83b6995124aa5ee392c6c06d842b4db600682ca1804800095018ada4ac8f24021a0121424003049024d24d9b8cb4926216040c030955924c6c10db603209a0376802cac3b6d7201b60925db6a7128000004101147004ed6805b500e01e002290024da4b368c4d26ab88a4a24b268b48a6b2b64921b6ad649249149015a4931b525b4d049eed6bd67facba452e96653fd2db2492d4036680496d82036d9013b05b4c20b0120a993096db92492492374bac47250e392395bae4a4321c60048cb28db31580edb686549a49a75275148d4d34c0005006dd1594d4924926a66b6a75a89266949c89b91d2dba00404a205303604a825259524ac72173a99c2c349a8cc2019181616c136bb6ab0096db2a4daca54b59ac41612056d259c8a4533db67a8185fadbaddf6e7f2f41496056a492b6556b62ddb5bbdb2ed5b563a4ef9c757d498aa364b0926e26e2713b90000d08034e2709733aa7696de0d491513b54db31c1b9181ad484d76936eba83ffb81b6ec92eb4028c12b08f5dd24c67a274925248538497f526e77ff03ad00c1464ead72595a31a6dd0f220d1365a044149a150029c0100172489a9336db55b69702980c825d6e80f370b45ecebc0269e1f34bb628365ba8aaa822100a2b4e102ed20b500808412e80f36610692268a2dbb652f5aeecd9cdd780a6c7b57986e6601a6904db6dadc40d369b8ec68b4800542d75bb6ea1eccd276db68d395aaa48130256c326cb2871b20eb2110e26bb9dd5d73824bcecdbefa4c5e601baf7374db6fb6c6edcabb41cd5df0db01d33e6765b89d5d45b9f150584530eb42a045515924976f2dbffb73f71de24bedff9b5391832d3f4e694728924b546a4824d45224523925b5b52912914b30937d58924405b620009008a684a300140004ea4d343ffdf6fe6df6de4576dbb3ffd66933edb4e7e9061d76b0e540b68a0516db40b90b60740935a123941c1ebffb0d30c35e3f0a3069b7d23ec8900dec368097ebe8884db47f5b7fe0f34d16baeea0c3c26da6df489cea71caee8ebfcc4f6517d2c9f7629ae92a755ff4dc3b83dd24644c17c919947c9ddd68c08c0f014e209b69e008c0623c4440c07ff3f4965462b18597fc98f9c129dccc113333330a5a6
      else
        if index < 18 then
          if index < 16 then
            0x1c8355269491a09321b4d040449249246391144a4901800050022040942220508568554f422a14421edb4a92925549a8036900228a230e258901c36e2418e801226a4e472480d92029530934a251b6925034128836da05d228920800e4442a186da84d0c0c0008a315896b9a6a44dcd31d91900754a00c51243841480b030000da8a52829c8000a5251a01255556c8934a36924a3a180056c059b952141d6e218000a364c0c8212d520d6e5505681f54482b0a300d9646a56180000000244480000001282948408800110c610402a00646006498248009420a001186050a82542a200a10008055292510000102168409326005423a44404440546c07080042d349a4e471b6649326161a48b8d80e100009019040c0122da9236e070115c96d62454720a2cc070e40126d00068dcbb5c92011b445002a22499138a8145d298ec92da6dbe19ed8b3031f220a2eb98014bb2bbd56600cc4034369c1100004804054d4937694d80b98d9b2d09a75938a01134cc912d5339149480108ae606d4a35414a59c8642b586c9026c32830a812ac8000ab69b501b188e5cde9457480f604660811000020d2a0dab536ac56649b4c0c4000b4000086582c34500068b4e38d312cb74d90b801b01f7f936a80a18002de85bf6db6d90e492401c80010482080015b603600146520a40200e0e389470ca84925964d2000c8940209681118000094924d18403365c71c32d8a2b15d30d62cfa492d56db6d8acdb0807184a5a926d24946b4ba4966d6959b4d5c9fe12ed92c101130030d90022280c108315cca4ea1609b6c0009426ecc718ec4994937aab99a35a22b155b6d93023641188d68bab44952aad4bc5cb52ba26915eacf6db48e484c1e49204544b6ceb449173109269000020526ea49518536e2db24e047da46c1b703903a440980c871b6e469e724b768c00f0164155786369e471dc8c094d240e08d2aaa9236050924d0495144e829200048b6092562a4db81224608a8da4ab40449145a92db6db6cadc9547ab863b521b515aaa404f8202490094489812115514c6972592696510cacd36cce1d34339f24042723904126c008e0900436dc2030e0c148ac02ed86d8698cb034ed92caa06271345b5536db603d4b55814261a4c2060202012546e0449489195216d5759b22ad41291d45aaadaa4a461e725b92003b56fe46034a276a4a38280ab0a3b13001a0536ec0432009dc92f9364052480572c028c7692414cada6da40d50ed1ec85770733c61d37bf259dbec015000486b748ac9902081080042001b22eb40008d80cc814912c0027143004924b6006804b1286ddaed78819b79d6e306a2c05b6e49238c509a016e49376d6e44452400d83c2b1038c885002028a040100e36039135f936926dbd97cf2ab29feb993e815f932377040c00870092db60c13612
          else
            if index < 17 then
              0xd6db323ce60706db000b6d300c3d84e00289156e5c2ed7ce01a206c3740d8010046500927ec36a8457f312262100060d55b81e645aa11dbb1812a520522905860dd007c324455a6033656c18701d67e0bdb0481b6b6c71cdc8c01d0071964eeeea600087aff02a7202c7682b50108200a00056eaa6a0021800800a89224520284a9349296492614111b6229145244245b64a211a2726f5adfe7b7560f492d9ff920030db0d8100004000080c28241a2884180816918f03f04aa24b919008830490413280d96c2242004112002910a140509546c4494316d92508a0db6eb81b9181a14068b02a44a48a50b61c76e6ecc81036dbbd143879dae3400415820174310008095d120924891a6042409f0300d0d14000c05c60a00963b6db6d30214506a15ab43746161000b46db0009a4809072c02db80ae02406c051ba00babd9464202d1008d000d0481e6101a721b431207626f0c62a30c33840c0004e1758700301c6a3f3d52c39b67ad14ea28db81f8d08db0db740b220144236e3606920840ae5140d2320095e112159120135170033ec01c216b400860652273920a2b100116db3b520287aa0c0112025a80b6c0395f4ffbb36b32fbd6e3a084200346cda5b6600c829228a2836dc01320b5c61c785af4b2e800720b2ed64eed8a3d8b02cb0d0030f108072d6e0504d02d4ee0600603ec3c002e4385d76ad611903fb248c1120321846da571d70824ea874bbd002ac899a708063a2cc50812d3758845a68c50940004b000c5c0bc49109e0725c16bcdeb5e03b6076f1eba12be8146168a2205dac362915ed9a16dd96f305f0bd4df591b2097488cb97680b6ed6df8088480a2e5b6b9599a6db7d049267a2f3151a418cd6082696416c1a099ee00145c060beeb76db3fd15deed3c40623aa2c119bf2c3be77bb4d3ffd2f061fc29bf75a70b1bbf7f88163006bb0e0571a01c6bffbfff5d7778f111111110a4f4c12676ff0eae122dbd80fb0ec78ddcc0484ea05bcd658f17c4f1dd5b50082aa064838001480582126a3070af6db6c80c136d6c002a16dc6298652c59c02a4900f049231249258150025371b2d8280201628d015d16844a9b4d89b7d84a88c49308aa20924a96dc92024d740000275386d93043a4938298036fe56a460286f6dbe952bc01b719440aa118724a24021661b1234641237246e58cc01908801558095c88001074a96dfaad81c9248010536eb700501b149123126dd95b09251a96214061b4e36d36e375b6eba520820d05004524482844260324024c0192490c06b20180121c3a04284203b0124c11292886092971b76b672b68242db8896c98ca00b2a48dc14456880eb29a152921228e5aa940105920a541147239249412a15460000cc0dc8e1a6d08924e2b1204020c40c000042907005029a91e04b48c49945020409ba92258
            else
              0x34220e445a4ccb209a480d8460309c004c10a502b0581204922864b239128066103407c91e1e06e324926424d25b4ab0976d6a4c010178490a5ce298f9b820125540128c2008a2680408c30d2ed88852200049255a4924aa08807027127608a000c804930f41200d94608db8b80018569a4e24912226936519a8000090180058a06024186dc5c24ec6dc236189b8e58236db5649296c5a060000113518962a24a9d734d289c8b4c7924880f2940140f204a0e108107482070522c8c44c0000951b7006c81100d070ca02492b040c6c0b2250cb504912ac84aae4a36939524236000082137c944d009455b49596a900a3aa286c014520a200209250159a74432242824d40b2dcc40000e8d647409044c0aa0a06900a86ba008ab7203eb4aa6c145084758240a33543635b46825c0000a0d056c1b0d00443127080042db060b0c364840c0216a61950151304789b406793cd2004000040086008dca1b6000036a96eb6f7006c492485251096db6db408b6c02a840148a000005b41d075894dba86dbb6800011092002cc495aed4da2c0480064b02c30c7166b7c7c96db11b6060d8005630c1b709a7400003092017f004d51252d79bad8024186dc3686c3152670c924b2d83a660360f13c97f7042401008b74929044160c318808825a0335841b2fd900cc0800555400080c00ab613492493483078cccb0baebee5b5126c880013551d2c1604a4d3008c7d52cf68c91262217038688096c1b41569b74a0ddb61aaaa1e012036152506833451806d0028c62168600121d86a280012a2a48ac400410280100141281221044280103428924886006a912d14b1007680928050e02385200b80c13702b1c000001c894936000011400b2a249169c4e906b4ab6cda062002b201502436001e010080021032286f7be242834026194a24006416d8004800a08a9ea20118c240000c500058c80468d06037e120ca425b16c10619249e00612424989055500bd800120a4802858048c483600820800003450247249a4108a6106010d000924a0117127610eda24aa49c92492292cd96c28b76d46186fb02760324c715246926aa6e124a9136d24806aa1ec402c1018692e95540e58415201038286292c512c92c88106db7967db07c0026d20a8538f6b58758428021cc11d25e4b8a816a30cb80251a0372245541859875d6dd005636215b4582069e76bdb6db6ce461b1b5983bb66d8bb21fefff778d149a4375ffdea130b0005840a72fda55bc8540379002e6f3c12c3fdc37c7ffbbc010d891bd8886a408b6c434030cc5b8012b62db05d6dd66c3f05fba122100a8501206091cb64169bb2548008001641b61b9d849148aa909a24ac3436ec7ac1aa605a2d602b6da20800bb6aedd801a8b90b75e44864450d9d80dc4fe7fe22e480000028904903b46c940d94001b61
        else
          if index < 19 then
            0x54614012402344a8012c76b6db4914d4944944d54b0a89448b4925243252cd89a4c33073e8d28d36e392ae452292492c9246ca1a0282a9254512d50285a69448a6a3134814001650268070214008121422e14b452c42c4412500141374144e94802e055411240061c6b940db8450dcc0000002808949360002980880c2c84a906ada9001245123514924c96da40a36229b00004265b6db641828005c26c9008832091271daa836daa36e30104240680002a0c0d8f395e990a35006000c200000a54a811509c9d92401201030088860000a4400018180024101105c10080502800008000731494694168506000dedb6d50404195403105818828520224868897240f200000001300906c06d92497600db6db6c005a406c40d90c88c892484981609b1b90948416936870c009069b04044a62505869349d89aa24966924c6828028d80b10841d1c72292d329074b0066e0d805c28a24010980289006f06e9125118202aaa5520514a4948c5b8936d98924800154082a8a455045b286412810000c40041600f400186d8a2aa0a8003db6c305110d81551480400000981522c4a888955204a010a1040080490a4603200920801939248180280a948132040000009934308804b20808004005204a4a282808001904902400000820124832a4812217016ac14b030004907770800000c072f018280e3814d21b622030016c8088000000c0a6644242516602202652392291c52409c49449caad38c497289292292391c91c7000c8000a185204aa03031c9600d6092c90001180226000c8a4f820965b00c0940124088d9400d306092912151402e160d405081b0140b2a4811c4b80392a24bd400409411c6a472453e27136e370686a9a49b7246d3a96dbdc52492c926d1c96932db6cb699a58002c5440a11436fd8a488c9928002002411506a40950f5421220000081800c48ac1290905450ab2c10bad6e800db936820180a220201b0021302b663c8056a9612993145720a00a409501b4e06d488a815406d208142afbf8e8032d2423031c24c0004b496e004e490a6a0290204040994008180193202a1301c74d291b40ba909b12191111120461c9232e5919a01a64018e161e4a582380496105e000469002495400c9249601414a025b2a4912a0f6ca906eb7105321a9425a550185604606d80224d34dc4934c25184a248200044080d90158542428340da080121884928008001a2286dcc5d2a3acd800809ae89b0005030d924d369e000006b6403e002490091c9000000626da7d02f9205239223a038c0d50724a2091ac28004206a1624a40012c6b612ac4605810b2490521c26f20810124128a056a476476db76b6e16d01c0eda20082400a121602025c3280241c009d5a948c4ad4a2409242a89491c6aa892a059606188856200622289045d08948120ce
          else
            if index < 20 then
              0x4802b50d88cdb0d94ea925964821028140905110a0401ba190104556250001115536ab4addb6394031f000001b000ce000014380061b22000d2525a225259ade22008326e4725229248ae2a26c600030008f8a03498104d0036e4b64a4a494000c094884945012a6209d1b649252a21a09a6ea051500032924a20002928b8a1bc0040240a1edc10404d29025249a8d96aa8d92e361d51200402db8034252e4dc0002686003400526220c4724800939272369235a4235641540e0000a45a80248808012145438a0809fdb8dbb6cb2b020163b460da19818139d60024004904c017492441001a4d800060552491452bd2cb62490a28d6992070392d965914828d555521655b77379c8da6594b26f6d2492552d873cdc0124929964b4964058d55900551120a89541485a268d6995136d28060b09124832408a21420950a4c84915254a2cab6d4494061b9ad6d2700a100d012296a80c924124324b2cb64b34924985836185db70587a8bf6ffecf925146de0000b21923d420b648521c39002d2484aa708448042a4492312b13d2126db910e6ba72362bae46e26c2481244810a00530a4ad75c4cb040c414434930b663b2b79a32176c740aa00301a65a82400090492b20002a3750095b5a91d000c329524127522924a449b6d069b41c8e34a190b45ca925120912226924c233480640a12006c16d03098607120828e0906c8b6d0b078e01e0240244d2946ac09a44e592d8eb7266db9648ab34d92371585a2f272c9212094ca3578456e8d6a64b15248d24da4d432496d974b36ff6bb5cda412c4a01600092c07500a2a88140034880108080148722b15893aaca9b488ad25134c510924801202a64924b64564b2c92551548051b52db0db29045c919592096695a76449c454dd3420cac5aba17248d3ada95b51251b8f0db85a2e45153014a840915856eb24b0049c8c4165118aec334c8982ed654eb6d269892371328d92554824ee8890000292c396914c92e1b46303659b440ba0cb2c789353b1328e899f0b522741161c8835210dc240150c110000150323000a17a80194e0000000c8000001502ae044043474aa010185c0a9e790292081449050d1413aea5440e3782a8aa0024e931d1800050400635420ca3132480040a550560020124724480b2513549234a292c40436de1c921322524894b240003d88100320011002a224545ec426140c04a8a222c4db340032d948c19240d4550806dbb03b0121080821248000d82c015428710202e0a49a8c30887db6db21826dad8001649448008f530ca58b380501e0924624924b02a0129b8d90d82d003021b00a14680ae8b42284492426df6128146fe49001cc000369550a8924141205680da686a0001952a43636ed324b2c9640280006702297850201008c901060a549b7c20006c4a5c9b7ef9734149
            else
              0xaa06483c0002900b0424d460e15edb6d900026dad8152a045427276490080583008848648000522001208003030008860b820100a05008840c90417550040448a00018012aa29a913924324964b000000182110364ba26c0a02800065828801a4c800729040d06081b81913489546d349a8d2924a9c88c11b6db788184012722924031286601239247048a452d8ad56410003614b936f013028cd5801c0036fc0cc9212a2302484c611a11ad82104a4b78b60322488000801902008440d10200431e240d64c3215225018c6d422200004900805905304a490404a4322914924024b134a30c926ab6e3eae50a92489c9248e0224000a40808a00002a0000b0106f506a3480010068d4960683592492c9005aa02110400422400830dc91908114850282944a4900124804825a240c00001064a2d252292892420b040152920dbadb1042a420552820d0080092616417216816da1500060822440860003050810014b6d80d90c3c8080002224228c5843101c49600256dfb1154a5820388081014b6036430d854c00b01440c0c0004742c30008a84ac365b524921c00282004aa25369355378a2000a240c098d8000076252a89250094924460020000241080422a820ae01436dba220c368400816b54565a4e3723a6dac000002e0000c06415231207008e81146c24a0720173cd8c8010302828000061a2481010001a4038004040006002286037684d806120524560203038592a4c6044a9492591b4e672c8804480280148a9275b74a300002894a448152c91c96a5246db203a20000002028b440000c0140030800290aa155005201000180a36d05186db62a216a6cc5aadb564323000902c49c92256db604db6adaaa562aaea80000016c0600018807e10709288100800036424d8493c84919048189248791424536002094001edd2da0e00000180180612464160800402000019230092690072000000f04000c00040411b2001000c0000110021118a4aa1649201c006484d3888064521d20b202880800809a2040921000c41912cd8012100342460b00014a02030057036c012491ca4882b01e184ae490
  else 0

noncomputable def referenceWord (index : Nat) : Nat :=
  if index < 70 then
    if index < 35 then
      if index < 17 then
        if index < 8 then
          if index < 4 then
            if index < 2 then
              if index < 1 then
                0x805e010589c3e4a9c002a4022eb2c7e48001c4012eb2c7e4805a012eb2c7e48001f6010589c3e4a9c002bd2200151c2eb2c7e48001b70609c1eefefac48802d20c0589c3e4a9c002bf014c8ef89d988002c3100589c3e4a9c022014c8ef89d9882381d4c8ef89d98801b060589c3e4a9c0150409c1eefefac4861f390589c3e4a9c001a902019e02c6150008f10b068802a628068a1201ad00500509c1eefefac59c31070007850409c1eefefac48420160006eb180006d3010006d2142eb2c7e48024010589c3e4a9c006bd010412020e070136180736160c46ebd3d5cf9ae3c505982201a00998010004ce040004f40a4c8ef89de6e005f431300b030c0341003f01003e084c8ef89de6e004f60d0003df030003dc090003d3030003d004000d040011134c8ef89d9880050a001f0d00029913003e01163d014c3c08068e07a0054c8ef89de6e002fc030002f9180002e10d0002d4010002d3112ca6804f080406d9070006d21900029a200029180c018f04068e05fd29068a02bf14000914068a029713000d01000c04040594040005900503f8f1b3b7dd9c9b01f60103f8f1b3b7dd9c9b01f50123f801f41103f8f1b3b7dd9ca701e30146ebd3d5cf9accfd01e206002a0b0031020038034c8ef89de6e001cc2601a01401001823068e04970d46ebd3d5cf9aeeed350a0004806d0589c3e4a9c003014eec27013040020589c3e4a9c41a010419010c2e020c070109c1eefefac4b2220132210309c1eefefac48001033035020589c3e4a9c012014c8ef89d98801b042eb2c6b6e402fc0c0c160e09c1eefefac48002044c8ef89d9880040609c1eefefac480010409c1eefefac480030409c1eefefac48001054c8ef89d98801601001201029001050c980105029002104c8ef89d9880090d4c8ef89d98800f1009c1f2c7e2b480080103c8e7f080070209c1eefefac480010209c1eefefac480050909c1eefefac48001034c8ef89d98803d0802900a0f006d030c9801050290020b029005060290070e09c1eefefac4800301002e0609c1eefefac48006010c9802060c98030509c1eefefac4800a050c9802060c98040209c1eefefac48001030c98070309c1eefefac480030509c1eefefac480080b09c1eefefac4800c0202900205029002070c9801034c8ef89d9a901b014c8ef89d98801a0109c1eefefac4803e01029018200c9801020c9801020c9801020c9803010c9801060c9807080c9803040c9803054c8ef89d9880020109c1eefefad0980b020c9802030c9809024c8ef89d9880030109c1eefefac480050109c1eefefad09803080c98280109c1eefefac480010309c1eefefac480010309c1eefefac480050609c1eefefac480020509c1eefefac480010309c1eefefac480060809c1eefefac480030409c1eefefac48001110080
              else
                0x103f8a5a4bfc084990da70b4c8f9ea6bae20bba2e01a2acff8eac89a213ad0216dfcb92d7b0eeb808d6050405190201f50104028f171dde81fdb9e19f0cb61846ebd3d5cf9ae3c50c9e0203f8a5a4bfc086890c9c0c16dfc68993d7d0a41d1016dfc68993d7d0a4211b0012a40e000bd70c2ca6800bcb2716dfc68993d7d0a41a1104090550b211cd11068a3e0303f8a5a4bfc084910afa031de38bc19e8aad0a9c0103f8f1b3b7dd9c9b0aaa060011af150010d918001182072eb2c7e4800d0e4c8ef89d988001064c8ef89d9880080a09c1eefefac480020109c1eefefac48002062eb2c7e480140c3606093011020589c3e4a9c006014c8ef89d988007040c06044c8ef89d9880020a09c1eefefac480010b0589c3e4a9c00a014c8ef89d9880191a4c8ef89d988007084c8ef89d988001054c8ef89d9880010609c1eefefac480010509c1eefefac480020109c1eefefac48003060589c3e4a9c00b010589c3e4a9ea0fe60101a011ab010003fb01004d0109c1eefefac4826703004a044c8ef89d98806901006801004901006601068e11cc010203db024c8ef89d9880030109c1eefefac480050409c1eefefac48203c2060589c3e4a9c01803000f1609c1eefefac480010509c1eefefac48003060589c3e4a9c00d0e0589c3e4a9c0030509c1eefefac48001064c8ef89d9880030509c1eefefac48001084c8ef89d9880030109c1eefefac480060709c1eefefac48001060589c3e4a9c00280110024010023010589c3e4b4e00ede044c8ef89de6e00eda0900140400102300018e0d000190010001aa3300230a0210f3010410f2080010ea0b0010df010010de1100088a0301d006f70108840db5010001e90f00029d0401a1e0f0968ef1d006e2334c8ef89d988002060589c3e4a9c014154c8ef89d9880020316dfc68993d7b8cc020301a1e0c1e3c8c49a0f0116dfc68993d7b8cc12034c8ef89d988004014c8ef89d9880050109c1eefefac480080a09c1eefefac480010509c1eefefac48001050589c3e4a9c0090c4c8ef89d9880020a09c1eefefac48003060589c3e4a9c014154c8ef89d9880030d4c8ef89d9880030109c1eefefac480070c4c8ef89d98801d2009c1eefefac4800103000ed90109c1eefefac480010209c1eefefac480010209c1eefefac480030409c1eefefac480020509c1eefefac480030109c1eefefac48004064c8ef89d988002094c8ef89d988003084c8ef89d9880020309c1eefefac48001044c8ef89d9880030109c1eefefac48005034c8ef89d9880060109c1eefefac480080c4c8ef89d988008014c8ef89d98800e9a0109c1eefefac4802707000e9208300b01300f1030040809c1eefefac480010309c1eefefac4800103000deb032eb2c7e48001c3010589c3e4a9c0028f020001b1012eb2c7e4
            else
              if index < 3 then
                0xc01df9031de38bc19e8aa902be011dde81fdb9e0fb1df50703f8a5a4bfc084f904e70203f8a5a4bfc085a91dec024c8ef89d9880040509c1eefefac480010b4c8ef89d9880040109c1eefefac4800a0b16dfcb92d7b0c9b01dce0403c8e88aa002920103c8e7f0fa04c201001dc80d001dbb0503c8e7f0fa04af0203c8e7f1861db40203c8e7f1861db20c241da60101901da5112eb2c6b4c8048d022eb2c6b4f418ca05001d8d020589c3d9bc9c18c405000f011dde85c6a1d1871d850f01eec28ec6848503ef011dde85c6a1d1871cf50f1dde85c6a1d08d03df0103f8a5d2f286b5a51ce503007904007508006d0400690500641a000b1200410903f8a5a4bfc086911c981b00130a01c01bf30b041be80103f8a5a4bfc086911be70f0802d1060802cb050e12900e0802b7010cb801c10346ebd3d5cf9aef951799042eb2c7e48019012eb2c6b6c41bb603000b0803c8e7f1ae11fe010589c3e4a9f401c60101fc02a10203c8e7f1ae1ba70203c8e7f1ae1ba5012eb2c6b6f41ba4010589c3e4a9f401bf014c8ef89d99fe01be0101fc0299010bd60298030589c3e4a9c00c010019010017012eb2c6b4c41b9a04041b96020589c3d9baac11e60403c8e7f0fa1b90010589c3e4a9c004012eb2c6b4c41b8e014c8ef89d99fe01a9010bd60284024cbdaae3ccc41b8a012eb2c6b4c41b89010589c3d9baac1b880101fc080109c1eefefacfd801a2010bd801a1032eb2c6b5a81b8207149c8ba8acd9af1afb011dde81fdb9e1af1afa0101fc01c9020589c3e4a9c00193051dde81fdb9e0fb1af201006f0503f8a5a4bfc084c51aec010bd601e30303f8a5a4bfc084c51ae8020bd601de0403f8a5a4bfc084c51ae2010bd601d905000a0846e291e6d0a08aad1ad40601fc01c6010bd601c50b46e291e6d0a08aad1ac2010bd201b905000a0400060c03f8a5a4bfc084c51aac010bd601a32646e291e6d0a08aad1a850701fc76031dde81fdb9e0fb19fb050bd66e0b03f8a5a4bfc084c519eb0603f8a5a4bfc085a919e5024c8ef89d9880130303c8e7f080050203c8e7f080050f09c1eefefac480030509c1eefefac480010309c1eefefac480110d09c1eefefac480070b4c8ef89d98800a0109c1eefefac480190103f8a5a4bfc087a519ad010819ac030819a902019e0e0546e291e6d0a099f519a20246e291e6d0a0988519a00e09c1eefefac480030109c1eefefac480030109c1eefefac48005040cec198c0218198a052eb2c7e48004f40900211b019e1d011dde81fdb9e0ed0f8c0846e291e6d0a0a0a50dc02f000497042ca68001c83146e291e6d0a09ff50d89241dde81fdb9e0ef0dfc092688d5a209dd1004f6800de31700420e0009b405000f012ca6800db805005404000a01020e051dde81fdb9e0ed0da9011dde81fdb9e0ef0da8
              else
                0xf9c3d524f4010424f3010c24f21103c8e7f1ae24e1032eb2c6b4c00bd8010589c3d9c6f41ff5022eb2c7e4800bd4010589c3e4a9c20bd301361fec0102901ff4032eb2c7e5f005c414042404000f050cd41fdf0c000ba61c0404ff040589c3e4b4e204fb03000b830f01eec1e8bdb09b0af4021de38bc19e89dd03ef0103f8a5a4bfc085f123f702001d152688d5a201d1121de38bc19e89dd028b0203f8f1b3b7dd98ef03c30103f8f1b3dde5ecef03c20103f8a5a4bfc080ed0ac40a46ebd3d5cf9ab89903b70146ebd3d5cf9ad6851df60709c1f6d58d88ee23b8020223b6010002dd0846ebd3d5cf9ab89903a4050423a80109c1f6d58d89d40aa10101a1e0c1e3c8c8940aa00101a1e0c1e3c8c89023a50116dfc68993d7d0a423a403000a9b0101eef09b85948b03a0201de38bc19e8ad31dea06149c8ba8acd9df22fa0102d6c4e2dbf7c99522f9081dde81fdb9e1e909eb0103f8a5a4bfc087c922f00e000e0703f8a5a4bfc085f122db0146e291e6d0a0939522da070002c9010002c81e1dde81fdb9e1e909ae0103f8a5a4bfc087c922b30f00261703c8e7f884011c16dfcb92d7b0f59421f13146ebd3d5cf9ab89502050001b13d0001e90603f8a5a4bfc088dd07f20146e291e6d0a09da520f70e3620e90346e291e6d0a0939520e60201a1e0c1e3c8c49820e42409c1f6d58d89d407ba0101a1e0c1e3c8c89407b908028020b70346e291e6d0a092e520b4030820b10101a1e0c1e3c8c3d407aa0f0820a10101a1e0c1e3c8c3d4079a1301a1e0c1e3c8c3d407870116dfc68993d7b3f007860116dfc68993d7db94208b03000782091de38bc19e8ad31ab20503f8a5a4bfc085f11ffa0146e291e6d0a093951ff90a46e291e6d0a093951fef251dde81fdb9e09d06c40503f8a5a4bfc080ed06bf0503f8a5a4bfc080ed06ba0146e291e6d09ff49106b90903f8a5a4bfc085f11fb60146e291e6d0a093951fb50503f8a5d2f286b4991fb00203f8a5d2f286b88906a8031dde85c6a1d1d106a5011dde85c6a1d1d506a40103f8a5d2f286b89506a30203f8a5a4bfc080ed06a10102801fa60103f8a5d2f286b9f11fa50703f8a5a4bfc080ed06980103f8a5a4bfc080ed06970146e291e6d09ff49106960102801f9b0203f8a5a4bfc085f11f990146e291e6d0a092e51f980146e291e6d0a093951f970300068e01361aa00102901bfc0303c8e88aa0170c181f830916dfcb92d7b0e8e41efa030589c3e4a9c0020a0589c3e4a9c00f144c8ef89d9880050109c1eefefac480070d03c8e88aa0270709c1fa9df4f8a41ec406001ebe1201a1e0f0968ef1c01eac0d0589c3e4a9c0040501a1e0c1e3c8c6a01e9a020589c3e4a9c02d0401a1e0c1e3c8c6a01e940116dfc68993d7c5841e930e01a1e0f0968ef1c01e850c01a1e0f0968ef1
          else
            if index < 6 then
              if index < 5 then
                0xa5d2f286b7a12ce3050408070ca423b80e1a13c3010589c3e4b4e20db70501eec1e8bdb09b13bd050589c3e4b4e007dc0a1a13ae016813ad010008b90c1dde81fdb9e0e913a0010cd423960203f8a5d2f286b9a12ca30a602c99052eb2c6b8f02c94010589c3d9d3d42c93032eb2c6bae02c9001040904042c8b0a2eb2c7e5f00cf001086f030cd422f603026f04029022f510007501007405029022e80c1de38bc4d985dd099f0b029022e2060cd422df040cd422dd06029022d9010cd422d9020001b32e1c01850106a412810101a1e0c1e3c8c6a412802d0cd422ad194c8ef89de6e80baf0d149c8ba8acd8e911ad01149c8ba8acd8fb2ab20102d6c4e2dbf7c5a92ab10f0ca422841901a1e0f0968ef4942a890416dfcb92d7b0e0882a85040010fb0516dfc68993d7d0a429fc140402bc013629e70c0010d5013621d102000e0a0002a20c0010bc013621c8070047020005bf0c0010a6013621be020010a301001c0400310400109a01029021b80f00108a1b000fef010290219d032eb2c7e4800a02000c014c8ef89d9886122b680fbd050cd4219e0c058d8ccca5da09a1060589c3e4b4e004b3014cbdaae49bd8099a030004af0b03c8e7f0fa289d0103c8e7f1840f96012eb2c6b5a8289b020009880b0408fd033082d0e780a2a295288b1309c1f6d58d88e80ef20109c1f6d58d88ee27f70109c1f6d58d88fa27f60101a1e0c1e3c8c5a827f5020003fa0e149c8ef194c8e90edf0102d6c5918ebdf5a927e4021dde81fdb9e0e90edc17000ec5140ca427b70809c1eefeffbaa4089e013082d0e780a2908927ae043627aa01029027a90303c8e7f0f80ea0010427a5030ca420c90901a1e0c1e3c8c49027990116dfc68993d7bffc2798142ca68077090026fb0d000de801029020a103000de401029020a303005804000ddc01029020a003000dd801029020a0033626da0200130e003c07001f05001a01028420880a006101000dac0116e987f89691fae4010a005501000da00102902089030001bf01004f01000d9a04004a01000d95010cd42084020001b5264c8fcac2809c25f2020c8e10f90109c1f6d58d88ee25ef011dde81fdb9e0e90ce8070282018401680ce00306310301eec1e8bdb09b0cda011dde81fdb9e0e90cd9011dde85c6a1d1a10cd8046c770303f8a5d2f286b68d0cd1080bda06be01029025ce091a0cbf01680cbe070001c40503c8e7f1840cb2012eb2c6b5a825b7060cd41fd70b1dde85c6a1d1ed0ca00103f8a5d2f286b8f125a50b1dde81fdb9e0e90c94071dde85c6a1d1a10c8d01028425920604258c0460258804042584030ca425810202110104160246e296f093f9cead24fc0146e296f093f9ced10bf50403f8a5d2f286b8e124f70103f8a5d2f286b8e90bf00103f8a5d2f286b8f124f50146e296f093
              else
                0xd7b0f0a4309103001788012eb2c7e48003014c8fcac2829410fc0109c1f6d58d8992308b0203bafcb646054c8ef89d9880040516dfc68993d7c2900286030589c3e4a9c0030509c1eefefac480010409c1f6d58d899002820101a2acd0dbe5ddf410e20101a1e0c1e3c8c5f410e10116dfc68993d7c3942ff0020589c3e4a9c0270101a1e0c1e3c8c5f410dd0109c1f6d58d94b010dc0101a1e0c1e3c994d410db0101a1e0c1e3c8c0ec16e40102802fe90116dfc68993d7c3942fe8120010c6013810c50109c1f6d58d899001e30101a1e0c1e3c8c5f410c30201a1e0c1e3c8c5d001e00101a1e0c1e3c994b001df0216e987f892d287a010be0201a1e0c1e3c994b010bc030bdc2fc90309c783e1d9a2ac10b60109c1fa9df4f8ec10b50101a1e0f0968ef4982fc40209c783e1d9a38c02be0109c1fa9df4f9cc02bd0101a1e0f0968ef89416ba0201a1e0c1e3c8c5d001cd0101a2acd0dbe5ddd002b90101a2acd0dbe5ddd010ac0101a2acd0dbe5ddf410ab0116e987f892d287a010aa0101a1e0c1e3c8c5d002b50101a1e0c1e3c8c5d010a80101a1e0c1e3c8c5f410a70116dfc68993d7c3a010a60116dfc68993d7a49016af0116dfc68993d7c2841fe60116dfc68993d7c3942fb3030c01bb012eb2c7e48c02ab012eb2c7e48e109e010589c3e4a9f8109d010c02a8010e109b0138109a010016a301361fdf01029021bc0300029c0101a2b29dfbb0992fa30101eec1e8bdb0992fa2014c8ef89d988001070001a10114a194ec918df91089011de38bc19e95f910880409c1eefefac480010603c8e88aa0040a01a2b29dfbb0992f840101eec1e8bdb0992f83074c8ef89d988001050589c3e4a9c0050104060203f8a5d2f28785c101f0034c8ef89d988001034c8ef89d9880020109c1eefefac480020803c8e88aa0220103c8e88aa04d107415ce0109c1f6d58d88f415cd3d2eb2c7e480020301a1e0f0968ef784158d044c8fcac2809e158902020efd014c8fcac280961586040589c3e4a9c004010589c3e4a9c006014c8ef89d988007034c8ef89d9880050b040ee80109c1f6d58d88cc14f10101a1e0c1e3c8c6a21fd903006f010c249e022688d8c06c0103c8e88aa00edf010c0ede0109c1fa9df4f98014e70101a1e0f0968ef4e02dec0b1de38bc19e89e509aa030055031de38bc19e89cd09950709c783e1d9ae9c0ec40801a1e0f0968ef78414c6031de38bc19e89cd099b0103f8f1b3b7dd99c709a2110ffd9082a9a308ee0c4cbdfd89e49e0e9b0109c1f6d58d88f22daa0701a1e0c1e3c8c4b02da305001208180e860434148c0416e987f892d1fdf00dfe0401eef09b859489098e030ffd9082a9a308b1020411cd0a2688d4a013f50103c8e7f1862cfa021dde85c6a1d0f913f20b0c1c020409010e0a010e0d040c150203f8
            else
              if index < 7 then
                0x9c8ef194c8a505bf0102d6c5918eea9f8105be010402b30302d791a086dbdfed149b0102d791a086dbdfe106a601308c92d5ffa1e08114990201a2acd0dbe6aea01497020402aa010c02a90302d6c5918ebdf98d1a9b013082d0e780a2a59533a0013082d0e780a2a6811a990800790100339606001a8a0136338f010290338e0336338b1a0039040002a0094c8ff0cad6900bbc021dde85c6a1d0f919dc010432e10e029021e40209c1fa9df584d404e0020032cf010203a80301a1e0c1e3c8c7e032cb0403c8e7f18632c7070232c0040432bc050032b7010032b60309c1f6d58d88e419ad011dde85c6a1d0f919ac0704090401a1e0c1e3c8c7e032a70346e296f093f9b8c1199e080007800916dfcb92d7b0e4d41cb3040403cc010e079c024c8ff0cad4a001bf0109c1fa9df4f98401be020288058501681982010001ba0801eef0c18dea8d12ef011de38f8a8685e512ee0d03c8e7f0fa31f1012eb2c6b5a831f0024c8fcac2828804ea0109c1f6d58d88e818e7014c8ff0cad68c12dc014c8ff0cad69012db0109c1fa9df584a412da0609c1fa9df4f98631e40809c1fa9df4f8ee31dc0109c1fa9df4f8fa31db0101a1e0f0968ef5a831da0201eec28ec6848504d4011dde85c6a1d18731d7150231c2010431c1081dde85c6a1d08d04b5011dde85c6a1d0ef31b8011dde85c6a1d18518b10103f8a5d2f286b5a931b6020431b4010007080431ab030c31a80e03f8a5a4bfc0d1b103a90700188d0303c8e7fca401ea0a01f003950150d00394014c8ef89d9a8811f40109c1eefefad0e011f301028811f2010ce011f10150d003fc010582e011ef010017f8010ca430fd0403c8e88aa0120d3002fb014c8ef89d9a9411db01029411da010cd421a9030589c3e4b59811d6010bd811d5013621a701029021b0020589c3e4a9c007010bd002ef014c8ef89d9a9411cf010bd411ce0150f411cd01028421a2010cd421ac0201f002e8014c8ef89d99fc11c80109c1eefefad0e011c70101fc11c6010ce011c5010bf4219c04058d948feea803c7010589cba7e48803c6014c8fcac2809a1382022eb2c7e4803d0109c78098f1b2d811bb0101a1e0c1e3c8c5f030ca0516dfc68993d7c2e821ce0301a2acd0dbe5ddf411b20116dfc68993d7c39821cc0309c78098f1b2d811ae0101a1e0c1e3c8c5f030bd110c02bb0109c78098f1b2d8119b0201a2acd0dbe5ddf41199013411980101a2acd0dbe6acd411970201fc11950409c78098f1b2d81191013411900101a1e0c1e3c8c5f0309f021dde81fdb9ebf502ac024c8ff0cad68c118b0109c1fa9df4f8ee1a8a0209c1fa9df584ec11880109c1fa9df4f8d403930109c1fa9df584f411860101a1e0f0968fc6f41185010430940101a1e0f0968ef380038f0101a1e0f0968ef89030920116dfcb92
              else
                0xf89d9fe41a960103f8a5a4bfc084f539a52501eec1e8bdb09d39800101eec1e8bdb0a11ff9011dde81fdb9e18738fe020589c3e4a9c00b01028438fb04028438f7040bf438f30509c1eefefac48001040589c3e4a9c0150b50f419cf0b09c1eefefac480010409c1eefefac48003050589c3e4a9c00b0e09c1eefefac480010709c1eefefac48001054c8ef89d98800a0c09c6f8c2d4a5d00ba1010589c3d9e1d00ba00403c8e88aa04b010003d8010003be010003bd0403bafcba08f3022688d69808f1010589c3e4a9f00b92030cd4389308000f1100039a010003990302d6c5918ebec2910a85024c8f9ea5ee9406fa08641ee60104841ee50101a1e0c1e3c8c4841ee40601a2acff8eac909418d40116dfcb92d7b0f0a437e30216dfcb92d7b0f48437e10601a2acff8eac91800ad70116e98d81d6abba8018ca064cbdfd89e48a078b014c8fcac2808a078a0109c1f6d58d889c07d50109c1eefefac48611020589c3e4a9c00b0303f8a5a4e5c8dcf502ec140589c3e4a9c02b0e4ee006b00100170400120d01a1e0c1e3c9989009a7071de38bc19e96851881011de38bc19e96911880011de38bc19e96950a8b0103f8f1b3b7ddee9517fe024c8ef89d988002ac010002ab010002aa010002a9064c8ef89d988009014c8ef89d98800b0109c1eefefac4800e1603c8e88aa02e09023c050581b207d01b081c0600018d01029023fa020589c3e4a9c00a0504f68e0a0909c1eefefac480030703c8e88aa02f020cd423eb062688d5fc05a202308c8dccbbc3acb930da014c8ef89de8dc1789020bf423de1109c1f2cb9dbce00fb41203c8e88aa01f0101eec1e8bdb2810882013416e20c000d0f0ff9c79a9fb707e60101eec1e8bdb28507e5020008012688d5fc19022eb2c7e48005010589c3e4a9c00b05000e0109c1f2c7e2bfd4010403c8e7fbd612020589c3e4a9c0020409c1eefefac48001074c8ef89d9880020109c1eefefac480040b4c8ef89d9880010702d6c4e2dbf8959107b50103f8a5a4bfc0d59107b40209c1eefefac48001040589c3e4a9c0210150f4168e010cd4238d0250d007aa0109c1eefefad0e0168a1003f8a5a4bfc0d3a52ab30846e291e6d0a580ad2aac0246e291e6d0a08aad3580034c8ef89d9880020409c1eefefac48001030ba805fd0409c1eefefac48001034c8ef89d9880060109c1eefefac480090f03c8e88aa003e5010589c3e4a9f815ce01029022d90909c1fa9df4f8fa34d40204841bcc0301a1e0c1e3c8c4841bc90101a1e0f0968ef4c834ce0f0e15af013622d20b00270400170a03c8ecf2d406b402058d8ccca694079f014cbdaae49e941592140ca422bb0e0cd43480032eb2c7e5f014ed08029033f5020a841aed0e0589c3e4b4e202ea072eb2f3ade005ed122eb2c7e5f014bc010001ae1b14
        else
          if index < 12 then
            if index < 10 then
              if index < 9 then
                0xb7dd9a914b0246ebd3d5cf9ac0994f0e16dfcb92d7b0c9b03e9a0c001c2346ebd3d5cf9ac09d0c0246ebd3d5cf9ac099160c3082d0e780a284d13ddd090589c3d9e1d03dd40346ebd3d5cf9ac099020346ebd3d5cf9ac09901042eb2c6b2a03dca012eb2c6b3803dc9010589c3d9b4d03dc8012eb2c6b4f03dc7010589c3d9bff03dc6010589c3d9d6b03dc5052688d8c003d90104f6840e99010c3dbd022ca68e0e960101fe1eaa01363db9030589cba7e4822d024c8fcac28088360800230109c1f6d58d88a43b1a0008010589cba7e48223014c8fcac28088450304f6840de701341dfb010c26d7023226d701029226d90402903d83152ca68e0add0209c1f6d8c884e80dc70802903ce41301a1e0c1e3c992cc1dc10101a1e0c1e3c992d81dc00116dfc68993dcae801dbf08001011000fb2012688d6940d900150f41da401000faf010cd43cb204000ebd010cd423b52a09c1f6d8c885980cde0114a194ec918e911cf21c2ca68e0cc10703bafd980cba01149c8ba8ace4d11cce030582e01ccb09001c0a0ba00dd7081dde81fdb9e08d0dcf194c8fcac2808a0a0209c1f6d58d889c100a09c1f6d8c885900bf60101a1e0c289d199f40bf50109c1f6d58d89903b990101a1e0c1e3c8c5d83b980101a1e0c1e3c8c5e425f00116dfc68993d7c39425ff0516dfc68993d7a490010316dfc68993d7a490010509c1f6d58d88a01bf90101a1e0c1e3c8c0ec0301081bf70316dfc68993d7a490010416dfc68993d7a490010404f6800d8b0101a1e0c1e3c8c0f81beb0102d791a086dbdfe10df60116dfc68993d7a4900301181be80102d6c5918ebec7e10df30303f8a5a4bfc081910d83043082d0e780a2a68121ea05000de70102903aea0716dfc68993d7ceb425dd0314a198b4f8fe890ddc02149c8ef194d4c90dda0a006b01000dcf012688d6940bad01000701000dcc010cd43acf043414e302028a1bb90b09c1f6d8c885980b990e000d0f2ca68e04c80203bafd980afa0109c783e1d9a2f40d9a0803f8f1e1eaa3caa10d9206149c8babe7d58d0aeb022688d6940ae9040589cba7e4b81499014c8fcac2828a14a002028c0d8301028a1af6010c881af5014c8fcac282881af4014c8fcac282900cff0109c1f6d58d94881af2014c8fcac2808a020109c1f6d58d899625910207d439fe0101a1e0c1e3c8c7d439fd0309c1f6d58d889c0401181ae90401a1e0c1e3c8c0ec030216dfc68993d7a4900305181ade070ff9c79a9f830bf6022688d8c003012688d8c20c8501041aeb0203c8e88aa40c9b01040c9a010e1b92032688d8c005010589cee2e08608f4020e0ca301041bb4020589cba7e4820989020589c3e4a9c0020309c1eefefac48001084c8ef89d9880010509c1eefefac48001020cd42689082eb2c7e4803d1301c00bb6014c8e
              else
                0x94d8a513e50146ebd3d5cf9ac0d502d2040442c306149c8ba8acd88142bd01149c8ba8acd89942bc0102d6c4e2dbf7c1c142bb040589cba7e48242b7020192abcd808142b5010ffd93bda5d301b3020ff9cad59b8342b20201eec28ec684a142b00b1dde85c6a1d18542a5021de38bc19e89f104e0190589c3d9e1d0428a03007f0416dfcb92d7b181d0428303044280010c41ff0109c1f6d58d888c41fe0101a1e0c1e3c8c0e041fd051dde85c6a1d18541f80103f8a5d2f286b5a141f70201a1e0c1e3c8c0e041f52146e296f093f9d1d141d40909c1f6d58d889841cb0900390103f8f1b3b7dd9a9102b00703f8a5d2f286b5a141ba1103c8e7f1b441a9042eb2c6b98041a5021841a3011841a2016041a10b0589c3d9e1d0419602604194016041930103e041920b0589cba7e4800ef9010589cba7e4824186014c8fcac2808a1089020192d1d5d8c103cd0101a2e0d0efba8903fb030ffd93bda5a303f0021dde85c6a1d1b540fd020010011de38bc19e89f9490102d6c5918ebdf3b140f90203f8f1b3b7dd9a9101a90303c8e7f1b440f40202d6c4e2dbf7c081410401a1e0f0968ef1c040ee041dde85c6a1d18540ea0209c1fa9df4f98440e802149c8ba8acd89d06011de38bc19e89f9440103f8f1b3b7dd9a95430203f8f1b3b7dd9a91039f0146ebd3d5cf9ac0d5039e0c16dfcb92d7b0dff040d51101a1e0f0968ef98040c40203c8e7f18440c2012eb2c6b5a040c10203f8f1b3b7dd9a951e0102d6c4e2dbf7c08140be0246ebd3d5cf9ac0d5660c0af3c4dac5a115be0101a2e0d0c3948b16ab020ffd9082a9a113e2010589c3e99fcc40ac011dde85c6a1d08d40ab0246ebd8df92f8ce9101060ff9cad59b8340a30101eef0c18de88b149e02002c8e012eb2c7e48032b7010037830f01a1e0f0968ef980408f02149c8ba8acd8d5408d022688d490408b0103c8e7f0d4408a022688d49c22c60103c8e7f0d440870703c8e7f0bc40800103c8e7f0d43fff012eb2c6b3b03ffe024c8fcac280903ffc0109c1f6d58d88d43ffb0e03f8a5a4e5c8dbf13fed10149c8ba8acd8d53fdd1f01a1e0f0968ef1c03fbe0309c1f6d58d888036ee0109c1f6d58d88bc3fba0101a1e0c1e3c8c3b03fb9022688d4903fb70103c8e7f1843fb602149c8ba8acd8d53fb40203f8f1b3b7dd9ff13fb20146ebd3d5cf9aee913fb104007a050075041c320302d790f1d494dbbf0dfa1e03f8a5a4bfc083b13f830446e291e6d0a082e13eff032eb2c6b9803efc1d02d6c4e2dbf7c3b13edf0914a194ec9181c12e8601149c8ba8acd8d53ed50102d6c4e2dbf7c3b13ed4021de38bc19e89f30804000e051de38bc19e89f3090501c03ec40107c03ec30803f8f1b3b7dd9a91770146ebd3d5cf9abfad030114750346ebd3d5cf9abfad720100710b03f8f1b3
            else
              if index < 11 then
                0x9046e50203f8a5d2f286b98146e307149c8ef194c8a546dc0102d6c5918ebdf98146db040589cba7e48213be022eb2c780d003f4010589c3dea2d411030589cba7e48246d1014c8fcac2808a13bd020003ed010003ec0101a1e0c289d1e69013b10203c8e7fbd003e90409c1f6d58d88d446c60509c1f6d58d88d446c10101a1e0c289d1e6b413ac022688d5fc03dd0103c8e7fbd003dc032eb2c780f001072eb2c780d001b4010001b3020589c3dea29801060003c9010012080003c00300019e094cbdfd89e5fc03b40109c78098f6b39607020003b10609c78098f1bd9003ab1100039a052eb2c6b98045f602000393011845f3016045f20101a2acd0dc92d2e83fbb050e06110002fa012445da01019045d90109c1f6d58d88a445d8012402980601900292050002eb172eb2c6b4f045b5010589c3d9bff045b4010589c3d9d6b045b3050002cd080589cba7e48645a6014cbdfd8ab2f61bf0020073010002c101149c8ba8acd8bd45a1010c070502d6c4e2dbf7c2a1459b0b0002af0102d6c4e2dbf7c2a1458f0430070d01a2b29dfbb09544fe034cbea392b8a807b90201a2e0d0efbc8709900303bafc8644f6022ca68e02930103bafc8644f31e03bafcb401f4012688d49444d4024c8fcac280a044d20403c8e7f0d444ce012eb2c6b98044cd0202d6c5918ebdf98144cb02149c8ba8acd8d544c90702d6c4e2dbf7c3b144c2020001df01308c8dd084ab99930ec00d3082d0e780a2b1d144b2034fc00b910646e296f093f9a8b144a90403c8e7f1b444a5024c8fcac2808811cd021806df080589c3deab804498041dde85c6a1d0bd4495046044910104fa8429d102382b040001a90a01eec28ec6849144800509c1f6d58d88a811cc0d03f8a5d2f286b38143ee0609c1f6d58d88a443e80101a1e0c1e3c8c1e411c70200018401000183091843db016043da073043d3023043d10b03f8a5d2f286b2a143c60146e296f093f99d9143c5080baaa5c5f920010aefffadb78743bc0901a2b2c48484a143b3034cbdfd89e68005ee0101a2e0d0efba8f14890109c78098f1beb805ec0d01a2b2c48484a143a103649eacf0c10694020ffd9082a9a1150a002f090ff9cad59b8743890101eec28ec6849543880201eef09b85948103011de38bc19e89c108011dde85c6a1d18543840246ebd8df92f3f3f14382020589c3d9cb90438002361402361302019416a1012dd439d90246ebd3d5cf9ab481020103f8f1b3b7dd9995169d0246ebd3d5cf9ae1d539d40303f8f1b3b7dd9881030146ebd3d5cf9ab481060809b016990246ebd3d5cf9abdb11697064c8fcac2808442e0011de38bc19e89f302fa0546e296f093f9d1d142da04149c8ba8acd8a542d6090aeffbf2bb8342cd02149c8ba8acd8a542cb0203f8f1b3b7dd9a9502a80102d790f1d4
              else
                0xd0c3948d0df5010589c3e4a9f621020ffd9082a9a101b0014c8ef89d9a900307308c8dccbbc3d7c107ed162eb2c6b9804b950463f8d0be814b910203bafcf80dce1109c1fa9df4f8bc4afe0709c1f6d58d89cc019b110589cba7e48624014c8fcac280ac23020589cee2e0824ae3014c8ff0cad4a04ae20416dfcb92d7b181d04ade09149c8ef194c9854ad50102d6c5918ebdf9814ad40301eec28ec684954ad10b09c1fa9df4f8a44ac60109c1fa9df4f9844ac50101a1e0f0968ef9804ac403003f05003a060aeffbf2bb874ab60101a2b29dfbb0954ab50200310102d6c5918ebdf9814ab202308c8dccbbc39ec91ed20a2eb2c6b2a04aa60b01eec28ec684a14a9b174c8fcac280a40e034c8ef89de8a00cbf0c0449f5010c49f4070006af060006a9013049e6050006a30103f8a5d2f286b1c149e00146e296f093f9d1d149df0403bafc8649db0209c1eefefac5f6020b0aefffadb78749ce024c8ff0cad48849cc120035060001c10903bafc8649ab020589cee2e08249a9020589cee2e08249a70209c78098f1b1f620024c8ff0cad48849a3020aefffadb78349a10209c1fa9df4f8a4499f0101a1e0f0968ef980499e0301a2b2c4848489499b0416dfcb92d7b181d04997022eb2c6b3b049950703c8e7f0d4498e0a2eb2c6b3b04984022eb2c6b9804982022eb2c6b3b049800e0589c3d9b4d048f2010589c3d9bff048f10500350100068a05000685060589cba7e48648e0014c8fcac2809448df020047010005fb011dde85c6a1d0bd48db0503f8a5d2f286b2a148d6050005f0070589c3d9d6b048ca050005e4060005de070589cba7e48648b8020005d5080589cba7e48648ae014cbdfd89e68621cc0a4c8fcac280a048a30109c1f6d58d898448a2020005bf050005ba0601eec28ec684954895020005b201149c8ef194c8bd4892010c070502d6c5918ebdf2a1488c090005a20102d6c5918ebdf2a148820430060c000ab0012ca68e04bf010ff9cad59b8747f0052407060005840309c1fa9df4f98447e20101a1e0f0968ef98047e1074c8ff0cad48447da0109c1fa9df4f8a447d90109c1fa9df4f98447d80101a1e0f0968ef98047d70303bafcb404f3012688d686078d0203bafc8647d1012688d49447d0020ffd9082a9a505c60d03c8e7fbd004e0012eb2c788c009fe030ff9cad59b8747bd0101eef0c18de8970fe5021dde85c6a1d18547ba0103f8a5d2f286b98147b9022eb2c7e5f004d6010589c3e4b58409f40d01a2acd0dbe6b1d009e70701a1e0f0968ef98047a20209c78098f1bea009de06149c8ef194c9c103dc022eb2c6b5a047980309c78098f1bde409d30109c78098f1bea004b30101a2acd0dbe6b1d009d10c03f8a5d2f286b98147870146e296f093f9d1d147860f0003b9011dde85c6a1d18546f61101
          else
            if index < 14 then
              if index < 13 then
                0xa0040589c3d9b4d04edd0c0ff9c79a9f834ed10101eef09b85948b27a302044ece012eb2c7e4844ecd01044ecc010c4ecb012eb2c7e48003010ba401a5010c01e9020589c3e4a9c003014c8ef89d988e01a1013602b60309c1eefefac480010409c783e1d9a2a010fc0109c1fa9df4f8e010fb0109c1fa9df4f88c4ebb0101a1e0f0968ef5a04eba02084eb801184eb7090008010c01f2022eb2c7e48005010589c3e4a9c00186011dde81fdb9e1854ea90204019d021de38bc19e95c110e4053602920209c78098f1b1f010dd0309c1fa9df9f9a0038b0101a2acff8eace09010d9183601f40402d6c5918ebec89110bd033082d0e780a2b1d14dfb02604df901604df80203e04df60e007c013601d9030ba010a30109c1f6d58d93d010a20301a2acff8eac91b0109f04004ddc0c002606184dca01004dc90903f8a5a4bfc084f14dc00146e291e6d0a08c914dbf01685207604db701604db60103e04db50103f8a5d2f286b7914db40503f8a5d2f286b7914daf0146e296f093f9b9a14dae0100410100400136019d031dde81fdb9e08d4da8011dde81fdb9e0bd4da7011dde81fdb9e1854da60103f8a5a4bfc085a14da5020589c3e4a9c0190103f8a5d2f286b9814da20603f8a5d2f286b9814d9c0301a1e0c1e3c8c3b04d9907004d920146e291e6d0a093d1418c084c8ef89d9880030509c1eefefac480010309c1eefefac480010609c1eefefac4b40a013409034c8ef89d9880040109c1eefefac480060b604ceb014c8ef89d98e04cea01604ce90103e04ce8014c8ef89d9880080401a2acff8eac8dd00fa20101a1e0f0968fc4b00fa10101a1e0f0968ef0e04ce10116dfcb92d7b0eb904ce00209c1eefefac480010416e98d81d6aba5e00f990116dfcb92d7b0e1e00f980116dfcb92d7b0c3e04cd80201a2acd0dbe6a8d00f950101a2acd0dbe6a8d00f940216e987f892d6e5a00f92053082d0e780a7a9c10f8d0309c1eefefac4800c114c8ef89d98800b0109c1eefefac4801f0d46e291e6d0a09b914cac0446e291e6d0a09b914ca80846ebd3d5cf9adf9131d70146e291e6d0a09b914c9f0609c1eefefac480010509c1eefefac480010309c1eefefac480010703bafcf84e020baaa5c5f90ec70101eef09b8594a50ec6030ff9c79a9fb1720101eef09b8594a50ec20303bafc824c80020192d1d5d8c10ebd012eb2c7e4a41201006a011dde85c6a1d1b54bfb030aeffbf2bb896608058d948feea80eaf020ff9cad59b874bee02649eacf0c301aa02000f074c8fcac280804be30101a2b2c48484814be20601a2e0d0c394a501a4032eb3a8e8804bd901058d948ff9f222970201a2b2c48484814bd60402d6c5918ebdf0b14bd21203c8e7f1b44bc00201a2e0d0c394a501a1030192d1d5d8c101a1032eb2c6b9804bb80201a2e0
              else
                0x70192abcd808151e4020589cba7e4800c0209c1fa9df4f9b451e0022eb2c7e48002092688d4a051d50203c8e88aa04001000e0609c1f6d58d8880020a149c8ba8acd8c3019b0201a2b29dfbb0a905b402300d94010589cba7e4b00d93010589cba7e480020103c8e7f1b451bb071dde81fdb9e0bd51b4010e018c0116dfc68993d7a08001061dde81fdb9e0bd51ac01040184010e0183140ff9c79a9f815196010ff9c79a9f8751950101eec1e8bdb095519402042401000c010c68022eb2c7e48005012eb2c7e48008010589c3e4a9c019010ba40a010c62021dde81fdb9e185518802043006003a0a0e1001002e01364c034c8ef89d988001044c8ef89d98800708363d020589c3e4a9c00d0107d43dd40101a1e0c1e3c8c7d43dd30c4c8ef89d999050d501019050d4012dd43dc70101a2acd0dbe5d99050d20101a1e0c1e3c8c19050d10116dfc68993d7cdd43dc40609c1eefefac480020501a2acd0dbe5d880110101a1e0c1e3c8c08010044c8ef89d9880020116e98d81d6abc7c012fe0216dfcb92d7b0c08005ad024c8ef89d98800d102eb2c6b080059b0109c6f8c2d4a7c012e9010589c3d9e3c012e8052ed9b1c0c050a4012eb3a8e88050a3010589cba7e4801880012688d8c004012ed9dde6c012df010192abcd808d0cff010589cee2e082509e02058d97caeaa012db010589cee2e08012da010589cee2e08216bb014c8ff0cad48a19ab020020fb0103bafc865096012688d49618db02058d948feed401c4010589cba7e4b401c3014c8fcac2808c04840203c8e88aa001c0010012cd010ff9c79a9fb112cc0103bafcb004fc0103cca386a408ac012ed8d0b8a608b402001a0400160809c1fa9df4f9b44ffc02304ffa07304ff30346e291e6d09ff1f14ff008149c8ef194c9b54fe8020ffd9082a9a1060102d6c5918ebec89112a4060589c3e4a9cc4fdf011dde81fdb9e08d4fde010403d00446ebd3d5cf9ab48101082eb2c7e4844fd1010589c3e4a9cc4fd001149c8ef194c9854fcf0209c1fa9df4f9844fcd021de38bc19e89dd070101eec1e8bdb0854fca04149c8ef194c88d4fc60102d6c5918ebdf5a14fc5021dde81fdb9e08d4fc30103f8f1b3b7dd98ed040103f8f1b3b7dd98ed050146ebd3d5cf9ab89105060c03ad0103f8f1b3b7dd98ed030146ebd3d5cf9ab891030b09c1fa9df4f9844fad0201a2acff8eac91b011ea0303c8e7fba004980103c8e7fcb011e6012eb2c7889011e5064cbea392ba9411df02044f9e010c4f9d031dde81fdb9e08d4f9a0a304f9004001f01304f8b0346e291e6d09ff1f14f88040028fe0102d6c4e3828097b113a00a184ef9014c8fcac280944ef80109c1f6d58d88c84ef701244ef60101904ef509244eec0101904eeb0103f8a5d2f286b6e14eea08004ee2014cbdaae3c9f011
            else
              if index < 15 then
                0x4ee012eb2c7e480020901a2e0d0c3948112a80101a2b29dfbb08104e3011dde81fdb9e0a555870201a2e0d0c3948102e10101eef09b85948112a3011dde81fdb9e0a555830214a194ec9181e518cf0303c8e88aa040010017bc010ffd9082a9d102be100aeffbf2bb8104c70101eef09b85948b04fd0b09c1fa9df4f8c854e006149c8babe7d59104b501149c8babe7d593630102d6c4e3828099f162113054c7070ff9c79a9f8354c00101eef09b85948b2bcb022eb2c7e480090126b4fa8c0497012ed8d0b9fc16fa0103c8e7f0d454ba0226b4fa8c04930103c8e7f0d454b7021dde81fdb9e0d554b50203cca2ecb0048e01058d8ccc99f016f10103c8e7f0b016f0012ed8cf87d41e880201a2b29dfbb1fd11cd0103c8e7fce016ec0d01a2b29dfbb1fd029f01149c8babe7d4d5089302149c8ba8ace3f519ce020589c3e4a9c010011dde81fdb9ebd111b90101a1e0f0968ef38054990103f8a5a4bfc08381549803149c8ba8acd8b103f00103f8a5a4bfc0d2b5058d0201a1e0f0968ef38054920103f8a5a4bfc083815491041dde81fdb9e0d5548d0103f8a5a4bfc0d2b52dfc024c8ef89d98b0548a013054890101f05488044c8ef89d9880050109c1eefefac480070330070509c1eefefac480020803bafcf801b501000a98010ba6eac9b10886010589cba7e48016af01058d8ccc99f016ae0804f68008d70126b4fec20ab90203c8f2f9c008d4010aefffb2ad8503be0109c1f6d58d888016a10d0aefffb2ad8503b00101eec28ec6849553d402040b0202d6c5918ebdf2d153d001000801360a02149c8ef194c8bd53cc0f01a1e0f0968ef4c053bd0a4c8ff0cad48453b30109c1fa9df4f98453b214649eacf0cf15dd010aeffbf2bb855d0103bff28802f70126b4faa0078f0303cca386a815d7010ff9c79aaaa10887012688d4a05396032ed8fdaee603f10203bafc865391012ed8d188e62cb30209c1f6d58d888015cd120aeffbf7b18502d70109c1f6d58d888015ba122eb3a8e88015a8010589cba7e48015a7010589cee2e08252e7014c8ff0cad48a1ae90201a1e0f0968fc2902bc902149c8ba8acd8c952e20102d6c4e2dbf7c3b152e10609c1fa9df4f8d452db0209c1fa9df583f42bcf02019052d703149c8ba8acd8d552d40c01a1e0c1e3c8c7c01587090192abcd80830be60203bafcf85a01000f011dde85c6a1d0bd52bb0f09c1f6d58d8880050603c8e7f18452a6012eb2c6b98052a50403bff28606950203bafc86529f0263f8a498830691020589cba7e480020103c8e7f1b4529a02149c8ef194c8bd52980a00180109c1f6d58d88800203149c8ba8acd8bd528a0416dfc68993d7a0800108342bf9010589cba7e4b42bf8081dde85c6a1d0bd51f5010401ce010c01cd011801cc0116dfc68993d7a08001066001c5
              else
                if index < 16 then
                  0xeefefac48002056058b00209c1eefefac48001054cbdaae3c9f42e014c8ef89d98802d0109c1eefefac48008012eb2c6b1f42b01002a0203e058a3050589c3d9abac2301002203000c8f0101a2acd0dbe5d88001810101a1e0c1e3c8c080018002000c8b012eb2c6b1f00c8a0101a2acd181eeac807c0101a1e0c289d194807b020589c3d9aba00c86014c8ef89d988006012688d4800c84012ed8cf85f00c83050589c3d9ac98010401a1e0c1e3c8c0800cf50101a2acd181eeac801ac30101a2acd0dbe5d9f01ac20116e987f892d2a7c01ac10101a1e0c289d194801ac00101a1e0c1e3c8c1f01abf0116dfc68993d7e3c01abe0101a1e0c1e3c8c08057fe0116dfc68cdcbf99b057fd0116dfc68993d7b4d057fc052ca6a05f010581a00198020baaa5c5f90ce40101a2b29dfbb0a50be80226b4fa8007cc0103cca2eca421a303000cdd0101eec28ef2aaa50be10c01a2e0d0c394a504a00303c8e7f1b457dd0d63f8a4e6e30bc50203bafc8657ce052eb2c782a230bb034c8fcac280980bbb0b149c8ba8acd8a557bb0203cca2ec800794012eb2c6b1c057b806149c8ba8acd8a557b20102d6c4e2dbf7c1c157b106058d8cc1d3c00ba0070192d1d5d8c30fb003000c910104f6840ddf020ba6efbf8103b90207ddf7cfc10eaf02799499810c8a0103c8f2f9c004db0203bafcf839010ba6eac9b50c86010006f00103bafc800c8401149c8ef4cfc59106ee0d01a2e0d0c3e4f503ae030006de07649eadbfaf01e6024c8ff0f6fa9804bc0202d791a0ace4b49101e2050006ce010006cd04149c8ba8acd8a556ee0102d6c4e2dbf7c1c156ed02019056eb0c0192d1d5dabf0e98022688d8c006b8010006b7010006b6010001d00126b4fa8c290203c8e88aa01a010019950103cca2ecb006b0012ed8cf8690470301eef09b85948b01da020aeffbf2bb8106aa0101eef09b85948b06d00601a2b29ea7d6a502d3020001f4010001f9032ed8cf869035030ff9c79a9f8356bf0101eef09b85948b2d9f022eb2c7e4800288010002870103cca2ecb00695010c56b9010589c3e4a9c002090589c3e4a9c00f011de38bc1a38b9113cd010c56ad0b1dde81fdb9e0d556a20103f8a5a4bfc083b156a1024c8ef89d98b0569f0130569e0101f0569d044c8ef89d9880050109c1eefefac480070e03bafcf874010005e40303f8a5d2f286b981568602058d8ccca6a018c3030ff9cada9189028c020ff9c79aaad10aa4010c55fe0501eec1e8bdb29518b80363f8a4988155f6010af3c4dac5a32cc1020ff9c79aaad10ab6010589cee2e0800ae2010055f1090055e80c01a2b29dfbb29502f0022ed8d0ba941899060055d401149c8ef194c8c955d310149c8babe7d591059e0e1809a9080055ad1501eec1e8bdb2951097032688d8c004f0010004ef0100
                else
                  0x130050f16c05aec05040f03005ae401005ae30103f8f1b3b7dde8d11da11201a2b29ea7d6a50ec5090bb853dd07005ac00103f8f1b3b7dde8d11cfe0803f8f1b3b7dde8d11cf6070ffd9082a9d516a50101eef09b85969516ef032688d8c00b010192abcd80810ea0014c8fcaeea68e24c10103c8e7f0b660030aeffbf7b1890e9b020ff9c79a9f8312020ff9c79a9f835aa2020589cba7e48009fb01058d948feea01cde010589cba7e4801cdd010589cba7e48024ed014c8fcac2808a25ba022688d8c01cd9010192abf9f4e10381010ff9cada91890e8d020aeffbf2bb810e8b010ff9c79a9f815a95010ffd9082a9a31ff30101eef09b859489208003649eacf0c108aa0163f8a4e6e10e8401649eacf0c11fc3010af3c4dac5a320a30203c8e88aa03d01001cc9010ff9c79a9f810dfe0103bafcb4159f010aeffbf7b18102ef05058d948feed41cc1014cbdfd89e6941cc00903f8a5a4bfc080b159f80601a2b29ea7d6a50de7022eb2c7e48459f0010589c3e4a9cc59ef0101eec1e8bdb08559ee011dde81fdb9e08d59ed011de38bc19e89dd03011dde85c6a1d19701f10103f8a5d2f286b5e501f00a03f8a5a4bfc0808159e0012eb2c6b38059df0746e291e6d09ff08159d8012eb2c6b1f401dd020589c3d9aca401db040ffd9082a9a133fe010ff9c79a9f8359d00101eef09b85948b34eb022eb2c7e480120101eec1e8bdb08d0dc105149c8babe7d5c10dbc022eb2c786d059c50101a1e0c289d1eaf433ce0446e296f097b4bca5170301eec1e8bdb09159bd011dde81fdb9e0d559bc0203c8e7f0b00daf0109c78098f1b1f01bf80109c1f6d58d88b01bf70109c1f6d8c88480479d0101a1e0c1e3c8c3b059b60201a2e0d0c395fd16d30101eec28ef2aa81029b011dde85c9dccdc10da70203f8a5d3988fd2e102980503f8f1b3dde6c2f523d00501a2e0d0c395fd07bf0101a2b29ea7d68d0d9a0101a2b29dfbb08159a40101a2b29dfbb09159a301149c8ba8acd8d559a2022eb2c7e48020010589c3e4a9c04b0101eec1e8e9d68d0d930101eec1e8bdb091599d011de38bc19e95b933eb0201eef09b85968d3ca2012eb2c6b38059990346ebd3d5cf9fbf8134850700740160598e0103e0598d0103f8f1b3b7dde9bd33f305103301006b0103e059850109c1eefefac8903ffd0146ebd3d5cf9fb9b133ed041de38bc19e9591169e011dde81fdb9e0b10cf3010ba01bbc01149c8babe7d48101e41102d6c4e382809db10ce0022eb2c6b3b058e9010589c3d9b2e058e8101de38bc19e94e152cd011dde81fdb9e0bd58d7011dde81fdb9e0d558d60103f8a5a4bfc083b158d5020589c3e4a9c011011858d2016058d10103c8e7f0b21f04001b032eb2c6b1f418030589c3d9b0f058c60503c8e7f0b210010589c3e4a9c0080b09c1
      else
        if index < 26 then
          if index < 21 then
            if index < 19 then
              if index < 18 then
                0xb0001e01d149c8ba18aba85029701149c8ba18abb9d680202d6c4e28cab9c8102941501f001ff0302d6c4e28cab9c8104013082cbd684f09c8104013082cbd684f09c81040102d6c4e28cab9df101f90c040a053082cbd684f09c81012f0406b70701a2b29d9dee9b01b20101a2b29d9dee8106af01149c8ba18aba8106ae041c170a0001a20a04063e6805d807048405d101000d0a241c0402d6c4e28cab9c8902d511048804b7160202a3010403c30741b405930302d6c4e28cab9c9703ce02019c02f40601a6f003a7140c0480043802b00703c8e7f08405060589c3d9a0b4030802029a010202ea010403df023604d64700048f080e01ec010e02e31c0e01e9010002f0013603e813247b053602eb230003ad02186b0a30471d3602bc220001bf090401e018149c8ba18aba8326050001c312019201f8063082cbd684f09d9301f6050412020001a4013601f40e040195071a018e070401871d1a6a0c3601c42e03c001a9020001a70b36081000076004023126b6aea004b601268a888004b50103c8f2f9c0069e022cf5800e014ee00d0104f6807c022ca6a00e010baaa5c5f916800207ddfcc5c104a80207ddf7cff516a20203c8f7fae02d0203c8f384e00784020baaa5c5f915ed0204f68001e90203bafcf825010192abcdceed04fb0104f680100303bafcb80c050aefffb2ad890fff020ff9cad59bb901db020ff9c79aaad916aa020ff9c79a9fb104ec080589c7a4a6f85bfb060aeffbf7b1850feb0101a2b29ea7d6a50fea0201eec28ec6869501c60201eec1e8be80f516c003058d97cfe0d40e010589cee7d6b40d014c8ff0f6fa8c1b0203c8e88aa00a01001ea8010ff9c79a9f810fdd0409c1faa1aff4b61d020ff9c79a9f835be20101eef09b85948b35bc022eb2c7e4845bdf01045bde010c5bdd010589c3e4a9c0020103f8a5a4bfecf89120fb0b0589c3e4a9c00c011dde81fdbee1d118ee011dde81fdb9e0b10fc30101a1e0f0968ef3805bcd0103f8a5a4bfc083815bcc061dde81fdb9e0d55bc60103f8a5a4bfc083b15bc5024c8ef89d98b05bc301305bc20101f05bc1044c8ef89d9880060109c1eefefac480080430060203e05bb60309c1eefefac480010703ccae81d804890103c8f384e00488012eb3a9b6e207b50203bafcf87b010ba6efbf810f9c010192abf9a6815ba602000f9901058d948feed01de2014c8fcac28088258c02000f95014cbdfd89e4801dde014c8fcaeea6801ddd0109c1f6d58d88a425a6030c1dd9010192abf9a6810f8e0103c8e7f0e016a8011de38bc19e95c116a70100490246ebd8df92f8ca8101040589c3d9c1e8169f0146ebd3d5cf9fcbe9169e013840060ffd93bda5a33498020ff9c79aaaa10f8c010ffd9082a9d103ed01149c8babe7d5910ef9064cbdfd89e6941dbd02005afc
              else
                0x2e903000a932801a2b29d9dee8f02bd0204fd9009e91c1809cd0100029e180009b40141a0179310006015004b01004a2104ff8008ec092cdcb008e3100bbc08d30750ac08cc0104ff8008cb150001870f019008a708149c8ba18abab539010236016e27013082cbd684f0a7d70302149c8ba18abac12602083101049822042408931b2407f801019007f70a149c8ba18abba50701149c8ba18abba50a0104a815cb01149c8ba18abba50b010488390b149c8ba18abba505073082cbd684f0c0b1012c07ddf7b79107ab0163f8a2f19107a90404060205d01584036015811001a2b29d9dee810e01000d0f0001cf010001ce0f08f414d107004f011814c93101a01c34361627182a0f0ce013ae05029413a9010002b30107c00adf6b0412bc010410026012b9010e08010012013618020c12b40536140b6012a4220001da260bd011dc57019003a40704040a0010f43106d410c33a181089010002a61b000fed5b02940f920b07c00f870d2d800efa4f32a00eab0807c00ea30607c00e9d09281504019c130301900e8d0107c00e8c01041d0202150104210601900e820105d00e810604150a040c12149c8ee9f2aa8903c60a02d6c4e28cab9ca5048b0102d6c590bef1cca503bb080024062ca6840a010c19020e0805040c04000c1a040c2102d6c4e28cab9ca501bf0c01a2b29d9dee8304e00a149c8ba18aba870ce802149c8ba18aba8907e80102d6c4e28cab9ca10ce50301a2b29d9dee8301ad0201a2b29d9dee8307e2060004c81e0001d301000cbb040408160001b8080002800a003a4d0aeffbe880a101c50f01a2b29d9dee8303a11c01a2b29d9dee83038501149c8ba18aba89038401149c8ba18aba870b950102d6c4e28cab9ca10b940300281e0406260406a601149c8ba18aba8902ba0102d6c4e28cab9ca502b90102d6c4e28cab9ca10aca06042a0100080c0e1d0d03bafc840913149c8ba18aba870a97043082cbd684f09dc1059503000b063082cbd684f09dc104820802d6c4e28cab9ca505840102d6c4e28cab9ca10a81013082cbd684f09db50a80100aeffbe880a104f20101a2b29d9dee8109ef0201a2b29d9dee8104ef0101a2b29d9dee81079301149c8ba18aba8309eb033082cbd684f09dc104cf0c0012060c0a0e149c8ba18aba8303043082cbd684f09c8d010502d6c4e28cab9ca102013082cbd684f09cf9030701a2b29d9dee8101b10101a2b29d9dee8101e201149c8ba18aba8902813d01f00e0501f009020808f12701f0032b02d6c4e28caba5c903a1013082cbd684f09dbb03a71318038d01038001fe061a018603149c8ba18aba81060102d6c4e28cab9c810904040a020008053082cbd684f09c8101053082cbd684f09c8101053c61023082cbd684f09c8101040f885a060aeffbe880a1530600251c0062
            else
              if index < 20 then
                0xbec0014609c1f6d58db2b001f50189000193350ba05d090ba216060ba23a2109c1f6d58db0c01f2504060e03bb96a028af0107cef9c508970107cef9c50fbd0136160236140936080f00049d0100049c0e36081063f8a2efa10f83023082cbd684f4b8810805000efc070aeffbe880a10ef50401a2b29d9dee810ef1010027df100003db010003da113606023605130066160003bc08000e9b01000e9a0300050400038e1738a026eb15300c0521e006ba0530040d00019e0163f8a2efa10dcf0a01f008020ba2030b0aeffbe880a10db804040b02001005360f2d001306000d0601b001ed0808c401e504149c8ba18aba810ce806002f09040d02001205000d0136161102d6c4e28cab9c810cc0093082cbd684f09c810cb7062002ee0101a2b29d9dee810cb00c149c8ba18aba810ca41063f8a2efa10c940100230701f00a020ba2030d000bfd270aeffbe880a10bd608302c0200150107d2321d7ca21f020ba61e100389e003f404000b9814538a8cf10ba70718762501a2b29d9ebe8503af01149c8ba18fb6a503ae1d38a023a909000ab11d000a940f000fa70d00100900550d00480e0002ab1e00028d0c0294028112029001ee070cd461060bc453060424020e0e010044013601880236018a0b3601890236019d160bd6120601fe0a0101fc0d010bd6100209b021c10338a021be01850007ca090007c105029002050007b702029003080c98012d0030070e140300062136081904f68004830138a006ba052d801fa51405d006a10a0bd20b0703e0069014000f1001a2b29d9defc105ec0f149c8ba18ac3b105dd101803940106d401d2013606120024080001b70d3401aa01029401a9200aeffbe880c502ca1600720e0aeffbe880c504df01001e010c4b05042d020041042d8004d202364602019004ce0105d004cd0b0e221807c004aa0603c20e1b2d800489120002a40101f6090601f607080bc0010601f00a040ba2031200260101f009020ba20331005d062d801c820200550a0aeffbe880c503860830230802bb8002f60305d002f30121e002f20a7ca226020ba6252f1e16a70503c8e7f08005080190200f0589c3d9a0860b1001a41af90f0e01890101a41ae90106a41ae8010c01f80108881ae60b2d801add0102cfd01ada0104ba01951f001558362a03364302364502019019dd0c149c8ba18ac0a50ff11e00140b02d6c4e28cabd9c10fbd2402900608029002070c98010c01a2b29d9deea519020aeffbe880a1390101a2b29d9deea503d80463f8a2f1970b810136090201a2b29d9dee8f02b00105d003d00702d6c4e28caba08502a709538a8cf1200107ddf7b79103bf0d0003b21063f8a2efa303a213149c8ba18fb3b10abc01000abb063082cbd688acf9810ab51307ddf7b79102f50263f8a2efa302f30a0aeffbe880a9
              else
                0x203c8f2f9c001e30103c8f2f9c005b9012eb3a8e8a41090042caac005b40103c8f2f9c005b3012eb3a8e8a4108a04268a888005ed01360c020003ce010589cba7e48005aa010589cba7e4800bd7014c8fcac289b01080030003c8010589cba7e48005a4010589cba7e4800bd8014c8fcac289b00ffa0503bb96a0028d0203c8f2f9c6039b020002a4010e3f030058060e3d03001a01684e070012016846080190039d0a0001990e188026150bd6030401a1e0c1e3c8c08004ca0e3801c610000f0b38a002c309003f0701f6070a2ca6b0090101f0270430130500160201f2040501f210020c98140230070653ae0c164001a9014c8fcac281f00ead0109c1f6d58d93a00eac04001d0402b0019901000f010ba02b020dce01970100140203be93ae28020010014ee6260509c1f6d58db0c0150b0dce0182094ee614025ca8790101a1e0c1e3c9ddc00dfe1c0bd6051730100101f2110101f22d010ba63806301c0a001203000f010ba624020c981602300a3809c1f6d58dc0a00cf80201fc091602900102029001072eb3a8e8800cd7010589cba7e4800cd6010589cba7e4b00cd5044eec030104f6b6030418140703e00cc50116c00cc40121e00cc30601a1e0c1e3c98ee00cbd0116dfc68993e0c1e002e20803bb96a00cb40a2d800caa0c03d8c00c9e090c980103029002030c9801084ee6041f4ee6061109c1f6d58da9e00bd7092eb3a8e8a40bce0403c8f2f9c80bca022dbac002de0403c4a6b002db0d0589cba7e4800bb7010589cba7e4b00bb6014c8fcac289b00bb504000d164c8fcac280800b9b014c8fcac287c00b9a0109c1f6d58dcbc00b99040802a9012eb3a8e8800b94360589cba7e4800ade010589cba7e4b00add014c8fcac289b00adc0501a1e0c1e3caa18004f50116dfc68993e5a88008870a00330709c1f6d58dc9d004e30609c1f6d58dc9d004dd0101a1e0c1e3cc8bb007f90500068f083806860902900204029002060c98013e0009df290589cba7e4b003d5014c8fcac2829409b50209c1f6d58dadc003d20101a1e0c1e3cacc9007893801a1e0c1e3cc8bb00793033607022dda8001e223000c1b0071240013142dda86063501a1e0c1e3cc8bb006890c09c1f6d58dbe8006930300252401a1e0c1e3cc8bb005f6050007921e00735a4c8fcac28294069a053c09064c8fcac286d404df0224068d26019005e70109c1f6d58dc5c005e60101a1e0c1e3cc8bb004f60501f01b024ee64402001b0438160e03bb83840106361d0901fc01032ca6fa1d0234040103bb80f81a0203bb82f4180401fc011e00018b0100018a04000186070002bb07360d310004cc0f2ca68001ab2a360802019004913e04041d0001d301040e020e050100110136180436154501a1e0c1e3c995e4020116dfc68993dcbec0020416dfc68993dc
          else
            if index < 23 then
              if index < 22 then
                0xf406d9064c8ef7e8baa006d30209c1eefaf6fcf406d10209c1f6d58d8880060101a1e0c1e3c8c080080401f0070501a1e0c1e3c8c080020309c1eefaf286f44a0209c1eefaf286f406c00309c1f6d58d93a40d010ba40c014eec420209c1f6d58d88801d050406b4090406ab020406a9070406a2044eec250104f6b6240201f01b010ba01b0301a1e0c1e3c8c080040101a1e0c1e3c8c0800c0116dfc68993d7a0800e090ba0080601a1e0c1e3c8c080030a16dfc68993d7a08001060589cba7e4804e124c8ef7e9898005e41050fc01b1074c8ef7e9898005cd0109c1eefaf6fcf405cc0304f7b405c90804f6d405c10550f4431209c1eefaf6fcf405aa030bda0184020589c3debbc605a5024c8fcac2808013075403b104038003ae074c8ef7e9898005910409c1f6d58d8880060109c1f6d58d8880070101a1e0c1e3c8c080090509c1eefaf6fcf40586050582d4090216dfc68993d7a08001034ef404fc0104f7b404fb0601a1e0c1e3c8c08002094c8ef7e9898004ec0209c1f6d58d88802e2c4c8ef7e8ba8c0d0109c1eefaf285f6120901a1e0c1e3c8c080030116dfc68993d7a080080b16dfc68993d7a08002070202b1010402c80104038201001f010c049c024c8fcac2808006014c8fcac2808008014c8fcac280801a0109c1f6d58d888002a10103bafc8402a0010c04950203bafc84029d010c04921304039e200001b3011a0390174f8002f90a0001910301a1e0c289d19480018e0900018501000184016802e1080065010079011a02d7014f8002d60104f6f802d5010003a2093401d0094f8002c20a005a011a02b7140045030042011a029f0168029e110e0192150001f8080001f00a0c59010e6a013869010e019501380194023602ae326801ae0e09c1f6d58d888011120c01dc0201a1e0c1e3cb88c4070102c8c4060114b4d601d80201a1e0c1e3c8c0800b0416dfc68993ebd3fe010614b4d601cc023601ca0416dfc68993d7a080010516dfc68993d7a080010216dfc68993d7a080010401a1e0c1e3c8c080161c16dfc68993d7a080010409c1f6d58d88803a190001822216dfc68993d7a0b40901340801340b0201a1e0c1e3c8c080040116dfc68993d7a080070116dfc68993d7a0b4050104f7ae590716dfc68993dc96fa520104f6fa510404230102330104340100150201a1e0c1e3c8c080060101a1e0c1e3c8c0800a0101a1e0c1e3c8c080110116dfc68993d7a0801a0103c8e7f084110104300200280103c8e7f084110104170100250203c8e7f0840205021c01042e0a04130316dfc68993d7a080010301a1e0c1e3c8c0800b0904f786150304180416dfc68993d7a080030116dfc68993d7a0800d03000a0216dfc68993d7a080080916dfc68993d7a080020d4ee010990204f6f8030162bd9110960104f68638c5
              else
                0x8005c2012dc407f3010589c3dec6e809c70701a2acd181bbc5c001b8062eb2c7878209ba0101a1e0c1e3c8c080030d0002eb060004e10a09c1f6d8c8848002db070002d4012eb2c78780058d012dc407be010589c3dec6e8099206040f030c0dab04040a0404080d2eb2c783ae08f4012eb2c783a2079e010589c3deb0a60d94022eb2c78592079b020002ad0109c1faa1b0a1c407980209c1eefb80e9800796050589c3deb4880791094c8ef7e9d7c004d6062eb2c78592078202000780010bd808d4014f800cf50300028f012eb2c7878004c8012dc406f9010589c3dec6e808cd0200420803c8e7fc9c04bc012eb2c783ae08c2020001ff010001fe012eb2c7878004b7012dc406e8010589c3dec6e808bc0103c8ece6b001d5042689a2f003f2090001ed012eb2c7878004a60107d206d7012dc406d6012eb2c7878208aa010589c3dec6e808a901180cca01000708600cc104180cbd03040b04040cb6010c0cb50104061b0c0d030405184c8fcac28080019b11000bed050ba003bf014f8403ef010ba407c4014f8407c3014ef40be40104f7b40be3240589c3deb0a60bbf1050f4078d0104f7b40bae174c8ef7e8ba9805a0014c8ef7e8baa00b96030414054ef00b8e0104160b0ba4120204110403daf806da0103db800afb011dd2940afa08040b10000ae20501f206bb010ba60adc184c8ef7e9898404cd033ad0050c45f404be01448406920103db800ab31a0032034c8ef7e9d7c001ed120005e2034c8ef7e9d7e405df060589c3debbc80484014c8ef7e9898404830601a2acd0dbb0fcca4c454c8ef7e9d7c001860102bdb803b70113e6d003b6014c8ef7e9d7d8058a0109c1eefafbf38005890504069c01043d050ba404fe010ba6099f014ef606b52c4c8ef7e9d7c0490102bdb802fa0113e6d002f9014c8ef7e9d7d804cd0109c1eefafbf38004cc092eb3a8e8802f0103c8e7fc9802ed012eb2c783a008e30700140c2eb2c6ff9427054c8ef7e8baa402d4052eb2c7859202cf050589c3debbc802ca064c8ef7e9898008bb022eb2c783a202c2010589c3deb0a608b8033001f7022eb3a8e88008040ba608af0203c8e7fccc048b012eb2c7859008ac0203c8e7fc9803b1022eb2c783ae0486012eb2c783a202b0010589c3deb0a608a6020589cba7e48015014c8fcac2808028132eb2c783ae03ee0201f203ec050589c3debbc80292020bd403e50650dc03df0109c1eefaf6fcf40880020ba403dc010589c3deb0a80286014c8ef7e8baa007fc0201f203d8010ba607f9020589cba7e480018f01001006001d06004e21006006004002003e01003d010007bf01043b070c342245ec07940103e68007930504078f010007170ba00a050ba0060b0589c3deb0a66f020589c3deb0a606e5024c8fcac280801104300b0609c1eefaf6fc
            else
              if index < 24 then
                0xc78098eb9ff013d6010013d50109c78098eb9ff4020b03c8e7fbac02aa020589c3de97f801f0010002d2010589c3de97f604ba014c8ef7e791c004b9030589c3de97f604b61e0589c3de97f801cc010002ae014c8ef7e791c00496030002aa0270c0139c030589c3de97f801c2010002a4014c8ef7e791c0048c0309c783e58e8bf01394010013930608138d0118138c0900210e4c8ef7e791c4019e04004801038012f00110f012ef010c12ee1609c1eefae7cc9402e9060589c3de97f602e00565a012cd1565a012b80509c1eefae7cc9402d2170001a80870c012941c0589c3de97f82101000183014c8ef7e791c002a90301a1e0c1e3c8c080030a4c8fcac2808010110589c3de97f602a3020589cba7e480370d02540204520e67900d96060fb00d900267900d8e014ee00d8d0567900d8805069ee00d830809c1f6d58d888002030fb00ca30100119a0116dfc68993d7a080010509c1f6d58d8880110616e987f88ebeeb94010216e987f88ec888b40cb10104f6800cb00709c1eefae7cb960d0216dfc68993d7a080010616dfc68993d7a080051009c1f6d58d8880410201a1e0c1e3c8c0803f060f8010e4010010e31909c1f6d58d88801f0909c1f6d58d88801602007307006c0f4c8fcac2808015014c8fcac280801f0109c1f6d58d88805b1404060236060900290114d01087030025010187801083010190108205001e0201900ffb250187800fd60350800fd20505d00fce0301a1e0c1e3c8c080010501a1e0c1e3c8c0800a0d16dfc68993d7a0800205300d0209c1f6d58d8880040101a1e0c1e3c8c0800501000fb00616dfc68993d7a080010609c1eefaf0ecd80fa3010598900b800301a2acd0dbb0e4900f9f0101a1e0c1e3c992cc0afc0101a1e0c1e3c8c080070116dfc68993d7a0800a014c8ef7e8a4900f9b0152cc0af803300a0209c1f2c3d8dcd80f950103c8ed88900af20309c1eefaf0eae80f9101058cf00aee0116dfc68993d7a08002080c06d3010c06dd013006e001002901300ae10101f00f82022eb3a8e88008012eb3a8e88024012eb3a8e88073010589cba7e4800697014eec710104f6b0069501300ad80101f00ef9054eec08fd0203c8ece6b60d022ca68007900103bafc8207a30b4eec08ed070c06a7013007f402004e084cbdfdb5a9a212032688d69006a60103c8e7fc980aac022688d69006a30103c8e7fc980aa90209c78098ebb8a4130b03bb87a805d8010bd80a9b010ba60ebc014f800ebb0f09c1f6d8c884881d1a0bd809f0014f800e910303c8e7fc9805e5012eb2c783a209eb030008930101fe09e7010ba60e88020003a3012eb2c7878005dc012dc4088d010589c3dec6e809e10a2eb2c7859e09d7010589c3debbc60df802005e062eb2c7859207f9024cbdfdb5a9a27a02000389012eb2c787
              else
                if index < 25 then
                  0x238f0a09bc13fc0c1822f91104080404052e16dfcb92d7b0c980088a060013a70c040a100e03f805038bd013860338321f188012e40101a58012e30e0012d50b1808f9061808f30203dab012c205019003be1b100a952409c1f6d58d88a008ad02004d150011e70d040d0100170f040d1104060b0207dd010407dc0109bc11ac061820af040e09050408153609120004f6080e691300750e0004cd144ee603540004ca2f0405110294080102842003040f06361d1a07c80905029001020290014f0004d90f0055040c6a0a041d97010c1d96010c5e054ee00e870908500b0ba00df308006e01041c1f000dcb1e01f00dad0101f00dac010ba00dab1401901ca01c01f604130c4b230002f308038023050589c3d9a080020b1c1a01002b010402d90404060c09c1eefaf2d4d00efa0d0408260c1af101301af022081ace13164c01164b014c4a160401c706001d010401c0040c1a9801301a971f0e019c0a09bc0ae50536430401a016240819c1011819c005045f0e01f019ad084ee04205000a97010589c3de968004020589c3de968003090589c3de96800a024f902f0904f6800a800104f68009ff090009f6010009f5010009f42503c8f2f9c002cf01000f010589c3de97f004e00f3605172eb2c6ff9225030004b7014c8ef7e791c0610d0004a9010013014c8ef7e791c4250109c1eefae7cc94320303c8e7fbac04a30103c8e7fbac0d191834010033160003f2134c8ef7e791c0020509c1eefae7cbd802082688d5f403d20f00180709c1eefae7d3e008030003b9010003b8064c8ef7e792dc020409c1eefae7d1d8010603bafcb21c1d2688d5f4038b0103c8e7fbac1302000388010021010589c3de97f64b0203c8e7fbac03841609c1eefae7cb96050a0002e40e00120301878016c9190002ba193016970306e2a016940101f016930b03bafcb202920103c8f2f9c0018d0400140e047a080c01f6050c01f1100c01e107000b140032110013081815a40118069902019001aa0a0801a0010f8015960665a015900100158f051801930165a015890301f0070d09c1f6d58d8880020336080209c1eefb85de9414f30109c1eefae7d0b203840316dfc68993d7a08001070589cba7e4803c0f026227083b0709c1f6d58d8880020311a60eb0010589c3dec79a10840709c1f6d58d888013030589c3deacce0dc9010589c3deb2920f880870c01495014c8ef7e8c5a40f8007040f0301a1e0c1e3c8c080040101a1e0c1e3c8c080070116dfc68993d7a080090103c8e7f084060404080716dfc68993d7a080010703c8e7fbac028b01002c012eb2c6ff9003c9022eb3a8e88009012eb3a8e88028010589cba7e48001fb014cbdfd88ff9201fa010589c3de97f603cf0209c78098eb9ff801f7014c8ef7e791c003d503001c054cbdfd88ff920a0c09
                else
                  0xc8e7fcd417c2012eb2c787e01aeb0403c8f2f9c07c0209c1f6d58d89c027010001c20101a1e0c1e3c8c98002b7034c8fcac280a422010001bd0109c1f6d58d89b402c603000aa61809c1f6d58d88d401b00109c1f6d58d898404930101a1e0c1e3c8c98601b90d038c480100470901f0040d0ba209014ee616021803eb081803e3016003e21d18510a4c8fcac2808e040109c1f6d58d88b60d0609c1f6d58d88b6170234018d0a09c1f6d58d88d403a80101a1e0c1e3c8c7c80f0816dfc68993d7b2e001910301a1e0c1e3c8c290170101a1e0c1e3c8c2901a0401f003972e00049c1a0bd4040a3612150008aa040c98011601f012020ba2061901a1e0c1e3c8c4c0160304080216dfc68993d7bc92100f09c1f6d58d88f80181074c8fcac280a07a0109c1f6d58d88f8790130150501f2140607d2160709c1f6d58d88fc660103e88003080ba4020701a1e0c1e3c8c4cc56176017d60316dfc68993d7c5c057090007930b0c28064ee007820f1817aa09006e0301a1e0c1e3c8c4c04701106a1e0016ff0101f0030f0006b8111016dd0a16dfc68993d7bbbc080507c016cf0803d8c0069018268a888005f80103c8f2f9c016ae010002d1010015070001a704604b0d268a888001960e00018808042708001e0a006e185ac005bc15003f0305d217890105d203891330150807d212040da012a001001eeb160695e812880c00141008d3980bc506000b06000f01387e0612e014d6010190049d0b10f014ca01601e9902199ce014c706000b14004e1100142007c003c40707b8840ad51a0011010d9013da01001da9140d9013c501001d94120001ec0e0002eb10601ce40b001cd90d0d9012fc01001ccb060d9012f501001cc408001c0118b003ba01001cba145a8012d601001ca506001c9f0518b009ac010009bf01001c98230d9012a501001bf41c0401cf0c0d9011fc01001bcb280d9011d301001ba20d001b953a0fb1ba0dd70101f01ada093c118101001ad0150589c3dcb7ae260301f01ab81d65a010cb0101f01a9a0b0693c010bf0d00019614018033010fbd80291817a019d50501a1a019d004040793010019cb1d3006f50202bcf019ac100005f41f01a58018fd04019006c004019006bc0203dab018f30307c006b71300039a05000395060018d20507cc18cd030c27d306000381010003800704f686020e0427b71a01a1e0c289d194b005db0703c8e7f08009dc030589c3d9a0b809d8050004b3070002bb010005c405003d0102c8c027070002ad010002ac182eb2c6b08c0bd80901a009154c8fcac280860de8140017a50100081300171b1825ff100001a36c068c02a81e0c13240001831e0001c7110002d001000bb70404248d180053010c23f4090014e20e01a1e0f0bc97c4b801812d0223b001041601003a1008239e090426060c
        else
          if index < 30 then
            if index < 28 then
              if index < 27 then
                0x3f9a054c8ef7e7cda013ee0409c1eefb8dddd81db61002900204029002090c9801140589cba7e4a00b9b01058d948fe0a00b9a0401a2acd0dbb1d48064044cbdfd8989c40b92020589c3dec1903ed5014c8ef7eba2803ed4034c8ef7eba2881dd20609c1eefb8dddc01dd21104130100270136070f09c1eefb8ddda01dd10904100b4c8ef7ead3a03e950109c1eefb8ddda03e94030c1102361002360f17020ab101040ab001083df401183df3010589c3deb0a01cb7014c8ef7e9b5e01d8a0c4c8ef7eba2801dbb0b000e152eb2c783a01c95010589c3deb5f03dc4010589c3dec1903dc3014c8ef7eba2801da5070005f9080005f1022396b003080e0185010005e6010005e50f6e01ae06029a01b5050e080136110204082900038a1f2eb2c780a03cc20b01c03cb70107c03cb60d4c8ef7eba2801d982665b2270a0008b30e0ba60e034f800c1b0c2d020e09030c2802362602040a0738a03bbd154ee0053a2eb2c785c03aee014ee204020ba0070e2688d5f83add0103c8e7fcd41cde0a0c980106001404380f0500038d010c06fc180006e42a0002be130002ab010002aa0e02bb8039de082688d69a04f3012eb2c784ec0293010589c3deba8657030589c3deba80028f014c8ef7e8ffd053020589c3deba80028c014c8ef7e8ffb0028b014c8ef7e8ffd41b0109c1eefaf6b9b44e032688d69a04f30103c8e7fcc00586012eb2c784ee18030589c3deba8002810b2eb2c784ec01f6030589c3deba8001f301000d014c8ef7e8ffd0360709c1eefaf6b8b602060c28020bae13013625030411020589c3deba8001dc07019039970105d03996012eb2c787b01bac010589c3dec8d01bae0c04081b0c5c010589c3dedbe005a6010589c3de9fb038eb010589c3deccb01cf7014c8ef7eba2801cfc0400540b4ee6090200470f2688d5f838c9020005810103c8e7f080040d0589c3d9a086080d1c2a010068010404e4010c04e3016004e201360e021804df0a6004d50b0404ca0109c1eefb8ddda01cee050ba0388a0a1804ba0a09c1eefb88e7a01cdc03041a011804ac180c15023613040190048e0205d0048c0b09c1eefb8f868003845e019036e9220036c70a01c036bd0507c036b80f16c036a925000d01000c0f4c8ef7e9ee8035f42b16c035c90e16c035bb01019dc035ba124c8ef7e9948035a80f03e035990116c03598014c8ef7e994803597040035930604040a4c8ef7e9948035830616c034fd01019dc034fc0109c1eefaf7caa034fb190401970e180189180589c3dec5ac020309c1eefafbaff0010a09c1eefafbaff0012a2eb2c786e0040e0589c3dec8b82b0103c02a01139c29014c8ef7e9cec0010e4c8ef7e9cec0040109c1eefafbaff2080409c1eefafbaff012074c8ef7e9cec008102688d5f833ca0103c8e7fbc433c90103
              else
                0x1020c98010702900204029010110c9801020c9804010c980107029003100c980a1103c08ca413990104f6841398012ca68c17d10203bb96a013950103bafcb61dd3012688d6841de30203c8e7fbc446d5030589c3dea39046d2014c8ef7e898a046d1014c8ef7e8e78046d00109c1eefb8ddda046cf0303c8e7fbb41afc0103c8e7fbc446cb012eb2c780c41b81022eb2c783d046c8010589c3deb5f61e830301f21e010ba62202300e0238a064014c8ef7e8dbf01dfc0107d212034c8ef7eba28046ba0209c1eefafa85dc1df80609c1eefb8ddda046b2080589c3debdb046aa014c8ef7e9b5e046a90209c1eefb8ddda046a7180007a00103c8e7fbc4468e0903c8e7fbc44685012eb2c780c41ac80201f20b010ba61902300e1801a2acffb480c1c005cf0e2688d69020c40103c8e7fca420d20236081e0005b20100059e0f2eb2c780a045a80b000584033005810201f611020004fd050389e011cc0e2688d69a5e020589c3de9fb04581154c8ff0f6fb8004d3063011a10803c8e7fca444de0203c8e7fc9844dc012eb2c7848044db0a03e044d1080c1184011844c8016044c7270c20080005a91a03c8e7fbc443fe110010a80a00109e1b03c8e7fbc443c80703c8e7fbc443c1012ed8cfd4c4179202019043be0105d043bd01360a082d8043b40803c8e7fcf22f022eb2c6fff043aa012eb2c780a043a9010589c3de9fb043a80201a1e0c289d1b5e004b710000fd1010ba605040589c3d9ad8008b806004b0409c7809ca6cec004980101a2acd181bb82800497024c8ef7e9ee8043840803c8e7fbc442fc012eb2c787e01bea0209c1eefb8dde801c9c09000481071802cf050c1e020407010e09010e0d06041305040e170589cba7e4940ef9014c8fcac281b40ef8070589c3deccb042b6020589c3deccb042b41103c8e7fbc442a306180283094c8ef7ebbae0700e03c8e7fca4428602360d022eb2c785f04282120075022396b003072396b0030700260f0001b60316c00e890121e041cd060002d8010064010463020001a80e003a05003509003508003d01600dd9012d80419d010589c3decac0419c122eb2c780a0418a102440fa010589c3deccb040f908045601001a01001d0404051b1c1c0b600d8001019040c40105d040c30307c040c0012d8040bf0d040508040a0604060d0589c3de9fb040970207c00cd01509c1f6d58d91800cbb0209c7809ca6e0f00cb91c09c1eefb8ddda01db90601a2acd0dbb3e280029e034c8ef7eba2801dc1040c0c90040589c3dec1903fd10409c1eefb8ddda01dbb0c01a2acd0dbb3e28002830116e987f88edffc800bfb020589c3dec1903fbe014c8ef7eba2801db104000bf401000bf301043fb701043fb6010c3fb501603fb401362702183fb1130c0bd901300bd801603f9c01603f9b0103e0
            else
              if index < 29 then
                0x26040d020e0801361b0b32a0360408c401900132a0018f010c080d18038c06000cbb08000cb33b0008990100089812019002b00601f00b1105d00299013608100008f01065a001f807038c270100260a0007bc0b0007b10738a001d41a0ba6250e2ca89001190006e90f0001830616c00ab3010015bb0c600aa6010015ae1500590101f9d4190c2ca69403100e24013630020e2101362e070e22353801e001001905029401da0100130d03e003c10c2fa24d010ba06d0672b001b8014f907e023dc001b608000981010009800101f00d0601f0120201f008f70606b04c0507c0038e0a2ca6b606032ca6b6040a0bae30014ee647030ba22c014ee649023af20a094ee671052ca7b63b0d07c002d501005e01145d0104f6945c02485a0a0ba008a40155e406e01822c7c81c0a22c7c8140a301b060597e012fa0a300c0930050e0003f0010e510136018d0614bfba5006045602001e1f367f180cd47105088da001a4100189b027010026080bd6132601cbf40142029003100290030b0c98060c2cf596040a50f003062cf9a0010505829803052cf9a001072688d48008042dda8001050589c3d9a08c07020590a004092eb2c6b0860b072dda8001062dda8002012dda8002402d800fe2012d800fe113362f02019408ee0105dc08f00701fc08010bd60a022d800fc10a03b1d84c01019228040bd2021405d00f9e1302bb8008bd030589c3d9a0800a020589c3d9a0800902029001040589c3d9a08007050c9801040589c3d9a080092701f00a020ba003c4030003c124040b02000f05360e15000903380517000c0338082300540a0002b611038c390100381438a00d9b2a0bd6041c03e00cd50170c00cd40506e2a00ccf0706e2a00cc80500280514abc003b10943c00cb508180cad202d800c8d2506e2a00be807000be10103c8e7f1f0050306e2a00bdd0401f031020013080693c00bcf01003013038c941d05000bb6015a800bb5180ba00b9d0406e2a00b99074ee00b92013692800b910f08051708800b160e1601363b0238142203e690045309f209013ad0120a3ad00a110409c07b0008c5260001860101d23a0101d23c0108803e511805a03c01f6042b040b02001501361e270589c3d9a08003213001911a00771a363f0102903f0502843b03029422080e20031a2a1368172c0290010302900102029001070c028e0236028e1803bafc84080c03c8e7f0b40811046f0a0001c2072688d48038010e370403c8e7f080330134320803f801ad090e21010001a201360389020458021a019e030ce0019a050cd4038c0f000187010cd403813201dc190108ac1b03004f1b0bd623100bd216200bd2011a3ad001d2290002c34d00736309f218013ad0180501a0018d300290020402900501029003010c9804070c980204029003072ca68035020c98
              else
                0xd9a1b406ae022eb2f2d6a462010589c3d9a1b406ab020589c7949dc05f012eb2c6b1f002b1010589c3d9ace002b00e2eb2c6b08c02a2010589c3d9a1c002a1060ba2051b1de38bbd95cb856c0103f8f1b38bc184a57a0201f001fd1c2eb2c6b08c01e11a2ca6860a320589c3d9a1b4058c0503bafc80040203bafc80030c03c8e7f0b40702000a010589c3d9abd60e1403800185032eb2c6b0a004df050589c3d9a1b404da1b2eb2c6b0a004bf010589c3d9a1b404be100589c3d9a18404ae040004aa01284b062eb2c6b09404a302284c01019c53260589c3d9a0d403fa040c02f40203bafc86050f1de38bbd95cb833d020401ca010e01c9010c02f0013602f10e3602eb070401f5021a02c1010e01af023602eb032eb2c6b4aa01dd010589c3d9b7cc01dc043602e60c0589c3d9b99401cc090c02e40603f8f1b38bf796850f010c03a1013603a0063602dd063602dd021de38f85fdbb875d021de38bbd95cb8366020401f4426801930103f8f1b38bc1849b01c4061a01be02001b0446ebd3d1c1efe0e901b8080001b00136029f080001a70146ebd3d1c1f4d68d018d013602960303f8f1b38bc1849b018e0203f8f1b38bc1848b070168019f0746ebd3d1c1efe09d050146ebd3d1c1efe0e901970146ebd8db85c980ef029d0646ebd3d1c1efe0ed0297370001e003047f0f00019c020031150401901a46ebd3d1c1efe1a3018e040589c3d9a1ae0199013409020589c3d9a0fa01960134020334040134060434031303f8f1b38bc1849d360146ebd3d1c1efe0ef3501804f8001c1012689a4f42d0400290103bb87d601800240290101f004050dce21024ee606025ca81e0909c1f2c3dfdc80010309c1f2c3dfdc8001040589c799bac002010589c3d9a086060409c1f2c3dfdc80021304f686070204f68606190066200fbdc0461a0ba62b030ba628044ef4240a0ba61a020ba61802181607360b023403130ba01de30204f6f81de1010001ea120001d8010004e30b038bd013b90c363b02000cec03603d050bd607020e36061801ac01068810073001a40302bb8004af0202bb801d960102bb801d950401f0019a18380cb1013005020ba6040f04a7a01ce70d301d02300d0100150101f04302002a0401f207010025010ba63f020ae8a23e0401f220010ba63a020c982b02300c0303d8c01cc0040cf822015782210d57b0140105a6e813120ba6215300018a0116c01bc7130402ca0100750116c01bb20c081ba601181ba50c6002af0100593c01901adc0709b01ad50138a01ad401019001e94621e01a8d0608500121e01a86072688d480050b2eb2c6b086092000520107c019d30536070236060c2419c01c00380f24199501019019941607c018fe0507c018f90307c018f6012d8018f50e00019b010e220136364007c80f0a300d093005
          else
            if index < 32 then
              if index < 31 then
                0xaefb853d1146ebc9909afba18505d40304090249ea80138602360c0207ffe013821746ebc99084e89a8112eb050ffd88da88d112e60101eeefcb83d9e112e51d0589c3d9a08c010b01eeefcb83d9e112bd034812ba012eb2c6b1fc010546ebc9909afb9a8105bd030589c3d9abd0010246ebc99097c09e8105b90504019e111de38485cde5a105c5023602c8051de38485cde5a112920103f8f0d2df91a481129103029002bf021de38485cde5a105c10f03f8f0d2df91a48105b7080589c3d9acd601b91c01eeefcb83d9e111d9011de38485ba8da111d8011de38485cde5a104f40103f8f0d2df91a48105a60702d60280010fa001ff023601fd0200141603f8f0d2df91a48105980303f8f0d2dee4fe8105930146ebc9909afb9a8105960e04561734200134290101fc2c1001fc250f099da010ea43001f01002a1803f8f0d2dcaab0b5230146ebc98ffb92cbc922120029010028010027281de38485ba8da10fd10103f8f0d2df91a48103fa0b00180318cedca021330001e7152ca68003152688d48006c2062eb2c6b0b806bb080001b02f0001810a2d800e9d0a01900e93122eb2c6b0e00e801b09aae002930109aae00292014fbbf002913403bafc80030b0406b1260e510136018d020ba4040b046521005c20683c6b088cf0039b150baaa5b78522010baaa5b7852e010003840d03f8f1b38ae3c28120190589c3d9a08603080ffd8ffcb0810b8001139c0aff0136100303f8f1b38ae3c281030146ebd3d1bacdc281070646ebd3d1bacdc281030846ebd3d1bacdc281012901c00ac30b03c8ece68008012ca680120d03bafc860928000a8201047b010e7e0b0e01810b001d4a0009a01c04231801fc060a0c08e21d3008c50d0290010302900205029002072ca680110103bafc80490201eef09ad0b68302db0603f8f1b38bedaaa502d50903bafc803f0203bafc8410061de38bbd9ac18101ec0103f8f1b38bedaaa502c30b03bafc8046080ba607240ffd8ffcb08101b40101eef09ad0b683028b1a01eef09ad1d3c10199011de38bbd9fb78901f0060589c3d9a0b414031de38bbd95cb8103ba0e1de38bbd95cb8104dc011de38bbd95cb8307a20103f8f1b38bc1848b04e6180589c3d9a0b2010d2688d48006fc022688d48203830103c8e7f08606f9032eb2c6b29402ff010589c3d9a1b406f5071de38bbd95cb8502f70103f8f1b38bc1849506ed022eb2c6b09802f4051de38bbd95cb8502ef0103f8f1b38bc1849506e502040e02000c0204f68e01030007022eb2c6b08017012eb2c6b0a41e030589c3d9a1b406d60803bb87a00184012688d48006cd0803bafc807b012688d48006c4072688d482730103c8e7f08606bc022688d48c02c30103c8e7f08206b90803c8e7f0b002ba012eb2c6b29402b9012eb2c6b08806af010589c3
              else
                0x103bafc86460204f6800d020022012ca6822d0103bafc86440204f680162d03bafc86232900048201300481016002ab012688d5f40a0603bafcb2040560029f0103e0029e010589c3de97f6060b2688d690080103c8e8aaa84b0801f0028901029a42010ba002871103c8e7fc98070103c8e882e001f5012eb2c9c5f84b062eb2c783a0010205f186800a81032eb2c783a006012eb2c783a003012eb2c783a006010589c3deb0a006070589c3deb0a001120ba0070804f686050304f686030703e003900b000385152eb2c7e48602062688d8c0101a4ee008022eb2caf9920f012eb2caedf2070604f68018094ee4080104f680100204f682061207ffe008e9010589c3e4a9c602052688d8c0080103c8e88aa0200604231b03c8e88aa008092eb2c7e48005012eb2c7e48002010589c3e4a9c005070589c3e4a9c0010405c4e08008ab032eb2c7e48005010589c3e4a9c008090589c3e4a9c003010589c3e4a9c0010a02d005c11a3b89c005a51c2fae300b30130200180501f205010011010ba617040ba614043bf06306039fa85f12019c05f618004e4205f1868005ca240003cf010003ce0701f0020a06edc006980604f18a8006920f0bb27a012cabd4058c0136e0e006810303bb9ed80599070005f7010fb005f60c00038f0803bbcb96040804f890030703bbcfa001032cb298030403bbcfa001072d8202f6020589c3d9a08c08022cc0a0050e03bcb08001040589c3d9a0a001020589c3d9a0a0012808d9e002a90e14460500410148400145c2e002940c03c8e7f080070245c2e43e102eb2c6b08019020589c3d9a0861b0a0589c3d9a086131f2688d4800702069ee004a51203c8e7f08028052eb2c6b086270400072a0589c3d9a0a002010589c3d9a0a00208363702019401c8026e100301fc0c010bd60e0205dc01c4082d8003c50c03b1d85b010bd2021101cbf4010201cbf4010201cbf4010409b001ad0738a001a810029005080c980103029001030290040303bafc8004020c9802040290040303bafc840d020c98010203bafc8004060c98044d040f02001f01362a0f0e020a34011b02900102029001020290021f08dbd040044ac4803c0d3ad0061003bafc86054136320c01fe080101fc0c010bd6114003bafc80050f002b010001d60506e2a014c2010ba608020ba6070e0001c0011de38485ababa101bf0503f8f0d2dcaac1c104de0638a004d80403f8f0d2df91a48106f708069fa004de034ee6040204c4f1c804d80d03e0281411a009970940cd84098b0604f18bc009860a03f8f0d2df91a58106a10600140346ebd2f4d38bb8e101050016013858010294570103f8f0d2dcdbd2a103fc0b46ebc9909afb9a8105890207c003ef071de38485c3aac113b50103f8f0d2de82c68113b4013ffe8013b305183b1203f8f0d2dc
            else
              if index < 33 then
                0xd01f00a0e53a00205006c0753a003050590a0020f360f041ebbfa02c10f0001ba024ef4381d03f8f19a8cb3e68108e4104f80020704f6f801120396b403db1104f6a015020397ae2b0f22ba8008990c04f6a0050104f6a0070104f6a004012ca6f806092ca6f802070192d2869081229b030ffd93e3df912dd4030ffd948fe3b12dd10101eef0c7d0b6812dd0034ee02dcd0101b6c2c805bd07361b023619020389e007e4010389e02dc009002db7220baa8c8d952d95010192cff1e9e12d940404f6e409a2010002a8011de2f9cd96aae12d8e0103f8efcae4acaa812d8d0303f8efcae6b68e812d8a0146ebba9e93c5a6812d890203f8efcae4cee4812d870603c8eb90a009ac01040a120589c5ecf08809980b1de397d5e98ea12ce302360a1d01eef1c0dca4c12cc41f48261a03f8f3deeeb984812c8b024ee0070d0ffd8a8b82d12bfc0101eeefdca8f0812bfb0200069b064ee604090ffd8a8b8a912bea0101eeefdca99d812be9020006890101f00d020ba00686010015014ee61e5e1de390c4b9ada12b84021de390c4b9ada12b820103f8f1f6f48aa8812b811b0c2ae6010e600336058302019dc02ae0012401c80157e002de046802ae0a19a88004f10509ec802acb01529004eb0105b7d004ea03019dc02ac601000299010bf402e10157e602f50f02c8c00287010284d004d40414b3f00282010002811219f6e8660401e7f984630414b3f001e70614b3f001e101108ae004ae0a01fe7f021de393c0f7a7a12a810303f8f29acccaa48129fe081de3939aeed3a129f60c01fc01bc0d1de393e6fffba129dd19019003e50450f4251506bc03cc0125f003cb1114b28003ba010582d46a660028b20703e028ab063ad001b10d01a002b8251096b802930d13a0182100340246ebcaf897db8a8127c3031dc48027c0190403170ba0170201f00e040ba0130201f00919029006090590a001041bd7e08026e2010590a0020753a002030590a003010590a0010b02900a0b0c98040753a002240c98181922ba8025fc0453a002010590a40f020410020590a4050104040202b68a8025f00153a002030409030590a0026503bafcf8710104f1e480792b2ca68603086e450102081f03bafc86180204f6800a022ca6801a022ca682100103bafc86180c03bafc860f291de2f5debbfd9104e6470001d30904f68001ca012ca6a009102ca68001b90103bafc8001b8294fbbf0019910088da001930d088da003bd151ea0a2710f1de2f5deb8a3f103990103f8ef98ebb4a4f103980646ebb4e688c5e6b3018a0e1de2f5deb3aed103840103f8ef98ebb4a8d10383019c03bafc820b022ca68004104ee0080f2ca68607200e01a501001c0d0e019701000e0f11ac0187050e01821011a072090069092ca6823c012ca680400103bafc8643032ca6822f
              else
                if index < 34 then
                  0xbb800487010cf81e0157821d0a57b0130105a6e812110ba6261213d88003d70113d88003d60101b1988003d5192eb2c6b0b822010589c3d9a290260a03c8e7f08c381201f99026191852050589c3d9a29001030589c3d9a29003010589c3d9a29001090c140201f6140901f60d1003c8e7f0a003072eb2c6b0f801040589c3d9a4c001092eb2c6b0f805140005c7010e5c013601a00202945a070e5d090e600600290a0072010290028906006b040067010290018d070cd401880750e41e093601920800470a003d013678010290018a1b0bd6140a01fe090101fc0c010bd60e1d01b78b94015a02900204029002040c98010302900d0f0c9801020c9801020c9801020c9803010c9801050290010a0c98030a0ffd84c082b7080205b7d001a3071de2ffec9ab0990b0300120903f8f09ceaf3bba1110203f8f09ceaf3bba3070103f8f09ceaf3bba1130146ebc3a5baffe0a7140203dce7a0018a1d0b8ede916d2f0ba002ac014ee002ab050002a6010ba0030f0589c3d9a0800d0b0589c3d9a080080f0589c3d9a0b0040f3601ec021de2ffec9aa4810f0103b1d801e9040581ac010b0bd209011de2ffec9aa481020546ebc3a5bafad081010603f8f09ceaf2e881030103f8f09ceaf2e881050146ebc3a5bafad081060770400103e001c40950f00b0c058298010205829801030582980301058298010550f0010350f001030582980207028441010cd441030e020101d6e4019102183d01028c3c041de2ffec9aa481020446ebc3a5bafad081010401fc050346ebc3a5bafad081010346ebc3a5bafad081030246ebc3a5bafad08103060c9a740234090346ebc3a5bafad08101020590c46d0355d46a0203f8f09ceaf2e881050303f8f09ceaf2e881070146ebc3a5bafad081070854885c010592b45b1146ebc3a5bafad081010a05b2fa320605ab94390a029008090c9803010c98010746ebc3a5bafad081010603f8f09ceaf2e881020146ebc3a5bafad08102080c980e0746ebc3a5bafad081030246ebc3a5bafad081030d0003b4050002b30209ec800af6060003a7030002a80600039e0100039d0100039c060c980b0c53a002010c1002040c0202b68a8030ab031dc48030a8010590a002042dda8001032dda80010a0baa9c999d1c87010192d18691811c97020ba610020ba6140203f8f2a5a4aea6911c9c0146ebf9d8f2c3d0f91c9f0946ebd989ad85f68d1c8a0946ebe0a9a085b0bd1c920746ebcc8390f48a812ff50103f8f1b6d39a96812ff40104f6f8020103f8f1e585e0c6812ff20246ebe0a9a085b0bd1c8907362f02363d021de3859dd2f1a12fe50103f8f0e182b0e4812fe4031de385c3dbc5a12fe10303f8f0e4cb98d4812fde0750d005010581a6060201ecc403a81d03f8f0e4cb98d4812fb70427c2f83b05038fd2c037
                else
                  0x800a0103c0a7b8140830070403c0a7b8032b03c8e7f096700a0858230589c3d9a1f004142eb2c6b0f801060589c3d9a4c001030589c3d9a4c001030589c3d9a4c0012502943b13019004dd010001813f019005f201019005f10a07c004b71f0589c3d9a0800a020589c3d9a08010090589c3d9a0800810000f1b00120100260a0440084ee00e0204f68010054ee0075a2eb2c6fee0050801f01c022eb2c6fee402064ee640150ba204124ee4041a04f6a0040b02901b1c0c980e010047010003a30d0039040c0392022dda80030103c685c0040f0590a00b0414b3d01d082dda80050603c685c0030103c685c0010803c685c0050c2dda80050603c685c001050590a006010002cd092dda80010203c685c001040002be0303c685c002060201f30203c685c001060002ac022dda80010403c685c0010403c685c0060c2688d480070303c685c00105000b012eb2c6b0840a0203c685c0020a2eb2c6b086160b2dda80020503c685c0010203c685c001050589c3d9a0a003010589c3d9a0a001070c984c1c002f100c1b05040e050e0b04000b043adc020f53a0020103c8e7f08406020590a004052dda8005012dda8003012dda80050103c685c0050703c685c0010604560303c685c001040e340136750303c685c001030e2f01366e020590a00a01004c060e28010045013663020590a00403365e033821030039012dda80020503c685c0010203c685c0010303c685c001030e0f013811010029013647082dda8002093631020590a0050903c685c0020503c685f4040134030203c685c002062dda80030103c685c0030603c685c0010403c685c0010303c685c0020103c685c0020503c685c0010503c685c0010b0284e53bcf01108c973bce02108c9d07d901040196010e01a0030001dd010bd001dc070e01a603003e0103bafce801d10103c8e7fbd03c01259001cf075001c8020cd401ed050cd401ec022688dbd82b042e8403f1010c03f00a57e001f1070001a90105b7d001ec073f8c01a10103c1c403d6012e8403d50c0003c9040484018f0d05b7d001e104019003b40303f87b0118807a1736d3d001cf03069cc001cf0665f401c401069cc001d0033601f10236040d05d006bd0103e002fc010002fb07003d0601eca006ae0d6001ce052d80069c010bd6080205d00699010e01c50602bb800692011802d10106880e063002ca031aded002c70601f002c138248002880a001801068e01fd1e0001df010001de226cb386040e0007153007030ba6050201eca004d50738a004ce0b29cc8001820a03c8e7f0b00f0102bb8004b80101f05206302902301401001f0101f0500400320513d88004a40101f20b01002b010ba6490221e0049f0121e0049e0101eca0049d010ae8a2480502bb8004970201f221010ba642020c982a02300f0902
    else
      if index < 52 then
        if index < 43 then
          if index < 39 then
            if index < 37 then
              if index < 36 then
                0x3012dda8411010c2f0203c685ce0e010e0d01362b022dda800a0b26eb8cb4040134030226eb8c80020b03c685c0070126eb8c80080926eb8c80010326eb8c80010a2688dfa0170703c8e8bee6150203e001960301de9a9a019f0403c8e8bee6130d3001820116fc340314b3f6018a03007b0a13d88004b51a4ee6020503c8e8bf8003042eb2cba6f801052eb2cba6f8040904f68c1e0d02c89201d50714b28801cf0f03c8e8bee61b022dbe01b1012d80109c042eb2cba6880c010589c485c7ba0d0302bda801af0103c8e8e0c003d50102bb801092134ee01a0204f6861b050ba0041004f686080e1001a801268996d00d010589c5d0e3e6020503c8ebb6d83606300a0203c8ebb6d80801042d010c2c072eb2e2a2e005012eb2e2a2e007012eb2e2a2e004010589c5d0e3e007082eb2e2a2e001031beafff008be020589c5d0e3e001160dc869012eb2e2a2e007030589c5d0e3e011194ee4020b2ca6f8020904f6aa110904f68608092ca6a0010f3d8407d1104eec06022eb2dcdda003094f8001024f80010603bb85a0750e03c8eadcce660803c8eadcce283009aaf02d1b58cc800dc6034ee009074ee0030b019dc00db101268989b80e0101eca00daf01000c010ba04d0203c8eadcc0410801f0100203c8eadcc00e010cc0020e2eb2dcdda006012eb2dcdda003012eb2dcdda006010589c59fc48008024fcc4b090589c59fc48001060ee2800cfe0658360d4ee628020184f2800ce9012eb2dcdda012022eb2dcdda002010589c59fc48002060589c59fc4801c0a0589c59fc48004010589c59fc48002010589c59fc480031736078c02001e010040012eb2f3aa8c4f160ba00ca10800210900180103c0b7f003010589c7999bb001a10703c09686070203e007fb0116c207fc052da1e00bff0103d49ba407f50450d802d3010582da03930300018507007e06007809006f0700680100670138a00bd7010389e00bd60b005a0850e601b00200500b50e601a3010581f801a2010582dc7b012cfdf801882703c0b4d00c0903de88c2068d01040b370389e00acb0118ce800aca0301a0051822bee005cb01021002040f032cfe8002d0010002cf010002ce042cfe8007012cfe80030103c0a7b8080903c0a7b8030d38a00a8b010389e00a8a080582dc07012eb2c6b08013052eb2c6b0800e042cfbd805012cfbd8020103c09a90040503c09a9002042cfbd8050603c09a90034903c3cac0099e2f03dd8205970109c25f150581ca0409261b0303bff88c01060581ca1f050389e008c20403bff88c011716fc04a30703bff88c040216fc04b401019dc0089d0f2cfe8011012cfe8002052cfe8c1c010c1b013022040589c3d9a0b0090603c0a7b8030405c5aee007f8010289e48007f70103c0a7e81001300f0244ffa007f30118ce8007f2022cfe
              else
                0xf481060102d6c3c8cdfdd081080b02d6c3c8cdfdd08102013082baffc9c2a88102043082baffc9c2a88101073082baffccfda4b1180103bafcb01701301c02000c0130350202d6c3c8cdfdd081090102d6c3c8cdfdd0810f013082baffc9c2a88114050c1701302405029013020cc81f093082baffc9c2a881010302d6c3c8cdfdd081030402d6c3c8cdfdd08101023082baffc9c2a8810104300c023082baffc9c2a88105063082baffc9c2a88101073082baffc9c2a88103013082baffc9c2a88103043082baffc9c2a881010963f78a9a8d03e9020aeff085a5f303e70201a2b19d938e9501bb0101a2b19d938df903e401149bffae8480d503e30401a2b19d938e8503df02149bffae8480e101b301149bffae83fff503dc0102d6c3c8cdfea7e103db0304070200100136170201a2b19d938e8901a901149bffae8480a503d20d149bffae848081019b0102d6c3c8cdfea48103c40e029001020290020b01a2b19d938e957f01149bffae8480d503a8044ee6130f02d6c3c8cdfe9ee1039507149bffb1befba1038e01149bffae83ffb9038d02149bffae83ffe9038b012ca6f8010609c78fe3fff9a80f1145cda8ac471e06c9abacac280104211503c8e7f08002160c01890236019c05149bffae84808d02a101149bffae8480996a0102d6c3c8cdfea485029f03149bffae84808d029c01149bffae848099650102d6c3c8cdfea485029a070294230102840292010cd40291020284028f080ce017010bf6019d040aeff085a5f307030cd401a40301a2b19d938e8b1302684401149bffae84808943013082baffc9c7c085019e050bf4019c053082baffc9c7c385018e1301fe110101fc15010bd618050bd615040bd6120702d6c3c8cdfea3a501c9643082baffc9c7cea5100301a0612a03c8e7f08016020290020103cca2ec80220203cca2f898190103cca2ec80180303c8e7fc98170103c8e7f08016020290020103cca2ec8003020c98010403c8e7f08006040c98010403cca2ec800e020290060403cca2ec800a0103c8e7fc9813020c9801060c98010203c8e7fc98040103c8e7f0800302029002040c9803092ca8a002cccc012ca98002cccb0103bb90d002ccca012caaf002ccc90103bb9bf002ccc80103bbb2b002ccc701268cf08002ccc60a03d8c004c7011dc48004c601606d0b0ba6090203bff2b0010826b4fbf001034f8001060581a610053089e004a20101eca004a11b2d8004860d2cf58005092cf58009012dad8003ef0b26b4fec0020726b4fec0010b01800907362a040e030b01fc02380c98020702901a1b00019f0153a00f10360a0236090326eb8c80010d02906f0107fe02bc2a07fc07450c9807140590a0030c53a01009001c090c98130153a0454653a00e011852084f80010b2dda80040526eb8c8001080590a0
            else
              if index < 38 then
                0x9bffa6e1d6810405149bffa6e2a4e10caf014ee00cae0d0f800ca10107dde5fff503880103e00c9f013003860109c287cefabc8002d8e20201a2b19cb5e2d10301149bffa6e2ffd904011dde83acc7fc8102d8de04149bffa6e2a4e10c95014ee00c9404149bffa6e2ffd902043082baf892c7d0a101090061015387ef93290107dde68091280202d6c3c7feb1fbd9010401a2af979de8ec800bfb080ba611043082baf892ccb581060f058dacc4b7a00be0014cc08acedc800bdf040b89c1f102d8a0017991d58102d89f0207dde680913702268bd2c002d89b02361b0503f8a3a29efac08102d8940103f8a3ff8487a08102d89303149bffc2e5dc810bcb0105d002b1120c0b180ba6efd9a102d7e502080b9e010589ccd8fc8002d7e2010589d789f08002d7e1014c91a4c5848002d7e00303b00b98010ba6d6c7e92dfa010192ac80aa8102d7db0212e00b9401180b93010e510136018e020454022cb1d6050a0e54060071013601910209c287a8f1e88002d7bf0101a1e29f85f0e08002d7be024ee00af70d04f8902802029001960a0cd4018f050cd4018f02684b2a01fc140501fe06010bd610090bd60a2901a1e1c2a0e4808002d6ba053082baf8928d8ab1032d300a100c98010a0c98030846e1f5e2e0b2f08102d5e60446e299a5baa3d08102d5e20762ba9101810107ced09901d10262ba917e0162ba937d0107ced09903d7025387f3a309870204f6b2040560720103e0710103c8ece7f6060f03c8ed80a0010503c8ed80a00105149bffae84b7c108e50563f78a9aa508e00d01a2b19d9395b108d3034ee08008d0011c86f5c04a1004f6f8080907ffe008b60103bb96a00401360b0503c8f2f9c0010405c7e7c002ff0103c8f2f9c0020803bb96a00507268a8880020103c8f2f9c0020863f78a9bf108920163f78a9a990891010aeff085a7810890142ca7b43e1703c8e7f0a0031c04f6a004012ca6f8052704f686070903bafcf8011501eeeefecfaaf104d7011de2fcf19be0c10780030aeff085bdf101cd18360d020e0401360b0436081d029001072edaf08fc4018906058da2f192bc0183014cbf9fabb2b001821002bbd6a003f91201a2ae94d6d0f5e0440916e99da5c7b8a3cc55030019010018014292aca05001004f0501a2ae94d6d0f5e0361503c8e7f080041e01a2ae93baf3afcc0a0116e99d938f9fee980a0701a2ae94d6fd848005c31307ced0991c0d03bafc800c024fd8040e36450201fc1002149bffae83f481080601fc0c010bd6100802d6c3c8cdfdd08103013082baffc9c2a88107083082baffc9c2a881020101923d023082baffc9c2a881020303b1d80183010bd2020802d6c3c8cdfdd081030102d6c3c8cdfdd08104013082baffc9c2a881040c01cbf4020401cbf4020301cbf40306301702149bffae83
              else
                0xf7b401ec024cbdd8dd9a8004f20109c6fce1a5a48004f10567a83e0401878001e00909c6fc87b88be401d70101a2ac9bbe84cb8c4e043b9e8401ec1a058f90120709c6fc87b8dbd42a02459bb08004b71458c8210105b0a823050001941430130101f2150101f25a010ba65c0930230604f6f82f0501f2100101f244010ba6550f04f6f81d02300a0603bb98c212032caace160401a2aca5a6a9a5a2029c0116e98392ab81cfa8029c012caed023132caac0010b2caad028312eb699c296090e03c997dcd801072cb1ca130101a2ad96cfc3ba8036034cbeb6f0f8c002e70a01a2ad9e86f5988002dd0616fc5a01019dc002d60103c994ba80130203c994ba8207012eb683a5b6110209c785b8b395a002d0022690d3e002ce042eb683a5b60e0503c9ace48002c5012ec7d5fbb64e0c03bbd480080109c785b8ae9fa002b706301502268dffb81305028c080416e98f82e79be5f4010c03c99782c0050103c99782c002012eb697d9a005062eb697d9a0030609c785b8b88ba0028c0101a2ad938797ac80028b104ee4071c2ca6f8090a03bb80c00109000b010c35022cc0a0080103bcb0801e08362a0f001b0f2693ddc0030103c9caa880040e019c8ea6f21d072eba94ffd814042693ddc0120401c29881f0251403c9caa88004012eba94f48006072eba94f48001022eba94f48003010bd201030bd201063017022693ddc0060103c9caa88007040c0f0603c9caa88002012eba94f48004052eba94f48001070c980104029001020c9801042ca8900c012ca6800b0103bafc800e020290080716e98fb19df0a4d809030c9801030c98040116e98fb19ab59cf0180116e98fb19ab5a8dc0a04029007080c9801030c9801020c98010a0c98050d4ef402dace0104f7b402dacd0204f6d402dacb0104f7b402daca012caf8002dac90425fb0e82020bda0e800150f00dff020ba602dac0014f8002dabf0307cecff50df80107ced0a50df7015387f7e10df60304f7b402dab7024ef002dab50104f6d402dab4020aeff08791e105d80802d6c3c8dbe9c08105d0063082bb80e1e4f88105ca0901a2b19d9cf89105c40502d6c3c8d8aec6a905be0901eeefe3d68cc5110203f8f0f399b1f2813d012688d5f0030103c8e7fba6040c04f6861b0602d6c3c8e2dfb88105d9162ca6a0040103bafcf8081604f6bc02d9ca0104f6d402d9c9012ca9b002d9c802018ee59102d9c60207cecfaf1f030aefeffaeca103e40101a2b19cb68bd103e305018edee102d9bb010b89eb9102d9ba0201f2010e63f788f2d501c20303bb8cf002d9a701268bd2c002d9a60e362e02362c0209c287cefabc8002d99402149bffa6e1d6810203149bffa6e2a4e10cca014ee00cc90401fc02073082baf891e9f48101023082baf891e9f481010609c287cefabc8002d8fb0214
          else
            if index < 41 then
              if index < 40 then
                0x80090103bafc800d022ca6800a0202d6c4fdfca8808102e7ba0c09c1eefae6fc80060403bafc80052a01a2b0fd9df88102e7800101a2b1a3a6cc8102e6ff0101a2b1fda3e48102e6fe01149c89dae4ac8102e6fd1104f284e2049104268afcb00c021fc4d4b0048b0504f284e204860134a888e004850c0001a90a00019f0100019d0101a006ce3b01a006930103c8f8ecd8019d0203c8f8ecda04d402068e068e0218cedec4068c011ccab5a79801960d004d08068e05f612149c8691fcbc8102e5de01149c97fe83ec8102e5dd0102d6c7f190db808102e5dc08149c84d3d1988102e5d401149c97fe83ec8102e5d30102d6c68993fb908102e5d20245f21d0100140403e6901901001e0d02d6c4fdfca8808102e5bd013082fcc5a9a3908102e5bc1202d6c685cb93a08102e5aa1e0380c3bcac059213068e04ff15149c96e5e19c8102e4e40102d6c68993fb908102e4e30a149c96e5e19c8102e4d901149c97b1f2c48102e4d801149c97fe83ec8102e4d70102d6c68993fb908102e4d602149c97b1f2c48102e4d40c02d6c68993fb908102e4c80202d6c685cb93a08102e4c60102d6c685cb93a08102e4c50300018603149c97fe83ec8102e4bf0a0001bd0945f201900145f201b31002d6c48be2ac808102e49b0102d6c4ba94f2b08102e49a0102d6c5f7a7f3e08102e4990102d6c5feb9c3c08102e4980102d6c685cb93a08102e4970102d6c68993fb908102e496013082de8c938bd08102e4951602d6c794abcea08102e3ff0a02d6c7f190db808102e3f52e46e2b7ded0bb908102e3c70853d403c5010592b603c407003f0b09c1eef7ac8080120e0592b603a403001c09001316021e2d02d6c5f7a7f3e08102e2cf0102d6c5faf0dbd08102e2ce0102d6c5feb9c3c08102e2cd0102d6c685cb93a08102e2cc013082de8c938bd08102e2cb090290030802d6c5f7a7f3e08102e2ba0102d6c5faf0dbd08102e2b90102d6c5feb9c3c08102e2b80102d6c685cb93a08102e2b7013082de8c938bd08102e2b60b03f8a2f7b59c808102e2ab0103f8a3828fd3d08102e2aa0203f8a3b0c29a808102e2a80502902e0102d6c685cb93a08102e2a205001b0300180300152403bafc8018020c9801030c9802060c9801020c9801020c9801020c98061602901e1c0a11030c9802030c9805060c9806010c98020a0290110109c1eefae6fc800a0709c1eefae6fc80040e0c9801080c98020103bafc840a060c9802030c9802090c9804240c9802170c98321a000c2165a005a20103cca7ee9820022ed8fbfdae4402058d9081b2e8420109c6fcddeaa880059c0100400104f6b03f0401a2ac9bbdd8a580028e0f50e42b010583842a0104f6d401fd012caf8001fc0450f024024f8059032ed8fbfdb001f3012fae01f201058d90819ca001f10504
              else
                0x3aa02345e0101fe019d0201fe02f90101fc03a5010bd604b30201fe01970301fe01940334510101fe01900401fc4c012ca7fc65010bd8018a1c01fc2e0101fc47010bd86c0101fc0189010bd801b4040bd202f303149bfeb49bb48102eecd01149c81fd83a48102eecc01149c85c5eb948102eecb01149c8cd7baf48102eeca01149c97b1f2c48102eec901149c9afadab48102eec801149ca2b2b2e88102eec701149ca2d8bbbc8102eec60102d6c794abcea08102eec518028ea9cfac06ce0b149c8da3cc9c8102eea21602b4b3df9414041c89f6b80e8f0302d6c68993fb908102ee850202d6c68993fb908102ee83111c89f6b80df90102b4b3df900df805180df303149c97fe83ec8102ede908149c97fe83ec8102ede10203bbb39c03d4030001d00157a007960105a89407960a05a89408a402268bd6d207d40a0bd602af080596880dc3040bd602a61400019807003f060038170bd602b010149c8fd491bc8102ecf001149c90ecb48c8102ecef0102d6c5acaeeeb08102ecee02080cf308180ceb0709c1f2c7e2e9c60ce401149c90ecb48c8102ecdc0102d6c5a8e686c08102ecdb0e01fc01fd0801c00ccc0102840ccb0707c00cc40401a1e08cf2bcd3e40cc00a0590ac0cb603149c84d3d1988102ecac01149c978be9f08102ecab01149c97b1f2c48102ecaa01149c97d7fb988102eca90102d6c68993fb908102eca80211d984b40cad030bd601d3020c9a0ca80653a40bd4010bd601aa0203c08ea8050353a40c9c050590ae0bd40354880c940202d6c68282abb08102ec8b0902d6c68282abb08102ec820500650100640c02d6c68282abb08102ebf00953a40bee0e46e284ffabbed08102ebd92b20b9aef4d00bb53f0bf40af6030bf40af3010bf40af2060bd2013e01a2b28499dc8102eaa70101a2b3ec88d08102eaa601149c9f8fd3cc8102eaa50201a2b28499dc8102eaa30502d6c5faf0dbd08102ea9e0b149c9f8fd3cc8102ea930202bbdd9e02b20102b0f8ae9205a20703bbafd6038301268bb5d6038201268bb5d40a8d01268bb5d607ab25149c88e8cab08102e9e101149c93c382808102e9e001149c978be9f08102e9df0102d6c6e5f987f08102e9de1502e882b0132701a2b191ffe08102e9a20101a2b28499dc8102e9a10101a2b2aaa2b08102e9a00101a2b39cbcac8102e99f01149c9f8fd3cc8102e99e1503bafc82041c0008f31b0008d84908088f060208891c149bfe8e92e08102e7e701149c88e8cab08102e7e601149c8cb1b2a08102e7e501149c93c382808102e7e401149c978be9f08102e7e301149c9ec3c2a48102e7e201149c9f8fd3cc8102e7e10102d6c6e5f987f08102e7e0022ca680070203bafc82020e0fdf940d0202d6c685cb93a08102e7cc013082ddafadfef08102e7cb0c4c8ef7e786
            else
              if index < 42 then
                0x1a2b3c9baf88102f4900204aa0294011996149402149c9ec3c2a48102f48b01199802b201199614900101ace0148f020e02ae01360cff0202d6c6e5f987f08102f4831d04f1f5ac09980103bb989c09970640dd8009910104f1f5ac0990032caaf4098d0103bb989c098c0c0aefefa1d08102f3ce010aeffd8dc08102f3cd0101a2b3efc3cc8102f3cc030403f1020aeff9d2c48102f3c70101a2b28499dc8102f3c60101a2b28b8fd48102f3c501149c89b4dbd88102f3c4010001cf0101fdb013c9020008f201360d880208dc9001e40600019c0e0aeffd8dc08102f3a90101a2b2b198a88102f3a8020008d8040008d40102900cf9020008d1060008cb010cd40cf3031dde8e86ffcc8102f39502360cf5040011070008ba010284138e010cd4138d0702840ce51324ea018f0101fdb012f20200089a01360d8d0201fdb012ed0200058401360d920202f21901000892012fae180153a8058d01059cf40d91020ffc160102058b0102900d90050208850102900d900202900d960303c8f5b8d268020807fd010cd40d950202900d96030cd40d94050cd40d91120cd40d82080007d90703c8f687b038022407cf042cabaa270103bb9a9c290103bb9b92129f01268aa4b20cf4020007c70103bb9a9c260103bb9a9c07c501268aa4b20d810203bb9a9c07c20103f8a6eecfd2b08102f28f0246e2a7e5a0a2d08102f28d011fc4d4a01293011fc4d4a012920703bb9a9c1101268a9fae1a01268a9fac07b401268aa49812880103c8f4ba980cfb0724ea1c03268a9fae110103c8f4ba980cf4060fdf9411f610268aa49811e60103c8f4ba980ce40200078e01360bed0102900ceb0303bafca0061e08dc9058010006e92d11d984b411920301c29b99e0118f176010f8090010ef0403e010eb010010ea040aefefa1d08102f0df010aeff9d2c48102f0de010aeffd8dc08102f0dd010af087beb48102f0dc0101a2b3efc3cc8102f0db0204b4f63e012396bc7f04149c89dae4ac8102f0d40d09c1f2c7e2ebb610ce02149c889cb9888102f0c50e028ea9cbba5304028ea9cbba500302d6c5a8e686c08102f0b00718cede98500b028ea9cbb4450440dfa001dc07149c97fe83ec8102f093022cad9405c204149c97fe83ec8102f08d1040dfa001c80104f282bc01d1072cad9405a60103bba5ac05a50405aa840ff70a0005971b01a2b195badc8102efcb0101a2b1bbc3b08102efca0101a2b39ff7a88102efc90101a2b3c5fffc8102efc801149ca2d8bbbc8102efc70802d6c6f9d4c482910fc6070001ec0701a2b1e1cc848102efb10101a2b39ff7a88102efb001149ca2d8bbbc8102efaf02149c90a0a2e48102efad0403bba8960fb005347a0101fe01b9020bd603ad0502d6c790e2e6b08102ef9c012ca6980fa20f3402d4010cce0f920101fc
              else
                0x908102f8cf030581ae0805268bd78018cf1602d6c4cfc9e1d08102f8b1096018b00f0581ac01040bd216180586f01885010581ac1d03601881010581ac13060581ac040851e017f2096017e90103e017e8094c8ef7e78680170109c1eefae6fc80310309c1eefae6fc802f0350f0010209c1eefae6fc802c0250f0030503bffe98480103bafc80470105829801043082ceefc7fff08102f7c10202d6c4ec90a0d08102f7bf0102d6c4efd988c08102f7be0102d6c4f3a1f0b08102f7bd0102d6c4fab3c0908102f7bc013082ceefc7fff08102f7bb022ca68036012cf6f062012ca680610103bafc80750250f00e0300680209c1eefae6fc80150200640100630d0582980104058298010303bafc800c0203bffe981a0103bafc80190103bffe98220103bafc8021010582985a01005903058298010450f0020803bafc80420250f00607058298010450f0050b50f0210a02d6c5acaeeeb08102f6e01003bafc84030603bafc80120205829801030582980301058298010505829807090582980b16029404c8010cd40bd5034fbca018050404bf010c0bd602029404bc010cd40bd40403c8e7f08401c50402d792bcc489cfad01fc023404b101029404b0010284168e010cd4168d0463f883ec8102f682010af08ba5d68102f6810263f883ec8102f5ff020cd40bdd0301a2b280dee08102f5fa0101a2b3c5fffc8102f5f901149c9bc6ebdc8102f5f8020002ae01029015fc0201a2b2f2f8dc8102f5f30101a2b39981b08102f5f201149c9bc6ebdc8102f5f1020002a702029401e9010002a401029015f2010cd415f104360be8093082e086f2a6c7c104850100048405149c99ceedc4e12a0604f680030403bafc8602051803f00903bbadb403e703028415c3010cd40bd60701f001b0010ce001af010001ea010001e9060aeff9a69e8102f5ab010af083d7928102f5aa010af087928e8102f5a90101a2b3c9baf88102f5a80363f8b0928102f5a5010af08ba5d68102f5a4020201d8010404c702360c93022ca6860b0301a2b3acaaa585070a02d6c691fda7bcf1020e0c9a15890b3082e0888af68eb50c0102d6c69cd786c2b101ae0200039c1101a2b3b6da9dd914ea01149c99d094e7b914e905149c99d0a3d4dd450102d6c69cd795b3b10194013082e0888bfbd0e10a8d060e02fd01360c88124c8ef7bae1fc01074c8ef7bae1fc010309c1eef7ac8bd0010817d603b80305ac8029014c8ef7bbb7f802d401588402d30157e062024c8ef7bbb7f809da0109c1eef7ac8bd00201588409d80205ac8009d604381c010c57010e02c6013802c5010009ce010009cd01360c830102900cb0030aefeef5aa8102f496010aeff9a69e8102f495010aeffce19a8102f494010af083d7928102f493010af087928e8102f492010af08ba5d68102f49101
        else
          if index < 47 then
            if index < 45 then
              if index < 44 then
                0xf087928e8102fddb0114b4d61de20101b6ec801de102361ddf0202901ddd02361ddb0102901dda0202901dd80202841dd6010cd41dd50603bbb1f41dcf0e2d87c81dc1012caf8c07910103bbb3841dbf02007a0100790309c1f2c7e2e0881db90202801db70301a1e08fa381f5a01db41051801da41102841d93010cd41d920363f8b0928102fd870163f9b5848102fd860163f9e6a08102fd85010af08ba5d68102fd84022ca686080c4c8f9f848bf01cfe014c8f9f848bf01cfd0109c1f2cf8aaddc1cfc012ca68029022ca6b2170103bafc86270301a1e08dbefdb3e01cf5012ca682190103bafc86290209c1f2c88efcb41cf10204f680050209c1f2cede87dc1ced0109c1f2cbc9f89c1cec0101a1e08d9bff8fd01ceb0401a1e08cf5f8a6e01ce71103bafc860e0201a1e08dbefdb3e01cd40f02841cc5010cd41cc41a03bb96c405fa020589c794bbfc0a850304f7861ca5020189ac018f1a2396a0420e4c8f9ea5f38005cb024c8f9ea5f3b01bf91501a1e08edaab83c01be4162caaf8059e022caba81bcc026c11820101a1e08cf2bdd1b01bc90b049010f8110589c3d9a08012c60346ebe3b7e7a7e4e110d41807ddf3c2c102fb8a0163f9b9fa8102fb890204f7ae08a50101fc5d0201a2b3c2c5808102fb840101fe390101fc76010bd601ce020aeff9d2c48102faff0101a2b28499dc8102fafe012caac41b85010bd601d702149c90a0a2e48102fafa0450f001db0202d6c5a8e686c08102faf407002102001f01301af2060582d401ca0a04f6fa0883012cacf40891010bd601d5022caac407f1042efc08fa0103c8fd88d401d20203bba484088a0150f001d1032caba808af082caac41acb1103c8fdb6900cce013082e7dcc7de87f5010501a2b28499dc8102faac0101a2b39cbcac8102faab01149c9f8fd3cc8102faaa0709c1f2c7e2eba81aab1201a2b2aaa2b08102fa910101a2b39cbcac8102fa900101a2b3ec88d08102fa8f0101a2b3efc3cc8102fa8e01149c9f8fd3cc8102fa8d0202d6c6c0dcedc3b110012ca680090a3082e48ad2f491dd03190582c803bd0302d6c6cbb6e48ba103ba0302d6c6cbb7eae3b30e013082e595efe5ac9d0f1851e019d0043082e88cf3ba97f90103058a94059206149bfe8e92e08102f9bb01149c88e8cab08102f9ba01149c8cb1b2a08102f9b901149c978be9f08102f9b801149c9ad4d1e08102f9b701149c9ec3c2a48102f9b601149c9f8fd3cc8102f9b50102d6c6e5f987f08102f9b40200360500310151e019b41703bb96ac199d0103bba48406e60f149c8691fcbc8102f9850102d6c7f190db808102f9840245c0198907268b879006de030581ac1b020bd277070bd2700b1818ec016018eb0150d4630101a1e08fccc69de018e90c1bddccd818dd020581ac170446e2b7ded0bb
              else
                0xb80103bbbdd021b7024c8f9ea5f298130109c1f2c7e2d8b2150301a2b28b8fd4810381a802001d0102d6c4c8b891f0810381a50102d6ffd3c021ad0149ea8021ac0400150101a1e08d98c6c08021a70a149c90ecb48c810381940201a1e08cf2bbde80219b0a03bbbdd021910209c6fc8bbbfcc0400101a1e08d98c6c080218e0201a2ac9becdbf7e0218c0101a1e08cf2bbe3d05d0216dfc0aac8e398803d0316dfc0aac8e3988401a10401a2b1f9e8e8810380f90101a2b287d4d8810380f801149c89dae4ac810380f70201a2b1fda3e4810380f50102fd8a97f010d90738a020f60400420101a2ac9be9f6c3d2220100400101a1e08d98c5a2c020ef0116dfc0ae91e0f9a020ee031dddf2bad9def120eb0102d790c5e49ee5810bd90101a1e08d98c5a2c020e90116dfc0ae91e0f9a020e80201a1e08cf38dc7e020e60343c020e30146ebf68885ebc3f517e10c149bfca9dee8810380cd01149bfff2c6d8810380cc01149c87f6b0b4810380cb01149c889cb988810380ca01149c898ed384810380c901149c89dae4ac810380c80102d6c4cfc9e1d0810380c707149c90ecb48c810380c00209c1f2c7e2dcc02d024c8efaa2d4e020c40416dfc0aaced7adb020c0011c88fc8020bf0616dfc0ae91e0f9a020ba0601a2b2ccf088810380ab01149c90ecb48c810380aa0209c1f2c7e2dcc0310e149c8fae88e88103809a01149c8ffa9a90810380990102d6c5acaeeeb0810380982316e98299c08f98840b1a03bb90d01fe401268cf0801fe30503bafc8401e6010c1fdc020c1fda0203bafc8401e1020c1fd601361fd50307de82f3a102ffca0207de82f3a102ffc8020404be021c09c10503bb9cd615c1033803820102901fc30203bb96a0099201268ab5b01fc00d001fb305001fae0f04f6f808f0012caba409e9033001b701029401bc01029402d7010008e9010cd41f97023402d301029402d20102841f93010cd41f920802d6c5bef8e4d6d108db02268a888008d90c01a1e08d98c5efb008cd134c8f9ea6848001850903bbbdd07c0703c19ab002970209c1f2c8bb8980790709c1eef7b181d604090589c3d9d8c408ad134c8f9fabdbac01f2010cd41eb3020cd41eb1070ce04c010007fa0157e01ea80303c8e7f0b45d0102841ea4054cbdd0eca5a00cf3024c8fa0e0f5d01e9d0109c1f2dfffdb841e9c0a01f02e010ce033012eb2c6b28401cd010ce001cd010007df010bf41e8d0157e01e8c0301f0250101fc2a010ce0290101fc01c401029401c3010ce001c2010007d4010007d3010bf41e81010cd41e800157e01dff0407ddedfde102fdf30107ddf2f3e102fdf20107de82f3a102fdf10163f98dd48102fdf0020589c79fa7d001b4020589c79ff4c0160209c1f2cb9e87e001b00202d6c4ba94f2b08102fde80b0c1de5020a
            else
              if index < 46 then
                0x9c85c5eb94810384c601149c8cd7baf4810384c50102d6c794abcea0810384c40d2d8024c0113024af01268acfa025022cace024ac0103bba0b0140203bba3b024a901268ae28024a801268acfa2080100170103c8f7b7a622023024a30101f024a20403c8f7b7a6200803bba3b0249608268ae280248e021c89ccf022cb0102b4b1c49822cc0702b4b1b880248302268ae28024820103c8f8bea024810901a1e08d98c6c08023f80116dfc0ae91e0f9a023f7021dddffe3e08c810383ec0103f8a7cefdc780810383eb0201a2b2a3acb8810383e90101a2b2adddac810383e801149c8da3cc9c810383e7024ee02c0104f680520202e38cb02001268ae7d0010403c8f8e08001051dde81aabbdda123e10103bba4c005011dde8c89b39ba123df012ca68228010064032ca6801a0203bafc882206149bfccfe7bc810383c901149c8098cfac810383c801149c8be5a0f8810383c701149c8cd7baf4810383c601149c8da3cc9c810383c50102d6c4fdfca880810383c403268ae7d00107149c90ecb48c810383ba0204f680300602d6c3d69e95f0810383b20102d6c5acaeeeb0810383b10316dfc0ae91e0f9a023b7021dde81d0c1a7c123b50103bba4c007011dde8cafb8e5c123b30703bba4c0020503c8f8e080010403c8f8e0800205149c8fae88e88103839501149c90a0a2e4810383940102d6c5acaeeeb0810383930301a1e08cf2bdec80239902040207268ae7d0050203bafc84050103ccb3dc840c0103bafc840d0203c8f8e080010203ccb3dc840a0103bafc84090203c8f8e0800a0d01a1e08cf2bdec8022f8052cf9f40393034f8022f0027992f2c10382e5010ba6e0f7a10382e4022cfbe4038b032eb2f4d98022e8022cfbe6640309c1f2c7e2d3c07b022caf8022e10263f7fa80810382d6010ff9bdd88a810382d50209c6fc8efbf0fa58024c8f9ea5f194018c020581d802f8021802f60103c0a88002f5030589c7a49cf422d203139022ce01149c8ba2c3d3d122ce0109c1f2cb9dd7b022cd0c09c1f2cb9df1d022c1030ff9c6c7a6a522be020022bc010ff9ca82fc9502da0101eec28887cde502d90303c0a8882b0303bbbdd022b40626b5d2f002cd070589c7a49cf422a7014c8f9ed29b8022a60307ddf8b8c103829a0163f8b588810382990b0aeff9feea8103828e030589c7a49cf42294024c8f9ed29b80229202149c90aba1e9c502af070af080f4e2810382800601a1e08d98f1c884130203c09d8402a0034ef421fe0104f7b421fd0201eec1cedbdc810381f20216e9829d8cbdada43c0103ccba9aa863042caf8021f40d01a1e08d98c6c08021e70201eec1cedbdc810381dc0e01a2b2d0ab84810381ce011dddffe3e08c810381cd0d02d6c6dee7b890810381c00103ccbfdef401b6030201e3050401de082ca9b021
              else
                0xa6dbb2c10386e3010ba0080209c1f2cb9df1d026e9020589c79fa6b403f2024c8f9ea5f49403f00109c1f2c7e2ea8003ef020589c79fa6c426e2014c8f9ea5f58026e10263f7cdda810386d6010af084afde810386d503058d908796cc09014c8f9ea5f19403e5032eb2f48aa026d70263f988de810386cc014efe018f0104f78001d70301eec1debde9cd03da011dde818f87ffe503d9030ff9c69af58526cc020026ca012395fc26c80102bbdab026c7010c03d10101a1e08cf2bbde8026c60103bbcb960d0202d6c4c1f3d4ebf109023082c885bbc8e2fb0b0f01f026b201028fa8e026b1011593848026b00116c026af043082c8859fbf8cc1020402daba8c8026a6013082c8889299e5b126a5041593d2e023c00101e8a0908023c001019dc026a0014fd801034fd8010707ddf3c2c103868c0163f888e28103868b0201f019010ba21d0363f8b588810386850200268c011c89cae0268a040ba02687074c8f9ed29b8026800e0af080f4e2810385e902149c9ec3c2a4810385e70109c1f2cb9de6a402f90101a1e08d98c5a284430209c1f2c7e2df8402f6030589c79fa6f425e90263f9b9fa810385de0101a2b3dc80b6a125e602149c9ef68eeda125e40102d6c6dff1bddfa125e30301a2b3efc3cc810385d7030af08cc9d88105fe0101a2b3dcfb94a125db0109c1f2cb9df1d025db0201f025d901149c9f839083e105f90602d6c6e0fee38b8105f30202d6c6e0feecf78105f1060aeff9d2c4810385c1010af087beb4810385c0010af08af9b0810385bf0101a2b3efc3cc810385be034ee0110204f682090100420101a1e08d98c6c08025c0024ee014021dddebed9c90810385b3011dddffe3e08c810385b20103f8a58a9bdab0810385b10201a1e08d98c6c08025b80201a2b3dfc4f39109aa0101eec1cba0e0810385ac011dddffe3e08c810385ab0b02d6c6dee7b890810385a00103f8a7cbb4df908103859f0103bafc8c2102149c9ec3c2a48103859c011dde91a9dee88103859b0503f8a79d8298e0810385960103f8a79d8298e0810385950146e2aceee3fbf0810385940103bafc8e0e0116e9829d8986e3c8150201a1e08cf2bd9da025990301a1e08cf2bd9da025960116dfc0aac8eecec025950816e98299c099f2a8070101a1e08cf2bda6ac01930116dfc0aac8edf1b6028a0116dfc0aac8edf2a001910116dfc0ae91dc82f001900416e98299c09b9cf8010416dfc0aac8ef9cf001880409c1f2c7e2f5d024fd020af085a4f8bd1184010af086a9d3fd118a0101a2b390ccd3af118f023024f70101f024f6012cac98450103bba0b04407003d070aefeec984810384dd010aeffcb4f4810384dc010af086e5e8810384db010af087beb4810384da0101a2b3a3b2a4810384d90204f7a4300501a1e08cf2bd9da024db0c14
          else
            if index < 49 then
              if index < 48 then
                0x8a970102d6c5dae1b4e081038a960204bfee802a9e014ee02a9d01149c9bc6ebdc81038a92020bd00b020ba029124ee21e0303f8a7cefdc780810389f90f3082dddde0c5a0810389ea0356e0050b04f684030733f4c48029df0109ec8029de0904f6866702149c8fd491bc810389c901149c939cf9ac810389c801149c96e5e19c810389c701149c9afadab4810389c60102d6c6b7c6c1c0810389c52a1ea0ae370833f4c480299d0109ec80299c1c04e18ac08029800158cc8028ff1701f209880101f028e6010ba628e50362b8b10388d90162baa10388d80107cee3f10388d7023001e3013005e90101f205e80307cee3f10388d00204f6b00a0203bb889801df0103bb889808f5012689a7a208f40307cee3f10388c70203c8ed8bc628ce022689ab8001d6012dc405d70103c8ed96e808eb0c0aeff4a4ccc105ca010aeff4a1efe108de04019c8ee8805f054c8f9fabace001be0111d99aa005bf0109c1f2d298e1c008d30b2689ab8001b10107d205b2012dc405b1012689ab8208c50103c8ed96e808c4010ba408c3012689a2f408de020589c79fa6d005ab010589c79fa6f4289e014c8f9ea5f390289d022ca68001a0012ca68001a40103bbbfc001ac011dde84b1e6f0e1019d0101a2b1d8fb94a101a10103bbbfc008b701149c84e58caae1019f01268cf080289404602890010aeff5d7fec101990102b6e7e008af0118a2c8d0288d050057012688d480018c012688d480019001268b8f8001980103c98fa0800197022689a2e008a301268b8f8008a20246e295b085cdba8108a00103c8ffefa027fe050427f9010c27f801040e0204f6e008960104f78427f4012caba027f30202d6c48da29494a10892013082c2a9dbf6ae81089103363c0204f790088c012cad9027ea0202e885d004f40102e38fd00888011c89f6ba18900138a027e50602d6c48da285d48127df033082c2a9ed9fd58127dc0b3082c2a9d4fdaca127d1056027cc0103e027cb01149c84e586bed127ca0102d6c48da3e3ec8127c902268af8c027c70101a03d080035073082c2a9dccc998506b2013082c2a9dcf8bf8906d90f02d6c48da1ad888127a70102d6c48da1d9ae8127a6013082c2a9ed9fd58127a50201a1e08cc9faf2802d0301a1e08cf3bec2802a030290020603c8f18da027970202d6c48da28f9ea107b60102d6c48da2bbc4a107b5013082c2a9d1c2b0a127930102d6c48da29494a107b30102d6c48da2c0baa107b2063082c2a9dbf6ae8107ac013082c2a9dfb1aa8107ab0607cec5f10386fb0107ced1910386fa0107cee3f10386f901538981810386f80203bb8898048b012689a7a026fe023004880234079b0101f026f90203bb88980798022689a7ae0796020ba407940103c8ed80a803fe012eb2f48aa026f10201f20790010ba626ee020b
              else
                0x2eb501002eb4110aeffcb4f481038e99010aefffeff081038e98010af087928e81038e97010af087eada81038e960101a2b3a3b2a481038e95024c8f9e9c83a40dd4012ca6bc0dd3014c8f9dc8ac900801149c90ecb48c81038e90080183b07c0b149c8487bff081038dfd0114a198cbd9b481038dfc01149c8fae88e881038dfb01149c90ecb48c81038dfa0102d6c5acaeeeb081038df9020498c0a00de60109c1f2c7e7bc800de50c09c1f2c0c0a298090c01a1e08ca2edffa0050a16dfc0a390ff84a0010516dfc0a390ff84a0010802d02dd10101fc2dcf0107e1b6dfc90fd60163f8cfade5040502d6c590c694cfa7050b01f0050601a2b2c3b183c108020ba206014ee60e060c060b63f8cfaf912da40202d791ade788b4851bc01204bfee802d90014ee02d8f010ba00402019004a00e30030907ddedaf81038ceb0107ddfcdfe1038cea0107ddfdfda1038ce90163f8e1ae81038ce8020f802cf001002cef0646ebe798fcac99810205149c8cdf848b952ce20363f8b09281038cd7010aeffdb9e681038cd60201a2b2ae95ede12cde01149c8cdbf59da12cdd0363f8b09281038cd0010aeffdb9e681038ccf020ffd8be5beb10cf70105f186802cd6014c8fa0afd0802cd50109c1f2dcc49c802cd416040a041dc4802cba010289e4802cb90246e2aab4bcaff1810db70102d79186a5c7d6e104aa01308c8fd9b285b7dd04aa04308c8fd9bff1a89904b0040aefedc49281038ca3010aeff0ff8e81038ca2010aeffce19a81038ca1010aeffdb9e681038ca00101a2b2b198a881038c9f020af08ba5d681038c9d0501a2b3fb96f6812ca20501a2b3c5fffc81038c930101a2b3ec88d081038c9201149ca2d8bbbc81038c910301a2b3fba0e2812c980102d6c7929ca1f6e123aa043082ecdd95a488d523a90301a2b3c5fffc81038c860101a2b495cca081038c8501149ca2d8bbbc81038c840b01a2b3c5fffc81038bf901149c9bc6ebdc81038bf81f002d060027064c8ef7bae084100101f411010c1c0202d6c7c2de94d081038bc90204132401a2b495cca081038ba3024ee00b0204f6860a1b02d6c5d3cfe58081038b840503f8a695b3adc081038aff183b88802af1010ba02af001149c94b59bfc81038ae50201f069010ba07a0201a2b2f2f8dc81038ae00101a2b2f6b3d881038adf01149c94b59bfc81038ade020589c3d9aba04708149c94b59bfc81038ad40214b3d03d14149c87f6b0b481038abe01149c939cf9ac81038abd01149c93c3828081038abc0102d6c5dae1b4e081038abb05149c91e8d2d6812ac00104ec94802abf0701a1e08ca2f098c0340a09ec802aae024ee02801004b024ee2018b0104f688018a04149c87f6b0b481038a9a01149c8f88809481038a9901149c939cf9ac81038a9801149c94b59bfc8103
            else
              if index < 50 then
                0x91c3d481010a018ee7810391e8010b8a81d10391e70207d3d8b309a10107cee28709a0015388eae109c3030b94ed0391e0010b89fd0391df0162bda10391de0204f6b202e60103c8ece7f00ae901000aed0103f8a5ccb49cf1a131e2012cb2d4030609ec8008f1013082ccaef7a5968131db034c8ef7c59b9c049f014c8ef7c4cfa4049e0158cc8008eb0102d6c4e8f2c1a08131d5012cb298010606e2a00ed90101f031cd0101f60902069dac8031ca0c30080101f2080101f228010ba62902300e0204fcb036030017010ba626024fd81d0230090804face130604fed00d012cd6e80c050589c3dac8f603eb010589c3dac9c403d40109ec8008ae01149c8be99efbe13198033082ccaef7a5968131950a58cc8008a00709c1eef889dae803bd08538a9ec10390f2032eb2f3f7a00aff010589c79e9ec20b83010589c79ff4a20eeb0601a2b285fc84e1088702019001ed0105d001ec01360a082d8001e30907dde2a5c10390d20107dde79bc10390d10107ddf2f3e10390d00163f888e2810390cf0301a024013b888030d5010ba030d401149c90d6b7ede130d30102d6c5a6cbfbd08130d20834a1eda00dd40202d6c5addde8f48130c80e07ddf79b810390b00107ddfdfda10390af0163f8e1ae810390ae0203c8e7f0842b023601b0030af08ba5d6810390a7020af08ba5d6810390a50204490206e2a030ab0101f00902382301006101029001a2023b888030a4010ba030a3010290019e0804ec9480309a0109c1eef7ac8cda01870533f4c48030940109ec80309309149c9ec3c2a4810390800101fa960185010fc0800184023601820701a2b3efc3cc81038ff501149c9f8fd3cc81038ff4024c8fa0afd7902ffb013ad4048a0104bfee802ffa0330b9c8802ff7142ce0c02fe2013ac006f70102d6c78d99fec081038fd7021ea3a003f30101fc0a010bd60d0209c1f2dcc4c8a81faf010397c403f5011dc4802fd9011e9e8006ed0a028fc8d003e8041846053b88802fc5010ba02fc401149c94b59bfc81038fb9020ba0230203daf2280c149c87f6b0b481038fa901149c93e98ad481038fa801149c94b59bfc81038fa70102d6c5dae1b4e081038fa60204bfee802fae014ee02fad0a3082de8c938bd081038f990604f684030733f4c4802f960109ec802f950b04e18ac0802f8a0b2689a39006940203bb87ac2e022689a39221010001a70103c8ece7f6068e0201eec1baec80b112ce0101eec1baf5ecb112dc011dddfde3aefbc112df1863f8ab9c81038ed3010aeffdb9e681038ed20303c8ece7f605ee02649eb5eed10ef7020aeffcbbb2d12ed50101a2b2a4bac1f12ed204538a9ec1038ec6020ff9caebae81038ec4041dde86a99ec481038ec0060493c8802ec401002ec30b0589c794eb961a020af086feaa8d10ec010493c880
              else
                if index < 51 then
                  0x88800701268a88800401268a88800a0103c8f2f9c00d0a24886f07268a8880020103c8f2f9c0060201ebdc9f800194020ba02903019201920203c8f2f9c0010203c8f2f9c0010203bafcb20106268a888001064ee001b50204f6f8291124883b04028fb69402f90123d826034802f5010682260d01eeeec794a191018c0104f68601e0022caac02617300c1003bb96a0080103bb96a00401268a88800d12268a88800a0b03c8f2f9c0050103c8f2f9c0030103c8f2f9c0040103c8f2f9c0040603c8f2f9c0030103c8f2f9c0031011d8e0d27e0103bb96a0050203c8f2f9c6080b03bb96a01a0a01c29881f0661203bb96a054011de2f7e989c9c511011de2f7e989c9c52b0302bbdcaa4e011de2f7ecc4b1d5271b0380c3f1ea080f01e8a0e8cc01a9252ca6a0050103f8efb5d8dfb991470104f6802b0104f680610104f684770203bff2f8140103bafcf8040103bff2f8180104f680110104f680160203bff2f8500104f6804f0104f68065022ca6a009012ca6a00e012ca6a01a012ca6a0120103bafcf81f0103f8efb5d8b1a9810a0703bff2f812010581a04d0103bff2f85f032cf5820b0103bff2f80e0104f680480103bff2fc5a0d03bff2f82d0104f68043032ca6a004012ca6a0050103bafcf805060581a030042ca6a0070b03bafcf8010303bafcf8010203bafcf8030103bafcf8040103bafcf8020403bafcf801042ca6a0070604f684210203bafcf8010203bafcf8040103bafcf8040103bafcf8050103bafcf8030703bafcf8010204f680070303bafcf8010603bafcf8091204cf498b0204f6b209012ca89003e1031aa10395c7011aa30395c60101b4890395c5020b8ee6a9029302018ee7810395c102382c0b03bafcba1d0102906e1e0001960801fc080605d0039d1738a0038605386b0b000c810202900406029001020290010302900501029002010c9805080c980207000be3264c8f9dd0888034a5050002ad024ee00218000b9e020290020503c8e7f0800a020c98040653a001070192d1908fb10b880d0aeff1be90a10afb0101986e010e0a01361b0a001007360f1779bfb8a5460179bfb8a510010baa9dc6b17401000acd122ca6800abb01149c80c6b1d6f713d80602d6c3d7e7f6fa810ab4090baa9dc6b16f010380500110f04f2504f7f8030e04f890010204f890010614e6de8009ee0304fac0010704fac0020504fac0010607dde8ece109d904149c80d192c08109d50101a2ac9bf0eb83f228b20f16e9829a8c95a08828a50a2ed8ff998009bb010ffd8ae9f6e10d0163f7a0bdf109b90105d032a108028423010cd4220446ebcce491c3d481020146ebcce491c3d4810203181a05360e0203f8f0f399d4ac8132890122ba8032880102b68a8032870102e2b08032860134040246ebcce491c3d481010746ebcce4
                else
                  0xc8f0040104f7b402f30205b28604be080001820101f1fabaf801f4050004b0050077010ba602d4014f8002ee030c980189023030060001c70600029106059bc604920818048a0b059bf6028a0227d9b0c003fd03059db003fa0553ae64064eec390b2ea98003e40202bbe7cc03e2064eec260203e08adeb003ae034eec210957b0740105a6e8730c02e5f4c467060c03bb082fa803b301059bc671020ba603b00602c8b403aa010019012ea98003a80c0ba6039c0204f7b402ab0d0ba6038d060ba603870a4bfef0030e06ae8602ef010590a410025402ec01038002eb0e0ba602dd014f8002dc0336040702c8ba301d01f1fabe8a7b0116c6d7e0e802b31732061d1fc4d4b0600902c8ba260f3ad001e70600181b04978eedc7c46c060397ae01c01308801d3114b3d07c1603cb87e0060d4f8003044f8002074f80040804f6f8010304f6f801034f80030d4f8006014f800b014f80070104f6f80e0f4f80060804f6f8010204f6f8010c04f6f80a130ffcfcc6b5c106c60104f6b208012ca89014020192cfd9ed8106c2010ffcfccbacf506c10246ebb88bb4bdfce1060301eeeec7c0cb8106bc0203bb8ee006ba0b01eeeec7c0cb8106af011de2f7ecc4d1d106ae020ffcfcda8dfd06ac0103f8efb5b2a5fae163030ffcfcc6c0ed06a8010ffcfcc6b5fd06a70101eeeec794a1a106a60204f6b2080101eeeec8f1ddb106a30131bc1b0701eeeec8f6d081069b0101eeeec8f1dcd1069a0101eeeec8f1dd810699011de2f7fab094d1069801600697016001910103e00695011de2f7e989bf910694152ca890020104f6800f022ca89009012ca98005fb0704f6800f0203bb8898030403bb8898090101f005ed0a399801910103c8ed80a003022689db80018e032689a7a005012689a7a0020103c8ed80a0040503c8ed80a0010401eeeec7949c8105d20101eeeec794eb9105d10101eeeec794ebf105d0011de2f7e98e93b105cf0101eeeec7949ea105ce0101eeeec7949f8105cd011de2f7e989a8d105cc011de2f7e98ea9f105cb011de2f7e989cab105ca0103f8efb5b2a8cc8105c90e01eeeec7c0c98102d90201eeeec7c0cb8502af011de2f7ecc4c4cd02b10101eeeec7c0cb9102aa011de2f7ecc4c5c502eb02087f01187e0403f8efb5d8afeea302a60104f686040246ebb88bb184b89902a40c1de2f7e98997a5059f0208dc90420650d004010ba047070ba237014ee6430501f4050701f00e11300a1e4ee6141704f6a0010304f6a001074f800c0104f686040a0ba0360204f6f8340200140c04f6ee0a1501c4019c080ba8730a2caac009012caac0030103bb96a011012ca68c330204f68c03ea0a04f68410012ca68e10012ca68c2c0103bafcb62f0211d8e0d21c0103c8f2f9c6030603bb96a015132ca68c190103bafcb61d02268a
      else
        if index < 61 then
          if index < 56 then
            if index < 54 then
              if index < 53 then
                0x4c8eff89a4810e0109c1efcab3a081171801a1dfe5cacd8881010c05b2fa5e0303e690081009c1efcab3a0810b010290050b029006070c9803010c98010509c1efcab3a291160109c1efcab3a081150101a1dfe5cacd88811b01029013140c9804010c9801080009010c980c0209c1efcab3a081020101a1dfe5cacd8881020701a1dfe5cacd888101050c980e0401a1dfe5cacd8881010401a1dfe5cacd8881010301a1dfe5cacd8881010d300ec8027949ce023607f60203b1d807f4010bd2070103f1ca07ef076007eb0103e007ea0103bff3f60a0203c1dea007e7042d96c007e30103c1dea007e201158ee9c001da060388aedef0ac06f80101e7f4c29001d4010fb2a0320103ccb2ed8031051aded007d3013013021af5c007d00101f0d89007cf013007ce0101f007cd0130110205829823022cf9ae21012cf9a2150103c08ca6480c02b68a8007ba0103c2fbe007b90822ba8007b1012dad8007b00703ccb2ecf42b0420ac96c007a50120d996c007a40102eb96bfa007a30122ba8007a20102b68a8007a1022dad80079f0103c2fbe0079e010c1a021bd7e080079b0126d2be80079a013617021bd7e08007970136150202e2b08007940103c3cac007930624d8cfd480078d0124ff89c480078c0528c6ede005ef0e028477010cd4019a0301cabfebb6060201efb8e006f20328b4988006ef030bd6100253a406ea010bd61e0216e6b9dbe60a0202a1f2d001b10116b6a19001c20128e0be8006e3020588e006e10303e3e1bfa006de0305a9b202db012f889406d8013006d9014b8b8802af012fbb8801c1040586f006d3042d96c006cf0103d4dea49404d60418019e0105d001a7012cf59609022d96c006c6040586f006c2012eeca8019f0808a880c006b90108d58be006b8012cf9a0010550f003072cf9a001052ddab006a6012de68006a5012dfcc006a40103c9938006a3012eb78006a2012ecdf006a10103ce988006a00105829804022dad80069d032cf9a0010438a006960103c08ca003022dad8006930303c08ca0010e018cac8212020b8eb3c7a6040b04f686031a029ac1eb86090b53d405cf010592b602a20603cbd3dc029b06300f0101f0200409c20a0338e2190405929c05b60126fef8a005b50301f284b4ca05b1010ba21c014ee6200601f009020390f28005a80b3ad0180916caecc8e005930b04f6a001070c1d0130670230080101f002bd0201f20b0112cf8ca802ba010ba602d7020ae8a204f7050ae8a40298015fffc004f102300f0101f2470101f20293010ba602e4020001b607305f020fdea204e102003c0101f002f50207d201a80157820281032ddaa401a4040001a9010ba604d3022de6b81a0103c6da88190100019b010ba604ce014f8004cd0353a20196010590a604c9020ba602f60253a004c50402be
              else
                0xa006b00303c8e882e006ad012eb2c9fda006ac081cf0b4f88403e51404ad88c1d98006900104dbbb8894a0068f0404ad88c2f6c0068b013cf69fa3dba0068a033408112d8005f60102bb8005f53703bb80c103013605bc033605b9022688eea10191010589c4bbd9ff018e0f2cfbe425012cfbe86f04028405a2010cd405a10209c1efcab3f58136090cd405960e03c0a88c53030cd405850157e00584094c8eff89afd90c2409c1efcab3f7a9120101a1dfe5cad2b48f11130581d805190bf404aa0157e004a9042688d8c404a5010bd60c0203e49c02b90251e004a00101a1dfe5cacd888101020589c3ea9ec402d90101a1dfe5cacd8881020523dbfbeed80497014c8eff89a481030109c1efcab3a081040501a1dfe5cacd8881010301a1dfe5cacd888101044c8eff89a4811a0f0581ac01040581ac01080bd208014c8eff89a481030401a1dfe5cacd8881010409c1efcab3a081020509c1efcab3a081030101a1dfe5cacd8881050909c1efcab3a081020350f0050101a1dfe5cacd8881010501a1dfe5cacd8881010409c1efcab3f0f1070109c1efcab3a081060109c1efcab3f0f10c0109c1efcab3a0810b0101a1dfe5cacd8881110150f0020350f0060e2eb2c7e4b003b30150f004012eb2c886c003b10105829803012eb2c8c18003af0305829801060e09013601ce0204370501fdb001b9020001b1013601fd022eb2d1b9c1180f0380c3bcb0019f0327caec98ac019c070589ffd891a10195013b9cb9a001940105b188f8bc0193014c8eff89a4810401062b042688db94018d0103c8e899ac018c062eb2c8ce9402f0060589c4bbd88106070e020119a7cd848402e2021801c801028c01c70101a1dfe5cacd888101040589c4bbd88f0d010589c4bbd8810c014c8eff89a4812d010e0a0b0402cc01028002cb0601fc02063408056201b0041801a9010bd00201028c01a7050bd002074c8eff89a481040501a1dfe5cacd8881010401fc030101a1dfe5cacd8881010301a1dfe5cacd8881010301a1dfe5cacd888101040c9a029402340c013ad00d0157d25f0100070105aa88600201a1dfe5cacd88810102059bfe01f10355d402870201fc03040190018e010cbc018d0218018d01028c018c01040d04180188011801890160018b01028c018501028c0186010c8c018801588001f20105abc401f10105abf401f00201907f010cbc7e0a09c1efcab3a081040101a1dfe5cacd8881040701a1dfe5cadce795030101a1dfe5cacd888102010fdf9401040589c4bbd88104074c8eff89a481040a03e690040901a001ba0104140209c1efcab3a081040501a1dfe5cacd8881010301a1dfe5cacd8881010405ad883a0301a1dfe5cacd8881010501a1dfe5cacd8881020101a1dfe5cacd888103074c8eff89a481030a4c8eff89a4810b01
            else
              if index < 55 then
                0xdc8004d40901a1e4ef8eb9a6ab0a1103c8ecf1d607040f8412104ee604140ba216042eb2f4e9d20c022eb2f4e9d210054ee610044ee60d132ca6a45d042688eea11a012ca680098008000eb70127caec8cd00eb5013da4d1dbb6d40cc9054ee6060304df83efcdb40cd70803bafda4070201a1dfe5cacd88810206300e9d0101f00e9c010589c3e8e7a6090203c8e897b00e990101a1dfe5cacd888101042eb2c991900ac30703bafc800a022688d480190203c8e7f08618024c8eff89a48108c8014c92c7f1b5e108c7042eb2c8c3d001030589c3ea908002052eb2c8c3d0010403c8e7f0860a060589c3ea9080010a2ca6f908a7012ca89402b50103bb898408a4022ca6800802001a012688d48620020589eac4fcd101f4010589eac580b101f3014c92c7f6cdc101f2024cb6a3ecf1a101f0014cb6a3ed87e101ef0109c5eea0b2c3a101ee124c92c7f695a101dc014c92c7f6abe101db0109c29dfdaa9da101da0509c6cb85e8bfc101d50109c6cb85e9dd8101d40101a2a1e5b18fba8101d30503c8e7f0a0010303c8e7f0a0021409c29dfcfaa7e10e114cabc9bac9f107cf0101f00d8e0c03cba580b9020103bb88d407c10203bafdb40cff022eb68cb78d07bd074c92c7f6b78107b60109c29dfda8f4c107b50303bb88e007b20103bb88e001c1012689abe007b0022688dd800cee042689a4f0100502800d1201f00cd30103c8e7fd900cd20c19a7d1d7c011130589eac4b5bf01a00d0589eac4b5b106e61605d00c9001040e022eb2c9a3a00c8d011a14053617052eb2ca858408f4212eb68cb6c506a10505d0069c180589eac4b58106840e2689abe005f60203bafd840bb4012688dd800bb304000baf1803bafcd806810e2eb2c7abe00b89040380c3bbf005c4022eb2c7abe00b830327caec968005bf1003c8e882e00af00103c8ecf9e80286012eb2f3daec028e032688d7c205e70309c489ecb6a7d7052603c8e8b1d00ac2062eb2cacc800abc080589c48081a00ab4041593e0940ab00603c8e8a6b00aaa012eb2cacc800aa90407c00aa5081076013c751e09c4e6d1c4a597020e2eb2cacc8009f00f2eb2cacc8009e13d04ad88c1efc009a40a2eb2cacc80099a102eb2c9fda0098a010589c48081a0098921248284a8ac3501248284a8ac350103d3ec9d98a0351302dc32092eb2cacc8008ca2f2eb2cacc80089b0d2d80088e01001b012d80088c0f188002bb0133f0080b019007f1012d8007f00f00029f1f019007c20105d007c10201fe018e023601ca0304018f022eb2c9a3a007b8011a01c01707c007a0012d80079f0101fe6d013601da0304750207c00798012d800797010e65013601b802340406047c021ccaac82f0078b0e0589c48081a006fd1000760d36019d172d8006c9012d8006c80b00460a36700304ad88c4f9
              else
                0x1504f68c0c052ca6b00e0103bafdf00e282ca7bc020703bb82f8041303bb85a0020303bb85a0020a0003d6010002c501058cc3f4d1f10ee601058cc3f4d5d10ee5014cb2f6aba3c10ee4030ab1f01f074ba2c980801ac40a52b498e0801aba0152b498e0801ab90108ddac89c4801ab80903c8e7f0b2010603bafc80029d014cba87ffc1a10ebe014cba87ffd7e10ebd0109c69fa686f5a10ebc035d80f0081204f6800b022688d4a0040304f680040203c8e7f0f8020703c8e7f0f802123605160001cc050ca00198150aafc001b20701a6f001ab1100019a014801993b38381906a39d868018d404268e900c2d52b498e08018a3181dc48005cf0f0c7d013607250057013ed6d48017d50105d78bde8017d42a4fba8017aa0105f6cae017a9030cd4260f36100355fd80d080179401098bdecff4801793183acc09ce013601c7100582d47d050056080bd601800218049d1401fc6a040bd81a010bd833010bd2640150f063030bd82e02019003fd0a019003f30e0bd61e0c0cbc019a0c50f00708019003c50156d001901156d0018c062da06d0455fd80d08015e70709ba9196a48015e0066cb386021201cbf405096ccbb001050cade001026ccbb0015e02902a10000a1b0c980d010c98060153a0121753a004050590a00106029021220c9804050c98111653a002040590a002050c98180d0c980b0d0c983f0155fd80d08013aa1d06efaeae80138d0c55fd80d08013811653a0030203c8e7f0b0250203c8ed80a0070103c8e7f080060103c8e7f0801c0203c8e7f080140253a0040303c8e7f0b01b020590a0010353a0060503c8e7f08009020590a001040590a003090590a0040b01f0018b022eb2c6fee71e0501a1dfde92f4e09901150c9801062ca7a40e0609c1eefae6fc8103093002ce0101f002cd012eb2d5f7a60f022688fbb002ca0209c1eefae6fc81010503c8e9fe8002c3012eb2d6fea002c20301a1dfde92f4d481010401a1dfde92f4d48101084c8ef7e78681260201a1dfde92f4d4a3310309c1eefae6fc872a022eb2d7a080020800410103c8e9dca0400101a1dfde92f4d4a11f0203c8ea83d004012eb2d7a080080c0589c4eee0a001030589c4eee0a001042eb2d7a08003010589c4eee0a0050c0589c4eee0a001030589c4eee0a001184ee601e4022eb2c6ff8101e10303c8e7fba701de0203c8e7fba533012eb2c6ff8532012eb2c6fef501da010589c3de97b501d90801a1dfde92f5a7a102090589c6e4b8e001050589c6e4b8e004010589c6e4b8e004164c8ef7e78f8101ac040be84d0155f056060bd015020be8490152904b0155f04f083650070290570750d008022eb2e7e7d8051f0e02350589c6b39cd8011053a0010453a001050290030453a001040290030a0c98020904f6a177014c92c7f1a0e9040f20b99b
          else
            if index < 58 then
              if index < 57 then
                0xa3220109c1ef9db4d483210101a1dfe1b5d3f087300250f003014c8efaf5dc810c0109c1ef9db4d481300209c1ef9db4d483090101a1dfe1b5d3f087310203c08ca0010303c08ca00104058298100203c3cac003ce102cf9a002052cf9a0050603c08ca001042cf9a0030403c08ca0010503c08ca0030912968b8d86170209c1ef9db4d4810106000f0109c1ef9db4d481020601ebf0bdadc0090209c1ef9db4d481020301a1dfe1b5d3f081010501a1dfe1b5d3f081010301a1dfe1b5d3f081010301a1dfe1b5d3f08101064c8efaf5dc8113024c8efaf5dc83060109c1ef9db4d487170301a1dfe1b5d3f095160312968ba5b0040719e281f1d2a0010401ebf0bed680020419e281f1d2a0010601a1f9c3b7c5c2c1030101a1dfe1b5d3f0a1020119e281f1d2a0010c268a93d002cb0103c8f3d1dc02ca0103c8f8c09002c90101a1dfe1b5d3f081010801f01a020ba23b014ee646022eb2cba68103044c8efaf5dc81020301a1dfe1b5d3f081010501f010020589c485c6810304268ae2b002a9044c8efaf5dc81020301a1dfe1b5d3f08101044c8efaf5dc8105014c8efaf5dc81060109c1ef9db4d481081503daee280101a1dfe1b5d3f081010409c1ef9db4d48102064ee60f0609c1ef9db4d481040109c1ef9db4d481040101a1dfe1b5d3f081040c04f6a0020504f6a001080589c485c6815e020589c485c68339014c8efaf5dc8777020589c485c68336014c8efaf5dc877f0303c685c4010653a010110590a00d0b01a1dfe1b5d3f0d76b0403c685c0010303c685c0010601a1dfe1b5d3f0d7730553a00d0a08800a040590a007010590a003012dda80080c2dda8002060590a0040603c685c001082dda80080903c685c001050c020b0590a0121303c685c001032dda80070103c685c0090a03c685c0010701a1dfe1b5d3f0f9010509c1ef9de2aea10a0109c1ef9db4d4a1090101a1dfe1b5d3f0f90d012dda80070903c685c0010609c1ef9db4d4a1010501a1dfe1b5d3f0f9010303c685c00b0701a1dfe1b5d3f0f9010c2ca6b721083617050bd6052e01a1dfe1bda2c099011d04f6f8020603bb96a001090ba102ae014ee70ac5042ca89027020401bb0403bb88d4230324050419a7c786800db50318d41f011204083b9bd8800da90105b1838a800da80e2ca980350305b1838a800d970115dee4d1f00d06058afab6800d90062ca890010206f5afa9d4800d88012ca89002062ca89005012ca890020103bb8898040503bb889801170ba20f15058afab6800cce014f8007060ba00a0204f6f808092caac005012caac0020103bb96a0050703bb96a0010405b1838a800caf034ee01e0204f6f80d014490f9a0800ca90b04f686160207a3e1f084800c9c012caac0040503bb96a0030103bb96a0010803bb96a0050b06c9a5da800c82
              else
                0x3bff2f8720104f680710104f6800197022ca6a00f012ca6a015012ca6a023012ca6a01a0103bafcf8290e03bff2f816012cf6f05d010581a0710103bff2f8018c032cf5820d0103bff2f811012cf582570104f6806b0103bff2fc01860f03bff2f8470104f6806b022ca6a003042ca6a002010581a005022ca6a0010203bafcf8010203bafcf801042cf58019014ee0180103bafcf802010581a01b0203bafcf8010203bafcf8010303bafcf801042ca6a00b0c03bafcf8020303bafcf8010303bafcf8010503bafcf8030103bafcf8040103bafcf8020403bafcf801052ca6a00e0c0581a0190104f6842f0203bafcf8010203bafcf8050103bafcf8060103bafcf8070103bafcf8050703bafcf8010203bafcf8010303bafcf8030403bafcf8010204f680090303bafcf8010803bafcf80c142eb2cba687160202fd89d0a001ed0123dc9db28001ec0806a3a7b3d003c40102daba99b003c30120b997c0f803c7012eb2f69cd802040589c7b08ee0010503c8eceff21f014c8efaf5dcf9160123dc84e48001d601000b0c0589c797b3ac06094c8efaf5dcf9020401a1dfe1b5d48aa1010409ec8006840158cc8006830109c1ef9db4d8c1010509c1ef9db4d8c1040101a1dfe1b5d48aa105012eb395ebd801d10501a1dfe1b5d48aa1030101a1dfe1b5d48aa1010709c4e6a598868101a20109c4e2de8dd48101a1022eb2f6f6e015012eb2f6f6e023010589c7b5d3d82f0109c29dd0abcfa1210109c1ef9db4d8c120010589c7b5d3d8030730120a0589c7b5d3d801030589c7b5d3d803010589c7b5d3d801080bd00a010ba40d020589c7b5d3d801020589c7b5d3d804010589c7b5d3d804104ee5670109c29dd1c4c2d1370101a1e4eb8aa4f3d1480304f686060201a1e4eb88f3d681340209c29dd1c1abe92b0101a1e4eb889ab3e93c022ca6a0010736140203c8f18da0059e012eb5d09080059d0418170550f0010603c8f18da0058e012eb5d09080058d0203c8f18da0058b012eb5d09080058a052eb39a86800585010589e5fad2800584087dd02d0809c29dd1e78ba1250101a1e4eb8de1a7b1240403bbbdd004ef1604030803bb90d004d101268cf08004d0053601f7022caac404c8010bd6190203d8c004c50109c1ef9db4d481030101a1dfe1b5d3f0810304519001ee0456d00294014c8efaf5dc81060703c8f2fbb004b30103c8f8cf9004b20103c987e2a001e3012eb3f3cde004b00350d4020109c1ef9db4d48703022cf590010201a1dfe1b5d3f0a1030101a1dfe1b5d3f0a1010a2eb2cba68105010589c485c6810e0803bff3f00107268bd780048d010389e0048c0103c2fbe0048b0207c00489012d800488010588e00487012da1e00486030589ded2efa004830450f004052cf9a0010550f0110d38a003e80609c1ef9de1cd
            else
              if index < 59 then
                0x21804fa080bcc03a0102688d8c009012688d8c0040103c8e88aa0120104f68420012ca68c420204f684050104f6841e012ca68c410804f68417012ca68e18012ca68c3d0103bafcb6410219a7ccd4d2290103c8e88ad003b40803bafcb80e0303c8e88aa01d0f07a3e99db5de4e060bc602e10103bb87f402e0052ca68c250103bafcb62b022eb2c7e4800a012eb2c7e48006012eb2c7e4800e010589c3e4a9c012052290048103068c0499022480049804248804970b2eb2c7e48006010589c3e4a9c00c030bc402b90302f78acbeb8004c40b0589c3e4a9c005010589c3e4a9c006010589c3e4a9c004010589c3e4a9c005010589c3e4a9c005060589c3e4a9c00102180881020589c3e4a9c0010626969fb201d8010dc6f201d701769dd202d50202c8d4c9f1e002c50d4ee004e60203bafcf802b60a2ca6a004e2051ea0ae07d7010001ae0f1ea0ae07c70100019e060001980323f4ff93aae0028c0d1ea0ae07b00100018701000186042ca7fc0182064807a40613a03401003307006e0104f68607950a03e690078b011ea0ae078a0100610104f6b460102eb2c7e48001c70204f680040204f68003104ee6020f03c8e88ad201a40a7b93d206cb02020198040401940267eedba406c30801d0029c0302f78790ccf002e4070401800303bb888c760304f68604a5012ca6a004b60319a7ccd4d219071cf0b4c7c006a00d64b3ded0010802f7ebc49ea4720167eedba471031cf0b4c7c006871167eedaf46a0f01cc01ad0107f201c00e04f6b62402028fb6a805d62304f6860399012ca6a003f40302c8d4c9f1f2250e03c8e88aa006012eb2c7e48016011cf0b4c7d239092dd9d3ffade0350d2eb2c7e48007012eb2c7e48005012eb2c7e48006012eb2c7e48007010589c3e4a9c0070b2eb2c7e48004012eb2c7e48005010589c3e4a9c008090589c3e4a9c003010589c3e4a9c0010967eedba4040204f680180104f682190267eedba40d0167eedba4100167eedba4160267eedba4120167eedba4030167eedba4030567eedba4040567eedba4040b2688d8c036170c1701301a05320501321102301303320d040c061003c8e88aa00b0103c8e88aa006012eb2c7e480151c2eb2c7e48010110589c3e4a9c005010589c3e4a9c003010589c3e4a9c004010589c3e4a9c004060589c3e4a9c003010589c3e4a9c003070589c3e4a9c0010500180919a7ccd4d202830103c8e88aa005020589c3e4a9c6080b03c8e88aa02f040001f10c02c8d4c9f1f001e52103c8e88aa001c410007e0823f4ff93aaf001ab142396b009050c360802e88dd6072518cedc98651f04b0d1aaadea0d1502f78790b4cc01ee332ca6a005014ee2340104f680350104f680018a0104f68401ab0203bff2f81a0103bafcf8040103bff2f81f0104f680170104f6801d02
              else
                if index < 60 then
                  0xc0042ca68c03be0103bafcb003c00d2688d5f4020303e011a40203c8e7fbac3d0d03bafcb2070807c204cb0103c8e882e604ca0108dc906901006801229ed188670803bafcb21c1d6003a8016003cf01228403e1052eb2c6ff903a062eb2c8f7e003d0012eb2c6ff9213010589c3de97f632022eb2c6ff90300703c8e880f010cc012eb2c8f7e003c6012eb2c6ff9208010013010589c3de97f625070589c3de97f61e0404040803fed5fce8a002d60103d3ec97c68010b4080002c8030002c5040f8002c1010002c0042688d6902a0103c8ecf29801e20104f68401e1012ca68002b80704f68401d90738a604a20638a204aa0349f7d6018b0549f7d601860305c5bcbc01830904f680530103c8ecf298790103c8ecf29865012eb2f3a9a201870104f680630104f68075012ca6820184012eb2f3a9a201b1012ca68201b00103bafc8601c9022688d690020104f68014022688d69008012688d7800fe60210390404f6801e0203c8e7fc98090a03c8e7fc9812022eb2c7b88002f6012ca69c02112eb2c783a003010589c3deb0a003052eb2c783a006012eb2c783a002010589c3deb0a0060205cab2dc01d1050589c3deb0a004102688d69026012688d690120103c8e7fc983701300f9e1303bafc8601910527caebbc800f860138a00f850203bafc86018d192ca6822d0103bafc867b0203c8e7fc982a0103c8e880f00ee6112eb2c7b7800ed50102e882b06f01000b0509b002940738a2029a061c89d8ae5c052eb2c783a00f110589c3deb0a004010589c3deb0a002010589c3deb0a003040589c3deb0a001032eb2c783a005062eb2c783a00b0d0589c3deb0a002040589c3deb0a003010589c3deb0a001082eb2c783a00f012eb2c783a005010589c3deb0a012130589c3deb0a0070d04f68603fe090c240250d404052cf590010701f601b317320804001b050bac290501f407024f98061001f412040bac0d12040e040e0b25000d07079e84ac6d2309aaf04a014fbcac49130bc00501079e84b227064fd8010404fac0020b4fd8121404fac0010304fac0021d5d80e001e80102d7cf900704079e83f001e30b040184020389b9f401d6011eb7ae9801d50321edb49801d21b1fc4d4c00b990102c8d4c9f1b001b606038c01b0010001af010380c3bda40b9001248284ad900b8f0427caec9ce00b8b0a4581cc4c012ca686019d034581dc48074ee0410104f6824f0104f68271012ca6860190024ee0160604f682101a48124107fe1007068c2102068c20050c18050e08030c1402040a180ba001e9012689a7a204ae014ee204ad0104f6860596022ca6a0120104f686080504f6b4020104f686050403bb87d001060ba04e0203bafcf84c014efc050903bb94bc01053002f80b02c8d4c9f1f230012cf4e001c50a0004eb0a1804e7040204f5
                else
                  0x10582e002910504fac0010304fac0011430230a27e201eb0906a2a3f805fe0536eca001870d03bb87d603020c04e30203bb9e84260304f6b6230704f6b61c020620014eec01bf010bbb9dd001be030ba008020ef6a4f001b90104f68611020001b60104f6b001b5122a8e120450f40e010582d4019d0204f7b402860a0ba602890e04f7b404990205fce88c8019d6012caf8002810214f5e002890103bbbdd801ff0203bbbdd202820503bb9bf601fc0506a2a28019c60104f7b404860836060c0003f20904f7b403e9032fae03e601428cdaa405970603bbbdd602810304f7b403dc0702bbfaac3e0102b68a8019930d2caf8003c70201b6e69003c51301878003b20f01e4b3f88018e20165a003a2020003a00c40cce018d30104f18a8018d20945c7d68018c90e03dae801ba0106c8f9b48018ba0a4ee0080304f6800d2b04f686050804f680060a03dae874020191d987b06e061582a86c1306c8f9b48017d51106c8f9b48017c41906c8f9b48017ab0102e2b08017aa0158c8460105b0a84a050001e30514e7b690250e305a0230280101f001cc024f80530104f6f86e0230110101f2210101f24a010ba60196023001890101f001960701f001ba050ba6018d044ee00516302b0234600101f07d0204f6f83f0501f2160101f257010ba67a1504f6f82702300e0406ef82888016b50155f9c5d48016b40404f7d836012caea2350b2caed02a1e0ba645072caad03e452688dfd6040b2ca6b612094ee6051a0380c2e08001fd050ba809032eb2cbc0a80c120380c2e08001e3012481fed68001e211028fb69a66012688eea61c151850092ca6f8470115dee4d1e02a0a00290800180c028ea9bfcc5d0102dabaecf0090103d3ec9fbd905a0138050319a7ccd4c05a070001840104310d0380c3c3947601248284d1d8750d000d010c660203bb80c00a012688eea02d0104330502942f06003101365604365202365012003e092688eea0090c1e88f48013ba0404190803849ba013ae011e88f48013ad0103c8e9a48003072eb2d1b9c001042eb2d1b9c0030b0589c4bbd88002010589c4bbd8800209020c0103bafcb205a7012688d69001840301a7ac01eb010389b99805a207088cf001d10103c8e7fbd0020705caa4e801c8010589c3dea1a001072ca68c270203bafcb81a0103bafcb23b012688d6900192035d80b005840801f012df092ca68c04f30103bafcb204f20103bafcb668012688d69001a3035d80ec02af0d03c8e880f012c3141804ec066012a901228404fc0e03c8e882e0129a080ba012921301f603070c04ba010069010c01d5013001d41001f011e5010001c3010001c206019f8604b509019401b3075d80ec01d6022d8805800602bbdca202e101019401a3020003de010003dd0602bba404f10118cedbf802d7012ca68c03
        else
          if index < 65 then
            if index < 63 then
              if index < 62 then
                0xc0020103bb96a0050703bb96a0010419aa9a250704f6f81e1304f686240e2caac0041003bb96a0050d03c99e84b923dc1501f6070201f6060c2eb6da8a8123c909360e02360d03360c043609110fb0288c0503bafe90010603bb8580130c01f4010d03bb80c0010303bb80c0010c4ee61b024ee6190e0e030e04c4e48027bb042ca68c030103bafcb6041406c6d6dad08027a20503bafcd6130404e4c5bc802799132ca6a0040103bafcf8050103bff2f803010581a00b0604f680020403bafcf8010b4f920809268dcbf6090d2eb68b9ae83c01058cf02d08300b022cb298190201f221010ba632071c84868003e5010ba0030c2eb691acf415034296dbc803d30120b5afc48003d4100589eaf1a88811044ee6041027cacdc1d003ae0a04f6f8020e01f20184010ba60395024fd84002300b0a04face40021f9ba1cc73014ee072012cf6d071012ebdd0b1d00382034ee06d012cf6d06c012ebdd0b1d002fd0202d7968080690104f6b203046002f60711f0f3c7e05d0111f1a0c0a05c012689a7a001030058020056012ca7f0550203bb87a0530203c9caa88002e3012eba99f3b002e2012eba9588d002e1060027010581d02608001e0d04c699c002c50105f890f00e0104f7b402c30230f180f002c1012693ddc008092caf8002b7042cc0a002b3010002b2012693ddf60a020001910103c9caab8002ae0504f6d402a9012ca9b002a8020ecec1b18002a60104bf9fd8d002a50139bad9c19002a40b2ca98002990103bb90d002980103bbb2b0029701268cf080029605029421032693dde41b02382c03004d080bd402030bd402012cacf401fc020581d0010203bbb2803d0400380136019212058a96e3de80680503a5c9d7c7de08030bd609022caac401d7010bd60b0c1801ca010688085500730c006701058a96e3dea40102058a96e3dea40118029006080c9805010c98020153a0040753a0011553a002080c980a0b53a0010353a0010353a0040153a0020153a0030753a0020a248806e00100350901f9d406d601002b0119fac02a0101e3a2d006d3010ba608021c849ae004ac0415c0c7c0220101e8a9b0c401d40808d9e01c810104f18a801c80083ed1de801bf8011cf084ffe607d2010ba6080203bead9203b2044b9f8e84801bf0012e87ddfde2bc07c908019c02820104710140cce01be50111d888801be4010fbdc001ef1012c7f401ee010b8edec01e1007ffe006840703bdd8e002e7010c12013012090fbd9001bf01018fb7c403c50155f9c5dee406dc1605c4e08005da0244f48005d8010598ba8005d70221e005d50f72b01b840106edc01b830130420934a0ea801af9014ef405b90104f7b405b8040c060201f60d0201e383c005b6010bd8029a0234a0ea801aec0104f7b405ac0334a0ea801ae80150dc02930150f40292
              else
                0x216c005bc0128818fe005bb0753a402b8010bd61e0305c4e3b00aad0103d2ccb005af0203dcc3d005ad0228b2abe005ab0605a8de02a1012f889402fb013005a306069fb5e4802fb1042d96c005990103d4d0dfd402960418059401600593012cf59609022d96c00590040586f0058c012d96c0058b082cfff59c08d1012d80b9d408d0010494f998802f950150f003072cf9a001062ddab004f3012de68004f2012dfcc004f10103c9938004f0012eb78004ef012ecdf004ee0103ce988004ed0105829804022dad8004ea032cf9a0010438a004e30103c08ca003022dad8004e00303c08ca001092eea94a2038106018cac8215020b8eb3c7a6040804f686070504f68604224ee0802eb1012881d180049b0b53d40490010592b601980603cbd3dc0191060493c8802e98010493f5a007f2012cfecc802e960105929c0480012de6e403ff0626fef8a003f90506ebc78c802e89030189ac310a04f686020d05f9ad90802def014af985b0802dee1c3692802dd2013692802dd1010493c8802dd00700140653a00e0402c8b81d0c06c5beb8802db30106c5beb8802db20106c5c2d4800a9701528af6fba00a97062dda80020a0c982d0200060153a22a0323fa5a010590a6040218d7b001ab0c26f0a49602072deaa401980401f9900194010fbacc01930103c6f0f801920d0c9801850603da9fa8520228aaaea47c0302bbdcae02d00100370103dba6cc770100350128aaaea47503069daf8807a90b06c5beb8802cd4021c89daac03191ea4f0050d41e0b4802cac0105f9dacf8009ca0328aab58001e2021802900402028c0104028b0a02c8b402811218cedca42401028ea9c09425142fa8760553a00e0536018e0a0590a421010590a414012dda8e3f01041201041d010e3c01043d012dda8e50010e4f013601830253a0160153a0090153a01c010590a033010ba604073ea5b8802bc603327c0905d3a4bc802bba0507fcfeebb28008d40405d3a4bc802bb10147b09dc0802bb0010ba012170590a00203000c010c620253a009010590a01e0704220800280b001d0128b2f8a04401001b013654020590a003040590a006082dda8001020987f290c48007d5012dda80010603c685c001042dda80030403c685c0030103c685c001052dda800c012dda8005012dda800d0103c685c0111b2dda80040103c685c0100507fcffcd978406b30d03c685c0010203c685c0010c01f103a00206edd024ea0101b6e6cc2c0318d40b0404f6b609040e9dd1f00e061801a40105d030062ca890010204f68006022ca89002062ca89005012ca890020103bb8898040503bb8898010604f18ca824b9030ba604190ba030012cf9a24e014ee24d0104f6864e024f8007060ba00d0204f6f80b0804f79c0c043da4b59cea8029a7012caac001032caac005012caa
            else
              if index < 64 then
                0xb28e01af0a26eb8c8002034c8ef7bafaa4110303d0b6b480020103d0b6b48002034c8ef7bb85c2019b0203d0b6b480020303d0b6b480030103d0b6b48001070ba6018e0e26eb8c801a0126eb8c80290103d0b6b480373826eb8c80070826eb8c80040503d0b6b480030103d0b6b480010603d0b6b5d20e0101d20d0103d0b6b480030103d0b6b480010603d0b6b480030403d0b6b480010303d0b6b480040103d0b6b480020103d0b6b480030603d0b6b480020403d0b6b480010203d0b6b480010303d0b6b480060103d0b6b480030103d0b6b480060103d0b6b480060803d0b6b480030103d0b6b48003120582d40b030ba004a50a0bd2050103d8f058056004950121e004940103bff3f6090203cfa4e254042d96c0048d010284fa3201158fa2900294073004840101f0048301300a0205829812022cf9ae15012cf9a20a0103c08ca62c0a0586f003f2030ba6160716c003e801019dc003e7114f80014007c81120301d02559002f20201f209010ba6019c0253ae780701f271010ba601a8020c983d02301202006c04386705059de002d60653ae340257b0590105a6e8580102e5ffcc570250ac41042fd3b0510103d4f4a050051802c0062ca89001022ca89002090ba602af022fae02ad01001e0118dbb401a7062fae02a50100160104f6d4019f0937c7c0029a014bfef0090104f7b40186072caf8001810453b0028d012fae028c010590a0028b0137c7c4028a0304f7b67b0202d00285010f800284010002831503cafea809052eaada780103cb889c770a03dae8700c3014060c04150880081e028ae1d04b0403dae834072cfb925d1830de90690130de906905305e0101f05e0201f05d0301f05b0b300e0101f2120301f2490830200301f0470930180907d21a0704f6f82502300a0704f7d81c333c0aeb011806d00105d006cf012cf59618022d96c006cc06158fc2800ba30426b697d0760150d04c0503bff490070203e6a40382062d96c006b40103c1dea006b3011c84e1c001df0702b485ea9001d901199ea0350103ccbcd980340644f48030b60144f48030b50144f48030b4010598ba8030b301302a0101f0520201f227010ba64f023006990101f0069801300c0205829820022cf9ae1e012cf9a2100103c08ca6450205c5af980ab70502b68a80068a0103c2fbe006890822ba800681012dad800680011cee87d3f00c9b0103c1dea005fe0b459bb080308601459bb080308501069fb5e48030840122ba8005f00102b68a8005ef022dad8005ed0103c2fbe005ec010c1a021bd7e08005e90126d2be8005e8013617021bd7e08005e50136150202e2b08005e20103c3f2b802b706528ad590802fee01528ad590802fed013898d68fcaec0bfe0102dcd1f9fc01f611028479010cd401a50407ffe80abf0150f014022f93a005be
              else
                0x72020590a009012dda801501319c1a060c260550d4020801f66c022dda8017013b80041701f40b0303c685f2080103c685c0070126eb8c800d013205010e9dd1f2230601f41d040bac190203c685c0020303c685c0020603d0b6b480010401f40a0126eb8c80040126eb8c80020103d0b6b480030503d0b6b480010303d0b6b480040103d0b6b480020103d0b6b480030503d0b6b480010575fd84b21b0b26eb8c80101303d0b6bfc0030103d0b6b48002010bc0010203d0b6b4800106302e020590a004012dda800b0101f62a0b0c050d01f612040e040204050e0c01a1010012013003f00101f003fa022dda800e012dda80240103c685c00186013cc001a50103a2ce01ac020002a6060c0189013001bc072dda800e0a007e01007d013403cd0101f004d80203c8e7f0a079012eb2c6b0f802a91301f203b6010ba604c10601f05e010001ed0101f203ad020ba604b7040ba603e00c00220650d215010581aa23020001d1010001d0020ba8038f010ba603ce03343a010001c90101f203890101fe0388010ba60493020001c4060581a61302302c010001bb0101f202fb010ba60486020001b7030581a6060b01f019010001a8010ba802e8010ba603f3032dda800c092eb2c6b1a84c022eb2c6b0f801c2022dda8002012eb2c6b1ac01c5022eb2c6b0f801d60230550203c685c02c012eb2c6b1e402cf010589c3d9a8a202ce0f0589c3d9a8d002bf080589c3d9a6be01da014c8ef7bb85c603c202019c8ea6f0721103c685c00c012eb2c6b1d802a2010589c3d9a8d201a60b03c685c007010e9dd1f2150726eb8c8001024c8ef7bafcc27e0126eb8c80050126eb8c80020103d0b6b480050703d0b6b48001040589c3d9a4ce01a00226eb8c8006010589c3d9aacc01fb0303d0b6bfa427030589c3d9a8d001f5014c8ef7bb90e801f40126eb8c800a0126eb8c80060126eb8c800b0103d0b6b4800f1203d0b6bfa413010ba4120326eb8c80080103d0b6b480101203d0b6b480020103d0b6b480020603c685c020010062030589c3d9a6b002c8014c8ef7bb85c602c702005c02005a010589c3d9a6b002c2014c8ef7bb85c602c109004f034ee00f030049030046014c8ef7bb85c202ae0303c685c008010e9dd1f2400803c685c005010e9dd1f2160526eb8c80010326eb8c80050126eb8c8003010589eac4b0c0300103d0b6b48004030589c3d9a4c02c0326eb8c804f0103d0b6b4800201004d024c8ef7bafaa2450326eb8c80020303d0b6b480010526eb8c80070126eb8c80040126eb8c80060103d0b6b480070b26eb8c80030103d0b6b480060a03c685c006050ba601da0203c685c00e0d0ba601d10326eb8c80040126eb8c80040103d0b6b480050626eb8c80010c26eb8c80090126eb8c800c0126eb8c800f0103d0b6b480140b019c8e
          else
            if index < 67 then
              if index < 66 then
                0x40503ccadf5c0010203ccadf5c0010a01f4090a2cb1d6020801f419054f9213153823070e244202c8ba3e084fd83607002e2300360600300704fac00708041c142cc0a00411268de4a44f012688d4844e0103c8e7f08c01f5020590a001dd04139c04b3060ae1ceec018f1014b3d0049d0101b6e6cc049c0100270300240d08dc9016010015022421014c8ef7baeca401de04003c01600ac7040589eac4ae8860060223012eb2c6b0b201b8010589c3d9a29001d603018aadf22b030e9dd1e003f00501b6e6cc02990302e882b00b050045100589c3d9a1fc01074c8ef7baebd0010603c8e7f08e6b012eb2c6b0b601be0903c8e7f08c03bc022eb2c6b0c809ff0302e8b7ea0b0e04090c00039d0701b6e6cc03960402e882b0100d4c8ef7baecd4019b02019009c80d0002f6054c8ef7baecd4018c084c8ef7bba3f002e90a0589c3d9a1f002df014c8ef7baebc402de014c8ef7baebf402dd040ae1cef2760103c685c00c0226eb8c82050203d0b6b4860e0403d0b6b486060d2dda800d0103c685c05f0101b6e6d201c7036009830160098201228402fc070e9dd1f002b40100150200130c4c8ef7baf2e008eb080e9dd1e201a40a04019a04040196010c0195110380e4f48a050d019c8ea6ec01f00f03c685c0080903c685c01f020589c3d9a1f4010e2eb2c6b0b203102eb2c6b0b2120103c685c0020303c685c0030426eb8c80040126eb8c80020103d0b6b480030503d0b6b480010426eb8ce007eb016007ea016001f80103e007e80126eb8c80080126eb8c80050126eb8c80070126eb8c80080103d0b6b480090d26eb8c80040126eb8c80050103d0b6b4800a0b03d0b6b480030103d0b6b480010a0589c3d9a29008010589c485c890410103bafc8048012ca6805d012ca682620103bafc8067014c8efaf5e898690103bafc8469024c8efaf5e898350103bafc8034014c8efaf5e898380103bafc80370103bafc804d014c8efaf5e89859014c8efaf5e898520103bafc80510103bafc8056030589eaf1a2f02c01279880e02b014c8ef7baec9801030589eaf0d4900c012797b2800b0103d3f1b08013012797b28040014c8ef7baec9801030589c3d9a290050403bafc8012020589c3d9a29007030589c3d9a38007950303bafc800f034c8ef7baec9801024c8ef7baec9801034c8ef7baec9802034c8ef7baec9804060589c3d9a290030203bff28014020589c3d9a29007054c8efaf5e8982d0103bafc842d024c8ef7baec9801024c8ef7baec9801034c8ef7baec9801024c8ef7baec9801024c8ef7baec98010203bafc8007014c8efaf5e89813014c8efaf5e8980c0103bafc800b0103bafc8010050589c3d9a2900d010589c3d9a29006014c8ef7baec980e0403bafc80120603bafc840d054c8ef7baec98090e2688d48601c10230
              else
                0x26070ab0f48013e0017299fc8013df012ca6a0020304f68011052ca6a0040103bafcf8050103bff2f8030704f680040603bafcf8010d0581ac030416c013b501019dc013b4012cf590590103bff3f0580f2cf59049060001b7010e08013611022cf5900207360c0203bff3f00203019001a70426b585a0010403cca3bae001070bd224012eb2c6bfb401c9034c8ef7c1cdf801c505181a072d8012ee0c02bb8012e2092cf5904a060586f012d3012cf59239030f8005e80512e005e31100520603cda7de8012b3066005da01228405f30103c2fbe012ab0503bff3f6322a2d96c011fc0103cfac9005c10c26b585a00588010005870403cca3bbd8010650f01b012eb2c6b0b804060002ea010002e9011001dc033c01d90e2688d4805902058298571e0402ce0102e2b08011a90103d8c011a81526c8d28011930b4ee01188080ba0028d094c8ef9c4c5c00594072eb686bca427012eb2c6b08426010589c3d9a08c45022cf9a010012cf9a0070103c08ca01e014c8ef7bae0b645024c8ef7bae0b80c014c92c3e8d5f820032eb2c6b0b401f0120589ea8fce8e0e012eb2c6b08411010589c3d9a08e11010589c3d9a08c31014c8ef7bae0b6380203c08ca01e1109ec8010ba0b0589c3d9a08c1e014c8ef7bae0b6230626b6ae80080126b6ae80040126b6ae80090103ccadf5c0101126b6ae80030103ccadf5c0080603cdd48480108d0303ccadf5c0010203ccadf5c0010203ccadf5c001024c8ef7bae0b2010650f0020103c8e7f0800282022eb2c6b086028a0205829801860603c3cac00ff30103c499a00ff203007b0a0589c3d9a1fc71044c8ef7bae18401fe0611a401b8074c8ef7bae1b401f624080f240589c3d9a09402a4014c8ef7bae1b402a30503b0029e0602e2b1c003a20103b002970503b002920112e00291072cf9a0370304f686041c22ba800ed3015a50065a4a010390491130320203c08ca0080103c08ca0040103c08ca0080126b6ae800901302f0201fc1001302d020c2602320c0203c08ca0070126b6ae800c0103c1dea00ea9040c1c0926b6ae80070126b6ae80030126b6ae80070103ccadf5c0080903ccadf5c0030403ccadf5c0010503ccadf5c0030103ccadf5c001052cf9a006070c020a03c08ca0310a03cf859c800de60c040e1c30460226b6ae800a0126b6ae80060126b6ae800b0126b6ae800c0103ccadf5c00c01301a013043020bd018013041020c2901302b02343e0326b6ae80080126b6ae800c0103ccadf5c0120126c3dc800da8030c1d0130240203ccadf5f007020bd0070c26b6ae80040126b6ae80050103ccadf5c0050603ccadf5c001034c8ef7bae1a80e0203ccadf5c0020303ccadf5c0040503ccadf5c0010203ccadf5c0010603ccadf5c0050103ccadf5c0030103ccadf5c0040103ccadf5c0
            else
              if index < 68 then
                0x139c078d0100078c0101a580019a010aafc001990103cca9c190260203cca9c190250215c0c7c001db0101ebe0828001db07028401e40200018a2806a2f0e006d30107c006d20105aac006d10e0052010bf406c20157e002ba1005d0481650e428010582d4270303bafc86230238a00695010389e006940b03bafc86150203bafc8613020e9d8c8006850303e006820703c0a7b8010303c0a7b802244ee6020e36070236061e11ddcef401a01e03c7a38201fd0b04b6d801af0123a1a801bb160004e50801f9d404dd3b608bd8e2e004a22f2688d48609062688d486090f4f8003dd04129d99c4f8280530220101f22a0101f201f6010ba60284020ba801f3014f8002840304f6d402830e30630a0c9801890b01f2400101f201cb010ba6029b1153ac01b90153a05a0153a00393010590a203920d4ef40385094f8401a00104f7b402fb03059bf0019c022ea8e802f60f0c9844023012020590a202e30a059de002d90553ae39024eec0f044eee090104f6b60b0257b06f0105a6e86e092fd3b0650a4f8001db0b04f7b401d5032fae02a90100340102c8c007052fae02a201002d080bd63c020ba601d3040382fcc4ec070637c7c0028d064bfef0080104f7b401c70404f7b401c40f53a001f301059bc201f2022dda8e090103c685f60c0253b001ed012fae01ec010590a001eb010401ea012ea8e401e9030001e60402d001e2010f8001e1010001e00903c8e7f080081903c8e7f08602092eaaf00187132688d480020a03c8e7f082050f0380c3bcb00c1308800b494f8001052688d480040103c8e7f080070403c8e7f08004082688d5f00c064f80020103c8ece6f80f024f80010504f6f801044f80030104f6f804131eef9802014ee6050415c087e0010204f6a0010523e5982b012396b801d70102bbdcf404ba0911d8e28001cd0c1593e7c057041593e1f24b0101e8a1a2e253110380c3dad603921a088cf003f5032ca6f202ab0103bb809002db0607be9003a8014ee0020804f6b002d80304f680021d1ea2a802012ca68605041594b0c0010203bafca0010504f680060803bafc86090f03d8c016de0503bafc86030d2ca6800209480384010003830104f68005060debf08016bb062ca682050103bafc860c0503bafc86080d0ba0200204f68401cb012ca6a401ca0203bafdb402dd042ca89401c40103bafdb401ce044ee201bf0104f68601d2090ba019020001b41e03bafcb6080403bafcb6050c0581a837012ca6a002990b3c2b0804f68471012ca6a4700203bafdb402830304f6860280224eee090104f6b6470204f68601900504f68601940704f6860194022ca6a001940803bafdb4018f1602e2b08014ef011401ae011401ad014801ac010001ab0603bafdb40182061593e094019f18239492660736040d0c044b03c0270103c0
              else
                if index < 69 then
                  0xe2070018064fd812011d9ddab006900e00140404fac002082cc0a0020c21e00fae0121e00fad0101eca00fac0102cbfe06cd0114eaa007880101f201a7010ba601ce020c985002300c0202ca8805ef01059db002a10102d3b8029f0753ae59022ea98005d20426eb958005ce0204f6b60f0257b0018d0105a6e8018c01148588018b0100018a010590a005c6012dda8805c5022797bb8005c30204f6b001840303d0b6f5d005be022fd3b07f0103d4f4a07e032cf6d07b031805b50711ec87b0800ef30101e7fcdff0800ef2010199d3ebe06f01019a80e4a06e02006c0203bb889803012ca7f0690426eb8c8005a20103bb889801060389e00ee0012fde01df0100370118dbb40598010581d035070ba601d50204f7b401dc0603dce826011dd29405870103cafbfc05860d2ea98001e2020ba601e50403bbbdd001e30337c7c004f0014bfef00b0104f7b401e302049edaf004ec0103c685c005062caf8001df0453a004e10304f7b401e40253b004dc012fae04db010590a004da0102d004d9010004d80103c685f61806049edafc04d1062797bb8004cb030f8004c80704f6d404c1012caf8001e50413d8800e810114c8c604fa0101bab5c0059c0130230501f61e020c03020afaec94090801f612040e05010e061521ea95bee0048d020880141603f2ee9ffa9203e3160e0a1c01ddbe800d890f028abfc077011eef9c050c03cbcbd44e0203cb88964c020397ae03a301001f0d26eb97e00180091c8cc4f00314028ae1d071041dd1b441112fc0d002a4012fc0d002a50103d4bac002a6040002dd0618d2f7b403a601189ce4800c9c01189ce4800c9b01028abccc800c9a010ba601fc040ba81e040c39010c4e013001950230190130018b0101f001f70201f21801302c0101f2390101f20185010ba601f60601f002b80426eb8d98180103d0b6bb841c080e9e88a401d002301401301b0101f2260130380101f26b0101f201c9010ba601e41330600401f001da0c01f246010ba601d308304f0201e4b3f8800bbc012caac26d342dc4300704f6f8380230151004f7d84c012caea24b112caed03a0103bbace8391a0ba672030ba672030ba670142caad060012fae5f051cf3bdf3b001a9011cc6bf80800aa0011cc6bf80800a9f0102f394b380800a9e5f360a152cb2ec550c0001ba0a56c7bac0100367c3909cb80c12079e83b4540f0389e0018c114f940a0c363c040582d405070bd20304605f0803c8e7f082051303bbabcc111803c8e7f08604090290020103bafc80200203bafc820e012688d4861d022ca680070c2688d4860f020c9805072dda8001164ee606024ee6050b029401a20f03bafcc001e20105858801dd0303c8e8cca801dd0103c6878001d80657e801e20205b7f001e31650fc56020582f8540157e002920403c0078e01
                else
                  0x32a92013601f80205d011ff0102bb8011fe0103b1de03c2010bd2070103d8c8029e076008b10103e008b00103bff3f60a0203cfa4e201ef042d96c008a90103c1dea008a801158fa2a003d00701e7f89cfc03ca010fb2a0320103ccb2ed8031051aded00899013013021af5c008960101f0d8900895013008940101f008930130110205829823022cf9ae21012cf9a2150103c08ca6480c02b68a8008800103c2fbe007ff0822ba8007f7012dadfa01ea0703ccb2ecf42b0420ac96c007eb0120d996c007ea0102eb96bfa007e90122ba8007e80102b68a8007e7022dadfa01dc0103c380a801e3010c1a021bd7e08007e10126d2d8c401f1013617021bd7e08007dd0136150202e2b08007da0103c3cf8401cf0624d8cfd48007d30124ff89c48007d20603ceae85c001ca0d1e94080908a7f5a6090d08aafc9ae845012cbcf0300801f006071dd4eb8a800798020ba0030a0cade009020ba213014ee62a0408abb2abb41d0308abb2abb828026b979d8b8c27176b979dd8880b044ee604152ca6f8020c21e01088011fe08401ca0216bca5b28006c10a4f92050201beaba4800ff91614eaa606ce0111a6ec800f
  else 0

noncomputable def retainedMask : Nat := 0x100080000000880400800000000e4002008000104000400400085630020101002000001000581c80820000008000020000011000200000940005400300000a0008080a060000001000000004000001804800000850c50040000000c0000004014900042c8830820010000000000001024041000040208000000002100840350104000000804c7c001400000010003800c00004201002100040040200c01020044048580001800000000000000000000000003000000002000000800000000011680800331024030000180008000004000000000000000000000000000003000000208000010008006020000000200000001000408002c0400040908001000801000883000a50010000001000808002000080010800010c0005011800a9071c808a0000000000040000000002004080c00228020040010010004004062000000010000800180000000000000020008001000000000001c01808400200000000201029000028401c190e0200000004822a80000000006000000000000000100400000080160400001000018000000000000000100080c0009246000110c9011055448000000000000000000000100000000000c0400080000000404a80f2095159a0481000420000800401258043d40b490ac87a8c00244000003800000000808000000000420000000000180800000442000000000000000000c0420080902600000040050000001000000000300851420100080600000200080010a0111001001111ca005a80a0981008001020406a212b0a95038ebad9fc00041020800020060490c1cc720008000414008082000240c0000400004800000000000000000810148100091001010000008004050a9902009210003051b00000000824161a16500b408b4200041ac100088824184d080100000020002408404260302870941586ac800081001000042108001884001080000000000000800000080008080000240004010014200003800200008010060008000000510100002400200025000000a88100007b201400000018000000000201000800000000e4000000080000100100108000a04803108015000000800000000000002100000001004001010008200b099000004000000004000900820000100000000001841500001400404000015200110020440920aa6816484021000943c0000500850b50040040000200243a402000000050800068000000060000001b000400010409000000040401400000000040709008040100000308010041215020004010004400080100000280080017000800004000094090001002210043000000040c02000040000a40000010b1300404000521c174000004000001040000000000004006000000000000808042400000040080010800000200304800800000000002001000000000000000000001c0001000000404000000008040101080631000000000008000000c4a008121000000004508200044400000100248004100000f090000088000000104000000001000200400018015008000100040200000059d0400108300da0008810000000040080000100000000002010001000010000000001602008004000000000200000000c0240000e0000000000c001008020800430942804000040000800091800000100200021d82002230016d840788002800850081500301800a30000600010000c44040020000041210000002440800000080000000000000000000000001000000100c000800000001200408b9c001904084000000000000000a08a010002a9000040482100081007d141000200000000000000000000000000001810100000000400000408001100000000103000000000044c00102800503b0144c108062a7d001218012207b20220020000043c708000108800000000003010000000000040080000000010000100026000000000000182080000c18202d225502a40012903a1700a0ba85284b03fc0001240008149440530001000a341431800029800102009124044400081200c0041298004210000280000402128000440545420101015a4800423934229040009402254148001480439022400100000800248080010b2090900029202000150094880025108024f80001000a0000004000000108000001020000a0802205a0000200010004022a400002098412000000002060000002010000902000000001400020002508000040000000000000000000000000000000000000000041008000000002400000400000000000000000000000000206400000000000000000000800000200c000008000840000210a20000000000001801000800000000400040410201400000000108000204400000080000000000000004404a02a286960100000900210100c8000800210944b29020001000020203000008000000400600000040212900800204000440a080470400000010004000a00000002086010000022120420005110348400200002040220800000200008000000002800000001000000000000100808100000000000000800000040000000000040008000000000000000000000800000000000000000000400000000000000100800000000007000100000000000a0000000000000000000000004000000000000000000000010410000100004044000010000007c40000000020000c000082000000002040a00140450a900002208548241350040810680020002002020010244002401041105028690012a800010a2182a40812002d828a46004910051f900400108130000009501d30912fc00008004000000044020040000000072000400030000800804084000a0480621005000020040000001010040042024001040044000000008200022008000041004000000000000001406000800c0000100000011280000c0000001002000600018008000108900030000004008800000002000c22402121000164204a00001f8004402000020000100401100410b400200000008000020004000400200240a2002244081000002800000084200840c00041422084541004f008000010800221032090200043c78000210000000c000080000110000000006082000c3081d20b001091d1450f9292c7e20020000000000440010000000000250a8500000000000040000c100980000002000184080002000000000000500800a010111000000040008c000c50b000010010001000c0108040284004000000100000000000080004000010400000002000220080000000008908002a0000000008010000000000008010000000001010421009a0040205000080080010000100000000000020000000000000000420c000000140848000030000000000000000000000000000000100010020000922120000000000000000800000000000bc00000080000000080000003004000008001000000000080000200008002100802000100000150008012000000008400000000000800820300000010142400000000000000000040002020208210800088020002814010091082088280b29c0000000000000000000000000605000040400000100008000001200b00080000000008002440000050000101000040020009e000010200000000000000002000000000000800000000000000000000400008200000800000000000000002000002020403028600000040008804000000000000000040000000000008800000000000000a000000810000000801140000000005000400040010060000045800000010000008080000000080000040002010400041088000003a220018844a82800000201147808006c00002000c00000000000024000000100000062080000004000000020102404010008040080000204100000280000000000000000020000012004000d0000020001c000000020ca1b0118100000000000800000000008000010200000000000002040000000000000c01801000000000000000000000000000000000002010060000008000008002088001480000000000800000000000000060000000008000000004080000080000d00000000000000000920000000080080000e200e0000000800004016000001000000000002000000000081000800004c000080000000000004000000000010042400001002300900000002000000000080000180040009022000000020020000401090404269c0400010011020060000000000000000000000000000000000000000000080000000a00000040800000258000004000000000000002001088540c00000000a02411600030820102c00800000042080000000000004007e000000001000000000c000000000020100000c00240240002021000c8880012000400038000822000010010061011002410a88000205000000050000200300400a04000000140129a80142562280013180d284021802000000000000000500800000210802000004000100000808280100200140480040000204020000000200200e000001000000000000000006080080040290100800002800000484000204004003000201004200000000000082430023006c2000000004000200285000000004800000000000020700000400000000000000000000404000008206002c10004120010442488058022280486480001030d0a8029468800000080101009000000008080000800000000000008020d000000000004008100000002116020000040000200000001008650000000080282c29450c7f01e00000829000008000000010008411000210040000020000000400000008000408c000000000000020000000000000010108010000008000040000000000008011005004000860002a5d00000042040000000008280800000001000001414005000250040100835420000201000802004102185000000003c5000000000000000020000000000061c000440085488000004190047000c400000001000200202000200000000000000000000000002010440000000000804001001e45000001059822000000000000001000000000000000080004020004040020020011000440020a214000000000000000000010002c24800008002000000000000001000000000000000000101850001000000040088a020000002000000000008100e20108008200201080000000200040140000104c00d00a0085010202201004820800114980000800000000400e28c8436402020004202290072d00828686223129f000000000000000000001000000000000000010801000080002000100300000000022000009002000200520208000400203000000000100024020408024004808450002c0000000010800004680000054108800400400000000000000001000000e0080080000648200a0000005000020400400001120004a98800a60100100404280000000000000000800000410020080402228250000054624400809831402104301a0100000000982060202bf000000000012013400000041001000000028000020002000041000880c0000a0000000000004122000000000002001b0a0000000000022000000000002000000040000000002800000000024000400001002008000000000000000000000040000000001000000000000010000000000000000000300000044000080000000000000000000038000000400080000004000020000000000800010000c1480110409800010840000000000000102030d4f0000000000000000000000000000000001000400000000802872600000020000030000000000000020000000000000000000000000000000000000000000000020080200000000000400000000084000800200000000000008000000000000004000808088844088002e000402001000000280ad0000010600000800080000800028100c140801000000804548011304000000000000000000081060c40000000000000000000a00000120000000400000000000000010210a0006011400000000800000000008000000008a8004400000020000022018000006801000154000000224120a10d602a00000000000000008c20111410029000000000100100020000408100008000000210400008000000040600030000002004400024044240800100010040000000000000810a00008000008001010000000000000000000000000000004000000000100000000802201010001000000000000100100008000004a0001800200200000000008000000000000000200000000000000000000000000000028045800000000002c000080010084000018000540020000024000000500000080000000000804402149000d00000000002004400000000000000000000400000000000000000880020008400000000011088180200004000200001020000004000000400000400002000010080002020000010000080000000000000001000004000000000203040108400000000000000000000000000020200018080800000000400004000000000000000000200210028082800000000000100010000001000000860466410000a020224000081042004000604000fc0008041210878000c000000000000000040000000001046080000000000000040001000001030000000002810820014001023800012800000000000000000000000000000000000000000000300000000000000001000200000000300020000000000001000005800000000400002000001018000000000120005400000000400000000000000000100021000000000000000080000001000004000000000000000001004000000000804600e0000002000000000400801800005000000020000020a00000a0001a1800000000000400000000410010000100201200000004010000010001000541008812604818009180000000000000000000000009008000400020043300258000000020000000000822000600000030002000000000000000000000004010000000080000000000040000000000000004000008000000802000070010000000800000006000080001000040000000000008028000000000000010000000000000000000000000000000000000000012400000000000000002000800000000002600200800800000000000000000000000000000041000f000025100000000100100000000000000000000400000000100000800480000000024009801400000000000000000080000000000000000000000000000000000100021203000000020e108140400014a0404000de000000000040421000000000041008004002000000000000000004000000000000000000000001000000000800000000000000000020000000080001000000004840060800000000000000000400408000000000200000800000000040200220022000000081000a78000200000000000000000000000000000080044044000000000000001004000028000e040000000000800200020000000001204000000000000000000000800000000000002001800000202000004800000000000010801010000018000000000000000000000004000000001224000014000b0000000000100020001000001010002000000000100001600200000000000000000000000000000000000000000000000400000000000000000000000000100000000040010000502802000000000010004000210024c38000000000200000200008002000000c200800084000088006000400800200000202080000100408004098000000c88800000000000000000000100000030000000010020000016000001000000000000000380000000000000001080028000004002008000008000000000020000000001a0200800000000000000000000810008000240000008000000000000000000000000008000000000000000000000000000000040070010000a00000000201a8000000000000400002000000000000800000000000100000000000012004010000000200000000800000000000000000000000000100020000000000004100000000000000000000000000000000000400000040200000000108001980000000002010004820800228000080400000404008000000000004100004000c008401100020450000100000000000000000080000000000140000000800000000000040000401800219620000120000000000c000000000000000000000000810000008000000000206100041000006000008000044912008700000000000000000000001010000000010000800000008000000000400c000400000000081e000104000000000000080001000400000848000000044a0040100400002000900000000402000000000200000080000000004000000000020008008c80c000000000000000240000004046c9c00100010409000000000000000000000000040000000000000200000000000011840002800000000000009100200a00b000000000000000000c0040302a00000480028000340010a0528000884e000200004010000002008000000001300000000000020000000000000152000000002000000000000800019c0000042000000000000000000000000000000002010103011000000000200000000000000000000100000000000000020000000000000003800000020000a0144000010000120000820010200000000000200001100000660000280490800200002010093317000000000000000000020000320148871000000800000020041098004800010000000000000000000000000000080000000400000000100000c0000000000001021800a228288500000081400000000000000806e1001090a234002a2004978080000020000000000040000020408002000000020000400408088c18380000010080100b02100200060000a00004010010b6000002000a10060000160000000114008000000040000000000000010000000000000000001000000000000442200000000000000040000000000000000000000000216000000008000000000000000020400000000000080000000000090000000000000000000000000000000002004000000040000044c0808810018000000000400000000000000000c08000020800000000000020000000102080c10000000000190000088200000040000000000000001200000000400021004000000000001000000000004000004000104005f800001200000040001000000000000c0000000000002000000000000050400009000010220000000000010000000081004060000000000420000800000000000004000020100605000000040000000000000000000000040000000800000000400000000020000000010000100000a882080800000000000011004000010000002020bc0000000000000801000009000000000000000100000002000000000200000000000200000000000000000000100000801006404000c00228009000044000000400000000000000000080000060b002000000104000000000000080000008000000000000000080000004004000000c40000004413800001011000000040000000000000000000000000000000000000000000000000000000000000018010000000000400000000e00389048000000003c00200000010000000000000000000000000300000000000a00000000000001800000000000000000000000210409000000000000000000000000000000000000000084000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000001402081ce000000003008a2000020000000000000000000000002000000000000000000000080000200800000000000000000880000000000200000081c00008080000801000058a0a000000000000000000010000000020000000000001001002252040000400000004000000000700101c00088200000000000400000244400000000000010002000001000080000010200004400000000000002000000000000000000000000000000000000000000040080002800000c0000000050010010000400080200001000000040008001001040010000000800002228000040000f800011000060000400082010048004a01000004000000200000008030000000100100020000000001000000210004000100000000008000000000080002008510004400028006900000000000000000000400800000000000002000000010208000800914000000000000000000000000000020820000400000000208002008000000000400493000100080004880000000000000000000080000000000a000104801000411002080640820020802010000000401110004a020002000e0200820f01000000020002000808000082c3000020000004000001000000040448000002000000000000000000000000000000208000002248005880050000000440040000284bc00020004000400000018004000000a800000000000000000020080000012000006002000000a400001000010000000001000001000000000400040000000200200008c00084020000000000000000000000000000001000004010044020040100008000020080000000001000001000009c00181000000000000008200000004000000000400000000e0020000900000441010230500000000000000000000008000000000000000000000000000000181000004008000002000010081000000000010001000202000000000000001000000020000000002008044000000000000000200004104500f00200000000042404001200000000400008200000000000000000104000000000040000020212028804000008000440000000009000400008045024440850108000000002000000020022000002820011020008200000000100000000060001102000000000c20000488200000001000200085c0002000004060010006201224a49090040000000049020223000000800000000001001000000000000000000000000000050c0000000000000020000001004004e0022000000000000000000000001040000000000c000080040022000000000000008401224000000000008800000061080824000a051804000000080000000000900012c22200008000004000400000000013100000000511434400000000000000004800000000200000000000000010020800000600000000000000000000000000080000000000000401001800004000100000080088100000000000000000000000000000000000000000001100040022000000800110040020000100100000e030002203000004000000050000012100000000410c00400240008040402000000012000000010000000000000000000000000000000010000000200000000090004000000000000008400000000000000000000000010000000000000000000601000000000000000000000000002300000120000040122000000000100800000000000850004090020000000000000000008000000000000000000100000000000000060100000000010001004002081880000000000401004004000000000004200000100a011200004900200220c9c001000000080000100000000000000000000000000000000000000000000000004210000060000000004a40000001000000000001000000800008008000800040008080004000000000002000000e000a00118000028052210200100010142882800200480000105222802e604a03289000001000000e00000000000000000000000080000800800000020004000000c200000248051ad201a50880040111008440a00001114482880205048920100001084a4c80400000000000010000000080000000001000002000a0004040000010000004000200000300400004010000000010080000c10a0000008001000000000041000000700100a042e00084008082010000958008501000001000400002000200208080c100000000100100000000000022000200104220200000104804000002000004002201010000200040200000082110020005800040210d000000000000000000400000000000000062006000411243090582104240008000108a1000010082000888220488048d0c220424c000000402a600446483e1204880850788
noncomputable def retain (position : Nat) : Bool := retainedMask.testBit position

noncomputable def longMask : Nat := 0x40000000000000000000000000000000000000000000000000001000000000000000000000000000000100000000000000000000000000000800000010400000002400000000600000400000c00000000002680000000000104001001a600e000c2844800581004180c040005400480000050c01c400001c4000042c2000152002102220c0040400cc45840200bbc01f900482000000d8110003a2c9c0040000360cf0002529f3dbfce0e040c1a9a84800185740c00015800002011c23da0c332f2c800010003a8e021e0436034201b3fc007818010000000336660800001ac8031e0e41c240b0040850000000218a0034c9ffffa529c402bc005e5002004055b8d327967ef8c00410038c104007000183efefc3c62f0c8de1c1f6138f000c60287e3ff01b585c4321214c0106ecde90ddeb1c24c020802309600ab37c002fd7eef09de3f7ff052309eedf50787feba36bec3a70900c9cfe06384f07029d842f77edfb8009f9fe802b67cf2960ffce3bd5400fdeefebbf019ee57ffa2ece5b3a9de2fa13a261043f7c8e00400f7e02c179890847ee56dfffbed800100717f91f6a5ac87ae01106064192818087c830cf380000bff9a20fd801d02cc1e0020f3010019e78fedf71b91c581fda5bab5fb82e00db149060c97f55e2f6f4fe8499ff0f39befde0f33fd1a07006f98ec50f36ebc261e800f7f16d9c4000011a930b2a4723cad5050e791fe00141b30adef1801fb810c1e86837f86d3016001011000020080b82efe106f89f7dcbddbc6c0ce9464d887f0007f9674869222dc1fd0fd07403edec8fffe987ff54cda3f5d61b309c1ff9f448dfb02cd4e1f7ffa818ce86b61c3c968771d4ee9f9a7038c04d901a4a0000000000000000000000000000200000000000000000000000000000804000000000000000000000000224000000000000000180080020108000000003020040000b0018000002000000000000000000004000000000000008000002000000000000000000000000100000000000000000000000000000000000002001000000001868000c0000000000000000010500012000000000000000100008009420000000000000000000000400004401100001d9debeab0f71bfffd7a8e0fec43f4fefe3eebfb7fff3c03f42b03304c0088000f41f0d0c499c008100c011fc4e981fe6c02c9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000686009000800060400002000000000000000000002024a000000080b2c000000000020000210100200e3f80041121f2218c0000400400000051400dc2010002000046803f000a01807c0004000080180200002d040001502818106683000020103204b8000000d0400000000001004000000080001020000000000000040010040000000000000000040002f1f9e007c1801802e1f98703287b6efce105cc015dc4c039f41446c2b278f0bf10753db03030a735656c0dbd00d80213bff03203e1cc1fe0c08bce2d00e260613e5cef023c7ff3c1e889981d3457e3378f1e18d80401c8000034340010863256800523c20fdc7840e90a4d0cbee102b4f006e64401e8e0001c0080707a00000002000c39f0e0c19c000200060b2c4128200801300079dc06d62dfafce3a290f81000340f7977b9f9c01d0e6fc9b6107dd8015c00703e182fa15c0807040000080000000000e7c0c0088c041dbbf5e014fdafcf0af60c390cbc3016dc3a0df4077e2d4e2400b59a871121038273930219ffdf865f82c30c4582003914206b1cf82773a373c06404010caa773dac001ae01a499f085223d0934000001ba0081154061500a44be4523b03ec21ba9904c8a2005c0220fffbd9d068b380172ee33594f58000080ffcc9041160840388080001d0d002880330800000049020801a2bbf006001040109034248001fa02020004001b4000d009000188105001a000507b980c202801bd016c80001d644100fc7a11b640c09809a83200001040001903e0e400c2d000000221993fff92bdfb587b80efc3fcff1c1743f4c3bb979dcf032b9d1e39bc5dc1323ea1ab9b000be74cb69809230c005801b0361065cc343dcd93f00798cd0e3ffff2406e3dc178a000100e50002001e280c41ffefa03cefde3d460238e05ff0e007fc20183f8260d20eed6103a1a10409c1848000048a0308001f0c02ce392226122381000da1d8f1fea03bca9ec21eff7decc61ffff80807e49e0fd3ce60398a4b440000060cc02001d8a00401ef80502a8001800ffad0f88900020000136028f075e00cc0020355f200870402868007500740807420000003ff801bdf0cdffe0a7efa5f91a4c00580404030040000020000000003fef00a70707e30b9618000f80004f888100063101de0c44380194e43940a008e05dc21f000888501d9d82417800608640703060004c0c07a03022084f137e2280dfc7204124263400003d8b1e85001e370b859ec243d41ce2022f6100782e3f701800600268f8000582bfe516c3f2327dd0244df04385672c11048201c8a72f03e03000104400181cca0043f603b15ed421810068c0000c1e91b622201900400210014000000001b9c0580800060040be0190900cc1e840001000000000060220600001890008100118ccc100000001200000286141a01820112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ebd1907e55ff5fc0fc67fc18f40803fc07c00ba50fc53e697e236e41fdf7b0ea607f07f9169f77f4fc05bf05f5f3de43fe7cad541e0163e434ec05f12fe7ef03fffe3bc3e34970502b79f1e85efec1700c49e6ac9732800200fa30cef11571f2d1d9750f5672fc000000feecf9fffc5ef4fe5faf85b0f00fe61fbcb42f2c18141f983c71823401fbfcfc7e004701affc1bffedfe0e8f1c2003b1029ea04001f44c022c18000007dc5c06f5a3eeffffa3fbefd800f01e18001fc3bf0000030febaf803f8fff7fc405fe7c18eb8a3effbc2fe300000b9ee80000420000150a0001c7fc01de174180000061b8380c14010c80150000000b80c01ee791022000cd20c02fc307c8d50f1111fef20c3c0a081f286022420000be1fe7f000d39e070010e6a00bf542f80051026be031b66c2000f3eff810fc000000000ff07200000200016c8d000904ceb5fc109ffc6d3a0002489000000003e000060356ff07dc81a0000001e00001d00b670000009fe17fdfff577c00163003c7f80ff7fdc000047e708ca480000ae042800b00001d3590144208678020000000006e200010000640000200221c18bf616e8023c00138683f80160146428c0ff001c072060177024db5e662386b800000006018bc2dc0e0010fbf001f9d0400010741a70806a0287f00000000060000000001002222be4928000c6020005a1fdc211011000020bf223f8fc2c466924fe2f819796b70190f4800003df5983e01c01fffbfcc0203ff4228a10b55cbe73667df6e00167ced887ffc1c17ffff7df89f5dcfe704ff92c0bd72a042dad181c00470c2007bfd32a0111a0580e41f7e69f30473f1f601ea4081140210020000631644f1950c00000200000c01b90c18710a000f20344000000000402801705011c00001e28c02e1801ab8f17c3002000204006a1839c3c000061f000821200000000b0385e75e127f80008c3e691700047df400019e40901b0e49f06070e4cb801800507100d72cb024076fbcf03611f1f00001f0e4188b05006660008916f00e704b3e1264f305fcefdc33ffeedf686caa7efe07d8100787e0102d0b8316c7efed000868109c2487e9b4c45d7a04b9c401e0041494c031b443002910700880001484eaf0bee2005d1e214813204a597d0a00df3de9ecfcf021200786b9400200403860075000138836b1807f002085100e012273d07a1809c000668100fb503e4785afbbca28002fcf00020af1381f805df342a4aedba70043c0e03c411d006a814b38796c485876cea6c04130a8180000000c0009001c104fe91b9c2480482000391e3c00932947cd0008100a4771f7f97a2d4bd89b4409169aec0000080007000e0441c013828873c3f0140c078004080002a10000863022f834000c80028000000021dd801f9e7f07c7a0fe8fb803ac741f80f36d8080041010000010f6a9ddd3e7c9a012229a02809ca11f92cb24000000001f1e40314006e02106930420000000060000fd00d99ca46e21000000000068014320000423aa000cc00000000801046800080805a04141840000016000040080671000802800e05529800000181d8172007d80407c3e0d428381801000531f804000000000040001e0900388004408100460018ca00402080076313a3e1c300044007d04069901a0021002f97cf459847db76e27fa7683460cbbd3a81ce4e8000000257c8ed42040080000003ce72ab8dcf40e9ac0268200e846e6d400020403e147379b3e81f3cf23d680866e51caf01ab21257df8000080820440840001ebfe0ce90105c457fef50007e03c033c26e4b1cbf19909972e41fbfe7c1ff6029203e408078216cbe8cfbdc804007a0108140703cfe01dee3a25a22fdd2ec100823140013a04005c340098d9fbf6bff9f87f3deee303f7dfbf0e1e03ffc0087fb62360f701c87f4a373ba6f5ff877c6457811d80e07f82b95848f9f1cc17488075fbf4980a33e62087804fe05f6c30eff09f57079ef802ff66b747fa701d407df7f1f7779fc3eec3cffee98effe7fef3df7cffcfe6b7fef042e3c9c7f701e87b00e1970fe53e47fe58ddc07abde3d01c7a0f7b3fa8f74e3db8bc2bac3c378c40b82ce07be0f18198604ec1ffef87f8fb687e143f9907f1e2bfc41104087f9e8f98720660e04109807de8df0ff9d77fffefe674dff965e9fe7fe1703c61cf860df9d631fe560e6090603fe113a2e4b778eef84f30f759b0a0bbbe014168009212003c6438e3c372082041003c3f70baa07c19072d010400632040d3138800001f817c1d2ffcd0b9bfc7fff9ffffff36b804e51c7eff27d3ebfffffcc243bc4fc7e3bff7d66dfffffcfffe7fffffff8dfefdffe14577953c1bfdffb9fff7ffff7fbde01e73dbcffff9fff679c7f3ff47eeff7bfe007e3f1dffebf1efb8e51ff83ffbff1f78fbf713e9fdf3ffdfcffcf3eb81a903a37ffaa9c2f2003857f67a3f7e80b93104029b3041a9c3fe3f05660056b83a63b281ef1460080001d18441a0004000010810004800a0544c0000000001c368000a60001f23c7b300184783f860018b51800f8212310101a0001c250cd012680001ff7f7f1ff9fefc3fcc0006000c30001008000030010c10000602ce40020cd00a10e0000000e040009df88df30301808007c2208810101000003040007bc35c56370c8001a002a0e905ac8d87066301f7023d3a0718fe267bc85cc4f26314028c007a983802227c52068002080ff97008fc88000bb80028d08d94430860000281e609cda1000020380000a39120b00ffffff1f0e21000c4800800b1e267a0000720002000010000800004000e3ca40c8049a08000007f10e43878e1023e0880c81c8063c11b71803600c0902846bc599086e39f0006036482e2044458da060e08f82197b010040000fbffe7e0b74089275e6c00fbf7fc7fbffde3ed0fdc0ffff6f9dfbfd7f1f7d7fffbfeff2fffc1e70fc7bff2e87e9cff380fb8dbc203defb9cf3e993c9fc038ff0c39ce2b1c8e780fe60fd808ee00404038818000070000fee9b2015f1d560c5e7fc476bfbef8f8fbf81f67bbf60f07df40e5ed5f1d8dc68c0516ffbfb0ffd51b9ffc3fa004406301c40000090000000001240400800c620004dfc004106a880104000007e68af000c7c1137987ca4ce7c000100002000c2901daf3e7f8707c3c020e453ee3e363be1810ee002430130079ca8a280002d4179f0284639020630d3f40483d97f4cb6005cd088b579b3c3e95a4f87f78064610e7e73b9d2c0bdf01007d00a511fed81c288005ffc8140081c5037f3f79ae350c8820400000471201fbf4030d8011c5003aec4883006c1e363fdf85583fc386e47ffae1d2f2f1b5e3bee04f838820014e3580050002108482104001022c07902284ca12800400804424fbf13fe78209001f8cca302508180853204363a2121002000100406a4444a08803641b40407740367fa245000010101186020000392000c820000010001004a0ea402804388fac44225a012027e7e08078225f880240103ccc90295401030300c260402080242108400087b8c20404d283c10330cb00121c173eaf3796bf8a000fcfc3a88a6fed2804660018464c07a400a325443e0b03210fe6ac0000ba3c1a0982100661efc1a0d97aa40f400002701e0660001cc0022040013d7eff97ffcfb82fffffc8abab8dffff5cfffdfbffccbf04a3f40007831ac580fc07a43d477410007b8a23c1255f07fffffe1121830400e0210e040101003c0f9f312b83c0200c000013fff3ff7bffbdffa3fdfaffc3bffe71bfefbff9d7e2e7c77c9ffffff07fff9fffaf0e301e7ebc1685b8a07e00003dfdcf80409c01c2401d1fa8402101093f1bc4ff7f23bc01f7e77ce3e7f03cfcbf8b5baa3eecf7edff979f7ff7fdee7cff7fbfe09e41ff7f76d9df6ffdefbdffe7ffffffcddfff7dffedffbfffe7ff27befc0ff3cc6a03727c2689c1d823f7881b7ffc7f7c01e0769d8322078bf0060a01007ef9fe9ffc013a039f3c9f03769100de34021e65f88fac0ef20373020e040eff24420e700395e10f8610850b2880002000ac7fc7e7a30fffff8e7cc0c1de78f3ed041803e000f640f1000004041a76a04000c59800de1c9011fdae220005cfda790011503fb654667808001180000090800808013bd48064c4005000000005e60000050000900084f94585a044007c61ce050338c902c6107705000807891c04801ff4360204f97c0188301815e32770c0e00002020000f85083efd4871eb378f20fb163fe685a207325863225f84fe0ff7f45ab0d0bfa59f7cd001208870249005199005600b3984d11221da0001084984b7ffbefffe004021bfbfcd7801ffff47c291e850d1eca8068be031e1cfefc3fdfbffbc770ec473c0d040fe3a77b600001c2001c1104c00700defda03084fe2c0723ffe050020002f80010205c788409dd984410007420d2605020003e141002b3e41df7e04f000008cd08047e0f63bc0000800000862020080034a03e10a2e04038821840f00763d8002380238677001940801ffc7990cee5400000f2f8c432ee1ef0e0c67cee12e0e1e002203c000028d4c3000fee0508f9fc017000090641b002b8c1023e2033712517ee4c0008001c4082300006a321833c08092028400ff63f008fc4c03dd05e00623880001301e00a7e322a0034624000209f80041c2f0c410dff7ee446ad9f0724047fdff8d66d34a07441ba8381a3c253c2090800200682204403004002c000200a101000008027e01121ef7f0ffdbfbdff901668078ff9fd070ffffc9c1d7415d1fffc3febe1b2cffd0fb78798eda10260195d9e5731644881e6e3fb866238fe42002920e71c480000c986803c2098100678707e1a80181ef9fccf803cfd8efe7f9037cfb21c7a7d3607dfb63fe7fefeec7aff86fbec0bc7f7dc2207ee9fb449e087bf7f0771e2888118138a585c410051f08ff1e23ac104c819f1f73c8bbf32eac014a1cbd264fb87dc60d78caa23d0fdfdae643edc78a4025f60fdb2400c807144030000800000ca18271858e0ec2d70f41fba0103b431dfa36105e421fe7f5bf80001f27c22c6eb068c9b05001f7ed7bffbcdc080481006d6c00e006137c6e0400d380000902ba0280166188189044583b0f03e3f20e96bfe8cc0003934800320040003e1ec763818f008303390f982cc84fc989008400001f8fc07bc7fcf5eff13bc40000003ffdfcfd9ff7f703faffd734a7c1c3980228000b000001004000041000000000a1b801cfc2087a6bc8ca700d1c45c0668c01f40000df7eff2ef21c83f28e606640fe2240000858048c11bd834fb8dd4b9c1086fc56896e822112ca00c7085c28a185ccbc4800f9ced6400321e3200001268204d0558380f2082000400fc7880248020808400039f96a5836300f70348398e0800406f39bc39e6ad83efdb1ff3ff60e82e719881a6f9dff7f2ff7cefc60cfd99e7c00240004800140240b27c864638300f0da7004033c10a019dde10b7c1fb0fa08ecde805b9ffe037b17fb8e4f698354ea7a3ef8fc5067350816064ced07ffa80c00300023c46560606be2d81ca00000080000150b7e00f8003f8a22f1dfeaf00080380e803720508618e781f0443b00aa2cd40c024000000032000008028000840181ec020037e637ff9ff1e911c7f423f1007b043060fe0e22aea094fb320a86398fafe9ad9ee1c1719de80081012d38a00ecc060079f38d010c006000900c060f00050f479f08109000227b5bd0381e48bf81081097960432003d4ed02802e4979506ee448ce8bc1e5c87fe14dddf40f708223c6bff9fdef3e038db5800007bd200fc9d9d8493542c0fa25a00d1421234673c421fc7bf8400cd2002edfac9d02453020aa1400cb003103b6f5191ddaee97ade1354003800000005c00fd0043f1c0000000000009e07dfe3b9feff8ffdbfff87f5fedcfff4fd33f79bff7ff80d8a5beff3fd17fee0f3dfffcb27faffffbffffe1fcde032180020185e07080687f879da407f6341a0ffb44000ea6000ee11800f2008237e10f000000f9c81f1900901fe423c8241d300008001fc8800001008000001c012005c0844c01c44a11f32d41819a02f1d11e5f0cff0501a3c9211fe02a3eff01edf1fefcefe5c0a3793a3439c237248993000103df4036832c2fc400580382120000b000c26007df0f000080b10400009b96174020820001235e73200320019f1e0000000010040201000000010d0001412102643f7a0f7fcfffcff24be125400280080003b0201200115b800008002f6ffe0e1c1e00206002010300002600014820001b23a2307bcbc1065403fd3fe73e349e007bff023eaefffcc7e7feffff07d65ff07e87fcc7e7bf23e1f8a9fdf2243f7f47f5c01090d001100170e00881cf2ff66037c0f1ffbffbd99051d6bfd16f14ba05840000840edb8f061a4e18f210041303e1cc3a084824d3c08dd004408000001f8f9f67d3b534fd0e72475e7b5f1f16888ca000251e37d9de3d7dcdff97fffbfe7ffe3ffffff765efa9fb2f7c6d966709fdcd7803efef18eff907dfa7fdf9ffdfffc3d1fb3fa1feffe7efdc079f3cff3db07ff00fe0704a0871ecf8c24764908c03346b0001100c603a1c538e40180000c80007e007a700f61e0403f170e004a00800d1f92584d058ff47e0810881795086580393001c009821f8e0008800001f8100c0a0a40800276788704851d04000320000001c3c7c28bcff88f2691dc7bd983d0c00fc1141e5400240044100743e5ec87c7f08d28e380011c1f0f303880830848fd05003f7ff3a743846118443a00080003d388d4990df8b251e0ec3fe1b6203c049b3164620318c044eb220460ac1639068647e332f0725f9e0e845000eb02d8ba417d6bdc073cf6780038f013084003810101e400a010bc1fc786e0e3f86043ec7fdf3f6f04100800c280070adc8184804080100037e83c007dc002000007000004200003b000000e0001c80008b5a7e0c03782000618407202000e0033ff4a1440c2298800040e7dda18040070210092c009de2723810004800000383c433fd9a7000106010704678002000200e41a8384001e9fccc844000c4b353819f3940033980361e1c0103631b040570202ec001106cf080468e51f2000000003f203c222f0237007c41b8230001898030e0200234548708000000005108320000000001be0647f4007033ff2780863200000014100f0cffe600b990003c080000800000003d77200078040007c30000720000ce240007dfe074800000807a0810030000008000040bfe1ffc0c2fb03800000007df87e2e187dc001c0fbe017f8ffc080400ec0401feffe2ffdbffbf8de7eba801fc0007dfa047fb1f4f8802c017fe4040c04022000001ff02477e0f80bdfe00003ffbc3fff0024002c0000ff3ffe803ff0fdf07c084001fc3a6e807ad8003a000000f6382efe0edc17c8403ff1000000000ffcf3d0c1a000061c05c700606bff8e501000fc271b38000028037800b96feff7e98dfd7c2bff7f199185d8003fff4f0f4d91fc020101f99d648642b2b0cd68000003802c77019cff70301e327ff803f7a1607100085404101ef834fcfc1e63f601f176a3800480000e0e3800001842800c029073c03dc0e167c3f877afb8073618c80190230001cc00019dcc02001c700403e3b8700000000010002f9d711f5ffc7fef7ff77bf71f3fe502a803bec3198000000741900307815681820e4000004001000000100000003e0bef007f5d00100901440181f850280002b83120658580f8794377e11e3e0d28d1060f341e4000000830c5b811a40524000001fee000005f2c46204008c0800009dc00d9387e383402066200010c06083000104f98fd88002020204008000000681de3ac0000fa52417fff37d107e7f741c0465018a8278fe0408146300f8ee00a802821130cac00007f5ff8481803b0de7b03c40000000000000000d0189c3be901c00fef3f00de521334c88c74c15b070001001e71541d316d04d00023c70c9e5d6f26009e183f8037fd3ffeff511ef770983544831c307f779d800f28698e812200ef4ebfb15023ed009823c1601076229fefd241e982d261c5fef87ee6e58ac0b0820effffe5cc201790400b8c40020000ec000670ff00587a03b3ae010140e1f5ac75d3801f7f825e46001500eadc0100000004e0d40037b741be8000000000081ca3b810c3c1e0cf607af853f19fcdfdc3e0e37fe003f3837fffc1fa021c17dbe33c00300ea00c20131400619026412681000808208c01c3cce180238180bb10680c0bf8101611ca077416f25c0c5010183898103a34834c1e9e1fcb2c7f1fc1ff8ffedfd000203a805c0c7bfe5807e01cba96f9805ff02fcbfc79ce5480418a91848000000007055f75f8fdee1ff01e02c1f8ff7c0203000038a0c083c7d9bc3210c0c00029842801dd1d5be7f3e0103f28d75011b3bfcf8fd0861181fe480acde930844accf03bd42c9ffdc86ff94384157fd83fc2f33eff357364d975616cccc68de370cea87bedc33f03ff83fd83fef0094001411846a7cf30c4a08203300007feffa77debffcfe02e3a14fc18f74d86cd8fc1f4390b1970071a047ff5eaf03040dbc05d00320708021f7fe76010023fffd280b8170682090100064000805083021a040438ffe89c7420cd33fbff7c0ffd20607ec061ca04057b9182d40620020198910f200c4cb17462684e1cfd16373f3ff8c6fe703f0d0658814c3d8f7c38e6113e817981d074b043243c641f09c7d93ef78c4476c84012f79a2431324520c7000770c01090201074ece05fce600b0f3eff1058430000501101e1fc1a3a43280000800a42fff4f9ee3b58d41c8472420ba03e87e7f79abfa79b1f98a207fffe3a304c07c203801ff70715ff8636b30261fdfd08803da90df647b849fd044e17a11d1f5df914982888fcd80ff4147c0a7687040003c63b86cecfffe7000d4043602ca4367611fffc0e81dba200024b418d7f4221c90c450c0788a9b9207c28fc4870e093f26863214042439e0038b40e8e3cc6577c6001c3f412411124080851c0651e10260100a8193128420618f41d9bf1fee2f7e2a84962c45818101fd42d1d91308e0e0003790efffbfffe3c000b2006f2830000114d17c54999511108bf62801de02732003bb01e5480840efc8533800b2907e03dc0597c0a00030000101cd20a924500803d6ed38820040003003a3ba80c4200040078b308800313000080081200028011c00008181211e9d112000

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
    fullProgram.check 19 initialBoard 69806 76751483715098673 = true := by
  decide +kernel

theorem bounded_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b initialBoard) :=
  W402.OrientedMemo.check_impossible world apart W402.MemoData.retain W402.MemoData.includeLong W402.MemoData.pivotWord
    W402.MemoData.referenceWord 19 initialBoard 69806 76751483715098673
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
