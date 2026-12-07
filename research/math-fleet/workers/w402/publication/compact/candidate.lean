import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Init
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

/- Candidate-directed path pruning preserves every genuine unused neighbor. -/
namespace W402.GrowthProgram

open SimpleGraph NeighborBundles W402.EndpointCapacity W402.EndpointMasks

def initialLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  (List.range board.size).filter fun target =>
    decide (2 ≤ target ∧ target ≠ pivot) && !adjacent board pivot target &&
      !saturatedAt board.size (matrixRow board) minimal target

def initialMask (minimal : Bool) (board : Board) (pivot : Nat) : Nat :=
  unionMasks ((initialLabels minimal board pivot).map fun target => 2^target)

def prunedLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  let remaining := pruneCycles (namedNeighbors board.size (matrixRow board))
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

theorem Placement.prune_actual {board : Board}
    (placement : Placement G.Adj a b board)
    (free : ∀ exponent : Nat, 2 ≤ exponent → ¬ cycleGraph (2^exponent) ⊑ G)
    {pivot target targets : Nat} (inside : pivot < board.size)
    (present : targets.testBit target = true)
    (edge : G.Adj (placement.name pivot) (placement.name target)) :
    (pruneCycles (namedNeighbors board.size (matrixRow board)) pivot targets).testBit target = true := by
  cases kept : (pruneCycles (namedNeighbors board.size (matrixRow board)) pivot targets).testBit target with
  | true => rfl
  | false =>
    have shape (u v : Nat) (member : v ∈ namedNeighbors board.size (matrixRow board) u) :
        u < board.size ∧ v < board.size ∧ adjacent board u v = true := by
      by_cases valid : u < board.size
      · have pair : v < board.size ∧ (matrixRow board u).testBit v = true := by
          simpa only [namedNeighbors, if_pos valid, List.mem_filter, List.mem_range] using member
        exact ⟨valid, pair.1, (Nat.testBit_shiftRight _).symm.trans pair.2⟩
      · simp only [namedNeighbors, if_neg valid, List.not_mem_nil] at member
    have hit := pruneCycles_removed (namedNeighbors board.size (matrixRow board))
      pivot targets target present kept
    have forbidden : (forbiddenEndpoints (namedNeighbors board.size (matrixRow board)) pivot).testBit target = true := by
      simp only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
      rcases hit with four | eight | sixteen
      · exact Or.inl (Or.inl four)
      · exact Or.inl (Or.inr eight)
      · exact Or.inr sixteen
    have blocked := forbiddenEndpoints_sound G (namedNeighbors board.size (matrixRow board))
      placement.name board.size pivot target
      (fun u v member => (shape u v member).2.1)
      placement.injective (fun u v member => by
        obtain ⟨hu, hv, positive⟩ := shape u v member
        have small := placement.small
        exact (placement.holds u v (by omega) (by omega) positive).2.2)
      inside free forbidden
    exact (blocked edge.symm).elim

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
      G.Adj (placement.name pivot) (placement.name target) → 2 ≤ target) :
    ∃ pair ∈ bundles (RowClasses.groups board (prunedLabels minimal board pivot))
        (21-board.size) (required pivot-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let labels := prunedLabels minimal board pivot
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
    exact ⟨candidate, placement.prune_actual world.free inside (initialMask_member.mpr candidate) edge⟩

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

def guardNamed : Board → Nat → List Nat → Bool
  | _, _, [] => true
  | board, pivot, target :: rest =>
      (pruneCycles (namedNeighbors board.size (matrixRow board)) pivot (2^target)).testBit target &&
        guardNamed (addEdge board pivot target) pivot rest

def guardedChildren (minimal : Bool) (board : Board) (pivot : Nat) : List Board :=
  let groups := RowClasses.groups board (prunedLabels minimal board pivot)
  let choices := bundles groups (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => guardNamed board pivot pair.1).map fun pair =>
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

theorem guardNamed_of_real {minimal : Bool} (world : World G a b minimal)
    {board : Board} (bounded : Bounded board) (large : 2 ≤ board.size)
    (pivot : Nat) (inside : pivot < board.size) (old : List Nat)
    (oldInside : ∀ target ∈ old, target < board.size) (fresh : Nat)
    (room : board.size + fresh ≤ 21)
    (placement : Placement G.Adj a b (addFresh (addNamed board pivot old) pivot fresh)) :
    guardNamed board pivot old = true := by
  induction old generalizing board with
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
    have kept := before.prune_actual world.free inside Nat.testBit_two_pow_self edge
    have tail : guardNamed (addEdge board pivot target) pivot rest = true :=
      ih (board := addEdge board pivot target)
        (addEdge_bounded bounded inside pivotBound targetBound)
        (by rw [same]; exact large) (by rw [same]; exact inside) remainingInside
        (by rw [same]; exact room) placement
    exact Bool.and_eq_true_iff.mpr ⟨kept, tail⟩

theorem Placement.guarded_children {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (apart : ¬ G.Adj a b) (symmetric : Symmetric board)
    (pivot : Nat) (inside : pivot < board.size)
    (ready : pivot < 2 ∨ marksReady board = true) :
    ∃ child ∈ guardedChildren minimal board pivot, Nonempty (Placement G.Adj a b child) := by
  have ordinary (target : Nat) (named : target < board.size)
      (unknown : adjacent board pivot target = false)
      (edge : G.Adj (placement.name pivot) (placement.name target)) : 2 ≤ target := by
    rcases ready with marked | full
    · exact placement.ordinary_neighbor_of_marked apart marked edge
    · exact placement.unknown_ordinary world symmetric (marksReady_all full) inside named unknown edge
  obtain ⟨pair, member, actual⟩ := placement.pruned_bundles world symmetric pivot inside ordinary
  obtain ⟨childPlacement⟩ := actual
  obtain ⟨capacity, labels⟩ := bundles_members
    (RowClasses.groups board (prunedLabels minimal board pivot)) (21-board.size)
    (required pivot-count (adjacent board pivot) board.size) pair.1 pair.2 member
  have oldInside : ∀ target ∈ pair.1, target < board.size := by
    intro target selected
    have grouped := labels target selected
    have pruned := (RowClasses.groups_perm board (prunedLabels minimal board pivot)).mem_iff.mp grouped
    exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1
  have small := placement.small
  have checked := guardNamed_of_real world placement.bounded placement.large
    pivot inside pair.1 oldInside pair.2 (by omega) childPlacement
  refine ⟨_, ?_, ⟨childPlacement⟩⟩
  apply List.mem_map.mpr
  exact ⟨pair, List.mem_filter.mpr ⟨member, checked⟩, rfl⟩

theorem guardedChildren_preserve {board : Board} {minimal : Bool} {pivot : Nat}
    (symmetric : Symmetric board) (small : board.size ≤ 21) (inside : pivot < board.size)
    {child : Board} (member : child ∈ guardedChildren minimal board pivot) :
    child.size ≤ 21 ∧ Symmetric child ∧ Extends board child := by
  obtain ⟨pair, filtered, rfl⟩ := List.mem_map.mp member
  have chosen := (List.mem_filter.mp filtered).1
  apply bundles_preserve board (RowClasses.groups board (prunedLabels minimal board pivot))
    pivot (required pivot-count (adjacent board pivot) board.size) symmetric small inside _ pair chosen
  intro target grouped
  have pruned := (RowClasses.groups_perm board (prunedLabels minimal board pivot)).mem_iff.mp grouped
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

def splitAt (board : Board) (pivot after : Nat) :
    Option (Action Board (Nat → Nat) × Nat) :=
  if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
    some (.split (guardedChildren true board pivot), after)
  else none

def branch (word : Nat → Nat) (board : Board) (cursor : Cursor) :
    Option (Action Board (Nat → Nat) × Nat) :=
  if highPair board then some (.split [], cursor.encode)
  else
    let choices := deficient board
    let ranked := pivotRank word cursor.pivotBit choices.length
    match choices[ranked.1]? with
    | none => none
    | some pivot => splitAt board pivot ({cursor with pivotBit := ranked.2}.encode)

def decode (pivotWord referenceWord : Nat → Nat) (board : Board) (position offset : Nat) :
    Option (Action Board (Nat → Nat) × Nat) :=
  let cursor := Cursor.decode offset
  match varint referenceWord 10 (cursor.referenceByte + 2) with
  | none => none
  | some (delta, afterDelta) =>
      if position = cursor.previousReference + delta then
        (reference referenceWord position afterDelta).map fun earlier =>
          (.reuse earlier.source (image earlier.permutation),
            {cursor with referenceByte := earlier.nextByte - 2,
              previousReference := position}.encode)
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
                {cursor with referenceByte := earlier.nextByte - 2,
                  previousReference := position}.encode)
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

namespace W402.MemoData

def chunkBytes : Nat := 1024
def nodeCount : Nat := 169648
def pivotBytes : Nat := 57786
def referenceBytes : Nat := 76512

noncomputable def pivotWord (index : Nat) : Nat :=
  if index < 57 then
    if index < 28 then
      if index < 14 then
        if index < 7 then
          if index < 3 then
            if index < 1 then
              0x698e3b6db0f2b903d24ee75597b5d5ff7a29dc00091000b91f8c948797a463aac9b24b2bac41593c90d04c4480c272cd10006dc0cc10381d8414a00086d849a604181280590ccb459e1f400b125457003059aa024b3304c04c006425028bb7164104f419249097cd97d4261277df6fdc51e7fdc15716e88b249296c0080246c361e8f01228551bd92925c9b49469c93629b4920882246924bf521b8480af6dc35b6e04ea72d76ed748ee0fb3c2b6bb586edafb5b04966990944d191325049c31322149f52104000e236b6cbb5170b75ae697a851110079c480905504202440c33c0c5201c000000517db7c0039fea25e2177f00085e21fe0194120880c51fc069c46be1dd7f05c7e802321e3e726d9deb2a7e71ca3a1340006831d61a05ee8c5164424f0332470ebd71fc7fdd5504605000a16db31bb27f4fe63586baef8cb3cac28ba8b05b7d1940c3db75b62c06d3fd1a64b2b686456c403c2ed558b6db6db79b7eadb64900002184016d8a8b76ab68351ffd3a536db8b9b0166be241b6f3a91f443a612cc61644ad56d9b55238351156aa08ad6da6b460f7f06000035168f030337d00701a21a34481a3c479bd16ad86b95748488a548e23a4bcc34934d23002d00500681d8435a29932d2468c01b7ded94d5e9a61b4528ad566c8658009669a4f24b5bda422e24e3e52456491c31d4a6ca0947dbefa69f5f6e6f83d77ff5b6e1025978af4cac5aba6140c38f770000071f801f8d40006006b68b40800ac0df73866430c30181c36db600008775244d9644ad40ba12300da251240a42001b6944495aa0db6969b4952062afe1207fb6c06688ff59acd3265249e40e8bc3b5d43a6db6674fa223ed100204437c115c001980021111361e1e0c0f4841ac4e0196064c71f8ed8e35a5c01c8f4900c882acbfab42825e08b232e86486fa9cb0a027f0709c03fddfc26ab8748208102b3f769452421b008c18286011a300704c768e0242e0f45b0b61d0e0a1002623024802002c80030039c204ded6808b6885c1807b01e80a5c090450846081ebee3252cb404049b904ae91e13cb45369ecdc7b39f09410741575e04aa3923d2c52d8fbd684b5280116af49200000040fc0a49aabd7dd2bbff0e8b9a3d22163cf474bf5f986a24974b25aa349a6eab2454b24a4194cc892cadb22913a2ada092b4c80001032b6afb423e7eeef13bca692790b6d459ca74aae81c80094d2828a4da824110aeb6d083192ea8346fa80a12d36c127f418502925924576180215152a4d59111b1487003400245fb470221184939122e521e2edb19914443d8b89d136ef124006452463248484dbfab41167524aab88732f256eef4554c24a6b7ef2828136d87ce4510b06402f3420238000861de598400084ccd1e1d4450881640000024480337e0036cc23667029000a92ccc00000
            else
              if index < 2 then
                0xe9e71b901b8308045bc20d6520e0e20361f6dc9004242407e301a21303f0e40800a28b0e00218275cc13092fd01800523800e00ba001c3370c77fb6d9c61a4e01b917fe370010ad2b062830939f87a5901e422f825df9527712890ca4f909b7f0e99de7ed0eeee91bb80005a0349168f327ddd6740a60a4f712046668ce930827ffbbb226186c30da00dc6b0cf5aeaed2b3f8d981212f12490a4f04b4c105a915200a7124d2442200c36956f27644db6db707d544ecac4c90b244dc730a0092c0464b07244c1081ff804914da9123060979158a5934132cca560d86259202ab629555bae10ab2c229ad2bad3b02003930001058006026f4950018019200110034258988c88341008efe0814626220a916a18311e506cf00269146da4930b0190c900e07600f6d238e8af5635d831a5ade45418203ff84b60a2c028e16b7be943007030138853c12b6db6e36208a0308345c9d6db71b8eb4c36ff00ca84d22099848049c960090024d1ac404ec76008582388d4a2ab3f1a380008db50386001a15800d86c5684b44b649a80241b22200c0000be8c04d40019e2da04fa202126004004460000003903700020e98923ad0c28660950e08236a474b98060658eb6e371b23ae96e419a92d96781ecb62016a1b446a9419b346b90f8030c1a20331d6cd697f706cbeb4c68d14140c81c4d6f96387a70122209d393a0467b25bb06d824b099281048004000b212813030a88ed12008e0400c0e180000790d07c205d23e36eb300524c412c94c9080108191862a8c05d8aa306288cb8b0c00d600c76d36d8824928b69adf02500402401e0028f5400c0603bc744e24f61c10c71b7e8b31f97226dbc1f439da34c18d68489008009bfd1ede3d4175585d78b7516ad45f94460b6158ed0eb2ff658a124eb8d37236c000212001452360333200086a3240fdea00bc0c02c40ab198eb082c105007b9f03801e4558e42a50110004ff8bbfa18731138a37fffd9fa040091962b021104722923024124a0c0ec8797e0e770061023f247d80121a0441c4083888804d42a82c6182209083c1c02f724b740180506cad5c2e1471987f3add26923777836280da457c1f50170d6edb0e05a32888880a28cff7d111e446cc6b760db3fb7e3bab8e21d99bd2316c7fc175928a447d00247231ac16e1b0fad146a24f4209c6dbfd23096492d4d86e0ff0aeaf8208dc9fe82c926926633235626ebb6b904a992b358a296d8e30ed76553405ba892d0001a6d7befde3ba78f19a222236da2208733f7e133b415827ab444f060502020430295b2c65a902101bb7cf0070f9003a0c0f0502c12802c820936d2a44e9c451b9743525120414281ffb46168b21c3e6c4dd299c8ca4868262095004480403030c2d9544510a408d110595758adbb43d8573f5732b9dba24c20c16162646c431398
              else
                0xa9a706f03bf58e4dd2d6db61b785a55d5a6fdd55f77257d80080e184564493cdd55d6e9b6dd77dffb8700feb8025885f684e40296a9e2a51c6eb6f3765620bb6a08db0cc4028c5ac80010015a08515b805b69140b4806d809b143669537aec75b5516ddb04a8902524260152c24aa0924124015322b2440069495d3a408c460148005ae4b64b6441b369740cdfb6e4822a2042ca4aed800105849b265a5c2d4c5a9249c922a407a64d685a6ccc007276e242d49b21eb50485e9e914f354ebc97fb5fa6546fbfdbae18365a5942b5593d299b2fbefc27e305a8111b5516ac4d866bac8e696fd93754b3a54fa89fe969d1a0834031d3659ceaa921c17543a240ec1140eb16d763984f759b4f3a48dedc8fc048002a0848263830188d80ec80b70a55096400000000003812008210405008030034aac8011036a4ae4d2056ac10badb4ba00cdf16e5764e2cdc96d901a66d20905929d70264db683e93c9349b79b6a1b18a9b493cff87db04f4ef5ea467f7dbbfdff3df7040e3c6c7eefdfaeefe24db0a3222e06906e265b2ac4d092c4c010e0c4d6d0856d024079b80c532549244984a59037b2691524893719755b52b430f0d9b3146a491849a924da9dcebc408f49fdca0a94a1a000b6496d800012982924cadbe6b76bc4062513b2824b5494a516f89224f4c292e3bf48002dd88bacff6dc8271fb2a3b6db5adec485f544eaa836a50e24aa494d83604903706255d44982c800313001345280ce20860a3f26094093a25565b285724926dace44b669225100fe96524841030a80020d0005b6cb640a493247f9abc00026bc0fc77e165e3f32dd227efddddffa514a6570982a92b92b6db85d6a6967460b6fc52ea9fb6ed77f284f024371b01b56e6b3f9d37f360447ab0bb0c32c9fe79b19fe05a38326060d77c3fff6230fc780fd6b9eeff88f3f887fff11838911e21a2221a491a60002422b8189056e2d2412b4ae535fa9b9b5eb24d24c3ac2493682aad49549d95b863d1a022d8d8a31606842eb65a52167a1548fbcd75597a192c10604292492290f3cf0a48141a6c02061c6dbce2206408606c316b01a4e85e3f0a19aca0c3a4ceca40bb4b62d0dba9976a1005552a4dc5154d1896552894961128d845a0d0e4963d23b2a52961b5d8eaba5124a6a84cb1d2f4af0d772cdd6a32ca8eb98b90494a5481604dbb6635188a78fb536442868d38c021545fdb937ab52e3c7a5b2a0baa6f27f14a529ebf190e4e6d645b8c7bd4491cae4ec71b0e0d66baefb5bf85f15578c9f3c3366e236f1106a784d34510e6a27774b5c5a5cd8f109d528a6fae79e449dc57d3b7f6868434c536aff7b5806a61bfe7df79bb5cdfb22521bd8ec1a55292093610815895b2c071b752056b07c35ba8ab87f1d69b85bd9edb6fff8a613efd3197b4d9aa3ed10ecdb093005838
          else
            if index < 5 then
              if index < 4 then
                0xdb6d2a936928303620263305a175ff8ce4a243b436c969be0895b041086010060c89b4804d26c437b1d9ec00137600f78a06f6c7ae3f87fe010d02521aa92d8120721a04a45b76173a73d92cf1ff8db1dbc680767487f01b2ffe00000e21d9ec000006ff11ad9ce4689130ce118db40139adaa1080aa814e4c130f3764924d6c2e3f254e3608a49a1ff6291d027b792c925095653510093a9049c6dc75d08abb2924824926ffedfe898cda6f268fc5bb5cce18a45029875b6dc603c40104b24752844041485aa48ae0f624c84a82510d9b121952437686e61882091dd18c9a4f36c4289c624934e80e402062847421455906cdb155234d86ddb24240c50d5433883492493493e9f0d708eefe7e3374025105d08dcdb7332e8bafe4fcb8072032143769a2eb889208e51368ce268749bb6d71db0b98a79400400e713dfc5875d0e3814dc6dd375c458812366402c6e3efd88600460a4482eb66d4d00de0dbcc182476c734c3082080719f12427322bb43d36fffffc1a8b9808d6660e7961b8f70869981d0000ff2279ea0009a3066e3474de8830b7c5ea2146b42a2dfb0c05f5542ab5851015d46004747b6c48ade040cb1e4014920605e021ef0006f8fe60427c5bb083eaa0d4440762d38dc78ebf7043de0da5dc1cae2a011836da250d43973608144b4208d154933928aecd4f3cc481805b68b5db6842d12c92c86c9092481c6c096424910922cb2269030d36d330904868a1b9916da4d0503860d5005b4220cd85c482db64a481120610a2512c8abb6d8e601e6f6debce5fc3f38aaf2893c180e0385203c4088e0956444c259ae26d85a4600d476d4a0a48012d95191c92640612e41a49209305b0934d24b0f89055c48b686b4c246ac135b08020017349146a8890234186d8068109b068d855ecf361c82c932a2ca248924917927904700a0ac4d0a09490124a211608b4406d128d684ddcab65eb40020c000950902224ac412584d45968b84d80965534b0db94d35554da69ff8e9c812c9c6d6d165a6516ab9fb212d80d4555b092ab2a0827b25450a278e6ad38116258ecaffd6664600441ca95424925544e8483400000b1a6d06ac496492712c955fa5a22f2ef24b65beea32fb359a5b75f96dd0a64d8d28ddb1db656adb55b25fcd117a92485385405cd2dafbbf5927e449362d196c520a6a2b7cf574b1bdb47bd752f424d22920eb75b5a3eef361e6c6aedcb2a168d7bb421a50e44d26a42dca196dc4925134c37abb51b868b69264715f60481426002484b6002c45210050650665838691041609146101a876142111d46836ba164320330040c0005040005218164c215525525522b240c920625b60c36c215145450691649403654edd76da466c800375002446041006000831d7e182031a0172eb4189c92694dd6453ec258e8ab66d9ada7807
              else
                0x15400a0004e8173a8682cd11041e121c4d0a9418a38a640612e21924c3a9b74389bb748dda30b15800140b824b6c93412cb23d20144dbc48001c0200e50232ea28640241b034892cedb26954cde0b8c02fafb6801009b606c9b299100f24140a232280f60ad024145125722514828a64b242a851c85c224ce525079badb6d8308d46edb4a8b61274a6c0036d24da51c8c649329898dd094a248b8856010923235b4a06e36c132c844964890976b4a12b91aa98a944eb69ac83934c640e9385c2d332bb0b6cae3b43c1ed4e99c4941c05900e087c2418486e6e37013001305825d6c4522b2590d0220db4039b61507a50c362d1a8d85809140a138d842de31376106fb40952dd4a48ac495924904900228424824749dadb75a34070301c69268b52ab6a4d26d502b5212c93048c055201c0b152b32032832055557592436cb70d96569c8afb0a62b4292db236ab633ccd45869107311a36db4ccec7a55b4a2db881b086687c13582784b3253163757f509f611d121930b2d92a5686e34a26e26490402d4b2068a503522b1cb44040723ada48ca236c826a0c12124a34ed90d8da0a2d83d5ec190f7c23ad86eb6cdac9145ccc90351302012c12b790024c36fa9c4607fec3a6de7019f7803fc6ed245d305871bb1a6a54dbb6d8ac0ddf76d849376b4eda037e12809b79588c45ae588e78dc7a36b5edf7077db80392082320f03413892491d9e60c18e237120a289291d83470692d803da5b201a492d876940c3a1a42849248924a5d5900dc1f65520d0494921b4da8e64a256560934922a9549c0d0b68018b321710644da84a18c43126182731084adc419132812050e51a48b2d97494bd62ca95b7ac82090912590cb233602e9125b5cb6c75b5910c6db6d8cdf3e9649889f6761030d4ebb003613fff77db1c02fa7ec184400810612b1804c0b150113140e84004a1b00e54aec286f002642dfb473cd094580e52850dbe59117349b11f6db3615645b4f7a5b7553eae954484b894002291425034add694106f6bc3d8bce38e4a77d5c76260db32c27642b62d741c2d010ca72b126ab62a5809bb213ae348103a30d82db9432b81edbcddd4ae487e07bf0b280dd6d8c48028a4819e255a55101b6c16d2516762f90c1001eb92c89a04014e1888a84921981561c5bff7f863a2683a24d24f24122322367b842823990422241f1a816876da522c20c0908940700b4168838a388c4e02371b12db49949964db0040c5c921769036cf099202d01817def1ad96e9b6046596da89d6516673514c0f0818a3603e0d74b2c4db9ab7202aea236cdb8342a772a0545831c3699566f2c1a198aeb12012ea416d140d004d0482905a00097f724926b27b236b75daadf495a09d5123406af6de9100028508528021049ab6148400db7b21014921b6d2a412d8a1588820444a
            else
              if index < 6 then
                0x254055a0d969e6e0624aa492d8dc88cd256130926ac65a4ec78bc985b0a6cf9e7d65374f492c9a5a802129a69c345281184284a4092ab6db6806c0215083c98a09051042a128964aa00016db61482b6db70376db625a3146030c41866e60e46e9186003685620140c0119dad6922ac6c060ddb6db6db659900c0186037fc5b627d6d72459b114cec53dae20c16692fffd6fe6b36dfbf0a6dfa6ec1d709b1331d655ff7fb640e69e9b5e27ffec68335e37045241fa7c3f1f874bab9b7b770fc49b791368ffa97a2c82c03018560ae02a124822512428412828846086f2b6cc05e2921924d10251ee3a5b48092885038dc6222a385b69321b6b269b6801d0a0277284a09bc00a1025100eb610ad88930f3a1b6edb55024008522525400a08e91b6dba0092a0025b6edadc79a89b49e78671b71e5124d0da592492592a2ff3126111a6c9026e856e1f8e2411809d92412a12100c012c2ab6db6db6eb6d71590a18a29d6dd94420a9658906418643156eb8c219364c774ba394cd25714929f74fe3cce8badb6ff42d835936d829120a830935ca49a4ec8d6dec4ba65d64bac90013cc494a2b58d24826d0d920a4e923935b3c6d1d5b6d5520ed573d6db4ad0ab6e95a2a2a0abc393691b83a4d9a4fb8ff6fa360a89a8da30801244e089280b2486db6648150a3631634ad4356de4dd5a582db50d5b6fddb66df6db6925d26fb8c366b208c101be484e3146084c0aa6952d390b4d58eda92552881380d86e332d8920e494c89e4d0adba89da4b36db215bdb6da7eb449a38dab6db729a6db6dab6c160c004a25a9596a595b639f696c35c513b13892556c45a41184e61334d13c74c92b16a877bc9244ea6f75a55badb6ed5fdd8c9e426fd20c475bfb58aaccd67eebf444bf4f0d105ca217ca5b931ad899e6eb8d360815e024da406c144c679857a55936c4aa5b02428020866124d8302713486f3f718790c29c49d6bb0148e20416dbc20d2892cf0410620028038400a8b74944e0b2239020041382492051bb6952922aed18bdb6db224a36d92d921d929248cc888514568a704fdb6db2dcbf9326d50f2076db114aabb5202caae7658a4b4019592510d1b6568b7d8a493296cdf6b6ad169ecb02bea80c56424d00580c2924a650595248db324942202955776b6d7aa1a8fee5b24bc536cb0ac5933fd3da7e80db79a74a77ca6db6cdb14ca04da92480052a76e56daf55a7ff656cba6d36001d9b4905b40c307b816a52dd75240ff7fad6b693431aa3b05b0b12b75e104905969c7effacb7f22ccf6b3fbed45111ec078fc2cb7fa3a0be6ffcaeb1111623af8874fb8fa21140444199672e9651addb6f88f40b55db7dbcd59190924db7da00018a0701c2350b4f4ceaa11d12198199a6606df6e00010c386dde206e03c0dbff1018388cf0d09447dfc3444400000
              else
                0x9c0c1e7198007406100a46d2029104003cc42184420208044e121354b008921823db124819252650a1249000a1d65bac50100c175caccc0899b8d06c8225b63944140ac46d86868647036da202140a9208580c005030b5e0a9926da0b05a00b6265bf256a02955505b6820b6db64d04940908a28d401b606dd2d1b032b8e491d906d9b0bac44d48dc06aaaeb80a28683900a54a1dd3635c41000ca0d806121b6dadb54030537033042091c1110322f5000b049859b4936bb69b0b8ed57d0d93dd06d686da5104146db0b68b2ea00e3dd6dac36de16db4683692d1c6d9b62462d1b6186e230219ab63913b4f86bfafdadcc8d5bffdf027f2607ef1e1edaa215ca0a408048a7001028924944080d800d43414361c0591b0630a5442b14048000087181086de289249400010816820390061ecdd6c182050681006c3683664818046babb0d0ad246adb319026145606c1bc0601adb0fa5705939131618206216c1c32b42006244a3400a118025821670c8535626a0b2056ad845929036f09bc807176d8a4813c6db7db6df615b0b0010224901b6cf6d0820412488d0105436e3b1ac9b48ad249234e3a33d30d1f92464fde28e429db5acc3da23c261ce925934b74d124d01380c2486666b8f21ad26bf15508a780dd5e1ea6ea8006ecdb69a7d432fe29d259680cd948b6d33768f40f724c493f5af6d3d15534b242d36b5bae93e9ede97e110962621eb7d785d23c41c1200158434b86555434a8630256a592184880a52449b60466a1b67b02827434564d2820528019a8352359169d20309062c6030eb9237205a4964c26c1e9f0a6e5971845388ba1cb43889a8e2a491246a45b555652d93452d10860aa40b02f890a85054494c9889aa9a990612c934208912a24a0a349a8d548312ad60693a96b306d690371d7219230a92340092cb63614ac945cc526f4764c5d2ea340b6968b74d8dd02301ba0462b825a8d6432604da615a28ce43200d304ba9372b48ed4462373166273465c02580aa0902d14868109188a68d083442055512b4adb4644828c880e80cb288141200c48241899292691193c8264a4b24924927dacd0ef1b6e0bbbef91200c1a5219e61c6d29509906ec9129a481b1040c9aa8145c28020b086c2100da6af089d85f4c08c68c22041aa0c403013b20414250a1a55c28d603849406c00c1d2da02492d7264dc7270a79ac920845b4c92310068061c2886de79180e8c3ef48e26e0db46c604928a20a4813311969451bf7e206da344a550d26a0008225c08014c745a8006f146ceda65c215bfa21841904ac9045201b6c22986e261d66a6125005d7916cb148ac0852ce192b741b209b484910d25a5aca9533084b014220e32003004480cc81e3148786c321a4818770ca0810145806f5a0d260756c4000010904f861243510166a2a28834b
        else
          if index < 10 then
            if index < 8 then
              0x3c161b82d799e188048129a2c68140e224a5b105a04b607c80455540606d550191122b6adb696d1ac85f00ec01a72bea14e037fff4fe0c00e0fe2c8c4c321e007020031206ff6de9dbeeed112221a2aa6db3c019b40525db692ee00e23845a6dd9dcf6698824ba540016d5d001b1518861048298002041f8425d8c319110886d480a49c2304116b581d90224481169366c940659362d2d2da40b69000b6a5ee7580e924ca1008ad1001c60d6ded90a4d55b56ed9cd02126005c3a0c61f8e1a01c208e34fe71dfef3e0e336d160136a065d72b64b6487252a12d2d302e936c280240bc10207f50500d171454282421924911bae5649b3c07dfc22dd6816e00592da2cda8a30d3da4929940686cd47fffb44928b688145b53536db31c003f4cf5d2e4305b708f1c424147ce68056d6c823560828d901b204a0981b242701aa4518f630e18160f00f014680ae123bc777cd00111c0737b1ef7d330821361c0da32c181cce008706ee0d8983208d8496c81a094028080005844142d85b775c74695b45cd4b6e401cea75b105455496b60d7368dd4ab8924de17688f0ae6168089546da4134b7620091d7284d8344b63adb163d6d72b7e61404190e051209549b09b001b28d2196c33586cf05b250679e38d09112598d090402ee06c13dca132cba46eb9417f0b1a48aaaebff7fc40e46a1093040257ea89006582e6a001200d01c7b70c8d042124bb0368125d6ca1a35c3a4b164db6da4530e9724b622808a75e2586d6db9bcb0509a4f7f03f4e24ad210b46c14d0250b5330824c810c1cae48de196c28824a546d4722560440884128a98ade06cd6181250a482824a5381d612ac26258699127144ddb328db6da9a29906a3a6b58919bf3cfbc711d2186c36db32b860d9577e603ec036d9305043a226c401844dc0938ba2034852dadb72b6e42658ad6a030631368441801aa2694e2724424b0c26e00802826d8698112440a0108a08b092120953a000edb6b2406d8a030a80182098430f182126c904c25ae91448820081008245c2e308244202d06e34e1880007b6118903cb17f48c35180c491eb5e11ed2443e923a5224482b206680048e44a36a871249e5900632e60032e201a41d2a00ec63f79a09b7e816e8c0cfd01bf680b31c5d82da5cae0a1c4d44c9201625918c29911c49c42a0c148802c31349b56c1646e1200723b42170905c18db6b4301ef9c00b282149b6dad863301e7802034b1a22b68656c0124301403264095a60645822aa0a959209a1292c0e6d9540186000828364924b09924ada03513480002b009d8c1810448512880a21c0e1736b75b153906af5fa1b580082314edd5bfdee3e3f6dd08a02a4002dcdab2db75beb66e11d820965c76dc002b62c41dce316d924b25b601a58db02d16b5709249309249fc904454010c91c886c1513
            else
              if index < 9 then
                0x2649220a84a8443a490186e2805892a8e12844edb27237953486c423138b08141288608048645cd86a12496316e290560532d2052849695b649ae9a284824b01b03b6db6d2466292069b95416d629898c058d24e83101a0c0d9440ff192b740de1eb0c303d000f4e0c48040d4439b487317002c16d0e571d2206e0284a052c898a0051c9128dab034924f6491b6c0928ac01d906d2242d0926ab51b44dcf04340c3a60b6da10a480190d803348602872326d741289471140fc16b6a0b4481654436d6926948c0b45113544514028b24534428020aa4924b02200c966d8340406cdb1249588eed1034c4d24b65944a0000ea4480000607e9b02dc044ab62ab6e26db6eb7de008700e0a540a2182996408080b640969baad501178231246920925c20c89b72811022400a36888b5822a946f0e382d6fa44ec92c924a22ac984da49001201311402811281cb5a5131248d252a9c8101202d9139036218e0800c5148542a0907490000414510da5538300208670d14802d32604580332c9093200f6df472002b6aa5126e01601550ac000340a710229536d5a2c8200282216a924921280095a012a92db6496d49b926d38a24a25100ada00b6da196280180213038802536d1758b619248c00a21d7ae4601301b6800a049b0112aad3800b80381f6c01e071b503000303503d0308c3160fb1c005f8c381b6cc026002000021b6ca0daa2dd8061db16c90047005220c602cc028301b91b6d310b90ec25020888a25585a9256c5245b013294c94244db69575ca9e3089a524839c920b924b6c12a43830425347d8000e0cf1e6804818304948124aa4640bae82c9e5be580a40cc508fcb83e3496486203882ba87005a481876d81c25381a26064a3001b400024086571017c7361525c86eedb052dd68173b640582cb6239238c903071dd0cdb6905b6aa05b14eda3d29480a87e3dd4c97036e84994cd7024125c3690282890c63030750240e34e49514c8ae023584c48c492240815092d72592cd6a55a4325658cc94c2e4aa4924d65d2c8c94760724892480808487580e01a114511992212a69b4555a2aa4448d82d852ad16d2eba7e21f7db26135074149061582a81b0f0a91901301c01b40d55b51d02392c766b513293098ea965da53992d9305a9c529923700425926aa4869524b6dc6eb61ec3881300004934aa8c011c8b574192b064002574806d4ddb6d6ddb012064dd9892c01a403618001648648e4ab76daddf1b5cb55bb6b3b9faf2fbe2350d0ea6d2732486d126441e2abb1345242c5224a2a4a359313543ae35451b301d31200b04336a3332445052145b4ea42544d32064daa5b69c6d8a4b427ae71c85593588452a49e51581a9510845b25554549206ab083aa94494a1e3f5520b40ae235d6df5340dcb1419e9488280050031b0ceeacce33ec0ffd
              else
                0xea3dd2c924985b918a402a28da55ce41a44b3b6492691a6450258a512249b6decd32481127b4a00095d85800b40c2cc2fbae4dc6fb7efc910491c201924800144aad000185cac9059124b6d883890463d02ba904920824920020680a82b80c99980d58247197f2fb6fdd6ed6e530df551b249c098462caeb7affeb7dada6ed56eb6adb6d58848618936a912b5492556598040403011492531b6c51256a52c93692ebb5b75b47b00030db6df71bed80cd0dda186c3343c77fa36dda1bb7eef9de486b76db7b6ebf616eae8a1860e2a2348037d0c07fbbbbbc776cd29b44b3600308142a6580290e0c90b912c8010a8e45200525440b6828e0adcdcad890a53600556082ca90a02a1605b0402640c37cda48812590b02da944d874f86324b6c804d60bc6b14c14c2f24ea6d069050871c6d96d3a1374141e2e32100413b21104908300128b6c9a29b0ae856dad829254c2424482a975632016d42007cce96eba7606b7f1e0990745314ba49193102449124a2b5c929105db548088075462060d8050007b0754349300962b5996d6db95b72148c806d861ab59080a042b28aa6b942b6b800a8a156549352ac102b9366586f0cdb7b44d4a02b89f37042e8a22a20340164ad618a88c89049b470b11816b70854ad806a91d6c360879b6a90c64e28324100024a3e400cb356c584127248209245021243062c88c2a0148005881bf0a40788181c0a2812a9095401c6dc6d826b02a552090152d2426099372332c92614894103020965b508da5a41491881ca04a2269375690996db00b436ed6a249d4938262da5dca596db6dae59e482372c932802d389ea5300c9c5248b6da0380d009a726e4910063a8c90bb514e264222093689450b0296d26d5ada6ad3124d84d5635a88350292492608998894100141da01b8484906d97412e70c2aa284854a4612924c20864e9a2c55bf2924ea54311902690154a12500e8a591040c50062097585695524a12615683704b3a74918b6862d0003e67649372c9328284ec96d9bea22b2eb6921949929254c754930461a49048485c054a94274264830131ba082885365b24d74d864466b4c52da04120c6ed76c25b48000db761b2031a86db6855c92361b68562e4e6ad13b408442b8823236dbce1ba486421125861b36db6db44c4b3948d192b167749074814634142804d50d8141d24982049289aad848271b90e889926775b20034920cb6103b00e6490cee37096dd8cb46394d6d1254353c2a923cc4c649b34ec72481b72379b374904cc12c34d9c76034826ee815dd6b6bb3756696aada6890352b924140af6ad97536db745a0a5820b8c287349348c3f2435c32e92412449280406d12986924d6c9cca2044b8314089552e0da3084a8094100950a210ed65bcdb88c0950a409b495b688c015000602db1d52030134390a
          else
            if index < 12 then
              if index < 11 then
                0xaeefe018800231d5dc84855550b22a90a1803144248c08a47531a17b94bbac808500060682224a80206c9910d939c0c13854538cc003a0308052012cb6c6adb64912d2c924db46da16ab59b94d3a9249e492005054892822979b2ac8597272e42df4324dc88c00a01e6222402101044e04027445404b0861282182082192058001032f7b6de26d36db34e761c52550d35001252e6ad9137b32480c92404810b0d9030e808a0eb0dd72b130026754907125905c4291086c3122a66100061d20516db006c40106c0000754008903254b685ac115144100db7446002005524a24c30e248a425b680dba4924d825a0556a2eab7292db400069a493c9000e5ad8a6bb59802038f5c0d8008a34a902ac09d2db61ced06c1f652cda8230786da455ccb248b91cf050a8d9d21b3f82526436e68901924a34aa715ac0ca06966a2d2db66d2c32996dae9128d06d8b552ea2c2412ae2b9a924924c74997fed11c4a43150336804b243aa35c6d5ed96db6afb92a301abd866c16db4924921419251f2006c9ab644c924800124920804000925a93496d95434b2c992c08a9a4d36c4d249a4ca8080785455264a49d56844945622a94015d5132406c01249040953434cba93800002d6ad2c924db34f44868e692f9a59a2ab6d2c02b92a72aa80db66a9b75a949ffb8141290412a0284ee4a34eea2d55262a0a0a1bb06c05544a090ad18069b103d64cb6d4910d0505b0b63d027723b9036534926efcd2b7a9ff67d2378fd4d3c00252452247d07e9d124d1b286a2a13910035d80d89f8926e1a5d28905a0c0c5a648dcd81d3df0471004922912402d0c40352ec3dc93b60283033f93dde01628ad26b73b69be80de6786e4004828920b25a1812691c120a05a21107b2d92d8f249279e38d65966d366801c0823000c2dbad168e36b3dd26d6c6d80a12280185080b416e80a0495b51bc0b6c89c8dd91492496011cbabd2552cd2a50d12cbb4a24003ae288075b7a85250c9955058562b28124915b68bb5916946d28802b1b6e06f02daa37a940058ad71081a92c52eaf4954925c301749245929a8b45b5cb7456d369b2dd68b751db020196d96b6eb74b2315c5c94564882225540950a2496cad81dd45badd6f49ffeda9b4e36e315b48c16c92c5b6955b0d494492b7003692dbc5abff766f369e9aca000901202081485f00351b6a1279d753b2465d4926dcd64c0282d0ea8a46e59246aa555b0a84c6eacde4c0cec80894502a8a8d76c9519a62a08d8a3abf5785aad9b5792e36b3bec210c7104223a1ebb7e4e3adbadb1617c40261ba4b325120c0c088c1b8cab6a3405753a600837516554115b91e6565440e49849882401c4d8cc06a2ba28cd077b4b259649269620b440071408b50e2da35ab00e34dc89924500b0501b76b2724dbca492a941229b49353a8aa4c2dd6
              else
                0xaff46638e56cccaed0a8c00fe1a3a5ef7525a12497e11ee63ffa4568c3f24bbabe6ea1d678c261221c900322091804a16a074603044128a8008249309150db607ee8d692453db6d27da48c60aa2ab45046ce172186c30c90e38d554aab45db60671992932e254599308a49264a425a159320d90db2742a56c4826e101244025a2809841b3408c4800624c0007ed38ccb6a9496922d24832e9534d8ac5b29eb29542145d722c97f01060002056a406b40801b85d70b449ed00c2c8140a1869eaf6020a923b6addc31181ade61bbb67b03f30dc005a05026c0cb22eda6f51500832369331ac8c0a2deaf82d09ab5a69bb6c556b0096d8dc0eda30182a0e2a49528aa035a1db413786f677529583b031be81d033b688a38f81c784186edbe34600192050e2203af80578559506a1d72924ef904d856c2a5d580255924daeba4d3cd3299e89f4778efe4bbdd6dd74b6db17dd9b3d6efddd9df9882aaa9332d96456d16d26011baeac3009e6e6935db4ac0241376049155d6a46c96c808204b3ff3e49d3b2b969202beabe481ebd8a0b7ef803fd27c2784e8c9006e0b8aed0ded8143040a80041210512815955250ca0002db40a2d0924f80492991d04b156c54d492575d7688a5b6c9266c8327dfff1e510044520b2ddb6d03d002a020031281d0404ff9fe21be80df3b825f07ceda2b293048ac2aac9a20cf1190920804244280829040924921d2405251050154260ec81924900966922f748adaae1758eda2da4c01c9657860324366d83c10449fdfc105251051154260ec930a580eb65b6cd20f74d2a1246c0920409780000000160d76440036db6da94a0a196d9006c3118376dac01b6036c36e2692d8ae9b7fdfdb6ce93da2da1eb679ff2fdfbc777d2c754262b9a01a1537218446e011811c6203d816d924936b6cdb6d21af002ead5a4dd6d000a05006b40a30db6b86c00a04ffddb6bbf3400164b2eda1cd2977db582500337b5ecdda350925e84a87126d6870c7031b43054d8100865a052249457aea46db6faad8e4e03248e81f1430400adc502d02801eb45560575b43d7716596d9efb546006b43db2574514c16dbb0b762c31ade61629dae10802f3be1438fb695011d51c89486da26db59684a1545a4600ed881bffb6dbb663fe3fcf8dfcde6f286d8688022017ad90017636e035a36a44c60005175036c00c0910018f1f8d5b69fb6f84db86d80aa49075ed9a00893e31bc1c4a06e10c3fc208c3826b16571cb9a27d23000190fbec0f0203bf8887db5964da49e9bc2c05885558d8549e40ab5bd56d176228fe8b57ef6d1b6cc56954975a4dac340badb45f55d06fc9b6458110b3614901f1ff01fce02917dabf01ae6eaf7ff0bbc3be7c0124801be1b31f6803c7a1f0e0209a08c48883b87400443ea331c06081220151501c5015a9313d3a6f0
            else
              if index < 13 then
                0xb528e1ae0869922b6db5db5422002492486426da2cd64b55964a4d80db6d02db540e5b76cc459192412590cb04008a6410c82355d105908b659a61a001fc17787618c070313ffc32a235532149100aaeb76db6d7044a941000046844d304b534c402b176ccd01a724843af6cdbb65964993164818769920024234b6004b08c94db6f705a04984905e2d03d040db6b925b1c4866eb0dbc1b130403adc8ea345b82c2dbb68a4276db0a410e510da000e014280998b58a4082090018025197089204860900426e19a4b48da08001b9190cb4a26e4268241230c999820280c078e09601a9006a0496ca48d374b64dba50d058049029a0d92d510836daeb2ddde3803a4e1b0a205709414e022540a1441069ba00115081485686c0476d15acc506b00622e19d4d8389628b78040e95fc0b437a505daf056f02c7b315ecdc1556ab6eda059016ed15c800a3512b3406142d2b01546db644b22a4100b671d000a35b1b11cb6da04c80bbcfc03a3c39cff5be189db1651eb00277380458d8164a407a6bee00d4114eea1029589e7cd62c0546220dbad97831b035565978b75e21d1932ff115aaf0d00a4860164720a598a937082db0d2e594ed892d2402088801024ca882ed023249692f67b5b47239419600424ba81406031a5b6ba2535638db8014302083805b9db9202080c11a0c06a2a64015c608900a5c10061800797210060a20082960000ec5300437516da0462dd70a28e0516ffedfff733523da06240d84d46e764704012798c10e2003285b1c011247a5f9b6c498348200209a803f000c00000970187700c8718005ca400e014290da401326080b71b34a521c06059c5024920085a000802519a882e2401081980348496d008391b00b4206e4029281a0bc0318218e24103302680b109620086c24840018224a2db7a8ed2a39348ef753beb0d2dadd2d936e952412c0248029a0db64512db45aeb2dcf1c01d27e9a71aa990a48805575bb6db6b8e254a44104234200d8e5a59622358bb66294cb92429d7b66d5b2cb2459bb2449bb449087217a5b1d724b63512cdd4100ed46b7231685b00d86de135b76524276db67628815c250538c89502851041a6eb6145424d255a5b24abb58673aea6c1c3625bad66e835ba6d0081d2bff6ed09695976b19ab7b758a430a3095802bb0db20059196ed75c8c3af572a499549c967147b37b3adc75569baedaeb49d7ad890514b6daccc9bba8c06c0c428640c023ffffac165a0db4608e49ce7798986804944854245e145a29351c360dd6cb9303c3331a05ac3203164802b6802d19016d5408814daaada800280eaa4dda8011046c06182640c100309041b0b10395cf67fb807cfcddfd1975da07a6ed17be7b25842e8496489ae25557141cb0820dcca3652c30227ec52fa924153fd9e03104a4b3db7c311bc8da4c
              else
                0x25430f0c1920b8d8158a28a2a1880561100d60c340010812b02880d913cd6c18c506010c350a252f0193464832209c00048200074149118005a0075406684416070038f003c11eb02dd6db0210dbc148ad02851486261431a02508379d6c86c172061bb5c7088dd7180e0b187242ae6db3a26deb4d683cdbfa3714154165201c0a28924aa4da6c3806da14ebc02b248db89b8824dca2078140eda6c6adb7c3922b0d7417d54a65b34922492ada55e39a5de34b41375b112fff77a01c8e82a374e39bcda14a6db75ba4942b18402bcdeadd72016ab6db15a7bef000206883075b18490a8eda00540b5d290a8db6882512e24aaa8011b63bb1410580da00389f8b72b48240ffbf8e27b26f32db6dc6dc4cfda76b1ac4d69249c092492c2c4804924deccbc7e7e826347b16019af576aa7ab089cc25db09b0d78b0a9d69b516602a0c0dd0940ddad8812854e0c2082464c66b96096096c820565b259209240c00a4a648116416d06002c808c08360112a9a6d359a965554d94d24806724934930261d5500566aa06062b18fcac06c8133aa1423f0c120b417424040d46322a904110074925144844361cb1d2aaa060a1080c1056db8de37b6237b081018123c816e086dbf0c05c542d8588e472462490bd124522975aed27244a4916d70a188030c64422451224c7b64d8660a640098110035a682949924c857e7c9088ba18aac44b9e31a12361c923803604c000005002e94c0188c00010f21925f36212310151309384926082d70378adb0dc96b02042810440604b234ac8813096e02dc4db90d600024900a24492280020630a00150b6daaaa1648061408aea14bace03365282db4b3ad468b844a0b2c3239359026f30ad2b308ba9d1a91ee4928c876498c12492a22c82146a482920030c0496d84c50001812d736488028104aa205b106109aac069214d5c40e04f244409124b3406444e5b115a24ea4d64aac1a4a5424204005029a453b65b306a1b6da459011e1163ab9ff4ddb6db6db24966a722adb76a011e0b4f15a288c1da21b204001d02cc015a6c02196dd6cca960c28e3c6498040043239b3690ff9984476da043e4192800218a24ca25550618125812ec0892300493022d000c2481362db6b68972a4185251232d1953062543033c1809a6e3b6a4db85170024ca9021b79688249230d8720aa43920112003470064e41044800028002068249c41008a4c28e231d10a8203408c272506489c81482a5524324ab82a16b84d251022441241a02485a90b702504a8165d248a50a415c3240ec66438840036986e2400a46da23700b24808a05d6924c34500da21aa9aad34362520420aa02ab3d8d20562a61836061e469c0000c905908001220aa14c0e18a1808af2c8102b6dd04318014918141b80d420020070c0120992c88c251546080ad82456d
      else
        if index < 21 then
          if index < 17 then
            if index < 15 then
              0x8683ceb0186ed71c22375c64360b9007058c392378aaf36ed359d13683cdfd182806b061a49c6c56a9a68a8605039418a4c020829144a1e18b021025605501b2279ad930000010001a0a0212440600631a415a8275442052656273004038b5c0e7272992dd248924a84d578e09718d2d04dd0c44bffdc636c20b6e88094925434294db6eb7601c8e82a374e39bc2bcdead9250ac6100ae402d56db62b4f7c60ee15b4d870e1b45248db81b8020dca61d36546cf0400db6e79a430c7047d5db85aeb6743228e07b06f34db6dc6dc0cf800206987105227fefd476d20a34dae848808db1dd85b51a2096894939554a082c0ec6027cfcdab6b18c9560201c492090c2c4104120decc3c3e7e89eac202303b161398f476ab12c01db6032d79b0ac510eaa802a81859a3143f1e50c3646a84c8a1c38e0905a0ba120206a3431548208803a4928a24221b8e87295550305085192485e8922914ba5f6939225248c21bdb11bc404848f205b821b6fc3017150b6161c7249185b5c29101ad343100632608448a24498f6c83619808a640600a52649321779f2422a5d0c2b112e78c6848d87248e00d813000001411805d29803000043c864964d8848c41b0826816db52a14512499644d59110016e02dc4dc85d664908a24490044282671b0596191c9ac8aaa164aa82db4bc69a2e1127500c2811452e9780cd94aa613cca0adcc84dd1a83ee4838136a2caa70374250376b6204a70610406326335cb01525825b2081596c94c9022c82da0c00593020106c02c9049206005244aa69b4d66a59555a653492019c924d24c9b204a5949a0306c513971503152aa2ab2690950908100140db6d22d4ed48a76598352023c3e88eae7e80b8c50a48aaa492116c5228a418019292db68104410694a542825504acdb2445620c252ad928431734ba13c925b6db6dd249657a396c947971a496a22a8b08b6d366980000768532c915b0de52c592f578d000080081fa43800023804016d5001f0224876532608248488055410a30d22011bac4a3662224804106aa516a914901a0420ca88c70c249028a76a2600928d32935cb00c1b4a00911456c878375d24892615002db800932ed246a488680e1869428b55168935030a555249559124b2942a31db0940032a5802e3880b1d76637740180f80242b05152424038240040a0f304371bc6de6120c060b32d442366d0288249259230482248c860b24042d22f5f2c0654201d000dc05fa62182580d909406144db015000aa00002001081802841049c0f89049236cc4a5930444c44a0800a0eda050000242482a484c36db71bb5c1451b655c21801c865320004924db36aa1636d92622e520c25b85b89b6c07582c0a45916098c2b6c0b6eb6a4c90325d8e1a2815caed840549150d6b106c90039e48eda8d8ad81251226030d096
            else
              if index < 16 then
                0x24a491204d42a54a49656a5225528f18925924810981b688e4a2812489541d41b0e4841c24a06cc01806f619720041712425c22860c1d8013090280820c68e080d0192130a008c9206181b782452492590201709249bc12231249405061e3b9b3001061d30462e342806bcc80b28220c1834152048280a96e4a24d81905a001462d8265a0289c8dc79d71f768a05068085561459167aad2c05b414ea505b20c001b0a4a555446a52000d8d712a1840072599e5c480db44021a536e46e88d22002492da02925d1892c96f209c6de80520aa8728010100374538b78db6ca20a45c6a729010b6db5c34241d025a611812944d36a309d6db67026ca4840ac9b6dd8db2e456a50b8dd34800374806406cab30d50040249048274013300064936a95030612c09760089232502e4c31173a5892100202420a4082874a800212a200142121090809d5692b2aa03540ad000440853071caa61195c65b528025b258c32248950a40122500a930dc4adb44765b44876741429340068b4aa2da554454ac2d63b1a0c251051465312b6a824c049240aa56da85a4d06da39dadb68e009140540208a0100134a7836ebb60980badad86db8ed0e49c18c80904aaaa04e58154924925200a34a8124900c96405b6da28a31180021069a1c2012dc76ecc00b5b6c920375b6fbeda6db69892905368c20a106d8000b430dd0000e8128b2d14115a624919da8d808b0b26101069d89a2e040180182090432401c910904954c4a45b40031a0db40061a09400a130703924969766e812d1ada281ada9659500ca4932110ec70a7675ec85b6daf0ff0f07524a304a9a0008029261608131c0e90410241a48819500086c8a0ea30a4b928b1d02e61c95364941968375cb1408ad28b6d84a253c2448dcf07d2090f820c803910410455200344083032810642874483a4db6996da5cd1e198175cda4e0402da17013cc079b31ada33e77aff943f53f813d34cc2589ffeeef3bbcc68cc118249259236f309166d28846e9a05118241124643289202169160560a2a4848670e09001028318924c1192020990a6e02db01090d0840104e36cc4a5903e241249822262250400560ed0280001212400108180284152426c36db8ddae0a351b2a210c00ec12890b6c9b6eb6a4da96da01124936c5aa92c0a0c25c4d80dbac8b204b338d681242e66058e0a2935db1002803216d63e1304003c05db70110305315542c92c01d22370b50153000600c45109776db64d816a8165f08255506594e0018402db6e1551569d936100b6c0193648352035b62016a01460c3c288300924818a23311d245536d88e0923dba716db0400a54dda481a924d3416d370000192005b25550976db4c925909a49c16a752c4aeb744a46db3adb78e60544807b250000e092586eb6d81086de2245681428930a430c8d012
              else
                0x11b414ea5070c800820286cda6622318d0a00061cc898d090dec140001361900020c0538295213c200210004642c4041920e90cc8024924a2c20939bc61b784240ad38812c070312545529162324315b3157294d451416a00908092a002a1346d24d476a558c4ab49a6d98c00491b80411c312e5249239229236e9a12d35139231421525754a06206d501124261cf2892922d248301a0099800330712ca940d8a9200930e41b1568cda9228a10836d50a4e4aa812489549d45a6e4841ca4a16cc05916f60400865d752469d7286eb6db05b000c9a000841200002810028688028524d304cb4051391b8f3ae3eeb00080a1891812b6453100120acc6c2a0c924801d951810112101480080288c14da008231a9040161915221249d1a0330924854c8008a9a2c45864a1563401b420c9036c970809c322118c09880c0a964271181228145168ce63498426155b6a5a21868b45a1074b8245506c8080140006022725094b250880611a4c68209c6de808a0aa8728010100374538b78d944148b8d052a9928072599e5d4880a44021a0b6e46ea8d10000000d90aba300090c06f948255b6dae3a112206e371d920b438ad62114c21425010dc0c992380402c923c0ba10605a1104800156a148a85a9372e6f2a1d0a5a836c0005a186e8000740945968a08ad3126919d46c0416db4c494829b46105030b2610022ad82a10482185c08030032401c91090485100104a104a4948024a00585c0ccba3052c961852852e10370002dbb09400380005a280a80481402002682cbcdd76c132175b5a6db71da98074a5692a902db6d145188c00307063202092aaa72481396055249249488136a70100371dbb3011d6db24885badbefb6b62562da9059d94504808500836d490c1e0001a50a8a0008029025c9458e81730e4a02c10084834904703a4100b6a8a086c0a06a31a9b2484c301bae5834008945b6c24241e12002ee24c8f2f63041926076db8409a7978c366ea06524890083638d065a75b49a35b564b2ab675ec95b6daf0c20fff524ab2143aa45d26c36d0084db48a7efe7a0d4fb69734797493e685bb3613cc7a9b35adab3efc49ddae69544fff7779dde65508018245021c82c920d0a0413005000070802034ec62d00804102cd28098a482a824b6c8db6edb01248b69a2e4c56247446e0fce108923104d0c08dc0412d2c698e03892082342437b0500004d86400083014e0a5484f080084001190b10106483a433040924928b0824e6f186de10902b4e204b01c0c495154a4588c90c56cc55ca53514505a80242024a140a648191fbe364a62b81a20c4529081c18d871c05368b958930000056206020c00a84d1b49351da95411c316312ad25d3663001246e00b949248e48a48dba684b4d44e48c5085495d529b71b912014492501b1035404490e30bca
          else
            if index < 19 then
              if index < 18 then
                0x75ef23d9b773db6cfed8d381a14293906a52e1104b65a0180187071b6c500250056012c52542c428b806e8b6d96cc01a16800a00ae990906cb400c5cc6144328103ac376a6c411c9030d0adb0c36db0c6c9d025a54b4514006c340703005a08028d5ba366db145a058124a092844d4abce1852e013c0c0d007e2092c9b54db8a3cedb6edb36ddc0bad6b3bdb36db6276d240ada7026c468423ef37dc1839db939ef5f5d24d9b11b6e76036ed3bb7cc02fbda399b31f41009b6060137821bf4c270a5149204a96ea51058c071a49385c955b524926dad2d80e17491eb6db6db46c20924fbb97592db3a48e28a4d31ce7965144564fe4ba69361ae82cf12121b44b2eb6d5924a92694f2d2896c544e4a8a8848a892db24934600042c00108a89568166ac72003208babad6001d6a5966c0c9017550dd134d24f2da1bdaf8a60008048924114096406c60490583019010000308a102050ec803d84c9b76d9405ab696c52cea4c5cd9d9f68c92a4d552c86c924b2517c486693c209bb057e93c7136db6684fa5005c4cb6cba69b608320db59b0a46c123176c0049843463b5326c6ecb116f09703203a1db56eedf516ca1e9750305787703a5b65dae006cc1b235b20b450006001501524064c5b056a28e0b5dcc370ab9b6032dbcdc1248da9c921c8b19299126668309cbb369359054ba4de4f20a26496499e17ee6db17fa02200023ff00d8badcd24d248032e45e486249d4d6c92e612dbae85526d46ea9aeb81a68b8071ca940db1590a355bb800000361a828da41235595880e045f0925b6d6e862616ab2dd6d194da497ab1ba1b78000755e9b46f45b68b35b7291bb04e5562ee01a523924b356838c2245eede2fce0345820a0d5660b00000cc92d8c05756000007a4db429edb715edff9300032ac54402ea70c0820018027550eeac6cdc2d218f07d097b0e56e96badbb4021b598db3b2b76d758276aab80253f8bf1b00e3acef75ba99e2d8c027a3103932a115dc1c28118086580000eae175b67a01000240000945500046d3e5ff2897e247771692012dd008292930608043c0996da75156085f7a4000002d0000001000ec845078c2082001920c35a2f0db7412060a656a7d6e06c3efa0a8c001800920c56e692784b6e4926884fde4eef4003f107406078f00011e098db3825ddb782b52f6ac5b0acffdf44c8893bba6f0472ef24002802324818606de09149249640c1d801082098d1c101a0324a059411020c1a0a9024140543725126c0c82d000a306e3b9b3030e99711af32134042ab0a2c8b3d5696036c820000db0a4a55544a4001b0a0d03240c9edf1b25315c140ad0262294840e0f6038e029b45cac48000015b1030116db8dc8900a249291204d42a54a49656a5225528f189259249401709249bc1223124940ce1143060c24830a600700
              else
                0x88c015200000001648836a101a1b08050091048081011106b89270b1100a30c20424d206b080ca560000000418c19884118155575b6a631b6056aa718022188249000228546eda4ab7652576c62aaeb5a5aec950bab4db4eb924a1cd03193b6db6c83201216a6fb83bcf36ea5b5498849cc0b2a4cdc68181820114925422aaa164b6f20e20004252aa0aa06dbc6db2000a49244a591486492480c048020ed0c50836c6754265b2993491b000690814918542dd958fc3208112db192069301a02b6da012485acb3365164a94680282164823128120089020ddac06dbb5b6ac605a49245b696da51b19a924aa5924924b66dbe92cbac96495d418a05072464db4440c0adb41264892c65a0090c32496c8edb024dd35c45552296d0c01108addaec6b0c1ac2c96d004b706e994267e57430d32988f5740c0320060106945b24989830f251b6b11294914d42ad81a48020b60af040dc6a4b5240841101ecf2b5b845a1384b2cb61635b6598e54898300540026506a8042e6188c4d660049051f1ee6b348f06f46db997515c1009bb6c140adb06416aaa2aadb861f436d892496c16ed6eb6a064d05af6840042b45b6daf3c02233c15a29a2814632493a7ac0d88db98991a5d6d3af1a6dd3d6e4f03938187406f84925d28047325900040181108c1c8e47d8c4da6302c89192793410925524d211243302062c1c0480143900c0018008e8cb1048218199694d84954241b1800b020edaca7424c30c9065b4912071db4b6c36c4920b08a48a8116da05924a2c53072e58499925025800568b45c480083a8a80d563440259351808c00814aad6c82cb00ba0180020c001a1e292300311165a592db39492d90b9a4b0416d0142149215651b5145c2e1b61806f679369b71dadbdb25ae89e5afffa4eb0f60dbadb798edb4dbedb6eb3ea2e1ada65b6a492840a4a456c4094129021924b46fc10e492184daa08e040a038808ad49890422d158513ec93860b55b6dadb6dab1b485a1b2402e820449862d803b4265c40996c099349a59c5a022a924925520c36dc69356b6cb6a0143a15ac0acdc9275b775d5c8eb06b2f3d0571bb9e88d0f024511b6f036e391b6e460025c1668a0b7248e1b5124a96c92482c924b6002aa08636c0416c3206dc02c920118b20124c2e006c305b3aea6e01b50c2d501804960281208311aecea180dae1a7d440838803b0250c02092dedb8dca01b5c01099a6dab51504b24925b640412f4903736d28854d29249220ac9b692222adb65b5b6ed15bb58ab8aea322ae005355bb6db5db516ed6d56eaab412a1e4a4ca641259d7b6b6a99e9b5d6da5b695965b6eca988cb2d92f324b028c1169b25f78bed95937fb61a67583b8d81661005b926e46e404476da2084302ae8500200c48c68800002c00000c55ac33006de8e4ac6db16f58eba9c
            else
              if index < 20 then
                0x69248800493685aad00969b928d115d02d2e36db4dc94cdb49148e42e492616dda00d48fc801c90c4b4cb01800901c060168661074d1b48695902c53a6442c0120ac301b08388289a93a95398931c8937485125554803201b84d2614b464288849314660c40968822aec8d816d8922a20e83860b106945024adb45054b062361dd436e364014560482810a109ac40c010486d40b1360456db5a125b55cc4734180c1803516fd8209b7922aedb6094676c3251246db9456d006a4604028a25b6b72d71ca9c700aad6e575d79809829a4936e5615062a0369b9806c076b0a44035404a2a1414904964a24d42c09ed4a26491d7832130d2882aa5b6c92302012594216c05009d001413b5bcf0032661728dae990d954504a2481149b1e768654002198db4c3038c13d007189d301bef0d0a57993304cb3606cb61b01d1006e26c8b09442c2d215d30164e512426a402c90051a523b26da5713722755b65d624a896d6a25569ac734b84ba0505d6daa4b7572496d5348f2612d2d4a67239d296d70b36d520064956c8002a40256d2495736249065dc74c08c24a92bb2248e0752f685c42a4080a80924c80d86aa0049a91c9230c4a25002494b2dada92a12d820824d94075836d0dd0200e201d0e87501b6ac5920d94a000aed6e93d6b2ffd9103894db6a480a0136140300a36c6d116badb05119105b4054932466a04803500022ad150d92611894554c2595040c3204cae4724b6051c92b6c29240a3b03a1db20aebd44150058b5812d0207201b1135b86c70d826c1f26e30c07d85b86b6d27571552caa493292ce7a7f74006080b554a64b3e964aac8a5d6495922bb44a6c56dadd76bad73656ebb5cedf6db6944a3780a90492482d0082484908db7e363224204848a096c1034448831c24da1182912da00b48229720c00b04c689225b649c56db15255a924b3555aa3b6dd8ad53aad904b0cbb2d82c09240251582f9ae94291852a92a04a0053b6a41368a14c50376d1592116eb7439222924d22a0f8e21000289249105569312c904b6502112ccf65b6176db6d1c6edb46c80802924845868124b24b219208612ad903821982a98456d58a5c8e4730076d892414096412d01cb209b582bcd91a41b0180136c314348a4a03620b00a06134924b448c6d9ee30e36180ff0b52495018a92bb34b5d84b00c30017fb5dfeb7fd527f75b74b7fffbf16dc00000b65d08d4c22e0001000c5cbf21d7e80102030464084848c092481400028e91292a4ba209045347f482249b1d86e3ffd1174cc918e404184e924038dd6f0360694a900254291142485472c81c616df68161aa4828b5864416d94c2eda18b6e82a4101a8801a4088830cb49c9b4924952d45150ac8a39231344924928c892d8a2b2d1ac4db644ba421480c049249220522a14800892810c371c80861
              else
                0x100000080000430004084000015c748340a4200602936702f40321201030050c41041200444b0084634e3b6976b04863a2caed965be9c146ab58aaca21b60960b703148a05b68a456d5493924032549adeb4c3fddde6e88e36c96cb6614a44a4909b6820e09582690000604100bcf8400120dbf9b14a74db2cac9048c920804d14225184d409c71d8cdb2c0a8904800e90083642a8209c46c2d00da1d4cd580048a30644c30c00300a0002c050b8920835106c8e19241062ad6600269365b2c010312092902914060b041120e33230c0b9361184c8084ea8288b4a12491b25b2c2d992d34031824c7c85390b92136480442d2aa302591ab6592cb63ae066ba99769b5369472512524806da85085ae9840150b50000360168a01036d803220ab1b49b51b5db2270cbdb92f93695185e14e9b6d920ed32b6a36db210ac50000a00311914ae3781036de3210026fc126000c0001bc0c80124e35126d47241b4a48dd6d9a0529c0cc06070d4001461056e811a10596cc93b5616f122b6dd2500335669b455c90a5c2f640a4b4192637648dca620000000706e36c36eaba4324c42c0138d54b3696022ae48e34b6d7661803974e49295928b6e9c4114022b02b755af36a54df19018292022d5044b0e3620824892d1882c4a4895935d2db74b6ffeddb1c58da9ac463100925014a1a14d7295d6daebb6db6ed80575a90486094c324949a4a28b65586001158000c0024e78274aaa8aad72dd96c8b0101806a40f87c008c4a3e01622a81e1b79193095ca49d9220215438e27a800224636c124b02880b4542d5024ec90a81c96481608e50dc7280c2541a1d2d174d70009381404364840c62921000c0010a08270900480a000097a47010d8000032181884c25406428461c02485c6030c015d040118418db78e3698649084a50850c66c082891030492b04a00a001853492490e1008b6d2dc008a80b45b6c8413249032e806892e274c48b0ae04120cc8451001108044aa4acd0e40a2494752515b1551aa5855c6eaa1d6e36dbaa4caea0080018948443000d88db400b6a01256b51e29214b60334938c8834d943b69b6b7581442ba20bac70e8f1d12512495b6022eb24a9450249512a6dc6e000249124bac449548aa288001401a2a60809922105008068a052302070c80c4658285a87a2ab6a411b0513aaa4a80b256a092c64a9b6d80c66d062592c132032592009b061a4a924965159955766c49248c999184e5240a6801924345d25969ac881819e4aa0b655d015f6a7a6db4fd28d85450004c8630db00600090801010c0c6441946494b936de0c0041e490892442492a89c562c28492171c8aab1c309b524143248c3a81243add76d76b8014211822c90281b56d6f0b95b6eb6961c90131109a026da49d16db4624929325b1c92390518245924120924922a
        else
          if index < 24 then
            if index < 22 then
              0x54b71cada6efb2531ca5de35dce72dac4b6f5282005909800634645125520299250dca6c668608cc56e56d8105b0346296b45436d8a23503a236dbb254520dd703b2841e79017692790da29c0e94c5a5b7960ec3cb8a01490114626d14b0ed63144e080a1552249b12db65b40816da482569ca844adb2a4b6db6d140949055369c9236ed96455879a425d55b401860dc25f41a72dbc912492140094005b484d0c2c40a704d53ab305cfe186422a9300ab1ad02a1300181a92900404948c24b00a7660d028d2410002a030535b900846a499741882692db0e80e4905b6802c8286280f5b4624e28e48ab8454498a4ce28104b69008324035b637030dc540249eda56309e6ff8b0b8fe5532a16882ffecc573ce03000003f4ec75207800f212cbf04ba214124e62240c0ba51115a002081ff4480405ae22b528028496182784d098309c0a549102a5070a248a4334404480c648001248344922483070320552004d00124181ca28905709b098011059052192090068683c8ae415a8220501fdf0e2c9000400d178dbdb102f140ae38c804608c4400644712c01484740a4a4b1b233242e249a66b72112120062c1aa5e0724b32483945306a1bb0508d800a8c2529250052280245170b10042500a201b0106006850632c1c590cc19031b98380e0d9249229805b524a124f6d9226b22928e071c742aa86e370494248249048b70011556d28c14b858ae58cbc4adb0800596e04f00a289505b5cdb2d86dc081c05244d11246a14a948039b85824422004340140a909b12ad148014c4a14b12520582118c80d6d9c000284980090a4c4c909e0da81342d5050020180d849298602dc8cce42155442612801240251b9184eeb4a24d05056500125c8c84314301a34e0849249240000b249244948cc0411a0a02242291c9c0c0904a116535d053069db1ae490420d425a81c84859aa1940300342349a05a29a290812aadb0ae1101261391445698120328a0c92480f250a18db51910a82521b454d576c2cb064502aac008b6d62470240014cab655b259328301928a6848aa5db41b46b69b701108cd16d6763b6c2900603621537084cc2e580db6db66f6c4926d9b63b6a4545546b8492492272406d103108b6b06d2542800f505e2040f390831278890ed2e16ca51a40492810a68100000d049254800a0030522d0ddad9355d6901100008343890924925000a921684cc80002c831c2aad37b24036a395c818a48930aab6d2649244038d98481648001b0644096c26fc8aa26e449a7244a24daab80c118412412091aa36c2c24c80a81b2d31824c2992287411292428e4069a13cc6c0026491a96e6d54d601a05c0ac384d6f00c104a7492484b621012625424090940e0140c00001006419028480c8000b0312480c205ae414326ac46c568012120a4149112c18da0
            else
              if index < 23 then
                0x1e49c5993092831649340c0624510020442095449d692a0016c02830db520270202830437adb7e600009200143040a126a189a493981641856d415700041500102012a64821f870124926d144224a240100940800340040adc0041120285412db013700a060b01849368a28144b04b4010203000618001bc004802480781c02f6d04db8052045201196c1203a2ab45085b6e1431a98b49486c8b0a684e452d42456489a755d15296b4449275032924a0434dd28a81292c8ac522d95100a60030245b6d2a249252c4ed0d5aae885b68490743c053288cb0a8148ca9268944b45c0476b4208056c374019e8b076072db6bc3f0e37c7b58012a200095547da955822aa80e3c60b1444200102d6a061bdedba06fa46aa8e428182a600010ec35504d89ebe91a9b8e56a18061b6410083c82499c64e43206208280488c3a45008e256603200c804c5a6e5a5225006a356d0e029a7426edb400049046c05bc0049224a1b2430044188400400428618568e631801c030848216890816dc409c33260801a00608178d4100585ecc20982ca01c5240637036e40ab16c4c36a369489e00d0230014c018001349a4325226e08492096486d6ec0045885491b99ad469b2e5805922734da2924802ab4120955410140516848482db5cba1240049205505605250109a50092b9a72ac86c966410c92480096391c8001a8de91d860d30241940d80030000c0012441821b8de36f8cc0d88171b0db0456209249648a282a56d918241124643049240421a458245a6e8371b60935168245a6e106de01224a492c806dbc43c33688908400440652a54db89cd24d380da00062901145049049269245ad4b44923736ab3d8080530db70b6db70514618e4dbf6e8a4908b2baab82401816b936db4e83360011961872264070b8da463ac0aeba1b60bc2b6c0b24b6a7207b33a6c00940a3824b656ec2ad96e0c836c00cb19144151d1db2cb00166b2d1ad1860c06860c51696ffb5391be81a502492320304924924925922cadc52496c6cc56db5a9248cb0dc36db5c775b2a14a76ba76641724019a00582da00b6eb5c0090810e109b506224adb42840b60b6db6db6b88d4304e89690548e512389c8db6db6ca8de0b31419014402482496c41041515b454403800841389b6a491020249b41db1c04020050a04852444d41943571e742a2100920114a75441b00330492511a4987920c29424038204210280e20049228e0c2048c25b0edae56138dda194b28c3188c88cd02d0c46431028c880932402064e01160ab0ed806f6076a8f963249c185b6db528b2a76db249328b61db6ba3692325069502d96b8adb2ab9c8524a5b56d3003e5e70180005b6510a72865024a6b1a1db459adb04124909c2ea114ce8c3003c42000b6800496ebbaf749546946a28f3b5b715b6592c51a49ca9b5
              else
                0x588e926c2e54676ac02e025854c94da3959250a490ecaab6e06eb900aa3b042105c5ab75b407c28b2ab46c22449b5a498b91c3f482b46bc0c11c2b11afca4b51fba5d7254d054b15918dedeb7bb685524823be915e740d8e276c73407170951323221140224c08033e983e4baf1f017cb6ac17ddc83e24fe70dc83db8778104c007af3fc11082e110804b62461a801386d660249c131d800039845c870400192b81c2003e944807fa06bc50985114aa6192415bddd3db2469166da090800805025324bac96a4390901824a28fd0d32205a7e3e0ed103f0fc600607a0b44046a04d9c1c32c824006c00381007ef1ada201cb264cb12230259251d8924d0c12202c48ac168c05a090cac4b279d20250129441282d88de0a86358e00b2722e0c078e36909a35a48dc0af6c0200003a7160606ec373471c3189e062d072c389130002904932dc490dd248148b9e8d2b4062dac4161d2e7880441f1e230238202e03104020847805c0800d9c2a4a94d575ae485b7d581364966ceb6248eccff0f0c12f5bb688b770dabc324e1be3b334175e849b276c971bce256006230750c24a220e7228021071320946a33fdf8db64365481751820c0a46bf6f7f0560eb5f5682c77187711bb8ee30ad5dc80c80013a9fbc8061e8fd110c9e49e7323ed496f4318040207000d408e92d742f2c92d124c28028dfa002028000b67ee248a595a954adf504305eefd2dd78ee788d105c20305366c409910988050780812209838a00415c10964875f98381424002008114204037194080920003830001c1829b269394248820803a25a2069700186022e360000062e249a49419253529490f8e3aad24925458118405a136912831a4934eab6c4c0005a4024081851104285008a4024a92941a9164a008986c205b200cad00d15512de3133656a5508026596c42771b60136821bc04801510009c00c00c6625415092548001410a0c1028000d2a2adb06074150042a914e8dc100768a0a11c0aa2512b6a920c494191b4b4a34a89569255298c4a925a4c2922aa8e38a512121d6a476569351c5227af4e35ea24938d50d24ca48d2983347158004964944d254a2431166e1101432320920762000c09828580c092502c01601803c9100d20c064801b6981b9412e995c9132d911c94038b72080c8648032892808100800801050043008249114800400a3040008ac51608201103a8a1602d2763444850140400803021a02006071b00016d104000022895b68b8009890d200012140c3604c0e8924c28b229a4880082818001000008182c92a7246da329c935220092a2c04982b8d89408c80cb1286c04db0ea049295086d9831449b6130ee76d26c1ada200090c000d108c4e48920d00e0b2db28e251496b56e5804b6d24522d95517362adb4b617e554726a04366840984a54101200
          else
            if index < 26 then
              if index < 25 then
                0x1049139128e1a450509222524124adc9c8082084581b1998eb6e64566db76871b14c964d92c154472002e2ab6f5b6c804000924c50924521476478804e1419214cc480c208015a6c1104444496000590200924b6d91a610000c0243a2062ad149c1d1b60e61fb8911322192828216b7b6edae8673785c54893807e36dadcf6d2469b53b61811c078e1b6e4880f77add58164b1c700140b05b04b249051306e09ac52812594a08693ed1e5814842436ce0098015a29832c93b2e96a49b7237b6cf2a36068000025a00004833008806d52249e40d2432c125b25bb5b201863c60070b8c0060400948049090188305c0236d8c964d80014ddc000da6e3914a9a6e361970361dd683a4cc6d821c939d120a09b40011ac51a541d0c340200b89b4064801bafd12c01841a2d36d6082400db00524d3703301b3a69c0638e96f98c9a20e49e688026db6d6ada4b928b280098930922112d9805004b26af642db645b55c97826776f415c910c82c600002c9adc7469126800452492452c8184b0a209108440c61834ed96dc76a9cf136d501006092d02824b1024d26960001864924c5b20418794b23014930c30038e32b983a59249a622f1c6fc4745026bfb01f5dfed2609edb7596d9adbb59afd8ed4f2900000640200170030940038e17db6b499d383124922a48922b060aea4449cb04496d884cad4a2452515381a188641933727b6c7a07a26ea105b49b6a50518ec00490284924001a22175dab881368db2d86da5b2d92412d81e35062496cb20d30fc29075204aa456d9250b2b80407e492090028b461b55b6db6756186db8fc24d24b6cd26bb6d6d1a0586357d324944da9200a8db206a168d86d86c1e08a6ea5b058003bfd26a28d8e5247f662653ed1ec4a286d8a49a5d74ca08245d6c3077ee046d80880368d1040444db4d93b1248b905a9392aad542093a82681050245428000c70750a24824d221ae449292492382e924ba79596cf27491600b49945a0fa95269821ca28ad5ad3a4c22d115a28b52032c1116ddb24522ec0a5d5b8e13448e492e3825220e4add6d049d69c15c6e470a28025b6db6638c681502a1b6c16ce476ddb54b6d96dfe56ba24974ad65b6c91eb9badb966af7b4481e6c2821dc3090600d006d3671a9493b040e7fdaed2006b3602201370b6050db4762108a946282acbda90fb3cd904262b24980a08282132a264d586d9214150d1814a8572a30494d42690941e249f3d992ea2db6d220013a1dade1b0b254574dfaa5ae5028b2152da6a804c3063708bdcb3d72897fc946e06150a120a6da745b15a92aada9c09ad2c0dea165324c3c8b7680015305dd794dc01c6d875bcdd1954129b6db4524b222a00c2aa2f14d4ae2df6eb345c2d01d831b28d63906c00b46d30e3fe164bbf9e37d379a24c41c36490f84446fa6db345c
              else
                0xa00a0a8a886db2248836451b06c25ad0db769100028140556c2b6b028a05b41990121e480000492493a9a5b0c42c9000615c30158124833438706c2a0a4aa92412c973d2da1c2009b002d0e020c21a09802b3b60c00c414349adb2cac4996da69371c70bb685027a3780076180160b4401c83006418701702820805120a30b8da10d600901b2d060d44027638028000e86c290046402814c00609142498660c0e34316dae351c41801825a5544864309246c0705028724921a048124361a488014030c0002284920805990b62d5bb65f2aa4240dc26826b74011752cb51a6cb9609139a01b4002a1dc2041da646484055053262000200000800807c081221043069202121120a4400c031b990dcc970990082da205209003b600718280e910082a4d9a8000590072806016cc000a02118a00a800292d60400000000048dd80401bae6019240000924b00104a825a398ca1d2c0034c4824924120e2402400460112458040d89c49208006e80000dc0186e48e8158b2d23000505b6c50ebac00f36dc8a52a828b05b78d6e515c6ac628c090003a5af67b36dbade031c086e3a558eb6db6ebd836dbb2b9b244b43cdeae45db6db03def0255b6c8ad7124b2ab249e489a45a08540058000020e000145008000048c965d25de5554aad4593cc36db36d0440320c40d4494db0864e8a44d5365c76a904924cb0297e096410175c937702b667439ad120268974b2498edb5d051a0dbed005f104421b482d9b400288a0a4965592a0d896d49cb4db6d8b814020c641208482c906164402d10b781900a84b68832090d4b8c1188909302910700340b200a06ec69469b7586336ad0019366094485c0dc75892472390088415a8c18ed924b049a050186084c012d800080a01926e0f02280ab64e740a01141170a008dbaeac8204504b70c092856443096c30042e08280049a5548a185cca50b2613b6de400490b12c352a8054105a0616924920f19418a50a8609180048060200271a10c0e1800a180de06400042292462d8e3083080413494340141a4092000659c8300c01f61460870040430430300aa47248f002455bad80d0ac372380a280118ae36db71b118d12d49a1c8edbb6a16db6c36c37f9512edbeed904c320394515d558088b6ed81b4c54982d345a9039629109d844bab0087301306404187c00c0add524b2e632db64875d5badcafc43d1a61061c9af81a4421a814f04d13f0fec08010a0024a90103a831800ee706a430172000a81c07b210280808300d24840090a00440c0a86d80b4194010c8e31a8a460a5368d6d92024514014c00d2088c5b40b45c5c820a6ed5b0007ff0dc512408240203104a00316408a01b3091032252536d932edb3ac9a23049252b56d90850a0d93079c76b71b79b86428d389ab6db6cc9848009c712738da51b8400
            else
              if index < 27 then
                0xb4c44e3e9c9ee4edf9cb3e6218c9290a011808248104029404020b88c062c2e41200a069260104140420840000866e4038db81d6e015815d2048606f5bb697a94a080000011c6dbb0d300a00000163ad88e46e56f46eb76eb5f3e76cc39a4a921141906276064486aa01b6c0bb40c264d01ba069353b6d9d51825354a42dc2e76da35a30cb6db600b50642302c002231414a152a00044608c61e48d811d14028e3931d2400042040114040114018201c35ea5293129d6492512405222534dd2a124a5524924944932c9063a6e6438282552640bb0803a1b1201a8082ae116406126a4c00e021d1aed8d101140c10e03860278098410206a2901681764028401b0366541e65420a0376d6db02916880d5007545688a0105b6adb655c0353a0a4561b74476db44b4ec2916241e748b55867934400a2802db98cb55a28124848e8526035a7a4b692000177001006925954e251499a055b6da1906db6d9324ac575f9224a7426a8b6a49308187416a0ad46d59ff3c02c5ffa28c81235f1a802874001b25c990e64c30020412c8b024490c249860c7020026b9832a442a492060058804003225648d01952000ac66410006890800544a35028063983b1a8520018060b0f6000605010d8002e61f6686c51120814221c1058080002c03002400034053028d02a3444703a28b4498483610088b76080990294135469072411da0009258002d005a35a532c40190c089048144100024490200092c326d2c885186005c8618d9b28ea634d0a006c191c808d4886a959a8536824969e55cb52828302a95b4084c10c980d248290203102c0128308018aa169074352a85468200e69baa4071010456dad201602e385ff32a298228019a723700cd620a00a4a2902030d86e48800d860024c10d161401040a2840ad2c24d00024a06da0516cb68140a105b0045140a04108a85c2d42534e3000f33c1f4b842168d6d0c621e480cb2d839fb7fb8c30100c045402442606286b800025ae0005303836006c03250616c1bb60436081801442088a896402811b800389331a0804f14c340808c1b60d508020180d3100b006026185422c0a1881c2c0034301d009ad020020141185b800610384204b60de7de156dfe0c26904828140000f64d74068e11dbe2b5601e64e3cfeff480e3d8033a6d945a0e1cf3457837a8b99405208869db3600fc17c7edc001be1cf0201cf293820911a925d720204288d08401871b24a11d040c2800432161a081ac3783e09200005160a08489218f46a8104082438101b783248638316406a042280aa8e26924604c91805612820000110000a024240264834906de004e4ca0480841000e820462050031106a9168a4230c4a08480001291a60c903af41a81885c1469a41c3831fc00361b6226eb3800001894830000d4603110016c9aa822015db0
              else
                0x6146f51400126d0aa4550069c4125124d47404aa0aab54224809c0378a54a3059b9490792a00401098060000df8342c702800a220206a10492143814524963692d291255801251002588c4da4314886e51870285409b133046c030428c8680ec0e2d7232242090ebd369a51c4d491077525563884818c244a489693504d1c5620160b24a8c5320aa4d5c0404124ca44da5004220a28d2755605a9548d9145254499621401be5146c2b41906dd095a4ca18120112098480401208e08202001441c926d01248a492365c15c722c248824d09454a9c8d552249252472296391b6d2024321a040339268925144a5022495b249154a89b9062e8df40a00100a000011091408040054030a6e3613513614963b1a4da0b84ad48d0aa51490094501c00e24196481c12d282c0a18002015492915a0d153aa2553692495612534ada16092175ca592d4d000e94e980080010410212430020210480e08c41c0490201b68295a8a026f1d046410000000040c906036a2100a60890c9000124a137102284de12421000120528d04c1206c30186ac0885808a84128000004648c0036d802801528de2a9126d5401849271449351d012a82aad5089202700de29528c166e5241e4a80100420f0000037e0d0b1c0a002888081a84038142a29249246d2574a28956004944da4314886e51870285409b1330760030428c8684008658a3103ab5c844848643af4da8e349352441dd49558e21225244b6928240c6834715802582c92a314c82a93570101049329136940108828a349d54076a5428037ca28d8568320db095b499430240224130920002411c10404002891b228a4a8932c507249b4049229248db80d71c8b09220922a5152a72355489249491c8a58e46db48090c868724100da249451294089256c924552a26e418ba37d0280040280000442450201001500c29b8d84d44d85258ec693682e12b52342a945200ec1009402483a5920704b4a0b0286000805524a45683454ea8954926d25584949ab68490a16d72964001d6a6a53a60800104102124300202804800382310701245805426024c22830d0400872a09852481a31a0d0aad085b850aa4d3552495091688d4039aa5a6d2806a04488e3814924a50924a12528aa42a4964610649004928928105146a5a800935002492400064b3980008c180761b30303354b4da540a0689113b0292494a1249424a51542a492c8c20c9200925125020a28d4b500126a02492400064b398000118300ec366064e44202492644200000e6ccdb4c92931832461c861834800000c001800001c694e921b24831c0601a490c9648c580c0f400e536802d1269a48990492600604904920002002071000098d0149610ac84bc63b2d93990973942922cb074057924910000000124910c0180a215251149120051248e4db49050db
    else
      if index < 42 then
        if index < 35 then
          if index < 31 then
            if index < 29 then
              0x1cd4029009da3835121004c00009008349b04474326060392011c6e36db71b76b8db6c30092000002418012851848aa2415c8883618041a76409b84d87016d5242002b406a4c0ce16922ec01414505489d92873279db53a20a935300465681640c5034a00032405a00d06dc27007426289d8407b73542e825c12920c98306416450a2491c9b69141094d92402e371206d4d832131a69b4ea3b690382967591d0001c96d0184ad26932902dc91b6db314ae30810686d206d0c95132ada1b4b300a4a00d86925925900885140809906a5140d2091523754876c9a5aecb6504ae5a9829b58c934e2087a42958281b78180ab480378003932812021040010c08e88000400ce093200200224aa50a96a068120d231964120a0a012080856a26c8d38c44c94693326845ea049a4922a2a8ebd06a0621721c480020980348002800432161a081ac3783e09200005160a08489206f46a8104082438101b783248638316406a042280aa8e26924604c91805612820000110000a024240877083076991d21015414c98900c0012500101783024c2586292482048448a9100310c73655105a226e64b84c894984801c32006c1249453005a146a1a6ed6db06485b132436c126375b0001842c0c820905836d501841556a6900106121b6928346380a6ca92a82cd292072595240135840952287154554c0060a0800805920a192062082039b2e06c3a61b8981186002482c1254e60012698c3000186c85b6802d83216582d770ad00860485d5a006f1a51b840001049139128e1a4505092228a451482496390364881920924800740b76d5093248490a922924882b50065ac492db6b613928832b50cd603321c92da9548642bc80b721e81554b20b0b521d2140046009385173001cb8e85fef712471bc21e5a120649b650e018944521b00c008a45124929a408904861925a48b680a125536ed483143260288aeea104c50e48824998e14c00c12d4b304280e38004050889b631d7b69f60e4299408548924924884124db804c1a224589af080102b270298a28a30c52592c041922408245b4802c16d009900281861b8da914310495400021ab781411493e42624134448eb16a101040b4890d153a8190849349b0e22238aa452d6b0ec9a0194629c00c40b083b6c8e000189d0b040630e8601c2a8240832b296ce045bb521e059e515882ed12a699572cd9abaedfaa856ad1204b510ee38e93b080409041b06ba0219f08016c806db6cb700cb2cb46db6db7c309a0d40d81998beed680026a802202a471e03707ff85204a4c00ba236f3224105a05328c05e00f41f8413b664160c2dbe8d048a26807200006da0a56a2809bc7411904000000010324180da8100a9822432400049284dc088a1378490801004814a34184481b0c061ab02216022a0c0a00000106c9000db
            else
              if index < 30 then
                0x12b4f96936871d04c2a500b6589e6b6cc859eed25b248028bc9c422401000c17401c80007341009189003e04510445680705c6fc740ca495486448808411129a895492c924b641cb248128c3b400129217205261a40a5124db280a96365251502b2a92d356d1084924924124980bf0e482554b531ca436984832104c038c02ba08208138055689224aa524936906544528841043054a242108a49441476a7229246996a88154a4b24bb609481c9e3221460824c45830c6dc00f0f2580026c03288154d12a9245524100a22171484a401801830ed4060925b374128849b922824cc29ad0068181b016d7b6c2598fc2838db85e8800700017216441b6e0108093200080828004b4530c8a30c8406081800826808d16a95108014c0500010000a4890501490622590400600561284e26ac6056e321248213a4990d99ba4b6c2c9aa9249b691820139d0090200002a0000970342d8b8e5d2948810e3525244d48ab4a0b238cf031a4d416d8ddd48b0970a105028a300162597df26a96db90a2d135a0d6c36ec000b00c0d9a0d8192001b02250949209d4a476800002801289ba46496da692490a2a00432a080c601812d000b45368010c28720c41220bef792b5001b618040059409001000800680204620508103544168a4722c440002520324387238910c07697051a49cd48836280700000001402520c005309183c902548240091c9262746c421a4944c202a4c08092a03000263a320da426a40349925136c6280c0a26c45535124a5953108205028000175da800509411811a950a8419b2d0880410880ab8e9a0d74a8ea4aeac27a2b55b9227564b75b9b126dbb2d944d4b9250d875b0031684301b015a8804004b4b000101001001400001491402018a218517249400054d060014349aaac91a4a5a6ed340909861860359439441c26f8146db1800680db08020371b81b1610d82b2a4a048152a49b26c80ea18949a20665836b4420550d700a186001488d00538000284481d09c00ca88325ac50000259004a374548208d92a43246941d6c5024800230a324400360e8a0ac02835002e22c8081410031bac2059ced14a1810c15904949150014730d966d608b42247b5dab6012091288c26b04019dc6bf80d049041104a48a2550830c07008c5a2d01a68200201a600a0360244d84b510490288210018020ac21860f08c841a06000a29108a0831b225b200c00a58916126dba924f20b269a82592492e974c012098c00306f07330480d1c482001da00711291b9b6e20250dd01b9b0188036d25b2ccc0582809203638e004002da248030441681c2d30896db720100974311bb6d408498a2ec306480c24a218700245b4341314225124ad410c8e1a24acc30130461ac208b481d0ab390c4c4056244b09924ad39292070506da8c52ca6a76cb5e0950b6db
              else
                0xa0558292d20d76b322c9c92000a22186f01db6e472860db4d44e60209b0c37525550197ba5bd58db4a14d45381c602246dd4286472580bc04188db7c8422b6410d24a189a494722808b25cc04925221581600622288804c8a550693924089a8c4b1d538e2d36c20a0082c82d060c02a95cda10004000d1068c5a000004400830da021e02143528a5525055031ce3ad4892048ca88212f24a3495868002145028200010035436a514a489716192814b10282003100020a000c892554d801208614c196a589371b6ebd9b6e0b8c1708e4028e15702fce160b2096c9b0a303b8565b28030309189b2526a090b9061a4029122418a8b80900e75c19c0eb60b70d307adb7a15de306d4e44f0012500806040882254801a587154e503300a22645b455681430c8086236db60001028301576822e2e600644a0105814dc6f402a4925624c012aa0b8c1a6885c70c26b28c94080400020830daa808716811364a400101700c3000804018a84aa40a07004d254310124d7002904ab920cf212441c6e002db6b8259b69461800134a49245524e496296bca683003042d1c0c38e2502372402529126c2ea40a3e6ab59490e09ba864884a4924980e04d261a6a40a9136d05d500218b0c11032100402201204a560c2628385b0a0529391a60401551c01b82b60360034d004144000c482420d50820941dd694d3706b6035ca93cf50ae10168cb016442ba0020244205066822aaee2e604d09909200109218501591148c80b80c40ca28b85905901084020b5220fb8046e540478094628400c001002081002a2208009b40000182185051036008038ee0001ca805e16815216d535a141ca801e16815216d535a01231871cc380a00b20805b00170112082092490212c8029612e186390a010602180b2119c611bce40607001a6018029402a4804e201ba5650a49c2e24dd3d024a050a001100008000900005bc40a6e0248004984eb910cf20901cc9c0d84c0950014184106011b8506db228014400d22d905a2402190150084926404944d2801096c38030c8618619043208c3000269292252c91c92a4aea92c86404168f801871c030a428018321290328a20d813d00292d020c001203038406c3170176c2b186288055b0b4802540620a6c00290a5700002180d849204b35b39bf00700573622a492808ae1550a5c6080040e05a5588db696db4380c22594a970b6d90c3a63c0fa4e3d09608ada9ab82bb654109b525673500000dfebf64bba01b304aa0004d460b04118a05a40002402d1b6153b6d9546413b2600194d42000bd757d02da1c00803441282285aaba1d8050412ab50034508ba8100b13000052573a5e2d2482e96cb36963fe5d449b492b6e532d71cb289698d992a0384a5b59a59c6948003223a608a0d056dbaa3dfc025041408212000001449019544b
          else
            if index < 33 then
              if index < 32 then
                0xb1269280034cc563b09648ae4a4c14c9c80510a84daa5536b5212081801bb6c86db6c80ada0d34dbc800006340010180000041275a6c3c825070103580503324824924bc49a7924924b24a19b25415a801d391b1641095aac94b3fb3335b056912825923c90201208140228a0513a404168003928325ba852afff9a8180206dc7007c061cfc100e50e9c48d68c4b649a49a9063ff9824880bba24e820923c8b2c8b49a75feb6db2cb6c8e22005140046b402490093c6db688e5e94b187ff3f84221215200b144bb117f064900a516c170a92608090a928021a89245548184ac1688461b905260a80052496492041b5ba08b5824090850494415892263ae90ab0de6eb6ed90315c6d86248ed9a475b31228000104c2d014b24ab5075002da8c6da7086804599209a062418410698dbd5b41e6d819b4502512d8984f2080030e8db60403f1024041505120db8d892da355b243241266d2963f16c9660056454eae2c21f20826910bda0902d02e14d148d6da956a924d9513135d5a4b5c1b2156db6da4016816dc11040228000d7602cc0db90164d3755948acff3f3bd275badda10124910061fd9d5d2a012cabf15b125d8c3c71dce1d9d1c9908661520929034001db89ab05ee7700081461b230c289c79239702c60000090e8a225260076c8e6cb45d1402300a21a91b514d628a06b8b6080241adb50b43e05a283c8db6a3a7374e018aa85903ad534b3d237120986145108f2b5849249250e5ed8e2000af00306e40c80d034a20514054c10016d320c4454d180068adb84922086b2612493e922d56b85b6d315136ab1d8e1a0d8241089842100b70228c40042b52a6e5319659c306051e49301036306f875f2a401d1921e68189d899edb95c7b6c5f0e783c722b02041590c32d48c20583b8c61045c16494b808f819351a21806c8e0cac384edc61c80883aa6018b2480fe21436bc71f6807a01ff400d88ed930029321924b2a0c5443a68cd5b4117adcbdd34da396192371b00e916f2839d9c893158b6120ae4c08d4b4240574063500241321811c385b60930891c6cc008a0394525228b22c4300081ac949228a29c3116d000c00000005b51001c1b490efd22b959e029492f1153b7273fdddddedc9cbaf1c7e051f6f30701b8005a2ee0607eb14d2d80924db4092ed20a09691c81451cfe908024030ec5038d7c40e281980228180d01b6c92051d76033101fbc3bb84ee8845493767240f02a4913e080258e852676a834058c01c804039d136001071200865186c29207434024902c60003e6e8030092035400a402004e000080502056034a0c0004907540000180e301f001280e380122001000902181830008c044454840169c91351c4939ebd38c01004a40958a320020a40020b6060400000024b2408f0a4b223028008a1470471db6d0204a2828
              else
                0xc0030db7436c9268201b8b6f16d8271b24819a4c04ec2664c909063b1510534aab00f5c132db7465122b13636dad3472c92502490484945891b64012c10092ca9dd70d2429d2925a626620ad8edb4df118e2e3d7f8ff24bc6324a27e689c492aab4f749db9241349d2413808450d9183608106d312810928501632000db6c1607010c33430ee3986d894c8213012481480694170200080240e0a0c012562802103720428a924b249205c9247a591bb4bd8ed21db489d25e321369d8daaeaa126d835a4d23492d9009c9248eb72d75b9a0e083e7c67c7ee0908240dc89443300c4086edb6dba6949b4528dd650e30ea51269203001903c52164801a1d4ec51b6e4b0870ab141a812492492414125bc23a2885200940844c2316cb012c38126020b035d080ade000100f2c6ee01ec4662371da48280140145b25aa5db618db8ad364c66dd1830c38e38db6c56e36e441c8dba48380580ac6d5b7736f3b5bd6b7b3b9e1b38ed75b6dee5dcfb1b63200604016db7408ad41b6ab724bfcd2100624502e005c27835964d049289a31c11c862e4b2f91ebf65002c516718c01204cb64b7f808030496d6d165b9ca000150da26c555a8c8d8ad08d06330db0de75d71b8b86fb3ab16892d22d07309324805b45a24a6d6280666f49b0915a930ecdb46604dda1c968600cc681bb586a302494522c9000c4625a28402164140fe69201c5a04f2680114a8dc6eb81b8da4188e90dba306f465448820400100500cb25921ae834300aa30a2502012dd258414a975b0e00dd75d6e981aa19104ae0a43964225b2596d940db412dbf092da249ae82035e1a0d7c98d8350aecdd0eb6dd8ab6dc2db6eb10e66400012801371b6dc71b6dbb9b1580cc21b91b74376db23af365079ccebadbaeb6b37de6d8b4a0163834c36c5bb0f84f30080dca1839a24b0366801812c71c4684a48d9c1b74caa2140a9491e76ba090cb11b004c647635500c3cdc6e49ad76aad862bdb616b145ad813d8db6c498ec04184934c73005d04904028ba01a81b5c0e8acb00ba4924180dc0da61e4eb8557e8c1fa050492404224a5ca3d1124088524d6c22a61cc90193166a014db81890affd6180096f3f5397fe1e4584489502b1d520206c914b3ca34924a64e06ac91159c1137112b1c9e082caea99249368b92cb1326d120992d680a0016c20020e80435d01d618a4690cfc675079d004228a4134224d2236cb700b49b582861269649b4958864d65622388921120665964a8a664742d2103040c926d6db749649255e487492c9259259244c2d146d6bb5a376b6b4adb45d64a998db6db7249134ee5534f64bdb6fba83b6ab55b723fb208e7f00904121814528002d181b6d1485edc49d8741e24124818a38904e5f504f1b7204974e8a360c025068e2826137103f4e60b8ba902fd272467d555a1
            else
              if index < 34 then
                0x9851671a00800b5804ed4541d04a24995cd6bdadbb3218619c0081a0650412a4603dc02092d16d95a110800960805456a01821210222615a92469262d8e46b47065b80e586db3d8b2a6249448259216956c20241824464824601f01000a08495431803c1a3bb0287200602008a1bf0006001183b8de1661185b926e38e46c49241436c93846111e6d390032425240801b8e310d03025415b6c0f160101e6c09a06024924122040b6094031028109148300114b6db745bb52280004400492092db60073097c4483650080610340036d89202000dc9238c134800020d90902092ec4a0106c220a009420d8169a06b44502a154026181b483c7088e096871b6d8b6d923612412412a8d21b40340e00426c800d3626a36c512a446e0903801a01ac42001924824021b6d36b14c2edb40375370ba9949b89b4badb6eedb6da804d16bd2b61e4346cc3280698e5b6ed6e011101c0c06309259b45a648301062285a4c92492482d96d008a5696e36022d0aec0019c9ac01266d68a423b6d96b9436f001108104a0e02107c919c6106186c36fb605b092dbb528828602d8a1b109325203418ccd9c06400c8380f6c08808996d404965c8b6eada0004918280032c21006800b05924914914d258e56e064920614a0810110083a312320084b04005010a038c01480698981211b0da90c042401441000cc90401db41434049510410761400416dda246ed920d00223b73b7612080221da6ca0016e350382a14d26658886492015c344248000a00a55a1874006c08364900d1b0d5c130024008a8d75d4c991e6db603104a040cd4a48802090a6000090c20000544a24b9002b654056981883008b4300360000368d5b6188dbcdb6db6f6819b236888082b2c14c36db703ac3108005000c0203884b64a4c4aa20386080008db6ba3cdb1681962ac3431413a9241cc9b888006420e838e15b6d801b18522f0382e003e3024168a36a4d293912368d809948a0236d55d4a4c486976dbb1c1b7238db9586c305b6db06d0086c08321b618aa0104b6590811890415a892a95b0b30d324861923693a938dba943544cc3621240804602899012002430c063053a936db7524019b4134a44dc2e30ad2aec9c05256a512aeba6dc8a181b26800241ca396003b6d1ca6e6375a7299293a2d647eca95fb4bb1480610470920124680e09a8032c1527001466562aa1007404204d208081236330004047a711bcc4e4350100370000052170113405183a0bed1e6f3ec10703814014000002932d000002a2421a6dad80260402101872894932928a9b249292b80ae0eda21a1ba05a306c42286c8c1b604621a186d90436e80d3d6865b604128048028004158940ac11804b0010c18b2c96178ca2318c52484c1a4934f38c1e0db09046f439024093012d825b272504c64c04d16b8d0a4d25
              else
                0x3cdba0dbf04023b21301b5c6180a0c00400c402802075c8dc0c571b6d4a1eceb02c0700025924934304498a8091003816491b020818b28513a32c412212181249bab0c9002b6e5718c02135c66312db45adba03cdcb5d62c1210007688460004be64800fc6030020254d01024080102110412a94035516a26c12100e349a158714244930db6adacc8c3745b48a06c9b0e3008128268ac05b0b1bb2d84615c9012591000c3800140a05031412491995b22eb4101032d0406eda1b14e282ab148c80a20124124b60a0c9280082c46e491b9258ed76d78819b79d6e5118221818204718408c8420edc8db724908000964924b2470d34121c61995caecb0baf6db6cdb75c0c45182058edd2eb40086b75969625d45ae502d7356c504003723774b27a6222050841587338248a85400a9965d20d5ec3218dc50b6a4526ad96c4a1267d82005209092499a9249a958a1b32221b9034057abcf0db1b450482012125215c0c9ac320800920806120edc8f0c101c8206e315409a0234d0c800e8b6c92402051c0c00c480081c763aea8a59245638e681c24ed98106ac5b581b5d75acd4020c34070010438d272c8a30d0500240000000060493ed96c0a008128808aa005126d24c902e37f4492c8c011bd80d821b807c6e36e48db74370007e492476dbb20242a2ccdb6060a0248e08e08f564403301b1586ed95bac560395ca04d4c2c46d8b0c96311bc04ae181548c205b2608055b76ea440dc91b924923a4400076d2656f41637020140800e28a02543c091e06dc71438db84000ca64b24922905ae9a682657b5a2ccdb8e0b24b6983501e0041a5125bb31288c37236eb0db765d250f4f736340c599478713ac12c124b79920d490d065adc6cda585452092280910494d23020920925b2c1209a408c516b88481bb6360492d596426ad560605b1b68061a0ab8d8ea8136d262d16475dc3393361cd8bd40b98bb5b50a248c4b59082003e50251f9d4877dfb4aa1e008d5b61ba05830d8638b19182dc6db6e49600dd8ed80d000a09448b9c6e5b349100110000248ed601043b649a0944036c46e4924643a1d7248e092b7a37860e8c00af57b379e75b6f5145661011b58780d9e19863779e170828cf056a294801b6db653a5974c2693f289255494a526b524c249249584c346c83800e60e33c68f06b69b67b5c0a44800c000828818c101e0c80b7949234d44bcb60a4b2ac375a60db820ffbdb8000018720df5e7dddb5048d90241186183ca1b6a40746d47720405b924dd80932418992d289270268381c90003addaa00680fb405372b6df8018005b78e381c62374005020b61b0586db6dd724888ccd926ceb35bb0360491b79e7937302e44c3e89b305b6da02007248a016000026d09b02082156c16d563a8600214204612caddc40c0934128d221b6198a94504
        else
          if index < 38 then
            if index < 36 then
              0x3725aed6a4414110c400c432722493db6c290649518925224920001cc0481c8625a6580c0073800c0880642c03033991b0da84152a048830c21804588012d375421710f6c404c8924b824864368480c60c490c91901221a92a200052a508c30900000e1840a2d1128d8045005a25a2594216db6eb6da002e25184051594f2b5492402392c92503695392924996d6e9acb20d808db69a1c13713aaedab6a006218080816c0015a04b7237739000a007f91118ac895844540422300820910001848945ba816124080284c162a942000a4e553692cda1246a48945556dbcd4501ca00c21039b9228d44914456806d82693436cc80c286c36c8a4d0c574b280648068d6811b4a4495284353096b4a828a1259b2586470292c9245c032120a61431280800010882c90504260502b70101312d0d34f3608109a4c7332806091b6290919669248494046028424434493700250ca21a94106a20170992251c001953070a0106c96430934d36d2a92c2a536d0119283620298541253613650805429128a4112db0800836d490300a1b7192523626d9a236236dc70b30d2531201988abb6d2ab61b32588480c868723b0e1894284cdd8e3aac694d9548818148a4638edb366c6cc8ed90b4ccb6db6d5659a8b4daf41d667a345a85a29fcaa2194910ca49248208344459129b82b4cb249b6d855a69251c6935524a552c94012a049624aa218e925866bb5938127050c449552aac55064100acad022a0608011619ad1690326a9b293c3a4a04a44a293000490375356c00e8a58a49959542b24a848515349bef6c720762726c3349d55656933381e2d5d7e485b55c36c00186c0e84906db7630c09366356a35d76d5c188c900ae574364d895b5b718b6b36daaa61ebb3902b93922aca24269d8d81485ab444021129044a6951a980c489d5500c1227406db0028db61b96856d15b1b015924d76b90660088401b52da95070280040080590540a028aa944324619b046c0946802804843404384100d009a5924926d0c924ada198d0bc87db606370531c85c060142600c90b651455240a552536cb764d540c41aa79071212a165a49da934824ed49a7d6f7640760b369075e5c169f2d499a78f248482d295160a11b4132426c0470c0480aac2813b0a4cb681bb1a9c1685688a08924b018014c32a49e60d8c004a2592dc22318884240412492984800988010e2361aad4eb08952418180c2e22190174256e1b0c2d8180d81b0c13646294000441492015cb0001b00111b6ec146004d80030db4a308d861b618614a36d206854eb28b55cac74d733c61d0cf7e50254084806a02112080a04142db5594db6e70c8935a28a02a02995b5b75c8eb4db93bbe3aedb6df00050c25525340bcca2581d607f62284848a7ca9a017b17a5b586d28a4579b0d9a003a3e733a12ce980110
            else
              if index < 37 then
                0x806028c6895045c9248dccc45456c2ac82d93492cd740151042b140002800c606dbc642020df824c00180004a9cc4b91231ba42892aaa590366901dba37c18a4942a540108ad4300118c0824000a420a28150006a8408c50c054018037ce06400158228a21910701281040502a04a0053b6a50b14d96698a38ad52d00116db68114dd91b52d92496480c944025b6591414ed703825b690a1b63439206c5008b480ec0213493800818025ba9264c00aa011d00080028028522b50240949060a404694a924900295064004c4889a414433a0a486402a408e0850c862090a82496483e491149269da0a2d302443f0d80a15a2481b2000550030024a6924986db84703a1101b6db60842b6f5b6b121a60a02186a066964090ba0d88b890c8948aeda49224888588904411baa27036e26046d810d92aa4924ca94a945b849a6546cab19fa432b422322004be5b64362493c8011074879088284548a434c840c1582235703845103621c04c084080802a802492072500a8986c50e4808436e81812492a112142c80c315c8188c0b26036d848a3ab4025c926db5349252daa455b6618e435cb2db69060ec9551206a82855291595a524694a9932b8124988daa4110ad30414e0ae148a9557abcf5d5bd9ec620006b0dc843cde2a5d6eae405bd236a553c9f800042aab08410816100a02066c0141b43c0916f000004005c08000400142c4a0020240007094092952480920504800029460037b064924064900820024c0dcb602db7442e3c075c4101198cc8d8145080b2804d188183628894eaaaab64f80600048090480d8210002b02b101302e298a4bd24900824ba4e0329924934b00321959a6d8e6060a21d7386284b9a49cf9221a4e9062340034204000052db451058ea4120a58b1c8c594d29780d6cb65763900b86da6c0fea382416d02848900a36ec750620acc495180038c99136689046a3769c241aa14120ec36c34c6581a4bd96db1d92563aa4041092692810a5d02395ca05020dfc1c00406d97857a0e009070036df008936096562d378108a20206a4895a90609169b9a80c4a40180549274904c576b753b12094a0a31290e480411896d4addb5b18600a9a934d26658ab16c9bb4cb491c5624db6ac0f27aac1701c8a5095b355a2dc95568d961f3ae12b34495badc0bc038e0d258e6803000000e00412548db6cd668394a46db6183b574e103070c342323124d061dbb639e240ea35036ad804155310091cee0925928aa492573d6e95b136d716122998d9b6a381e509246200d993271b6906c4606c0d82612400404acd48db2df7640753f3651f5b05b6d833861bede844c868c124b6d36130f1f78e4ab43aeb359453c92f26d537c7bd01ea40f1a0228da88a01b21b0114134f9b0b23488fed691c81292e4801c403104b820268f492492488400
              else
                0x9245544e2b060a03c26b8214bd31c05b25d8db9117282224043202880490492d81bc0c80124e24da91c9049298dc8e664215a003804902032481412424802490089b0dc0db6aa76d09082016924982491154900256da92aad0264ea9017008e48a48498c902512090400c036c04301c000024b240299436d90211436460d99084d41012492492022802b96d40a140b6d16dbaea1985ea9a0c931bb246e531000038376db69a050051858594d963566835d6e956484990256d09090294c8028d82dbb19895a98168d6c8c000a15242101118601148a05a51b5122931b6236ec8e242492c9031862a219262230cc31c220160b6da1c48adc119040810dca6891e2000d840e12894e0d80ed7096e0708b0005416d3421a902e9856e310309014ba2eb598285436edcf4003d012c4b6828d2360d11aa896085b6882dd48105ac0186015a00130f888400006c48a93691fb6401051606e01036008320711bc5094020190054c24044914a6637800924494364512925048424080801000800c036900804e00d26a4810036c50c2585040c30a080771b3497042d82300080504961e10120cbdbe1db71bc60916490482492483ae111c925b23a0492010472481daec8286eeb18b6dd250033564db455c90ae576876db6571c94392002475bad801d006add03401b6c49010006c20060111b0db06d75b6082304012462a04186da00a06a000455a0b5bc0c95892cb1e12c6060e301e933cdee342111c6db1c2dfa84a9c4945725242365a02b22bcc0603606758783620b40a3203cdb6d806d84029273a20743168021a4bad8801cc6c2880c4404e37b6db6c401391c2ec3436c3600a0834d0e48cb6ed6e376db5d6dc31829c6cb7602d961ba0bd0426dda0f41959025404024944965b35524904828265989cdba513a89091bf24ac49301c67ffb8db43b6f4bc96490489d43923884d2db6c034b657624430dccdc02315b2a4404ed01336db6db2d6482aaa651b6660720605024b430de628b68a087a8d851281c01581b6c4724918410a24cb564a91006011025a1072c0e0260b0492b8eca1a75b99b0f5118b68830ba6d1b1abac38e000031d9056e39308e39cc4cc14da10d03126bae9842f8b0e5a1c9260001e270395a79fd2403cba61e2f2505c40c0718ecf0e7a280561a0a2690062ee424d29131fc1269049340a3d0058292a418d8a0040e24ec420a9000b19a49a1b14002102d182000100c0a589c0da4e0860b4381d80204c55001d0097e426008c49d56d55b6da090b3753298101042813092d30300db5b6da4839526ed69b0805102a7701df3b6c05030c101cbba9d5038b2d41510006000306260007e0078b80243e0120f024b4d935e65be76b6c7423b6c0b6db6db4cd46549247346db400081b02ce07600a089343c080217e242010493be3803012252
          else
            if index < 40 then
              if index < 39 then
                0x6d80282ec30980a4aa05905c726c238486db80aa51ab1a95a655a9b8d062272ba2b12e57ab5b00bbedb6db6db4024252452492492550d901244a89240008a28985bc58b6bf345b6da8fb4fda212492c82b0d93d2585c909209841263285375b4c5714e0660add0846208b8944910b004e35528a54df191022925050b044b0e3620824892d1882c4a489414c04b085b6402bb4980298c06426d924120aedb6c047445b4c0ea1698b2491812d30f061414c892322b53b91301c0001059224928134011a0a9c05a28b51b8600025014415376ba7271c9030b82810080402db6842e48010520000ca40001224920e812480095202d1851126d8806116c05b46c071c240c04c71844824d709a4b10001b9246ddb5db5d36bcd904824839d02d0064ea518425828046230017e3ec4d6e4799a4992edb5d8e032e03140944b00103004104b40d9ed3127d59cc49db0c75c09249c49db6c45002845905a29b56da452e00342e080e861d36d2d292363514361015243145249a851db45081b6c300384c8e05c07e9b6a40a49311d8840d8a1b294e330500000cd92941191124aa71200248054c4a2a63888230800c0a0089d2cd60912c2e838a4a0180ab4010708848d6df44e1136f948419003402900e0250982090104000b2180ce2716924629226f015249241821244a6da0c5001682609680050a438056418c001a4b6550a25512525541141c0b01c14aa2e4920a145a54a928b6cc2136ec4ad5764dc010d25e2141d8306ff80c90590780c11632dc604b404030e4950820a84155684a85c33b430e481080803021008c122c92480ac4924920c32140e04e292003401b6c49010006cc21c76db690437681802000303561a415c0e389b524839021192aa51a6201211128dd9012aa42841b90201484815054355b1004e98e391c644a4041b61b618600008923b40d5b9102306da8948f34f3924935da3200440000780b20aada066d96d8185260b4f21615b95ebce2481c70004839188df40d281249100c1249249249648311b01001102406000c116498c4da49e3101a624db681924b6046896da2b0cc92410076875da1da29005d45d730000d889547155b64d1290649003492540d201044b22301da998898894a9441005b4b06b6cc6d96d926d9db329a4995b14d34eb6c00140106a20027516d000028e3d340364630c00240c7920da221ac7e825018fff9fdca52ec53441c6d4960801c924185b02810405bae0828541ad800416d8824f004022815ed6828d24135c3410630496e92d8800240a40023801620b2b6c404b71db5b90000991e28c49d75b70160900025005e04028000d66b7ac2d08281b024f1deb18141b71945aed7f778e27efb022efb7389db6f8cbbdb6c17daad88c210c0c6515041208c01605222009b5063528c5cd36f460020f24844824
              else
                0x2421a924a4aa9249104b4044528a28b400c13097a6441272c900b1292392922aea24606086500638200de3e0318a6122400b000e00046c08cc25a70012375b8236d9c00c0162a80392428411b90c4638390401446570ab62ab64a1665782b71b6e7e375a41c1424a4d2e4094a924f36d2aa052da0548a16d38d24a5b6a0449284902043014416e92e905096928d7436d86c5612754018df220cd9a8c24e0324839083060121800906285c909ea82b537246558ae89b886791064c84e49803271636d828924932490b92590da0a46d06db69801c2e484ee071830c3390926da60814b40048002a4a46025b92490af42112427a0a424189448c58b45a620122b92089129290924db5148d2c46636ddd7520610c24124d34864b0400c6a440a49210094124149089238126d060091494c71464121d940a9d8ed3a012a0d2c94c209acb82056802d06da4224806a2130a37288d2da2651534a8900889c3248196ed2446daacdbab0017c98201001098c1368008b5246c76249c2dc76db6045274d351766482a5521116db5bd8cc5125268ae64cf6c80009c9baa18c9c016c0a0c8256c900416f1908002dfb6e36c0b0a004052749200030a622448a0a4082568924580e201872412eb4088000541b766976054655b4550044161120171cb6843075ea4e6e8580dbaa44b35249124db41b90329252146a4ec0ac44a593b246e4924b53922b22b55a0a5514c4013a2bd26525404952d9501b70a410d8b6d20a145e7530c5400d6b80d0dd991236cd4e94a06516d375b513aaa220e7046e491c6d868430a00964934f10821300323aeb6e2a0159c920018aa072d440918ac680e146903183a5c29960b30924884c2f11e4c1054a625000ac130c92012c801ca584d905b41087b615200201904a90a3864b6db0390544926906090912396904bb60d71c6e038c0001600700b490051625a5a170806331c71c32d94ab124ad4ad295d12d68d62cfa492489db6db62b3689a48bad5d947b6cb05f96c950379b6e5565b6a9648acd0dac12661eedede5800ba524cdba0362db49c4d8ada926ecc9606495255341d00012a9058050280c6c30a0994e0093540841e3618114923a1815b7292c40e86eb746c49043a3375924b92db1b64926d26a005080a92925b6d9acdb038932291d64b75bccc2592713cc27b279a30b40148c00b00058730aedb48b80166c1001a80a104421844b02114ac80d030090b690a08602c70485288151005c9043030da0d22098a21910314030434012011a0042e390910260c82c9200010a39b71a49d82c0b2995532606000398c31076d3091db45718a20d457892540cb48886020eb2da496403802484f6384034064668a41c45c46b833afd7a763a05d2744c088899376638c764544153b05005a2b2068d86a14a24124b36cfe4d40db60984b
            else
              if index < 41 then
                0x52944605572d20a8e4a2471391b6db6d94146f66eb54420124022821b8000cc9250ea8a34c34b249040254aad15100e002024e34da9245010080810024da0090a151484aa85763286ae379d6e495449410250054250a0a48e290998925638ac8401b4eda902d3c08000000570380b6dab85ed76d59dea51c74696ec3abb164260018d191449549ba248ab52c7698d6793ec27358a5488593a1910cb590db95b623b6182db1446a395149b6e88dd81bae0765083cf26f4927928a2400336d2a096db00db488a60c91aac696860aaed6ca27609ba2560ca090000288230cc90c26d960958788100b55006db6d8297516d25005379e7c004ab6f24492491a9102da5a8d34f3a12076cb52b09d7757e5a7f6260a866a9d59b0a7f22008400918050086002ecc1a008b5d0000400a010515b915020970106188028084924ceb78d2a0cc04b2ac28db923b5dadd95256eaf6008000003408d890520c840042b6a8d1572604a7ba396ee5130c71a67540c801ffec26db6cf8763a050000b3100e0c01280071c0103a034704008e3f900b85c9e00046005c016d062834de04224a44905d5014070004aa0d2a54941c924142836d40036ec02d0281b60d96082dc0e46c144091693740010380060491082dbc8528922940a492024d6c251a44a14c100305a131228a292c2603a20016a0402022da2480d1018c922400004920d0a4902a800e032aa2492400301894492506c8244a54824010654325403c4a256d524192e24a50db3204921236086db0eb6330c011071b28512d607354d21282b100d9292108e9203c94281391c0000f310d0649289146ca8428838d81ea6d012c89389b6ab0e082ab5c765b54e421c34c618902021071391d003e1b0e420401175c4142ea452a25a2d15452461695230d8618c4968a930e400206aa1083246ec91296462d964b2d90190014d3aedb092992d4aba20045340000b52555a90000b12b554001b6c96d26c0636e43e1f0ed314e3409c4903804593adc060a6a2429b1a2ae9909ccca409a6dc713815adc6e1200286d881275900c1786e1b610e2764a065546dd89d6ed80436100520141165ae832b0e9028729b46c437d5518a16cd0812a9428101400dba3789181819048040c0514080029a100027425413d34ac18102a71b31bd29d649ad975dadd6ed68956b4db769aeb8d93860b26be63665a52d0996db64e60a6e37ca492591154dee37ad400c4016a0f87c8137c49b6e44a009543e2e243a5492124b5d24930914969d420105405ad971b06b0046eb60384de08c86490c85d276026258928244a38211055284c6492618a254ab53b4592032da201b59608dc80a6049290c19aa2901821901888010861bad8838ecb2c3c8642b584cb2489c0db89811b616a817d2481b81b9030c3809500395a008049a12caaa84b0d46
              else
                0x110005000d3616984d06c90da69b6d004b6811b9700069b682c088010028633b3691ab11265c02800011b976bb02f6db6db003a04366840984a541012001e49c58c5924d03018914400811082551275a4a98e02f0080009409000ab0205264c2495609640a4c5728a5b611da285528a404f499000a0649a89a493981645a82840828000100080400a1107c192924936820100100400009000038000a36008a24940555406d30404020169268a05425b2c0044000364060024862060d20c3a20001a2b011915c6f00101ba492440216aac008630047240a98112430130102810d80049a720e4b503800b0384021100312413900ac00c081005b00a0c36d4202830437adb7e6000092001517038058a00a5a42922c2300b7026d2148a80405802cb24aa81b0000d92418645b4360302c928c2cb68125b6db2c0c821a6cd4544924ea0652494949645629101b65530a8805b6249aacb57075462b412a1e340145b6d50a49252c4ed0d55758a56eb7438ad684703ad26a801ed166acbac29db6d7a749a5f9f6c0e0b684ce311c281a18000b68063a600688014052053a0070022c08c0b68856a0da3db65a21af3762e240914932aa6990922dd8832d249a09010c889852db0cba12d2294591b2a0a4c2700904bf7402000186084920512a0511010d01da837436db27806049601205b22089754ae329b523864271a9b90328928881008001010500402032192180992488a40004051820000562930c560870340076a15a70a4db540002485b60040ca6d8773b6c551d6d8b0826011821962515c6c4a1b0136c3a92a1624123660c020009096db20c000d1088e25804b6271489001a7452cad5b96922916d95517a62adb4b617e0609489b16c24904b242dd800836e65a95a6cb960b244e6914924000128a00095547da955822aa8623c4041162888400205e940c37edb740dfbe291aaa390a520000c1043b0d55b13c22fa46d4e395a860186d90402000120f20926339390c9050c02446188291402b30204188400428080618538e631801c03084821689081895980c8032013169b969489401a8d5b4381a65509bb6d000124e1809930400d0033c704801022c3b6618083650db881c524c607036e312856c41b6a36948811408c005e4c018001349a4bab41209554101405a28494834248009240ab6dae504149405609a512918c3b2859241d048c492481096190c810588ce90d804d32942192400080036c8252440418500066801780aab6dbad51ca210650c80020ce741b6ca75b70b41704524903c9bd314da49349056d0128a4a2102310438d75982db64b20845d68fbdc81b0322856e185b760109761ba9772395c3db5856de34c20da76daa88cc856c1275bb55ae0b6aa0c57000056d1b2cdbf82fd84d8676d0e0242568490505aa8891b6856db6db6d
      else
        if index < 49 then
          if index < 45 then
            if index < 43 then
              0x5ac482101c4a23944e0152e1ad0f431f0469861c7d2501b05276a5066154ae4abc925850905430c90008c06208e91609846861086044d424694412c8e486ea81621200d0a4d25a240e376a5b8930cad096a534152ca244d93029482aac54465cd24001c2dc5c3001600e512d1546e5058b054e055296bd5b968c0ce16922ec034080a05d68e20a284e9524943993d5da9d14449a980236b40b206281a50001b12e2301d0274c50d01edcd50ba1b000222b2440088130a94840880601c69410e0003040050c02547ba49a08209824020020a01344618142a4993002a804740100050050a6c888a8000a100402a949289000000401d4040c98015080250391db4c00480db91b5127238db3249930b0d240c142c06049281600a20c01e48806906032400db4c08140c0008000040c1649539236d194ac9a906028406400000000907800208500d0c07cc84a186cb6c020108b1050046131060a02b234b18068960214a4008d89218008540c8d2680b08ae88a922924d770a36490eaa000855229d1b8058287414238150c4b0191b4b4a51349569255291c58c52455a4bb0a491aa494121d69a5258eb51c5227af4e35ea24938d50d24e6452a4a60c7158820164944d2549130280c06cba4909ce90a4b9638552402986db85b6da8281a8c7248048b4dd06e36c906a2f20810154a94b6e26b44b2c0829a0285b6f10f0cd16242326455125540000002dad4b52d2691b99ec84171daab81b605925b6401da1c9b6da7419b0008cb0c102389b85b48c8dd6056ed0d82de140a3824b65ad952d96e0c836c00cb19105151d1db2cb00165d2d1ad0c0c03c860c0b696ffb600988ac91080204c2a5210220180710a003a56400001430097dd28268208304900120009b400230c0a1536441a8102063400454000508020154a494400080100750102932600550474002000a00a150c80e098015088050391db4c004b24cbda4a9372dc9224dc0e022c8ddb5892406dc8da89391c6d9924c98586922c1daf494a3802000110012494496d830201ca14406fa16a881a927002d8008018a0404cad80004924824900c82752b7a104c920200002404060269222261322680b0c85180e1c6844043680811030230168000048adb6db6d6ecaeda18220142c000a200018c00820b4420400b740a0a82984a834591012d810a21a840552d7a4a146168e2405124246a70209a4106d2a813861e061d86043f081876183880040502a000004129ba1800451029200501434891b4244985028814924950000501a2489108a1b2306c36268004180d86eb607123812116c4041390436905b6db6db6832407000059208311400008524000084068a0431bb2d846148128260bad628002d858e4446006d74b6e5ed2549b96e49120655450db7004a8a0aeda1b80b80591bb6b12476d3000
            else
              if index < 44 then
                0x29648c964642050432400d862892181870360bc400000400074021c6e05748a26106e021042a186da3248149102081440e8d03124db34989496a2110991c54969a69c00124a8a4e201255556cb3015260015249b0166d24926ea54aa18380011453662b2319c4d489b9a632074040008212004eb41164b004429261b11a9202004008008000d41028d936832cb1859485281240a2003020a00269b6ce020936cb6d48201d19b485a30a31b440d0c02002146db1800a04800800400340102310282b2a4a0490206a882d148e458880002943241f0e3893a4300b828d4d4883628000000005009483001140d46ebd120933545a0b20040010d080dadc6e80a0493b520924a8626d04ba945242d49b4cc4044024482428a8641c0040488c21684a5a09d68190636488000b0089510091552c65c115b0b1a6640a000000801b896000240030a2002054db8da070069c9249032206cc0c90030db8e454a2a911a51244080480241d080030088000900414905370b5101138ac6aa14987504c849908b8a7498e20280caae9282d681021417d577676a74fa4dd486830804800d0009401c1520281651a48144924da0000001b1450c4986d4a13800201012881b60b523124002708689b52148a0888048406900516d036d700280160030006060ca0006da1b95830081a29a4d34c54829262a469c924b2d9ac40028a03249296929114800c41ccd34305958000c8a412451c5248282dad2da6306301831b8a4ce47599618edae27b880462eee189cfdf66a5b160800b498c996db8dc4040dda03280c3028144d09524a551252b404200a0508042ebb50804a9648f0b0dc96a50625a1c6e6a489988826b0a22c83923185b705048c8565a5065ac9024500c8c00b8514a24c2c416162544431221898ac568388068080811cae38c91840723b1db04a18028130020a18cc2d808600b69279656520040193b902080010b450a449a710b43249500402a38d36837c2024db6c0c8a20ba6062597640418121420a8a146d048508db76b085468d1153043182608206d6592903a23a74431320158922c26969d220c0a24c2e26839026021111810d308dc01226d96a36d70190208e48041328391014905dac449094600542012c4209020108ac105a28a0002d910992d6c1039010056228926924848840c112402384c1a4d8623a1b719249849b4a2492080d121100369271b028c2455090ae2441b0c020d3b104dc26c380b6a9110015903494019c4916028369255248062832251001b38b5b20144936ca02a58d9494540acaa4b4d2b688424924924124c0512a841860380462d16868201a0100d300501b01226c29205a8814410800c01056304307846420d030008948840a41ec896c80300296245849b6ea692c82c9a6a0964924b2ed3011800600904b783998240e180
              else
                0xb40012921720520d2058554032448380c2064a4038f009383500aa0944204c014016b50c08100c1201030818018819020004005008c2842086dae20cb7820208012a8dc0c24c40915060105002140a014080016000a3003c18850620019049e744d8100a0050400132c3260000496720041005925000182160025a4081011c010220519709809458a0a94e46dc2ac4ac693aad50c10db8de1271b6934a48d80cc204104280168a02a05b44080286529726de01b7c7246f1e5036fc03ca230248105a0150880136218d04880040a143b41a0129c89c6dc6f8cc71c7220e474055b2052e1145249248046622040db0218046260c091b69c4944180248924900008a418001400489420a0480006dc0b46080739402000540106415a2881f65c2c9092a4494160ca8a0489120a080a4831b068424610a8a01d620b5b08902271a11929282ba4c0884a52891252486065433245020c0e5400c401c4000193c8810a5b70000020900aa0070401b042a0d0801d2a522ad84d300000454016380240000c1313808110002089480056451c6e49061700584a496128809001a83aaa8b28d56acb8520884400516a48415146404b31a5a4b003a605908a32ba5256ed10c114aa920c9b05364d272849104100744b4409700186022e36000005851024289a49419253529490f8e3aad249250118405a1a6912831a49355576c4c0005a4024080a014a008924a92941a91432c8032b4022ab44b789b1395a90910c20c90035a801000baa04b09ba53350c90149264583b7231bc052008000038186c0c0042725b208009180c40058064381e304a480839092010d200021c1c020680249c02001b6c2e0804028140301200001891c500049c0b114420812495aaa92492202a30a022042da230e4904a44d34010000442930e492130449a900580000925802b4906c069c8f1004284954080c8b9044200018a6d12280010400140804e048200c91402488248609400c6034101006186920008c281928d00128844a000b8a000000000020c19224854d55c94372109d5128da76d16c80b4b6d9a405094685aa370b230304006068b3243514b4a2494513692912512b1469aa92b5418000b4a0221001381c0d96d46080dec46f5220dc0d808061620c9212206c4160120a582dc801a21c3100512428506800401c81188420938c4450c5492241d0980db2492db7602092db00169001328303223224900018032c0100850002d26d0c030165842405012502060894a0eb762749801d89a20a28aa2892aabcb65050051b01581083a38d9b64b24b2c92421196038dc1b0d92400301b2a0a0031084e0d2200a4a512124dc48e46da212b49c4210f51449249d4925400ec85860c4deb6450aea83a829161642246db6db8a92550935040d86028945118712c0b01c36e241a08244d5139
          else
            if index < 47 then
              if index < 46 then
                0x3c30646c29033d830f790b0d7ceb10342845a1830eb144b06d660e80e8723c319a4926db616d27042da08db6153f3bce70ff66f6fa76eb649f093b54096d504a4586016142d52ad259589256eb0b832db7c05a0a292f242ad00db10818b722b084000100e064003300806865b77245adb6e6175cf67dc82424912102d16d6db91d78502e02d183faf77ecdc003797be80614092059f978a5d8f451eb6db6c18cc3806bdb1e41857e991fe1ddee1decde7ca26ea41512801c6e4723d84803a85d800c30a5a884a80414069654894b1241c49cf9e15192924610000c0f015c000022a0032252409475b53669492c919d9c91062aa5834db63905cc432dd2cb2c92d0a1930f2da83055085b696acc15671606c70083c690b3d832f79030cfceb2cc42941a49e4eb14074074391e12c1b59b19a4926db656d0712ada08db657ce5bce70ff66f6169282464815a00a9a10336e456300001201c00120018804034135b7801356a8165aa5f78ebed807d29161805950b54ab496562495bac2e0cb6df256b6db82ddb3d9f72290920c810b45b5c8db75e552b91b464febddfb37012de5efa41850a480e7e5ea8763d34fadb6db11334e03af6d790e55f901feb777b9492493cb648b622fd5b401000499bb81db4b9788edbb6a33d61b41f60720943d6181049b74d95d76e95d9309c0d05e482411051c000ff1f80ad7e1201e6e58dbadd1018fc1d984082900d97692080eddc86da5cbd4b6eacd9dc041a3b6edabd62c6d47d89c8a54f5a204126dd492490b2baedd1db265385a22492af222a3a009afff24dafc2413cdcb1b75baa011f9d330910522197cd24505e49249b7d1bfd21703830a476d25d24b6e974feda934c1ad96c99259313191526986db1329b6d0492c983987cbfd3f9b6c2aaadaed7f6cf6cdb6bffcd3bbbbcd36da7fa21be888fde002e9724ae96df7cf24d24dbc9216219cdb5db578a3aab8824cf37e6c90d7fbb104796466bc92c877731cd242c59f242c42224c8910c8f0001523a491851124491025548811125de4881291016300720100e744d80041c480219461b0a481d0d009240b18000f9ba00c02480d50029801002700004028102b01a5060002483aa00000c07180f80094071c00910008004810c0c18004602222a4200b4e489a8e249cf5e9c6008025204ac51900105200105b03020000001259204704e36e0e36c4b62a66586f41db6e46290c1b6d27260209b61d0d01552197ba5bb1adb4a14d45389c680a46dd4a86472580bc920846dbe021a1b2086925118d242390404592e60248040120e451250514292db68525a6a06bb599165a39249221581600622288804992550693924889a8c4b1d538e2d36c20a0082c82d044c02a95cda10004000d1068c5a04800a1f1d03292552191220210444a6a25524b24b641c8128c3
              else
                0x3713c0c0209966e4800012251d6b3951b9f0841d840278cc0a9aa1488a4050952512560b241148b0c6e10911a4a3500a25485bb0906c9416b840165360010d014edb47b6b810148008c09c25a340715b04b44128b68320028022d2a1415289268c4db6a24ab8dd6f371b69b72d6ea4dbd33249531136db6db8b64d36dc7441004050a800203018001800419802020001a0d4722b1a2884180820500d069940000b6800502dc782502200928968106d0099648326b8eb423db30001480509302ac01aa156d04bb6c91bb688014390d66364025d0cc80002d2e40aa9c60c9c68c803c2646cb6d86180ebbee2508f1b72a21b26100920820c71505a5026d4ac00230812481900616829d66d6aa0dc0dc56d56ed0640060314e1217c48834c9355b68c9eda286156d00202bc320180dbba81449554da9265b36f07a2b5a58ad0a5a3df807a04c2b8cfbab0030093810a086352241c63c844840422d836843928b00dd5200184360c634a42d0d3053b4900d04e208390080162d89808a31203400881c84590398e79c9a4e2248e8b5c146c40221aa00165351b0008600400aa1488a4050952512560b24c31b840946928d40281148a5485a241b6c944edb4fb6b89d1c0181b94060e4104ca05321264000049201114454c428205618781b522360300061401480509302ac00aa25a041b40265920c97637508f6cc1500802a00540010180c000c0020cc01010000d06a39158d14420c20802806834ca00005b4002816e3c12811014075014800a16eb30a70968d01c56c128825a2da448280008b4a85054a249a3136da892ae375bcdc6da6dcb5ba936f4cc9254226db6db6d6c9a71b71d5040081c34b82364025d0c562001032914480106925318a19024d08074db6d92376d72084e28e409e48554eb32365b6cb0c075df75284f81832244b617169126c8826e5724900023080190051a804984024820831c553a0e0517021410c0906a46e79243928b00dd5207800860c6345b06d01a40358616029a90c06c0018a24200426d0d209808269b60104a4b36e8164928c68d6082d00014018820625220d8b4f6b168f09426cc1008248d93000d808130280011003c00460cdad541b0e38adaadda0c800c2669ca42fa900080ac6c80601322b6a0d324d56da327b689b76814692a55b5245b66d87b456b4b158c4b478021130ffd719f7564622a8c4b40002227213644c699e726901f1247552c2ce80c1ceab75b35b36970cbce3ad213828600a595b6d85cdbbf80502da00e10a85b405d5b2021edbfd27d6c892791096def66f3e5037450019129204a3ada9b34a49648cece490ca831552c1a6db1c82e62e96c96496c0a198796d192924610000c0f015c00002041512801c6e4723d848586512a5a95009080d2ca9009624838939f3caa4016d0c116962cc05630
            else
              if index < 48 then
                0x6db6c3443b54d4c4b16284761003a1b921806b60005bb6002140036a0721a16362c67934287600ef781ddc60dc2c06498e2a48936d32a28912d2686925489b712482d0487d0039162302dac40288c0746dab036c24c3a4b61b9610548040e00146f26126040c360c98411210d0e084e2a28926041242801488a40481256a4920022a802818402011984924aa8c164b58c39b70a45121489708c024900d09238a5324122c6691896492492d11a744e445351226a4863a122100a1d0230a05c059210b4a00080200009484c930d241c54ab8db645543602b44b36c1b208014324800d2204c45c714325b6dbcc3fdb4381e8a8a448922662091242a138da90949249248249302d285ba01701b7ef936a24524bc24980006ca4db54b8dbd86c931091a0007009aa0028811c00490c22984322d92d0658360460484080840421101571b72401bb8a44564980114084802816db4894e188c090360611f00bda3e2880392c004a5032090480212c264b0c00a4086402341224ce5958d32910083552022a0020bacb31b00b75a004a0c005028124056745140d608c5a6d10180a02a40d5680408201231256dc1706360508220036c0620023098024120a8516818a01a8820c74014414e72639c5065904c182336498286ad5ba0ec83cb85c610f5b6d9140124029060866175a619c0d98e063f8e731032439140a5291800086da2c89b4e9466c06bc3602581b241b89e060104cb372080009128eb59c86bcf8420ec2013c66050526da65451225a4d0d24a9136e24905a090fa007188058b11802301d1b6ac16d6d84987496c372c20a90081c1011648762a48028de4c24c08186c1930822420e2a3438215124c09208500290a4809024ad492400455005030804023309249551818c3b2c9770a456242912e118049201a12471482491633532312c924925a234e89c88a6a244d490c9c260200e8a046140b80b2421694000204000129099261a48b829571b6c8aaa6c0568966d936410029219001a440988b8e2324b6db7987fb6a71448a49784930000d949b6a971b7b0d9260c234000e013428051023800921841948645b25065b00236c090810108084008aae36e4803756288ac930022810900502db69129c31046206c0c23e017b472b100725801e8a8a448922662091242a138da90949249248249302d285ba01701beef9364a5032090480212c264b0c00a400d048933965634c864025220106aa40454020bacb31b00b75a004a0c005028124056745140d608c5a6d10181101540daa8040820123123adc1760c60508220036c06200230808c4120a850d4b40c500820c98e0e8028829cfc501823364982996413015b6d9140124029060866175a619c0d98fc0c78e73060643b56add07641e5c2e848722814a52300010db4591369d28cd80d786c04b03648
              else
                0x40430536d3b25512894560915b1492552cb2036d90c61638ddaa92ea9c2921124a2aa4540064b1b91b8ac896cf168ea9e9b444b498d096932252a91b2ab4d96eca492b58d176dbfcc5b6db6edb6bb7d49132496b97d2e964faff6ebfdfde64b3118659b627228c12589409600449000200217b6d3b61515440a0241b0400986008686004220401208001103922b149549654ac4f3c924f39240000000c800100a7096e4b53b50a9289e8954a18b115a4a23114112964c8894b1c49a4a510924900818108125a0c924525b22ad292582c92a8aa523411136994a24dcda4990c236498935350a9048a5d12096698ba9d9124e22a6eab14aa202e6916ae84960850a51a6d44d249cada6ab89268b4a24aa51b8c3c36e168a6e488982c0ac4144e45259255214926d85348a8e354462cb4cd32260bb5a894ae046ad269892371328d92554824a1d12490750a4b2c8b48a48966f20d8193652b1249b29a4402002800341936958a5b92911624d4ec4ca3a44ef83c4e291067950289034ba6523342a2d32d22240151682a69ba43a506e804bade22e38369682a69ba43a506e804bade22e38378009205129418c45328a3102a800a31885a0018610e18603603fe0124084c0c9068018028a00a08206018240c52525880a19400840c6502404208007410231028420000000009029178804011ba5492440803548adba2908c312821200004a0024c823ae26052a0c904af0da21805c112c824870e1c6bd44800a10e08e600000e44a49b00e201a1ca4a21303241a00600a28028208180609031494962028650021031940901082001d0408c40a10800000000240a45e2010046e9524910200d522b6e8a4230c4a08480001280093208eb89814a832412bc36886017044b20921c3871af5120028438239800003912926c038806872926a011bbb60c0aa2200000830c89240ed1b2703600036db74446d6db7248845b68c8c244372d6e4d823836de1ec27001448156e58053228a480e1ec27001448ab72ed65807baa935ca25402f0ba00a9280240c0a187248924db1b0ca8924a1060d42141b2100104135096d1806dc82c02489041bd91c84910003780c192701b5ff91004e5120da408005205a40003001589849b4ed4040018a2d20002806d0bddcdb24921126a596a34cc90489e02000480410851c4b2d66db0a00140a0377ddc2816892a596a34cc930913c040009008210a38965acdb61482a6149544ca82821988f004e1406edaa000840081686c512d604820c2c82d1001c080000d48681188e8010248144003a36c02829209229a60a48240a686180000901530148aa4b2c954880e08008258280860308021c00259b6da8e35b423a56dcb87bb6cd848aca9476815d800408c00c00580e008c4605ee34934926b2cdb60536f7042483ecc0ac15981582b3
        else
          if index < 53 then
            if index < 51 then
              if index < 50 then
                0x84a8499824a36b89134c21200612c4048a08a28000201a09001a2db69809b24a4116d96d16bb76000492aad412a95a95d75532b30012512d5259b0631208a3552af2090c80002400080410f945d6c90102c08020000284954512210497464306c2580070271b8c24988a7242114db88344a468204922120a00000830141300210c30924580008020000e90c9140810480124380812084400023d84004850020190100034db515a00020910890c00400300000441d23e12aa1480700192134e220190a94e90590040062183880800809a210003108000036084d1044a201000401216c460011b528b4268001861b123084000748c901802b81b60092481b8c0ae4024025004928804ac204b06a092a0559511cb23703653aacd0e1a600502102814002d104000a850ad4b0d88cdd0c80822a89280008827536ab4adcaec09d90188006a00235006006004f8e02404002055302820063240030d904001411620004010000a10c6e47c12020004e252292491413502c00441b11861036c0040000398de524fb7192500150040140644824152a40924c1552713246d80493245000482b0284226eb8d522426248ec944aa64525042108480c000a8140e000652494200050dedb6f8c8141bc202011236db6d808844a4094934d071865c1158d92938948228dd8d49829310024a86db40100814a6da88001a040048140102000243001a0029888311c920024e46e02fe6e48da48d6da42356c82a8140c0000a2800084c2480112610612481c0040593edc6ddb65958900b1da0001c9364549628900a8624a2d12503a20048009209181749244da70008011a0a494003000aada0134ab45600002a864a36d2d743144d8d3401b7649acb229051a492aad4aacdc71eab69808000141d495492ab36de6c18e4d245542d02535317936e24854a48b258256554450292c022ea2c5092c5172504a9852b229222a2a999b44a295017416924148d468408546128920180a5115124a2851d95492482830840a8dd648db6db96da9122420d140753aa80b5a104920920abb2cb6d52c52caaca935b2128a0256a001da138ec6bc37e74040dc7180009c36020001291b51930b61b08fb7c060005120540109b830621720504132400da6810000e10a090804482215224918958a264b0b663b2b79a2b565b2492452441a63103090604800140c030422196a4920900024db6096c04d400124c6ea012b6b520730204006194a90693a914925224db69a51368391c69432168b96528c4838904891134926119a4370403000900325802046130d81c700020010080010001836cb16db82c05040018920a06a24009d10c21910aa00a236f2508944940480c609085046f0000c01030120192020000088369b0116c0000880b05605220c00e0040a4c9400aa92a6482e95c91b6926c40
              else
                0x6a50510936c124949252eb0b2686d24826db6dba1609581571f078401377048322cc5a99b21c6e28215ccb36828b75b46cd6ad50fcb7cb6dfbe464183cb24904b6671818a4daa735a355b1ac39869e7a66a58528000001427019002500036101804400c0180915500c9120e030819290a015412838f009383108130050058c0b52040300610300480462064080010014002100c30000a9c6de2842086dae20cb782020846f02551b8004184988122a0c020a00428140201856e56de44b80001064808454000b000518206058188006c824f3a26e0143100a000a02000996193000024b390001200b24a000c18160000b481020238008440a32e1301288108c00141408c9240b78008db5241009240c49148944adaa4903248c5054a7236cc2ac4ac693aad50c10db8de1271b6934a48db6032247248d312289c56d8ad56485c1840143294b936f00dbe392378e001b7e01e51181240a3402a1102b61c6c0285b6f0715510082400375028516d06800000029c89c6dc6f8c08e38e441c8e80ab640a5c248a2924924094602cc4400d881b6040e40231306048200e0825b5a0a499a724492480000114830002800912849250240002184192006b50020014023820140c92410660236e064180496cab500321c0f182524041c8490086900010e0e010340124e01000db61704020140a00d90b7a0080820800022e03c3820000b409238e4c34906d0f0223010ba492410002c36d0045b200020440008008000048e4973633c849060c91242a6aae4a1b9084ea8946d3b68b6405a5b6cd20284a342d51b8591818200303459921a8a5a5124a289b4948928958a34d5495aa0c0005a501108009c0e06cb6a30406f6237a9106e06c04030b1064909103620b009052c16e400d10e1880289214283400200e408c421049c6222862a49120e84c06d92496dbb010496d800b480099418191191248000c019600804280016936860180b2c2120280928103044a5075bb13a4c00ec4d10514551449555e5b2828028d80ac0841d1c6cdb2592596492108cb01c6e0d820004004704020c924000c04a92500180a3e84909b7930084071218dbd0054c000000322894410e4193012510a08636c801100008c89517124b05a72491540a92e47cde8020245b8d292491420e02002410804e005302a51620612a9d253169a1736db4a350084c10316b56a08208b4da6dc62db5a90100000060320dca46244a2a4310572951b6ad96ca00128141028044920304920964ae1060c65904180a34a286dc09b6dd8c8401211068906002200104489000000180682049232d9100900b6500042818e1a4208c38051246133430ec908764340a06b687431ad082172452b1862811801b0c511b01b6d90892091b20411149a0824d84805000a8420011a2941b63219d6db49689609269036
            else
              if index < 52 then
                0x50448003c10de0000681b6c30c2800d9018050229242a12e74028220c8102000441c84360c110000000314061b00001b602a009000612820828206d049200268348502312490929471b815006042180ea061b01b02405248b91c6a3a8045448a39204a225509c2430600480850180c824004890230423040c10240850200118fcb1048000201000020500504480022230100001c040a1fb11c8a0020a124c54184846a30146036e01cfdc0dc1220ce568009308268749e269b8db75b0dd8288eb90a5210a8a94600408103da69c5144c22034aa89025b202418149c518a1161123b027224995082d340361b0208ac6c24856032628863c009180e50041448d269622d6aa734c15841b0004c39130d04e801241b6e3604109446923a5aa924d277371252daa6a50252494aa2c954b4d10494c212320901154948617686d34050b4a485f40144200008e2724558000a8c40ca04552906ab4d69b69589a93492ab28908ab6dbb6d71aaf20c0140405ac01bc7d2000c2c8a1040490c5950c40db008018c44200d804218db50252481c020044920124a0b49390881081c12124201080991490302934111830960084314246a894155405168160a006e0a08052a0a22d289048001b4089080acae5981006130100c0c80ed0042902304483802502aa000260480e4a3b34ed4c3001061382fe351c8aa52082c8a952292a5452b4b2294248204d8a05160d68a6498658202a8541ac0101baa4120aa8b75028d4361b085b6874914401042918b6db6030c4b08c92480000480a840860106d00018c019029001a292db6d81a9d41b520008162db95be980880ca64434011865214a8220b920b248419009248d59260f55a458400059409a807000e820462050810354d14b4a16220001286052a0c904fae0944e90c02e086480921c3871af512020b08a1b9800000050112926c004140106cc00001b6420a0000275509514da49aad480c002845001000004440020a60106b723a0007001490040021d530cdc9008d83436e301042406800022a83080d0068f395e994601001c05a28616100000c124024854801b401001b8dca1b6db2105000244c140001b6043000001236d812c91c400260020688c1100091601a21a89c40002498c29c50e8811202462d82849409291a78004cd3603d03364ded24d0a924d99002050128a200835254482060412420041242248a521304a5c0633702c532d90ab24d6d1062094a80a28255489a492590a444f6028cf662968c16ea36db6afe0c0d8063103360046154502125544084821246954a299c860065005490006595464a2540a352381396d00412134ca9a82292c912618a00d36d20124000060bb0035c28db6c9b62e420141b874006db0db60391b75baeb6c14228007731b59687b6c38eb0002ca00181943c9d56acb2495
              else
                0x142550000000106c017814360000001f1900610802f02d50d80000007c64808433043c2dd22482444aaa848c0904000042d4152440006e24db69846209248202a8101704ed80090322060020480090c32908900440800120c24c4903880081854a20173a26c00040146b8a546016848c1c15e4928a808d211204102caa906824fae291d211200894d28f021b03808b1259004aac250130e02e09200141000a104700483200a000000c05c24a343f0dec030481861b60150a0351b52880c8d80000080e014ca404000b680000203800309d694040026412480000080002c02040264c0190022012c901808940a052042a04491ae027ea4db78180001241dad62000000361b134800e70000414071c1044e22c12544e24da61a84d400c064218533230400808030080a268a8c4444926d494412a5a71491351389b692735e9c75d21a6a25204ac0a300320091c91b8491230a421360606392c0234a0496481505977894a014892103140a9409002181cd66301007a30026f082439b6db6914944a21640da4a3564181800044a088370310802102000068209694010080c005049200328c08c0c0524804024006e482061925b103490003737048165a086c00c814000494a0292c06e0829105a7000000000120000083064892153557250dc8427544a369db45b202d2db669014251a16a8dc2c8c0c100181a2cc90d452d28925144da4a44944ac51a6aa4ad5060002d280884004e070365b5182037b11bd488370360201858832484881b10580482960b720068870c4014490a141a0010072046210824e31114315248907426036c924b6dd80824b6c005a4004ca0c0c88c8924000600cb0040214000b49b4300c059610901404940818225283add89d260076268828a2a8a24aaaf2d94140146c0560420e8e366d92c92cb2490846580e3706c08c00a6c6d36013854b6a54002c00360c138024042a6c1030010240048690494920002d848248040a5a54ae0dc92892c28650c000422068e100fca2301541c70301d62f1d15b8001cdb6e4905005b6db688110e26d81450259364149694ab6d906a76b69b7939849200a9086369b009c315b524a594b01404881a12493e5a5506e892f2b684a4271b71349d6af1d55a88408c54dbf0b9144e2140a2c72492c12db6db6d0a4aa99646db20d4ea55a8648b2db49308e492490306c500025289134a3a85019352e98208a02b49006aaa1a8a8b85126fe2da814618e03514daa920302e61c4e461b144020000884b2012096b25148252a4920c5b6038d80d210010166d02428a8da48a4ab4d251485104a512092b82892db8dc9b6d291a8e54ad35474101152408a69452a5f5ca9188b00012030832b08b16dca609028219244147b5550434b5a12bdcd470106dc03c606248a0008441d6e07220c24104db682420c8
          else
            if index < 55 then
              if index < 54 then
                0xc30408003036db0004a88212115178849820a8c04a8004ad4adc4d88c30844708055ca28194a481a88324ce492a6bb91241c70120180829448000552478a0f0814c8186281323050e8023a1402248a120662ba29211892821200012806b8257a6d1684360906a4aac70000000e92008e00111845544f8413042a14180182814818f04938345508c052a10040602110e00001802441262280239a0c37238c070924901826dad918508410db580f0492602802551b8184988264559968105200140a014080016000a8c0782306208290c42480812641279d1360402801410004cb0c9800012596402201832801818c100c014214400b0320116004c208220b220400298a51529c8db81a4e92958958d2755aa1821b71bc80aa000424e36d269491b01984082085002d0280aa005b44080286529726de080181b7c7246f1c000dbf044010dc6003ca230228b7cc38082805422056c2c42a2131a49509c89c6db95b11a9444238e39220e474055b0082a32052e1148a49259240233110c40a01036c081c0231306048db4d24a20dc7249124524a28931685149060005001220a1249241200021206f301372dc0041a596a34d972c1139a01000000428d8a850882402a0850b3204a492418a10830443b60401e4908425804000b4a8a5a89240402810628420c1030f58d00484282090c2a63490065b1d297211a8204038421410cb04b48c082210474b034c309385c6d25180090000a050b0de0c005a924188020001d0a0008000658228311440100cc860b01232008e5a4d04a4926000330382864b8e4a900d24498a4a948a34e2b236a454a924db5a50525a6da92391a9244aa4a4649800035d8c4aa63279e495b6d30a5624955008d451b9224080991034e0075383025e5b4cb80d044424000346c0d18081949b1420c114000000040369d811a824aa8b28d56dc2100a592036e4924484b111a6927a3c653a641926d1164aa920d8861064801ad40080055b5450011542185d2e53f66dc781200319058a880817800400544db0a026e018621857f0ca040a84b2dc055421217a44801c0db43b64831ca6a0908922a6502604487824902e042f00169004381e304a480839092010d200021c1c020680249c02001b6c2e0804028140208011058383124921c0f91844380026011b104943902ad58aa2091803000060100034e24d57300012020206902138280b4261c509f06946c008249502a8300836d8c0297be03106d803c29a4bf7ff0c00c008081509412f2018046d85c6c62241d1828c0001f2091986ca0870002220890144b1c0d849088090518c310000186080000008022104c336db6db322c24a0dac92208c1030401004301922401102c20c154070c08c06c412114481d685200805c0d01b0044800020290c030c160000028000a40489924281210
              else
                0x3000028a000213092004498418492070010164fb71d6ed96562402c768000724d915258a2402a18928b44940ec01b7649acb2080120024824605d2491369c002004682925000c002ab6804d2ad1580000aa1928db4b5d0c513634ca4146924aab52ab371c7aada6020000507525524aacdb79b06393491550b4094d4c5e4db892152922c960959551140a4b008ba8b1424b145c9412a614ac8a488a8aa666d128a5405d05a49052351a10215184a2480602944544928a14765524920a0c2102a3759236db6e5b6a44890834501d4eaa02d68412482482aecb2db54b14b2ab2a4d6c84a28095a8007684e3b1af0df9d010371c6000270d8080004a08da8c985b0d847dbe0300028902a0086e058310b902820992006d3408000708504840224110a91248c4ac5132585b31d95bcd15ab2d9249229220d318818483024000a060182110cb524904800126db04b6026a00092636a8095b5a903981020030ca548349d48a4929126db4d289b41c8e34a190b45cb2946241c48244889a49308cd21b8201800480192c010230986c0e380010008040008000c1b658b6dc160282000c490503512044a552365569b2dd949256b1a2edb7f98b6db6ddb6d76fa9226492d72fa5d2c9f5fedd7fbfbcc4e88610c885500511b792844a24a02406304842823780006008180900c90100000441b4d808b60000440582b02910600700205264a0055495324174ae48db4936202021829b69c9558944a2b048ad8a492a965901b6c8630b1c6ed549754e1490892515522a003258dc8dc5644b678b4754f4da225a4c684b4992cc461966d89c8a304962502580112400080085edb4ed8545510280906c1002618021a1801088100482000440e48ac525525952b13cf2493ce490000000320004029c25b92d4ed42a4a27a2552862c4569288c45044a59322252c7126929442492402060420496832491496c8ab4a4960b24aa2a948d0444da6528937369264308d92624d4d42a412297448259a62ea76449388a9baac52a880b9a45aba125821429469b51349272b69aae249a2d2892a946e30f0db85a29b922260b02b1051391496495485249b614d22a38d5118b2d334c8982ed6a252b811ab49a6248dc4ca364955209287449241d4292cb22d2292259bc836064d94ac4926ca69100800a000d064da56296e4a44589353b1328e913be0f138a4419e540a240d2e9948cd0a8b4cb48890050c110384124048003046c30115428582051082909e10306100001820000003100ae045061a5329b6e137e40005bcf205249180a241435200075d4a8300c2b8de0580b00122c002a0028682b2935e19126551a48349250840000418d500020c050a44201d52cc289050129240010296f009128984a30491c926059015b688a51b26a754754021b6f082491b662524894b263080b4
            else
              if index < 56 then
                0x20020000123925cd8cf212418324490a9aab9286e4213aa251b4eda2d901696db3480a128d0b546e1646060800c0d166486a296944928a26d25224a25628d355256a830001694044200270381b2da8c101bd88dea441b81b0100c2c419242440d882c02414b05b900344386200a24850a0d000803902310841271888a18a924483a1301b64925b6ec04125b6002d2002650606446449200030065802010a0005a4da180602cb08480a024a040c112941d6ec4e93003b1344145154512555796ca0a00a3602b02107471b36c96496592484232c071b836080010011c100832490003012a494006028fa12426de4c02101c48636f401530000000c8a2510439064c0494428218db200440002322545c492c169c9245502a4b91f37a0080916e34a492450838080090420138014c0a94588184aa7494c5a685cdb6d28d40213040c5ad5a820822d369b718b6d6a40400000180c83729189128a90c415ca546dab65b28004a05040a0112480c12482592b841831964106028d28a1b7026db763210048441a2418008800411224000000601a081248cb64402402d940010a06386908230e01449184cd0c3b2421d90d0281ada1d0c6b42085c914ac618a046006c31446c06db642248246c8104452682093612014002a10800468a506d8c8675b6d25a258249a40da12a12660928dae244d308480184b101228228a00008068240068b6da6026c929045b65b45aedd800124aab504aa56a575d54cacc004944b54966c18c48228d54abc8243200009000201043e5175b24040b020080000a1255144884125d190c1b096001c09c6e30926229c9084536e20d1291a08124884828000020c0504c008430c2491600020080003a4324502041200490e0204821100008f6100121400806404000d36d456800082442243001000c0000110748f84aa85201c006484d38880642a53a4164010018860e202002026884000c4200000d821344112880400100485b1180046d4a2d09a0006186c48c210001d23240600ae06d80249206e302b900900940124b0012b0812c1a824a815654472c8dc0d94eab34386980140840a05000b4410002a142b52c3623374320208aa24a0002209d4daad2b72bb02764062001a8008d4018018013e38090100081480029814100319200186c850458800100400028431b91f0480800138948a49245050191209054a9026a0580088040036230c206d8000731bca49f6e324a002a0080249305549c4c91b60124c91400120ac0a1089bae35489098923b25100aa64525042108480c000a8140e000652494200050dedb6f8c8141bc202011236db6d808844a4094934d071865c1158d92938948228dd8d49829310024a86db40100814a6da88001a040048140102000243001a0029888311c9209391b80bf9b92369235b6908d5b20aa05
              else
                0x6011003006024554032448380c2064a42805504a0e3c024e0c4204c014016302d48100c01840c012011881902000400500084030c0002a71b78a10821b6b8832de0808211bc09546e001061262048a8300828010a050080615b95b7912e00004192021150002c00146081816062001b2093ce89b8050c402800280800265864c000092ce40004802c928003060580002d2040808e00211028cb84c04a2042300050502324902de00236d4904024903124522512b6a9240c923141529c8db30ab12b1a4eab5430436e37849c6da4d29236d80c891c9234c48a2715b62b5592170610050ca52e4dbc036f8e48de38006df8079446049028d00a8440ad871b00a16dbc1c55440209000dd40a145b41a0000000a72271b71be30238e3910723a02ad9029709228a49249025180b3110036206d81039008c4c1812080382096d68292669c912492000004520c000a00244a12494090000861064801ad4008005008e0805032490419808db819060125b2ad400c8703c6094901072124021a400043838040d004938040036d85c10080502803642de8020208200008b80f0e080002d0248e3930d241b43c088c042e924904000b0db40116c80008110
  else 0

noncomputable def referenceWord (index : Nat) : Nat :=
  if index < 75 then
    if index < 37 then
      if index < 18 then
        if index < 9 then
          if index < 4 then
            if index < 2 then
              if index < 1 then
                0xdb0204e0f7bfbda28015010404e0f7bfbda2851523010515220604e0f7bfbda2801501042687bc8ecc8014140104e0f7bfbda28015231604e0f7bfbda284150bd71202c4e1f294e0130a0b2687bc8ecc8014010305d3150692022687bc8ecc8014090d02c4e1f294e013050704e0f7bfbda2801501042687bc8ecc8014020104e0f7bfbda2801502052687bc8ecc8014030104e0f7bfbda28015060b02c4e1f294e013019a019b02c4e1f294e0131e1504e3bca1a9ff901501be0a02c4e1f294e0130e0904e3bca1a9ff901501ad062687bc8ecc8014060704e0f7bfbda28015030804e0f7bfbda2801502052687bc8ecc8014030404e0f7bfbda28015020404e0f7bfbda2801501032687bc8ecc801401062687bc8ecc8014020104e0f7bfbda2801502072687bc8ecc8014060104e0f7bfbda280150e0f02c4e1ecdd9115620402c4e1f294e013592d02c4e1ecdd9015010a02c4e1ecdd9015010d02c4e1ecdd9015011d04e0f7bfbda28015070a2687bc8ecc801425262687bc8ecc8014030404e0f7bfbda28015010504e0f7bfbda28015020502c4e1ecdd9215070104e0f7bfbda28015010704e3bca1acba92151c0102c4e1ef9892151b052687bc8ecc801406012687bc8ecc80140e0104e0f7bfbda280151a0102c4e1ef989215180b02c4e1ece2e11508841104e0f7bfbda28015020302c4e1ece2e11507f4042687bc8ecc80140195019604e0f7bfbda28015010504e0f7bfbda2801504062687bc8ecc8014060804e0f7bfbda28015020404e0f7bfbda28015020104e0f7bfbda28015020404e0f7bfbda2801502052687bc8ecc80140a0b04e0f7bfbda28015010404e0f7bfbda2801503052687bc8ecc8014030504e0f7bfbda28015010604e0f7bfbda28015030a04e0f7bfbda28015010404e0f7bfbda28015020a04e0f7bfbda28015040604e0f7bfbda280150d0e04e0f7bfbda28015040904e0f7bfbda28015010204e0f7bfbda28015010304e0f7bfbda28015010604e0f7bfbda28015040604e0f7bfbda28015010504e0f7bfbda28015020104e0f7bfbda28015020404e0f7bfbda28015053104e0f7bfbda2801501897904e0f7bfbda280153d472687bc8ecc801444012687bc8ecc801401be0104e0f7bfbda2801502de02df2687bc8ecc801420212687bc8ecc8014080c04e0f7bfbda2e91511016915100604e0f7bfbda28015070804e0f7bfbda28015020604e0f7bfbda28015010304e0f7bfbda28015040604e0f7bfbda28015010304e0f7bfbda28015010304e0f7bfbda280150a0b04e0f7bfbda28015030504e0f7bfbda28015020404e0f7bfbda28015010304e0f7bfbda28015020104e0f7bfbda28015020504e0f7bfbda28015010404e0f7bfbda28015020304e0f7bfbda28015010504e0f7bfbda280150a1653b2
              else
                0xd91516a20d04e0f7bfbda28015014904e0f7bfbda280152f3404e0f7bfbda28015010d04e3bca1acbff81515850102c4e1ef9df8151584031799a3f28012030402c4e1f294e0130405269ed5b1e6a6140fab011799a39aa6140faa032687bc8ecc8014010a2687bc8ecc801402052687bc8ecc8014010c2687bc8ecc8014020104e0f7bfbda28015020902c4e1f294e013080102c4e1f294e0130e121799a39b9f140bfd0c2687bc8ecc8014020104e0f7bfbda2801502142687bc8ecc801401050e14040904e0f7bfbda28015010204e0f7bfbda2801501042687bc8ecc8014010502c4e1f294f8130fda0118130fd90102c4e1f294e013060a05d01510b60104e0f7bfbda28015010a2687bc8ecc8014040104e0f7bfbda280150409781416b0021799a3f2801254011799a3f2801201de0102c4e1f294e0130ada4a27b0140bfd0606120a9c0118130c820a02c4e1ece2e31513872f04e3bca387c2e31516830702c6c6a68d9c130d0f02c6c6a68d9c130d251799a39b99140bc50102c4e1ece2e31516860718130bbf0a781415fc021384aa901209960101e4b3f8d4130bbc0201e4b3f8bc130df70201e4b3f8f2130cdd011799a39ca8140cdf160480140fbb02188c150fb82005d31515e07e0515024205d31514c42e05d31514991b001303880b00150b4805d31513bb1905d31513a80c05d31513a56d0bafe384c9eea392150cf70d28a914010502c0d215010602c0d215010e28a914040502c0d215010302c0d215022f05ee1505c11305d31511e15e001307dc04791407e20d02c4e1ece2e01504d10405d31510ff0202c4e1ece2e11511800202c4e1ece2e11510fd1605d21507b60a05d31510df0705d31510eb051915025805d31510990d00153e01a605d3150ecd3505d3150ea3031799a3f28012110e01e4b3f8d41302b70201e4b3f8bc130587021799a3f28012020101e4b3f8d61305930201e4b3f8bc1305a502181302c2022687bc8ecc801401052687bc8ecc8014080a04e0f7bfbda28015020502c4e1f294e013101102c4e1f294e01304062687bc8ecc8014020104e0f7bfbda2801502072687bc8ecc8014020404e0f7bfbda28015020104e0f7bfbda2801502042687bc8ecc8014020104e0f7bfbda28015030604e0f7bfbda28015090c02c4e1f294e01301907402c4e1ece2fb150cae1d02c4e1f294e013421502c4e1ece2f9150ab90702c4e1ece2fb150aba1b02c4e1ece2fb150ac70201e01402a30109cf1502a80902c4e1f294e013090a2687bc8ecc8014040202c4e1ecdea11502e10304e3bca1aa84fa15030102c4e1ece2fa15020104e0f7bfbda28015010604e0f7bfbda2801502051799a39aa714038e022687bc8ecc80140d0305d3150c8c0b269ed5b1e8a81402d6011799a39ca81402d50102c4e1ece9a81502
            else
              if index < 3 then
                0x15040850f0b89e8be6d61404010bafe5cb908cb2f41509010bafe5cb908cb2f4150501900012250700134b6c0011069e01fe04e0f7bfbfdd92150adb43001307e301bb1799a3c3c1142d84010214150b02c0dc1537b3010c151e57021425010c150bcf093e15170202151a0102151b0302151a090bafe386aea29efd153089030215111013150bac4f04e0fbaac6c4891310e00150f0a0f1e4a0f01410ed4e02c6c6a68db41324e3220213131506801528f5010715151c02141f860404131f8301038e142ebe0d001307e101b805d315040803141c0e10150f405013201703881429960f021419080c150ae50202141149269ed5c7fb91141d9d4a1799a3c3c11424f452501508029202150702ac01ddbe811503ba02960e15042001ddbe8415029f01eb22f9151423051504571799a3f2801206bb045014045e781420d20905d31520cc0405d31520ca23781420ac0105d01520af1b1384aaf914089e3902c6c6a68d9c1311bd78001503b91278141efb1a05e81312883378141ec402a72687bc8ecc801407994300150787141799a3f28012020101ddbe98130e0202c4e1f294e0130c0d50f0a0f1e4a0cc1434031799a3f2861208fc01061208fb01181313f60202c4e1f294e013020578141c880202c4e1f294e0131a1b05d41506e6022687bc8ecc8014040104e0f7bfbda28015050a17aca89c9012098b011384aa9012098a0101e4b3f8bc1316b90204e0f7bfbda28015010205d3151bf1072687bc8ecc80140f0405d01506e60d04e0f7bfbda2801502051815160202c4e1f294e01308012687bc8ecc80140a0502bb9815090804e0f7bfbda28015020404e0f7bfbda2801501052687bc8ecc801401092687bc8ecc8014020404e0f7bfbda2801501042687bc8ecc80142a2c04e0f7bfbda28015010304e0f7bfbda28015060704e0f7bfbda28015010702c4e1f294e01302a832269ed5b28dd1140bee01890013088607181304cd017914088a0b1799a39aa11408985b02c4e1f294e0132b0c05d31518df0a04e0f7bfbda7d41508cd16001312bf0102c4e1f294e0130405791412c30202c6c6a68db41304c80101e4b3f8d41304c7011799a39b99140fbf062687bc8ecc801406012687bc8ecc801407012687bc8ecc80140c0104e0f7bfbda280150f0106861504c41404e0f7bfbda2801501052687bc8ecc801401052687bc8ecc8014080a04e0f7bfbda28015020104e0f7bfbda28015020502c4e1f294e0133c2200156e1d2687bc8ecc8014020104e0f7bfbda28015020504e0f7bfbda28015070c04e0f7bfbda2801501032687bc8ecc8014191c04e0f7bfbda28015020604e0f7bfbda2801501032687bc8ecc8014070804e0f7bfbda28015010304e0f7bfbda2801501032687bc8ecc801411152687bc8ecc801411070bafe384c9ebec
              else
                0x504e0f7bfbda28015020504e0f7bfbda28015040f04e0f7bfbda284150182212687bc8ecc8114770702c4e1f294e01301890e2687bc8ecc801401820804e0f7bfbda282150b0404e0f7bfbda283150d1302c4e1f294e013517f2687bc8ecc8114030504e0f7bfbda28215010304e0f7bfbda2821501062687bc8ecc811404012687bc8ecc8114040104e0f7bfbda28215040504e0f7bfbda28215010802c4e1f294e01302f44d001301896602bbd215010202bbd2150101c02687bc8ecc80140c0305d015050a2687bc8ecc80140c0d2687bc8ecc8014010504e0f7bfbda28015010304e0f7bfbda28015010504e0f7bfbda28015020404e0f7bfbda28015030104e0f7bfbda2801503052687bc8ecc80140f1002c4e1ecdd901548a5392687bc8ecc8014130104e0f7bfbda2801531371b13071d1799a3f28012058e0402c4e1f294e013058f0e04e0f7bfbda2e615058b3c2687bc8ecc921404971902c4e1f294e41303d31c1799a3f2801202ee011815070504e0f7bfbda2b01503d606269f91dfaf90120ca5101799a3f2801202d501269f91dfaf901209da01269f91dfaf901208fb0104e3c1f2ca8f9d1309f50204e3c1f2ca8fa0130c95080bb4c6c2cfc9c7cc150a97040bb4c6c2cfc9c7d01508931604e3c1f2ca8fa01309e10104e3c1f2ca8fa01308e30102c4e1f294e41303bb015196bfda9ab0b0140a8c041799a3f280125f1d02c4e1f294e013018a0102c4e1f294e01302ac012687bc8ecc9214049d0a1799a3f2801202b30901e4b485901104a0071799a3f2801204a0121799a3f28012270102c4e1f294e0135b0302c4e1f294e313018204181565021815651a00153e0504e0f7bfbda2c015353404e0f7bfbda2da15220802130d051b150f4901e4b485901102ab2704e0fd90d7fabc1306bf0150f0b89e8be4a31406c3022687f8bbbd911207850104e0fd90d7fac01307b13901e4b485901102dd472687f8bbbd901205a60104e0fd90d7fadb1306a00650f0b89e8be5c01405b1040bafe5cb908cac981505b70405d315042704e0fd90d7fac61304fe0150f0b89e8be6d61406a81b5015031e001301c9130f15294d04e0fd90d7fadb1304bf0150f0a0f1e4a0f0141eff4602c4e1f294e213350504e0f7bfbda299150190052687bc8ecc861401902202c4e1f294e21310040015550e04e0f7bfbda29a15021e04e0f7bfbda29b154f0204e0f7bfbda29b154f1104e0f7bfbda29b15420b04e0f7bfbda29b15383f01e4b48590111bd3407b140b2301e691bca4131f944112150b0a001103c62b0480150703048015057602c6c883cbb4131aa30c02151c010c15274804e0fd90d7fadb1301856304e0fd90d7fac61308982750f0b89e8be6d61407080bafe5cb908cb2f41504010bafe5cb908cb2f41506010bafe5cb908cb2f4
          else
            if index < 6 then
              if index < 5 then
                0x50f0b89e8be3f91408cf010bafe5cb908ca8b81508d06518133a0201e4b48590110b011799a3f28012180906121a0e7b142c021799a3f280120a0e2687bc8ecc8014050704e0f7bfbda28015010504e0f7bfbda2801501052687bc8ecc80140b0602bb92150af80604e0f7bfbda28015070e01e4b485901101ae01a52687bc8ecc841401a60a01e4b4859011190d7c1407e70f04e0f7bfbda28015010602c4e1f294e0130c1004e0f7bfbda2801503071799a3f2801210132687bc8ecc8014030504e0f7bfbda28015010a2687bc8ecc8014020104e0f7bfbda28015030702c4e1f294e013200a371522090e15080e2687bc8ecc8014090a04e0f7bfbda28015010304e0f7bfbda2801501182687bc8ecc8014020104e0f7bfbda28015021704e0f7bfbda28015070b01e4b485901103da6e05d3150454001219a66c001318c62f04e0f7bfbfdd96152b8f5e2687bc8ecc84140dbb010c150dff1f01e4b48590117f018001e4b48590110e0d04e0fd90d7fadb13069d0202c4e1f294e013020a02c4e1f294e0130f1050f0b89e8be6c2140691031799a3f280120b0c2687bc8ecc801401042687bc8ecc8014040b2687bc8ecc8014010402c4e1f294e01304082687bc8ecc8014020104e0f7bfbda28015020602c4e1f294e0136b400bafe5cb908cb8f01505be2c2687bc8ecc801403042687bc8ecc8014030504e0f7bfbda28015010504e0f7bfbda28015030104e0f7bfbda28015030104e0f7bfbda28015030a2687bc8ecc801409012687bc8ecc80140b0104e0f7bfbda28015121a01e4b4859011018b1b0013482501e4b3fea41343fa01001301ec350013581602c4e1f294e013020105d315050404e0f7bfbda2801501042687bc8ecc801401052687bc8ecc801401082687bc8ecc8014020104e0f7bfbda28015020602c4e1f294e0133c2f1799a39d88143bdf0304140198010c1501990c04e0f7bfbda2801501042687bc8ecc801404012687bc8ecc80140a0104e0f7bfbda280150c0102bb8215090e04e0f7bfbda28015010204e0f7bfbda2801501071799a3f280124c150bafe386ae9fd5ee152f92382687bc8ecc8014010504e0f7bfbda2801501040bafe386ae9fd5ee1533ee022687bc8ecc80142b2d04e0f7bfbda28015010304e0f7bfbda28015020304e0f7bfbda28015030404e0f7bfbda2801501061799a3f28012420e01e691b6bc132cfd3502c4e1f294e0131b0117aca7c6911445ee0f001403960102c6c6a0ebd31539e50b02c4e1f294e013030504e0f7bfbda28015010402c4e1f294e0132b2250f0b89e8be6a6143aa3010bafe5cb908cb184153aa70d2687bc8ecc8014050104e0f7bfbda28015070c2687bc8ecc8014040117aca7c691143aaf0504e0f7bfbda2801501032687bc8ecc80140b0c04e0f7bfbda2801501
              else
                0x802802cc911549a80201e4b3f8d4134d836001ddbe831149bf011384aa901256de031384aca010019707068c15011a05d015073705d1150e1b06120f067b1419341799a3f2801202017b1406052687bc8ecc801401241799a3f280125d0905d315045505d015210202c4e1f294e0130a012687bc8ecc8014121604e0f7bfbda28015040604e0f7bfbda2801501071384aca01001b5011b131443071502190012742305d0150c0205d115041c01ddc3d0150f187b140d022687bc8ecc8014010f1799a3f28012747502c4e1f294e013030128a8141f0105d01531027814060104e0f7bfbda7d1151d0105d1151c0505d015290202c4e1f294e01310012687bc8ecc8014181c04e0f7bfbda28015030504e0f7bfbda28015040a1384aca01004980105d3150510269f91dfaf90122df00905d01507107b14084d001201ff01e05196bfda9ad9f0142b9b7d03fe14350102142c25781403091da8150b1601e4b48590117f500bafe386ae9fd3fc1550e6050bafe386ae9fd3fc1550df2f2687bc8ecc8014010304e0f7bfbda28015010502c4e1f294e01322232687bc8ecc801408092687bc8ecc8014070a04e0f7bfbda28015010304e0f7bfbda28015010504e0f7bfbda28015030404e0f7bfbda28015010304e0f7bfbda28015020104e0f7bfbda28015022004e0f7bfbda292156a080214050402c4e1f294e01363101799a3f28012030a2687bc8ecc801401091799a3f28012301704e0f7bfbda284153b5104e0f7bfbda28615310a04e0f7bfbda28715201604e0f7bfbda28715051b1799a3f2801202e36922f8150301bf1da81505250e15100e011504112687bc8ecc8014020104e0f7bfbda280150207061501d00202c4e1f294e013310102c4e1f294e0133e012687bc8ecc80146b1204e0f7bfbda7d6157c2a02146f2502bb8715280204e0f7bfbda28715310404e0f7bfbda287151c0502c4e1f294e013050402143f0407153c0204e0f7bfbda2801505082687bc8ecc8014090a04e0f7bfbda28015010404e0f7bfbda2801503052687bc8ecc8014050b04e0f7bfbda28015030104e0f7bfbda2801504092687bc8ecc801405062687bc8ecc8014030704e0f7bfbda28015010504e0f7bfbda28015030104e0f7bfbda28015030104e0f7bfbda28015030a04e0f7bfbda28015040504e0f7bfbda28015010404e0f7bfbda280150c0104e0f7bfbda280150c0d04e0f7bfbda2801502071384aca0100af11618130d0505d3150f1305d31505254015048a030bafe5cb908ca59015010a401504e7250011028e2701ddbe80132bb3781693801404d00101ddbe801504d0081693801404ee0101ddbe801504ee272687f8bbbd90120ce27b04e3c08cb8d981134cad028e061505197b140e5a01ddbe8215071101e4b48590111e9d02d5021337ce55
            else
              if index < 7 then
                0xf0b89e8be6c61437e00300123e3f04e0fbaac6c4e113231550f0a0f1e4a4dc14150a1799a399a81461cd1e01e4b483a01540f92001ddbe831162cc0204e0f7bfbda2fb15023d0c131c011799a39bb014629d015196bfda9ab1b014378b0404e0f7bfbda2a01545a70c01ddbe8311629f1f1799a3c280141de30301ddbe831162a6011384aa901262db3e1384aa901262b91e02c6c6a0e8eb1562b9019901ddbe831167f902139abe82120bfc1101e4b3fdfa130bef0102c4e1ecd9c21561c80102c6c6a0d1c21561c85101ddbe8311619c011384aa8a1261ce021384aa901262970c01e4b3f8c21362943d1799a3c4a0141af5031799a39cc01461eb111799a39cc01461e0171799a39cc01461d02e02c4e1ecf0e81561b401b700137301b41799a3c0b114170402cbf91566850202c4e1ef90f1150b0501e4b3fdeb13210201ddbe9a110581021799a39a881465fb0a01e4b3fde81308b419001305b1061799a39993145ef60402c4e1ef91cc15179a0b1799a39cc0145ef01e04e3c08cbb99cb1312025196bfc7acc2f6145eed090bb4c6c0ecf5dc80155ee5080413351101e4b3f8da135ee2061799a39cc0145ede351799a39cc0145ec329181514051815100401e4b3f89815072002c4e1ecf0e9155e97051799a39bc8145e960102c4e1ecf0e9155e962e1799a39cc0145df84f01e4b3f89e135dd301c050141a080215042c01e4b3fde81303c00201e4b3f8a5135bd6011799a399ab145be00402c4e1ecf0f41568810d01f1156908021358131799a399c4145b9d0102c4e1ecd8c8155ba11302c4e1ecdaaa155bad1602c4e1ecd9c0155b9d1d5014211102151122031229172687f8bbbe801235c40c2687f8bbbd88123fa00704e0fbaac6c483136bfa021384aa8a125e9f0201e4b3f8da135eb90550f0a0f1e4a18814018cbc070bafe384c9ebd6aa15018cb8091799a3c3f01411a80a1799a39cc0145ea70e0312570502c4e1ecf0e8155ea1211799a39cc0145e89101013271b1799a399db145de91202c4e1ecf0e8155de00302c4e1ecf0e8155dde1f1799a3c4e81410a1221384aa88125dc90102127b151799a3c188140ff4111799a399d8145db81302c4e1ecf0f41568a40a02123d151799a3c4a0140fbc1e02c4e1efb1b8150fa5040614200207140d011b1521020614210b1b151a021b1519028602141001f005e81327c81301e4b3fea4130bc101ff02140804021405038950f0b89e8be2c9143386010bafe5cb908c9aeb153395230bb4c6c2cfc9db861534b80850f0b89e8be4aa142dfe01a91693d1145d430bafe5cb908cb2f91536e401ee01ddbe9b1101ae55069b1345dc430bafe384c9ee8db4155b840e501302a90100130287190bafe386aea290d3155abe3002cc91154dbd01ae02c4e1ecdca1154c8e081799a39c90144e
              else
                if index < 8 then
                  0x91b698130be40c01e4b3f8981312aa0602c4e1ecda8a1511da0e02c4e1ecd9fc1517be040215020e02bfea152eb51402c4e1f294e0130a011799a399c41454860a02c4e1f294e01303011799a3c0f114548e0404e0f7bfbda28015010404e0f7bfbda2801501042687bc8ecc8014030104e0f7bfbda28015050a1799a399dc1455d20b50f0b88b87bad7145ac5010bafe5c9abd8c184155ac50504e3bca1aa89c815268c042687bc8ecc811413072687bc8ecc81146b091799a39cc0145fcf041799a39cc0145fcc0102c4e1ecf0e8155fcc0902c4e1f294e01377032687bc8ecc8014760c04e0f7bfbda283150c101799a39cc0145fbb0102c4e1ecf0e8155fbb1302c4e1ecf0e8155fb31c02c4e1eced981525a60202c4e1eced981525ad3f2687bc8ecc8114050604e0f7bfbda2821501032687bc8ecc8114020104e0f7bfbda28215020802c4e1f294e01302a20c0215050301150455001501a40902c4e1efabf0154adc2c02bf8215011350154442181502352687bc8ecc8014070c2687bc8ecc801408090bafe5c9abd8a68c1504e9010bb4c6c0eb95c88c1504e80304e0f7bfbda2801502042687bc8ecc8014343704e0f7bfbda28015020404e0f7bfbda28015050604e0f7bfbda28015010204e0f7bfbda28015010404e0f7bfbda2801501031799a398801404a4012687bc8ecc80140a012687bc8ecc8014120104e0f7bfbda280153c020215040a0bafe5c9abd8a6a415048b3304e0f7bfbda28015010404e0f7bfbda28015020104e0f7bfbda28015030502c4e1eceb98155bac051799a3f280121a0c1799a3f2801207201b140e0202c4e1f294e01302042687bc8ecc8014010204e0f7bfbda2801501072687bc8ecc8014010304e0f7bfbda280150104018815010c2687bc8ecc8014040a1799a3f2801217062687bc8ecc83142a022687bc8ecc8314192904e0f7bfbda29015010600120181010013018c031384aca01015161b14060e01e4b48590110b01269ee8b68e831459f605269ee8b68e981459f1061799a3f28012040902c4e1f294e0130e102687bc8ecc8014030104e0f7bfbda28015030901ddbebc0f1f1e02c4e7b3eb83113aaa0202c4e1f294e013020604e0f7bfbda2801501052687bc8ecc801401062687bc8ecc801401062687bc8ecc8014020104e0f7bfbda28015021004e0f7bfbda28015010304e0f7bfbda2801501051384aca0100f1002c4e1f294e013030504e0f7bfbda2801501042687f8bbbd82124bf2022687bc8ecc8014030504e0f7bfbda28015010204e0f7bfbda28015010501e4b48590111b1c1799a3f28012061402c4e1f294e0130a4a1693801060b60201ddbebc0f25ab680bafe5c9abd8adf0155cb1040bafe5c9abd8adf01563c52c04e0fd90d7fa921337c50104e0fd90d7fac41337d30150
                else
                  0x1365fb021799a3f280120185452687e5a180861201fa0104e0fbaac6c49c1309f90d02c4e1ecf0f015649d3002c4e1ecf0e81565a10302c4e1f294e0131e2104e0f7bfbda2801501032687bc8ecc8014040901e4b3f8801313f80102c4e1f294e0130c012687bc8ecc801421071799a398fc14268a010bafe386ae9fceaa150192840250f0a0f1e4a18a1453182687bc8ecc8014020102c4e1ecd9b4155eca021799a399d81463a801269ed5b1e5d81463b20104e0f7bfbda2801502011799a399d81463b00502c4e1ecd9c2155ff80302c4e1ecf0e81564d0031384aca01018011384aa90140191d6102687f8a5aa841225a7011384aa901264cd0101e4b3f8da1364da022687f8a5aa84125ed6022687e5a18086120add0201e4b4859011343304e0fbaac6c49b130aef0202c4e7b1b081115f95012687f8a5aa841260e3021799a3f28012060550f0b88b87bcc61463d1022687bc8ecc801401071799a3f28012030a1384aa8a125fa80201e4b4859011250604e0fbaac6c9e81301ef0204e0fbaac6c9e81303c91e2687e5a18086120ca20201e4b485901108ac030bafe384c9ebd6aa150cb5190bafe384c9ebd6aa150c87050bafe384c9ebd6aa150c840e0bafe384c9ebd692150bfa060bafe384c9ebd6aa150bf73102c4e1ecf0e81566c10250f0b88b87bcd81430c21b02c6c6a68daa1318bc01269ed5b1e8de1418c71502c4e1ecf0e81566aa2202c4e1f29596130ba9020bb4c3fc89a8f89015181304e0f7bfbda2b1150b8a040bafe384c9ebeca2150b8f019c04e0fbaac6c49b130aae1e0013460d0bafe5c9abdafc80155fb11e02cd981501090bafe384c9ebd6aa1509fa070bafe384c9ebd6aa1509ef0c02c4e1f4cfe01302ca3104e0fbaac6c9ee1316ab0450f0a0f1e4a1881409e50302c4e1ecf0e81565800f5196a8adf2ed8a1401ae010bafe384c9ebd6aa1509d70a1799a39bc81464ef0502140f280bafe5c9abd8aea31566ab45001502af475014715a0bafe384c9ebd6aa1507ef155196a8adf2ed8d1402010bb4c3fc89a8f8a01502030bb4c3fc89a8f8a01501700bafe5c9abd8c183155bd3071799a399da1457fa1104e0fbaac6c49b1306840150f0a0f1e4a18214068c410bafe5c9abd8c4e3152ca9101799a3f28012522f0bafe5c9abd8c180155a8f2404e0f7bfbda28015010504e0f7bfbda2801501035a1501a9d00202c4e1f294e0130a012687bc8ecc8014191a2687bc8ecc8014080b04e0f7bfbda28015010504e0f7bfbda28015010404e0f7bfbda28015020104e0f7bfbda28015020604e0f7bfbda28015020104e0f7bfbda2801503061799a3f280121a141384aa88121acd0101e4b3f8aa131ad60104e0fd8efabcc41359ff0150f0b88b87bcc6145a870201e4b3f8aa1354c30202c4e1f294e013460101e6
        else
          if index < 13 then
            if index < 11 then
              if index < 10 then
                0xc61460fe0602c6c6a0d282150c8d0e0bafe5c9abd8c0e8155885061799a3f2801216a401001317ef730013431804e0f7bfbda6821518c46701ddbebc0f02c6010013101e50f0a0f1e4a0801401080bafe384c9ebd08015010c01ddbe831169c70200110187120bafe5c9abd8c0e81569be071799a39cc01469b80402c4e5d3f28011020101e4b3f8da1369bc021b15061104e0fbaac6c48013020102c4e1ecf0e81569b3021b1507050bafe384c9ebd08015010802c4e5d3f28011059801001105970a1b151002021307080bafe384c9ebd0801502151384aa90126999022687e5a180801204031799a39cc0146998070bafe384c9ebd0801501080bafe384c9ebd08015010450f0a0f1e4a0801401130bafe384c9ebd08015010b04e0fbaac6c4801310221799a39cc01468dc03001101e3012687e5a18080121b0150f0a0f1e4a0801426010bafe384c9ebd080152e050bafe5c9abd8c0e81568e40c00152a0950f0a0f1fab380140d010bafe384c9ebd08015152a1799a39cc01468a60402c4e5d3f280110b0204e0fd8efabcda1368b5021799a3f28012020802c4e1f294e013020304e0f7bfbda2801501051384aa901268ad0201e4b485901101f00850f0a0f1e4a0801401070bafe384c9ebd08015011550f0a0f1e4a08014011850f0a0f1e4a08014010550f0a0f1e4a08014010550f0a0f1e4a08014010d05d01327a80104e0fbaac6c9d01327a70104e0fbaac6c4801302050bafe384c9ebd0801501340bafe384c9ebd08015010704e0fbaac6c48c1303a6010c1303a50f049f1501b3052687e5a18080121a0104e0fbaac6c48013250650f0a0f1e4a08114381404e0fbaac6c480130f291799a39cc01466f90302133b0150f0a0f1e4a080140105061473021799a3f2801205011799a3f280120f0102c4e1f294e0132c0105d21311010614750b02133d0402c4e1ecf0e81566ef020bafe384c9ebd080150112071414010bafe384c9ebd0801501051b155b032687bc8ecc8014010202c4e1ecf0e81566d3022687bc8ecc801407081b15510202c4e1f294e0130e0150f0a0f1e4a08014010e5196a8adf2ec8014050150f0a0f1e4a0801404010bafe384c9ebd0801505012687bc8ecc8014020a04e0f7bfbda28015090c2687bc8ecc801401052687bc8ecc8014020404e0f7bfbda2801501032687bc8ecc801407012687bc8ecc80140b0104e0f7bfbda28015140616ea150daa010bafe384c9ebe6ea150da90b02c4e1ef8b801515ec0304e0f7bfbda2801502050bb4c3fc89a8f2801503010bafe384c9ebd08015020104e0f7bfbda2801501091384aca010411e04e0fbaac6c9e81306d4222687e5a18086120c8f0202c4e1f294e013050650f0a0f1e4a188140c8a022687bc8ecc8014010750f0a0f1e4a090140199e80201e4b3f8da
              else
                0xc6a0e4a2152dd14101ddbe831363c8011384aa881463cb08139abda01463b90101e4b3f9971563c00d018415020c01e4b3f9961563a40701ddbe801129b101139abd92122d9a0b7b15060b7b15080e0013691304e3be87bdf7b21535ed02269ee8cccbf21435f52c05dc13249c201799a3f2841203f6010c1304b8381384aca010100f1384aa90126eec0201e4b3f8891328bb021799a3f280120f0150f0a0f1e4a2fd1415b00f01e4b3f8da136ee3021799a3f28012020a1799a3f280122d162687bc8ecc8014011004e0f7bfbda28015012301e4b485901101cf12021406192687cfa989e31446dc0602c4e1ef94cf156dbc51269ed5b1e8de142de44e1799a3f2801252572687bc8ecc80140c0b02c4e1ecdab4156bbd0304e0f7bfbda28015020404e0f7bfbda28015020502c4e1f294e013311f1b15080202c4e1f294e013020704e0f7bfbda28015011d02c4e1f294e0133d0d2687bc8ecc801401312687bc8ecc801408015196bfc79687f81450a7080bb4c6c0eb95d9b81550a0010bafe5c9abd8b7b815509f0204e0f7bfbda2801501035196bfc796afa814509b0150f0b88b87e3a814509a0204e0f7bfbda2801501042687bc8ecc8014050104e0f7bfbda28015090318150a020bb4c6c0eb95d9b815508f010bafe5c9abdaf2b81550900404e0f7bfbda28015030901ddbebc0f0891051384aa90120185f604018a14182d01e4b3f8da130185d90302c4e5d6ad8011259a0801e4b3f8981325f50b02c4e7b1b083115dd60c02c6c6a68da01327cb0c0bafe5c9abd8aab1155f810350f0b88b87b9db145f81010bafe5c9abd8c0f8155f8203269ed5b1e7c214279e0104e3bca1aa86b21527a402269ed5b1e7c21427be1502c4e1ecd6d8156cce0900131a2104e0fbaac6c484132896031799a39cc0146a977601e691c395113eb3161384aa90126998011384aa901269d30704e0fd8efabc84135d8b0150f0b88b87b88c145d8b0c1799a39aa0146a9e0702c4e1ecdd99156a990201e4b3f8bc136b99011799a39aa3146bb20b04e0fd8efabcdd135ea40204e0fbaac6c480132e9e01048014060150f0b88b87b8c8145eaf1704e0fbaac6c480132f8c0104e0fd8efabc92135eb80150f0b88b87b8e0145eba0e04e0fbaac6c480132fd90302c4e5d3f280112ff40704e0fd8efabc86135f8b0150f0b88b87b8e3145f931f02c4e1ecf0f0156af7120215040a02bcd51506d71804e0fd8efabcda130199ef440bafe5c9abd8c1801561eb1001e4b3f8da1367970704e0fd8efac1e21331a7051799a39cc01467941350f0b88b87e0901438910302c4e7b1b081116093012687f8a5aa841260dc0801e4b3f8db13688d0402c4e1ecf0ee15688a6204e0fd8efac2c41337bc0750f0b88b87bcc61460f30301e4b3f8aa1369d92750f0b88b87bc
            else
              if index < 12 then
                0xd90401f0156df20304e0f7bfbda280150105269ed5b1e4fb1476012687bc8ecc8114750104e0f7bfbda2801509011799a398fb1473010114720201f0156de80602c4e1ecd5d8156e0102156d032687bc8ecc8014040504e0f7bfbda28015010404e0f7bfbda28015030604e0f7bfbda28015020d04e0f7bfbda2801501052687bc8ecc80140b012687bc8ecc80140f012687bc8ecc8014250104e0f7bfbda2801533020215040906142f1b02c4e1ecf2d8156c960e2687bc8ecc80140607181516032687bc8ecc8014040604e0f7bfbda28015010504e0f7bfbda28015020104e0f7bfbda28015030504e0f7bfbda28015010504e0f7bfbda28015020a1693900e05a20102c0d00f07b52017acbeaf80121adf0701ddbe801173980a1384aa8112739c0a269ee8b68e84141cc00317aca7c2db14068f0502c6c6a0ccc215068c0b1384d1b4126ebf0501e4b3f8901373840302c6c6a0ccc01505e91f01e4b3f892136ea60a1799a398da1472de5b01e4b3f8da136ca1681799a3f2921209e7014c130ba72450f0b88b87b981145cbb150bb4c3fc89a983d9152d0b5196a8adf2eff51425010bb4c3fc89a98d9015260802c4e1ecd4f915018bc8081384aafb1235da0e04e3c08cb8d9a01343145196a8adf2efc21416010bb4c3fc89a986b2151b025196a8adf2efc21435161799b9afc0146bf0075196bfc796aec3143590010bb4c6c0eb9892b4153590050bb4c6c0eb988fcb153590040c1326215196bfc796b0b81449b17302c4e5d3f7d11110012687f8bbbd83120590022687f8bbbd801201fc0104e0fd90d7fa901305b60402c4e7b1b0831168fc09139abd831201ee0404e0fbaac6c4c0130c0301dff9801105a30a17aca7c2b0142bf5041693801069820201e4b9bce00f13c70201ddbebc0f02930d1b15062e028c14117f01e4b488f01566f10201e4b488f01566f105301402b21101e4b3f9f01566ce047b15050f101303ab2f1384aca010030101e693fe92112001139abd8612550201dff982110c0117acbeaf87122901139abd8712280101e691b69b1355021799a3f280120208139abd8612560201e4b48590113801001305a70b269ee8b68fb81413b603139abe821213dd05001305be2301e691b69b1341021799a3f280120b01001206ca01001206ee0702c6c6a0d1921513890301e691b6aa1313ab012687bc8ecc8014078a010014078901001507920402c4e1f294e013020902c4e1f294e01323242687bc8ecc8014050102c6c6a0ce8c15060117aca7eab8140f0102c6c6a3898c15130304e0f7bfbda28015010202c6c6a0ce8c15040104e3be85ddf08c15090102c6c6a0ce8c1508052687bc8ecc8014060104e0f7bfbda28015080302c6c6a3898c15040c01ddbebc0f03910c1384aa9012709a4e01e4b3f8da1564870e02c6
              else
                0x1ba6010bb4c6c0eb95dca115018a8a3104e3bca1a9f88c15010402c4e1ecd690157a1e1799b9abf8140196050bafe384c9ebd3c51501c8bc0304e0fd8efabc891342fb015196a8adf2ec84141acf0150f0a0f1e4a084141ace0204e0f7bfbda28015010402c4e1f294e0131f0202c4e1ecd6aa15089e1e02c4e1f294e0131a1b02c4e1f294e013020404e0f7bfbda2801501082687bc8ecc8014020104e0f7bfbda2801504092687bc8ecc8014070a2687bc8ecc8014080202c4e1eced881574ae0704e0f7bfbda28015010304e0f7bfbda2801501032687bc8ecc801402052687bc8ecc8014020104e0f7bfbda28015020504e0f7bfbda28015070b1799a3f2801209070bafe386ae9fd1951501c7a9032687bc8ecc8014010d04e0f7bfbda28015010601e691c3921103960101ddbe82110395011384aa861208db0201e4b485901105fb0202c4e1ecd6aa1509ac671384aa861207840101e4b3f899130787051799a399821408f60102c4e1ecd6aa1508f70a0013028f2e011403c40202c4e1ecd68615010402c4e1ecd6861501181799a399881408b60902c4e1ef91aa1551ac0f5196a8ae8981f91446a41302c4e1ecd6aa1508a0331799a39bf81474e8431799a3f2821271eb2704e0f7bfbda28c15058305021274ac01061374ae011799a398fe14160a02c4e1ecd5eb150e0402c4e1ecd7c015749a2602c4e1ecd6aa1507950c1384aa861205af0201e4b3f8ce1374940202bcf31555b8241384aa941273bd011384aa941273c50101e4b3f8ce1373d2271799a399861404fc4802c4e1ecd6aa1505894601e4b3f89b1306a61802c4e1ecd69f1503d81d04f9150a0402c4e1ecd7b115070f1799a3f280126e0e1b15041c28811403fc1450f0a184e8cb8a1412d8191815080b04dc146c99011ca0156ca10e2687bc8ecc801403040bafe5cb908cb9841501819a0202c4e1f294e0130f1002c4e1f294e01303052687bc8ecc8014020104e0f7bfbda28015020a2687bc8ecc8014030504e0f7bfbda28015020104e0f7bfbda2801502052687bc8ecc80140a0c04e0f7bfbda2801501032687bc8ecc801401032687bc8ecc8014020104e0f7bfbda28015020604e0f7bfbda28015072f2687bc8ecc8014520506136ccd010213070904e0f7bfbda28015020501f4156cbd111b15060930136cb60301f0146cba0100144e092687bc8eccc8146c9c2a2687bc8ecc811401032687bc8ecc8114020104e0f7bfbda282150203181503081799a3f28012530102c4e1f294e01302b12a1799a399c01470c91501f4156f960e10f0156e955605d01348fe2602bf83150e4704dc146cce021ca0156ce32002c4e1f294e013594901e4b3f89913041101e4b3f89913100102c4e1f294e013080903e2156de10204e0f7bfbda28015020104e0f7bfbdbe9c156d
          else
            if index < 15 then
              if index < 14 then
                0x311269f91dfaf89121e3204e3c1f2ca8efb13070202c4e1f2958a1301ab1701e4bbfdb00f02f30201e4b9c2b00f27a7021811069c02211464ed0202c4e1ef91b0150b051799a3c0b1140f0402c4e1ef93801564e10701e4b3fdeb13200201e4b3fde81364bc2202c4e1ef979c1565e50f02bb800f0b8f0201ddbebc0f02a63a1799a3f2821202843302c4e7b3eb80114cab1100136c0102140819481375a81f07151401011506291799a3f2841201a0010c1301cf1f01ddbef8150b0119157590021c15759a0101941575970d019415758b1502c6cbe7f0aa11120102c4e7b3eb9a1111012687f8bbbd86127e0201e4b48590114e4d04e0fd90d7fa9b1375151b15061b02c4e1f294e013450104e0f7bfbda6f61561cf3201f81574ca132687bc8ecdf31474e40101f31474e30104e0f7bfbda2801501020bafe5cb908c9e8c15040104e0f7bfbda2801501062687bc8ecc8014080104e0f7bfbda280150a0802cbf81574cf0304e0f7bfbda28015010304e0f7bfbda28015010701e69780ec0f19d50101e4b9c2b00f19d4011799d4dbb11027ad0201ddbebc0f06fa1204e0fd90d7fada1301adc81050f0b89e8be6c01401adbb2904e0fd8efabcda13018f8a085196a8adf2ecf01401cff20304e0fbaac6c484131eec0150f0b88b87bcc014018f861f04e0fbaca48294134db30150f0a184e8cada144db60150f0a184e8cad2144dbf010bafe386ae9fcbc2154dc00250f0b89e8be5f21426ed0450f0b89e8be6c01401ace91d0bafe384c9ebd3c21501cfc42305d0135eb708018a15770c02bb80155ef82a02bbfb150990021b150a02031502d60702bcf015098502181502cd351915050e049c157588041384aab01445800101e4b3f9f01545830604e0fd90d7facc1325940150f0b89e8be4f814259d0204e0fd90d7fada130181f70104e3c1f2ca8fba1301a2b50550f0b89e8be5c21401ab9f2100132a165196a8c0f7c18a14088325001301d6122015758010781503135196a8c18dd3f21453d51401150403019115759f080181147599270715082711b015758b082015759b010198157599110212759801071376a3021799a39b84145d950102c4e1ece1f8155e933405e6135caa5402c4e1f294ec130b852302c4e1ecef84155bfb0e7b15021c07c0150705781504057815190778150f077815090602c4e1ecf4d9155ca80b1384aca0102e0517aca89c861265011384aa8612690101e4b3f8981301db022687e5a1a7b1121bcc0104e0fd8efabcda13018ab7231384aa86120986020bafe384c9ebd098150191c7045196a8adf2ecd71401918d0150f0a0f1e4a0d71401918c0604e0f7bfbda28015010404e0fd8efabcdb130193840104e0fbaac6c4831301c8e80150f0a0f1e4a0f11401c8ee031799a3f280125c0104e3c08cb8d8e113
              else
                0x3cd8177815070b28a815035501dfcb881516af290f113bde0502bb80130f0a01ddbe8315151e01ab13018a3a00136b011298143b81010180bb153b811406123b021b133d021b1356080392133b810b01ddc3e8150f1c0215050d65fa15188f2a02c4e1ecd08015130202c4e1ecd0801512020188140304068c150102068c150103068c15010402c4e1ecd080150804068c15010602c4e1ecd080150c05068c15010e01e4b3fbc21303900701e4b3fbc21305d901a227b015060327b315061605d314097302150d2b04130181110011028c4502130c081b150f01830214032701841502161aa41403ff0b011504018c1813200d7914080405d31524033e9115220205d315212b281315fa0401d21415fa04041112d201d6000f239501df0e14095c1799a3988414270102c4e1ecd08c15271905d015056400152b3a1b15046518152961001335301b14083f04a61331d7117815080b28a8150402b278140194020014220418134a2005d415131a05d31563061813186f001103c24902142e2c0615082805d315067c01e4b3f8801305084814231002c4e1ecd083150b2201ab1301f128001301e4018b06123f021b135c021b135e1102c4e1ecd5e81514210215033c02c4e3ca8e801527030188140304068c150102068c150103068c15010401ddbe80151102068c15010601ddbe80150a0301ddbe80150802068c15014b1b140d021b140f029f00150d018200151501cf0013491c34134e0101145b0137143e4a01ab140f6a0215044b06141d020213130307140b031b151b091b15152f1b140f1d001103db3a01ddbe8215062f000f08fa2e5015067306b314189a0a0292d01509a50a00151a01a5069d151cd00199229315238001a01e154a2a001301bd029001ddbe821528091a155b01c750150d7c1b140f430015193a0215044b06141d020213130307140b031b151b091b15152e001102982702c4e1ecd0821506039100154d0100154e02ac01141d010114310202153c0c02151703f202140ec201e80c150ef503c404801506730d1101de1202c4e1ecd080150c1006cb1501ae0707c01501a71e341201f80c0213028e014e1301fb4b001102925702140b3d091502d91e0e141d1502c4e1ecd0821502050215060196001406f702021305a5104e1304ca22191505e603061405e91f0614059129061404ea2b1b150588251b1504eb0a181501d2091b1504da071b1504d60f0215060f071402ab031b1504bc231b1504a31a7e14773e18154d2c00151731061403a3751b1502c5041b1502c20c02130198051b1502b70d0213018b2d1b15028d02a9139b97900e1ca301138584800e1ca20101e4b9bce00f25800216bac00e6a0127b00e690102bb800f05c4021693900e01af0104e3c1f2ca8ee9131d02269f91dfaf8312260404e3c1f2ca8efb13
            else
              if index < 16 then
                0x13090a50f0a0f1e5a9e814070150f0a0f1e5a9e81402010bafe384c9f488801507030bafe384c9f4888015050a04e0fbaac6d8a013242550f0a0f1e5a9e81404010bafe384c9f4888015040550f0a0f1e5a9e81405060bafe384c9f488801504010bafe384c9f488801501060bafe384c9f4888015030e05eb13051705a0b615060d1813241c00141e041813074002bb9015010202bb9015020b7e150a077e15040f0188150102018815020805d0130f0305d313200527bf14080102bbc015080b02bbd215011a5a801403da010789f11503da0107ffe01503d70704e0fbaac6c7c21303e10202c4e5d3f2901108d9012687e5a180da1208e90b50f0a0f1e4c1e01407a0010bafe384c9edde80150beb0b1b131a021b131e0750f0a0f1e4aaa81408d2050bafe384c9edde801508da250188140306068c1501260bafe384cbcab69b1505df0450f0a0f1e4eaa61405bd5702c4e5d3f2da1102d9020bafe384c9f48bc21504ef032687e5a183c21209960c199c1307de16068c1501030188140203068c15011602c18c15010b04e0fbaac6e9c01302900150f0a0f1e6ae801402961950f0a0f1e6ae801402852604e0fbaac6d1d01303d3050bafe384c9f1a2b01503d80250f0a0f1e4fcb01403e13d0bafe384cbcac5ea1503c7010bafe384cbcac5f21503bf0404e0fbaac6d1d01307cf0204e0fbaac6e4e81301a70c50f0a0f1e686981407f135031306820f181305f30501ddbe80150b0201881401030188140203068c150106068c150213019dc31506c735001206df161799d4b49010039e0702c4e5d3f2c01107c701a21b140f630bafe384c9eeabd01504d001a002c4e5d3f2c01105e822169380140a031693831411300011038d0296001101e55650f0a0f1e4caf21402010bafe384c9ee9fa01502040bafe384c9ee9fa015014a04e0fbaac6d9981302a202811da81445470215060e01ddcb900d608c010010018101001101f80801e4b3fbc2132ab71602bb801303c00101e4b6b6c21319ef1c02130c081b150f4903b11306812702c4e1ee87e01528f9140214031d01841502155a13028e101aa41405860b0115045a02bbb013018d2079140e0105d315320918131d036b9115251005d315213705d315065e1b130f01f727b0151017000e29c501000f30dd039205d015030d16938414200101ddbe8c1520431799a398e9141a9d0202c4e1ecf1a8151a9d290e1413281b15046900151d6318152901d803c21319800352121bc80103c2131bcd78781401940505d3152b0705d315018b020014230418133e341813186f001103cf11521216c30103c21316c80303c21319ae0402c4e1eddac4151cc11502142a0201dec8b0150ab01902bec21308dc0d0615082c05d31506681693e9140eaa0101dddfa8150eac360013413c1b14081604a213
              else
                if index < 17 then
                  0xa39deb1404021799a39deb140342001001b2531c125e0e78152d04181417050014200f1814080201ecb2157d0701eca7157b1b05eb13051b18132d1c05a0b615060900141e04181307367e150b087e15040f018815010201881502132687cef7f0c21402fd102687cef7f0c2140482141b140f1b1693fe0e05b70101ddc3e80f09f60302c4e3ccccc21304fe0201e4b6b8e01108b6011799b9d38a1208c60e04e0f9a1e9c480150bfa0b1b131a021b131e072687cef7f7a81408ad0504e0f9a1e9c4801508b5220188140309068c15010801e4b4859313070f5a135d2702c4e3cce9e81304c3012687cef9d2d81409ba7d04e0f9a1ea84a01507f7032687cef8c7801403cf1802c4e3cce4801308ec2002c4e3cce9e81303bb012687cef9d2d81408d60a2687cef9d2d81408db122687cef9fb801403ac0104e0f9a1f8a6801508cb4002c4e3cce9e81302f95302c4e3ccdcc013078d0202c4e3ccdbe01301fd012687cef8f3881407920a02c4e3cce9e81302b00e2687cef9d2d81407c711019dc31502d124101201943e031304bc0f181304ad050188140203068c15010302c4e1ecd0801506020188140106068c150207001204c9018f01e4b6b9901105f56b001103b3291384aa80120e1a02c4e1ecd3c215010202c4e1ecd3c21501111b142148001103c1277b150401ae2687cef897f214020104e0f9a1ea85a015020304e0f9a1ea85a01501028102c4e3ccde98136a581da814282a0215060e02bb830d75bb0201e4b9bce00f03d1012687e5a183c21207ec0b04e0fbaac6e4e8130bff0104e0fbaac6d8aa1309a80150f0a0f1e5aac21409af0d02c4e5d3f2da110c97012687e5a183c2120fcb1102d3b31306e9042687e5a182a01207e50204e0fbaac6d1901307ee0150f0a0f1e4fa801407f60304e0fbaac6db88130fb90304e0fbaac6dc98130fb61d50f0a0f1e5d3e0140fb8010bafe384c9f7cea2150fbb0350f0a0f1e5bef8140faf010bafe384c9f5e1a2150fb0010bafe384c9f6b082150fb407138584800e09df011b12401305f014030950f0a0f1e686d01404dd010bafe384c9ff80d01504e00d04e0fbaac6c483130f8e1750f0a0f1e6ae801404c51550f0a0f1e6ae80140b9e010bafe384c9fcc080150f89030bafe384c9ff80d01504b302068c14010529d015010429d015010329d015010329d015010404e0fbaac6c480130ed0020bafe384c9ff80d0150b840701e4b9bce00f01f40301e4b9bce30f049502001002f8010181136704031458031015560e1698eb1404021698eb1403681c1201f73a78152d04181417050014200f1814080201ecb21501ea0701eca71501e8152687e5a183c212030104e0fbaac6d8a013060102bb801311062687e5a183c212070602bb80130f0204e0fbaac6d8a013030404e0fbaac6d8a0
                else
                  0xfbaac6c4801303cf0e061406bc1e061406c80601e4b3f88015049f0f021304cf24181502f701f7061401a11911cbd5150e5b05d315040704e0fbaac6c48013342a02c4e1ecd5d015050b061403b20250f0a0f1e5c4a214070101a4a21406010a9aab1503b60250f0a0f1e4a080140c0b0a9aab1503ac021b1503ab0205d0150c0405d11502040bafe384c9ebd08015010750f0a0f1e4a0801416171b1503890204e0fbaac6c4801347480bafe384c9ebd09a150a011a1509011a150c0250f0a0f1e4a0801404010bafe384c9ebd0801508010bafe384c9ebd09a1506011a150d080bafe384c9ebd08015050900141101001411010015120250f0a0f1e4a0801434040bafe384c9ebd08015551a50f0a0f1e4a0801407010bafe384c9ebd0801528070bafe384c9ebd08015350f0bafe384c9ebd08015292e50f0a0f1e4a080143a0150f0a0f1e4a08014630150f0a0f1e4a080146b010bafe384c9ebd0801501995805d015060b0215053705d0150d0250f0a0f1e4a08014040150f0a0f1e4a0801407010bafe384c9ebd08015080101e4b3fdd015060d0bafe384c9ebd0801502010bafe384c9ebd0801502070bafe384c9ebd0801502070bafe384c9ebd0801501030bafe384c9ebd0801501040bafe384c9ebd08015070f27b00c2b800202bbbc0b15d12801ddc3e80f03b30101e4b6b9aa1108de0101e4b6b9aa110ca3011799b9d5f2120eee0401ddc3e80f03b9061384aaf21209ce0a2687cef8b7a31409a82002c18c15010b02c4e3cceec0130be8012687cef9fb80140bee192687cef9fb80140bdd121799b9d2b01202fe0802c4e3ccc980130389042687cef7ed8014038d010188140203068c150107101008ab0101e4b6b9901108b0011799b9d4e01208c52202c4e3ccc9d21302ae012687cef7f0c21402b51104e3be83d5a59b1509c00104e3be83d5a78c1509bc0402c4e3ccd6d0130dd5022687cef9d0b014099e0104e0f9a1f5afc01509a30902c4e3cce9e8130afe012687cef9d398140df806000d04b002030f05ce0201ddc3e80f04ab011799b9d5f212020101e4b3f880130d021799b9d5f212070601e4b3f880130f0202c4e3ccdda013030402c4e3ccdda013090a2687cef8f6e81407012687cef8f6e814020104e0f9a1efee8015070304e0f9a1efee8015050802c4e3ccdda013040702c4e3ccdda01324252687cef8f6e81403042687cef8f6e814050604e0f9a1efee8015040104e0f9a1efee8015010504e0f9a1efee8015010304e0f9a1efee801503091693fe0e04ba0101ddc3e80f04dc0d02bb9015010202bb9015020805d0130f0305d313200527bf14080102bbc015080b02bbd215011a5a801409d4010789f11509d40107ffe01509d14721a81303d80e1b131822068c15010e0181136804031459031015570e1799
      else
        if index < 27 then
          if index < 22 then
            if index < 20 then
              if index < 19 then
                0xe4b6b39b150d0b1385f5d01406f51a01e4be9290150ff2040a9aab1514bd130e14140b02150a05021502030215071c01e4b6b3e01504c51502140801b602141f090214281305d2151d0202151c2e50f0a0f1e4a0801410fc461da815053e01154601a802130b841027b91406e3040bb4c3fc87a4d98c150788035015040a27bb140b957a02bbc4150a93101799d4b480105a3a02c4e1ecd5d0150e0b7b141016181101d0012687e5a180f812029b017812029a0105d01303e1031799d4b48010282901e4b3fe8c1103ec01269efec4c1d01204d7011799a3c1d01204d60102c4e1ef9890130691037b14090250f0a0f1e4a08014030104e3be83d9cb871501f80a02c4e5d3f2801114012687e5a18080123e062687cef8c8881403f70a04e0f9a1ed818a1503ef0401e4b3f898130a0178142206181313097914040105d315160405d315130605d21502102687e5a180801207085196a8c0dce889140499012687cef8c8891404980350f0a0f1e4a08014030878141a0105d0152b0204e0fbaac6c48013050104e0fbaac6c480130e0150f0a0f1e4a0801413011384aaf8140e0105d015281005d11506040bafe384c9ebd08015020450f0a0f1e4a0801402010bafe384c9ebd0801502060bafe384c9ebd0801504070bafe384c9ebd08015020e04e0fbaac6c9d313550105d313540127b914029a032687e5a18080126a3c05d315081505d015090350f0a0f1e4c7c01402010bafe384c9ee8bbc15021227bf1401be0102bbc01501c40304e0fbaac6c480137f5022f6140a9a0101f380150a9a2f50f0a0f1e4a08014010604e0fbaac6c480130b0150f0a0f1e4a0801412160bafe384c9ebd08015020750f0a0f1e4a0801402010bafe384c9ebd08015020850f0a0f1e4a080140d010bafe384c9ebd0801513140bafe384c9ebd08015040502bbd215020a50f0a0f1e4a08014040d50f0a0f1e4a08014010301c01406f70750f0a0f1e4a0801403010bafe384c9ebd08015060350f0a0f1e4a0801404010bafe384c9ebd08015050604e0f7bdb98382150295042687e5a180801201830301e4b6b9901501ed7504e0f7bdb9839a15019d0104e0f7bdb983a01501a30b04e0fbaac6c480135b2009c81507f63d0bafe384c9ebd0801501050bafe384c9ebd08015010404e0fbaac6c48013080150f0a0f1e4a08014101250f0a0f1e4a0801402010bafe384c9ebd0801502070bafe384c9ebd0801502010bafe384c9ebd08015030d50f0a0f1e4a0801403010bafe384c9ebd08015090b0bafe384c9ebd0801503010bafe384c9ebd0801503010bafe384c9ebd0801503040bafe384c9ebd080150107011203e801021304a201021304bf030bafe384c9ebd08015010806140694022687e5a180801212012687e5a18080122f012687e5a1808012430104e0
              else
                0x938dfa13080102c4e3ccc9fa1307012687bbf3c8d6141c0204e0fbaac6c4801314060bb4c3fc879fb5ca1501020bb4c3fc879fb5ca1501032687cef7f2d714010304e0f9a1e7ddca15010204e0f9a1e7ddca15010304e0f7bdb3e5cb150e020bafe384c9ebd0801501060bafe384c9ebd08015060a04e0fbaac6c4801304057bed1419ea0107d8f01519ec0202c4e1ef98941302ef282687e5a180801215012687e5a18080122c0104e0fbaac6c4801301b91b04e0f7bdbbbea01519c431001558425196a8add7e9c81412af0f2687bbf4c4c21416991d50f0a0f1e4a08014010550f0a0f1e4a080140a0d0bafe384c9ebd08015020550f0a0f1e4a08014010550f0a0f1e4a08014080a0bafe384c9ebd0801502010bafe384c9ebd08015020550f0a0f1e4a0801403010bafe384c9ebd0801503085196a8add7e9c81411dd0150f0a0f1e4a1881411dc010bafe384c9ebd080150d012687bbf3c9c81411da0101881411d90c04e0f7bdb3e5ec15070104e0f7bdbbbec01515b9010bafe384c9ebd08015041602c4e1ef98a81317aa03181111c70b05d01313d81302c4e5d3f28011070850f0a0f1e4a08014030402bb901517980350f0a0f1e4a08014040150f0a0f1e4a0801404010bafe384c9ebd08015040d2687e5a1808012390104e0fbaac6c4801301d91904e0fbaac6c4801301ca0150f0a0f1e4a0801401cd0d2687e5a1808012110104e0fbaac6c480131f040bafe384c9ebd08315400d04e0fbaac6c48013134304e0fbaac6c48013180150f0a0f1e4a08114570e04e0fbaac6c480136d2404e0fbaac6c48013710e04e0fbaac6c9d0131897700bafe384c9ebd0ce1512050bafe384c9ebd08215141e1799d4b48010019d011799d4b4801001db011799d4b4801003ec0102c4e5d3f280110d9a077b14070c0bb4c3fdebd8d0f21512eb6005d01508287914170801e4b6b39915030918130f0405d3151d0c1384d1b614010301e4b6b39815010f01e4b6b39815010706100ca0011693f8120ea60105d0130fdf1a02c4e1ef98901311ca030bb4c6c2cdc59afb150409269efedad4d1124b1902c4e1ef98921311ad012687bbf49d891411b80f269ed597c5f8140bf3132687cef8c7801410940202c4e1ef98901311ae0304e3c08cb5dc91130e0d0bb4c3fc87a4d2e31506020bb4c3fc87a4d2e315066802c4e1ef9890130acc0f04e0f7bdb982e0150abf0c2687cef8c786140f80142687cef8c788140ef00104e0f9a1ecfb81150ef50202c4e1ef9892131088012687bbf49d891410a4305196a8c0dd8eb9140cdb1b0a9aab1516d85205d315050c01a4ac1415fc010a9aab15168020021502230bb4c6c2cdc7d6b2150b91420a9aab151587221384d1b714070101e4b6b39b15120203e8120787011384d1b714040101e4b6b39b15100401
            else
              if index < 21 then
                0xbb6d501505290213130400151c1202140e01811b140a01b3001305d80a02141b3d071308011b14200202120f061b141d5502bb80152601a93c14079f03049c1516ef033d1407a60102b01507a71403f815400702bea8150c894c7b15044901c0152b0502c4e1ecd08015020b0e13221a04e0f7bdb9aaa8151bcc0504e0f7bdb9aaa8151bca0802140901c87815052302bb8315023802c4e1efa9801319a2025014080104e0f7bdc0b3e91519af3f02bb80155b0f02bb80153a2002bbf8152e0402bb8015171302bb8015081f01e4b9bce00f04ec0604e0f7bdb3e5b31505122687bbf3c8d014011c001101ee011384aafa100a111799a3bfc812030a01e4b3fdd611131b1799a3bfc812050b1799a3bfc812020102c4e1ef8bf813061b04e0f7bdb3e5b015010704e0f7bdb3e5b315040d04e0f7bdb3e5b315050b1799a3bfc812130402c4e1ef8bfb13131d2687bbf3c8e014020404e0f7bdb3e5ec15010601ddbe990f1d0c30140fcd0d10f3150fc50f1799a3bfc81203131799a3bfc81203042687bbf3c8d014010801e4b3fdd61106182687bbf3c8d014010b2687bbf3c8d01401018104e0f7bdb3e5b7150401071503022687bbf3c8d014020b2687bbf3c8d014720f02c4e1ef8bf81331032687bbf3c8d014681504e0f7bdb3e5b31557162687bbf3c8d014490a04e0f7bdb3e5b315435101ddbe990f039d0101e4b9bce00f01af252687e5a180821201a72e00133a1e02c4e3cce7841311a2132687e5a180841201c11a0c1301c20104e3bc9fa0b5cc1518a70604e0f7bdb3e6c41518a10b04e0fbaac6c4801302031b1509060bafe384c9ebd08015010802c4e5d3f28011581950f0a0f1e4b2841401921702c4e1ececba1501f95d04e0fbaac6c48013292e50f0a0f1e4a08014070150f0a0f1e4a080140c010bafe384c9ebd080150e062687cef8bdd3141aa20604e0f9a1ecb7a8151a9d040bb4c3fc87a48fa8151a9a010bafe384c9ebd08015020104e0f7bdb8bfa8151a98040bafe384c9ebd0801502010bafe384c9ebd0801502085196a8c0dc92d41401d8012687cef7f2d41401d7012687bbf3c8d11401e70104e0f7bdb3e5c01501e8081799a3bfc812038e021799d4b4801009011799d4b48010290102c4e5d3f2801101bc01269efec4bfc9122c0102c4e1ef8bfb1303940204e3c08cb5cffc132f012687bbf3c8e014039a030bb4c3fc879fb5cb15021f01e4b3fdd611028a1604e3c08cb5cffa13025501f01515f60604e0f7bdb3e5d815470504e0f9a1e7ddc81521172687bbf3c8d9146f0304e0f7bdb3e5d015750402c4e1ef8bfb13038b022687e5a1808012060702c4e1ef8bfb130387022687e5a180801211102687bbf3c8e01403800850f0a0f1e4a08014050604e0f7bdb3e68a1502f80302c4e5d3f280114a4b04e3c08e
              else
                0x20104e0f7bdbb9c801502171799a3c2b612020e2687bbf4bfd814010701e4b3fea01105011799a3c2cf125e0704e0f7bdbb9c80150104191253017b1301a2021384ab8d100b0101e4b3fea011560106111d0605e2141b041799a3c2b612030c01e4b3fea0110d0e1799a3c2b61201040e14080302c4e1ef9d801304297b13680202c4e1ef9d801302011b15050404e0f7bdbb9c801501042687bbf4bfd81401092687bbf4bfd814020a02c4e1ef9d8013040502c4e1ef9d801307182687bbf4bfd81401072687bbf4bfd814030104e0f7bdbb9c801503081799a3c2b6120a0102c4e1ef9d80131c0a02c4e1ef9d801301042687bbf4bfd814011005e014010405e014020405e014020305e014030427ec15010305e014050105e0140b0105e014070127ec150b1027ec1502061384aafc100df90101e4b3feaa1124a80301e4b9bce00f0197020bafe384c9ebe79a15150350f0a0f1e4a4a2140184010bafe384c9ebeb801501840250f0a0f1e4a4c01403860304e0fbaac6c4cc130a0150f0a0f1e4a2f8140f020c13019d01301401b60204e0fbaac6c4da13039c0d02c4e5d3f2831101ed1927f814332427b314130202bb9015121402bb9015010202bb901501252687e5a1808712040104e0fbaac6c49b130d0604e0fbaac6c49b131f2a50f0a0f1e4a18814020450f0a0f1e4a18814050150f0a0f1e4a1881402010bafe384c9ebd68c1504060bafe384c9ebd68c15023e02c0eb15040202c0eb15030b1b131215068c150105068c15015c78140c0711d0e815021205d31505081813210618131f0679141e2005d21502211b15084950f0a0f1e4a2a01455030bafe5c9abdaebf0151db62002bb8015123a50f0a0f1e4a2a114040150f0a0f1e4a2a114090150f0a0f1e4a2a11405010bafe384c9ebdd9215080c50f0a0f1e4a2a11404050bafe384c9ebdd921503010bafe384c9ebdd921501040bafe384c9ebdd92150309138584800e08aa0101e4b9bce00f1ed90202c6a01508e8181d881308f20c001203bd111d8813099501a11d88130988019d0bafe5cb908caca0150101f905d315082402c4e1edccea1502bf3709b013149b0106981313fb0c05d315050a01f1f414148125071401e51b1813235c0213261d08b81313ae01301312861603d8c41513960110f41511ee4404130c871502c4e1ecd5d015023a0f8f9215134b0480140b1f0013089c0502bc8a152620048014110e0215020182048014081102bb831502110bafe386ae9fcbba1506c701c3401501ab5a00146a44001303e401c50bafe5cb908c998815019502a30bafe5c9abd8a4c0150ad623021205bc2304f61468021da015670500120592010013059b0c06145602021333030da81504fd032687cef995e21433a8021b15510602132b2404e0f9a1f4abf81536ba181c1504
          else
            if index < 24 then
              if index < 23 then
                0x1e4b3fdd4110fc3011799a3c08d120fd41902c6c6a386c21306c81901e691bbdd1106b30117aca7e9f01206c0030013133505d3140b0e27c015011d04e0f7bdb5ceac150ef5062687bbf3e4a8140eec0104e0f7bdb5ceac150eed0504e0f7bdb5ceac150eec151693860e1bb90201ddcb900d15eb012687bbf3f0c91423e20104e0f7bdb6a3a81523e20b1c123e011799a3c0c41223df0804e0f7bdb7e6901523db0501e4b3fde2111bb2241799a3bff8121b92092687bbf4b3c11423d202781431027914070305d3152e021813150505d2151d0305d3152a0404e0f7bdc48ca01523fa1c2687bbf4ca831423a00104e0f7bdbd82e01523a115001108e80201e4b3fde2111ad5040bb4c6c2cdd3dbf81504a70204e0f7bdbac7d01523d20501e4b3fde2111ad3011799a3c090121ade0405d3151b0218130f3002c4e1ef989413278b0e1b14081d001107f9131799a3c090121a87131914050d01d4f41506f5342687bbf3df901419cc1604e0f7bdb9f9801526fb391799a398c41406d80102c4e1ecd4c61506d94d01e4b3fde2111983221799a3c3a81203de4001e4b3fde21118a70404e0f7bdc6eed01521ab0301e4b3fde21118a5011799a3c0901218ad027914090305d0150a1d05d315040c02c4e1efadf613303f1799a3bff81217db1602c4e1efa5a01320e3262687bbf5ddb914020104e0f7bdc589981503240615021701e4b3fde21117b00102c4e1efa5a11320b2012687bbf4f7901420bc0e02c4e1ef9afb1321a6052687bbf5d1901421af0301e4b3fde21117ac112687bbf5ddb01401960504e0f7bdb9aadc1524960a181309031b130f2f2687bbf3e4e01416eb0311cb9815030104e0f7bdb5aaa01516e80511cb9815030104e0f7bdb5aaa01516e72a061509241799a3c4a91201083c130cd50102c4e1efa8a813045a00121b0100131e200e142e1604e3c1f0e9e2981331e3080e1411120215050802150d1602c4e1ef8fd81315af561b15061d01e4b3feaa1122fb6f1799a3c3b01207067b1406022687bbf4e7a014040901e4b3fde2111499011799a3c3f01222ef1302c4e1efa0c813239b012687bbf5d1801423aa130bb4c3fc87b2beee150f850b5196a8adda8ab11403c31604e3c08cb5ea801303b6021799a3c3f01223ae1b0bb4c3fc87adc380150395032687bbf5a9d01423850104e0f7bdc6eed01523a11e2687bbf4adfa1422850104e0f7bdb9f9ca15228a022687bbf5d180142393305196a8add9a1b71402f11f01e4b3fe8c1121a10a04e0f7bdb9aab11521c30301e4b3feaa112283011799a3c3f012238f0d068c1401061b1506101b150501e00d1404019e2687bbf4ca811420d50d04e0f7bdbbe5941520c9790215056305d0141a5101e4b3fea01103111384ab8d10061002c4e1ef9d801304052687bbf4bfd814
              else
                0x21b13018c021698eb1504021698eb150308021155071698eb15034201f39e1314120caed814284d068c150107068c15010e000f0afb01aa01ddbe891104b50f1799a39bc21410f90102c4e1ece4a01510f9195012483302bb80140614061437041b15340a0213213b02c8a8140b06069c1446012aa815482a01f2ec13640127f81301a90220d014640101e09a15730703c21306bc032e1208f50104d21308fd12048a1301d7170615071b27b3135d020cd9d9140c111693bc154c2f2af21307f71c53d615130f02bb9014020302bb901402031693bc15010302bb9014010502bb9014070102bb9014090102bb901406011693bc15090d1693bc150208001103b84a1384aada12059f6379145e0105d3156c0b019dee97154c0905d3155f1305d3154f0a05d4151b1a01b486e6150c1e05d3151e241790d315040a2af213031002cfa0140305179ce81501071384aa8012080416ed8015010a02c89014070816ed8015010316ed801501061799a39883140e0602c89014030116ed8015030916ed8015030116ed80150345019dc4150aaf141b1337024a120abd0102ee130abf077e14090105eb150b0d48152b0249152e0405e915020e0f8a14020c04d8130a9c011c90140a9d01778e150a8f08778e150a8d0a02c4e1ecd080150d04068c150103018814010402c4e1ecd080150a05068c150102068c15010502c4e1ecd08015094605d315051302130c081b150e01cc05eb14041f5b92c115028b280d14730607141c2702b01304a20c0c157b170a95d11406c9045b94941506c7141815210302133514071419041b153c0202131e161b152c4d0480130b0a0615060f1b142e0b1b142a1901f38815044f1015028d0a04f9130a011da814130b1da8140a110d1206951406150501ae01cbd0155c2a1b1411460c1306e2637b11042f02120d02001516031b142128018815010302c4e1ecd08015035f1b1447010188154706018215420e0713240a1b143501018815354001881501030188150102018815010806120383021384aa871234061b13038f0301ddbe8211090a1799a398fe140116021101c81b02c4e1ecd5eb15040801e4b3f89a132b2201e4b3f89a13171f1799a398ff1401031799a398ff14010302c4e1ecd5ea15010202c4e1ecd5ea1501051b13180105f1151b02018114240a1b1303e6020211690a01881403f01006991501af0506aa1503e62a56120b7f05e9150102a504f91322011da814224101881404010188140201068c150305068c15010302bc8814280102bb801427011693801535020188140302169380154f04068c150105068c150405068c150306169380151e0301881402040188140e0d169380150f02068c150102068c150301068c150106068c150406018814040216938215190f068c150c1301ddcb900d01b801
            else
              if index < 25 then
                0x15024301e4b3f88213040b02134b0d1799a3988714030102c4e1ecd09a15030907140e0a1b15610301ab1560021b155f6b02bb8313091201ddbe8a150602fb04f91511191693801017011384aa80127b0101e4b3f8801301b61601e4b3f8801301a620048012170101e4b3f8801301930901a4a0141e0101a4a0141f010a99f8151f011799a39882143f0102c4e1ecd09215420102c4e1ecd08a15018a071799a4bca014120402c4e1ecd0a11513021799a398891401841302c4e1ecd0ec152709071406ff291799a3988f144e0102c4e1ecd0c0155606001406d50d011506cb3715150a0602c4e1ecd0f21506cb07321506bf01081506c506081506c10602c4e1ecd0d21502071384aa801206bf1401e4b3f8831306bf0b02c4e1ecd0da1506bb121799a398901406b40201e4b3f8801323011799a3989214321102c4e1ecd0da1506aa0b1384aa801206b40e1384aa801206d11701e4b3f8831306e10e02c4e1ecd0c21506db5102c4e1ecd0da1506b54a02bb80150a3901e4b3fdd213180402c4e1ef8bc0151e041799a3988a1405cf0102c4e1ecd0db1505cf2202c4e1ecd0ab1505af0a169383140a4801ddbe8015034302c4e1ecd0c21504d101a201cbd0140399010cd4fc15039a2802130b061b150f4105e815050819150202cb1799a39890140a011799a398901412011799a39890141a0102c4e1ecd0bc151c0101ddbe8015531c01ddbe80152f091799a39890140205169380140b0102c4e1ecd0bc1501041799a398901404071799a3989014050602c4e1ecd0bc15030102c4e1ecd0bc15010702c4e3ca948c152d0101ddc3d0152c0402c4e1ecd0bc15010802c4e1ecd0bc15020102c4e1ecd0bc15020702c4e1ecd0bc15050902c4e1ecd0bc15010502c4e1ecd0bc15010602c4e1ecd0bc15050602c4e1ecd0bc15040e27c00a028d011799b9d5f212260b01ddc3eb0f01a40653d8140b1804e0f9a1efee8015010304e0f9a1efee8015010402c4e3ccdda013020102c4e1ecd08315060404e0f9a1efee8015023102c4e3ccdbe0136501871b150e1e05d00b26f60202bbbc0b26f4011799a4b3b21404a0101b14092a65a01402d2381b114502031111fb0b05eb13080902ea143f0502c3b8153b0728b814020528b814010528b814050128b814020102c18c15040502c18c150113181111b728181327107914090405d315570205b49115560605d3155102068c13290218130e0a2bd9141e0329d7141e0c05eb15200c29d0140901af11b01211d80311ce1214d201f51799a3988014090d1799a39883140a2a0480115e1859d48d1510e34501a182130ed00301a2921311ce4b0fd9941518c4010115060b01f3861513300010018901001101bb041b13395116939815093448120386121b14151c018815010503e01302da2507d0140188
              else
                if index < 26 then
                  0x14200201eca01419844a00141e920901941313cc2c01921313a50106da1413a70106d21413b4012dda1513b738101113930200140d040213200f2a92b0140783012a92b01407830103919180150783091b15150327d7b21406f10427d7b214078d0202fafe8615078f131da01107852201d2b1151d871101debbd315040802bec213030701dec7e815010316a7a014030401dec7e815010c16a09014060701de988015010301de988015010816a09014030101de988015030802c4e1ecd09015010202c4e1ecd09015011001e4b3f884130b1f1384aa8012480201e4b3f8831354251799a3998814232201e4b6b3c0130fa7171799a398901405011799a3989014070102c4e1ecd0bc150a0c03a7a48015640d1384aa80120a1901e4b3f880132f051799a39883142e3502c4e1ecd09015020102c4e1ecd0901502091b133b024a121b8a02371510037e140c0105eb150e0202ee131b860816c0141af9030015100905e915010305e915010305e915011065fa15010265fa15010265fa15010404d8131ae9071c90141ae404778e151ad70d068c1501030188140708068c150102068c150102068c15010402c4e3ca8e80151302068c1501030188140607068c1501040188140204068c150109068c15063201ddbe8115023c1799a3ecd4145a167815077027b312074829e01417820329e014178c0306901317a40329e01417b502068d1317c50502c8981517d90229d31417d53d02c4e1ecd5d01502091799b9ab8014030101ddbe8015092102132801d74013019c161815060d03c2147d3b0615061b01cbb813521504acf01303ed450a99801303a81604143501ca068c1501301799a3a3a3141bb4071799a3a8f0141bad09401401b63403c215018518021507018248111bf629071412011b1571027a13040b0213480302bb15600f05d714020527ca15010c1b155f01be041303de01ab02c4e1ecd080150c391b89de140af4071dc4c0140aed0b0013029b3a1debbc1406b97d0115033c028ca5e31512b00702a2b8e01512a9071b150b0401f2ea142e030f8f86152c0c11b01311bf1a021407341b1548020213330807143001c601ddbe80150802d40cd5811501c12601ddbe9015010201ddbe9015010c02bb8a1504100187db94151b01d50715404d03b7db1301fe0d03df881301f109068c15011827b3140c1304801002cb1105d113060127b3140e0627b3140c161da814033a1da814050c0212100200151a031b14270209b2137d0a1d8a1301860601cac61401821213ffc51501890e01881501020188150102018815022901f388140826021310091b15210c071401061a1501490213120402c4e1ecd09a1501081b15132f1b1414087e15052320ac831404ac4302ceffb31503f90602e592b01503f3315a147c0103c21501bb671b14086602
                else
                  0x101881401891705e8150e027e14120505eb1505027e140c0105eb150e1d65fa15016102c4e1ecd08015180a1799a399881407011799a3988014060102c4e1ecd080151502018814090802c4e1ecd080151103068c150103068c150103068c150103068c150507018814010b068c150301d01384aa80150f0d1384aa8015080a1384aa8215107e02c4e1ecd080150e0c02c4e1ecd08015080b02c4e1ecd0821510181b117f0302cd981501032abc14020a61a29e1501f20302cd981501032abc14020906a2130e1d1e144b0902c4e1ecd080150c022af214090502c4e1ecd08215010302c4e1ecd08015080302cfa01505082af21401032af214010302cfa01503080f8a12040c1799a3988014020336a5d815011278140e2105d3157302068c133e0218130b0a29d7143c047914040705d215010205d215010305d215010305d2150104791401037914010605d215010402c4e1ecd0801504027f14010305ea15010605ea1501072acf140c0102cdfb151d5f601002d50e1b1508021b15070c03e01102db2616939015010316939015011a01ddbe8c1123b01f29d014012a1b1310021b13141e018814020302c4e285bfe01526c402068c150137058811441605d3150a0205d3150a191b140c5201d2fb14049c1010969015048e201215121a02bb90140f0a08a1c91412fb0c49c2f11512f40102bb9014050102bb9014070102bb901404011693bc1506091693bc1502071b15073716bce01403a30301e086d01503a8181693da15110703bdd2901503891718a6d0142a890e1693801411e506d61c140e071b141a01911b150a2108ecac8a1505aa04e31815101c0215041601150a01901799a39deb1404021799a39deb14030916938010120a1384aace120b0902c4e1ed9ee015490c27da151b0c02c4e1ecd18815020102c4e1ecd18815023504801308291799a398bc14120418141b0278152b041799a398bc140b0a001417091814071c01e0881302c0060190f1d01502b908311118b90453d61315030caa150e0401e4b3f89b130c070598f8140e0d1799a399881401041799a399881402061799a399881405011799a3998814020102c4e1ecd68c15040502c4e1ecd68c1502071384ade412188f2a24fbe9154e021799a39aa014030402bb831549021384aa9012070605d0130c0201e4b3f8bc130a0327be1403081799a39aa01405011799a39aa014020102c4e1ecdd9015050702c4e1ecdd9015010402c4e1ecdd9315020501e4b3f8bc1320231799a39aa014040502c4e1ecdd9015030102c4e1ecdd9015010702c4e1ecdd9015041a001315c81602bb8015020a02c0eb1502051799a3c0b114050228b114085302c4e1ecd09015020302c4e1ecd09015010610131598018c11cb9815040b0113082101ddbe83151e0202bb80130d02169380
        else
          if index < 32 then
            if index < 29 then
              if index < 28 then
                0x14602c1ae15014901150901aa02c89315040202c89315030b068c130e0301c5d0140c1e29d014050b29d014010502c890150104068c130409021501b403018812151629d014010329d014020402c89015010529d014010529d0140a0b29d014010329d014010302c89015010302c89015010202c89015010202c89015030102c89015010502c89015010302c89015030402c89015010302c890150117068c132f3029d014010902c89015010429d014030a29d014030729d014060102c890150812000f05d701020f01ca01071001d9031386f4e01513261698eb1305021699e3131b021386ee92153c02028813170701db15240701881202960406ab1302960206aa13029e021387cafa15018c0302dbf015029b0602dbf0150297100af49414180102dbe815029c0306aa13029c710690155f2f05eb130c0d02ea1401b102038414100a0cb6821404de016fcfc61504de141c1103a4190014314906a41370320ef5d81403b10e181363061813080217d715019b027914470105d315018c087814018702001429041813510218133803781401843405b49115570579142d0105d315520300142a041813150e018614032205d3152a2713d9901501ee0e28b813120528ac13070102c1aa14131516bacb15042605a0b6140e69068c123802181212190d15683101e0869214030116ed86150b0416ed8715020316ed8715024002b0110dd10507d0140194021b13019d0d021164280692150181091b130184051b130194171b13730101881401891705e81506027e14120205ec15060b7e14070105eb15091765fa1501611384aa80151b02018814010b01ddbf8814070101ddbe801406011384aa8015150201881409081384aa80151103068c150103068c150103068c150103068c15050f068c15030a020f01cb01071001da0302c4e1ef9ae015132601e4b3fdeb13050201e4b3fee3131b0202c4e1ef9492153c02028813170701db15260701881202960406ab1302960206aa13029e0202c4e1eff0fa15018d0302dbf015029b0602dbf01502970c06aa1302a1060af49414160102dbe815029c5f000f0496140690155e2a05eb130d1202ea1401b102038414100e0cb6821404da016fcfc61504da280014334906a41363161c1102ad1e0ef5d81403b011181344017814018e020014280418135c02181343037814018b311813290917d715540279140a0105d3155a0205b49115590879142d0105d315520300142a041813150e018614032205d3152a2813d9901501ed0d28b813120528ac13070102c1aa14131516bacb15047705a0b6140e18068c123802181212190d1568311799a5e09214030116ed86150b0416ed8715020316ed8715024002b01104d10507d0140194021b13019d0d021164280692150181091b130184051b130194171b1373
              else
                0x15010302c89015060702c89015010402c89015010502c89015010402c8901502201b1508021b150701e502bb8c15290705d013100227b014210902bb83151b27301102a40102bbfb120b02169cb013610c6fc81402c2051698e01306011698e013030101dde5ec14060701de9cf31402b20169f81402b1010784801502b80401811107fa0401a49a1315030a9a8a150e041698d3130c070a99e8140e0d01dde5c014010601dde5c014050101dde5c014070101dde5c01404011386e5bc1506081386e5bc15020803a41202ab0101debfc81401c42102ccb01207ad3302bef51201ff0104a21201fe011b801302b50271c8ab154e0201de98801403041b1549021389eee315020502bda012080116a09013270602132c2216a090130a03048614030801de988014050101de98801402011389eee01505071389eee015010801de98801405011389eee01508091389eee01503011389eee015010b01ddc3eb14040201ddc3eb14030905d010120a02bbce120b091384f8e015490c27da151b0c1384ab881502011384ab88150235048013082901ddbebc14120418141b0278152b0401ddbebc140b0a0014170918140724169384130b1f02bb8012482601ddc3e0142d0716938313322517b0c01303f10e01ddbe9014030501ddbe901404011384aabc15070f1b11019c0211881204850211891203fc01778b1304860502c0eb150302371313057e120b0105eb13150209ec901403f22305e913051228b814030402c18c15010428b814030402c18c15010202c18c15010428b814030902c18c15011f0696f014020536a5d81501030696f014010336a5d815010536a5d815010336a5d815010236a5d815011601c4f01303951a01c4f0130380010ca78014038117068c13050401ddbe8014060229d014040502c8901501061384aa80150e0229d014090a02c890150105068c1305010614130602c890150104068c131314068c13050702c89015010429d014010629d014030102c8901503070293d01302d201119d801402d201068c13050b29d014050702c89015010502c89015010429d014060802c8901501021384aa8215270302c89015010329d014070802c89015010202c89015010302c89015010829d014030102c89015080902c89015012e05d3140b3d02101c081b12611d28b815140d7e130a0105eb140e1328aa15010428b815013629d015010529d0150103068c14060829d015010329d015010329d015010d29d015010229d015010329d015022500140d0418131d180813531406e4153e105bb4e015310602eb1302b80110f91402fe4216d01401fb01019e801502be2a1b1102c60628ac1401a90102c1ad1501a91e02c0ec15270502c0d4152f091698eb132d0101dde6b114350201dde6b1144f0728b114660102c0f1157c2702c18c15
            else
              if index < 30 then
                0x15030102c890150123068c13232402c4e1ecd08015080229d014040302c4e1ecd08015060402c89015020429d014030102c4e1ecd0981511031799a3988014080102c4e1ef9890150e0102c4e1ecd080150d0302c4e1ecd08015040702c89015040502c89015010a16938010110201f2e81101b11002c5d5fa9d901501aa061799a3989b140905018791f78015019f020ac9f08415220a0015080102c4e1ecd18815070b1384aa831236087b15042f01e4b3f89013020305d01415021799a398bc1402010015150502c4e1ecd2a015010301e4b3f89013040517aae2d2901401930102c4e1ecd2a015020111bfba801401910201c09ef580150190021799a398bc14030402c4e1ecd2a015030102c4e1ecd2a015040102c4e1ecd2a015020402c4e1ecd2a01501081799a398bc140c0d02c584d0c18c15740122e3f0d015730202c4e1ecd2a015010e01ddbe80110a0b1799a39886140b0217a5cac69014304e1799a398901402051799a3989014010202c4e1ecd0bc15010502c4e1ecd0bc1501041799a3989014030402c4e1ecd0bc15030102c4e1ecd0bc15040102c4e1ecd0bc15020402c4e1ecd0bc15010602c4e1ecd0bc15021328b815121c28b815012e018813080601ddbe82142f011384aa80153402068c140401068c14020129d015030529d0150103068c140607068c14010429d015010329d0150104018813020329d01501047cc8150a031384aa80150d02068c14080929d01501090187db941479040ac9f08a157f01d702c4e1ecd08015150e02c4e1ecd08015030102c4e1ecd0801507121b1102f8032ba91403a80306130397137e123e0105eb1301824602c4e1ecd48315022a1ca01502a20a1ca01502941905e913040a02c0d615010d02c0d615010d05e9130e1602c0d615030b3014028c0928b814020501dde6b8141a0101ddbe801419011384aa8015200228b814080302c4f4f0fa801509031386eb8c1524011384aa8215240402c18c15010202c18c1502031386eb8c1515011384aa8015140228b81409081384aa8015070402c18c15030528b814020402c18c15052801ddbe83141f018e18131101781427021799a398f81405017a14300105d015390605d1152d1378140f24018812020101e4ca8b80130602068c13040529d014050129d014030129d014050102c89015050702c890150106169380134d02068c13030102c4e1ecd09815470402c89015020102c4e1ef9891153a0502c89015010502c89015010329d014060902c89015010329d014020602c89015010702c89015030402c89015010702c89015020100151b0301ddbe81142e011384aa83155102068c13050902c89015020502c89015010302c89015070b02c89015010629d014030a1384aa83152d0229d014030502c89015010502c89015010502c890
              else
                if index < 31 then
                  0xd06aa1501ac0b06aa1501af0c1a130d017e141a04371519037f1407017e14140105eb15190c05eb151101ac0188140203068c150104169380153602068c1501030188140304068c150102068c150301068c1501061693801527040188140a02139abd80150d0c068c150102068c150103068c150407068c150107068c1501040188140204068c15030c05d30901978f021b0f360f17aa8814010401e6d0bc150233068c1111121b150d021b150c0301e382e015010501e382e015012c01e4c2da851311900a73f8c4c01501f06c1b15054e1b1407121b15430702132b361a15010a01ca949915064c0fe2aa98141a30139bc78015430406aa12028d3a0014190d17d2a01501ce2601ddbe8314090202c0e814010816bba81501031384aa9015010605eb12173528b813060501ddbe80140a0202c18c1408010ba914018b0916bcd015030116bcd015010502c18c14080916bcd0150371169380130d3d16ed80150105068c12050a16ed80150106068c12090a29d013090d02c89014030116ed8015030516ed8015010601881160221384aa8015093f068c12060501ddbe8014230202c8901402031384aa83152202139b97821504011384aa8215030216ed8015020529d0130d0e02c89014060816ed8015010516ed8015070e138882c01205d20701e4d3f7831305d00253d61314030caa150d0401e4b3f89b130b0203fff01205c00122ba801305c4030598f814110602bb8015070a1799a399881401041799a3998814020302c4e1ecd68c1501051799a399881405011799a3998814020102c4e1ecd68c15040502c4e1ecd68c15020749901105c40104a7a01205ca0a19faa2901505ae0c7814030c1bd7e0901505960424fbe91544021799a3c1d114330127b114320102bb831541021384aa9012070605d0130c0201e4b3f8bc130a05038edbd01405ca061799a39aa01405011799a39aa01407011799a39aa014040102c4e1ecdd901507081799a39aa014010502c4e1ecdd9015010402c4e1ecdd9315020501e4b3f8bc13111002bb831518041799a39aa014041002c4e1ecdd9015040b0e0d05ae011b1101bf10028d14340328b814360228b814360928ac14220102c1aa15333d02c0d615010828b814020402c18c15010328b814020702c18c1501140f8a1206131799a39880140b0265fa1306051799a39880140a0236a5d81501030696f014050602c4e2a2f5d915030102c4e1ecd08115020136a5d815010236a5d81501060696f014030536a5d815023e05d0151e22018812191117a982d9801404fc0929d014010402c890150104068c130801001377040fe2aa9a157504068c13050929d014030502c8901503060188121112068c1305041799a3988014070229d014050602c89015030102c89015010629d014010429d014080902c890
                else
                  0x84adc214010301e4b48ca015020702bb8311171a01e4b4859015011405d314070a03c2da801502b10427b315071705d3120b1617acbfbad81002fa0b0bb4c192cefbd1c01507f11202bff61206af0406a211060701e5ebea15070301e5a1d315080201e5a1d315070c179ce8140106179ce814010701e5f68015010401e5f68015010401e5f68015011051968ddfe797c814078e010bb4c18ae2ec9fe815078f190198a4b4e01507dc12068c11090a0ab2b3881508bc0202c8901304031b150a0301e382e01501040c8feac01508b00101e382e015020804e3be83e3bd8d1306c20104e3be83e4869a1306c10151968ddfd3c0c01406cc0401881011120bb4c197a0bcdca01506af0301e382e015010429d012090c01e382e015010702c8901306030bb4c198bac9e2ca150cfe0601e382e015010501e382e015020401e382e015010a28c31406da064ff01406d40d1384afd015010801ddbef81403011384afd315040c27b311262702bb901206011693bc130a1f169383130a0c01ddbe901402011384aabc15030e51968e9eb5dd921401cb290bb4c192cffdc1c61501d51a0bb4c192cffb86c61501c30e1384bea015012021c81505be021693bc13040302bb83150a031384b79015010402d6801505b2011384b79015020902c6c886c1c211403c01881501231384aa8015042a1384aa801502220187dbda142f070ac9f3de1529250cd4fb14270171c789152d0501971301a40150821401a53e06e41401a0320bb4c198e4e2e3fa150cb62651968f87f9a4d8140ae80e27b61401065baeb015410302bbbc1501220bb4c198e4e2e3a0150be01d02bbbc15010b05d3130e1427c014020102bbbc1503290bb4c198e4e2e3fa150afe0c0bb4c19898d1bbd31509cb010bb4c198d1deb9ec1509c83916938315023916939013050101ddbebc14080101dff9bc14041f068c12050916ed8015011702bbbc120509138584801501081b1363027e1417077e14120105eb1516077e14110105eb151516491557064915520605e91502150f8a14040e65fa15020465fa15020365fa1503260188140203068c1501050188140105068c1501030188140709068c150102068c15010401881401030188140104068c1501030188140b0c068c150102068c150301068c1501050188140b0c068c150104068c150102068c150104068c150507068c150111068c15071e27c01501770bb4c18adc9ff58615311551968ddf90dca0142a0616938015042a16938015081f169383130c121384aabc15010c1b140801b1021210041b14250d7e1507211693801506020188150102018815011702bb8312151816939013020801ddbebc14010751968eb1afb194140b5815150209061201c4021b1301db3706aa1501b80805fb1501ae0106aa1501a21505fb1501ae04071222
          else
            if index < 34 then
              if index < 33 then
                0x92f8140186031389a2e81501810551968e8a9ee3f21427010bb4c18edcd2c0b41528020bb4c18eefd6eff2150198010bb4c18edcd2bfbc1527111384bea015011801ddc2c0146f0802bb901201810301ddc0a014018c0604e3be87d8f89b1301a40504e3be87d8ec9b130f0601ddc1b114740201ddc1b0147c011384bddb157c0401ddc0d1146e011384caec156e0251968e8bfbfbc614710251968e8bfbfbc61472030bb4c18eefd4bb8015701e1384b9fb1554052e941102802451968e8c928db01423010bb4c18ef1b1ebdb15231802bff412270916b09413211005d4151b067914170405d3156009181323061693bc1331057914090405d31559060bb4c18fc9e7c5e81501b10505d31551021693bc131f0218130a0601ddc2a914180301ddc0a714181b01ddc0a014010a0bb4c18fc9e7c5e8157f3601e4b4a2f81504111384b08c14010702bb9011071027b0131a021693bc120d0802bb9a14010402bb83141a0201ddc0a013020b1384b790140d0e01e4b4d28015010b51968e8880a7f21449031385a7d01401020bb4c18ec4c6c6861501eb021385a7d014010251968e8880d1da1401e8010bb4c18ec4c6c6861501e90802bbd2110b0c1e12018b011385a7d1140a0101e4bbdbd3151a021385a7d0141a081385a7d114040201e4bbdbd315140301e4bbdbd31512171696c212070602bb8013190201ddd2a01317090bb4c18ce09088ba15010f1385b3e81407021385b3e814020101e4bcb08015060201e4bcb08015070a01ddd2a01314040bb4c18ce08acf9e1572010bb4c18ce08ae094157e0c0bb4c18ce08acea61567010bb4c18ce08adf9c1574031385b3e814090a01e4bcb08015040201e4bcb0801501040bb4c18ce1edaafb156e010bb4c18ce08ffdc4156d0651968e8880a6d1145f0a7812081f27b3140b0e02bb9015010701e0869213080102bb82130701169386141b0201ddcb9013141216938614100101ddbe9b1512071385848014080101e4b9bce0150a0b01e4b9bce015010201e4b9bce015030101ddbe9915010301ddbe9915010c1385848014090b01e4b9bce015020101e4b9bce015020301e4b9bce015010501ddbebc15010416939014010201ddbebc15010416bac014080127b014070102bb80150e0216939014080702bb80150a0301ddbebc15010301ddbebc15040616939014070801ddbebc15010201ddbebc15010401ddbebc15050701ddbebc15010b01ddbebc15050d01dffee20d01bd01139ae58a0e05c40851968dcef2a0b01401fe0751968dcef1c9d91402b2010bb4c1899797d0c81502b30704e3be82a2fbd01302900202c6c7fed59d1102b701269ee889eab01202ca0401dffed20d07e30201dffee00d0d841402c6c7fffbc0115b01269ee8949cb612660701e4b48a981506091384adc214030513
              else
                0xd0140614018812020102c4e1ef8b80130c02068c130a1002c89015010602c89015040204e0f7bdb3be8215010627b01204d10102bb801307c5022687bd91b19814088405068c13040529d014040129d014020102c89015030502c89015010529d01402050deed99a1506980529d014020102c890150307068c130708068c13111329d014030c1693811404b20101ddbe841504b60202c89015010502c89015010402c89015010402c89015010302c89015010f02c89015010401ddbe8315088502068c13070a02c89015010729d014020302c89015010701ddbe841503f60102c89015010a29d014010529d0140f0d01ddbe9b1507cf0502c89015010d01ddbe821503c805068c136f1500131d5b068c13432601ddbe831506bc2002c89015010529d014020902c89015030529d014010202c89015010402c89015010302c89015010429d014030401ddbe81150190021693801401a8041693811401f00101ddbe841501f00129d014020602c89015020102c89015020602c89015020401ddbe831505ea0629d014010201ddbe8115700729d014070902c89015010602c89015010829d014081502c89015010401ddbe821501981f02c890150c10068c13050602c89015010602c8901501060deed9971504fd031693801405800529d014030e02bb801302ff0302c89015010c02c89015020801ddbe831504e30304e0f7bd8a819915190202c890150104068c13051002c89015010402c89015010829d014040902c89015010816938114110101ddbe8315380416bcd1145a0116938114590101ddbe8315690201ddbe831504ad0a02c890150104068c130506068c13111502c89015010c01ddbe8315048306068c131d1c01ddbe831503ed0402c89015030102c89015010302c89015010202c890150109068c130708068c130708068c13050629d014040129d014020102c89015030502c89015010a02c89015070a068c134d4e29d014030429d014020329d014021529d0140b0102c89015111b02c890150204021501f50529d014070101ddbe8215080116938114100602c89015010201ddbe82150b0102c89015020429d014030702c89015030502c89015091529d014040b29d014060d02c89015011429d014070902c89015010402c89015010302c89015010402c89015050602c89015010602c89015010902c89015050729d0140b0d02c89015010702c89015010302c89015030602c89015010502c89015010402c89015040502c89015030402c89015020302c89015010202c89015010502c89015050602c89015030402c89015010202c89015010b29d014090c02c89015011302c89015020902c89015010502c89015020702c890150a0c02c89015040602c89015010302c89015010c200f038c0101e69485a00f3f06169faa1301860101de
            else
              if index < 35 then
                0x13090105d3151b027914490105d31559021813290207ef9115540278145a1d18130d1f78142e077914080105d3152b0805d315243c05d1150b5a05d015070105d015095411fd1372011384b88e130cdb01b70015183816938014510101ddbe80155f0a01ddbe82156b1401ddbe8015420f01ddbe8215490501ddbe80153b0a01ddbe82153b1501ddbe8015100c01ddbe80150c212687bbf3c386141d0202bb8313530c16938914360a01ddbec0152e0601ddbee015100816939014350501ddbeda15330602bb83133402a7018d9188f6c0151d060aefb3a4e914042b018d9188f6c315170203150d02018d9188f6c5150b02031511040ac9f2ea121213018d9188f6c01510020aefb3a4e8140902018d9188f6c115031304e0f7bdb3be801560020fcc97981501a80301ddbe801501a6022687bbf3c380141d0201ddbe8115018105018d918982d81501057490c6ca130507018d918982d815010402bb8013690116938014018203018d918982d81501030fcc9798155b01018d918982d81501040aefb3a6f01406010aefb3a6f0140b17018d918982d8150104018d918982d81501080aefb3a6f01408090aefb3a6f014080d018d918982d815010301ddbe80151e08018d918982d81501090aefb3a6f014020601ddbe80153c03018d918982d8150107169380141c03018d918982d815010a018d918982d81502040aefb3a6f0140305018d918982d8150107018d918982d815010a018d918982d8150103018d918982d8150105018d918982d8150104018d918982d8150101d401ddbe8015023604e0f7bdb3be8015072850f0bfd5fe84f014019c040bafe6abbffeb8d815019b4400146f1801ddbe8015026b00150c1904e0f7bdb3be8015070301ddbe8015090501ddbe8615063905d315065805d115051c7814070205d1150c1605d315052c05d1150c5378140a06781407307814050b05d015042100154c1204e0f7bbd685d015050305d015040a02c4e1ecd0981314012687bbddb0f8141c01781401a50105d01501bd0c1813240118133301781468042687bbddb0f8140b01781424017a1401930105d01501ad0c04e0f7bbd685d115010405d115140105d11501890b7814580905d1157907191305017a1409057a14060d78143d4005d11506352687bbf3c3801404a60204e0f7bdb3be8015058e0104e0f7bdb3be801505920616938014099b0402c89015010729d014060a2687bbf3c3801406d70201ddbe801506e40202c18c1306ea0102bb801306e9011693801407830216938014099f0202c4e1ef8b801301940301ddbe831505d1021693811405e80202c89015010302c89015010302c890150106018812150701ddbe9b150993084e15290d29d014010402c89015010629d014020101ddbe8015098c0402c89015010502c89015010529
              else
                if index < 36 then
                  0x3a0201ddbe81150d0201ddbe8015370301ddbe81152c0501ddbe8015320601ddbe8115230516938014092c1b112ff601ee01ddc0a21206cc011384bd93130c880201811415fe030712169b02001116d301071217b40501ddc1a81230d60e1384bd9c1330ce231384bd9c1330b2011384b9fe131e943b11cb98132d141b140a101799a398e012128e2a4c1314ca030215163701ddc3d91514cd027b1414d00905e01514cb2401811414cf1e011408160c1214e14d01ddbe831504152687bbddb0c91405d76a0c1305e11f161313a34f01ddbef8150405781502111a1158017e1202932128ae14010b79152a9d077f1260017e1202c50105eb1306860201e4b5a3d81406bd1d1384b7961318c90101e4b4d29c141bed0504e0f7bbd8cce8152af1031799ade9fa15069a3728ae14100218142ad40228af1404012ab0142aa80102c0eb150e0302c0eb150c0201f1142aa2017b152acf0528d8142ac50502c2c0152ac50305eb1305de200ba615279b2601e4b4d4a61417c70f1384b7cf131bab0d011503c55202e81427e93d01f61526a83b04e0f7bbd68482150101c8311325af01001302b47b02d2b91526e11704e0f7bbd8d2b91525de1c0015160305fa1325e7231799b391901524d9042ba81426990f1799b391901524c80702c0d615062502c0d61501100013760328aa14010302c0d615010405e913071802c0d6150a1702c0d615060202c0d715023128aa14014c05e913163102c0d615010415c9ea849915192302c0d61501102687bbf3ebb8142b012687bbf3c380142a0428b814030501dfff8c1501aa0101ddbe801501a90102c18c15010402c18c15020528b814030428b814050602c18c15010202c18c15010416938014018b0116bbb81401c7011693801401c60101ddbe801501e80228b814353702c18c15010402c18c15010202c18c15030402c18c15080b02c18c15010202c18c15020402c18c15030102c18c15010402c18c15060702c18c150b0c02c18c15080902c18c15030702c18c15020528b814020801ddbe8015600228b814060702c18c15010528b814050b28b814302901ddbe8215030601ddbe8015280202c18c15010302c18c15040102c18c15010502c18c15050602c18c15050802c18c150f1102c18c15103406120c057b1419527c140c03181321047b141f137b14154301ddbe8315040d191308017b14200219130d097b141e02bc7814051a06120b027b14196805d015070305d015090205d11505111813690619133b017b146a0206121e130612152d7b14327105d315060405d315047108d015018901ae05d015060205d0151f0205d015170c05d0150c018701ddbe8015310216938014190601ddbe80152e0f169380140c497cc914181605d0150a0105d0151101e405d91526120385123b2b05dc1501821118
                else
                  0x30e91d02dbe81530d4300ca9e81530af1f06aa13309d0f06aa133094021a110feb0128d8142f8c13021406140aefb3f5e8143bcf01018d918e85e9153bd5027f120fe70702d6871516f6052bf0142ffa0301ddbe8315050a018d9186bad1153ae2035014082c018a120fb101069c130fcd0a02d1cf1510d4091799a39884121ca00102c4e1ecd08c131db11102c3bb152dfb0228f1142dca0302c3bb152e8d0202c3bb152dd00702c3bd152dc50202c3bd152dda0306aa132edb012bf0142fbc0b09edf3152fd5022687bbded6d41417df0202c4e1ecd683130ad4090188122fd2021384bcf8131a88071799aba4841542af0102dbe8152fd4221b15052302c4e1ecd6aa1303b11101ddbe8915081b0182122f8d0106aa132fc9134ff81414f84311cb981106d8232ac0141493032af8142f846906aa132e94012bf0142eb40406aa132fe40402dbe8152fe1020bafe5e5f2d087b8153cb91e22e89114070a16938214011a01e4b4d28014010d01e4b4d28014180201e4b4d2811403011799a8dce315160301e4b4d2811407011799a8dce31513071799a8dce31510251384aa80100f950101e4b3f880110fe8071799a399801206ef0f02c4e1ecd6891307a5072687bbddd9c81407a30e2687bbddd9e014079d187490c0be1335ce0b7490c6ca1336d01629a8140c90050683130c920129a9140c931229a61415d20201841217950106831319c1021b112eba010188122fbe0606aa132fc72d06aa132fb11a06aa132fac1e028c1404832d2bf0142efd1b2bf0142eec1b2bf0142ede0301ddbe8315053804e0f7bbd8d29d1518ed0206aa132e82012bf0142ec40606aa132eca022bf0142ecd0b02dbe8152ec41b28f11429f00302c3bb1529f6022bf0142eb8050be11310a01302c4b41529d4032af8142e960102dbe8152ea10e04e0f7bbd681991538ca07068c132ea80206aa132ed01002dbe8152ec32d02d5a1152eb4031799a8ddf9151e96101384b7981329aa0101e4b4d2a11429af030188122dc30206aa132ead071384c2f91312fe0101e4b5a3d91413876702c98b152cd4052a81142cee2f04e0f7bbd68bc8151cca0b2687bbddb3e8141cce5c02c4e1ecd089130e9a100015761302c4e1ecd68d13090c02c1cd1526de2d04e0f7bbd8d48a15311704e0f7bbd69ce11527f11d01ddbe831505087e1202a80105ec1302ad027490c68f132dfb05018d9188f6c9152e810337150a170aefb3f5e8142fb501018d918e85e8152fba2700153f5d2baf140685152687bbddb0d0140efd3e01801223ff0105fa1324ef010692132a86012bf0142b880427b312121f06102bd71071c8ab112c810108ecb380122dae021b112fd234028c15356f16938314091e2687bbddd8f01430d201fb01ddbe80153e02169380141d02169380140f0101ddbe8015
    else
      if index < 56 then
        if index < 46 then
          if index < 41 then
            if index < 39 then
              if index < 38 then
                0x1401bd01179b91c9c21508d42027b3150d2001ddbfd8120d8e011384b3b4130d95081384b3c213198d0701e4cbda801462eb01179b8dbed01562ef051799a6f18015259e1e05d014120405d21414220bb4c6f4c8feead215019405179b8bfac01504b10750f0baa8eaf8f1141fe80c0bafe5e5f590d991151fe2018201ddbfda1217b94c50f0baa9e5ffa1141eaf160bafe5e681f7d984151eaa0103919180154da8030fe1fc80154da0020fe1fc80154da36d50f0bc8cfde8e21410c00e01ca8db0144cea010fe1fc80154ceb0611ca80134bd73e01ca949915020b04e3c28984829813480804e3c2898482991304050bb4c6ddadf583d61501060115063050f0baa8c9abd31444022687bbddb08014284b0bafe5e5f29f83e01505060bafe5e5f29f83e015020c5196c1e4a6e7e81401c20250f0baa8c9b7e81403f30650f0baa8c9b7e81402960a04e0fda797b4a01302a9022687fac5a4da1202800104e0fda797b4a013029c0a04e0fda797b4a01301ca0104e0fda797b4a01301f90150f0baa8c9b7e91402a20c50f0baa8c9b7e81403d90201c0a1e3e914038f1b0bafe5e5f29fd8831503c9040bafe5e5f29fd8831503c70250f0baa8c9b7e914019e030bafe5e5f29fd8831503c50350f0baa8c9b7e9140199010bafe5e5f29fd884150199100bafe5e5f29fd8831503b40350f0baa8c9b7e914018b060bafe5e5f29fd8831503b30650f0baa8c9b7e9147c080bafe5e5f29fd8831503a3080bafe5e5f29fd8831503a30b50f0baa8c9b7e9146e080bafe5e5f29fd883150398370bafe5e5f29fd88415361b04e0fda797b4a013611904e0f7cbb7fc80154adf040bafe5e5f29fd8831502bd1304e0fda797b4a01359019901e4b4bca01410b9210bafe5e5f29fd883150192410bafe5e680a3a2d91547f3240bafe5e5f599e2d91548ae010e84be801548c32311bfba861548f50511bfba801548e41202c4e1ecd5d6130cbf0301e4b3f8981104cc081799a398fc1210bf0306102dcf0230112dee0101f0122df90201e4b3f8981104c7021384aa861006ba011799a398fa120c950102c4e1ecd5d6130cad2f1384aa861009fa0101e4b3f899110a821c1799a398fa12108b0102c4e1ecd5d91310b20406102fd7181693831408022687bbddd8a814010a2687bbddd8a814010504e0f7bbd8c0d015011b1799a398801218940102c4e1ecd0841318b10204e0f7bdb3c0fa1518fd0204e0f7bbd8c0d3151d0705ec1318a61e020f1ebc0406aa1331b21506921331a1012bf11431a30c1799a39a88122c8e010bc0131a840f2a8114318b0102dbec15318d1b018812318f0f02dbe81531893001a4a01505011799ab9fa41546940902dbe81530ed481693831405090aefb3cfb0143dae0502cbf91512de1506aa1331843106aa1330f40e02d69815
              else
                0x1307ec0704e0fda799efb2130bef035196c1e4bd82801407d81705d3115a1601ddc4aa15131126889ce9ba901402fe1101ddc48c1501030bafe5e2a9e0d9b1155eda0201ddc48c150103098afeaffe1502fb2101f388150407098afeaf89142fe401098afffb80145bbe0175f7eaee89155bbe091695a014091801ddcb901501071695a014010501ddcb9015012002c4f4f1828013118e0101e4b4ad801417d90f1384b3921305b80304e3c28986cc801307980a50f0baa8e0a7851413f9010bafe5e5f2b9f4ac1560a80c0bafe5e5f482e7c91513ee0d1384b395130a860202c4f4f184a213058a012689a091ea9814058a0f01e4b4b3e21410e1010bafe5e5f485cfd51519ce051384aaf8101b0105d01101d70e01e4b3fdd0115f0127b01201860c618ca1d41359c201098affd7bc1459c60202c4e1ef8b8613040a04e0f7bdb3bef915060c2687bbf3c39814090b2687bbf3c39814040104e0f7bdb3bef815040d05d1110c0127b31201f70c27b31201fb1902bb8f132a011693c014351350f0bdf1b1cdc0140595051915052a0bafe5e2a9cd81d0155cec0101ddc1c21501020bafe5fef1daf1a8155cf4010bafe5e7d8b094d0155cf30650f0be84b6a1df140dbe33098afffb891458a00175f7eaeea81558a20650f0bdf1b2ad981404c7120bafe694a4ee9498150df5681693bc140b17098afeb081142bbf0175f7ddfbb0152bc00175f7ed8cf9155797021693bc14060150f0bdf1b2cef91403ae0e01ddc0a015050704e0f7bbd6a7b015080204e0f7bbd6a7b015070304e0f7bbd6a7b015081e02c4e1ecd5d01305db2750b215714402c4e1f99eb01315f3015014044a02c4f4f3bad91312940b2689a0a8f396140be64a11cb981410140215030a02c4f4f3c9b0130b970101e4cb95a81411d90a019a998a9414390d1693aa111db32e4812098b1602c4f4f3c9b013089a0150f0baa8c99dc81409e80404e0fda797afe01309ec0a50f0baa8c99dc81409fe032687fac5a3ca120a9e1104e0fdba9e9ab01307f7022687fac5a3ca120a9a0804e0fdba9e9ab71310ea1901e4b59ec41467e430138780961309cf200bafe5e5f2a3f4801508c24c0bb4c6ddadf3b6f2150b4c2687fac5a39a1207b7012687fac5a3b21208e90104e0fda797afe0130ae20409c8113ed82d01e4b3f880112c97020214091b0cd594143a019c001307d20d50f0bc8cfdbef11417970950f0bc8cfdd7f2142bd01a179b93dd801505e30450f0bc8cfdd7ea144083010bafe5fd8bc5aec2154085050bafe5fd8bc3e9c11517820e05d3140920031332d86805c39bbe97157e2313e5b68c9815100e0fe1fc81153d9d0b179b91c680157f10179b91c9c2150aba1c0ac9c283153be32111bfba80153ca044179b80d7c4121abb6401e4cbf1b21402a31150f0bc8d93c3c2
            else
              if index < 40 then
                0x15050601ddbe9015020401ddbe9015020701ddbe9015010501ddbe9015010201ddbe9015010401ddbe9015010401ddbe9015030501ddbe90150c101799aafbd015011c02bb801313091799aafbd315020701e4b4f5d014010901e4cb88d114040116938114030101ddbe8215030101e4b4f5d01401031799aafbd01501241799aafbd31504021799aafbd315031d01e4b4f5d01401121693d2110d0e01e4b4f5d0142b191799aafbd3151a051799aafbd315191e1693d211515201e4b4f5d0143a0201e4b4f5d0143e0201ddc18c1218011384bc98132b0801e4b4f5d114140101e4b4f5d11418041799aafbd315380605e81443ad057e134990051799aafbd31532051799aafbd315300a1384bdf61348fc0b01ad9dadb01463b501109ccdee801563b62002c4e1ef8b801333011693801402a90201ddc1c2120c0504e18ed6df8e8315030602c4e1ef8b801308021384bea013060101e4b5d2b91408072687bbf3c3811401082687bbf3c38114010504e0f7bdb3be8215010527b012730102bb801301d20605cea4d08115649f031384bea013060701e4b581e814010201e4b581e81402071799abd08015010501b1c69814450101e4b581e81401051799abd08015010401e4b581e81401041799abd08015010301e4b581e814080413e5b5de801563a60a01e4b581e81401041799abd0801501031799abd0801501031799abd0801501021799abd080150106169380141d020215020650f0bc8cfedbe01403f80101e4b581e81402041799abd08015030501ddbe831502800301e4b581e814010a1799abd08015010502bb80136c0250f0baa8cabcb01403da010bafe5e5f2a890801506d9021384bea01304071799abd08015010301e4b581e81407081799abd0801502011799abd0801503081384bea0132314001577010015080f01e4b581e814020301e4b581e814020701e4b581e81404011799abd08015070401156601011566031799abd0801501041799abd0801501090014018c020015018b02021501890501e4b581e814050201ddbe82150501179b898e82150c0101ddbe82150d021799abd080150102179b898e82150a0101ddbe821509021799abd080150b1501e4b581e814040101e4b581e81406081799abd08015020501e4b581e81418191799abd0801501031799abd0801504011799abd08015050a1799abd0801501021799abd0801502051799abd0801501021799abd0801501031799abd080150f111799abd0801501021799abd0801501031799abd0801504051799abd08015010d0bafe5fd8bd09e801504e6011799abd08015070e01dde5b0121a882204e0fdba9bdda01339bb112687fca2e2a8124dfc0104e0fdba9bdab81324e30327b3141b0227b3141a2c1385b3e80e09820101e4bcb0800f12c80d04e3c28986bfb5
              else
                0x2687fac5a1801210b30f02c89013030116ed801408070e15060501e382e015010e1384c4a01303870101e4b5b7a01403880413e5b4e2a01518830805d00e03980127b00f07df1a1693c814240650f0bc8cfe8c98140efd0f16938314130201ddbe9015121401ddbe9015010301ddbe9015011504e0f7bbd683c21504ac1304e0fdba9be5801305f60304e0fda797bb801315890e2687bbddb2e91402f20e0bb4c6ddadf7eda21559ce0216939014260d16939014150b04e0fdba9bf0a01314d30c01b1c694140d2a01ddc3eb15040201ddc3eb1503061b131114068c15012305d315041502c4e1ecd0fb1302d71202c4e1ecd3f213038e1704e3c29c88afc01307810204e3c28983fee01306ff0550f0baa8c990f8140e800b01f38715041601ddcb9015020101ddcb9015020701c0a1b0801440d50101c4f01504bd0b2411059b021384b793131f021693d0110597011799a8dcfb15050e1b15051501e4b4d29014010401e4b4d29014020701e4b4d2901405061799a8dd9c1501021799a8dd9c1501021799a8dd9c1501031799a8dd9c15030702bb8f1005c3011693c01107f4120188130209068c1406020fe2aa9815070629d01501077b1334050cd3e5fe831557b90927c815130400140812019a9984a81457bf010eb899fbd01557bf22128181e6801557ac05018794d9b01456fb010cd3e5fe801556fb0327ec15010327ec1501071384bd901308f5090bafe5e5f29fd4a4155396010bafe5e5f3fd92bc1551f60c01f8152e130215040a0e8b13720a0cd3e5fe881556f40a0cd3e5fe901556ef3e181221027b132210019a9984a81456ca010eb899fbd01556ca067b13270f128181e6801556c6037c1302ea1927ec15010327ec15010327ec15010227ec15011201e4b3fdd011250127b0123e0305d314070201ad9dadb41468a80f27b312601502bb8f13190150f0bc8cfe8cb21402f01950f0baa8c9b8c21402d7061693d21402070bafe5e5f29fdbc21509cf1527b3150c0201c0a1d7b01467fc04128181e6811567fa0c27b0151b0505d014111013e5b5de801567ea0213e5b5de801567e5321c15482a781344c83f019a9983b01466ef010eb899f6801566f03127b012360204e3c29c88c0c4130a9a0c1693831401c90227b012300204e3c2898490f4130a8a0150f0baa8ca93d8140d8f080115041d0214030b0bafe5fd8bc9e7d2152b0101ddbe87152a0201ddbe86153d07169382140a015196c3c8dbcdbb14210116938214200301ddbe861537040bb4c6ddae80a98c152f0201ddbe871501030bb4c6f4c79fe7d215150101ddbe871514020bb4c6f4c7a0dde41526140bafe5fd8bcaddab1506e1090bb4c6ddadfb85941509030bafe5e5f2a584db1506d70301ddbe86150c5d50f0bc8cfedab8140bc41b01ddbe9015010401ddbe90
          else
            if index < 43 then
              if index < 42 then
                0x1b8c015019f1300132fab0a0bb4c6ddafdca2c51514a04f01c0a1de981412110215060e0c114ba60101ddc08e1266c60e181204af0203e0134bb21201ddc09012018dba131384b6b613018dad0101d3a688881404d00113e5b68bbc1504d00f01ddbebc15013401c0a1de98140636001215e7061b131213001415e503068c15011e78140d2305d31505019f13e5b68c9815040e06120f067b14174f2687bbdecdd21440d20f78146a0d181346030aefb2dab0150c0605d3155d1c1813271705d315360901bbc3cdcaf21565a037020f46f90301ddc0891270ca011384b69b135aa4061384b69c1370cb0101e4b4ccc0145aa50402a91365f1121693b8115bef0101ddc091125c9b057493ad968015158a05098afedce0146c8002098afedce0146c881a1384b6b0135bc20101e4b4c288144794161384b69b136ffc0201ddbfde1247a31704e18ed585e9f21545a2031384b3d01347b00102c4f4f183c2130281052689a091eab9140288032689a0c08991143ec50301e4b4a68d1428cd1a1384b1a2132a86121693b9116fd70101ddbfe11247aa0304e1edb3b293b815054401f38812120104e0fda797ba8513018ea92e01c0a1de981409300013078a342687bbded184145ac817001304f4247b140a5e04e0f7bbe087921559b1190e141c2902bb8313060250f0bdf1b1bbc0141df21108f7fab9ae1410ac0175f9be9fa115679d02098afedce91467a1034f13250971c7fe113a94027493ad96b01510a40275f7e0e1c01567960303fc141a0175f7e0e4c51567ae0417a28fcce4124abf0202c5c2f8ec95134ac607098afea2b2143a860104e1edb3bbeda2154ac516098affaec31467b10706150a02618c9cca13678604098affaef414678d0175f7e5eae81567970475f7e5eae81567992703fc147d01942687fe96b4a5122aaa0104e0fdcefdcb80132aae370bafe696899ce998152ad4320bafe694a4e8f199152b8d18001501b31b0115632c1384b0f01340801d0015530300154c04019a9996a813548c7d0386135cf564169380140392061693801403900202bb80133e0116938014039b0202bb801301a60202bb80133d0f1693801403b102169381142e0301ddbe8215660601ddbe831503b8031693801403cf0202bb8013018a0201ddc3d0155a051693801403d10301ddbe831503d5091693801403d21901ddbe831503be0e01ddbe831503b60d01ddbe831503b02002bb9813050250f0baa8c986af1410f70450f0baa8c986ba1410eb020bafe5e5f29cd5b41510f20502bb80134b270bafe5e5f484fbe11515c62501ddbe8215260301ddbe8215080101ddbe8215230f01ddbe8215151001ddbe8215085104e3c289848096134b9c015196c1e4a6ca92144c92040bafe5e5f2a6ee921554b92301ddbe831501d601e601e5a1d3150412
              else
                0xe4bcb0820f45e3011799edf8991046af21041140951b0dd015158c061debee145da70702b8c7a7155d9f0f02c4e7cef4da1138d10250f0baa8ca88b91446c0010bafe5e5f2a5d5841546c1172687fac5a5c01238c90201ddbee0125db0051384aed8135daf0204e0fda797acf813469b0604e0fda797bb801346b61202c4f4f0fa831308820f1384afd3130186a10101e4b499e0145da2251fff8714179c0702b68a9c1517960a0bafe5fd8da0b1c21551b30402c4e7cef4da11388a050bafe5fd8da0b1c41552840404e0fdba9bdd9d1301a2e20304e3c28983f5e0133e9d3d04e3c2898481f11311ce0302c6cc82eccf113e940a17acf2a2a4103ebd0702c6cc82eca4116df00d269f93e9df801264a40104e3c2898e94be1364a6160bb4c6ddadf5cbe0153dcc020bb4c6ddadf5c7f9153dcc09269f93e8bcb4123ddb050214042d0bb4c6ddadf5c9c0153dd9025196c1e4a6e5c0143deb03269f93e8bda81271dd4a27b115020a02c4e7cef4d21144e2012687fac5a4c21246850a02c6cc82f1ee1135940104e3c28986c8eb1341a7015196c1e4bdd6e81441ad0908f7fb9cc01422c8042689a091d2f214081e1b130e021b130e10098afe8e801503d403618c85b01403e701098afe8e801503e71f01e5a5c0901156870371c8ab117eab2f1b1419230e1001962201c0a1de98140d0b04e18ed588c2b0150185af1304e18ed4fcf1801552c8121b140a2401f01501e31f0612018b081b13018a02021149160188140188201b1301861605ec151c2d05e91501061799a398b612708d0102c4e1ecd2881371d6560188140104068c1501030188140206068c150105018814080b01881407090188140104068c1507210bafe5e5f482e6c21541e6050fe2aa98130b0a0615060b269f93e8e4f01230a40801e4ca8be0110eda1d18130d237b14290e7b14210d13e5b68c9815072505d0115f0278101b0202bb8913070227b31274030bafe5e5f3fd9a8e1548f70302bb8a130184011693da1401951527b01502095196c1e4bcf08d142797021698e91413010bafe5fd8da3f38f152e870a0bafe5e5f2a08893152beb070bb4c6ddafd3c6d2152785020bafe5e5f3fdc6ad152df47502bb90130d1213e5b68c9815260101ddc0a015010201ddc0a015010502bb9013010602bb901306011693bc140c1013e5b68c98150a1902bb83130a761799a398831267ba0901ddbe8015055001ddbe8115041478133b0605d31438027913162705d314260127c015260527ba1522370bb4c6f4c798a8c215208c025196c3c8f180b1142385150ac9ef95150f1f04e3c289848399136bec0f02a31505c21801c0a1de98140922001317a6030bb4c6ddadf2c496151f8a2004e0fda797b98d130197e606781302b704181202c6067c1305c918001117a0161ae214019f01
            else
              if index < 44 then
                0x240105d41147a70602c4e1ee94f0134bfb0b0bafe5e5f29fbae0150180d31302c4e7a093bc110b0c2687f6f494a012020104e0fcffb19b9013110202c4e1eec38a1302042687bbecc09c14020304e0f7bcdddba81501090bafe5b5dba2bce015011927b314040802c4e7a093bc11460d0bafe5b5dba2bcf81501eb3a02c4e7a093bc11060b04e0fcffb19b9013040f2687f6f494a012090a04e0fcffb19b9013040b50f0b6ccdcee8014030150f0b6ccdcee801405010bafe5b5dba2bce015051104e0fcffb19b9013112a02c4e7a093bc11050102c4e7e587ec114ead012687fca2e3c0124ed4012687fca2e3a21257f10104e0fdba9be5801358990202c4e1ecd5d01301dc1404e0f7bbd8bb811502cf0903bafcc01547cd0d04e0f7bf90fcd81547930204e0f7bf90fcd8154797081da81401ad0505d01303840a05d0130382022687bbddb0801403850f27b11402ff0727b01404993227b01403f7019f001301d80427b11401e10402c0eb1502e74607a6d6c3e91502ac0407a6d6c3e91502a90402bb831502a6032ca6821444c70103bafc891544c7042ca6831444d2010bafe694a6cbd8991558c20103bafc891544d1035196c5ada5e4d9144bcf010bb4c78be2a289a4154bd00702bb831502930905d2130b0205d013361227b1142c2127be1406300bafe5b5dbc9cb8915458a01c601ddbf99122cdc0104e0fda799e1e9133d90041693a1112d82031386e580102eee0302bb891031f604000f2ddd0601981430800501e4b581f81432f50800102f9a0c1384b6c81335ef0f1386e586102d810302c4f4f18090130b0301e4ca8b98112da80c2689a091d2f21402042689a091d2f21407012689a091d2f214020104e18ed4fbe7a015060304e18ed4fbe7a015050a1386e592102ebc0102c4f4f18eb2132ed70227b31504177813210678131f0605d1141e2027b215021a01e4b582c2142ba2010bafe5e5f3fd99c2153bd5041384beb2132bc30101e4b582b4142bc70101e4b582b1142bcc011799abd2f8152bce0401dde5b20f2cc00127b20f30e60102bb871031b6021386e592102dcc0101e4ca8bc8112dfc02179b80d985122e8c0902c4f4f18eb2132ddc012689a092b2c2142e95031693c81130ed020212231e1384bdf31331a60101e4b580811431c40306140b021b150a021b150b0201e4b581f81431920a1799abd0c015319b0c5196c1e4bccdb0144cd3162689a091c3801415fe0927b3120a0f1693bc14010c01ddbebc15011a16c01301fd0309ec8a1501fb0901ddbe801512191384aa891354a4082689a091a8c0144cd10350f0baa8e0a6d814588d0a04e18ed4fbd39015018df15605d313120205d3131401eb01ddbe8015131a01dde5b40f04910304e0fdba9ea0891353930402c4e7cef4da1139ab03139bc6e80e40810201
              else
                if index < 45 then
                  0x1728000f019f0104e0fda3dcaae3131f880204e0fda797a6e31325b60202bb8614110402bb8714050116939b150f0816939b15080e04e0fda3dcd290131ee90104e0fda8f4e4e013259816181509031815170218150506181506211e1203b40202bb8314100202bb83140f0216938615074303e01112870102c4e8bdd3de1101828f5b02c4e1ecd1a813651327b013211816938315182201e4b3f882111e01061201cc0202c4e1ecd080135b10021101821d04e0f7bbd685e81501060712211505f61536041b1301cb0601ab1301c90107d01401cd021b1301dc0f1c911210eb0150f0c58397ebb01401cef8180d140f161c90120f9c012687fbb482ac126ba5050ee2aa1410bb027e140e0105eb15110201c4f41310bd030bafe6f18bd7e7b41501cec1020ee298140f8b0b0184f3d81510ac2c1b15042716938015130202bb80140c021693811504011693811505200f8a14020c0293d6130e832804e0f7bbec938015080204e0f7bbec93801507041693801509111385a7d00e09e902139bbad00e038e0101e4bbdbd00f04880750f0b6ccdcdc981402ad0d0bafe5b5dba1c1801502a423269f9097ab9012019b0a0bafe5b5dba1c1801501d11050f0b6ccdcd0f91401bf010bafe5b5dba1c1841501c40e0bafe5b5dba194801501d3030bafe5b5dba194821501d01605d01504090bb4c6ad96f5dab015520f02c4e7e587c01167a63401e4bbdbd30f0bdd241799e8daf0100bf56002c4e7a093da110cdc630bb4c6ad96f8bd9c1501020bb4c6ad96f8bd9c15010502c4e7a093c01102881427b315060227b315050b0011681307a6b3add81464bb0e18b5b2801363b32450f0bb9ae4f6a0140186c4062687bbddb0bc14011207a6b3add81463ee2b181501836009120aa10927b31502cb0305d01402c50127b31502c81005d01401c009781301c00d05d11401b90504e0fcffb1a2a013020f2687f6f495c21201930104e0fcffb1a2a01301d440001301820650f0b6ccdd9de91401030bafe5b5dba5b0821501020bafe5b5dba5b08215012c201308f01c04e0fcffb1a2a0134b4c50f0b6ccdd9de814010250f0b6ccdd9de81401442e941507c1510615066d02c4e7e587c0115fd5331799a3bfb0124db14b5baefd115df901078ec9c6125ea90202c4e7e587da1155ce0102c4e7e587d8115ee1012687fca2e2c2125ef61001eca4134fed018e04801405413614120136141301028815130704e0fcffb1ac801307870204e0fcffb1ac801307e613791507257815072a01f3911301a813071404011b150d041b150b1e04e0f7bbd68080156c2500122e701a14120106151f050214152005d3131422781214042687bbddd7b214010427b3142b030bafe5fd8bcba880155a961002bb8615051978150c0402bb9015030402bb9015030b1799e8daf010
                else
                  0xbbff1401031698ea1501021698ea15010d1b1303dc0201f38e120b0101c6a0e01512c17a50f0c5838181fa1465822b05e915012813cab81411db051486991302990201b48198140298018e5196c5ad8dd9f21442c8050bb4c78be0b4a2a21542c52c04e3c3a1a6d6de13019fdf6d1799a39880151f0201881404010188140201068c150305068c15010301e4b3f988140b0101e4b3f880140a011799a398801519020188140e0d1799a39880150f03068c150102068c150301068c150105068c1504090188140204018814030601881404021799a39882152905068c150104068c150405068c150311068c150c1301ddd0980d1f2950f0b6ccdc97c214131e1b130e021b130e1d16968c0c0291421c9013700d27b31405461fc01229bd2c01e4b3f9b41116de011799a39ff51216e1072687bbe380e61416d90204e0f7bccd86901516a122018daec4152a972501ddd0980d3e1f16c0c01428982b50f0b6ccdc94831405152687f6f492801202011b14090750f0b6ccdc948014020a1799e8dae01014150315470d1799e8dae01006072687f6f492801203040d1201be0902c4e7a0938011090a02c4e7a09380110e0d04e3c2af8cc480133a820650f0b6ccdc94801402010bafe5b5db9cf88015020e2687f6f4928012020104e0fcffb18e80130b0c0c1302850f1799e8dae0100b0102c4e7a093801115010211018d06018a14018b0707124c061b1301b8021799e8dae010170102c4e7a0938011031c04e0fcffb18e8013040950f0b6ccdc94801402010bafe5b5db9cf88015020802c4e7a093801105012687f6f4928012141c2687f6f4928012021650f0b6ccdc94801401090bafe5b5db9cf8801501041b1301900202c4e7a09380110d0e2687f6f4928012030c2687f6f4928012020104e0fcffb18e80130a040e1407132687f6f49280120a0104e0fcffb18e8013121304e0fcffb18e801302011b1505040bafe5b5db9cf88015010404e0fcffb18e80130a0150f0b6ccdc948014010504e0fcffb18e80130b0c50f0b6ccdc948014011e50f0b6ccdc948014030150f0b6ccdc94801409010bafe5b5db9cf88015090e04e0fcffb18e8013020150f0b6ccdc948014040a018814010401881402030188140304068c1501030188140204018814020401881409010188140501068c15090d068c15020902bbd20b089001021035022bf01571090692146c012bf0156c0f2bf015620607d01362021b126b137e13130b2687f6f4a9e21209ca0d50f0b6cce8f2a81409bc0b28b815010328b81502252687f6e092d01406ba0b05c291a8801506c02929d015010729d015010329d015010829d015021030100f9a0101f0110fbe020c0f5de00102c4e1ecd1901304ae031b1338210188141d0a50f0b6cceaf9c8144afb081799a398b61204dc0e03e414
        else
          if index < 51 then
            if index < 48 then
              if index < 47 then
                0x54c30f00101da63e1b14151c018815010601c012411e27cb14040d7b12192202bda015011f08b880144597041e131be43402c6cc85a7b0115ef81d5196c8f5f6f6c4146dde1901e4b3f8801406180e12201f061437041b1534060213256a16938311043113d2b1e28a14490401e4b3f8da144b411799a39cc0152434000d19d3170011622e0eb89a9db1140a840401bbc3c7ee84150a8202bd299aa4ff841508ca010115060b1da6150d291799a495d315040850f0baa8c8ae80143ccf041384adc213030e01e4b48ca01403051799a4a1e815010702c4e7cef480113cba012687fac5a5f9123cbc012687fadbb480123cb70601e4b485901407081799a3f2801501031799a3f28015010950f0babbcef2b6143ca00201e4b485901403011799a3f2801503071799a3f2801503011799a3f28015030b01e4b485a8140d0a069c1446012aa815482801c0a1ddfc1365011384aac81301ba0320d0146d0101e09a1501831e048a1302ab160615080c01d2db85eac2150189cc040db4aa142c90021384aa83136d121384aa831364050cd3e6b2a814060e1799a398bc155747179acc8db0152ba40f53d615210b01e4b3f89014010501e4b3f89014060101e4b3f89014090101e4b3f890140b0101e4b3f8901408011799a398bc150b0c01e4b3f8901402031799a398bc1501061799a398bc150208001102bd021799ee9fc01046d34402c6ccaf92e01154ea5202818fb1e497154f0905d315640f05d315580e05d41522117914250105d3153c0f0298a8d581e615081e05d3151e660ca780841502f60c1b13370201f2ea12038c077e14090105eb150b020f8f861303850b491530044815280305e915020e0f8a14020c1485801302eb040ac9c2fe1502da0501b3fab01402e4010ac9c2fe1502dc0a1693801520020188140104169380151606169380151105068c150106068c150102068c15010e04e0fde0a4a2f91337970150f0bfd5e6a6b014379a0416938311040504e0fde0a4a2f91337960150f0bfd5e6a6b01437997c0713310a1b143b010188153b151b142d010188152d06018215283201881501020188150102018815010801e4bda6900f40ff0202c4e891ad891142832402120d02001516031b142127169380150702018815010c018a15028e0904e3c2af8cc4f81349cd0c148699130f0101b481981414020bb4c78be0b3f7b01549c80e01b4819814061a0d1203bd06061506490bb4c6e9ecdab2c0150197fb2002c6ccaf928011469152018a150d0b1b14113804e3c38ea29af0130196d9080c1304ee29061203830205d71248061b13038f03021101e20206b01540051c134401018814039b02018a14480206991502dd0506aa15039c037a11090a02bbfe140116021101d53a27ca1328021698eb15041c27ca13171f02bbff14010302
              else
                0x27cb14041d101011db015a1111f17f01a4a8afd08b1518e2140ca780de1217b201018791fac61318da02019e8d121bf201138e99c2131cdf1d74a5f1143ab20c0d145205071420260ca9b01323e90f0c155c0b1815210302133514071419041b153c0202131e161b152c391c13300c1b134d0306aa154b1a001101c43b021520031c1301850d01881404070188140102018814010301881405010188140201068c150508068c15020c01e4f8ed931407d20205d3140b0601e58f80901407ca0827c015011902151b0f2687bbe48bdb1401a5c00827b015021b0188130209068c1406020298a8d4fc9815070629d015010e5196c2b0b788b0140180e4200bb4c7dfcfc999a01501edd73407140b011b151d131b150f1727b00f360201ddbe921239030680135b0201f31403fe0101f3140483010ba9150491021384ace91347091799a5e3f015048307169384115d380391d1ab9e1402e80410f41504ad041384aacc135c0101ddc2f01224011384c7881327221384aa9c13400201e4b4c6e0140486151799a39eac154f031799a39de215490c1799a39eac1562021799a39eac1561031799a39de2155b0e00150d0477901403c7041799a39ea015012c1799a39eae1501020e84ec961524011799a39eae15011d01e4b3f8fd1402011799a39dde1502061799a39eae1501021799a39eae1502110215050b02bb801003a70201e4b49fb11424011799a5d383152d0a02bb801003bd0204e3c1e19edac9133baa051799a39ee91537041693831103ed0201ddbe8a120484011384aada1304b70201ddbe8a120495011384aada1304be021384aada1304c0041799a3b8e81504bf0801e4b3f9d81404870101e4b3fad0140487011799a3b8e81504b7061799a3a2a8150481011799a3b3981504ac0401e4b3fcc01404b00d01e4b3fda1141a011799a3b8e81504a60501e4b3f9ab1410011799a3bcd81514011799a3a2a81503ed1701e4b3fcc0140495061799a3b8e81504900a1384b0a013280203144a0293061507180fe2a9f8153f3627b3140501a60715030b01ddbe901201025196c5ad8dce801478a90401e4b3faa01401091799a3a590150204148699133c0101b481981453031799a3a5901501041799a3a59015020501ddbe90120b0101ddbe901211011384aabc13181b01e4b3faa014090b1799a3a59015010a1799a3a59015010301b481981414041799a3a5901502051799a3a590150114000f059c24001171201c1350051799a39898150925101120980e28c91403cb40061003b40a181103d5241799a3bfcb1504021799a3bfcb150308061156041799a3bfcb15033c021103920a01c0a1df8e130f0d1089c9f7e014223c01941302be0f27ec15010727ec15010d1799a39ff0120183d10e5196c791c1f0f21401bcef7650f0c6e7ca89da14
            else
              if index < 49 then
                0xbb8b1326231c147a04018a1501807d01ddda911502874501ddbe8015201801ddbe8015150901ddbe80150d1502bb901001031799a8dce015020a1799a8dce015010901e4b4d2801402061799a8dce01502011799a8dce015020616938014020701ddbe801509061799a8dce015010702bb901023011693bc1101862e0114071e1693f814070128a814120178142e0105d015340705d1150a0105d115260518130c017814140605d1151c097814091c1799a8dce015010501ddc0a01203011384b79013380100144c0200132c0101e4b4d281143b0101143a0103154d031384b79013151901e4b4d2801403011799a8dce01504111384b79013130c1799a8ddac153a0801e4b4d2801405061799a8dce01503011799a8dce01501081799a8dce015050a1c1562021799a8dce015010601e4b4d28014010401e4b4d2801406081799a8dce01501041384b79013070b01e4b4d2801401021799a8dce015010401ddbe811573031799a8dce0150205001501ac0301e4b4d2801401031799a8dce01501041799a8dce015060a07142d011b15018a0201ddc0a012020102bb821306021384b79013040501e4b4d28014050101e4b4d28014030101e4b4d2801405011799a8dce01505071799a8dce015010602135d051799a8dce015010401e4b4d28014030a1384b79013030101ddc3d01546041799a8dce0150201179b869ae11539051799a8dce01501041799a8dce015010401e4b4d2801406091799a8dce015010401e4b4d2801402051799a8dce01501071799a8dce01503041799a8dce01501071799a8dce015020100151c031b1544021384b7901305091799a8dce01502051799a8dce01501031799a8dce015070a1799a8dce015020601e4b4d2801403051799a8dce01501051799a8dce01501041799a8dce01501041799a8dce01506071799a8dce01501041799a8dce01501051799a8dce015010b0011019e041c132f0b06aa1549051b134b3c1c134d1802151f0a0bb4c6aefba6f08015448b0301881401020188140106018814040601881405010188140201068c150508068c1502160188130208068c14060201b4819815070629d015010c05e0110a9c1402151b1727b015020d02fafe80121297011fa8ef801312ca0202bfd81011970116af9011119b1e07140b011b151d131b150f6d27d7b0111e831e021103f60806116c0e77f8154f018001941302df2f0bafe5bed1a3b9981539c90b20a6b3111e8d020ba31133cf0b05eb13080902ea14330502c3b8152f0528b814010628b814020628b814050128b814020102c18c15040502c18c15010622e1b0111dd40110f01133972405b4911565027914150305d31561061813201505d3155102068c13290218130e0a2bd9141e0329d7141e0c05eb15200c29d01409551b140d13018815010a
              else
                if index < 50 then
                  0xf012e971402940d02bb8315170202e9941502870101ddc0a01404101384b79015041402bb9b125a0f76941501ad0301ddc48f144d0110f91401ab011384d3d91567121694881304071384d3d015010301ddc48c14060c7815092027a0f6e6d0150edb0d1384d68015010716c5145001019e9e1552021696f8135129038fdaf5e1140ea10127a0f6e6c3150ea61916938315031503a2dfa0d8140df4012985aae494150df5012985aae491150df80e16938615060201ddcb9014030916939015020316939015010627c0110185018627b0133a0101e08691144c0102bb81144b01169383156b0202bbbc12090827b01314021695a013120302bbd014071001ddcb9014060101ddcb9014030101ddcb901406011385848015080b1385848015011002bb801448021695a01328271693831531031385848015010301ddcb9014090a13858480150401138584801502011385848015030701ddcb90140201138584801502061385848015111d02bb8314032101e4b3f9881401041799a39e8c15010701e4b3faa014010401e4b3faa014050b01e4b3faa014030501e4b3faa01401051799a3a5901502019a0115034c06a21402071a1533052af21501032af21501022af21502071b142d021b1435400188150102018815011c1698e9116c0101dde6b912019b02781306c70601e4b5ea8f1406e01101ddbefc12038a011384b0ad1303ce0c01ddbefd120b181384b0ae130801169380140b06169380140a0201e4b4a2ec1408011799a5e7881501081799a5e788150102179b83a58915030101ddbe811502011799a5e78815010401e4b4a2ec1405061799a5e78815035401ddbefd12141d00150f061384afde130e271384b0ae1304051384b0ae1307011799a5e788151d0701e4b4a2ec14010401e4b4a2ec14020101150c041799a5e7881501041384b0ae1331011384b0ae130b0e01e4b4a2ec14050101e4b4a2ec1402011799a5e7881505040e1522021799a5e78815011b01e4b4a2ec14020401e4b4a2ec1406081799a5e7881503011799a5e78815010401e4b4a2ec1404071799a5e78815044b01dfb18b15032a119fb015039405119fb01502fa1b1384afe51304091799a5d68615010a1384afe513230c1799a5d68615011a0bbe14038d091799a5d68615021001e4b4a4801402011815160301e4b4a48014110101e4b4a48014020501e4b4a486141a01061419011815200401ddbe98150b011799a5edf41521031a1520021799a5eddc1501021799a5eddc1503041799a5eddc15020401e4b4a480140a011799a5eddc151508181507041799a5eddc15030f27b30f05d6029c05d013110127b014270216bab014050127b214300102bb8015390602bb81152d1327b0140f4c1693bc14010601ddc0a015010301ddc0a015010301ddc0a015022602
                else
                  0xa698ea14019d1c018a133b0301e89bb19a1401aa031c12410327b0133909028ea687bb14481401e89bab82147c0701e89bb19c14019b081b12019f0c17d5ecdbb61577090ec09ad3ef140b0305eb140c0605eb140b1228b815010216938015020428b815012703150a3c17c2e8b79215010217c2e8b79215011b018813072629d015010629d0150208068c1413060015040e29d015010229d015010429d015040129d015020129d015030429d015010429d015020801e89b9a80140106061202e10202c890100f0116ed80117f0d021101aa3627ca13102327ca13580b11cb901403bf0d1b13039c0216ed801137071dae12123101e382e0120a0101e382e012030113b5c6801312017e14360405ec1504091a1311017f1411017e142e0105eb15310217c2e6e88315040217c2e6e88315030613b5c6801316147e14190105eb151d0201e89b9a8014070101e89b9a8014040101e89b9a80140a0117c2e6e880150d070187db9015018d040187db9415018b0601e89b9a8014020117c2e6e88015060207a7f9a6f81502c60517c2e6e88015010417c2e6e88015020117c2e6e880150203491502bc2413b5c68013142b01e382e0122a0113b5c6801301ba101815150519150e0218150f2101ddbe801440150614200816978315053013e6e38ac515060f748fd79296155e2317d5eb92801501c60413b5c68013080113b5c68013040101e89b9a80140d1201e89b9a80140e0f17c2e6e88015050117c2e6e88015030117c2e6e88015040117c2e6e88015040617c2e6e88015030117c2e6e88015030801881406041384aa801572011384aa82150180021384b08c153e011384aa80153d011384b08c1543011384aa80154201068c150301068c1501031384aa80156e0b018814030401ddbf88140d0101ddbe80140c011384aa8015190201881406070188140a091384aa80151002068c150102169380152a01068c150103068c150405068c15030501881406041384b08c152f011384b08c15410201881407051384b08c1528011384aa82153a02068c150102068c150103068c150304068c150305068c15010401881410010188140801068c1515141384aa80150706068c150103068c150b2311c4b01006c2260615091102bb8612190716939b13170253d6131f030caa15180416939b13160f04fce81401e7020598f814110602bb8015070a01ddbf8814010401ddbf881402031384b08c15010501ddbf8814050101ddbf881402011384b08c1504051384b08c15020d05d315041005d015180c7814031001981302c50102bb9012070605d0130c021693bc130a0113e3c09bb11410a10a0280fabbcfe81510980101ddc0a014020301ddc0a014010301ddc0a014050101ddc0a01402011384b7901505071384b7901501041384b7931502051693bc13
          else
            if index < 53 then
              if index < 52 then
                0xf6151bba0602bb8314030901dde6c60f14a74516938315060d01dfaccc0f148a1102bb83140e1616939015010702c5e7ffcea0131ac80217a5becda0121ae002269483cea489141ac80202c5e7ffa6f3131afb0a2695e8829c80141ab41b7e14050105eb15090d05e915010405e915010717a79c8ba0121a9e0102c5fb83d0f0131abc1f0188140203068c150104169380151902068c1501040188140104068c1501030188140508068c150105068c150105068c15020b02bbba0b2dac011695ca0c40d1021695ca0c48c5022687e8dee1f212260b01e4ba8cd30f01a90653d8140b1804e0fbd0e7faa013090111efc3b6c81548aa010bafe3c4e8b9b0e01548a9020bafe3b3919ca0801501041384aa831506020bafe3b3919ca0801504202687eaa3a7801248de0104e0fbe098c6801348e01904e0fbd0e7f8e0135e102687e9e0ee8012488b3d07958b899f1547dd082687eb92869012479b0204e0fbeac9bada13479e1b1b150e1c16959a0c33930101ddcde00d5eb9041790d3110d1201e5a1e012041d02cd98101a1b1790d0110a0417fc8014430e01e5a1d012020817d4b9fa801504082d801203b00104fbd01203b71c11cb98140a1527b0120b0d1693d214010a01e5f680120f0627b3122c0801eaacafda141b0217d9e8cbd215291c27b315040c01c092a7901407920502bb901301051693bc14020b179ce811373801e5f680120c010614600201e5f68012040101e5f680120a0113cf8a90130c010614600201e5f68012140113cf8a901330017a131d01061463020213330207141b011b1566027a13030902132f1d1b15490213cf8a9013060113cf8a90130f0601ddbe8015070a01ea969c8014040101ea969c8014020117d88b898015030401ea969c8014080201ea969c8014020117d88b898015060217d88b898015050801ea969c8014100401ea969c8014040101ea969c80140e0117d88b898015120301ea969c8014150117d88b898015191a17d88b898015030117d88b898015010317d88b898015040217d88b89801501331384aa831502101384aa80150a021384aa811505031384aa8015061702bb8012170227b314073602bb82120c0116938013170716938113070101ddbe83141c0a01ddbe8314161b1384aa901501021384aa9015010930e3a58dc81501fc0302bba81201fe022ef383110d0201ddcaf61403e60c03dcb1b5cb14050705d5c595d91501e413309cabbd93150f1801e5c3d81201980216ed8311019b0428a8110e0205d010270a01e9fbae8014018f0301e89b9cfa1401f40601e89b9ce81401ec0117c2e6f9d01501ef1113b5f0f2137a0d01a5a3e793a61503dc020cdbd0d3d41403d70202bbd212031405d115052d01e9fbae801418130d11710101e383a01237230c1201c5191b8bdb90b0152d02028e
              else
                0x130c0601eabb91801501ba0302c4e8f8db801313a31313d1c6991444031693da153c0313cf8b91143e0101ea969ca11552031693aa153d1b17a1fce1d01213e60102c5c1c2a0da1313ea0102e988144f022e9413510418fbc0155c1d01eaa4fee0153a0202bb9014010502bb9014010201ea8eebe015310202bb901401051693bc1501091693f80e0cce0101ddc3d00f0eaf0c27b412070c26929ea8c7e01413901b27b312121302c4eac0e0801315b10102bb9013030426889afa8bf11415ad071693bc14020a05d21101af012fffe01201ef0205d311028802068c0f6b02180f0c0202c9a1115c015de9f01502d20829d71079022688adf7d58214129c03179aa88df012128c0102c4ec9ddb801312a00213e4a79014660213ce97b11402c60101ebeca9da15640e02bb9b1318027c12019e0501e9f8ebd81503da0201ddc4aa151403179abea3d11211fa0102c4edfbcbd01312800101eae0e013491916948814010316948814040116948814040101ddc48c15040701ddc48c1501060a9fce1301f90202c0eb1304020cadda1301f50101e9fb9c9215320802bbaa1301ec0302bbda1301f10617a5bc8ad11211af1301dfd4880f109f0301dddee81501ef051e96a6c81401ef0202bbda1301ec0e1697c01401e31e2688afd6bbe41413912105d31101980127c01201cd0305d315050905cad3eff3150421179ad4bffb1211f8010480120e0901e4c7d1931110bc01179ad4bab81210c02611cb98150d0c04e18b8cd1a7991512aa140fb7ce14051a01e4c7d193110fc91202c4efd989cd130fe30501cbd71301a50e2699adbfee83140fd90204e187c3e9b7961511851027c012090405d315030616bcd11401960205b1a5a814111627c0120d0127c012180127c0120f0102bbbc132c0804e187c3d3b0d0150fad072697c98bf683140f9309181508031915081227c0120b0a05d0130b0202bbbc13030402bbbc1305061695a014010204e189a89daf98151188011695a014010301ddcb9015010602bbbc13020627b014650202bbbc13320713b5c8c814520101e9f8f9aa155f0713b5c8c814520101e9f8f9aa155b0601e89ba8c41546032688fa988581140fe50104e189a8e79999150fea1413b5c8c814310101e89ba8ca15330102bb83153b031695a014030401ddcb901501041695a01406011695a0140b011695a014070101ddcb90150c0d1695a014040501ddcb9015010201ddcb9015011201ddcb90150b0201e89bb4e215010201e89bb4e215030101e89bb4e215052504e0fee29efbf4151da102268889e4fd8c141da20104e0fee29f9ee6151da40301e4b4a6941501e81601f0bf8ae79015250240142d0b03c21524130efc84e9f31404020efc84e9f314040911caf8142c2701e0a4e293fb15027001e4b4d28015010d04e187c59eca
            else
              if index < 54 then
                0x4e3be87d8f89b1301a70504e3be87d8ec9b130f0601ddc1b114770201ddc1b0147f011384bddb157f0401ddc0d11471011384caec15710251968e8bfbfbc614740251968e8bfbfbc61475030bb4c18eefd4bb8015731e1384b9fb1557050289f8a11201f9010289f8a41201f30116c0aff81302802551968e8c928db01423010bb4c18ef1b1ebdb15231802bff412270916b09413211005d4151b067914170405d3156009181323061693bc1331057914090405d31559060bb4c1f7c88798d01503900505d31551021693bc131f0218130a0601ddc2a914180301ddc0a714181b01ddc0a014010a0bb4c1f7c88798d01502de3e01decebc12030801e581bcb014010716a5cb111d015196cba7e9a4c214490301e4fa8ad01401020bb4c7d8cf86eea61502ae0201e4fa8ad01401025196cba880e5f21402ab010bb4c7d8cf86eea61502ac1306e612018c0101e4fa8ad1140d01179edbd7cb151a0201e4fa8ad0141a0201e4fa8ad1140901179edbd7cb15180a179edbd7cb15131701ded588120801138dbcbc13420618131902138dbcbc1317090bb4c7c1b3fcacfa15010f01e5849f9014070201e5849f90140201179fb6e590150602179fb6e59015070d0bb4c7c1b09f9dd61501b6010bb4c7c1b0a6cedc1501c20b0bb4c7c1b09ef6a61501ac020bb4c7c1b0a6a7ac1501b80301e5849f90140a010bb4c7c1b3f0b2d31501c10a179fb6e590150402179fb6e5901501040bb4c7c1b3f7dddc1501b1075196c9b0b0c4d91401a30a27b012081f169383140b0e01ddbe9015010b0613230216a09011080101de988012140d27ca1401061b141e0e1389eee013030101e4e59480140f12179d8aba801501081389eefa1308011a1307017e141b021389eee01314127e14100105eb15120701e4e59480140801179d8aba80150a0b179d8aba80150102179d8aba8015030105e915010305e915010c01e4e5948014090b179d8aba80150201179d8aba80150203179d8aba80150105068c1501040188140102068c15010416948814080116938014070101ddbe80150e02018814080701ddbe80150a03068c150103068c1504060188140708068c150102068c150104068c150507068c15010b068c15050f7e080cc90105d00937b0031b0f330202c4e1eceb80131ecb0b17aa8814010301e6d0bc1502242687bbdf95d8141e9d0902c4e1eceb80131e9902068c11111201859fe5881509a8021b150c0301e382e01501040198a488c015099f0201e382e015010d1b0d01b50201ddcef20f13ba0106a20f080901f81001af0101e5a1d3130a0201e5a1d3130b0201e5e5991301a804179a831201a90b01ea91a7b4156f071385a5e01013bb021693da15480313cf8a90146f0317a09fa3d01214ac0201e4bbd1991113b6010910019601201101a80127b0
              else
                if index < 55 then
                  0xaa1110a4622bf0120ff51c2687bbddb0bc15020601e4b3f88012111401f0f0f0150fd82002c4e1ecd083141b1c2687bbddb0901501032687bbddb090150245139ae7f214010401e69485a015011401e699ee8315080201e0c8be150eca257813120327b4150d1b27b315066d0692110ed3012bf0120efc0a02dbe81514b33d05fa110dc80a0015103e01e082f21302f301139affb01402fc032988120da902f501858e90140ca0010ab387d0150ca15806120a027b14181c2bf0120cf6041b123a0458d0e1150d930b58d0e1150eba050711030117c9ca146a030c13330101861332110192130cce0765fa140301538c140cc90141b8150cd20201f1d6a1155a0101f1d6a1155a20018813080929d0150306018813080929d0150306018813120102cfd0130c830c17f9ec140bfa0101ebd2a4150bfa020e150903068c140701068c14040129d015090117aaf0140bf10e29d015020d02bb8a15032902c4e1f6eaf31407111b152a0602131e191b15135304821104e90d05d013065144b814780701f2e814710811ca8015676802bb8015050d2ac81208fb0102cde01309d05c58e8a21408890158e89a1408910106f7bdca1508912b01cbef13059c1b17d715550101150e1111cb96153538021525011a15492001142101021537250215162102bb8a15033d05d0130666138ec4f3140712021323191b1515051b15134144b814780701f2e814710811ca8015676802bb8015050d2ac81204ce0102cde01305a96058e8a21403c80158e89a1403d00106f7bdca1503d04317d715550101150e1111cb96153538021525011a15492001142101021537250215163427b314053602cde2135a0401e5bea015620f16ed811401c801862ef38314042902cde213600401e5bea015680188068c1134021811080202c9a113270101a4a01502ce0429d712370202d4a8132c0a16ed801401e70102bb9b15050201eae0e4151e1203bdc315110216ed8314280116ed83144a0101e382e915570201a4a0150b5c29de12260102c8c6132c0116ed8014670101e382fb1501f30201ae1447010714630101e382fb150a0203861401c80112801501c901001501eb045bb198154c0601eaedab1501bd02061401b20202c89113140607141a0107142b011b1501ae031b1501ac0301e395811501a6047f1421011b1501a70302135a0b071416011b15019f0a0213542905ea1501101b150184261a15122622f915034b01f7bbdef81402fe0118fdf5a7b81502fe01309f9efd981503870427b311018f0201e69485a00f3f06169faa1301890101de92f8140189031389a2e81501840551968e8a9ee3f21427010bb4c18edcd2c0b41528020bb4c18eefd6eff215019b010bb4c18edcd2bfbc1527111384bea015011801ddc2c014720802bb901201840301ddc0a014018f06
                else
                  0x2227b6140a0102bb9b150d2705d015060906b0130488711b15080202e9132d07019dd215250802c0eb15021502c8901501070188120312078db6aa1502830f02bfa81118da0e071403011b150a031b150901ae02bb8014350227b013170202bb81140a0102bb81142201169383153403169383153209169383152d0227b013081102bb8014230516938315204c28a813060102c0d3140a1b16ed8015011601e4b496bc120fb20101e4b496bc120fad011799a4eab0130fb61202c4e1ecd086140c012687bbddb09b150d04018ac284150f910c2687bbddb0991501061799a3988313200202a190130fb70102a190130fb30111f8f0140fb80c2687bcd1df86150f99012687bcd1df86150f971005d0150b0202c4e1ecd09014040305d01504022687bbddb0bc1502072687bbddb0bc15020811b0110fa0021384aa80112c0702c4e2f4ab941404261799a3988213070182001423010015251801e4b3f8811218011799a398831372181799a3988313018e018f2687bbddb68c15120105d015110105d01541032687bbddb0bc15010302c4e1ecd0901403011698d01504032687bbddb0bc15010502c4e1ecd090140b0a05d21536022687bbddb0bc1501042687bbddb0bc1501042687bbddb0bc1505062687bbddb0bc15010502c4e1ecd09014080705d0150a022687bbddb0bc1501042687bbddb0bc15040e2687bbddb0bc1508111799a5d8eb13070302c4e28486ad1405b3072687bdc582bd1505b10a27b315041027b315270427b315243402c1b41307ce0202c0f91307c70116bfe51407d20801ebf4db1507de0801eb81b41507cc05179bb51412c70301e5e593151387021b150602179dc21411eb0201e68cc01513810301e5f9c215129c0706b0110da00b18a6d0140d9f2702c4e2838df21401052687bdbdbda01501142687bdc3a68315080201e0c8be1512c1257813120327b4150d1b27b315072b01e4b3f8bc15020616938012111401f0f0f01512af201384aa83141b1c01e4b3f89015010301e4b3f89015020a070e06c302520f06ce2a06b9110c89172bf01211fa2102c9e2130bff1317cbc01409900917cbc0140bf3030692111296012bf01212bf3a2687bdbee0e21505bf0b05fa11118d151799a5dcf21301960102c4e283a5b014019f0305f11106d10516c1991406dc1501e0a7981506c41129881210f66b01858e901411a5010ab387d01511a66606b9110392062687bdc699fa1502e1392bca1208c00202d5b21305c80117cbc01405fe1e17cbc01409921806120a027b14171b2bf01211c73301dffeeb130703139be0ad1408ab0701e69bcabd1508a90a27b315042a27b315120427b3150f15179bb5140aa70301e5e5931510bd021b150602179dc21409c50201e68cc01510b70301e5f9c21509f34101e6c6f38b1505f00406
      else
        if index < 65 then
          if index < 60 then
            if index < 58 then
              if index < 57 then
                0x801e5f68014010213cf8a9015020113cf8a9015020613cf8a9015010313cf8a9015030113cf8a9015031c1b140b021b140b0f0188150144311202d2011b132402061102d32301f41302af0d01881402080188140207068c15010602bbf814012702bbf8140130341403ef0501e382e014060b048a1503e30413b5c6801502060188150203018815010d02c89012060116ed8013080913b5c68015010413b5c68015010e068c10060c13b5c78815030113b5c680150201018815010e01e382e014060f13b5c6801502060188150203018815010d02c89012060116ed8013080913b5c68015010413b5c68015010801880f3c231b140d13018815010701880f01b52a01c01301bc018c068c10011229d011050102c89012091429d011354901e382e014040101e382e014040113b5c68015040a13b5c68015030113b5c68015030b13b5c68015010413b5c68015010713b5c68015010413b5c68015011302c89012110116ed80131b1c16ed8013060713b5c6801501020115080a13b5c68015010401e382e014050113b5c68015060b13b5c68015010501e382e014060113b5c680150703021512011a151e0713b5c68015010613b5c68015010313b5c68015010813b5c68015010302150e0213b5c68015010a13b5c6801501224c145972041103dd0118116d017912740a05d413700605d2136e0127c214755c05d315042627b614070102bb9b150a1206b01302b41205d01506791b15080202e9132d07019dd215250802c0eb15021502c8901501070188120316078db6aa1502d60b1384aea81118bc0e071403011b150a031b15093628a813060102c0d3140a1b16ed80150101b302bb8014350227b013170202bb81140a0102bb81142201169383153403169383153209169383152d0227b013081102bb8014230516938315202701ddbe8313330216b1bc1212a00116b1bc12129b0101df90b01312a4121384aa86140c0101e4b3f89b150d04018ac2841511ff0c01e4b3f89915010d02a1901312a00102a19013129c0111f8f01412a10c01e5a8a7861512830101e5a8a7861512810905d0150b021384aa9014040305d015040201e4b3f8bc15020701e4b3f8bc15020811b0111290021693811201d30101ddbe831301fb0202bb80112c07148c859414042601ddbe821307019000141b0100151d2001ddbe8313018e018f01e4b3fe8c15120105d015110105d015410301e4b3f8bc1501031384aa901403011698d015040301e4b3f8bc1501051384aa90140b0a05d215360201e4b3f8bc15010401e4b3f8bc15010401e4b3f8bc15050601e4b3f8bc1501051384aa9014080705d0150a0201e4b3f8bc15010401e4b3f8bc15040e01e4b3f8bc1508164c1459018218116e017912750a05d413710605d2136f0127c2147657041104e20605d31504
              else
                0x90101e89b9a80150c0d01e89b9a8015030101e89b9a8015010501e89b9a8015010305ed156b0105d31502ad0301e382e013070801e382e013160202c4e1ecd2a014011613b5c68014040113b5c68014040101e89b9a8015050613b5c68014010301e89b9a8015010b13b5c68014090113b5c680140f0113b5c68014140101e89b9a8015191a13b5c6801402032687bbddbd9215110301e89b9a8015020101e89b9a801502032687bbddc2e11501d50201e89b9a8015020301e89b9a8015030101e89b9a8015010705d31501c90f13b5c680141d0113b5c680143b0101e89b9a80155d5e13b5c68014070813b5c68014040501e89b9a8015030101e89b9a8015010601e89b9a8015010201e89b9a8015030101e89b9a8015010901e89b9a8015060101e89b9a8015080101e89b9a80150a0101e89b9a80150a0102bb98150601181517061a150d0301e89b9a8015010201e89b9a8015030101e89b9a8015010601e89b9a8015010401e89b9a8015010401e89b9a8015060701e89b9a8015020301e89b9a8015040101e89b9a8015020101e89b9a8015030901e89b9a8015030101e89b9a8015030701e89b9a8015020101e89b9a801502141b12132a1b12135d02bbbc1305071695a014010501ddcb9015012816939014020701ddbebc1502195bb3a61317030caa15100402bb9b130e09078ee8f8140e0d16948814010416948814020616948814050116948814020101ddc48c15040501ddc48c15026805d0132c011695a014070802bb83154c0227c012070605d0130c0202bbbc130a0327be1403081695a01405011695a014020101ddcb9015050701ddcb901501044e93e1e915290627b014320202bbbc1320231695a014040501ddcb9015030101ddcb9015010801ddcb9015050b01ddcb9015010401ddcb9015012716939014020701ddbebc1502195bb3a61317030caa15100402bb9b130e09078ee8f8140e0d16948814010416948814020616948814050116948814020101ddc48c15040501ddc48c15026805d0132c011695a014070802bb83154c0227c012070605d0130c0202bbbc130a0327be1403081695a01405011695a014020101ddcb9015050701ddcb901501044e93e1e915290627b014320202bbbc1320231695a014040501ddcb9015030101ddcb9015010801ddcb9015050b01ddcb9015010401ddcb90150109180e390413adedd415019e0f1b0e02fd21068c15010606a210131402cd9812100201e5a1d3141f0201e5a1d314220202c0eb15062a179ce813040101e5f68014080c13cf8a9015010313cf8a9015010501e5f68014030113cf8a9015050913cf8a90150104179ce813020301e5f68014030113cf8a90150409179ce813040101e5f68014080c13cf8a9015010313cf8a9015010401e5f68014030113cf8a901505
            else
              if index < 59 then
                0x801510022687bbddb68c15010202bb801528012687bbddb68c1501042687bbddb68c1502032687bbddb68c15040602c4e1ecd18814030402c4e1ecd1881408092687bbddb68c1501022687bbddb68c1501042687bbddb68c1502032687bbddb68c1503052687bbddb68c15010d02c4e1ecd188140d0102c4e1ecd1881406012687bbddb68c150e0f2687bbddb68c1514012689a3f8d2b81502e4181384aa831103ea0f16ed801202017b14070613b5c68014010616ed8012170c05d315042301e89b9a8615150201e89b9a87150a0601e89b9a8715050201e89b9a86150c1416ed801201b45801ddbe831502130fe48dc514084a78144c0105d015570201e382e013080101e382e0130b0113b5c680141304181314017814290228a81405017a14420105d0154c0905d1153b0201e382e013040501e382e013020301e382e013020313b5c68014010301e89b9a801501047814130213b5c68014060713b5c68014040113b5c68014020101e89b9a8015030501e89b9a8015020401e89b9a8015040101e89b9a8015020101e89b9a8015030501e89b9a8015010713b5c68014020101e89b9a8015040501e89b9a8015010601e89b9a8015010513b5c68314060213b5c68314050916ed8012222c0215061001e382e013040101e382e013080113b5c680140a161da81509051da8150521781405c20216ed80120f0116ed8012320101e382e01301f7011ea014029f0101d1a71502a70202bb801502ba07061201fb01181302b91a181302ab05781405c50201e4b3f8901201dc011799a398d41302aa021799a398bc1303cf0305d31505ca3d02c0d215070902c0d5155b0905d315058a1005d31504ff032687bbddbe881504d42002bb801501890c011501fe3405d31504a30316ed80120e0b1799a398d41360021799a398bc1302850216ed801202011799a398d6130289021799a398bc13029b0218136a0201e382e01337222687bbddc2fa1501be054e8799861501831101e382e013121301e382e0130a0b13b5c6801401022687bbddbea11501ae0113b5c68014050113b5c68014020101e89b9a8015050701e89b9a8015020502c4e1ecd2a71401cf0213b5c68014070813b5c6801403012687bbe084a81501b50401e89b9a8015010601e89b9a8015030101e89b9a8015030101e89b9a8015030713b5c680140a0113b5c68014060113b5c680140d0101e89b9a8015111401e89b9a8015010413b5c68014080101e89b9a8015171901e89b9a8015020101e89b9a8015020601e382e013302227b014160f01e382e0130a0b01e382e013060713b5c68014010313b5c68014050113b5c68014030102c4f5a298a014300101e89b9a8015040302c4e1ecd2a0142c0313b5c68014030101e89b9a8015030a13b5c68014070113b5c68014090113b5c68014
              else
                0x2687bbddb0da1502a7472687bbddb0da1501f2252687bbddb0da1501c804179ce8123f0316938315043d01e5f68013120601e5f68013060113cf8a9014170613cf8a90141c1d01ea969c8015080201ea969c8015030101ea969c8015060101ea969c8015060201ea969c8015060101ea969c8015060701ea969c80150105179ce812060901ea969c8015010901e5f680133c0b028de515023213cf8a9014150913cf8a9014060113cf8a90140e0113cf8a90140f0101ea969c80150f011815210313cf8a9014120113cf8a90141c0101ea969c8015230105e8151d03061424011815320906141c0118152c1513cf8a9014040113cf8a9014050613cf8a901402032689a5f3ccbc151f012687bbddb0bc151e031815100201ea969c8015030101ea969c8015060801ea969c8015020101ea969c801502030215110301ea969c8015020101ea969c8015030501ea969c8015020101ea969c8015020501ea969c8015010b27c8120d1478101d1201de92b015070c05d4142d0627c2152d6f27b312474802bb9013020702c4e1ecd08014140202bb9013070602c4e1ecd0801410041693bc14010601ddc0a01501031693bc14030501ddc0a015010d2687bbddb080151b021693bc14080a01ddc0a015010401ddc0a015010301ddc0a015030e1386f2921111011384aa8211100101e4b3f8861201a00202c8901101833001c1cedcc514052b5bb3a61301de1a02c4e1ecd0fe1401072687bbddb5e815010501e4b3f8861237011799a3989b1301a60213b5c681140c0101e89b9a8315120713b5c68114050201e89b9a83150e0401e89b9a8315060d16ed8012190101e382e01301881410f415058c2102bf8315063201c0b2ba8515050f0987aacae81501f31301e382e013080901e382e013210202c4e1ecd0fa14010e1799a398991305121799a3989913120101e382e013020301e382e013030413b5c68014040113b5c68014020101e89b9a8015030501e89b9a8015010413b5c680140203301404880101e89b9a8015030101e89b9a8015010513b5c68014080113b5c68014050113b5c68014070113b5c68014080101e89b9a8015090d13b5c68014040113b5c68014050101e89b9a80150a0b01e89b9a8015030101e89b9a8015010501e89b9a8015010502c4e1ecd18814080102c4e282e488144302169380146701169381146c0101ddbe801571042687bdbaf48c15370101ddbe801536012687bdbaf48c153a0101ddbe801539022687bdbaf48c1563012687bdbaf48c155c0101ddbe80155b0101ddbe8015600202c4e1ecd1881402032689a3f8d08c15390101e89b9a8015380302c4e282e48814090116938014080102c4e282e488140c01169380140b0101ddbe8015170202c4e1ecd18814050401ddbe8015140202c4e1ecd18814080701ddbe
          else
            if index < 62 then
              if index < 61 then
                0x86141d0201e89b9a86141f0301e9f8d8911402d10117d5eb92dc1502d10317c2e6e89b151a0701e89b9a8714080117c2e6e89b15150201e89b9a8714060117c2e6e89b15140617c2e6e89b15101601ddbe901402b5031384aaaa1502b4041384aada1502b4031d881529151384aada1502a42b01ddbe8a14028a011384aada1502926505d015091111cb9814120505d315043400142101001523018001ddbe9014010501ddbe9014010202bbf81410071384aabc15010305d015070201ddbe901402011384b08c15140905d01511031384aabc15010401ddbe901403011384aabc15041802bbbc12020102bb8314050401ddcb9014010216939015010d16948a1302b0071b142e0971c88e143a0701ddc3eb140e181384ab841503ea091b1408061384d6881503f41c27ddf81304a7091693c81304871401f388140516068c12020101ddbe8314050402c8901401021384aa9015012d03e0142b260eb8fdb5fb15020f16938013060e01ddbe811405011384aa83150c051384aa8315080d27b011120927b0111a211384aa9b15081601ddbe8a1401ef011384aada1501f0051384aada1501ee0b37131c0f01ddbe8a1401de011384aada1501df2c1384aada1501c5151693831301ba0b1693831301b4051693831301b8071693831301b80201ddbe901401b85c1b15047e01ddbe9014060101ddbe90140c011384aabc150d161384aabc1501021384aabc1501091384aabc1502011384aabc15020d02cd9811052213c9ece314020700117e0601e5a1d013030d13c9ece014010501e9e7bb8015010806a20f28011e87120991082687bbfba19b15029b042687bbfddc981502971301f7dc1308f5092abc100f1002cd9811052d01e5a1d013040813c9ece014010601e9e7bb8015011a02cd9811100474d6b01508b80274d6b01508b80b13c9ece014332306c81206d0012cce8a1406e10103bdbac21506eb0401e9e7bb8315171501ebecaeb21506d2082af2102b011799a3989c1306291384aa8011620202cfa011601e021303af0e02c4e1ecdc8014691c02c4e1ecdc80144e0b2687bbde83b815440e179ce812170101e5f68013020302c4e1ecd086147302179ce812070101e5f6801324012687bbddb09b1573032687bbddb09c150d0301e5f68013641b02c4e1ecd086145b012687bbddb09b1562050214018f0109150190102687bbddb09b1550060115122d13cf8a90140e0513cf8a9014040113cf8a90140b0101ea969c8015120313cf8a9014110101ea969c8015170105d91501b80e05d91501ac0405d91501a9012687bbdea0f01502b90401ea969c8015010201ea969c8015020101ea969c801502032687bbddb0991501062af210020101e4b3f8801202b6021799a398831302bf0202cfa01101ae0704bd13071a2687bbddb0c21502ac1e
              else
                0xb13b5c8c814600101e9f8f9aa156f0913b5c8c8145e0101e9f8f9aa15690601e89ba8c415520301bebad5811407a50111ed9199991507aa0d01d1bfa6b01407bf0113d1d3f4ad1507c50d1695a01403081695a014030401ddcb901501041695a01406011695a0140c011695a014070101ddcb90150e0f1695a014040501ddcb9015010201ddcb9015011201ddcb90150d0301e89bb4e215020301e89bb4e215030101e89bb4e215050e1790d3110d1201e5a1e012041c17d4ba87931507151790d011070b17d4b9fa83150b0217d4b9fa83150a1127b0120b0d1693d214010a01e5f680120f0627b3122c0801eaacafda141b0217d9e8cbd215291c27b315040c01c092a7901405ac0502bb901301051693bc14020b2af20f1e1113e5d012420101b1f4ac13451a179ce811080111aacc1251081b150c0213cf8a9013020118a3da85ee154c0201ea969c8014010317d88b89801501050198d4c8b015420118b6deafd015410117d88b89801501221384aa831502281384aabc1501051b1409021b140b1530e3a58dc81501fc0302bba81201fe022ef383110d0201ddcaf61403e60c03dcb1b5cb14050705d5c595d91501e413309cabbd93150f1801e5c3d81201980216ed8311019b0428a8110e0205d010270a01e9fbae8014018f0301e89b9cfa1401f40601e89b9ce81401ec0117c2e6f9d01501ef1113b5f0f2137a0d01a5a3e793a61503dc020cdbd0d3d41403d70202bbd212031405d115052d01e9fbae801418130d11710101e383a01237230c1201c5191b8bdb90b0152d02028ea698ea14019d1c018a133b0301e89bb19a1401aa031c12410327b0133909028ea687bb14481401e89bab82147c0701e89bb19c14019b081b12019f0c17d5ecdbb61577090ec09ad3ef140b0305eb140c0605eb140b1228b815010216938015020428b815012703150a3c17c2e8b79215010217c2e8b79215011b018813072629d015010629d0150208068c1413060015040e29d015010229d015010429d015040129d015020129d015030429d015010429d015021f17c2e6f59315070217fdd1cbb31501ae0b01e89b9ada14360217c2e6ecc015350217c2e6ecc015340217c2e6ecc0153302059db0150e0317c2e6e9d815295529d00f02816b02c8911003811a01efa7aad31403e90716ed821102ed0a08f7b4f5da147001748c9c908a15713a0115051217c2e794881503863701ddbe89140291021693831303890216ed80114d0227b0110a0227b011130213bfdac713400501e388b112530d01ddbe861418061384aa9b15130214a6e19613301218b6f4e2fc151d0a1384aada1502f00716ed80112c02139abd9b150402139abd9b15030b1384aadb1503980501eafdd0e21403dc0b01ddbe901402f20b1384aada1502ec061693831302f12901e89b9a
            else
              if index < 63 then
                0x15010301e4b3f8901401051799a398bc1502041799a398bc1501051799a398bc1501021799a398bc15010501e382e0150b031799a398bc1501021799a398bc1501101b0d01cc0802c1aa110f1116c00f0ce30105e90f080902ea1001c40101dff9fb130a0201dff9fb130b0201e0ef991301bd0416cba31201be0b01e696adb4156a0802bbda154503139b978014700301a396100cdd0108d9c9e8120dd5020a9493110cdf011b1001ab0101801101bd0105d0131e0b139bbfb914550302bbda154803139b9881144f0101e696fb8115630601e78095801501c50308e9ced0130cba0b02bbaa153d1b0ab787e8120d8f0172d9fbd2130d930104fcd81464024ff41366042cd3c015711d01e6ea82e0154f0227c014010527c014010201e6d3efe015460227c014010502bbbc150109780e089a0105d00f09be2127b412070c0ae2cb97e0140ca41f27b312161708d49080130ebd0102bb901303045f9cdbf1140eb9071693bc14020a180f380201e5bde01302b30101e5bde01302b40113cbd9801402b60302cde01103e50379100e0105d31102e10203db82a21302e1031b15040e05d21101ca012fffe01202dd0205d31102f702068c0f018402180f1e1402c9a11163015de9f01503bb0829d710018002729aa582140af8030184f5f0120ae8010ab18b80130afc0213e4a790146d0213ce97b11403af0101ebeca9da156b0b27b712050102bb9b13180501e9f8f8e81504ed0502bb9b131502019b8bd1120ad8010c8efbd0130ade0101eae0e013521e16948814020416948814040116948814040101ddc48c15040801ddc48c15010605d31102d3020a9fce1302db0202c0eb1304020cadda1302d70101e9fb9c9215340802bbaa1302ce0302bbda1302d3060c98f2d1120a84130296880f08f40301dddee81502d10313cbddc01402d0021e96a6c81402d20202bbda1302cf101697c01402c4041786e4e11403821b73f98be4140be32205d31101f60127c01202ab1401e9fba09315040813cc82dd1401ad0101e9fba0d01501ad3705d315050905cad3eff315042201b1a7fb1209f7010480120e0913d9931108bb0101b1a2b81208bf1d07150b140e1508210fb7ce14051a13d9931107bc050e86a2b814030e0decb9cd1307d50501cbd71301d50d11f1e2be831407cc02108893b7961508f81027c012040505d01301800202bb831501e30301ddcb9015010727c0120e0102bb98154c0602bb831501d60c05b1a5a814161128ae14690f02c0d0155b0327c0120d0127c012190127c0120f0102bbbc132d081087fdb0d01506fb07108daec6831406e10a181508031915081227c0120b0a05d0130d0402bbbc13030402bbbc1305061695a014010211ecc7af981508d3011695a014010301ddcb9015010b02bbbc13020627b014770202bbbc133a
              else
                if index < 64 then
                  0x1402011384aabc1502071384aabc150d181b1504051eaaf2fee91506893f1b150d0206140d021b150c172ee5d21105b5022df1b81517040caa150b0416939b1309040598f8140f0602ea142f0202e814320601ddbf8814010401ddbf8814020601ddbf8814050101ddbf881402011384b08c1504051384b08c15020744f7c21105812005d013320101ddc0a014070802bb8315520202bb9012070605d0130e021693bc130c0d0280fabfbb92150a940101ddc0a014010301ddc0a014050101ddc0a01402011384b7901505071384b7901501043b8ee915290627b01434021693bc13202301ddc0a01404101384b79015050c02bb8312170807a4d594ba1406b30107a4d594c21405f9015ec9c993c21506b40405c0abb4ca1404b001029dc280ad1407ae011cc6c7bcca1507af15029dc280ba140999011cc6c7bbc21509aa0501ddbe8714070502bb80120b191384aa9215030901ddbe83140617169383130a0d1384aabc1501031384aabc150127169383132a0501ddbe861403011384aa9b15041f05c0ae9dc21403850447b19a9fa21503af1801ddbe901404011384aabc1505081384aabc1501051384aabc15010f02bb831406071693901501070ac9c28312421028b81501060ca78080122c0e068c14010429d015010429d015020429d01501151b131851018811070802c890140213068c120a0b16ed8015010302c89014030416ed8015010b1b14080b01881501018c03a4d2edbc1402cf1b299a8cb2a11502b505299a8cb2a11502b2011693821505101b0f02aa0e01e08ec915361a16bbb614010d16bef014201d0294901401e501119fac1501e5170215060401dff9f815010616bac814010716bac814010702c0d613040601dff9f815010316bac814020101dff9f81502030615020816bcd014020301e0869015010501e0869015020401e0869015020528b812040516bcd014010301e0869015010816bcd014010802c18c13080a01e0869015010f1384aa8313070d01e4b3f88714070501ddbe80120c201384aa8113090101e4b3f88314160d01e4b3f883140d2302bb8015080d05d1133c0127b314480227cc14030e7812113427b314091001e4b3f889143a021384aa8313600202c890130406179b86a0c81524011799a39de815230302c8901314101799a39de915110701e382e015010301e382e015010501e382e01503080615020601e4b3f88a144e011799a398da15590a16ed80140a1301e382e015010201e382e015010816ed8014010616ed8014080901e382e015010616ed8014020101e382e015020616ed8014040701e382e015010501e382e015020101e382e015030501e382e015030601e4b3f89014010401e4cae59014090101e4b3f8901408011799a398bc150a0116ed8014060a01e4b3f8901401041799a398bc
                else
                  0xedd0101e9fb9389140ee10c02130bca091695821301be0a19130991050e84f1ca150eed131384aa9c1501a40522f015019f0501efd1b01202ee0114a6e1961302f70a048014182802bb841404db0405d315020905e21507e00117c2e6ede51507e20c5deaabb4b11502c30713b5c6801302ae2201ddbe9e1407f60205d0150b0205d115070c01a913079b0d1384aa9b15560c1384aa9b154d090f143c0e1384aa98152d021384aace150ab7381384aa991502011384aa9915020928a8113b190d1101f51301ddbe901409fa0316ed801101c90f01dff98714100a01e89b9a831401e51901ddbe90140a880201ddbe90140af30401f2cc94ea140acc0a139abde61502c906139abdcf1502c0041384aada1509f8011384aada150a82061384aabc1509f6051384aadb150ad11a139abde6150294081384aaaa1509c704001102f70102bb81120383021384aada1509db041384aada1509d8131384aada1509ce0a01ddbe901409c62801e89b9a8014010a01e382e01203091384ddaa15088e0317c2e6e88315040217c2e6e88315030750132b1c17c2e6e88115060217d5eb92da15099f0217c2e6e8811503051384aada1509980301e89b9a8014011d17d5eb92db1508f1171b9ee292d3150aec071b9ee292d3150ae6061b9ee292a2150ad80701e382e112280113b5c68213340517d5eb92dc1508e42513b5c68213125a1693831307b20101ddbe90140882200015410e1693831307eb0201e382e112070813b5c68213060113b5c68213030101e89b9a8614060701e89b9a8614020317c2e6e89815010501e89b9a8614020713b5c6821307061384aada1507dd141384aac21507c60416938315090516939a1302011693831506051384afe815010c1384aada1507bf0601ddbe8a1407b2131384aada1507ab1402bb831406031384aada1507b60901ddbe901407b30201ddbe901407b21401eb87ed9c8015021116938015060b1384aada1507912f5a861501105a861501281384aada1506c90716939c1317140015120401ddbe881405ec101384aaa51505dd2e1384aada15068e4d1384aac21505bd6d0480140705029ab9133e0111cb981441451da815081c05d01505241693801506590115700817d0a78df4153a0200146c20001301902d00141142021502a0570fe2afea1501018401ddbe90140f0805c28ce0961504081384aabc1503011384aabc1505011384aabc1503051384aabc15010216938015019e0201ddbe9014130101ddbe90141b0101ddbe90142b0101ddbe90141f011384aabc15320e16938015442501ddbe9014070e01ddbe90140c071693801515061384aabc1504051384aabc1501021384aabc1501041384aabc15050701ddbe901421221384aabc1506071384aabc1501041384aabc1504051384aabc15010701ddbe90
        else
          if index < 70 then
            if index < 67 then
              if index < 66 then
                0x150afc1a13938cd0150adf5c01ddbe8314040201ddbe8314030405d01502bb131384aa8115020b05ea1302011384aa8315030202c0e815014e01ddbe801408011384aa80150e021384aa811506011384aa811508021384aa80150a041384aa8115030b02bbf812070201dde5b414061001dde5b0140d0302bb8012260227b314080501ddbe8414242d02bbf9150b1d02bbf812050102bb82121301169380132b051386e58615040716938113110101ddbe8314391401ddbe9a14010401ddbe8314282e1384aa901501021384aa9015020b30e3a58dc81501fc0302bba81201fe022ef383110d0201ddcaf61403e60c03dcb1b5cb14050705d5c595d91501e413309cabbd93150f1801e5c3d81201980216ed8311019b0428a8110e0205d010270a01e9fbae8014018f0301e89b9cfa1401f40601e89b9ce81401ec0117c2e6f9d01501ef1113b5f0f2137a0d01a5a3e793a61503dc020cdbd0d3d41403d70202bbd212031405d115052d01e9fbae801418130d11710101e383a01237230c1201c5191b8bdb90b0152d02028ea698ea14019d1c018a133b0301e89bb19a1401aa031c12410327b0133909028ea687bb14481401e89bab82147c0701e89bb19c14019b081b12019f0c17d5ecdbb61577090ec09ad3ef140b0305eb140c0605eb140b1228b815010216938015020428b815012703150a3c17c2e8b79215010217c2e8b79215011b018813072629d015010629d0150208068c1413060015040e29d015010229d015010429d015040129d015020129d015030429d015010429d015020801880d02cc01039f10300c020e420202c0eb120e0202c0eb12100201e5adca14200213cad6c0152b171b1001b80f0cdacb121a3b169380130a0201ddbe83140a0201ddbe83140a1b138ec588150a3202e598fb14641e0188110f1202140510169380132002068c120f0a01ddbe9a14010401ddbe8314280229d013040f02c89014171816ed8015010d01e382e3120f0201e382e312111c02c890105725078ee8f0133e010eb8fdb6901508064e879398143a1503146d1c06133d0216ed8011110101e382e0121f1602bb9a1401081b143b080214071513b5c68013050101e89b9a80141d2717c2e6e88015010803e2b2e9120681012981c599130bb50202bb811205fe011693821306890127f5a29713070103e7fdb5a0140bbc0701ddbe871409d9021384aa9b150aea022981c599130bb50103e7fdb5a0140bc302169383130be70202c89010038a0116ed801103e60205d010060127b0113d021795a811220216edf81103ef0218135d1427b011700201e4a6901203a60901e8f6a7e31403970213bfdac713039e0101e9fb9386140c0717d681a59b15080c16edf81102e10101e388b11203f40701e89dd58f1406e80513b5edb01302c10113cc80b313
              else
                0x715060f179ce81101910105ec14030528ae15050a01e5f6821201f90101e5f6821202c00501e5f6821201960113d1c5961301b50213cf8a961303a31e01ea969c861402dd0501ea969c861402dd0818fcb0150ec5300715040c01bedd9cd0150d9a0917e2d290fc1502b50317d88b89cc1501ff0606e9120ede0106e9120ee7012e98130f850527b0120e0102bb801324030e84ec941502d70101ddbe9815251402bb80132a2427b015020c01eafdccac140ee30601ddbe8215051313cf8a90136e0f27b315041727b0151f0327b0151d0601f6ba95150dd10301ddbe8315028a0301f6ba95150dd50d01f6ba95150dd50517d88b898315028c031b15051201eafdccac140e8e0713ce94a0130d912129d1e7939c1522ec1e01ddbe831501b75101eb9486dc140cd80117e1f9d1c1150cf71d17d7c8d6e4150c890c17d7c8d6e0150be03317d7c8d6e4150bcc1c02c6bb1211a70202c8a812180c069c1211b5012aa81311bb230abc848b1213b4020ad2a2c0121a0c05b0bef412019b2603fe0f02e801020f029b0103e01202c1074596d81101830106b01210e2110411109b2506981210b2012c881310b82210f31401ec0176981501ec1001dde7821401ce0327b31103c40303d8c7e112019a0201ecb3a1f8901512851302bb951201851601ddbf881402f5011384b08c1502f50527b31103b702780f1a0f780f250202fbab8114600a780f0f9e0802a2df801401d91331110fec0616939b13090316a482130fe20f02bb8015080301ddbf881401031384b08c15011205ce8ec7901402ab0201ddbfab140389020cc7abcdc014118f0101ddc1b1140389011384bde815038a0971c7f91304940108ecb2881405d1141389ca981502eb0301ddc2c01402f80378120b0227b314141502bb9015010302bb9015010202bb9015010e27b31102ed02000f0e9213019e8ef61402ef0b01ddc2c41402da011384c4b01502da141b15070f01ddc2c01402f71201891403c9131384caeb1502d70a01811403ad017be914038c0101ddc1b01402cc011384bddb1502cd2f02151b2207d8c51502b61905d0130f0227b3140f0927b3140b3b02bb8015070b0fd5b9e8120e8f0f11a3e41201911102bb80150d1102bc8a120bb90405a58d98140c8d0811a998120bad011693c0130ba34302bff4124d051693d4136c0116b094134c14781401a904781401bd0505d31501b90810f7130baf0102b9c1ea140c93037914300213938ce8150c8d0405d31501ab03181353051693d4135b060bb2130b940102cfd4e4140bfb021395c8e0150bfe0305d31501a20b181340071693bc13580c05d31501971c1693bc133402181318071815060a01dedbe1140ad901138e97a0150ad90201ddc2a9141f0301ddc0a7141f1901ddc0a014110905d315520305d315500e13938ce8
            else
              if index < 68 then
                0x95a014080402bb8315250505d01371011695a014020302bb831501bc0227c0120d0127c0121e0127c012120102bbbc1341081087fdb0d0151ff0031b15040727b01401b20102bb831501b20702bb811501af09181509031915091c27c0120b0a05d0130c0202bbbc13030402bbbc1306081695a01401031695a014010211ecc7af981521b1011695a014010301ddcb9015010602bbbc13020627b0147e0202bbbc133b0702bb8315780813b5c8c814620101e9f8f9aa15730813b5c8c814610101e9f8f9aa156e0601e89ba8c415550301bebad5811420850111ed91999915208a1413b5c8c814400101e89ba8ca15430102bb83154e031695a014030401ddcb9015010301ddcb901501041695a01406011695a01411011695a014090101ddcb9015140d0acc91b81502e9081695a014050701ddcb9015010201ddcb9015010201ddcb9015011301ddcb90150e0401e89bb4e215020301e89bb4e215030101e89bb4e215050d01e4b4f5d315040801ddc1c213030601e4b581e81501031384bea014050601e4b581e815010b1384b79014060701e4b4d28015010301e4b4d2801501071384b79014030101e4b4d28015030816939015020316939015012642bfe9113b98030eae82acce143bd90505b6a196b0143b99041092b6a4b0143bd00105b6a196b0143bad0146aeec8eb0153bbf061384bdc11422371693d21203060bb91401aa081384bea01401021384bea014010301e4b581e81501081386eceb145e1701e4cbbb8b154c031693aa1201950101ddc2c01301a30902bb901101b8101386ed8214320101e4cac29015334e01ddc2c013019a3027b315022027b115055505d314440405d3146a0602c0d214010805d31462021693bc122102181207021384b8a114190401ddc0a7131f0227b6150e1a1384b79114101601e4b4d28615120201e4b4d2861511041384b79214030101e4b4d286150d0182169383150d0502bb80140b061693831508201384aabc14050601e4b3faa015010c1b1335187e14030105eb150435068c1501030188140305068c150105068c15020b1b0c11e0021790d3110d1201e5a1e012040e2abc0f340950130d210215020b04aaa11009cd010f89cb1108dd0201e5a1d012021713c9ece01302172cd3921310dc031790d011270813c9ece313660201e5a1d012690713c9ece313700217c1c91110c70702c0d613070201ea8eebda1411fa0216bacb14050201ebecd2a01410b62117d4b9fada154e1401e9e7bb9014424501e9e7bb9014020517d4b9fabc15010401e9e7bb9014040117d4b9fabc15060d27b0120b0d1693d214010a01e5f680120f0627b3122c0801eaacafda141b0217d9e8cbd215291c27b315040c01c092a7901415c00502bb901301051693bc14020b02cfa0100f0111c7d4110ac83007150501
              else
                if index < 69 then
                  0x1501062e90110a9207109fbf80120ac92602bb9012020151a9e6cc1445c10207cadcffc81545c20202bb901207020014240405d0130c021693bc130a0327be14030801ddc0a014050101ddc0a01402011384b7901505071384b79015020727b01420021693bc130c0b02bb8315190264b0cbc314458b0164ae90cc14458a0109af90f18015458c0101ddc0a01405061384b7901503011384b7901501081384b79015050d1b0d01ca0201f81001ce0201f61001d9011790d3120f0228a81209eb0101e5e5901301c60502ced81101c70117c1b41201ce0d7915020f05d315040802c1b91109eb017be01024fa0906fc8bd01225ea0207d9991124f4010910019e01201101b00127b0130c030ec2e68da01507dc0301eabb91801501c303078c8b801324e10b13cf8a93141e0313cf8a91141c0101ea969c90151c047b140613018d92e3f51307962401eabb918415710301e6b3f1136806061421020e82a5ac1402d2031b151d16019a82a4c81502c510780e0eba0105d00f11b70c27b412070902bb86130802019dc4f81223d01c27b312131708d490801326e30102bb901303045f9cdbf11426df071693bc14020a05d21101c5012fffe01202a00205d31102c102068c0f7f02180f0c0202c9a11170015de9f015039c0829d710018d0303e71008a40102d2a81109dc01729aa5821423cb030184f5f01223bb010ab18b801323cf0213e4a79014770213ce97b114038d0101ebeca9da15750c01ddc3fd15070302bb9b13270928b21201ab0601e9f8ebd81504d20501cbbe1207f50113f7b6ec1409a205019b8bd112239a010c8efbd01323a00101eae0e0134b021815071816948814010316948814040116948814040101ddc48c15040801ddc48c1501060a9fce1302af0202c0eb1304020cadda1302ab0101e08292153b0802bbaa1302a20302bbda1302a7060c98f2d11222cd1303e61006fb0116db110783020296880f21ba0301dddee81502a90313cbddc01402a8021e96a6c81402ab0202bbda1302a80401e89b9a801506091697c01402a0041786e4e11402ed0401e9f8f9801502be1401e382fc131a1c13b5c6fb140207019eba1206af0201e89b9feb150e0213b5c6fe140d0301e89b9feb150b0301e89b9feb15090e05d31101ba0127c01202920305d315070205d315060a05cad3eff315042901b1a7fb1222f1010480121a1513d9931121a90101b1a2b81221ad2611cb9815121113d0fba799152392140fb7ce14052022f31104d80113d9931120aa050e86a2b814040c01f2f11204d0150decb9cd1320b00501cbd71301d107078ed881142c12019deaf21404e80101a0f6e91405c9010cced7f01505cd0111f1e2be8314209802108893b7961521c41027c0120c0327b71401bb0302bb831501ca0702bbbc13070102bbbc13040116
                else
                  0x1e89b9a8015030101e89b9a8015030101e89b9a8015030713b5c680140a0113b5c68014060113b5c680140d0101e89b9a8015111401e89b9a8015010413b5c68014080101e89b9a8015171901e89b9a8015020101e89b9a8015020601e382e013302227b014160f01e382e0130a0b01e382e013060713b5c68014010313b5c68014050113b5c68014030117acd8e0a014300101e89b9a801504031799a39aa0142c0313b5c68014030101e89b9a8015030a13b5c68014070113b5c68014090113b5c68014090101e89b9a80150c0d01e89b9a8015030101e89b9a8015010501e89b9a8015010305ed156b0105d31502ad0301e382e013070801e382e01316021799a39aa014011613b5c68014040113b5c68014040101e89b9a8015050613b5c68014010301e89b9a8015010b13b5c68014090113b5c680140f0113b5c68014140101e89b9a8015191a13b5c68014020302c4e1ecdd9215110301e89b9a8015020101e89b9a8015020302c4e1ece2e11501d50201e89b9a8015020301e89b9a8015030101e89b9a8015010705d31501c90f13b5c680141d0113b5c680143b0101e89b9a80155d5e13b5c68014070813b5c68014040501e89b9a8015030101e89b9a8015010601e89b9a8015010201e89b9a8015030101e89b9a8015010901e89b9a8015060101e89b9a8015080101e89b9a80150a0101e89b9a80150a0102bb98150601181517061a150d0301e89b9a8015010201e89b9a8015030101e89b9a8015010601e89b9a8015010401e89b9a8015010401e89b9a8015060701e89b9a8015020301e89b9a8015040101e89b9a8015020101e89b9a8015030901e89b9a8015030101e89b9a8015030701e89b9a8015020101e89b9a8015021202c1aa120c0e05e910080901ecca1201d50102c0d8121901021218014ee014680613a1ee8015630a05d3142c0218121107139bbfb915310327c0152802139b9881152c0602fdc3e41403882927c015010227c01501220188141e2103e414130e181507151810330702c89412670379110a0105d31201e40203db82a21401e4112fffe01301dc0205d31201ea02068c1057021810170701f38114039f0902c9a1123d0629d7114e0202d4a812410316948815140e169482150b071696e41510080384150a1102bb9e1401db0303bdc314110202c0eb14030201a4a0140d080a9a811401f00e13b5c68315040213b5c68315031027c01301970d01e382fb14140802bbdb1401920213cbddc6157f3101edb4137f2c0480130a2501edb4133c0b16d9a8155a2478157a037815780f791523047815670618142d11181421170015290318140d08018615023f06e3110ad10b01a28ed0110af8090cae1510031384b0aa150e1601ddbf8814020501ddbf8814050101ddbf881402011384b08c1504051384b08c
          else
            if index < 72 then
              if index < 71 then
                0x80150a0b01e89b9a8015030101e89b9a8015010501e89b9a801501051799a399881408011799b9ac88144302169380146701169381146c0101ddbe8015710402c4e3ca948c15370101ddbe8015360102c4e3ca948c153a0101ddbe8015390202c4e3ca948c15630102c4e3ca948c155c0101ddbe80155b0101ddbe801560021799a3998814020302c6ca87f08c15390101e89b9a801538031799b9ac881409011693801408011799b9ac88140c01169380140b0101ddbe801517021799a3998814050401ddbe801514021799a3998814080701ddbe8015100202c4e1ecd68c15010202bb8015280102c4e1ecd68c15010402c4e1ecd68c15020302c4e1ecd68c1504061799a399881403041799a3998814080902c4e1ecd68c15010202c4e1ecd68c15010402c4e1ecd68c15020302c4e1ecd68c15030502c4e1ecd68c15010d1799a39988140d011799a3998814060102c4e1ecd68c150e0f02c4e1ecd68c15140102c6ca87f2b81503d11813b5c68314060213b5c68314050916ed8012222c0215061001e382e013040101e382e013080113b5c680140a161da81509051da815051816ed801202017b14070613b5c68014010616ed8012170c05d315042301e89b9a8615150201e89b9a87150a0601e89b9a8715050201e89b9a86150c1416ed801201b45801ddbe831502120fe48dc514094b78144c0105d015570201e382e013080101e382e0130b0113b5c680141304181314017814290228a81405017a14420105d0154c0905d1153b0201e382e013040501e382e013020301e382e013020313b5c68014010301e89b9a801501047814130213b5c68014060713b5c68014040113b5c68014020101e89b9a8015030501e89b9a8015020401e89b9a8015040101e89b9a8015020101e89b9a8015030501e89b9a8015010713b5c68014020101e89b9a8015040501e89b9a8015010601e89b9a8015011b781405c20216ed80120f0116ed8012320101e382e01301f7011ea014029f0101d1a71502a70202bb801502ba07061201fb01181302b91a181302ab05781405c5021384aa901201dc0101e4b3f8d41302aa0201e4b3f8bc1303cf0305d31505ca3d02c0d215070902c0d5155b0905d315058a1005d31504ff0302c4e1ecde881504d42002bb801501890c011501fe3405d31504a30316ed80120e0b01e4b3f8d413600201e4b3f8bc1302850216ed8012020101e4b3f8d61302890201e4b3f8bc13029b0218136a0201e382e013372202c4e1ece2fa1501be054e8799861501831101e382e013121301e382e0130a0b13b5c68014010202c4e1ecdea11501ae0113b5c68014050113b5c68014020101e89b9a8015050701e89b9a801502051799a39aa71401cf0213b5c68014070813b5c68014030102c4e1efa4a81501b50401e89b9a80150106
              else
                0xf6801302031799a39886147302179ce812070101e5f68013240102c4e1ecd09b15730302c4e1ecd09c150d0301e5f68013641b1799a39886145b0102c4e1ecd09b1562050214018a010915018b1002c4e1ecd09b1550060115122d13cf8a90140e0513cf8a9014040113cf8a90140b0101ea969c8015120313cf8a9014110101ea969c8015170105d91501b30e05d91501a70405d91501a40102c4e1edc0f01502c60401ea969c8015010201ea969c8015020101ea969c8015020302c4e1ecd09915010602cfa01101ae0704bd13071a02c4e1ecd0c21502ac1e02c4e1ecd0da1502a74702c4e1ecd0da1501f22502c4e1ecd0da1501c804179ce812060901ea969c80150109179ce8123f0316938315043d01e5f68013120601e5f68013060113cf8a9014170613cf8a90141c1d01ea969c8015080201ea969c8015030101ea969c8015060101ea969c8015060201ea969c8015060101ea969c8015060701ea969c8015010501e5f680133c0b028de515023213cf8a9014150913cf8a9014060113cf8a90140e0113cf8a90140f0101ea969c80150f011815210313cf8a9014120113cf8a90141c0101ea969c8015230105e8151d03061424011815320906141c0118152c1513cf8a9014040113cf8a9014050613cf8a9014020302c6cc82ecbc151f0102c4e1ecd0bc151e031815100201ea969c8015030101ea969c8015060801ea969c8015020101ea969c801502030215110301ea969c8015020101ea969c8015030501ea969c8015020101ea969c8015020501ea969c8015010b27c8120d1478101d1201de92b015070c05d4142d0627c2152d6f27b312474802bb901302071799a3988014140202bb901307061799a398801410041693bc14010601ddc0a01501031693bc14030501ddc0a015010d02c4e1ecd080151b021693bc14080a01ddc0a015010401ddc0a015010301ddc0a015030e01ddbe8311059f0201e0869211110101ddbe821110011384aa861201a00202c8901101832f01c1cedcc514062c5bb3a61301de1a1799a398fe14010702c4e1ecd5e81501051384aa8612370101e4b3f89b1301a60213b5c681140c0101e89b9a8315120713b5c68114050201e89b9a83150e0401e89b9a8315060d16ed8012190101e382e01301881410f41505f92102bf8315063101c0b2ba851506100987aacae81501f31301e382e013080901e382e01321021799a398fa14010e01e4b3f89913051201e4b3f89913120101e382e013020301e382e013030413b5c68014040113b5c68014020101e89b9a8015030501e89b9a8015010413b5c680140203301404f50101e89b9a8015030101e89b9a8015010513b5c68014080113b5c68014050113b5c68014070113b5c68014080101e89b9a8015090d13b5c68014040113b5c68014050101e89b9a
            else
              if index < 73 then
                0xc0153302059db0150e0317c2e6e9d815295529d00f02816b02c8911003811a01efa7aad31403e90716ed821102ed0a08f7b4f5da147001748c9c908a15713a0115051217c2e794881503863701ddbe89140291021693831303890216ed80114d0227b0110a0227b011130213bfdac713400501e388b112530d01ddbe861418061384aa9b15130214a6e19613301218b6f4e2fc151d0a1384aada1502f00716ed80112c02139abd9b150402139abd9b15030b1384aadb1503980501eafdd0e21403dc0b01ddbe901402f20b1384aada1502ec061693831302f12901e89b9a86141d0201e89b9a86141f0301e9f8d8911402d10117d5eb92dc1502d10317c2e6e89b151a0701e89b9a8714080117c2e6e89b15150201e89b9a8714060117c2e6e89b15140617c2e6e89b15101601ddbe901402b5031384aaaa1502b4041384aada1502b4031d881529151384aada1502a42b01ddbe8a14028a011384aada1502926505d015091111cb9814120505d315043400142101001523018001ddbe9014010501ddbe9014010202bbf81410071384aabc15010305d015070201ddbe901402011384b08c15140905d01511031384aabc15010401ddbe901403011384aabc15041802bbbc12020102bb8314050401ddcb9014010216939015010d16948a1302b0071b142e0971c88e143a0701ddc3eb140e181384ab841503ea091b1408061384d6881503f41c27ddf81304a7091693c81304871401f388140516068c12020101ddbe8314050402c8901401021384aa9015012d03e0142b260eb8fdb5fb15020f16938013060e01ddbe811405011384aa83150c051384aa8315080d27b011120927b0111a211384aa9b15081601ddbe8a1401ef011384aada1501f0051384aada1501ee0b37131c0f01ddbe8a1401de011384aada1501df2c1384aada1501c5151693831301ba0b1693831301b4051693831301b8071693831301b80201ddbe901401b85c1b15047e01ddbe9014060101ddbe90140c011384aabc150d161384aabc1501021384aabc1501091384aabc1502011384aabc15020d13c9ece314020702cd98110522001101910601e5a1d013030d13c9ece014010501e9e7bb8015010806a20f28011e871209910802c4e28ac19b1502a00402c4e28cfc9815029c1301f7dc1308f51c2abc100f1602cd9811052701e5a1d013040813c9ece014010601e9e7bb8015010702cd9811100474d6b01508b80274d6b01508b80b13c9ece014332306c81206d0012cce8a1406e10103bdbac21506eb0401e9e7bb8315171501ebecaeb21506d2082af21002011384aa801203e80201e4b3f8831303f1022af2102b0101e4b3f89c13062901ddbe8011620202cfa0116020021303ba0c1799a3a48014691c1799a3a480144e0b02c4e1eda3b815440e179ce812170101e5
              else
                if index < 74 then
                  0x1a13d9931107bc050e86a2b814030e0decb9cd1307d50501cbd71301d50d11f1e2be831407cc02108893b7961508f81027c012040505d01301800202bb831501e30301ddcb9015010727c0120e0102bb98154c0602bb831501d60c05b1a5a814161128ae14690f02c0d0155b0327c0120d0127c012190127c0120f0102bbbc132d081087fdb0d01506fb07108daec6831406e10a181508031915081227c0120b0a05d0130d0402bbbc13030402bbbc1305061695a014010211ecc7af981508d3011695a014010301ddcb9015010b02bbbc13020627b014770202bbbc133a0b13b5c8c814600101e9f8f9aa156f0913b5c8c8145e0101e9f8f9aa15690601e89ba8c415520301bebad5811407a50111ed9199991507aa0d01d1bfa6b01407bf0113d1d3f4ad1507c50d1695a01403081695a014030401ddcb901501041695a01406011695a0140c011695a014070101ddcb90150e0f1695a014040501ddcb9015010201ddcb9015011201ddcb90150d0301e89bb4e215020301e89bb4e215030101e89bb4e215050e1790d3110d1201e5a1e012041c17d4ba87931507151790d011070b17d4b9fa83150b0217d4b9fa83150a1127b0120b0d1693d214010a01e5f680120f0627b3122c0801eaacafda141b0217d9e8cbd215291c27b315040c01c092a7901405ac0502bb901301051693bc14020b2af20f1e1113e5d012420101b1f4ac13451a179ce811080111aacc1251081b150c0213cf8a9013020118a3da85ee154c0201ea969c8014010317d88b89801501050198d4c8b015420118b6deafd015410117d88b89801501221384aa831502281384aabc1501051b1409021b140b1530e3a58dc81501fc0302bba81201fe022ef383110d0201ddcaf61403e60c03dcb1b5cb14050705d5c595d91501e413309cabbd93150f1801e5c3d81201980216ed8311019b0428a8110e0205d010270a01e9fbae8014018f0301e89b9cfa1401f40601e89b9ce81401ec0117c2e6f9d01501ef1113b5f0f2137a0d01a5a3e793a61503dc020cdbd0d3d41403d70202bbd212031405d115052d01e9fbae801418130d11710101e383a01237230c1201c5191b8bdb90b0152d02028ea698ea14019d1c018a133b0301e89bb19a1401aa031c12410327b0133909028ea687bb14481401e89bab82147c0701e89bb19c14019b081b12019f0c17d5ecdbb61577090ec09ad3ef140b0305eb140c0605eb140b1228b815010216938015020428b815012703150a3c17c2e8b79215010217c2e8b79215011b018813072629d015010629d0150208068c1413060015040e29d015010229d015010429d015040129d015020129d015030429d015010429d015021f17c2e6f59315070217fdd1cbb31501ae0b01e89b9ada14360217c2e6ecc015350217c2e6ecc015340217c2e6ec
                else
                  0x1b0d01cc0802c1aa110f1116c00f0ce30105e90f080902ea1001c40101dff9fb130a0201dff9fb130b0201e0ef991301bd0416cba31201be0b01e696adb4156a0802bbda154503139b978014700301a396100cdd0108d9c9e8120dd5020a9493110cdf011b1001ab0101801101bd0105d0131e0b139bbfb914550302bbda154803139b9881144f0101e696fb8115630601e78095801501c50308e9ced0130cba0b02bbaa153d1b0ab787e8120d8f0172d9fbd2130d930104fcd81464024ff41366042cd3c015711d01e6ea82e0154f0227c014010527c014010201e6d3efe015460227c014010502bbbc150109780e089a0105d00f09be2127b412070c0ae2cb97e0140ca41f27b312161708d49080130ebd0102bb901303045f9cdbf1140eb9071693bc14020a180f380201e5bde01302b30101e5bde01302b40113cbd9801402b60302cde01103e50379100e0105d31102e10203db82a21302e1031b15040e05d21101ca012fffe01202dd0205d31102f702068c0f018402180f1e1402c9a11163015de9f01503bb0829d710018002729aa582140af8030184f5f0120ae8010ab18b80130afc0213e4a790146d0213ce97b11403af0101ebeca9da156b0b27b712050102bb9b13180501e9f8f8e81504ed0502bb9b131502019b8bd1120ad8010c8efbd0130ade0101eae0e013521e16948814020416948814040116948814040101ddc48c15040801ddc48c15010605d31102d3020a9fce1302db0202c0eb1304020cadda1302d70101e9fb9c9215340802bbaa1302ce0302bbda1302d3060c98f2d1120a84130296880f08f40301dddee81502d10313cbddc01402d0021e96a6c81402d20202bbda1302cf101697c01402c4041786e4e11403821b73f98be4140be32205d31101f60127c01202ab1401e9fba09315040813cc82dd1401ad0101e9fba0d01501ad3705d315050905cad3eff315042201b1a7fb1209f7010480120e0913d9931108bb0101b1a2b81208bf1d07150b140e1508210fb7ce1405
  else 0

noncomputable def retainedMask : Nat := 0x1002002400000000000004000000800000040122844a008000005203a00850000000084200800000088000000080100000040000408001070808410001c0200008000080000000000000000005a000000000000a004840000080000200000000200010680612400004a620000000001040800808000001000000441200900810a20a48188000100000000000891a01222150485044c000020100800002000010003000048000008000002050210404000000080000214910004400020000082004002200000020800000000800800040000a18000200000800000001040c080c2388084a4003010000200000408a8000000408400118809202001000842288010024a0605200000008000180281000900a83a1000000001000000100000005e000000000000000000000000008000000000000000000000000000000000001000000000021400000001002000001800004cb000400020000000000000000188a5404002000000002000800000000000000210000000000000a000402001000000000108012406000a202000100802000010804160107080004500000000000080008010040000000000010000228000000000000000000009000100080c00000810040008000000000000010000000000000000000000000000000000000800000400005200a0000c0210081400000000040a00a00c0020080000000020042000000000004000000008008000002002104000010000000000001000808020000000020000200000000000000000011004018000100e000000008000002118480a85340000805000000000000000000000000000002c0000008110202000400000000020010400400827e80005000000800428000825810034214802234518c000011000040190000000000041000000000012000000000000140000000090004418900000488420000010000000001000000000000000081040030628000002000000004000000000002000000201110004004447291805a80a09880080040014829484ac1508d00033cb0000080180000000020002000848000061000104000020400000000603000000000000000000000000400000200000000000001010011408494c211c6390928a00000000004000000004000000000000000010000000000000000000000080000000100024000008040000204004080142a2202240700242110028102300000000200010120586864009c98890440000835200004082090613400020000000800408014000840820213098004da6110091c83c6000000200800000100100000080822800000c000000001000005000000004020000080800000840050122222041800000000002000000000000a09000100010000018000840000008042000000000300002124000102001a00000000000018020b40000000000004010222a202004026104000000402000100000002000008000e000000000000000001801144060100400082108080200000040000000400000002800083841082000380400000200120020004001100000f00019080000002000000008000000000000800c24800000228c4000000001000000001020414880008504200024000102110249224000008000101000269408718412a092b22260040881480052018140020020000000010000000800200800a400201104030000000000000021a800000000004000001040202108088000000000000000400001000040008441008800100e0020800000000000000000000000000092000000140000000014000004000001090400000402010000020000080820000040000000000000288000000000000000010800200080844090000480000080000020502104040004000000000a001020000000000000000000000000010000008000021000042010011000080000008400000000000180408000008000000020108000000014000000000000100000000000000002000004100000000000800000000000080000001000000000000000000000000000600000800000000000001000000400020013000080a00000000308194a0008000000000000010400000000000000000000000000030010000120000028420000000000008027000200004000800601000000000000021a00280000000000b10008003200000081442000008c80900000c40080001000060330000040000300000400a0000000000000800000019b0019000010000003096008804a81040200420d0000002c50900000020800000000800800040000a58000200000800000001040c080c2308084a4003010000200000408a800000040840011880920200100084228801002400205200040008000180281000900a83a1000200402200068a0c20582000000000054000000b00200000900000c040004040000044200984480a0040c0440000030000000200000000010012008101000400208002004008000100002000000040004820000000008000000001000000001000004000000000000000005000202000000000000000001848301200004000000045200080008000820080200080000400000000000000000028008086000001000c1400000008008000000002000000214901000000000000000000000002801000010a941001004000052000000000000000800000020000100000000000d0800080400000000009000400080000000000000000080000000000000042044000800000000200000000040000040000000044004000002001000001000800800000000000000010242080060140080004004020a1a0000008000000200810c00000900418c000003010600040000000800000022010345a0000080410120101000021503000000002050284c00010002000000000000000000160000002822102c8000084000040100090a9100000000038400820000000800000100800040040000008900000000000500000001000000288400005a01002000822130003000000200000000000000024000000a14000192000000000000000000001001000000000004000000080000000000008000001000080100030810048c80b08814808001200001000802000000102ec440030010020000002000000800420004000001121c090000040141400281d08a2c64004a24121405080000000400800900000000000001000000200000010048a112802000001480e8021400000002108020000002200000002004000001000010200041c20210400070080002000020000000000000000001680000000000028012100000200000800000000800041a018490000129880000000004102002020000004000001104802402042882920620000400000000002246804888541214113000008040200000800004000c000120000020000008140841010000000200000852440011000080000208010008800000082000000002002000100002860000800002000000004103020308e202129000c040000800001022a0000001021000462024808004002108a2004009281814800000020000600a04002402a0e8400000000400000040000001780000000000000000000000000200000000000000000000000000000000000040000000000850000000040080000060000132c001000080000000000000000622950100080000000080020000000000000008400000000000028001008004000000000420049018002880800040200800004201058041c2000114000000000002000200401000000000000400008a0000000000000000000024000400203000002040100020000000000000040000000000000000000000000000000000002000001000014802800030084020500000000010280280300010000000200080108000000000010001040000000400420800000000040000000000004002001000000001000010000000000000000000880200c000080700000000400000108c2405429a04000201400000000000000000000000000000b000000202000400000000020010400400827e80220400140000020010a00020960400d08520088d1463000004400010064000000000010400000000004800000000000050000000024001106240000122108000010000000001000000000000000081040030628000002000000004000000000002000000201110004004447291805a80a09880080040014829484ac1508d00033cb0000080000208000040800000000c0600000000000000000000000080000040000000000000202002281092984238c721251401800000000200020008480000610000000001000000001000000000000000004000000000000000000000020000000040009000002010000081001020050a88808901c009084400a0408c0000000080004048161a1900272622411000020d480001020824184d00008000000200102005000210208084c26001369844024720f18000000004000000000100000000000000000002420000000001020000000000a8108164000000000000000000000000001004088a91000000000384c208110000000001020000000000a8108164000000000000000000000000001004088a91000000000384c208110000000000000008800008004400021000421204846280421209130860000000028400000000000000000000000004000404114000000000800000000000002004140001288000100800010020a00009440000002600000810800000000000000000000000000000000000000000000280000210000100000000001220001c030088110000000020040a012028200a10480840180000000000000000000000000000040000000000000000000000000000000008482202000022000000020000000000000000000000000000004008000081c0000000000080a00000000000042030080000000000000000000000000000000000000000000000080120040030c40280000000005100200000004a100000400000002020000000000000000000000000000000000000020240000001000000000000000000000000000020428401440500140a000a0000000000000000000000000400000000000000000000000000000000000008482202000044000000040000000000000000000000000000004008000081c0000000000080a000000000000000000000000000000000000000000004009002001862014000000000001080c0200000000000014400000000204a100002000000010100000000000000000000000000000000000000048010000000000000000000000200000000000020428401440500140a000a00020001000000000000300000000000020000000000000042000000400000000000a0000400000000104441800000180092000288400000000000000000000000000000000000000000000000000000000000000000000420000000000000000010000080200000000000000000000000000000000000000000000000000000000400080008408020080020001000000000000018000400000000000001200800000004004000000000000000000010444180000030009200028841000900000000008800000100000000000280002000000800000010000010000000000000000000000002008010000000000000000000000000000000000000004100000000210001000000000000000000000004420000000000000000400000080200000000000000000000000400040004020800000041104080003100620008107d010404000800000020000000000082020000002000000000000040000000400000200000000001000004000000000100000028800000000000005000000000000000000000000000000008000000000000080020000008000000404000892020000000000100002000000020000010001000000040000000000100240000004000000000020000080000000002000000510000000000000002000000000000000000280000000000080000000000000800200000080000004040008904c020010a01801000000000000000000000400000200200000002806004000400000000001000000100004000002002000000000080004000402c4200002000000004001000001000008100100006200400106000001000100000008000517c08000000800800000000000000080005420000000080000000000f0000000c000001039cd000009005004000840008c8800008000480000604a09011000010003000b080880100084a40000100230000802000000008800008104004610220004534661129a00002342280113080540480010000001100000000800000040828000040048000000002000000000001000000042450894011480e8021400000210802000000400000000000420041c4108200038040004000040000004000000012100000400001000000000002003092000024620000000000805000010000440401201021105240800100000020008a0124854125c44c00000000000000000000000e0140000000090000000000000000000200000010002080000000000000000000400000000100800000000000021088000000000a088811282020000000080202210000000000000000000000000000000800001000000004000000040201000000000040080200800000000050000048000008000002050210404000000000000040429102004800102028e11c108090821318000000000001000009800808200080000000000480400220a00000082000000002002000100002860000800002000000004103020308e202129000c040000800001022a0000001021000462024808004002108a2004009200814800100020000600a04002402a0e8408000020000000000000000100000000001000000400000010a3008606000105088214300000000000000800002000000001640000000000020000400800010000000000020902080043c7822060004009014c224282a11a002078c243500221400000000000220000001082a088502c800100000020100100228548400010400040000000000000910100020000108010000800000000000000254c00000078500000000000000000000000000000000004000801010a910080001000000098023832000080010004000220404024104d000002220000080000001000000000000002000000000000000000400920000000004008020028000000000000000000400002614404401000000000001000000000020000021000000080a1102120aa000001242304080000000000000010020000000000000080004100000400001000400042000a241051540000000000000000000000000000000000000000000000000040080000c0000000000000010080100108110400000082aa30910000000000000000004000000000000000000000000000008020000000000000000000000008006051008020c1001400000000080001000000060060201103449020000002050100810104d0080820122085010240201086c811041110880442241404121a80c2448640289402000000000000200000000102000005008742000c08009000000000000014000000000000100002101000000000000000000000000000000000000000000000000000000800100000000000000000000000000008008102d00000c00000000008000081000000c900203002000000000000008100080c0000000000000000000000000000000000000000000000000000000000001000000000008000080010120000082020200000000000010000000000c0000001143a1000002220000000000140001820012000000000000000000000000002000042000000000000000840000080020000020220000000000004051000000090120000160ca400004000000000040100000020001180000000004000080000000080001040048000000000000000000000000064000000000000008000870000000040000880000000080000040000782000004011a8880060804100408400102020024110110140400000000000000000000800000000000000030000000000000000000000c004000000000000000000090000000100000000004080008000010000000000000000000000000000000040000000002000000020260000000041800000900400000000000000000000000000000000000100000000000040000000000101800100008042000080000800100000048000000000000208000002000000000000000000000010000000000100000000000000000000000000090008000000000000000000000000000000000000100004000000040080024800029000c0c0000200000000000000004800000004020000004804000008000000000009041002008d5a040000000000000000000000200000000000000000000000000000000010200100009100020000000080000000000000000900200080400440400082b20002000000014000000000000000000000000000000002040000607002a0000800000000988185040220000000000414000000040000000020000000000000000000000000000000000000010002000000000000000000000000000000028000000090081000000004020000010008049400000200001000000000200000000000000000000000200040000400000802000000000000000000000000000000000010000000000000000000000004000180000072001034d081081102200000284000000020000001000000a000000000000000008000000400000000000000040010001000000000000000000000002000800000000000400020000808000000800008800010002060808020000004008400008020600400040101000804004510020180000201221010280080000818920422888094100000000000000080000800044000023082004000000000449008000000000000000000410000004000000080980000000030201000000021800000000040000000000000000000000000000000000000020004000000010400008000000002040008000c800208000011000040088000880000000014424620211000000008000c10200000000000000000000000000000001000000000000000000000a00000000600000288000000620000000000000000000010000000140000001800000000000002000002000000200000000000000000000000000000004000000004000008000080000000000000004a000000000000000009008200000008000200a8000000001300000000000000000008000000024400000000000098000000000800000000000000000000000000000000000000000000000000050000000000000000000010000000000000000000580008000000004000800000c1001005080400000000000000000000040000024a0c00000000004021100000400008001001c00020230000000000200248a0500000010000000000000000004080400004200980000004000000100000000000000010000000000000000000000000010000000000008400000000008000000000000000000001000000000000000001000040420109080000000080040000000000000000000000008000800001003a0000000000000000000000000020846800800000000000088440000010000000000000000200c800000080d8002080080000000000001000000000000000088440203000000001100000000000000000000030000000000004000000000000000000000004000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000100000000000000000000000000000040000040001000000001400000000000000000000000000040000000000000200000000001000000000000004000000000000000000010000000200008102000008000000b0000064442002009004000000000108828000000000100000000000001020800200080002040000004000000080000010000050001000000008142004080120000010000000000000000000000000000004000000000000000000080000000000200000012000007000000000000002000000000000000200000000000000000000000040000000001000000000000000000000000001080000018000000000000c00000000010044228000000000000004200000000008000001000400000000000000000000000000000100000400000200080000004000001000000000012000000000000208001c020020000000000000000000000000000000100000000000000000800000000006000000004000000001000000000000000000400400000000000000000100000000000000000000000000000000008000100000000000001080000008000000000000000000000000000000000000000040000000000000000000000000000000000000000004000000000000000000000000008000000000000440000000008000000000000000000000000000000000000000000008a0000000000000060002000001080000000000004004000000e4000000000000000000000000000000880020000200001000040000010020410820400000000000000800009010100182124209000400000400000008c93000000004000000000000000044008000040068000234000000508002000080001000001089400c000400800201010802a840000060012000000020400008000000488000000001810808060200000000400004020004019080000309280000008000082000000880400000000120008010840008000000000000000040000002000000000008000000008000000080000118c00000a00001c0000e220000000014000100008000000010122085104001280000000020a00d000000800300002030000000800000000008088000000000010000000002000000108401004100401200011024042001029041088802044940204228934011009400000001049008a240460a0ac40212200004051d048a00112828b00080000c0002200448000000600080000000000000000000000c0008420000040080000100010210000000004100c000c0020000000000000808008401060000102001000000101101801002220000004080000000000000000000000001000100800000004000010004018800000000010100000000140102040080200000440020400620000000000000000802000000040800001800000208000100900a002c00000000000000000000000000000000000000000000000000000008000000000000000000810000040000101000800000010000010080000000000000000000000001140000008000000020000000000000000000210000000001080000000000080200000000000000011000000110000488000400000000080004000000040040000080201080004200800800000000200000308014000100088080000008000040090026080000200000000000000104000000000000000000100000000000000000000000000000000000e0002040014008000000000010000000088000002000900200000000000000000000000000000000000000000000000100000000271d6008180842100002018184c0000200004000000000000000001000000000000020001000a482820200002000000008001020000200048000000000000000000004210800000000000000800000000000000000000100000000002020000200000000000000000000800000000000000000000000000000000000400800000000000000000000080000000040004000000000000000000000000040002000000300008000000000000100600400000000020444000006000040000000008000000001000000004000220400000000880000020001010038802010000100000000000000000000000000000000100002000000000000040000420000000000000000000000020000000000000000000000000000000000000000400020000040200040000000000000000000000000000000000000000000221028090000008000000000800020000008020000000000000042020000810100000100000000000000000000000000001000000000000000000000000000000000050a002080000004000000000800020000021000000000000020c001001000080000000008000000000000000000002050000000000000000000000000000c0082000051c80000000000000000200020000000a20000000002100000420200000000000000008000080800000000000001000000000080110000000000000060580100030208000000000040000100000000004080000000000200000058280000000002000000000000000000000800000000000000001200080000000080000000000044000000000008005020230020000000000000100000040140080040000800400010000001080000000000000010000000800200000000000040000000000000002000000200000000000000040000002000000000000000000000020040000880000800240000400800000108200120080000010000a800000000008040000000400000000000004000000400000040080000108410540200000000000024440224602002011042110a01001000000080451408380008000202018000001a001080821cc088a004201c00860d00811000000080280010100008040000000000000000000800000000000000000000002000000001000000000000400000008000200080008002009948e1000000008252000000000008020002000000100202008000000224480000054020000000800000010220000401020000040000002000801012020040420c000000100080000610001000000001004004000000000100000008080021080000000000081040404430100000000001100820000000000000000000000008601000000080000020000002404010000200004200000201030200121a00040001080000400004040100080480000080085000810800d0008000200000240000001000140000000000000000000000100000080000000000000000000008001c044071000000011108800002800154817a4080900280010012200000004080000000000000000000080000000041400800010000000020a1011080000201a03201040022008403080100414a50021a946921510000000000000040000000000000000210000000000000008d0080000000000000100000000000009000020000000000000200000000840000900000100000001000090a810000020000014100010000000000080002000000081000200000000000040182000000000000000240000010408100450000008400050000804024202081408214000000000a0000404020090110042000010010000049000040404408840900010020406000239440140080002100084448001001101404010000220000000000000000400000000000000200008000000000002308025120801060804000904000c20200000000000805640004110c00400604007560c38000024040001282040400400a9a840101047208020000000000000000000224800000020408410144244008040c00404200021224050400200120423102254062a8010d44802414120020920000000000010000a8400000001000000000070000000c000001039cd000009005004000840008c8800008000480000010004c02000022405081400110000080084005180880100084a40000080230000802000000008800229a331094d000011a11400898402a024000800000000000000000104880000008800000208088000010040000000004046082054400000080000028004090440000021001100110480002004014000000000010210000000228800000000000000000000040000000024104000000000000001220000000400004040040000000000000000000c000000008100000000000002020000000000000014020000000000020014000006a542000000000000000000001200040000000000000064002000210020002100000001428400080000100111400000060a10804a244002980028a02400000840000800000000000000000000000000000000000040001000400100000000204000080000000000000000000000020000000000000000000004040002002c00000000010810000800000000000000000010000000000000000000000000000200290002800b08800000020000010200500001000201180000000504298000214110b108000001080000000400000002042c0000000000000000000000000000000000000000800000000000000000008000000000010004004200800000000000000000000000800000000000000000000040000400000020a400000040000000040230022000000000000101000000000000200400000000000201040010040c80000000000080000000000004090300010260080000000a822140b2000000040000010020d50841000708000800000000000000000885020040244100000080000582280890000000000000000000002000000144008204200002082610026000000000a0000002052100c3a000042800080008010a000000000242114531d00002104201200200000000040000000650823a040000000080100000000000008e405121400658040000000000000000000000000000080200000000000000000000000001180000000000000000000000020040000000000000100000810008000002004000080011204144c68000000000000000210000000008013000000000000000402004004204410421b20088420222100a020486a09080820908405128480000000180000000000000000000000000000000000000000000000000000000000004000190000010015000000150200d88001000000000000000000000840080000000811152602260019000009000029a00800000002401000000020000240108104200000800000000000000000000008010011044000020004808000040005054102000000022484a40000000000000000021400058090010041220300200484024201520082c00080040000008001000000000000418a0000001210440850001000001080924602880000000000080000800000000000000000068000000000000000000000000000000000010008104800000080000002013004000410000000000080000900000000000040000000000000000000000600000c00000810810000000a242000a494c42900000000000000000a0104018048000000020000020000020000200040020000000000000000000040404000000000000200004000200000001100540000320000000000000000800000008000000020008000140004082200030000480c18001000002081040000000c0004000000000000000000000000000800000006e000011280000000001000000000000000000000000000000000081100520404800000400400802001000000800041a4c10008000000200000200000200000800400200000000000000000000202020000000000010000020002000000011005400001c000000000000000040000000000004002000001010400024110001800202403400080000104082000000060000000000000000000000010000000400000003700000894000000000080000000000000000000000000000000004002832020240000020020040100080000000010693048004000000000000000000000000000000004000000000000000000000410000400000000200000000000000000000041000020022002200001000000013044840200a040400040000000102292241068280208080200010000000000000000030000000000120000000000000100000000000000820022000000000000000000000a00000040800400000001000000000000000000004000008006c200200000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000800000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000100000010020000000000000000000000000000000600000240000060020000000080040000000000009004204100000000002a0420590000000000001004088a90800000001c2601002120000004010108000000000300000000500000000000000000000000000000000000008001000000000100020800000000000000000000000000000000000000000100000200040000000000000010210a00014803050000004000000000000000000000050010002440000020000000000000008807000000d00920002a8000002015410143400100000000000400000000000000000000080000000000000040000000000008000000000000000000000008e000000880420081000000000000000100000000000000000000000000000000000000100000000000200000000000000000200000000000002200000000004000000000000000000008000000000000000000000000000000000000200000000000001000000000000000000000080000000000004000000000012000000000000000010020002200000000000200000060000000800000000000000000000000000000000004000000000000000000008000000000000200062410110000100000000000000000000000000000000080000000000001000000000004000000004000800000e000000000000000000000000840010000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000028001000000000200000000000000000000000080000000000000000000000000000000000000800000000802000001000000040260011000800000100011000c600302a2002900100000000200000200005820800a0000000040000004002001000000000081000000000000000000000000000000000000000000000000000000000000000080080000000000000008000080000000000000000400000c0000400000000100000000000002c00022002400000000000000000000000000000000000000080000000000000000000800000000000000000000000000000000000010004000200000000000002000168000010110400000000010400108100020500010000000004000000000000200020000000000000000000000000000000000000000000000008000000000000000010040000002000000000000000100000000000000000000000000000000000000000000000000000000000000000000249100000000000012b80100001020040100000800000000010000000002020000000000400000000340000000280000800000020100900108141300301802108061008000000200890840000000000000000000000000000040000004000000000004000200000040000000000000000000000000010002205a00010001800000000000400102000001920040001c000000000000000800000000000000000000000000000000000080000000000000000000000000000000000000000000040010000000000000000000000000000000400000000000000000000400000400000000000000000000008000000040000000001000000000101200000000000c000800000000000000000101000000082400000000102000000000000000000000000000204000000000000000000000000000000000000000100020000000000080c00000040000000000000002400000002000000009200020000000000004140005a400d41000001000000000000000000002000000000000000000000000000000000000100208001024000200804000490120014800310c00000000400000000000000002401000402002100908a80100200000000000004880001004000000000020000020000000000000000000000000020001000000020100000000000000080000000000004040000400001000202400020040400000040004200000000000104080000000000000000000200a000000020000000000000000000000000000000000000040000000000010000020000000100000000000000060000000000000020002000000002608614101081400000000000000000000000000000000204001c00c004a000000500000001000010020000000020008049400000044008000000000008008000040000000000000000000000040008000080000000000000040000000000000000000000000000000000000000000000800002004018000000039008808808040a6c20800021410000000000000000001000000000008800000000000000800000000000000000020200004002028200000000000401000000000008000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000002200000400001100050004000000000000000000280000000100000000000000000000040200000000082000000000001004001100100000000000000000000000000008800040000000c100010000002000014000000000000800000000000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000400800100000000800020000000000002c8000000000000000000000000000204220000000000100000000000000000000000000000000000000000000000000000000010000000000000000000000000000010000000000000040000400130000020010022000110001150060000000812220081080800020188014400242228112810200000a2000000000000000000046500000c00210042000040821620000000000002003000000442000000000000000000004000240081000000001108800000000100000000000000000000000000000400000804004980984200000880000402002000000100000080000000000000000000082100800000100000000000000000008000080006120000000000000000000000001010000000000000000000008000000000000002000000000000000000000000100000000000000000000000001000000000000000000000002000000000004000002000000008000000f0088000000100e02000000008002200008000000800401800000000000000000000000000002080100200000000400000000000100200000000000000000000000000000200080000000000000000040000000000000000001000000800000000000400000000000000000000000000000000000000080000000000000000000000008000000000000000000000000000000000280000000000000000002000000000000000041000000e100100200008200002020002020000080044008400220004000000000000000000000200001000000000000000000006000000000000000000000000000000400000000010250108400000000000000000000001000000000000000000000000000000018000000004000000480000040000080000000000030000008000000008100040000000000000000000000000000000000808004000000004000000040000000000000004000000000000000000000000000000031000a0c0040010000000004010000004002021000004010004000002200240004002900040000a0810000200400000000000000000000000000000000600000000000000000100000000000040440440020000000000000000000000000000000000040000000120280008000000000000040000400000000004000000800801001048430800001200000008410030000000000000000000000000000000a104001291000000000000000100840252528810100000000002002018000008000000000000000000000000000004000029002190011830000103000000000000008a0e000000000000000080010800000008000000000800000000000000084011000080000000008000000102000000400000000000000000000108000200000004004004029000a00800000010000000000000000000110a00000000000000000000000000000000000002000000000000000000000000000000000000000400000000010000000000000000000000000000001000180160000000000000001610012400040004000000000000000000000000000000000000000000000000002000080c000000000000000000000020000000000000000000000000000000400000000000000000000000040000020000000000000000000000000000000000040000000006000000020010800a0002080500112000010820082411a0202001005148c052004000000000000100001401064000400000020000400200000000000000005003901044c200081090012840046800500000910402000000c0010008000008020200200000082000000192e05008c4a823061d0010000002000000080000400000000000000000000000000000008000000000080000010008000000404000000000000000002000000000000000000214100000000804208804224a00000400800000000002000100ae0800006800005000800010000522000284004c10004000100000902800000000001023c4c4c340100000000000000000000000000400000000000000002800000000000000000000010110044581000000000220948400002400003880020000000000008004000008080040008818000000006000000000000000060080000000000000000000000000042011018010003000000000100240004a000004001800908020000000000001000000000000000004100002040010080000000000000000000410880040008000000000000000000040000000000004100004800000000000000002000000000000000000000000210202000100000e000400000000a122200000000400a00000100200080020000040000000000000004200000000200000000000200008005000000000000800010000804002000002000000000000000000020000000000200801000000340000000004000080000000004041002000480000000002000000000028000000000100000000000000000000010000040402000000000000000000000000000000200000000008000000422480000000001800000000000000030040000000000000000000000000021008808880880222c00000000021825040004000c040000000000900012800000000480005c02948000e200080000000000000000082000008800004000000000000000000000800000000040080ca000008000000000000000000000000000808000000000000000e00040000000045422000004204040000800000000000000000000000000000000020000000004000000020c0421042000800204000000000000000200000000000000000000000800000000000002008010000804002000000000000020100000052a0081000000008000000000000000000021002000000000002001000020000640000028000000000000000800000000002000000000000000000000000000000000000020000000000000000008000000008081000000000000000000400800000000002000000000000000000800000080002000000020000000000000000000000000000000020000010030020000802000040040000000000000000040000000000000000000000000000000000000000000000000000000000000400000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000c0000000000000000000000020000010000000000000000000000000000000040000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000100040000000000001200000000000000000000000000000820000000000800000000000000000000000000000000000000000000000000000240000000000408000000000000100000000000000000000010001000000000000000000000000000000020000b100000420000054869010400000000000000000000000000000000000000000000120000010000000000000000000000000000020000000000000040008800000000000200400004000000000000000000000800800000000200004000400000000000000000000800000000000000000200400003800000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000009000000000008000000000000000000000000000203000000000000000000000000000000008000100000000000000000000000000000000004000005000000000000000000002400000000000000000004080000000000000000000000000000000000000000010820000000000000000000000000000000000000020000100000200080000000000002000400000000208000000010002000040000020800004000200000000000000000000000000000040000001010000000000000000000000000000000400020000000000000000000000200021800010211000005482004e20000000000000000000880000000000000004000000080000000000000000000000000000000000000000000000400000000000000000000000000000000010000000000000000000000880000000000000000000000000000000000000000200004001000c0000000000000000000000100000000000000000000021010480000000004002000000000000000100000000000000000000000800000000000000000000000000000000000001000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000002000000000000000000000000000000400000000000000400000000000000000200000000000200000000000000000000000000000008004000000800000000400000000200000000000000000000042020900000000000000000400000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000020100100080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000400c00000004000000000000000000000100000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000001000000000000000000000000000000000000000000004001000000002000000000000000800080002041201002000000000020000000000000000000000000000000000000000000000000000004000000000000000000000000000080000000000000000000000000000000000000000004000080200800000000000000000008000800000000020000000000000000004000000000000000500000420000082000080b4081200000000040010000030400040000008000100001002001000000200001000100800000080000800000000000000000800000000000000080000000000001000800000010000000040000010000210000000000000020200008000080200000000000000225002520100000000000000000000000000000000000000000000000080000000000000000040000000000002080000000000000000000000000800000000000020000000002000000000000080000100000000000000100000000000000000000000000000000000000000800000005000003420000000000040020000000000042020000000002080000000200000049009001002910c01004a00100000000000000000000000000000000000000000000110000004001000000000000000000000000000000000000000000004020000014000000000000000000000000000000000000000000000008000000000000000000000000000000001810000200000000000000000010002080012230023000923002020000000004510000004000000000800008c4400200000008000000280600000000000005000108000040002000200000000002000000000008000000000000000000200200850800100a084004002840000080010202614c2008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000940000000104000080400000400000000000000000000000000000010000808000080000000000000400000000000000000002000a000000000208000000000000088084000200100000008008420800000000828433c10020000000000800000000000000000000000000008000002000600004002000000000000000000000000000400000000000408220041840008000800082000000008000200000200000000000000000004000000000000000000040000800000000400000080084640100000011404000002010000000000020108202111000000002000000880200000000000000000000001000000000000000000000000000000000000000000000000008000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000002000080010100000000001020010300000048800004080890001000000400000000000210281400800408ca00040800004000004210001100000000040010000000002000800880000409002004500002128084004140088826021004a2000000000400000001044000000000000000000000010000000000008000000110400010000048400000001002040000000080280400000000001000000000000000000400000000000000000000000000000000101000000000000000000000000000000000000000000000000000810000800000200000000000000000000000004000000000000000000000000000000000008000000000000000000004000000000001a0000000000000000000000000002200000000000000000000000020000000000000000000058800200020110860a0000001000000000100000002004488240000000000a00000000080000000000000400000000a00000028c25120a20800000080600000000004000800000260000000040204200000010008010000004040460402000000000010815100280400000000008850000404080000250a4400080000004010002800000020400008400008600000000121282260004a00011202500000002040000040000000000090040000000000008000000000000000000000001000400000000000024601400400204000000000000080000000020461408040010000000000000000000000000000000000800000000000000000000200000000000000000000000080000400400000000000000000000000010000000000000000000000000000000000000004000000000000000001000000000000000000000000000000000000200000000000000000000820000100000080200100000020000000000000800000100000000000008c000000000000000000200000000000000000000001000000040100000000000000000000000000000000000080020000004000000000000000018002000000080400000180021200800000600000000011000000000000000000000010400000000000000000000000800000000000000200000030010804000228d000000400000000000000000000004000001000000000000040001000000002000400000000000000808000000000000000000000000000040000800000040000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100201000000000008000000040000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000800000100000000000000080000000040000000000000400008000020040081000000000000002000000000000000000000000000000040000000200000000000800000000000020100000001040000000000000400000140704200000210000000000010000000000020000000100380404c0000010000000000008000000000000000820000400101100400100000000000000000000000000440801e92881060040000008000400000000000000000010000000000000000000000a0000000000000002000006000400000000000040000000000000000000004000000000008808401000000000000000000001008000000010480000000020101120518000000000100005840020600000000400840001000000000000002102000000000000000000000000000008000000000000080000000000653000c000001000000000040000008000051003000000800000010004000000000016601011630a014011881c00a8006400000401ad480400000300400000100000000000080800100150000080020000000002000000000000000800000000c000025400000000000000000000000000000000000000100020000001120000000000000000000000004100800400000001002000802080000000002000000300000000060000000000000000002000000000000040000000000000000010000000000000000000000100000000000100000000000008000000000000000010004001002012120020200040604000000000000000000000000000000008000100000044000214008043380500000002100520080018000000800000000000808410080000000002400000000000000000000000a00c000000000000000000082000000008000002000000001000000000000000024000000000002005800000000000000600248104012002c101120c80000000000000010200000000088d0380009010c000000400c020040000000882000100002a4442419000000000410001c8183650000000000280000004050880000280001911480003000b018000008000000890000000000040124120014102000003040000000000002080000000000010000040010020400000009201d00000000001400000040000000000000000000000000002800000008000000000000100800000000004000000000002011000a1208600010038000018010000004900000014088000000000000000000000000400000010000400480000000000000000000000000000000000000020000400000000000028801481040800000000000000000001200000000400010000804000000410000000410840100080000000400000000008000100000488000000000000000000000000200000000400008110000000000000000080008400028c100000000808008000010240080000084000000000001000000000200c890a000000000000000080100004000400000240201100000000000000000040000000800000000000800858124800040021800000000040000000000001000000100200004000001000000006000000001080000000000200000000000000000040200000410200008000000000000000000000000402000000180000280000020000000008c0004000008408110208201000000000000000000000046a400000000000000000020000000000000000200000000000000010000410000000000000000000000000000200000000000080000008004082010020d8000000000080d8020020000000500000000000000000800000000020000000000000000000040000010000000000000000000000000000000000000004008000000000000000000000000080000000000000000000000000000000000000000400000000000000000000000000000000000000000000000808000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000010000000000000000000000000000002004040020000000000000000300800000000000000000000002c400000010000040090004000000000000800000000000000000000000000000000000000000000000000000000000000000000000000010000000a00000000000000000000000000000000000000000000000000000800000001200100400000008148114000220012331024c0000004001c80a00000000000000000000000000000000000000000000000008000000000000000000000000080000000000820001411021001181000000000000010c01040000008420148010100000880000000002000000000001000000104010084100620018011020000c00008082880082001800108000000050400010010000000000000400001000200000000000200000c0000000000000000000040040000020000000000800800000000000000000000000000080080000100000000000000000000000000008000000000000000000040000108410000a20000000000000000040000000000400000000000000000000000000010000000000000000000000000000000000000000800000000000000000000000000000000000000100004820022080043322314005600000000000000000000000800020000800800000080000014010042204400104008000011001000284048263044590000000000000000000000000000c360000008000000100024440a26d030020120000000000020080040000420a8c000000008a084200100810c200000009422000000000080000600000000000a0202231000aa9c8086c40040008c94804830200000000000000000000000000000000000000000000100000000000804000000000000000020000002000010100000000418000004008000000009000104020000010002b840090022000000010080042420920022246215001000
noncomputable def retain (position : Nat) : Bool := retainedMask.testBit position

end W402.MemoData

/- The complete original graph certificate at its measured visit depth. -/
namespace W402.ConcreteMemo

open W402.GrowthProgram W402.MemoProof
open SimpleGraph

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def initialBoard : Board := ⟨2, 0⟩

noncomputable def fullProgram : Program Board (Nat → Nat) :=
  program W402.MemoData.retain W402.MemoData.pivotWord W402.MemoData.referenceWord

theorem initial_stable : Stable initialBoard := by
  refine ⟨by decide, ?_⟩
  intro first second _ _ edge
  simp [initialBoard, adjacent] at edge

theorem full_checked :
    fullProgram.check 20 initialBoard 169648 186528929344327119 = true := by
  decide +kernel

theorem bounded_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b initialBoard) :=
  check_impossible world apart W402.MemoData.retain W402.MemoData.pivotWord
    W402.MemoData.referenceWord 20 initialBoard 169648 186528929344327119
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
