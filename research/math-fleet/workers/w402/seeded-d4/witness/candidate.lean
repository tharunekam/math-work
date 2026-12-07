import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Init
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.ByContra

/-! A registered distance-four marked graph proved by a tree of explicitly checked cycle witnesses. -/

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

theorem Placement.prune_using {board : Board}
    (placement : Placement G.Adj a b board)
    (free : ∀ exponent : Nat, 2 ≤ exponent → ¬ cycleGraph (2^exponent) ⊑ G)
    (neighbors : Nat → List Nat)
    (included : ∀ u v, v ∈ neighbors u → v ∈ namedNeighbors board.size (matrixRow board) u)
    {pivot target targets : Nat} (inside : pivot < board.size)
    (present : targets.testBit target = true)
    (edge : G.Adj (placement.name pivot) (placement.name target)) :
    (pruneCycles neighbors pivot targets).testBit target = true := by
  cases kept : (pruneCycles neighbors pivot targets).testBit target with
  | true => rfl
  | false =>
    have shape (u v : Nat) (member : v ∈ namedNeighbors board.size (matrixRow board) u) :
        u < board.size ∧ v < board.size ∧ adjacent board u v = true := by
      by_cases valid : u < board.size
      · have pair : v < board.size ∧ (matrixRow board u).testBit v = true := by
          simpa only [namedNeighbors, if_pos valid, List.mem_filter, List.mem_range] using member
        exact ⟨valid, pair.1, (Nat.testBit_shiftRight _).symm.trans pair.2⟩
      · simp only [namedNeighbors, if_neg valid, List.not_mem_nil] at member
    have hit := pruneCycles_removed neighbors
      pivot targets target present kept
    have forbidden : (forbiddenEndpoints neighbors pivot).testBit target = true := by
      simp only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
      rcases hit with four | eight | sixteen
      · exact Or.inl (Or.inl four)
      · exact Or.inl (Or.inr eight)
      · exact Or.inr sixteen
    have blocked := forbiddenEndpoints_sound G neighbors
      placement.name board.size pivot target
      (fun u v member => (shape u v (included u v member)).2.1)
      placement.injective (fun u v member => by
        obtain ⟨hu, hv, positive⟩ := shape u v (included u v member)
        have small := placement.small
        exact (placement.holds u v (by omega) (by omega) positive).2.2)
      inside free forbidden
    exact (blocked edge.symm).elim

theorem Placement.prune_actual {board : Board}
    (placement : Placement G.Adj a b board)
    (free : ∀ exponent : Nat, 2 ≤ exponent → ¬ cycleGraph (2^exponent) ⊑ G)
    {pivot target targets : Nat} (inside : pivot < board.size)
    (present : targets.testBit target = true)
    (edge : G.Adj (placement.name pivot) (placement.name target)) :
    (pruneCycles (namedNeighbors board.size (matrixRow board)) pivot targets).testBit target = true :=
  placement.prune_using free _ (fun _ _ member => member) inside present edge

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

def pastNeighbors (board : Board) (pivot : Nat) (past : List Nat) (u : Nat) : List Nat :=
  let row := namedNeighbors board.size (matrixRow board) u
  if u = pivot then row.filter (fun target => past.contains target) else row

theorem pastNeighbors_subset (board : Board) (pivot : Nat) (past : List Nat) (u v : Nat)
    (member : v ∈ pastNeighbors board pivot past u) :
    v ∈ namedNeighbors board.size (matrixRow board) u := by
  by_cases first : u = pivot
  · have checked : v ∈ (namedNeighbors board.size (matrixRow board) u).filter
        (fun target => past.contains target) := by
      simpa only [pastNeighbors, if_pos first] using member
    exact (List.mem_filter.mp checked).1
  · simpa only [pastNeighbors, if_neg first] using member

def guardNamed : Board → Nat → List Nat → List Nat → Bool
  | _, _, _, [] => true
  | board, pivot, past, target :: rest =>
      (past.isEmpty || (pruneCycles (pastNeighbors board pivot past) pivot (2^target)).testBit target) &&
        guardNamed (addEdge board pivot target) pivot (target :: past) rest

def guardedChildren (minimal : Bool) (board : Board) (pivot : Nat) : List Board :=
  let groups := RowClasses.groups board (prunedLabels minimal board pivot)
  let choices := bundles groups (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => guardNamed board pivot [] pair.1).map fun pair =>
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
    (placement : Placement G.Adj a b (addFresh (addNamed board pivot old) pivot fresh))
    (past : List Nat) : guardNamed board pivot past old = true := by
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
    have kept := before.prune_using world.free (pastNeighbors board pivot past)
      (pastNeighbors_subset board pivot past) inside Nat.testBit_two_pow_self edge
    have tail : guardNamed (addEdge board pivot target) pivot (target :: past) rest = true :=
      ih (board := addEdge board pivot target) (past := target :: past)
        (addEdge_bounded bounded inside pivotBound targetBound)
        (by rw [same]; exact large) (by rw [same]; exact inside) remainingInside
        (by rw [same]; exact room) placement
    exact Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (Or.inr kept), tail⟩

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
    pivot inside pair.1 oldInside pair.2 (by omega) childPlacement []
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

/- Realize a finite positive marked diagram as the initial board of the graph search. -/
namespace W402.Seeded
open W402.GrowthProgram W402.ConcreteMemo
open SimpleGraph

private theorem first_two {V : Type*} {a b : V} {xs : List V}
    (marks : xs.take 2 = [a, b]) :
    (xs[0]?).getD a = a ∧ (xs[1]?).getD a = b := by
  cases xs with
  | nil => simp at marks
  | cons x tail =>
    cases tail with
    | nil => simp at marks
    | cons y rest =>
      have pair : [x, y] = [a, b] := marks
      exact ⟨(List.cons.inj pair).1, (List.cons.inj (List.cons.inj pair).2).1⟩

theorem placement_of_list {V : Type*} {G : SimpleGraph V} {a b : V}
    (root : Board) (edges : List (Nat × Nat)) (large : 2 ≤ root.size)
    (small : root.size ≤ 21)
    (cover : ∀ i j : Fin 22, adjacent root i.val j.val = true →
      i.val < root.size ∧ j.val < root.size ∧
        ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges))
    (xs : List V) (length : xs.length = root.size) (distinct : xs.Nodup)
    (marks : xs.take 2 = [a, b])
    (positive : ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) :
    Nonempty (Placement G.Adj a b root) := by
  obtain ⟨first, second⟩ := first_two marks
  refine ⟨{ name := fun i => (xs[i]?).getD a
            first := first
            second := second
            large := large
            small := small
            injective := ?_
            holds := ?_ }⟩
  · intro i j hi hj equal
    have li : i < xs.length := by omega
    have lj : j < xs.length := by omega
    change (xs[i]?).getD a = (xs[j]?).getD a at equal
    rw [List.getElem?_eq_getElem li, List.getElem?_eq_getElem lj] at equal
    have entry : xs.get ⟨i, li⟩ = xs.get ⟨j, lj⟩ := equal
    exact congrArg Fin.val (distinct.injective_get entry)
  · intro i j hi hj edge
    obtain ⟨inside, within, forward | reverse⟩ := cover ⟨i, hi⟩ ⟨j, hj⟩ edge
    · exact ⟨inside, within, positive (i, j) forward⟩
    · exact ⟨inside, within, (positive (j, i) reverse).symm⟩

end W402.Seeded

namespace W402.GrowthProgram
open SimpleGraph

theorem Placement.cycle_of_labels {V : Type*} {G : SimpleGraph V} {a b : V} {board : Board}
    (p : Placement G.Adj a b board) (labels : List Nat)
    (large : 3 ≤ labels.length) (unique : labels.Nodup)
    (bounded : ∀ i ∈ labels, i < board.size)
    (path : labels.IsChain (fun i j => i < 22 ∧ j < 22 ∧ adjacent board i j = true))
    (close : ∀ h : labels ≠ [], adjacent board (labels.getLast h) (labels.head h) = true) :
    cycleGraph labels.length ⊑ G := by
  have nonempty : labels ≠ [] := List.ne_nil_of_length_pos (by omega)
  have small := p.small
  have mapped : (labels.map p.name).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ unique
    intro i j hi hj different equal
    exact different (p.injective i j (bounded i hi) (bounded j hj) equal)
  have chain : (labels.map p.name).IsChain G.Adj :=
    (List.isChain_map p.name).mpr
      (path.imp (fun i j edge => (p.holds i j edge.1 edge.2.1 edge.2.2).2.2))
  have closing : G.Adj (p.name (labels.getLast nonempty)) (p.name (labels.head nonempty)) := by
    have last := bounded _ (List.getLast_mem nonempty)
    have first := bounded _ (List.head_mem nonempty)
    exact (p.holds _ _ (by omega) (by omega) (close nonempty)).2.2
  have cycle := W402.cycle_of_ring G (labels.map p.name)
    (by simpa only [List.length_map] using large) mapped chain
    (fun _ => by simpa only [List.getLast_map,List.head_map] using closing)
  simpa only [List.length_map] using cycle

def ringCheck (board : Board) : List Nat → Bool
  | [] => false
  | head :: tail =>
      let labels := head :: tail
      decide (labels.length = 4 ∨ labels.length = 8 ∨ labels.length = 16) &&
        decide labels.Nodup &&
        labels.all (fun i => decide (i < board.size)) &&
        decide (labels.IsChain (fun i j => i < 22 ∧ j < 22 ∧ adjacent board i j = true)) &&
        adjacent board (labels.getLast (List.cons_ne_nil _ _)) head

theorem Placement.ringCheck_sound {V : Type*} {G : SimpleGraph V} {a b : V} {board : Board}
    (p : Placement G.Adj a b board) (labels : List Nat) (checked : ringCheck board labels = true) :
    ∃ k : Nat, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  cases labels with
  | nil => cases checked
  | cons head tail =>
    obtain ⟨initial,close⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨earlier,path⟩ := Bool.and_eq_true_iff.mp initial
    obtain ⟨first,bounds⟩ := Bool.and_eq_true_iff.mp earlier
    obtain ⟨length,distinct⟩ := Bool.and_eq_true_iff.mp first
    have shape : (head::tail).length = 4 ∨ (head::tail).length = 8 ∨ (head::tail).length = 16 :=
      of_decide_eq_true length
    have bounded : ∀ i ∈ head::tail, i < board.size := by
      intro i member
      exact of_decide_eq_true ((List.all_eq_true.mp bounds) i member)
    have cycle := p.cycle_of_labels (head::tail) (by omega) (of_decide_eq_true distinct)
      bounded (of_decide_eq_true path) (fun _ => close)
    rcases shape with four | eight | sixteen
    · exact ⟨2,by decide,by simpa only [four] using cycle⟩
    · exact ⟨3,by decide,by simpa only [eight] using cycle⟩
    · exact ⟨4,by decide,by simpa only [sixteen] using cycle⟩

end W402.GrowthProgram

/- Decode candidate simple cycles from the packed diagram table. Each decoded candidate is checked against the actual board. -/
namespace W402.WitnessBytes
open W402.PackedMemo

def octets (word : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | position, count + 1 => byte word position + 256 * octets word (position+1) count

def interior : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, code => code % 32 :: interior count (code / 32)

def entries (word : Nat → Nat) (pivot target limit : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, position =>
      if limit ≤ position then []
      else
        let tag := byte word position
        let label := tag % 32
        let level := tag / 32
        let middle := if level = 0 then 2 else if level = 1 then 6 else 14
        let width := (5*middle + 7) / 8
        if target < label then []
        else if label = target then
          pivot :: (interior middle (octets word (position+1) width) ++ [target])
        else entries word pivot target limit fuel (position+1+width)

def findPhase (word : Nat → Nat) (pivot phase target : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, position =>
      let current := byte word position
      if current = 255 ∨ phase < current then []
      else
        let finish := position + 2 + byte word (position+1)
        if phase = current then entries word pivot target finish 22 (position+2)
        else findPhase word pivot phase target fuel finish

def lookup (offsets data : Nat → Nat) (position pivot phase target : Nat) : List Nat :=
  findPhase data pivot phase target 23 (octets offsets (3*position) 3)

end W402.WitnessBytes

/- Concrete cycle witnesses exclude individual edges during a complete canonical neighbor batch. -/
namespace W402.GrowthProgram

open SimpleGraph NeighborBundles W402.EndpointCapacity

abbrev WitnessGuide := Nat → Nat → List Nat

def witnessAllows (board : Board) (pivot target : Nat) (witness : List Nat) : Bool :=
  !(ringCheck (addEdge board pivot target) witness)

def witnessLabels (guide : WitnessGuide) (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  (initialLabels minimal board pivot).filter fun target =>
    witnessAllows board pivot target (guide 0 target)

def witnessGuard (guide : WitnessGuide) : Board → Nat → Nat → List Nat → Bool
  | _, _, _, [] => true
  | board, pivot, phase, target :: rest =>
      (decide (phase = 0) || witnessAllows board pivot target (guide phase target)) &&
        witnessGuard guide (addEdge board pivot target) pivot (target+1) rest

def witnessChildren (guide : WitnessGuide) (minimal : Bool) (board : Board) (pivot : Nat) : List Board :=
  let groups := RowClasses.groups board (witnessLabels guide minimal board pivot)
  let choices := bundles groups (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => witnessGuard guide board pivot 0 pair.1).map fun pair =>
    addFresh (addNamed board pivot pair.1) pivot pair.2

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem Placement.witness_kept {board : Board} (placement : Placement G.Adj a b board)
    (free : ∀ exponent : Nat, 2 ≤ exponent → ¬ cycleGraph (2^exponent) ⊑ G)
    {pivot target : Nat} (inside : pivot < board.size) (named : target < board.size)
    (witness : List Nat) (edge : G.Adj (placement.name pivot) (placement.name target)) :
    witnessAllows board pivot target witness = true := by
  cases result : ringCheck (addEdge board pivot target) witness with
  | false => simp [witnessAllows, result]
  | true =>
    let extended := placement.named (fun _ _ present => present.symm) inside named edge
    obtain ⟨exponent, lower, cycle⟩ := extended.ringCheck_sound witness result
    exact (free exponent lower cycle).elim

theorem Placement.witness_bundles {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (guide : WitnessGuide) (symmetric : Symmetric board) (pivot : Nat) (inside : pivot < board.size)
    (ordinary : ∀ target, target < board.size → adjacent board pivot target = false →
      G.Adj (placement.name pivot) (placement.name target) → 2 ≤ target) :
    ∃ pair ∈ bundles (RowClasses.groups board (witnessLabels guide minimal board pivot))
        (21-board.size) (required pivot-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let labels := witnessLabels guide minimal board pivot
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
    exact ⟨candidate, placement.witness_kept world.free inside named (guide 0 target) edge⟩

theorem witnessGuard_of_real (guide : WitnessGuide) {minimal : Bool} (world : World G a b minimal)
    {board : Board} (bounded : Bounded board) (large : 2 ≤ board.size)
    (pivot : Nat) (inside : pivot < board.size) (old : List Nat)
    (oldInside : ∀ target ∈ old, target < board.size) (fresh : Nat)
    (room : board.size + fresh ≤ 21)
    (placement : Placement G.Adj a b (addFresh (addNamed board pivot old) pivot fresh))
    (phase : Nat) : witnessGuard guide board pivot phase old = true := by
  induction old generalizing board phase with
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
    have kept := before.witness_kept world.free inside targetInside (guide phase target) edge
    have tail : witnessGuard guide (addEdge board pivot target) pivot (target+1) rest = true :=
      ih (board := addEdge board pivot target) (phase := target+1)
        (addEdge_bounded bounded inside pivotBound targetBound)
        (by rw [same]; exact large) (by rw [same]; exact inside) remainingInside
        (by rw [same]; exact room) placement
    exact Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (Or.inr kept), tail⟩

theorem Placement.witness_children {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (apart : ¬ G.Adj a b) (guide : WitnessGuide) (symmetric : Symmetric board)
    (pivot : Nat) (inside : pivot < board.size)
    (ready : pivot < 2 ∨ marksReady board = true) :
    ∃ child ∈ witnessChildren guide minimal board pivot, Nonempty (Placement G.Adj a b child) := by
  have ordinary (target : Nat) (named : target < board.size)
      (unknown : adjacent board pivot target = false)
      (edge : G.Adj (placement.name pivot) (placement.name target)) : 2 ≤ target := by
    rcases ready with marked | full
    · exact placement.ordinary_neighbor_of_marked apart marked edge
    · exact placement.unknown_ordinary world symmetric (marksReady_all full) inside named unknown edge
  obtain ⟨pair, member, actual⟩ := placement.witness_bundles world guide symmetric pivot inside ordinary
  obtain ⟨childPlacement⟩ := actual
  obtain ⟨capacity, labels⟩ := bundles_members
    (RowClasses.groups board (witnessLabels guide minimal board pivot)) (21-board.size)
    (required pivot-count (adjacent board pivot) board.size) pair.1 pair.2 member
  have oldInside : ∀ target ∈ pair.1, target < board.size := by
    intro target selected
    have grouped := labels target selected
    have pruned := (RowClasses.groups_perm board (witnessLabels guide minimal board pivot)).mem_iff.mp grouped
    exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1
  have small := placement.small
  have checked := witnessGuard_of_real guide world placement.bounded placement.large
    pivot inside pair.1 oldInside pair.2 (by omega) childPlacement 0
  refine ⟨_, ?_, ⟨childPlacement⟩⟩
  apply List.mem_map.mpr
  exact ⟨pair, List.mem_filter.mpr ⟨member, checked⟩, rfl⟩

theorem witnessChildren_preserve (guide : WitnessGuide) {board : Board} {minimal : Bool} {pivot : Nat}
    (symmetric : Symmetric board) (small : board.size ≤ 21) (inside : pivot < board.size)
    {child : Board} (member : child ∈ witnessChildren guide minimal board pivot) :
    child.size ≤ 21 ∧ Symmetric child ∧ Extends board child := by
  obtain ⟨pair, filtered, rfl⟩ := List.mem_map.mp member
  have chosen := (List.mem_filter.mp filtered).1
  apply bundles_preserve board (RowClasses.groups board (witnessLabels guide minimal board pivot))
    pivot (required pivot-count (adjacent board pivot) board.size) symmetric small inside _ pair chosen
  intro target grouped
  have pruned := (RowClasses.groups_perm board (witnessLabels guide minimal board pivot)).mem_iff.mp grouped
  exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1

end W402.GrowthProgram

/- Sound preorder tree checking with a separately validated positive cycle witness for each excluded edge. -/
namespace W402.WitnessTree
open SimpleGraph W402.GrowthProgram W402.MemoProof W402.PackedMemo
open W402.ConcreteMemo (Stable highPair deficient highPair_impossible)

abbrev Guides := Nat → Nat → WitnessGuide

def splitGuide (guide : WitnessGuide) (board : Board) (pivot after : Nat) :
    Option (Action Board Unit × Nat) :=
  if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
    some (.split (witnessChildren guide true board pivot), after)
  else none

def decode (guides : Guides) (word : Nat → Nat) (board : Board) (position offset : Nat) :
    Option (Action Board Unit × Nat) :=
  if highPair board then some (.split [], offset)
  else
    let choices := deficient board
    let ranked := pivotRank word offset choices.length
    match choices[ranked.1]? with
    | none => none
    | some pivot => splitGuide (guides position pivot) board pivot ranked.2

def program (guides : Guides) (word : Nat → Nat) : Program Board Unit :=
  ⟨0, fun _ => false, decode guides word, fun _ _ _ => false⟩

private theorem splitGuide_shape {guide : WitnessGuide} {board : Board} {pivot offset after : Nat}
    {children : List Board}
    (checked : splitGuide guide board pivot offset = some (.split children, after)) :
    pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
      children = witnessChildren guide true board pivot := by
  unfold splitGuide at checked
  split at checked
  next ready =>
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact ⟨ready.1, ready.2, equal.symm⟩
  next => cases checked

private theorem decode_shape {guides : Guides} {word : Nat → Nat} {board : Board} {position offset : Nat}
    {children : List Board} {after : Nat}
    (checked : decode guides word board position offset = some (.split children, after)) :
    (highPair board = true ∧ children = []) ∨
      ∃ pivot, pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
        children = witnessChildren (guides position pivot) true board pivot := by
  by_cases high : highPair board = true
  · rw [decode, if_pos high] at checked
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact Or.inl ⟨high, equal.symm⟩
  · rw [decode, if_neg high] at checked
    let choices := deficient board
    let ranked := pivotRank word offset choices.length
    change (match choices[ranked.1]? with
      | none => none
      | some pivot => splitGuide (guides position pivot) board pivot ranked.2) =
        some (.split children, after) at checked
    cases selected : choices[ranked.1]? with
    | none => rw [selected] at checked; cases checked
    | some pivot =>
      rw [selected] at checked
      exact Or.inr ⟨pivot, splitGuide_shape checked⟩

theorem check_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b)
    (guides : Guides) (word : Nat → Nat) (fuel : Nat) (root : Board)
    (nodes finalOffset : Nat) (stable : Stable root)
    (checked : (program guides word).check fuel root nodes finalOffset = true) :
    ¬ Nonempty (Placement G.Adj a b root) := by
  apply (program guides word).check_sound_on
    (fun board => Nonempty (Placement G.Adj a b board)) Stable _ _ _ fuel root nodes finalOffset stable checked
  · intro board position offset children after current decoded child member
    rcases decode_shape decoded with ⟨_, rfl⟩ | ⟨pivot, inside, _, rfl⟩
    · exact (List.not_mem_nil member).elim
    · have valid := witnessChildren_preserve (guides position pivot) current.2 current.1 inside member
      exact ⟨valid.1, valid.2.1⟩
  · intro board position offset children after current decoded actual
    rcases decode_shape decoded with ⟨closed, _⟩ | ⟨pivot, inside, ready, rfl⟩
    · exact (highPair_impossible world closed actual).elim
    · obtain ⟨p⟩ := actual
      exact p.witness_children world apart (guides position pivot) current.2 pivot inside ready
  · intro _ _ _ impossible
    cases impossible

end W402.WitnessTree

/- Packed positive simple-path witnesses for the original 1,434-node diagram. -/
namespace W402.WitnessBytes.Diagram2139

def offsetsWord (index : Nat) : Nat :=
  if index < 5 then
    if index < 2 then
      if index < 1 then
        0x600048390048150047f30047d600478300475500470e0046d80046a20046760046390045e60045b80045710045480045260045090044cb00449f0044580044330043fd0043c800439f00435d0043340042e80042bc0042930042440041ee0041b500416e00413a00410e0040d60040a500407c004047004002003fca003f83003f57003f18003eec003eca003ead003e75003e45003e07003de3003dc1003da4003d6c003d45003d1c003cf0003cc4003c87003c60003c41003c09003bdd003bb2003b78003b4a003b1e003af3003ac0003a9c003a7f003a300039eb00398d00395500391c0038d90038a600385a0038170037d70037ad00376700372e0037080036c400368000364c0036220035fb0035cf0035790035360035030034c00034880034430033fa00338500334a0033030032bc00327a00322e0031d80031a00031610031370030f00030a700306900303a002ffa002fae002f76002f2f002ede002ea6002e52002e0b002dc3002d94002d71002d4e002d2e002cf6002ccf002ca6002c7a002c4e002c11002bea002bcb002b90002b64002b22002aeb002aa2002a7b002a58002a270029f40029c100299000295a0029270028d90028a00028680028210027ee0027bf0027840027470026fd0026c50026c400269600266f00263f00260c0025dd0025aa00256b00252c0025070024c000247700243900240a0023ca00237e0023460022ff0022ae0022760022220021db00219300216400214100211e0020e00020a200206000201e001fea001fc2001f8c001f5e001f25001ef3001eb4001e77001e28001ded001dad001d68001d22001cee001cbf001c97001c68001c3b001bfc001bc0001b7a001b3d001b11001acf001a8d001a59001a0a0019cf00198f00194a0019040018c800188b0018550018120017e30017c00017a000176300173000170b0016e40016b00016860016500016290016000015d70015ad00157f0015530015200014e10014b700148200145200142a0013ff0013b200137200133c0012f50012a30012630012280011f90011cb00118900115400112a0010e10010b300106e001022000ffa000fc8000f90000f41000f09000ed8000eb3000e7a000e3a000e09000de3000db4000d80000d3e000d09000ccc000ca0000c71000c47000bf1000bae000b7b000b38000b00000ad3000aa2000a5d000a27000a010009b300098700094200090d00090c0008cf00088600085b0008360007fb0007b700078100075700071c0006e10006bb00069900066b0006440006160005f80005c40005950005680005320005000004b600047e0004420004040003c900039e00036d00036c0003390002fe0002cc00029e00026100023b00020a0001ce00019a0001610001360000ff0000c9000083000049000023000009000000
      else
        0x91240090e80090a8009079009048008fff008fd3008f8a008f5e008f37008ef7008ead008e63008e17008ddb008dda008d9f008d34008cf4008cb7008c7a008c2c008c00008ba5008b3b008af8008aa1008a79008a54008a140089ec0089aa0089720089330088ec0088a100884600880a0087ca00878100875500871d0086d400867e0086560086220085f40085d00085b80085a300856b0085290084ef0084ba00848c0084510084190083e40083b900839500837800835e0083300083070082e30082c700828800824c00821e0081fe0081e20081ac0081800081570081310080fe0080bf00807600803700800c007fd2007fa6007f7b007f7a007f4a007f1b007ef1007eb7007e83007e64007e51007e3c007df2007dab007d65007d30007cff007cb7007c90007c6c007c52007c24007bf4007ba8007b78007b56007b28007b01007ad0007aa9007a85007a6b007a270079f40079cf00799400795900792a0078ec0078bc00787d00784900781d0077f30077ca0077a800776800773c00770b0076e50076b100768100764d0076230075f20075c90075a800758e00756400753b0075060074dd0074b900749f00746c0074290073f10073b900738d0073480073060072d30072a00072600072210071f50071d00071ae0071750071460071060070cb00709800706c007032007002006fd9006f9e006f60006f2f006eef006eb5006e82006e4f006e12006dda006d96006d63006d12006ccc006ca0006c7b006c59006c1e006bee006ba7006b4f006b20006aef006ac8006a8a006a5d006a250069d600699e00696b00694100690d0068d80068a100687800682c0067f40067ca00677100673400670a0066e300669200665d0066110065c900658800653e0065140064e80064a100645500640f0063e20063a70063610063300063040062d10062a30062770062440061fa0061c400618f00615f00612b0060f30060cc0060a0006064006036005ff7005fcb005f9a005f69005f3b005f11005ebb005e85005e55005e30005deb005db6005d81005d58005d25005ceb005cc1005c75005c31005bf4005b9b005b5e005b1a005ad8005aa0005a6b005a4e005a390059ed0059b900596000590b0058dc0058b30058910058530058040057b60057760057400056fe0056c60056810056390055f20055bc00559700553e0054e80054b40054880054500053ee0053b000537500531f0052b600527d0052430052230051eb0051c60051750051370050f20050ab005061005017004fdc004fa7004f56004f0f004ed4004eaa004e65004e2b004e01004ddf004dbd004d8c004d59004d26004cff004ce0004ca3004c6d004c3f004c18004bf9004bc1004b84004b30004ae8004aab004a6e004a220049ca00498f00495600492a0049030048d40048970048
    else
      if index < 3 then
        0x00dfef00dfda00dfa400df6100df2300deeb00debd00de9e00de6800de2c00ddf600ddbb00dd8600dd6400dd4500dd0d00dce100dcb800dc8700dc5b00dc2c00dc0300dbdf00db9f00db5900db1400dad900da9900da4700d9ff00d9bd00d99000d95000d91a00d8db00d89f00d87000d83300d7f800d7ba00d75c00d71400d6cd00d68a00d64d00d62400d5ce00d58b00d55200d52100d4d500d49c00d47500d43f00d40700d3bd00d37000d32400d2e200d28400d21800d1ee00d1bd00d17100d13800d13700d0f100d0bb00d0ba00d07800d04000d01900cfdd00cf9e00cf4000ced400ced300ce9b00ce6c00ce4300ce1f00ce0700cdef00cdbc00cd9700cd5c00cd2800cce600ccb700cc9000cc6b00cc2b00cbf800cbca00cb9900cb7900cb3700cb0900cae300ca9400ca5200ca2800ca0800c9bf00c98e00c93800c8f300c8c200c87c00c84500c7fa00c7b500c78b00c76d00c71c00c6e300c69900c65e00c5fe00c5ca00c59900c56b00c53300c4fb00c4b400c47c00c46100c42200c3cf00c39400c35e00c32c00c2dd00c29100c25300c21a00c1dc00c16a00c13300c10c00c0ef00c0ac00c06200c02400bfd500bf9900bf5100bf0b00bebc00be6800be0a00bdcc00bd8700bd4800bd1500bcd700bca200bc8700bc4700bc0900bbd500bbab00bb9800bb6a00bb4400bb0200bacd00ba8b00ba5300ba1600b9ec00b9aa00b96f00b92d00b8ed00b8a600b85000b80900b7ad00b79700b75700b71900b6e500b6bb00b68500b63e00b60d00b5c200b58000b55400b54100b4ff00b4b400b48900b44700b40c00b3ca00b38a00b34300b2fc00b2a600b24c00b21900b1d000b1a400b15800b11600b0c300b07d00b06200b04d00b01400afd700afa400af7500af3f00af1600aed900aeaa00ae7c00ae3200ade300adb100ad6500ad2400acd500ac9f00ac5f00ac2200abe800abb500ab7000ab3700aada00aa8e00aa4400aa1300a9e500a9ca00a9ab00a96900a92a00a8ef00a8ac00a86d00a82600a7e500a7c600a7a700a77100a72800a6ec00a6b600a67b00a64600a62400a60500a5c500a58d00a56600a53d00a50e00a4dd00a4b100a48000a45500a43100a3e000a39b00a35900a31900a2d300a28700a25b00a20300a1c500a19b00a15e00a12300a0d200a0a100a07500a02e009ff8009fc9009f87009f4a009ee3009ea6009e7e009e3e009e08009dc5009d82009d36009d07009cc2009c98009c62009c25009be5009b8f009b2a009ae5009a91009a4e009a020099b60099700099400098f10098a500984a0098120097c10097860097630097230096d900968f0096430096070096060095cb0095600095200094fb0094ca00948100945500941d0093cc0093a500935b0092f60092bc00926c0092260091e20091ab00917f00
      else
        if index < 4 then
          0x100124de0124b501249101246501243701240e0123d30123a601237c01233e01230a0122d901229e01226d01223e01220a0121cf01218e0121600121370121150120ff0120a901206901203f01200b011fde011fb2011f89011f49011f22011f00011eb9011e65011e2e011dfc011dd7011d91011d55011d21011cf2011cab011c75011c34011bf1011bbf011b6f011b3b011af8011aba011a82011a57011a3a011a220119fe0119da0119a701198301194101190e0118c201188d01186901184501182d0117e001179901174b01171c0116eb0116bf01168e0116620116300115f40115ad0115770115380115090114d80114aa0114790114450114170113f50113d60113c301139901137001133b0113120112ee0112d40112a801127c01122f0111fb0111ba01118b01115f0111120110d701109c011067011040011024010ff6010fc8010f97010f60010f2a010ef9010ed4010eb9010e8b010e64010e42010e14010de1010db8010d7e010d50010d0d010cde010cb4010c71010c42010c09010bd5010ba4010b6d010b27010af6010a99010a54010a1d0109fd0109e30109b70109800109540109230108f80108d40108b201087f01082c0107d90107ad01078601074b0107090106d80106960106650106410106120105dc0105b001057f01055401052e0104fd0104cf0104a40104760104410104160103f90103d20103a001037901034d0103270103080102ad01025201021c0101ca0101880101570101300100ef0100a301006901003801000500ffc200ff7f00ff3400feef00feb700fe8b00fe6900fe3400fe0d00fde900fdb900fd8900fd5600fd3200fcee00fcb300fc7b00fc3100fbec00fbb100fb8200fb5600fb2600fae200faaa00fa6500fa3600f9ec00f9aa00f96d00f93700f8e600f8aa00f85e00f82c00f7d300f7ab00f76e00f73100f70500f6de00f6ba00f68700f64a00f60a00f5cf00f59c00f55200f51c00f4df00f4a900f47800f43d00f40800f3dd00f3c300f3b800f38f00f37c00f35800f32000f2fe00f2e600f2ce00f2a000f27a00f24700f20a00f1d900f1bc00f1a900f16500f13900f11c00f0e500f0c200f09500f06e00f05100f03e00f00400efdb00ef9c00ef7500ef5800ef2200eeef00eecb00ee9000ee6500ee3500edf000edbd00ed8f00ed6000ed0d00ecdf00ecc700ecb700ec7900ec4400ec2900ebe900ebab00eb7700eb4d00eb3a00eb0c00eae600eaa400ea6f00ea2d00e9f500e9b800e98e00e94c00e91100e8cf00e88f00e84800e7f200e7ab00e74f00e73900e6f900e6bb00e68700e65d00e62700e5e000e5af00e56400e52200e4f600e4e300e4a100e45600e42b00e3e900e3ae00e36c00e32c00e2e500e29e00e24800e1ee00e1bb00e17200e14600e0fa00e0b800e06500e01f00e004
        else
          0x0130d2013094013059013024012ff9012fcd012fb0012f90012f76012f4d012f24012ef1012ecc012ea0012e77012e56012e3c012df3012dbb012d84012d4d012d1f012cfd012ce5012cce012c98012c6c012c3d012c14012bdc012bae012b76012b42012b03012ac8012a95012a6f012a4e012a220129f90129d30129a001297001294e0129220128f70128bd01288301285201281d0127f80127d90127ba01279401277401274101271c0126f30126c701269c0126800126660126560126220125dc0125a801256f01253c0125
  else 0

def dataWord (index : Nat) : Nat :=
  if index < 77 then
    if index < 38 then
      if index < 19 then
        if index < 9 then
          if index < 4 then
            if index < 2 then
              if index < 1 then
                0x031124a10ce53424a10ce533184188052f1a7188052e00e50d1ea10ce52c0c120ce52b1ec20ce52a0c120ce5281af508052700e5033300ff024a14024a13142014ed3201cd1101cd101a72804a2e0c120c4a2b0a010ced290c120c4a28004a032800ff00a70903081cd38c4a311cd38c4a301a72804a2f1a72804a2e01ea0d0833b5ea2c0c120c4a2b0c120c4a28004a032900ffff12c20c4a341cd38c4a311cd38c4a301a72804a2f1a72804a2e12538c4a2c0c120c4a2b18419e4a290c120c4a28024a073000ff013014031112538c8c3412538c8c300a0d14219dae3301ae0f0c120cf29a8402a60e4b04029dae2a020e090c120cf29a8402a60e4801ae072700ff01d01103111cd38c8c30050d24718805331a7188052f1a7188052e0c120ce52b247188052a0c120ce52825350805272300ff083100a92c050a024a141cd38c4a311cd38c4a301a72804a2f1a72804a2e0c120c4a2b0c120c4a28024a072400ff00c80b03090152131cd39532311cd39532301a7189522f1a7189522e0e5009522d083395322c043395322a0a7189522906201532270e500952233500ff142014ed3301cd1101cd10024d0c0c120ced2b024d0a0a010ced290c120ced2800ed032300ff01d011031124a10cef3326a10cef3201af0e24a10cef2c0c120cef2b24c20cef2a0a010cef290c120cef2801af072900ff14219daf3314219daf3201cf1101cf1001af0e0833b5cf2c0c123253508053b5cf4b04029daf2a0c123253508053b5cf4801af0704029daf233900ff01a70e030824a10ced3326a10ced3201cd1101cd1024a10ced2c0c120ced2b24c20ced2a0a010ced290c120ced2800ed032c00ff01a70e030824a10ced34142014ed33142014ed3201cd1101cd1024a10ced2c0c120ced2b24c20ced2a0a010ced290c120ced2800ed033100ff024d14142014ed3301cd1101cd1008312a4d2c0c120ced2b024d0a0a010ced290c120ced2800ed032800ff024a141cd38c4a310292101a72804a2f1a72804a2e0e5009522d081322922c0c120c4a2b0a718952290292081ae8524a27004a033400ff01d011031100c80b03090152131a7189522f1a7189522e0e5009522d08312a722c02720a0a718952290a012a72270e500952232900ff142014ed33050e14219ca9330e3100a92d083100a92c0f0a083100a72c00a70908081cd38c4a311cd38c4a301a72804a2f1a72804a2e0c120c4a2b0c120c4a28004a032100ff01ae0f030f0e3100a92d050a0e3204c82d00c80b08091a7280432f1a7280432e00e30d0d041cd39402311cd3940230083394022c0062071200ff1a72804a2f050b01a70f083100a72c08080c120ced2b0a010ced290c120ced2800ed031200ff00c80b043204c82a080900430a0304083100a72c00a7090800ff00830c00430a0600
              else
                0x9dae233800ff132418243312500864321cd50864311cd508643014d38c402a672418244f0e5008642d0c894d250094f69c644b272418242924929c64280ed7a8402a67241824434100ff0249141060918f534e3100a9521cd5080538c8132249511cd5080538c8132249500e3100a92d083100a92c02490804a69ca9233300ff2492804a3412538c4a3312538c4a3201cd1101cd100c120c4a2b0a010ced292492804a28004a032700ff24929dae34020e1224929dae3001ae0f0e54ca0e2d083129ae2c0c120ced508054ca0e4b0a0129ae290c120ced508054ca0e4804029dae233800ff0132131cd39532311cd3953230142015322f142015322d083395322c0c120ced7a8402a6724b0272090c120ced7a8402a672480402a672233800ff1253b5d03301d011081100c80b03091aa100a92f0e3100a92d083100a92c04a69ca9231400ff1cd50805311cd50805301a7188052f00e50d0c120ce52b0c120ce52800e5031f00ff12538c4a341ec20c4a331cd38c4a311cd38c4a300e3100a92d083100a92c0c120c4a2b0c120c4a28004a032b00ff1ed50805331cd50805311cd508053000e50d1ed508052c0c120ce52b0c120ce52800e5032400ff14d38c8c32050d1ed50805341ed50805331cd50805311cd508053000e50d0c120ce52b0c120ce52800e5032400ff014d1201cd1101cd100c120ced2b0a010ced290c120ced2800ed031b00ff00a70903081ed38c4a341ed38c4a3301ca1101ca101a72804a2f1a72804a2e0833b5ca2c0c120c4a2b0c120c4a28004a032c00ff142014ed3201cd1101cd10142014ed2e083129cd2c0c120ced2b0a010ced290c120ced280a0129cd2700ed032c00ff12c20c4a34024a1301cd1101cd101a72804a2e12538c4a2c0c120c4a2b18419e4a290c120c4a28024a072a00ff01d011031124a100a93314219ca92f02090e083100a92c0c120ce50094f6ba094b2476ba092a0c120ce50094f6ba094800a9072e00ff01d01103111cd38c8c30050d24718805331a7188052f1a7188052e0c120ce52b247188052a0c120ce5281af50805272300ff2724940253da7190265414219026321cd7aa53311cd7aa5330142190262f1a7190262e0e312a532d08312a532c0c120ced7a8402a6534b02530a0253090a012a53270402a653234700ff00c80b03091cd39532311cd395323001520f1a7189522e0e5009522d083395322c043395322a0a7189522906201532270e500952233000ff14f3b5d03201d011081114f38c8c321cd38c8c300a0d24a10ce53424a10ce5331a7188052e0c120ce52b1e7188052a0c120ce5281af50805272300ff24929c643424929c6433014f121d04c94f31125008643001af0e0e5008642d0c120ced741250094f4b0c120ced741250094f480064070e50094f233b00ff01d011
            else
              if index < 3 then
                0x0064070e50094f6ba1241824435300ff24929daf341250094f321cd39532418241894f511cd39532418241894f5001af0e0e50094f2d0c89254f2b04029daf2a014f0924929daf2801af070e50094f234000ff00c80b03091ed39532331cd39532311cd39532301a7189522e0e3129322d083395322c01320a06201532270ed7a932232b00ff24929dae341ea4ca0e33020e1224929dae3001ae0f0e54ca0e2d0c120c4a7b4e54ca0e4b04029dae2a14219dae290c120c4a7b4e54ca0e4801ae0704029dae234000ff01d01103111cd38c4a30050b00c80b043204c82a08091ea100a93301490f1a7189492e0e3100a92d083100a92c00a9070e500949231f00ff012a1201cd1101cd101a72804a2e0833952a2c0c120c4a2b0a010ced290c120c4a280620152a27004a032a00ff1cd38c4a311cd38c4a301a7188052f1a7188052e00e50d0833b5ea2c0c120ce52b0c120ce5281af508052700e5032e00ff1a72804a2e050b01a70e125008672a0808272494ed3424a10ced3312a10ced3201cd1101cd1008132272524a010ced4c0c120ced2b0a010ced290c120ced2800ed033100ff00c80b03091cd39532311cd39532301a7189522f1a7189522e0e3129322d083395322c01320a01520906201532270e500952232e00ff024d1301cd1101cd1008312a4d2c0c120ced2b024d0a0a010ced290c120ced2800ed032300ff253845cd39402190265421173da72a542190265314219026321cf61026311a7190262e1ee84e4a49402190264c253845cd39402190264a14219026291af61026270e54aa53839af61026434b00ff025314031414219dae3201ee0c0c1231ee2b04029dae2a14219dae290c1231ee2801ae0704029dae232400ff1a72804a2e0833952a2c0a0b01a70e083100a72c125008672a0d0824a10ced3424a10ced33142014ed3201cd1101cd100c120ced2b0a010ced290c120ced2800ed032700ff0e3100a92d050a1cd38c4a311cd38c4a301a72804a2f1a72804a2e0833952a2c0c120c4a2b0c120c4a280620152a27004a032b00ffff24961026341ea69ca010c8c4c906530106121cd5080538c8c4c906511cd5080538c8c4c90650142190262d0a7190262924961026280e54c906233a00ff24961026341ea6ba1249402190265320e6bd4219ca961026521d0924a76bd4219026512496102630142190262d132839aa100a7190264c0a719026290e50094d7424961026434600ff01d01103111cd7a8433952c204c85000c80b0d091ea100a9330e3100a92d083100a92c04a69ca9231400ff12c20c4a3201cd1101cd1012538c4a2c0c120c4a2b18419daa290c120c4a28004a032200ff1324182419ca0129ae53020e1224929dae3001ae0f0e54ca0e2d083129ae2c0c120ced508054ca0e4b0a0129ae2924929dae280402
              else
                0x27004a032500ff0166130166121cd38c4a311cd38c4a30142190262f1a7190262e01ea0d0833b5ea2c0c120c4a2b0a71902629004a032f00ff1cd7a906311cd7a90630142190262f1a7190262e0e3129062d083129062c01060a0a7190262914219026280a012906270ed7a906233500ff01cd11030e26b321524940219dae5424929dae3314219dae3201ae0f081321524940219dae4c272520c120c4029dae4b04029dae2a0a012a535982419dae4914219dae2801ae0704029dae234700ff1cd39532311cd39532301a7189522f1a7189522e0e5009522d083395322c043395322a0a7189522901520806201532270e500952233500ff0106131cd92906311cd92906301a7190262f0e3129062d083129062c01060a0a71902629142190262808c92906232e00ff1cd38c4a311cd38c4a301a7190262f024a0d024a0c0c120c4a2b0a71902629004a032200ff24a10ced33142014ed3201cd1101cd1020c20ced2e24a10ced2c0c120ced2b24c20ced2a0a010ced290c120ced28064641cd2700ed033600ff18419dae34050f192508673401a70e080824a10ced33142014ed3201cd1101cd1024a10ced2c0c120ced2b24c20ced2a0a010ced290c120ced2800ed032c00ff24a41824331a7189522f1a7189522e0e5008642d0c8508642b04029c642a0a7189522901520800640704a41824232e00ff024d1301cd1101cd1008312a4d2c0c120ced2b024d0a0a010ced290c120ced2800ed032300ff24a10ced3424a10ced33142014ed3201cd1101cd100835c1cd2c10658ced2a0a010ced290c120ced2800ed032c00ff024a1401661314219026321cd38d66311cd38d66301a7190262f1a7190262e0e35ce4a2d0835ce4a2c0a719026290166033100ff025314031424a41824188053b5d05301d0110d1114219026321a7190262f1a7190262e0e3129062d083129062c01060a0a7190262914219026280a012906272b00ff0e3100a92d083100a92c0a0a1cd38c4a311cd38c4a301a72804a2f1a72804a2e0c120c4a2b0c120c4a280640990a27004a032600ff1ed39532341ed39532331cd39532311cd395323002720f142190262e083395322c0c120ce50094e6be724b142190262906201532270ed72932233a00ff01f314031400c80b03091ca100a9311ca100a9301a7189492f01490e083100a92c00a9070e500949231f00ff12a10ced3201cd1101cd10142014ed2e083129cd2c0c120ced2b0a010ced290c120ced280a0129cd2700ed032c00ff01ca1101ca101a7188052f1a7188052e0833b5ca2c0c120ce52b0c120ce5281ae508052700e5032700ff1ea100a76ba12418245312500864321cd7a843395324182451249508643014929c642f212418242e0e5008642d0c8941cd7a925008644b132418242a14f69c64292495086428
          else
            if index < 6 then
              if index < 5 then
                0x00ff166428402a58419dae5310a10ce54b08132e0e52166428402a58419dae5001ae0f0e3231250094832e0e4d08132e0e2c020e0b04029dae2a14219dae2914219dae2801ae0704029dae234a00ff017314031416609189280433b5d05301d0110d111a7189482f1a7189482e0e3204c82d125009482c00c80b043204c82a01480906462548270e500948232900ff01d01103110106121a7190262f1a7190262e0e3129062d083129062c01060a142190262914219026280a961026270e54a906232e00ff01d01103111cd38c8c311cd38c8c300a0d170734e54a843204c85412500948331ae82cc82f1a7189482e0e3204c82d00c80b043204c82a0148091ae82cc8270e500948233300ff248508643412a41824331cd394025225459824511cd394025225459824501a7189499ae92418244f1a7189499ae92418244e0e5008642d02920b01120a0a01291229254598242800640704a41824234f00ff12500948331cd395335982418948511cd395335982418948501a7189482f1a7189482e0e3204c82d00c80b043204c82a0148090a99acc8270e500948233d00ff1253b5d03301d01108110106121a7190262f1a7190262e0e3129062d083129062c01060a142190262914219026280a012906270e54a906232e00ff010a121cd38c4a311cd38c4a301a7188052f1a7188052e00e50d0c8508052b0c120ce5280640990a2700e5032c00ff1cd38c4a311cd38c4a301a7190262f1a7190262e0833952a2c0c120c4a2b14219026290620152a27004a032b00ff170734e5341ed38c8132e0e50805531ed38c8132e0e50805521ca10ce5311ca10ce5301a7188052f1a7188052e0c8508052b0c120ce5281ae508052700e5033f00ff01d01103111ed72906331ed72906321a7190262f142190262e083129062c0a7190262914219026280a012906270ed72906232d00ff01cd1101cd10142014ed2e083129cd2c0c120ced2b0a010ced290c120ced280a0129cd2700ed032700ff1841880534166429ed741841880553166429ed7418418805521d06102641daf508055118418805301a7188052f1a7188052e081320e52c0c8508052b107188052a1af50805274600ff01d011031116641c643316641c64321a7418242f1a7418242e0c8508642b04029c642a0a741824290064072600ff01721303131660918f508053b5d05201d0110d1110a10ce534184188052f1a7188052e00e50d1ea10ce52c0c8508052b1ec20ce52a0c120ce5281af508052700e5032e00ff0833b5ea2c050b10a10ce5341727b4e5331ea10ce5321cd38c8132e4f50805511cd38c8132e4f50805501a7188052f1a7188052e00e50d0c8508052b0c120ce5281af508052700e5034200ff010a1401cd1101cd101a72804a2e0c120c4a2b0a010ced290c120c4a280640990a
              else
                0x01cf1001af0e01cf0d0833b5cf2c04029daf2a01af0704029daf231b00ff00c80b030901ee1101ae0f01ee0d0833b5ee2c04029dae2a01ae0704029dae231b00ff01cd100c120ced2b04029dae2a0a010ced290c120ced2801ae0700ed031d00ff1ee69ca010d4861026531841a906321cf69ca010d4861026511cf69ca010d4861026501a7190262e01060c0a71902629142190262814861026233a00ff1ed38c8c341ed38c8c331cd38c8c311cd38c8c301a71a90c2f1a71a90c2e0e31290c2d0c850c8c2b0a010c8c29008c033000ff18850ced3201cd1101cd1010a10ced2c0c120ced2b0a010ced290c120ced2800ed032200ff1cd38d48311cd38d48301a7189482f1a7189482e0e5008642d00c80b0a012864290148032400ff24c204c850c4029daf5318419daf3201cf1101cf1001af0e0833b5cf2c0c12324850c4029daf4b14219daf2804029daf233100ff24c20ced3310a10ced3201cd1101cd1024850ced2c0c120ced2b0a010ced290c120ced2800ed032700ff01d01103112485080534248508053310a18805321a7188052f1a7188052e00e50d083508052c0c8508052b0c120ce52800e5032e00ff1cd38d48311cd38d48301a7189482f1a7189482e0e3204c82d00c80b0a718948290148032400ff1cd38c4a311cd38c4a301a7190262f1a7190262e0e50086a2d0c120c4a2b0a71902629004a032600ff24929dae3424929dae3312a19dae3201ee0c0c1231ee2b14219dae290c1231ee2804029dae232600ff24950ced3424950ced3312a10ced3201cd1101cd100c120ced2b0a010ced290c120ced2800ed032700ff1cd38d49311cd38d49301a7189492f1a7189492e0e3100a92d083100a92c0c120d492b0c120d49280149032b00ff1cd38c4a311cd38c4a301a7188052f1a7188052e00e50d083508052c0c120ce52b0c120ce52800e5032900ff1cd39532311cd39532301a7189522f1a7189522e0e5009522d083395322c0c120d522b0a718952290c120d52280152033000ff1ee69ca010d52610265424a190263314219026321cf69ca010d5261026511cf69ca010d5261026501a7190262e24a190262c0a7190262915261026233c00ff24a10ced33142014ed3201cd1101cd1024a10ced2c0c120ced2b0a010ced290c120ced2800ed032700ff24a10c8c34050d1cd38d52311cd38d52301a7189522f1a7189522e0e5009522d0c120d522b0a718952290c120d52280152032b00ff083100a92c050a1cd38c4a311cd38c4a301a72804a2f1a72804a2e0e50086a2d0c120c4a2b0c120c4a28004a032600ff1840990d331840990d3201cd1101cd100831290d2c0c120ced2b010d0a0a010ced2900ed032500ff1cd41824311cd41824301a8508642f0e5008642d0c8508642b125008642a14869c642904a418242328
            else
              if index < 7 then
                0xe5033c00ff24830483100a9839af5320929daf3201cf1001af0e01cf0d0833b5cf2c0c8941cf2b04029daf2a21241824188053b5cf4901af0704029daf233900ff1a7189482f050925073da72804a418245425073da72804a418245320929c64321ee69c6431125008643020929c642e0e5008642d0c8508642b20e69c642904a41824233c00ff00c80b03092504940234250494023320929c62321ed39402311cd39402301cd394022f1ed394022e1d0494022d083394022c20e69c62290062073500ff00c80b03091ed395303101d00f1ed395302e01d00d083395302c043395302a0a76bdd02906201530272400ff20929c643320929c64321250086431131418243022929c642f1f1418242d0c88a60e7b4e5008644b04029c642a22929c642800640704029daf7413141824433f00ff1af8a0cb2e050c1a72804a2e0c120c4a2b0a0b20e69ca93320e69ca9321ee69ca9311cf69ca93002290f0e3100a92d083100a92c02290800a90708132229232c00ff20e7b4e53320e7b4e5321a7188052f01f10e00e50d0833b5f12c0c120ce52b0433b5f12a0c120ce528064099112700e5033100ff20e7b4e53322f734e532250734e5312517b4e5301a7188052f1a7188052e00e50d08132232839a7188054c0c120ce52b043204c88ca0e7b4e54a0c120ce5281af7425141824188054700e5034c00ff22f734e53420e7b4e53320e7b4e5321ed38c4a311cd38c4a301a7188052f1a7188052e00e50d083508052c0c120ce52b0c120ce52800e5033800ff22f69c6a3420e7c5063320e7c506320106111cd7c506301a7190262f1a7190262e0e50086a2d0813222f734e50086a4c0a719026290c120c4a28004a033d00ff22f734e53420e7b4e53320e7b4e5321ed38c4a311cd38c4a301a7188052f1a7188052e00e50d0833b5cf8a0cb508054c0c120ce52b0cb50805280640996a2700e5034200ff0e3204cb2d050c0e3100a92d050a00e30d030422f69c623420e69c623320e69c62321ed39402311cd39402301cd394022f1ed394022e083394022c22f69c62280062073000ff1a7189482e050922929c643420e69c643320e69c643212500864311cf69c643022929c642f0e5008642d0c8508642b22f69c642904a41824233200ff00c80b030922929c623420e69c623320e69c62321ed39402311cd39402301cd394022f1ed394022e1f1494022d083394022c22f69c62290062073500ff02701402700e0833b5d02c0c120c4029daf8d2704b0433b5d02a0a76bdd0290c120c4029daf8d270481af8d270270ed7ba70233300ff0232140313020e12030f02501101d00f01d00d0833b5d02c0c120c4029dae7c6504b0433b5d02a0a76bdd0290c120c4029dae7c650481ae7c650270ed7c650233600ff021213031320e69ca932050a00c80b0309
              else
                if index < 8 then
                  0xe52b0433b5d02a0c120ce528064099102700e5033100ff01cf1001af0e01cf0d0833b5cf2c0c8839af2b04029daf2a20929daf2801af0704029daf232500ff250735f1341ae849112f01f10e01f10d0833b5f12c0c8839f12b0433b5f12a0a76b9f129250735f12806409911270ed74111233300ff250735f13401f10e0833b5f12c0c8839f12b0433b5f12a0a76b9f129212735f12806409911270ed74111232b00ff02080e030922f734e500864099105301101101d00f01d00d0833b5d02c0c88bdd02b0433b5d02a0a76bdd02906409910270ed7c510233100ff02711420e7b4e5321cd38e71301a7188052f01f10e00e50d0833b5f12c0c120ce52b0433b5f12a0c120ce52800e5032f00ff02711422f734e53320e7b4e5321cf69ca010c8132271501a7188052f01f10e00e50d0833b5f12c0c120ce52b0433b5f12a0271081ae822712700e5033c00ff20e7b4e328050420830483100a76b9f1521cd39531301cd395312f01f10e01f10d083395312c0c8839f12b043395312a0a76b9f12906201531273300ff22f734e53322f734e532250734e5312517b4e5301a7188052f1a7188052e00e50d081322128bda7188054c0c120ce52b043204c884a2f734e54a0c120ce5281ae7c65041824188054700e5034c00ff22f734e53422f734e53320e7b4e5321ed38c4a311cd38c4a301a7188052f1a7188052e00e50d083508052c0c120ce52b0c120ce52800e5033800ff22f741063422f741063320e69c6a321ed74106310106101a7190262f1a7190262e0e50086a2d0813220e7b4e50086a4c0a719026290c120c4a28004a033d00ff22f734e53422f734e53320e7b4e5321ed38c4a311cd38c4a301a7188052f1a7188052e00e50d0833b5ee820cb508054c0c120ce52b0cb50805280640996a2700e5034200ff0e3204cb2d050c0e3100a92d050a00e30d030422f69c623422f69c623320e69c62321ed39402311cd39402301cd394022f1ed394022e083394022c20e69c62280062073000ff20e69ca932050a0208120a76ba0829080901cf1001af0e01cf0d0833b5cf2c0c8839af2b04029daf2a01af0704029daf232000ff1253b5cf3301cf1001af0e01cf0d0833b5cf2c0c8941cf2b04029daf2a21219daf292433b5cf2804029daf232c00ff1ed38e503101d00f1a7188052e00e50d0833b5d02c0c120ce52b0433b5d02a02500800e5032500ff00c80b03091253b5cf342433b5cf3301cf1001af0e01cf0d0833b5cf2c04029daf2a21219daf2904029daf232700ff0250131ed38e503101d00f1a7188052e00e50d0833b5d02c0c120ce52b0433b5d02a0c120ce52800e5032a00ff22f734e53402501320e7b4e5321ee69ca010c81322505101d00f1a7188052e00e50d0833b5d02c0c120ce52b0433b5d02a0250081af8a2502700
                else
                  0x311cf620cb301840990b2f1ec204cb2e0e3204cb2d010b0c043204cb2a0a010ced73d840990b4900cb08064620cb270ed7b10b233d00ff020e12030f20e6bd88321ec204c82e0a0916643083100a76bdd05416643083100a76bdd05301d00f01d00d0833b5d02c0c863dd02b0433b5d02a0a76bdd02906463dd02708c7b5d0233800ff20e7b1063220e7b106311cf61026301a7190262f1a7190262e1cf610262d01060c043231062a0a719026291af61026270ed7b106233500ff20e7b4e5008640990a5220e7b4e5008640990a511cd38c4a301a72804a2f1a72804a2e1ec20c4a2d12538c4a2c0c120c4a2b1840990a290c120c4a280640990a27004a034400ff01531403141420152c20ced7ba12530a1314219dae33020e12080f01d00f01d00d0833b5d02c0c123125008676bdd04b0433b5d02a0a76bdd0290c123125008676bdd04806463dd02708c7b5d0233300ff00c80b030920e69c623220e69c62311cd39402301cd394022f1ed394022e1ec494022d083394022c18f69c622900620708c49402233000ff184188053320e7b4e53226c20ce5312334182463da71880550184188052f1a7188052e00e50d1ed7423341824188054c0c120ce52b043204c89c60e7b4e54a0c120ce5281af7423341824188054700e5035100ff18f6ba1233051318419dae33020e12080f26c7b5d03401d00f01d00d0833b5d02c0c89b083100a76bdd04b0433b5d02a0a76bdd02926c7b5d02806463dd02708c7b5d0233300ff26c7b5d03402301326c7b5d03101d00f1af64e302e01d00d0833b5d02c0c120c4029daf64e304b0433b5d02a0a76bdd0290c120c4029daf64e304806463dd02708c7b5d0234500ff021112031200c80b03091cd38c8c301cd38c8c2f01ec0e01ec0d0433b5ec2a0a010c8c290a010c8c27008c032200ff20e69c643220e69c643101cf1001af0e01cf0d04029c642a00640704029daf232000ff01ae0f01ee0d01ee0c0c1231ee2b04029dae2a0c1231ee2801ae0704029dae232000ff110735f1330131101cd395312f01f10e01f10d083395312c0c8839f12b043395312a0a76b9f1290c120c4029daf741314806201531270ed74131233b00ff229839ed39402190265201301101d00f1a7190262e01d00d083395302c0c120c4029dae7c5304b043395302a0a7190262906201530270ed7c530233b00ff22929c643322929c64321304182431125008643020929c642e1d0418242d0c88262f734e5008644b04029c642a20929c642800640704029dae7c53041824433f00ff1ae820cb2f050c1a72804a2f0c120c4a2b0a0b22f69ca93322f69ca9321ee69ca9311cf69ca93002090e0e3100a92d083100a92c02090800a90708132209232c00ff22f734e53322f734e53201d00f1a7188052e00e50d0833b5d02c0c120c
        else
          if index < 14 then
            if index < 11 then
              if index < 10 then
                0x2914219026281ae610262708c72906233000ff1ed38c4a321ed38c4a3101ca101a7190262f142190262e01ca0c0c120c4a2b0a719026291ae6102627004a032c00ff010a141ed38c4a321ed38c4a311cc20c4a301a72804a2f1a72804a2e1cc20c4a2d1cd38c4a2c0c120c4a2b0c120c4a280640990a27004a033800ff14219026331ed38c4a321ed38c4a311cc20c4a301a7190262f1a7190262e1cc20c4a2d1cd38c4a2c0c120c4a2b0a719026291ae6102627004a033a00ff1ed39533321ed39533311cd39533301a7189532f184189532e0e3129332d083395332c0c1231cd38c402a5534b01330a0153090c1231cd38c402a5534806201533270e500953234700ff1ed38c4a321ed38c4a311cc20c4a301a72804a2f1a72804a2e1cc20c4a2d1cd38c4a2c0c120c4a2b0c120c4a280620152a27004a033500ffff12538c4a341ed38c4a321ed38c4a311cc20c4a300e3100a92d083100a92c0c120c4a2b0c120c4a28004a032b00ff1ed50805321ed50805311cd508053000e50d1cd508052c0c120ce52b0c120ce52800e5032400ff01f112031226718805341ca10ce5301a7188052f184188052e1ca10ce52c0c120ce52b0c120ce5281ae50805272800ff00c80b03091ed39533321ed39533311cd39533301a7189532f01530e083395332c0a7189532906201533270e500953232b00ff00a70903081ed38c4a321ed38c4a3101ca101a72804a2f1a72804a2e01ca0c0c120c4a2b0c120c4a28004a032700ff1ed38c4a321ed38c4a311cc20c4a301a72804a2f1a72804a2e1cd38c4a2c0c120c4a2b0a010cf3290c120c4a28026a073000ff14219ca934050a00a70903081ed38c4a321ed38c4a311cc20c4a301a72804a2f1a72804a2e1cc20c4a2d1cd38c4a2c0c120c4a2b0c120c4a28004a033000ff18419ca92e0e3100a92d0a0a0e3204c82d00c80b08091a7280432e00e30d08041ed39402321ed39402311cd39402301ae610622f083394022c0062071c00ff01a70e030801cd1001cd0c0c120ced2b043231cd2a0a010ced290c120ced2800ed031d00ff23073da72804a190265423073da72804a190265312538c4a322092804a311cf61026301a7190262f1a7190262e1cf610262d1ed38c4a2c0c120c4a2b0a71902629004a034400ff13073da728043204c85200c80b0d09130734e33205042304940234230494023320929c62311cd39402301cd394022f1ed394022e1d0494022d083394022c20e69c62290062073000ff01301201d00f1ed395302e01d00d083395302c0c1231ee69c62015304b043395302a0a76bdd0290c1231ee69c620153048062015302708c7b5d0233b00ff20e7b4e53101d00f1a7188052e00e50d0833b5d02c0c120ce52b0433b5d02a0c120ce52806463dd02700e5032c00ff20e7b10b3220e7b10b
              else
                0xef2b04029daf2a0a010cef290c120cef2801af071f00ff00c80b03091e71918e310833bdae2c04029dae2a0a71918e2901ae071700ff0131131cd395313001f10e083395312c0c1231cf69c62015314b043395312a0a76b9f1290c1231cf69c620153148062015312708c735f1233800ff22f734e5321cc20ce53001f10e0833b5f12c0c120ce52b0433b5f12a0c120ce528064639f12700e5032900ff22f734e53322f734e532250734e531184188052e1cd7c65041824188054c0c120ce52b043204c884a2f734e54a0c120ce5281ae7c65041824188054700e5033f00ff1cd38c4a2c050b20e610263422f741063322f74106321ee61026311a7190262e0a7190262920e61026281ae610262708c74106232d00ff20e6102634232839ed39402190265320e61026321ee61026311a7190262e1d0945ed39402190264c04029daf8ca0e610264a0a719026291ae610262704029daf8ca0e61026434600ff023213031300c80b030901ee110833b5ee2c04029dae2a0a71918e2901ae0704029dae231a00ff01cf1001af0e01cf0c0c1231cf2b04029daf2a0c1231cf2801af0704029daf232000ff1ed38d48321ed38d48311cc204c8301a7189482f184189482e0e3204c82d1cd38d482c00c80b0a718948290148032e00ff1ed38c4a321ed38c4a311cc20c4a301a7190262f1a7190262e1cc20c4a2d1cd38c4a2c0c120c4a2b0a71902629004a033000ff1ed38d49321ed38d49311cc20d49301a7189492f18419ca92e0e3100a92d083100a92c0c120d492b0c120d49280149033000ff1ed38c4a321ed38c4a311cc20ce5301a7188052f184188052e00e50d083508052c0c120ce52b0c120ce52800e5032e00ff26a18805341ed38d53321ed38d53311cc20ce5301a7188052f184188052e00e50d083508052c0c120ce52b0c120ce52800e5033300ff1ed38c4a321ed38c4a311cc20c4a301a72804a2f1a72804a2e1cc20c4a2d1cd38c4a2c0c120c4a2b0c120c4a28004a033000ff1cc204cb30050c1cc20c4a300c120c4a2b0a0b10a100a9331ed730813214219ca9521ed730813214219ca9511a7189492f18419ca92e0e3100a92d083100a92c01490800a9070e500949233800ff010a131ed38c4a321ed38c4a311cc20ce5301a7188052f184188052e00e50d1cd38c4a2c0c8508052b0c120ce5280640990a2700e5033600ff1ed38c4a321ed38c4a311cc20c4a301a7190262f1a7190262e1cc20c4a2d1cd38c4a2c0c120c4a2b14219026291ae6102627004a033500ff170734e53410a10ce5331ed38c8132e0e50805521ed38c8132e0e50805511ca10ce5301a7188052f184188052e1ca10ce52c0c8508052b0c120ce5281ae508052700e5034400ff0106131ed72906321ed72906311a7190262f142190262e083129062c0a719026
            else
              if index < 12 then
                0xd7310b233d00ff020f12031020f6b988321cc204c82f0a0916643083100a76b9f05416643083100a76b9f05301f00e01f00d0833b5f02c0c8639f02b0433b5f02a0a76b9f029064639f02708c735f0233800ff20f731063220f73106311ee61026301a7190262f1a7190262e1ee610262d01060c043231062a0a719026291ae61026270ed73106233500ff20f734e5008640990a5220f734e5008640990a511ed38c4a301a72804a2f1a72804a2e1cc20c4a2d12538c4a2c0c120c4a2b1840990a290c120c4a280640990a27004a034400ff01531403141420152c20ced73e12530a1314219daf33020f12081001f00e01f00d0833b5f02c0c123125008676b9f04b0433b5f02a0a76b9f0290c123125008676b9f048064639f02708c735f0233300ff00c80b030920f69c623220f69c62311ed39402301cd394022f1ed394022e1cc494022d083394022c18e69c622900620708c49402233000ff184188053320f734e53226c20ce53123341824639a718805501a7188052f184188052e00e50d1cd7c23341824188054c0c120ce52b043204c89c60f734e54a0c120ce5281ae7c23341824188054700e5035100ff18e6be1233051318419daf33020f12081026c735f03401f00e01f00d0833b5f02c0c89b083100a76b9f04b0433b5f02a0a76b9f02926c735f028064639f02708c735f0233300ff26c735f03402301326c735f0311ae64e302f01f00e01f00d0833b5f02c0c120c4029dae64e304b0433b5f02a0a76b9f0290c120c4029dae64e3048064639f02708c735f0234500ff021112031200c80b03091ed38c8c3001cc0f1ed38c8c2e01cc0d0433b5cc2a0a010c8c290a010c8c27008c032200ff20f69c643220f69c643101ee1001ae0f01ee0d04029c642a00640704029dae232000ff01af0e01cf0d01cf0c0c1231cf2b04029daf2a0c1231cf2801af0704029daf232000ff01cd0c0c120ced2b043231cd2a0a010ced290c120ced2801ae0700ed031d00ff25179c6234106090623322f39402321ed39402311cd39402301af394022e083394022c0c1231d0945ed394024b20e61062280062073500ff011013184099102e01d00c0c1231d02b043231d02a0a77b5d0290c1231d02806409910272400ff20e61026321e719026311a7190262e01d00c0c1231d02b043231d02a0a719026291ae61026272600ff22f3b5d0320250111a77c6502e01d00c0c1231d02b043231d02a0a77b5d0290c1231d0281af8b1d0272900ff1cc204c83000c80b080920e69df13320e69df13201910e0833b5f12c04029df12a0a7191912901f1071f00ff22f394023420e610623322f39402321ed39402311cd39402301af394022e083394022c0c1231d0945ed394024b0c1231d0945ed39402480062073a00ff02121303131cc20cef3001af0e0c120c
              else
                if index < 13 then
                  0x2800a9073a00ff20e69c620152c204cb510a0c1ed38c4a310c120c4a2b0a0b2117b5ca100a719026541253b5f18394219026531f18394219ca9610265222f6b94219ca961026501a7190262f142190262e1f18394219ca9610264d1253b5f183942190264c0a719026290a9610262704a7422f69ca961026435a00ff01f11203121ed728433952c204c85100c80b0d091250094e3301ae0f0e50094e2d1250094e2c04029dae2a1841894e2901ae070e50094e232400ff00c80b03090c12320e6be2928043480a041253b5d0331f149402539a719190521253b5d0311a7191902f142191902e01d00d083129d02c01d00a0a719190290a0129d0273300ff1ed7284331050420e69ca93420e69ca9321ca100a93002290f14219ca92e0e3100a92d083100a92c0c120c4a7424f69ca94b1d093e292a0c120c4a7424f69ca94800a9073d00ff1ed38c8c32050d1250094e331250094e3101ae0f0e50094e2d0c120ced7c5250094e4b04029dae2a0a71894e290c120ced7c5250094e4801ae070e50094e233800ff02080c03091250094e69c6464106541250094e69c6464106531ed74106321ed74106310106101a7190262f142190262e1d0610262d1d0610262a0a71902629064641062704a74106234400ff01ca0d030b1253b5f18394219026541253b5f18394219026531ed74106321ed74106310106101a7190262f142190262e08339402539af8c1064c0a719026292117b5ca100a719026481af8c1062704a74106234e00ff01f11203121ed38c8c31050d00c80b03091250094e341250094e3301ae0f0e50094e2d04029dae2a0a71894e2901ae070e50094e232400ff01f11203121ed38c8c31050d1ed38c4a310833b5ca2c0a0b1ca10ce5301a7188052f1a7188052e00e50d0c120ce52b0c120ce5281ae508052700e5032400ff01cd10142014ed2e083129cd2c0c120ced2b01cd0a0a010ced290c120ced280a0129cd2700ed032700ff2307b9a72804a19026542307b9a72804a190265312538c4a322092804a311ee61026301a7190262f1a7190262e1ee610262d1cd38c4a2c0c120c4a2b0a71902629004a034400ff1307b9a728043204c85200c80b0d091307b4e33205042304940234230494023320929c62311ed39402301cd394022f1ed394022e1f0494022d083394022c20f69c62290062073000ff0130121cd395302f01f00e01f00d083395302c0c1231cf69c62015304b043395302a0a76b9f0290c1231cf69c620153048062015302708c735f0233b00ff20f734e5311a7188052f01f00e00e50d0833b5f02c0c120ce52b0433b5f02a0c120ce528064639f02700e5032c00ff20f7310b3220f7310b311ee620cb301cc204cb2f1840990b2e0e3204cb2d010b0c043204cb2a0a010ced7b9840990b4900cb08064620cb270e
                else
                  0x12538c4a3112538c4a301a72804a2f1a72804a2e01ca0d01ca0c0c120c4a2b0c120c4a28004a032c00ff1ed3940233018e121ed394023001ae0f1f0494022d083394022c20f69c622900620704029dae232700ff18419daf321250086409912639af511250086409912639af5001af0e0e32324f2d024f0c0c12324f2b04029daf2a0a0129cd38c813224f49024f0801af0704029daf234300ff00c80b030901f2131253b5f2311253b5f2301a7191922f01920e01f20d0833b5f22c0433b5f22a0a71919229062539922704a735f2233100ff1ed38c8c3312538c8c3112538c8c3001af0e01cc0d01cc0a0a010c8c2901af07008c032300ff1ed74906341ed74906331250094e69c6464906511250094e69c6464906501a7190262f142190262e1d2610262a0a7190262924e61026281ae610262704a74906234100ff1f261026341f261026331253b5f26394219026511253b5f26394219026501a7190262f142190262e1cd7c9062c1cd7c9062a0a719026291ae61026270ed7c906234100ff01ae0f030f00c80b03091ed38c8c341ed38c8c3312538c8c3112538c8c3001cc0d01cc0a0a010c8c290a010c8c27008c032700ff0130110311142014ed2e01cd0c0c120ced2b01cd0a0a010ced290c120ced280a0129cd2700ed032200ff1250086431125008643001ae0f0e5008642d04029c642a0a71894e290064070e50094e232400ff1a7188052f184188052e00e50d1ca10ce52c0c120ce52b1cc20ce52a0c120ce5281ae508052700e5032900ff12500864331ed7284339533418245226950864311ca100a76be334182450233418242f14929c642e0e5008642d0c89c5ed72925008644b133418242a14e69c642926950864280064070e50094e6be3341824435300ff26929dae341250094e331ed39533418241894e521ed39533418241894e5101ae0f0e50094e2d0c89a54e2b04029dae2a014e0926929dae2801ae070e50094e234000ff00c80b03091ed39533321ed39533311cd39533301a7189532f0e3129332d083395332c01330a06201533270ed72933232b00ff26929daf34022f1326929daf311ca4ce2f3001af0e0e54ce2f2d0c120c4a734e54ce2f4b04029daf2a14219daf290c120c4a734e54ce2f4801af0704029daf234000ff01f11203121ed38c4a31050b00c80b043204c82a08091ca100a9301a7189492f01490e0e3100a92d083100a92c00a9070e500949231f00ff20e69ca010e6961026541ed728402a5841cd66521ed728402a5841cd66511a7190262f142190262e01d00d133190262c269610262b01d00a0a7190262926961026234200ff0c120c4a2b050b00430a030420e69ca9341ed38c4a7410609189521ed38c4a7410609189511ca100a9301a7191892f14219ca92e0e3100a92d083100a92c20e69ca9
          else
            if index < 16 then
              if index < 15 then
                0x1c719026301a7190262f083129062c01060a142190262914219026280a012906272400ff1ed38c4a321ed38c4a311c719026301a7190262f0833952a2c0c120c4a2b14219026290620152a272800ff1717b4e5008640990a541ed38c4a321ed38c4a311c72804a301a72804a2f083100a7735f15990a4c0c120c4a2b0c120c4a280640990a273700ff01f112031214219026331c719026301a7190262f083129062c01060a0a7190262914219026280a012906272600ff00c80b03091ed39533321ed39533311cd39533301ae395332f083395332c01330a01530906201533272400ff1ed38c4a321ed38c4a311c72804a301a72804a2f0833952a2c0c120c4a2b0c120c4a280620152a272800ff01f11203121ed38c8c31050d142014ee34142014ee3301ae0f0c120cee2b04029dae2a0a010cee290c120cee2801ae072400ff00c80b03091ed39402321ed39402311cd39402301ae394022f083394022c0062071c00ff01cd100c120ced2b04029dcd2a0a010ced290c120ced2801cd071a00ff1ed7310b30483100a9531ed7310b30483100a9521683048c734e3100a9501a719026431ca100a94f14219ca92e0e3100a92d083100a92c02090b1cc42e092a18419ca92800a90708132e09234c00ff1ed7310b331ed7310b321250094e69c64620cb511250094e69c64620cb501ae620cb2f1840990b2e0e3204cb2d010b0c043204cb2a00cb08064620cb2704a7310b234200ff166430833b5ca100a9541ed38c4a7308132e09531ed38c4a7308132e0952166430833b5ca100a9501a719026431ca100a94f14219ca92e0e3100a92d083100a92c02090b1cd394021918832e094a18419ca92800a90708132e09235b00ff01301103111ed73106331ed73106321a7190262f142190262e0e3231062d01060c043231062a0a719026291ae610262704a73106233000ff1250094e620c120ced511250094e620c120ced50142014ed2e01cd0c0c120ced2b01cd0a0a010ced290c120ced280a0129cd2700ed033600ff1253b5f23101f2101a7191922f01920e01f20d0833b5f22c0c120c402a60f6b9924b0433b5f22a0a719192290c120c402a60f6b99248062539922704a735f2234000ff12538c8c3112538c8c3001af0e01cc0d0c1231cd38c402a60f4b01cc0a020f090c1231cd38c402a60f4801af07008c033000ff1ed729063318419daf824a012906521307b5ca100a719026511ed72906301a7190262f142190262e0e3129062d083129062c01060a0a7190262914219026281ae610262708c72906234900ff18419daf3214219daf31131539af3001af0e1ca8a60f2d1ca8a60f2c0c1231cd38c402a60f4b04029daf2a020f090c1231cd38c402a60f4801af0704029daf234000ff18419ca932050a18e508673200a70908081ed38c4a33
              else
                0x500864341cd50864331cd50864321ea69c64311ea69c643014219ca92f1aa100a92e0e5008642d04029c642a00640704a69ca9233500ff12500864341cd50864331cd50864321f04182431230418242f1a7188054be30418244e0e5008642d0c8845e92804a69c644b20f50864280064070ed508054be3041824434400ff00c80b0309012f141cd3952f331cd3952f321a71894f2e014f0d0833952f2c0620152f270e50094f232400ff14d38c8c2f050d083100a72c05081cd50805331cd50805321ea10ce5311ea10ce5301a7188052e00e50d0c120ce52b1a7188052a0c120ce52800e5032e00ff083100a72c01a70a08081ea10ced311ea10ced30014d0f0c120ced2b0a010ced290c120ced2800ed031f00ff0e3100a92d083100a92c0a0a01aa0e0c120c4a2b0c120c4a2801aa07004a031300ff083394022c0c120ced2b0a010ced290c120ced2800620700ed031a00ff1253b9af3420929daf3314219daf300833b9af2c0c120c402a60a71daf4b04029daf2a20a71daf290c120c402a60a71daf4801af073500ff20a10ce5331ed3b950321ed3b950311a7188052f0833b9502c0c120ce52b1c7188052a0c120ce5281ae50805272d00ff01f11203121ed3b9503105111ed38c8c3114e38c8c300a0d20a10ce53420a10ce5331a7188052f0c120ce52b1c7188052a0c120ce5281ae50805272300ff1ed38c4a321ed38c4a311a72804a2f0833b5ca2c0c120c4a2b0c120c4a2801ca072100ff142014ed30083129cd2c0c120ced2b01cd0a0a010ced290c120ced2801cd071f00ff01ae0f083394022c0c120cee2b0a010cee290c120cee280062071a00ff25071c6234106090623320e39402321ed39402311cd39402301ae394022f083394022c0c1231f1941cd394024b22f61062280062073500ff011113184099112f01f10c0c1231f12b043231f12a0a7735f1290c1231f12806409911272400ff22f61026321c719026301a7190262f01f10c0c1231f12b043231f12a0a719026291af61026272600ff20e3b5f1320251101a7742512f01f10c0c1231f12b043231f12a0a7735f1290c1231f1281ae831f1272900ff1ec204c83100c80b080922f69dd03322f69dd03201900f0833b5d02c04029dd02a0a7191902901d0071f00ff20e394023422f610623320e39402321ed39402311cd39402301ae394022f083394022c0c1231f1941cd394024b0c1231f1941cd39402480062073a00ff02321303131ec20cee3101ae0f0c120cee2b04029dae2a0a010cee290c120cee2801ae071f00ff00c80b03091c71918f300833b9af2c04029daf2a0a71918f2901af071700ff1717b4e534010a131ed38c4a321ed38c4a311c718805301a7188052f0833b9af8acc8508054c0c8508052b0c120ce5280640990a273500ff01f1120312010613
            else
              if index < 17 then
                0x233300ff12538c4a33050b125008676a9cc204c85300c80b043204c82a12091ea100a9311ea100a930083100a92c00a90704a69ca9231700ff1ea10ce5311ea10ce5301cd508052c0c120ce52b1a7188052a0c120ce5281ae508052700e5032600ff26961026340106131ca69ca010c8c4cd06521ea734e3100a961026511ea734e3100a961026501a7190262a0a7190262926961026280a961026270e54cd06233f00ff00c80b03091ca100a9321ea100a9311ea100a930083100a92c1a7191892a00a90704a69ca9232100ff1253b5d283d4219026541253b5d283d4219026530106121ea74906311ea7490630083100a76b94f849064c1a7190262a0a719026292507a9cd3940219026481aa749062704a74906234900ff01f011031100c80b03091250094e341250094e330833b54e2c01ae0a0a71894e2901ae070e50094e231f00ff1cd50805321ea10ce5311ea10ce5300c120ce52b1a7188052a0c120ce5281ae508052700e5032600ff1ea100a76b98409972511ea100a76b984099725014d3940219026431d24f184099722e01d20d01d20c0c1231d22b043231d22a0a0129a719026431d2491840997228064099722708c41972234c00ff024e14030f24e6a843341a7280432e0a041ea100a719026431d2511ea100a719026431d25014d3940219026431d24f01d20d01d20c0c1231d22b043231d22a0a0129a719026431d2490c1231d228062535d2274200ff1ea69ca010c813218e511ea69ca010c813218e501421918e2f1421918e2d083129ae2c01ae0a0a71918e29018e0801ae070813218e233600ff14d7326830483100a74f0a0826c20ce53418418805331cd50805321ea10ce5311ea10ce530184188052e00e50d1cd508052c0c120ce52b1a7188052a0c120ce52800e5033800ff00c80b030901cc121ea10c8c311ea10c8c3014d38c8c2f1aa10c8c2e01cc0d0433b5cc2a0a010c8c290a010c8c27008c032c00ff1cd50864321ea69c64311ea69c643014219dae2f0e5008642d01ae0a0a0129ae2900640704029dae232900ff24e6a9e939402190265401d2131e93b5d2311e93b5d230142190262f1a7190262e0833b5d22c0c120c4029d2f535d24b062535d2273500ff024e141e929dae311e929dae3014219dae2f083129ae2c0c120c4029d2f535d24b0c120c4029d2f535d24801ae072e00ff1cd53d2728043204c85300c80b0d091e929dae311e929dae3014219dae2f083129ae2c01ae071700ff01d21303131cd38c4a32050b1ea100a9311ea100a93014219ca92f1aa100a92e083100a92c0c120ce92b0c120ce92800a9072600ff1cd5080538c8132189531cd5080538c8132189521ea100a9311ea100a93014219ca92f1aa100a92e0e3100a92d083100a92c1a7191892a01890800a90704a69ca9234200ff12
              else
                if index < 18 then
                  0x0ced290c120ced2800ed031f00ff1a7188052e00e50d1ed508052c0c120ce52b0c120ce52800e5031a00ff2717354201527190265412719026331d19a4a0129a71902652269280433b54f61026511ea6ba33494021902650142190262f1a7190262e1ea6ba3349402190264c1a7190262a1ae8cd250094f61026475000ff01d11203121ea100a93014219ca92f1aa100a92e083100a92c0c120ce92b1ec20ce92a0c120ce92800a9072600ff0c8610672b05081250094f341250094f331cd5080538c813218f521cd5080538c813218f511a71894f2e014f0d0833b54f2c1a71918f2a0a71894f29018f080e50094f233d00ff125008643412500864331cd50864321cd50864311ea69c64301a71894f2e014f0d04029c642a0a71894f290064070e50094f233300ff1cd50805321cd50805311ea10ce530184188052f1a7188052e00e50d1ea10ce52c0c120ce52b1a7188052a0c120ce52800e5033300ff1ea10ced30014d0f1ea10ced2c0c120ced2b1ec20ced2a0a010ced290c120ced2806463d4d2700ed032900ff20f534e3100a9610265412c20c4029daa7c106531cd7c106321cd7c10631010610142190262d0a7190262920f534e3100a9610264804a7c106233a00ff211735ea100a719026541253b5d183d4219026531d183d4d39402190265220f534e3100a9610265122e6bd4219ca96102650142190262d1253b5d183d42190264c0a7190262904a7c22e69ca961026435000ff01d11203121cd7a8433952c204c85100c80b0d091250094f33014f0d1250094f2c1841894f290e50094f231700ff1253b5d183d4219026541253b5d183d4219026531cd7c106321cd7c10631010610142190262d0833940253dae8c1064c0a71902629211735ea100a7190264804a7c106234400ff01d112031200c80b03091250094f341250094f33014f0d0833b54f2c0a71894f290e50094f231c00ff1cd50805321cd50805311ed508053000e50d0c120ce52b0c120ce52800e5031f00ff01ed10083129ed2c0c120ced2b0a010ced290c120ced2800ed031a00ff025314031424e3b54f33051024e38c8c3314d38c8c2f0a0d1c718805321ea10ce5311ea10ce5300c120ce52b1a7188052a0c120ce5281cd50805272300ff1ea10cee311ea10cee30142014ee2f083129ae2c0c120cee2b01ae0a0a010cee290c120cee2801ae072900ff0132131ea734e50086409912511ea734e5008640991250083395322c0c1231ca69c62015324b043395322a0a010ced5398409912490c1231ca69c62015324806409912274400ff00c80b03090249141ea100a9311ea100a930083100a92c02490a00a90704a69ca9231d00ff0249141ea100a9311ea100a930083100a92c0c1231ca69c62015324b043395322a0c1231ca69c62015324800a90704a69ca9
                else
                  0x1250094d271c00ff1cd508643320f508643212500864311e929c6430125008642f0c883d250094d71c644b1f0418242a1f0418242920f50864280064073500ff1cd508643320f508643212500864311e929c64300c883d250094e69c644b1f0418242a1f0418242920f50864280064070ed728402a5f041824433a00ff1cd53d2500864099105312f534e5008640991051125008676b984099104f184099102e0e3129f02d083129f02c0c1231cd38c402a5f04b01f00a01f0090c1231cd38c402a5f04806409910270402a5f0235100ff00c80b03091cd53e0830483100a9541cd53e0830483100a95320830483100a76a9e95201e91014219ca92f1aa100a92e0e3100a92d083100a92c01e90a00a90704a69ca9234000ff0813220f4940219daa4c0a0b083100a72c01a70a080820f494ed321250094d311ea10ced30014d0f0c120ced2b0a010ced290c120ced2800ed032400ff2297c9063420f4c50633010611142190262f1a7190262e142190262d0833b5420152f849064c2507a4a0129a719026480a97c906270e54c506233a00ff020f13031020f49402534e3204c8530a0922830483129a72a5f054106090676a8402a5f0511a72a5f02e0e3129f02d083129f02c0c88a5f02b01f00a01f0090a0129f0270402a5f0233800ff23283d4d3940219026542128a4a76b94219026532297a9cd3940219026522507a9cd3940219026512514bd4d3940219026501ca7c25149402190264c1a7190262a0a719026291ae61026270402a63283d4e61026435500ff083100a72c01a70a080823283d4d3420f494ed3320f494ed321250094d311ea10ced30014d0f0c120ced2b0a010ced290c120ced2800ed032e00ff021213031320f49402534e3204c85200c80b0d0901e91014219ca92f1aa100a92e0e3100a92d083100a92c01e90a00a90704a69ca9232200ff00c80b0309012f111a71894f2e014f0d0833952f2c0433952f2a0a71894f290620152f270e50094f232400ff1ea10ce5301a7188052e00e50d0833b54f2c0c120ce52b1a7188052a0c120ce52800e5032400ff20b3048c341cd38c8c331cd38c8c3212538c8c3101661001ec0d209280433b54f610264b0a71902629008c032c00ff2114940253da719026541cd7b106331cd7b10632209280433b54f6102651229280433b54f6102650142190262d01060c0a7190262904a7b106233a00ff125008676a9ec204cb510a0c1cd53d8830483100a9531cd53d8830483100a9520e3100a92d083100a92c18419ca92804a69ca9232800ff00c80b03091cd38c8c331cd38c8c3212538c8c3112538c8c3001ec0d0a010c8c29008c031f00ff1cd50864331cd508643212500864311250086430014f0d0a71894f290e50094f232100ff1250094d311250094d3001ed0c0c120ced2b0a01
      else
        if index < 28 then
          if index < 23 then
            if index < 21 then
              if index < 20 then
                0x321ca100a9311aa100a92e0e3100a92d083100a92c22e69ca92800a90704a69ca9232c00ff12538c4a300c120c4a2b0a0b22e69ca9321ca100a9311aa100a92e0e3100a92d083100a92c22e69ca92800a90704a69ca9232600ff22e508643322e50864321cd508643112f4182430125008642f14d38c402a60f418244e0e5008642d0c87c1250094e69c644b04029c642a20f41824291e929c64280064070ed728402a60f41824434e00ff1f049402539a7190265422e534e3100a97c1665322e534e3100a97c166521cd3952f31142190262e142190262d0833952f2c020f0b1a7190262a0a97c166270e54c166234400ff12538c4a2f0c120c4a2b0a0b01e91422e69ca93322e69ca9321ca100a9311aa100a92e0e3100a92d083100a92c01e90800a90704a69ca9232c00ff00c80b030901e91422e69ca93322e69ca9321ca100a931083100a92c01e90a00a90704a69ca9232200ff02321303131cd3952f31012f101420152f2e1420152f2d0833952f2c0c120ced728402a60f4b0433952f2a020f090c120ced728402a60f480620152f270402a60f233d00ff12538c4a30050b00c80b043204c82a080922e69ca93322e69ca9321ca100a9311aa100a92e0e3100a92d083100a92c00a90704a69ca9232600ff00c80b03091250094e301250094e2f014e0d0833b54e2c01ae0a0a71894e2901ae070e50094e232200ff12538c4a3012538c4a2f0c120c4a2b0a010ced290c120c4a2801aa07004a031f00ff1a7188052e00e50d0c120ce52b1a7188052a0c120ce5281ae508052700e5031f00ff1060918e3320f49dae321060918e301421918e2f083129ae2c0c883d4d394021918e4b01ae0a20f49dae2801ae072e00ff20f4940219dae61026521cd3a5f031142190262f1a7190262e0833a5f02c0c1231cd38c402a5f04b01f00a1ae61026273000ff22e610263420f535d13320f535d1321e93b5d130142190262f1a7190262e01d10c0c1231d12b1a7190262a1ae61026273000ff00c80b030920f49dae3320f49dae321e929dae301421918e2f083129ae2c01ae0a01ae071f00ff00c80b03091cd3952f3118419d2f2e0833952f2c0433952f2a012f071700ff01d1121e93b5d1301253b5d12f1aa7a4e500864099114e0833b5d12c0c120c4029d2f535d14b0433b5d12a0c120c4029d2f535d14806409911273a00ff01d1121e93b5d1301253b5d12f02510e0833b5d12c0c120c4029d2f535d14b0433b5d12a0c120c4029d2f535d148062535d1273300ff00c80b030922e69d2f3422e69d2f331cd3952f321cd3952f311a71894f2e0833952f2c0433952f2a012f072600ff1cd53d2728043204c85200c80b0d091e929dae3014219dae2f083129ae2c01ae0a01ae071500ff1ea10ced30014d0f0c120ced2b0402a4ed2a0c120ced28
              else
                0x291ae61026270ed508054be5161026435f00ff020f13012f101420152f2e1420152f2d0833952f2c0c1231ca69c620152f4b0433952f2a020f090c1231ca69c620152f480620152f270402a60f233b00ff01e91218419ca9311aa100a92e0e3100a92d083100a92c0c1231ca69c620152f4b0433952f2a0c1231ca69c620152f4800a90704a69ca9233800ff01e913030a228304833b5420152f541060918e69c620152f51012f101420152f2e1420152f2d0833952f2c0c1231ca69c620152f4b0433952f2a0c1231ca69c620152f480620152f270813222c735420152f434e00ff12f9458e6a843204cb500a0c2327a4a76b94219026541f28b1cd3940219026531e9280433b54e610265224f49402539a71902651251610262f142190262e142190262d2327a4a76b942190264c1a7190262a0a719026291ae61026270ed508054be5161026435a00ff01f21303131e92804a734e3204c85200c80b0d0912538c8c3012538c8c2f1aa10c8c2e01cc0d01cc0a0a010c8c290a010c8c27008c032200ff12538c4a30050b125008676a9cc204c85000c80b043204c82a120918419ca9311aa100a92e0e3100a92d083100a92c00a90704a69ca9231c00ff1250086430125008642f014e0d01ae0a0a71894e290064070e50094e231d00ff2097a9cd3940219026541ea745063322e53d3032010611083395302c1a7190262a0a7190262922e53d30281aa745062704a74506233500ff01e91322e69ca9321ca100a931083100a92c01e90a22e69ca92800a90704a69ca9232200ff111735420152f598245322e50864321cd508643112f5982430125008642f14d38c402a60f598244e1d1418242d1e929c642b1d1418242a20f598242922e50864280064070ed728402a60f59824434e00ff22e534e3100a983d66521253b5d13001660f142190262e01d10d083129d12c1f049402539a7190264b01d10a0a719026290a983d66270e54bd66233b00ff1833952f341e92804a734e36102653228304833b5420152f52010611012f10142190262e142190262d1a7190262a0a719026290c1230676b9420152f4804a74506234200ff1e929c643322e50864321cd508643112f5982430125008642f22832de92804a69c644e1d1418242d1e929c642b1d1418242a1eb3222e534e5008644922e50864280064074400ff228304833b5420152f521cd3952f31012f101420152f2e1420152f2d0833952f2c0c88b94d38c402a60f4b0433952f2a020f090c120ced728402a60f480620152f270402a60f234700ff1f049402539a719026541f049402539a7190265322e534e3100a97c166521253b5d12f142190262e01d10d083129d12c20f49402539a7190264b01d10a0a97c166270e54c166234700ff12538c4a2f0c120c4a2b0a0b01e91401e91322e69ca9
            else
              if index < 22 then
                0x4a30050b22b3218e534e3100a95322b3218e534e3100a9521660918e534e3100a9511aa100a92e0e3100a92d083100a92c1060918e534e3100a94b18419ca92800a90704a69ca9234400ff125008676a9cc204cb50125008676a9cc204cb4f1840990b2e0e3204cb2d010b0c043204cb2a0a010ced539840990b4900cb08064620cb2704a7310b233d00ff125008676a9cc204c850125008676a9cc204c84f01880e142190262d01060c1a7190262a0a719026291ae610262704a73106233300ff166091913416609191331250094e69c6409911501250094e69c64099114f0e3231112d01110c0c1231112b043231112a0a71919129064099112704a73111233f00ff22861026321250094e69c6464506501250094e69c64645064f142190262d01060c1a7190262a0a719026291ae610262704a73106233500ff0251141250094e69c6409911501250094e69c64099114f184099112e0e3231112d0c1231112b043231112a0a010ced539840991149025108064099112704a73111234200ff0251141250094e69c6409911501250094e69c64099114f184099112e0e3231112d01110c0c1231112b043231112a0a010ced539840991149023208064099112704a73111234500ff02281303091250094e69c6409911501250094e69c64099114f184099112e0e3231112d01110c0c1231112b043231112a0a010ced539840991149064099112704a73111233f00ff125008676a9cc204c850125008676a9cc204c84f01880e0e3204c82d00c80b043204c82a0a7191882906253988270ed53988233300ff12538c8c3012538c8c2f142190262e01cc0d01cc0a0a719026291ae6102627008c032200ff2287a4a76b94219026531e88b1cd3940219026520106111250094e69c64645065001060f142190262e142190262d2287a4a76b942190264c1a7190262a0a719026291e9280433b54e61026481ae61026270e54bd06235600ff22c734e5008640990f5422c734e5008640990f531840990f31012f101840990f2e1420152f2d0833952f2c0c1231ca69c620152f4b0433952f2a0a010ced539840990f490c1231ca69c620152f480640990f275300ff1e83048c3212538c8c3012538c8c2f1aa10c8c2e01cc0d0c87a4a0129cd38c8c4b01cc0a1e83048c290a010c8c27008c033100ff00c80b030924f535cc3424f535cc331ea10c8c3212538c8c3001cc0a0a010c8c290a010c8c27008c032400ff1841894f31012f100833952f2c0c1231ca69c620152f4b0433952f2a0a71894f290c1231ca69c620152f480620152f270e50094f233500ff25161026342097ca2c7354219026531f049402539a7190265224f824a76b94219026511f28b1cd394021902650251610262f142190262e142190262d2327c1253b542190264c1a7190262a0a719026
              else
                0x4a491a72804a28004a033a00ff1ec20ce5341421918f41970734e5531421918f41970734e552166434e530184188052f1a7188052e00e50d1f45c1cd41824188054c0c120ce52b043204c87d170734e54a1a718805281ae82e8f41824188054700e5035600ff01d01103111e8304833405041421902633142190263201060f1a7190262e01060d0833b5062c0433b5062a0a719026291a7190262806463d06272e00ff1e869c6434142014e35c5cd4182453142014e35c5cd41824521cd41824311cd418243020e69c642f20f418242e0e3598242d043598242a1ae8ac64280ed41824234100ff01d01103111e8304833005041f073506341421902633142190263201060f1a7190262e01060d0833b5062c0433b5062a0a719026291a719026281ae83d06273300ff01d01103111cd38c8c30050d083100a92c050a14219da83314219da83201a80e0e3204c82d00c80b043204c82a01a80704029da8232200ff01a80e03091a7280432e1a728043280a041cd39402311cd394023010d394022f106090622d083394022c0c869c622b0062072100ff010d0f0c120ced2b0a010ced290c120ced280640990d2700ed031a00ff1a7190262e0c120ced2b0a7190262900ed031200ff20e534e5008640990f5320e534e5008640990f521cd3952f301420152f2e1420152f2d012f0c0c12312f2b0433952f2a1840990f290c12312f280640990f270ed728402a5840990f434900ff1e929dae311250094e2f014e0d1250094e2c0c87a584188053b54e4b01ae0a1841894e291e929dae2801ae070e50094e233100ff1e929dae5086409910521e929dae5086409910511253b5d02f14d38c402a584099104e01d00d083129d02c0c123125008676a9d04b01d00a18409910290c123125008676a9d04806409910270ed728402a58409910435600ff021314031420e534e500864625f2530a1320e69ca93301e912080a20e6a843331e928043320a76a843290f041cd3952f301420152f2e1420152f2d012f0c0c12312f2b0433952f2a0c12312f280620152f272600ff00c80b03091e929dae321e929dae311250094e2f014e0d1250094e2c01ae0a1841894e2901ae070e50094e232700ff00c80b03091ca100a9301aa100a92e0e3100a92d083100a92c1a7191892a00a90704a69ca9232100ff12c20c4a2f12538c4a2c0c120c4a2b18419daa290c120c4a2801aa07004a031f00ff01e91422b3218e534e3100a95322b3218e534e3100a9521660918e534e3100a951083100a92c10c729e92b01e90a18419ca92800a90704a69ca9233b00ff01e91422b3218e534e3100a95322b3218e534e3100a9521660918e534e3100a9511aa100a92e0e3100a92d083100a92c1060918e534e3100a94b0433952f2a18419ca92800a90704a69ca9234c00ff12538c
          else
            if index < 25 then
              if index < 24 then
                0x26280a012906272100ff1cd38c4a311cd38c4a30010a0f1a72804a2e0833b50a2c0c120c4a2b1a72804a280640990a27004a032900ff18419ca9331ca100a9311ca100a93018419ca92f01490e083100a92c0c869ca92b1a7189492800a9070e500949232e00ff18419ca93418419ca9331ca100a9311ca100a93001490e083100a92c0c869ca92b1a7189492800a9070e500949232e00ff12500864321cd41824311cd418243014929c642e0c869c642b14e69c64291ae50864280064070ed41824232b00ff01ca1101ca1010d38c4a2f1a7188052e0833b5ca2c0c120ce52b1a718805281ae508052700e5032700ff2725086434249508643312500864321cd41824311cd418243010d38c402a653598244f1a7188054aa53598244e0e5008642d272508642b253598242a25359824291a7188054aa5359824480064070ed41824235300ff1cd39532311cd395323010d395322f1a7189522e0e3129322d083395322c01320a0152091a7189522806201532270e500952233300ff125008643424d41824331cd41824311cd41824300e5008642d0c869c642b24d418242a15269c64290ed41824232d00ff024a131cd38c4a311cd38c4a3010d38c4a2f00e50d0833b64a2c0c120ce52b00e5032200ff025314031424a4940219026435d05301d0110d1124a10c8c331cd38c8c300a0d14219da83201a80e0e3204c82d00c80b043204c82a14219da82901a80704029da8232200ff0e3100a92d050a1cd38c4a311cd38c4a3010d38c4a2f1a72804a2e0833952a2c0c120c4a2b1a72804a280620152a27004a032b00ff166434e53424718805331ca10ce5311ca10ce53010d38c8132e0e508054f1a7188052e20e508052b1a718805281ae50805273200ff01d0110311247190263301060f142190262e0833b5062c0a719026291a7190262824a73506272100ff1cd39532311cd395323010d395322f01520e083395322c0c86b9522b0a718952291a7189522806201532270e500952233000ff01d01103111ca100a730050824a735063424a7350633142190263201060f142190262e0833b5062c0a719026291a7190262804a73506232b00ff00a709030801ca1101ca1010d38c4a2f1a72804a2e0833b5ca2c0c120c4a2b1a72804a28004a032200ff14219ca97c1cd418245314219ca97c1cd41824521cd41824311cd4182430125008642f20f418242e0e5008642d0c869c642b04029c642a1e869c64291e929c64280064070ed41824234900ff015213031314219dae32050f1e929c64341cd41824311cd4182430125008642f0e5008642d0c869c642b04029c642a1e869c64291e929c64280064070ed41824233500ff1ec20c4a341cd38c4a311cd38c4a3010d38c4a2f1a72804a2e10658c4a2d081321ae82c672804a4c0a76ba0b321ec20c
              else
                0x01d00c0c1231d02b043231d02a0c1231d02806409970270ed41970232a00ff20e6106a3420e6106a33166434e532166434e5311cc20ce53010d38c4a2f184188052e00e50d083508052c0c120ce52b1a7188052800e5033800ff18419ca92e050a1a7280432e050420e610623420e6106233166090623216609062311cd394023010d394022f106090622d083394022c0c869c622b1ae61062280062073500ff1660918e321660918e311060918e2f1060918e2d081321ae2c04029dae2a0a71918e2901ae0801ae0704029dae232e00ff01060f1a7190262e01060d0833b5062c0433b5062a0a719026291a719026281ae610262708c73506232900ff01d01103111cd38c8c30050d24929da83424929da83312a19da83201a80e0e3204c82d00c80b143204c82904029da8232400ff1cd38d49311cd38d493010d38d492f1a7189492e0e3100a92d083100a92c0c869ca92b1a718949280149032b00ff1cd38c4a311cd38c4a3010d38c4a2f1a7188052e00e50d083508052c0c120ce52b1a7188052800e5032900ff1cd39532311cd395323010d395322f1a7189522e0e5009522d083395322c0c120d522b0a718952291a718952280152033000ff1e869ca010d52610265424a190263314219026321cd43d250095261026511cd43d2500952610265001060f1a7190262e01060d24a190262c0a719026291a7190262815261026234700ff24c204c833143204c8321cd394021aa4c204c8511cd394021aa4c204c85001a80e0e3204c82d24a19da82c00c80b04029da8233300ff24a10c8c34050d1cd38d52311cd38d523010d38d522f1a7189522e0e5009522d0c120d522b0a718952291a718952280152032b00ff083100a92c050a1cd38c4a311cd38c4a3010d38c4a2f1a72804a2e0e50086a2d0c120c4a2b1a72804a28004a032600ff24929dae33020e1224929dae3010a4ca0e2f081321ae2c0c120c4a434e54ca0e4b14219dae2901ae0801ae0704029dae233100ff2495086434249508643312a41824321cd41824311cd41824301a8508642e0c8508642b14869c642914929c642800640704a41824233500ff01d011031110a100a92f1a7189492e083100a92c0c869ca92b01490800a9070e500949231f00ff1cd38c4a311cd38c4a30010a0f1a7188052e0833b50a2c0c8508052b1a718805281a8508052700e5032900ff02721424a10ce5331cd42a535982418805511cd42a5359824188055010a10ce52f1a7188052e081321522c02720b0152081a8508052700e5033900ff1cd39532311cd395323010d395322f1a7189522e083395322c0a7189522901520806201532270e500952232b00ff025314031424a435d03301d011081124a434e3331cd42843300a04142190263201060f1a7190262e083129062c0a71902629142190
            else
              if index < 26 then
                0x06201531270e500951233500ff02321303131671894e34014e1110659dae2f081321ae2c04029dae2a0a71894e2901ae0801ae072200ff17072a3234023213081301701422a734e50086409970520d111707284029da83048c5422a10c8c321ca10c8c30140d14e82cc83101a80e0e3204c82d00c80b043204c82a0a0129d05982419da84901a80704029da8232700ff1ca100a730050822a735063322a7350632142190263101060f142190262e01060d0833b5062c0433b5062a0a719026291a7190262804a73506233300ff00a709030801ca1010d38c4a2f1a72804a2e01ca0d0833b5ca2c0c120c4a2b1a72804a28004a032200ff1cd394023010d394022f106090622d083394022c0c869c622b01ae0800620704029dae232400ff132839a830483394025320e610623216609062311cd394023010d394022f212494022e106090622d083394022c212494022b2505990d7308339402491f249402280062070ed73081321f249402434e00ff166434e5311cc20ce530250734e52f02120e00e50d081321f22c02120b04029c6463a0b321f24a01f2081a832e122700e5033200ff24929c623320e610623216609062311cd394023010d394022f212494022e106090622d083394022c212494022b2505990d7308339402491ae61062280062070ed7308132e1249402434900ff18e6a0cb3425073083100a76a0cb53020b121cc204cb3025073083100a76a0cb4f020b0e0e3204cb2d083100a76ba127a0cb4c043204cb2a0a76a0cb2900cb0806463a0b274500ff24f4182433020e1216643e50734e500864511cd4182430250598242f1d0598242d020e0b04029c642a0a010ced7424f418244901ae080064070ed41824233e00ff10d38c8c2f050d10d730832f00830c080425073083100a76a0cb5425073083100a76a0cb53020b121cc204cb30020b0e0e3204cb2d043204cb2a0a76a0cb2900cb0806463a0b273600ff017011184099702e01d00d01d00c0c1231d02b043231d02a0c1231d02806409970270ed41970232700ff1660918e311060918e2f0e3204cb2d081321ae2c043204cb2a0a76a0cb2900cb0801ae0704029dae232900ff20e61062331660906232166090623110d394022f213494022e106090622d083394022c213494022b2705990d7308339402491f349402280062070ed73081321f349402434400ff26929c623420e61062331660906232166090623110d394022f213494022e106090622d083394022c213494022b2705990d7308339402491ae61062280062070ed7308132e1349402434900ff26f4182434020e1316643e70734e5008645216643e70734e50086451270598242f1d0598242d020e0b04029c642a0a010ced7426f418244901ae080064070ed41824234300ff017012017011184099702e01d00d
              else
                if index < 27 then
                  0x2b207188052a1a718805281ae50805272d00ff1660918e69c6201530521660918e69c62015305110d395302f01500e0e5009502d083395302c0c86b9502b043395302a0a718950291a7189502806201530270e500950234400ff20a7350f34051020a10c8c3410d38c8c2f0a0d020a1410d38c4a2f01ca0c0b0b166435cc20ce50095052166435cc20ce5009505101500e0e5009502d0c86b9502b0a718950291a7189502806463950270e500950233500ff00a7090308166435ca32166435ca3110d38c4a2f1a72804a2e01ca0d01ca0c0c120c4a2b1a72804a28004a032700ff142190263001060f142190262e01060d0833b5062c0433b5062a0a719026291a719026281ae610262704a73506232e00ff10d394022f106090622d083394022c0c869c622b0a71918e2901ae0800620704029dae232400ff01ec1312a10c8c311ca10c8c3010d38c8c2f1a83048c2e1ca10c8c2d0c120ce50094e6a1ec4b12538c8c2a0a010c8c2901ec081a83048c27008c033b00ff18419da83212a10c8c311ca10c8c3001a80e0e3204c82d00c80b043204c82a14219da82901a807008c032a00ff184189513318418951321cd395313010d395312f0e3129312d083395312c0c86b9512b01310a1a7189512806201531270ed72931233500ff22f435ca4940219026541841894e69ca98bd06531841894e69ca98bd06521253b5063101060f142190262e01060d0833b5062c0433b5062a14219026291a719026280a98bd062704a73506234c00ff10d38c4a2f050b18419ca93318419ca9321ca100a93001490e0e3100a92d083100a92c0c869ca92b1a7189492800a9070e500949232e00ff12500864311cd418243014929c642e0e5008642d0c869c642b1cd418242a14e69c64291ae50864280064070ed41824233000ff01ca1010d38c4a2f1a7188052e00e50d0833b5ca2c0c120ce52b1a718805281ae508052700e5032700ff12c204c83417072a2728043204c8532276b9420152c204c8521ca89da83001a80e00c80b043204c82a18419da82901a8073100ff166434e53322718805321ca10ce53010d38c8132e0e508054f1a7188052e20e508052b227188052a1a718805281ae50805273200ff10d38c8c2f050d166434e534166434e53322718805321ca10ce5301a7188052e0c120ce52b227188052a1a718805281ae50805272d00ff227190263201060f142190262e0833b5062c227190262a0a719026291a7190262822a73506272600ff1ca100a730050825149402539a7190265425149402539a7190265322a7350632142190263101060f142190262e01060d0833b5062c0433b5062a0a719026291a7190262804a73506234200ff1cd395313010d395312f01510e0e5009512d083395312c0c86b9512b043395312a0a718951291a71895128
                else
                  0xcf1003101a7191912e0c1231112b043231112a0a71919129019108064099112708132191232100ff18418952311cd43232301cd432322f1a7189522e0e5009522d02320c02320b043232322a0a7189522918418952281a832e32270e500952233800ff0172111cd41972301cd419722f1a8645722e0e3232322d02320c02320b043232322a0a010ced4182464572491840997228064099722708c41972233b00ff1cd43232301cd432322f1a7191922e106091922d02320c02320b043232322a0a719192291a832e322708132192232e00ff02511403121cd43232301cd432322f1a832e322e0e3232322d02320c02320b043232322a0a010ced4308132e32490c123232281a832e322708132e32233800ff022b0c030c10d38c4a2c0c120c4a2b0a0b1cd41971301cd419712f1a7191912e106091912d0a71919129019108064099712708c41971232600ff22c20c4a3322c20c4a3218419d2a311cd38c4a301cd38c4a2f1a72804a2e10d38c4a2c0c120c4a2b1a72804a28012a073000ff22c20ce93322c20ce93218869c62311cd39402301cd394022f1a7494022e083394022c0c8610622b1a749402280062073000ff22c204c86b9e9394025322c204c86b9e9394025218869c62311cd39402301cd394022f1e9394022e083394022c0c8610622b1a749402280062073a00ff125008676a0c123232540232130d1318869c62311cd39402301cd394022f1a7494022e083394022c0c8610622b1a749402280062072600ff023213031322c435cf3201cf10081022c20c4a321cd38c4a2f0a0b18419ca9311a7189492e0e3100a92d083100a92c0c869ca92b18419ca92800a9070e500949232600ff22c494023322c49402321cd39402301cd394022f1a8610622e10c494022d083394022c0c8610622b00620708c49402233000ff188304833105041253b5063422c435cf49402190265322c435cf4940219026521cf4940219da861026501253b5062f1a7190262e01060d01060c043231062a0a719026291a719026281a861026274700ff01cf1003101cd38c8c2f050d1cd38c4a2f10d38c4a2c0a0b106090672c050822c20ce53322c20ce53218418805311a7188052e00e50d0c120ce52b184188052800e5032400ff00c80b03091cd38c8c301cd38c8c2f1a83048c2e010c0d0433b50c2a0a010c8c291a83048c27008c032400ff1cd41824301cd418242f01a80e0e5008642d00c80b04029c642a0064070ed41824232200ff010d0c0c120ced2b0432310d2a0a010ced290c120ced280640990d2700ed031f00ff12f41824342071894e3316643d250094e69c645216643d250094e69c6451125008642f0c869c642b1cd418242a1e869c642901ae080064073800ff2071880533166434e532166434e531184188052e1ca10ce52c0c120ce5
        else
          if index < 33 then
            if index < 30 then
              if index < 29 then
                0xa92b01490800a9070e500949232900ff12a41824311cd41824301cd418242f1a8508642e0e5008642d0c8508642b125008642a14869c642914929c642800640704a41824233500ff1cd38c4a301cd38c4a2f1a7188052e00e50d0833b50a2c0c8508052b1a718805281a8508052700e5032900ff1250094869c6409972511cd41972301cd419722f1a72a6322e0e312a322d08312a322c0c120ced428402a6324b02320a0232091a72a63228064099722704a41972234200ff2515086434251508643322a418243212500864311cd41824301cd418242f1a8508642e0e5008642d0c8508642b04029c642a22a418242900640704a41824233f00ff1cd39531301cd395312f1a7189512e0e5009512d083395312c043395312a0a7189512901510806201531270e500951233000ff00c80b030922a10c8c3322a10c8c321483048c311cd38c8c301cd38c8c2f1a83048c2e0a010c8c291a83048c27008c032b00ff184188053422a10ce53322a10ce5321483048c311cd38c8c301cd38c8c2f1a7188052e00e50d0c8508052b10d38c8c2a1a718805281a8508052700e5033d00ff0a71894829050922a418243322a418243214869c64311cd41824301cd418242f1a8508642e0e5008642d0c8508642b04029c642a00640704a41824233500ff1cd38c4a301cd38c4a2f1a72804a2e010a0d0833b50a2c0c120c4a2b1a72804a280640990a27004a032900ff1cd39402301cd394022f01a80e106090622d083394022c00c80b00620704029da8232200ff0831290d2c0c120ced2b010d0a0a010ced290c120ced280640990d2700ed031f00ff022a1312c20c4a311cd38c4a301cd38c4a2f1a72804a2e10c20c4a2d12538c4a2c0c120c4a2b022a091a72804a280646262a27004a033600ff14219ca9321cd38c4a301cd38c4a2f1a7191892e0e3100a92d083100a92c0c869ca92b01890800a907004a032c00ff166091893414219ca93314219ca9321cf5990d394021918950166091892f1a7191892e0e3100a92d083100a92c0c869ca92b01890800a90708132189233d00ff01cf100310142190263314219026321253b506311a7190262e01060d01060c043231062a0a719026291a719026281a861026270e54b106233300ff1cd39402301cd394022f1a8610622e10c494022d083394022c0c8610622b18869c622918929c622800620708c49402233000ff1cd38c8c301cd38c8c2f1a7188052e00e50d0c120ce52b0433b50c2a18418805281a83048c2700e5032900ff251610263322861026321cf9450630251610262f1a7190262e043231062a0a719026291a719026281a8610262704029dae7ca2861026433700ff251621ae34050f1cd43232301cd432322f0c1232322b043232322a0a76a23229023208064622322708132232232600ff01
              else
                0x2c0433b5cf2a0a71b5cf292200ff20e68ce5321ee68ce5311cd18805301cd188052f1a7188052e0c120ce52b0c120ce52800e5032600ff01ee110833b5cf2c0c120dae2b04029dae2a0a010dae290c120dae2801ae031f00ff0106131ee68ce50094961026521ee68ce50094961026511cd19026301cd190262f1a7190262e083129062c01060a142190262914219026280e54a906233d00ff1ee68c4a321ee68c4a311cd19026301cd190262f1a7190262e012a0c0c120c4a2b1421902629004a032900ff1ee68c4a321ee68c4a311cd38c4a301cd38c4a2f1a72804a2e012a0c0c120c4a2b0a768c4a290c120c4a28004a032e00ff1ee69c62321ee69c62311cd39402301cd394022f1a3394022e083394022c08c49402232300ff26929dae3412a10dae3301ee1201ee11081322695080538dae4c0c120dae2b12538dae2a0a010dae290c120dae2801ae033100ff00c80b03091ee69ca9321ee69ca9311cd19ca9301cd19ca92f1a3100a92e083100a92c04369ca92a0e500949232800ff1253b5d03301f01201f01101d00f0833b5d02c0c123125008676b9f04b0433b5d02a1841b5d0290c123125008676b9f0483100ff12c20dae3301ee1201ee1112538dae2c0c120dae2b04029dae2a0a010dae290c120dae2801ae032700ff1cd38c8c2f050d12538dae3412538dae3301ee1201ee110c120dae2b04029dae2a0a010dae290c120dae2801ae032700ff1ee68ce5321ee68ce5311cd18805301cd188052f1a7188052e0c120ce52b0c120ce52800e5032600ff1cd38c8c30050d0c120dae2b04029dae2a0a010dae290c120dae2801ae031700ff0c120ced2b04029c6d2a0a010ced290c120ced2800ed031700ff01ee1418419dae3218419dae3116641dae3016641dae2f081321ae2c01ee0b04029dae2a01ae072700ff1cd3a0cb3318419dae3218419dae3116641dae300833a0cb2c043204cb2a0a76a0cb2901ae072600ff019112031218419ca931050a1cd39402341cd39402331660906230166090622f1a8394022e083394022c0c8394022b0062072600ff016f1003101840990d321840990d31081320ed2c0c120ced2b04029d0d2a0a010ced29010d072100ff16641c643016641c642f1a7418242e0c869c642b04029c642a0a741824290064072100ff1a7190262e0833b5062c04029d062a0a719026290106071700ff184189513318418951321cd39531301cd395312f1a7189512e0e3129312d083395312c01310a06201531270ed42931233000ff22929dae3418419dae3318419dae3201ee1122929dae2f0e54c5ee2d081321ae2c0c120c4a434e54c5ee4b04029dae2a14219dae2901ae0801ae0704029dae234000ff01cf1003101cd38c4a2f050b18419ca93318419ca9321a7189492e0e3100a92d083100a92c0c869c
            else
              if index < 31 then
                0xce500949480e500949232d00ff1ee69ca95086409911531ee69ca950864099115218409911301cd395312f184099112e083395312c0c1231cd19ca0129314b01310a142014e36b98409911490c1231cd19ca012931484900ff00c80b03091ee69ca9331ee69ca93218419ca9301cd19ca92f1a3100a92e083100a92c04369ca92a0e500949232800ff12a10dae31018e100c120dae2b12538dae2a1421918e290c120dae2801ae031f00ff1250087332125008733118e69c733001f30c0c1231f32b04029c732a0a76b9f3290c1231f3280ed731f3232b00ff1253b5cf321253b5cf31018f1001cf0c0c1231cf2b0436b98f2a0a71918f290c1231cf282400ff1a3204c82e00c80b08091ee68c8c341ee68c8c3312538c8c3212538c8c3101cc0f0433b5cc2a0a010c8c29008c032400ff12538dae3212538dae31018e100c120dae2b04029dae2a0a71918e290c120dae2801ae032400ff18418805301cd188052f184188052e1cd188052c0c120ce52b0c120ce52800e5032100ff0c120dae2b04029c642a0a010dae290c120dae2801ae031700ff20e69ca93320e69ca9321ee69ca9311cd19ca93018419ca92f1a3100a92e083100a92c0c1231ee68ce5009494b04369ca92a0c1231ee68ce500949480e500949234100ff20e68ce53320e68ce5321ec20ce5311cd1880530184188052f1a7188052e1ee68ce52c0c120ce52b0c120ce52800e5033000ff01ee1118419dae2f01ee0c0c120dae2b04029dae2a0a010dae290c120dae2801ae032200ff20e69c713201f11020e69c712f01f10e125008712c0c123125008676b9f14b125008712a0a76b9f1290c123125008676b9f1480ed741f1233800ff023314031422f734e333050401f01101d00f01f00e0833b5d02c0c12312a100a71b5d04b0433b5d02a1421b5d0290c12312a100a71b5d0482c00ff020f1201cf10020f0e0833b5cf2c0c12312a100a71b5cf4b0433b5cf2a1421b5cf290c12312a100a71b5cf482c00ff26830483129253b5cf541253b5cf33020f1201cf10020f0e0833b5cf2c0c89a542014e36ba0f4b0433b5cf2a1421b5cf2908132269508053b5cf433b00ff00c80b030920e69ca9321ee69ca9311cd19ca9301cd19ca92f1a3100a92e083100a92c04369ca92a0e500949232800ff22339402341253b4623320e69c62321cd3940230223394022f1a3394022e083394022c0c1231253b5d07c4624b0c1231253b5d07c4624808c49402233c00ff1253b5cf33020f1201cf10020f0e0833b5cf2c0c123125008676ba0f4b0433b5cf2a1841b5cf290c123125008676ba0f483100ff1253b5d0341253b5d03301d00f01f00e0833b5d02c0c88bdd02b0433b5d02a0a71b5d0292233b5d0282900ff00c80b03091253b5cf341253b5cf33020f1201cf10020f0e0833b5cf
              else
                if index < 32 then
                  0x929c62321253b462311c869c62301c869c622f10d394022e083394022c0c869c622b1a3394022808c49402233700ff012c111c83048c301c83048c2f10d38c8c2e0c868c8c2b0433952c2a0a010c8c291a33952c28008c032900ff12500864311c869c64301c869c642f10d19ca92e0c869c642b04029c642a1a3100a9280ed41824232800ffff1841b506331253b506321253b506311c861026301c8610262f043231062a0a719026291a719026281a861026232d00ff012c12012c111c83048c301c83048c2f10d38c8c2e0c868c8c2b0433952c2a0a010c8c291a33952c28008c032c00ff12538c8c3212538c8c3101cc1001cc0f10d38c8c2e0c868c8c2b0436a1cc2a0a010c8c29008c032700ff01cf1003101c8304832f05041841b506341841b506331253b506321253b5063101060e0833b5062c0433b5062a0a719026291a719026282b00ff10d19ca92e050a0a010da8290509125008643212500864311c869c64301c869c642f0c869c642b04029c642a0ed41824232300ff1c868ce5301c868ce52f10d188052e0c120ce52b1a7188052800e5031c00ff00c80b043204c82a0a010da82901a8031000ff0c120ced2b04029c6d2a0a7190262900ed031200ff0106142295080538dae61026532295080538dae610265212a100a71b5cf61026511ee61026301cd190262f1a7190262e1cd190262c01060a142190262914219026281ae61026234700ff0106142295080538dae61026532295080538dae610265212a100a71b5cf61026511ee61026301cd190262f1a7190262e1cd190262c043204c82a14219026291ae61026234400ff0c120c4a2b050b2295080538dae61026532295080538dae610265212a100a71b5cf61026511ee61026301cd190262f1a7190262e1cd190262c14219026291ae61026233c00ff1ee69ca93018419ca92f1a3100a92e083100a92c0c1231ee68ce5009494b04369ca92a0c1231ee68ce500949480e500949233200ff1250087032125008703118e69c702f01f00e01f00c0c1231f02b04029c702a0a76b9f0290c1231f0280ed731f0232e00ff0131120312125008676b9ec204cb510a0c12538c4a310c120c4a2b0a0b20f610263420f61026331ee61026301cd190262f1a7190262e1cd190262c0a719026291ae61026232800ff1253b5cf321253b5cf31018f0e01cf0c0c1231cf2b0436b98f2a0a71918f290c1231cf282400ff1ec20ce530184188052f184188052e1cd188052c0c120ce52b0c120ce52800e5032100ff0c120dae2b0433b5cc2a0a010c8c290c120dae28008c031700ff0233140314229280433305041253b5cf31018f1001cf0c0c1231cf2b0436b98f2a1421918f290c1231cf281f00ff1ee69ca93218419ca930083100a92c0c1231ee68ce5009494b04369ca92a0c1231ee68
                else
                  0x30166090622f166090622e083394022c0c8610622b1a339402283200ff016e0f030f166091882e050912538c8c3212538c8c310c868c8c2b0433b50c2a0a010c8c29008c031c00ff1841880530166434e52f166434e52e10d188052c0c120ce52b184188052800e5032100ff166434642f166434642e00c80b04029c642a0a010da82901a8031a00ff01060c043231062a0a719026291a719026281a861026231700ff12a100a71b50c204cb541ee620cb331ee620cb321cc204cb2f043204cb2a0a76a0cb2900cb0808c720cb232b00ff1ee434e5331ee434e532166434e531166434e5301cc20ce52f0c120ce52b184188052800e5032600ff1660918e311660918e300c12310e2b0432310e2a0a71b50e29018e080813218e232100ff1c8610262f043231062a0a719026291a719026281a861026231900ff20c720c120ce5009495220c720c120ce5009495118419ca9301c869ca92f18419ca92e083100a92c0c869ca92b04369ca92a1a3100a9280e500949233c00ff021112031220c204cb31050c20c721a3310c8730832b0a041253b50e341253b50e33018e100833b50e2c0433b50e2a0a71b50e291a71918e282100ff20c20ce53220c20ce53118418805301cc20ce52f184188052e1c868ce52c0c120ce52b1a7188052800e5032b00ff01cc0f10d38c8c2e0c868c8c2b0436a1cc2a0a010c8c2901cc08008c031d00ff1c869c642f0c869c642b04029c642a0a71b50e290ed41824231900ff22a10c8c3422a10c8c331420152c311c83048c301c83048c2f10d38c8c2e0c868c8c2b012c0a0a010c8c291a33952c28008c033300ff1892804a321c868c4a301c868c4a2f10d38c4a2e012a0c0c120c4a2b0a768c4a291a72804a28004a032900ff0149111c869c64301c869c642f10d19ca92e0c869c642b125008642a1a3100a9280ed41824232600ff1c869c62301c869c622f10d394022e083394022c0c869c622b1a3394022808c49402232300ff2295086b332295086b321250086b311c869c6b301c869c6b2f1060906b2e0836a0cb2c1250086b2a0a76a0cb2900cb083000ff16643464342295086433229508643212500864311cf59824301c869c642f1ee418242b125008642a142014e36a1cf59824491cf59824280ed41824233c00ff16643464342325982433229508643212500864311c869c64301c869c642f10d38c402a632598244e0c869c642b125008642a23259824291a3394025263259824480ed41824234600ff02321303132295080538c81321cf5201cf100d1022928043321c8304832f0a041253b5063101060e0833b5062c0433b5062a14219026291a719026281c00ff1c869ca9301c869ca92f10d19ca92e083100a92c0c869ca92b04369ca92a1a3100a9280e500949232800ff24c494023424c494023318
          else
            if index < 35 then
              if index < 34 then
                0x0e1cd7a0cb32050c01e80d00c80b06091840990f311840990f3001af0e0833a5af2c0402a5af2a01af090640990f270402a5af232400ff1e939402341cd49402331cd494023218409914939a9394025118409914939a939402501a9394022e083394022c1ed74a8830483394024928f494022808132292735e939402434600ff01d213031300c80b030918419d2f3118419d2f3001af0e0833952f2c0433952f2a01af0904029d2f231f00ff1cd49402331cd4940232184099147b9a93940251184099147b9a939402501a9394022e083394022c0c8a1c622b28749402280062073500ff1cd4940219e9061026531cd4940219e906102652190a3da939402190265128719026301ed4940219e90610264e2147b9a939402190264c0433952d73e90610264a29061026274600ff0106141cd7d106331cd7d10632190a3da9394021902651184188053a5ae7d106501ed49ca010c8c851064e2147b9a939402190264c0433952d73e90610264a0a71902629290610262812d7d1062708c85106235300ff019011031100c80b030901cf1301cf1201af0e0833a5af2c0402a5af2a01af090402a5af231b00ff01a90e030a00c80b0e3204c829080901cd1301cd1218419d2d3118419d2d300833952d2c0433952d2a012d0704029d2d232200ff01a90f030a00c80b0e3204c829080918419d2d3118419d2d300833952d2c0433952d2a012d0704029d2d231c00ff00c80b03091a929c642f1a929c642e125008642d04029c642a0e500864290064071c00ff083100a92c0c120ce92b0c120ce92800a90700e9031500ff083100a72c0c120ce52b0c120ce52800e5031200ff20c204cb34229280433b50c204cb53229280433b50c204cb5212a100a71b50c204cb51043204cb2a0a76a0cb2900cb0808c820cb233500ff20c204cb34229280433b50c204cb53229280433b50c204cb5212a100a71b50c204cb51166091902f0836a0cb2c043204cb2a0a76a0cb2900cb0808132190233f00ff016e0f030f166091882e05092295080538da83048c532295080538da83048c5212a10c8c310c868c8c2b12538c8c2a0a010c8c29008c032b00ff18419ca9301660918868ce5009494f1660918868ce5009494e083100a92c0c869ca92b04369ca92a1a3100a9280e500949233200ff1253b510321253b51031166091902f166091902e0c1231102b043231102a0a71b5102901900808132190232b00ff20c204cb331250086d41824641cb521250086d41824641cb5101cb1020c204cb2e0836a0cb2c043204cb2a0a76a0cb2900cb081a8641cb233800ff20c20d493420c20d493318419ca9301660918869c6a100a94f1660918869c6a100a94e083100a92c0c869ca92b1a3100a9280149033500ff20c434623420c43462331253b462321253b4623118869c62
              else
                0xff1ed7490633010612190939a9394021902651184188053a5af74906501cd49ca010c8c849064f250610262e127190262d21273da939402190264c0433952d7ba50610264a0a71902629250610262812d749062708c84906235800ff24e6be683048339402541ed49402331cd4940232184099137b9a9394025126f6ba483048339402501a9394022f1a9394022e1ee9227061067494024d083394022c0c8939f383083394024b1af74913830833940249270610622800620708c84d1273da939402436700ff01901103111840991273525008675024e6a4a7280f0824830483100a74b5cf5401cf1201af0e01cf0d0833a5af2c0c8939af2b0402a5af2a01af090402a5af232a00ff025014031124e7b52728043204c85424e7b52728043204c85000c80b1709250610673424e6a4a7300c123212735250086748140801cf12190939af3101af0e01cf0d0833a5af2c0402a5af2a01af090402a5af232000ff019011031100c80b030901ee1301ae0f01ee0d0833a5ae2c0402a5ae2a01ae090402a5ae231b00ff01cd1218419d2d3118419d2d300833952d2c0433952d2a01ae09012d0704029d2d232200ff0106141cd49c6a331cd49c6a321841a84029d2d73d06511841a84029d2d73d06501a92804a2e081321ee6a4e50086a4c0a719026290c120c4a28004a033d00ff01cf1301cf121841a966311841a9663001af0e083129662c142190262b01af090402a5af232500ff1cd49c6a331cd49c6a321840990f735272804a511840990f735272804a501a92804a2e081321ee6a4e50086a4c0c120c4a2b0e50086a290c120c4a28004a033f00ff1cd7a0c120ce92804a531cd7a0c120ce92804a5218419d2a3118419d2a301a92804a2e0833952a2c0c120c4a2b0c120c4a28004a033500ff142190263401cf1301cf121840996a10ce54b5cf511840996a10ce54b5cf5001af0e083129662c142190262b01660a01af090a012966270402a5af233c00ff14219ca96b9e83048c541cd7a0c120ce92804a531cd7a0c120ce92804a521840990f735272804a511a92804a2e0c120c4a2b0a010c8c290c120c4a280a010c8c27004a034400ff0190110311184188053a5ae7a0cb500a0c18419ca9300c120ce92b0a0a1840990f73527280435000e3090d041cd49402331cd49402321a9394022e083394022c1ed49402280062071c00ff1ed49402341cd49402331cd494023218409914939a9394025118409914939a939402501a9394022f1a9394022e1d2a3d0609067494024d083394022c1ae951e83048339402491ed4940228006207081321f4939a939402435800ff019011031118419d2d30050e184099747b5272804350127280432d0f041cd49402331cd4940232083394022c28d494022b1ed49402280062071c00ff01d213031301cd1203
            else
              if index < 36 then
                0x00ff01e813030918419d2e3118419d2e3001ae0f0833952e2c0c87b52e2b0433952e2a01ae0904029d2e232400ff1ed49402341ed49402331c93940232184099129bda93940251184099129bda939402501a9394022f083394022c1cd7ce4830483394024924e4940228081322537b5c939402434600ff01f314031400c80b030918419d2e3118419d2e3001ae0f0833952e2c0433952e2a01ae0904029d2e231f00ff00c80b030901cd1218419d2d3118419d2d300833952d2c0433952d2a01cd0904029d2d231f00ff1840990f6a4a010cf2511840990f6a4a010cf25001d20f1ed494f22e01d20d081321ee6a4a010cf24c0c120cf22b0402a4f22a0c120cf2280a96bdd2273d00ff1840997231184099723001d20f1af419722e01d20d083100a74b5cf419724c0c87b5d22b0402a4e3204c87b5d24a1af41972291ee6a4e500864099724806409972270e54b5d2234700ff24e7a0cb3320c204cb321840990b3124e7a0cb30010b0f250610620152d7a0cb4e125008646424e7a0cb4d21273d0b2c043204cb2a0e3204cb2900cb0812d7a0cb270e96bd0b234700ff250610263320c20c4029d2d73d0652190939a939402190265124e6bd063001060f250610262e127190262d21273d062c0433952d7ba50610264a0a719026290a96bd06270e96bd06234900ff24e7b5272804a190265424e7b5272804a190265301cf121841a966311841a9663001af0e01cf0d083129662c142190262b01af090402a5af233900ffff24e6a9663424e6a9663301cf121840996a10ce54b5cf511840996a10ce54b5cf5001cf0d083129662c142190262b0a012966270e96a966233800ff019011031118419d2d30050e184188053a5ae7a0cb500a0c18419ca9300c120ce92b0a0a1840990f735272804350127280432d00e309120424e6bd0609067494025424e6bd060906749402531cd49402321a9394022f1a9394022e083394022c1ed49402280062073000ff0190110311184188053a5ae7a0cb500a0c1840990f7352500867500c87b5272b0f0801ae0f01ee0d0833a5ae2c0402a5ae2a01ae0901ee080402a5ae231b00ff1ed49402331840991273da939402511840991273da939402501a9394022f1a9394022e1d2394022d083394022c0c891c622b24749402280062073a00ff1ed494023319091c623124749402301a9394022f1a9394022e1d2394022d083394022c0c12321273da9394024b0c12321273da939402480062073a00ff1ed4940219e546102653194939a9394021902651194939a93940219026501a9280433ca90610264f247190262e127190262d214939a939402190264c0433952d74a90610264a25461026274b00ff01901103111ed494f23301d20f1ed494f22e01d20d0c120cf22b0402a4f22a0c120cf2280a96bdd2272400
              else
                if index < 37 then
                  0xd251184188054b5eb321d250081321d22c1ed49ca010c81321d24b0402a4e3204cb7b5d24a01d2080a96bdd227081321d2233a00ff1840990e311840990e300833a5ae2c01ee0b0402a5ae2a01ae090640990e270402a5ae232400ff24e4196f3410e6a4e5008640996f521840996f311840996f3001af0e1d24196f2d0833a5af2c0c8939af2b0402a5af2a01af0924e6a4e5008640996f480640996f270402a5af234700ff24b7b5c83048339402541ed49402331cd49402321840990e92ded49402511840990e92ded49402501a9394022f1a9394022e1eb9390609067494024d083394022c1ed494022b1af5c9c83048339402491cd4940228006207081321d25bda939402436200ff24e4196f341840996f311840996f3024e4196f2d0833a5af2c0c8749af2b0402a5af2a1d26a4e5008640996f480640996f270402a5af233700ff024e14024e1326f59824188053a5ae52184188054b5d29bd6651184188054b5d29bd665001660f127190262d0833a5ae2c1f3939a939402190264b0402a5ae2a01ae090a96bd66270e96bd66234d00ff01ed13030e01eb1301eb0d060c1eb30483100a74b5c85301c80d00c80b10091840990e311840990e3001ae0f0833a5ae2c0402a5ae2a01ae090640990e270402a5ae232400ff0813224e7b5272804a4c0a0b24873da93940219026541ed7490633184188053a5af7490651184188053a5af749065001060e0a719026290a96b906270e96b906233500ff024e1401ee13184188053a5af7496651184188053a5af74966500833a5ae2c024e0b0402a5ae2a01ae0912d74966270402a5ae233400ff00c80b030901ee131840990e311840990e300833a5ae2c0402a5ae2a01ae090640990e270402a5ae232400ff1ed49402341ed49402331cd4940232184099129bda93940251184099129bda939402501a9394022f1a9394022e1f39390609067494024d083394022c1af9c9c83048339402491cd4940228006207081321d29bda939402435800ff019011031118419d2d30050e18409972735272804350127280432d0f041ed49402341ed4940233083394022c24d494022b1cd49402280062071c00ff01f314031401ed13030e1ed720cb33050c01c80d00c80b06091840990e311840990e3001ae0f0833a5ae2c0402a5ae2a01ae090640990e270402a5ae232400ff01a90e0c120ce92b080a01cd1218419d2d3118419d2d300833952d2c0433952d2a01cd08012d0704029d2d232200ff24e6a4e5008640990f54010f121840990f311840990f300833a5af2c0c8939af2b0402a5af2a01af090e97490f232e00ff24e49402341ed49402331c939402321840990f9c9c939402511840990f9c9c939402501a9394022f083394022c1ae94de83048339402491ed4940228081321f3939a9394024346
                else
                  0x9062014e96b9124f01120e1cf599122d083100a74b5cf599124c1ee6a4e500864099124b04029c640996f6b9124a1af599122906409912270e96b912234900ff1eb3048c2e050d184188053a5ae7acc851184188053a5ae7acc85001c80f01c80d00c80b043204c82a0e3204c82912d7acc8270e54b5c8233100ff01660f01ee0d0833a5ae2c01ee0b0402a5ae2a01ae090a96bd66270e96bd66232000ff1840990e6a4a010cf2511840990e6a4a010cf2501cd494f22f01f20e01f20d081321cf6a4a010cf24c0c120cf22b0402a4f22a0c120cf2280a96b9f2273d00ff184099723118409972301ae419722f01f20e01f20d083100a74b5ee419724c0c8735f22b0402a4e3204c8735f24a1ae41972291cf6a4e500864099724806409972270e54b5f2234700ff24f720cb3320c204cb321840990b3124f720cb30250610620152d720cb4f010b0e125008646424f720cb4d2127b90b2c043204cb2a0e3204cb2900cb0812d720cb270e96b90b234700ff250610263320c20c4029d2d7b9065219093da939402190265124f6b90630250610262f01060e127190262d2127b9062c0433952d73e50610264a0a719026290a96b906270e96b906234900ff24f735272804a190265424f735272804a190265301ee121841a966311841a9663001ae0f01ee0d083129662c142190262b01ae090402a5ae233900ffff24f6a9663424f6a9663301ee121840996a10ce54b5ee511840996a10ce54b5ee5001ee0d083129662c142190262b0a012966270e96a966233800ff019011031118419d2d30050e184188053a5af720cb500a0c18419ca9300c120ce92b0a0a1840990e7b5272804350127280432d00e309120424f6b90609067494025424f6b9060906749402531ed49402321a9394022f1a9394022e083394022c1cd49402280062073000ff0190110311184188053a5af720cb500a0c1840990e7b52500867500c8735272b0f0801af0e01cf0d0833a5af2c0402a5af2a01af0901cf080402a5af231b00ff18419d2d3118419d2d300833952d2c0433952d2a01ae0901cd08012d0704029d2d232200ff26f6a4e5008640990e54010e131840990e311840990e300833a5ae2c0c89bdae2b0402a5ae2a01ae090e97cd0e232e00ff26f49402341e939402331cd49402321840990e94de939402511840990e94de939402501a9394022e083394022c1af9c9c83048339402491cd4940228081321d29bda939402434600ff01c812030918419d2f3118419d2f3001af0e0833952f2c0c87352f2b0433952f2a01af0904029d2f232400ff1840991231184099123001120e081321d22c1ee6a4e500864099124b04029c640996f6b9124a1af599122906409912270e96b912233500ff024e14030f24e6bd6609062014e95401a90e0d0a184188054b5eb321
    else
      if index < 57 then
        if index < 47 then
          if index < 42 then
            if index < 40 then
              if index < 39 then
                0x4e96bdd34c0c120cf32b0402a4f32a0c120cf3280a96bdd3273d00ff020c12030d26e6a4a010c81321905410609190331ae9a1902f1ed49ca010c81321904e127191902d0c89b9a939402191904b0433952d74d06091904a0a719190290190080620152d74d06091904708132190234e00ff1cd494023320c204cb9b9a9394025220c204cb9b9a939402511840997373da939402501a9394022f1a9394022e1ee9acc861067494024d083394022c0c8610622b1af74d664308339402491840997373da9394024800620708c4197373da939402436200ff00c80b03090c8610672b050820c41824188053a5ae5220c41824188053a5ae5118830483100a74b5ee5001ae0f01ee0d0833a5ae2c0402a5ae2a01ae090402a5ae233600ff268610263401061321174d063220c44dcd4940219026511889b9a93940219026501a9280432321174d064f268610262e127190262d01060c043231062a0a719026291908b9a939402190264812d74d06275100ff20c41824188053a5ae5220c41824188053a5ae51022e1001ae0f12728043204c86422e4d0833a5ae2c0c86422e2b0402a5ae2a01ae090646422e270402a5ae234000ff020c12030d1cd49ca010c8132190541cd49ca010c8132190531eb321902e1ed49ca010c81321904b0433952d73d66091904a0a719190290190080620152d73d66091904708132190234400ff021112031220c41824188053a5ae510a0f20c204cb31050c20c20ce93101a90e0c120ce92b0d0a01cd1401cd1318419d2d300833952d2c0433952d2a18419d2d28012d0704029d2d232200ff021112031220c41824188053a5af510a1020c204cb31050c20c20ce93101a90f0c120ce92b0d0a18419d2d300833952d2c0433952d2a18419d2d28012d0704029d2d231c00ff0c120c4a2b050b00c80b043204c82a08091a938c8c2f1a938c8c2e12538c8c2d0a010c8c290a010c8c27008c031c00ff14219ca96bdc83048c5314219ca96bdc83048c521065bdcd49ca010c8c501c83048c2f1eb3048c2e1c83048c2d1ed7220c2b04029c640996f7220c4a0a010c8c29020c080a010c8c27008c034c00ff190439eb30483394025110609062301a9394022f1a9394022e1cf5991061067494024d083394022c1ed494022b1ae7acc88308339402491cd494022800620708c820cb7b9a939402434900ff248735eb304833940253192439eb304833940251192439eb3048339402501a9394022f1a9394022e1cf5991261067494024d083394022c1ed494022b1ae7acc89308339402491cd494022800620708c920cb7b9a939402435800ff1840991231184099123001120e081321d22c1ee6a4e500864099124b04029c640996f6b9124a1af599122906409912270e96b912233500ff0248140309184099123118409912301660
              else
                0x990a27004a033300ff20c204c8310188101a9394022f1a9394022e127191882d083394022c00c80b0e3204c82900620708c82cc8232c00ff20c20cf23118409912301a93940219190599124f1a93940219190599124e12728043204cb831124d01120c0c120cf22b0402a4f22a0c120cf22806409912273f00ff20b32192311a93940219190599124f1a93940219190599124e127191922d01120c0c1231122b043231122a0e32311229064099122708132192233a00ff20c41824188053a5af510a10020b111a939402190264320b4f0d0c20c20ce93101a90f0c120ce92b0d0a24864166090620152d5424864166090620152d5310c82cc120c4029d2d5218419d2d300833952d2c0433952d2a18419d2d28012d0704029d2d233a00ff106090672c050820c204c8310188101a939402190265c1884f1a939402190265c1884e127191882d00c80b043204c82a0e3204c82908c82cc8233300ff020c110166101a938c8c2f1a938c8c2e127190262d020c0b0a719026290646416627008c032500ff1eb32184188053a5ae5420c41824188053a5ae5220c41824188053a5ae5118419d2e3001ae0f0833952e2c0433952e2a01ae0918419d2e2804029d2e233d00ff01cd1320c41824188053a5cd5220c41824188053a5cd5118419d2d300833952d2c0433952d2a01cd0918419d2d2804029d2d233300ff0230141ed49ca010c8132190531cb321902f166091902e127191902d02300c0c1232302b043232302a0a719190290190080620152d7b966091904708132190234000ff0230141ed49ca010c8132190531cb321902f166091902e127191902d02110c0c1232112b043232112a0a719190290190080620152d7b966091904708132190234000ff020c12030d1ed49ca010c8132190531cb321902f166091902e127191902d1cd49ca010c81321904b0433952d7b966091904a0a719190290190080620152d7b966091904708132190234400ff20c4196e3220c4196e3118419d2d300833952d2c01cd0b0433952d2a01ae0918419d2d28012d0704029d2d232c00ff04029c64620cb9b9a94a0a0a20c419733220c419733118409973301a9394021918832dd34f01730e01d30d08132dd32c01d30b1840997328064099732708c41973233600ff0211120312026d1418419d2d300833952d2c01cd0b0433952d2a18419d2d28012d0704029d2d232200ff01cb0d030c20c4196e3220c4196e311840996e3001ae0f0833a5ae2c0402a5ae2a01ae091840996e280640996e2708c4196e232e00ff20c204c89b9a9394025220c204c89b9a9394025118899c62301a9394022f1a9394022e1d3394022d083394022c0c8610622b26749402280062073a00ff20c20cf33220c20cf33118830483100a74b5d35001d30f1ed494f32e01d30d1060906201
            else
              if index < 41 then
                0x022c0c8610622b1ae8c188304833940249006207081321908b9a939402434e00ff230610263220861026310106101ae8c1062f230610262e127190262d01060c043231062a0a719026291908b9a9394021902648064641062704029d2d7460861026434200ff24d4940234230610623324d494023110609062301a9394022f1a9394022e2518310609067494024d083394022c0c8610622b006207081321908c9a939402433f00ff0251140251101a93940219026432114f1a93940219026432114e12728043204c8642514d0c1232112b043232112a0e32321129064622112708132211233d00ff0251140232101a93940219026432114f1a93940219026432114e12728043204c8642324d02110c0c1232112b043232112a0e32321129021108064622112708132211234300ff0230130311230620c120c4029d2d5318419d2d300f0e1a93940219026432114f1a93940219026432114e02110c0c1232112b043232112a0e32321129021108064622112708132211233300ff01ae0f030f127191902d01100c0c1231102b043231102a0e32311029019008064099102708132190232400ff1a9394025460c204cb4f0a0c01a90f0c120ce92b080a25183106090620152d5425183106090620152d5322a83106090620152d521420152d311420152d300833952d2c0433952d2a18419d2d28012d0704029d2d233f00ff0151101a928043204c8641514f1a928043204c8641514e125009512d02110c0c8641512b02110a0e50095129184189512812500951270e500951233b00ff1a92804a2f1a92804a2e1272804a2d020a0c0c120c4a2b0e32320a290190081250095027004a032700ff20a10cf2310152101a928043204c8641524f1a928043204c8641524e125009522d20a10cf22c0c120cf22b20c20cf22a0c120cf22812500952273a00ff0212110152101a928043204c8641524f1a928043204c8641524e125009522d0c8641522b0e50095229184189522812500952270e500952233800ff24a10c8c34050d024a14020a0c060b20c4182419d2500952510152101a928043204c8641524f1a928043204c8641524e125009522d0c8641522b0e50095229184189522812500952270e500952233f00ff14201527300508020a111a92804a2f1a92804a2e1272804a2d020a0c0c120c4a2b0e32320a290c120c4a28004a032700ff1a9394022f1a9394022e127191902d083394022c0c8610622b0a7191902901900800620708132190232900ff020b0c030c24a419703424a419703314219190321a93940252184099704f1a93940252184099704e127191902d106091902a0a71919029019008064099702704a41970233f00ff20c20c4a311840990a301a92804a2f1a92804a2e1272804a2d010a0c0c120c4a2b0e32310a290c120c4a280640
              else
                0xc4029d2d5110c19d2d2b0433952d2a1833952d2804029d2d232800ff01ae0f030f1271b10b2d043204cb2a0e3204cb2900cb081840990b231700ff1a938d882f1a938d882e127190262d043610262a0a719026290188031c00ff0230131a9394021b081322304f1a9394021b081322304e1271b1102d0c1231102b043231102a0a71b1102902300818409910233300ff230430623320861062321cd494023110609062301a9394022f1a9394022e1d1820c123067494024d0c8610622b1ae8c1060918339402491833940228184099108b9a939402434600ff0251140211120251101a9394021b081322114f1a9394021b081322114e1272804361026442514d043622112a0e3622112902110808132211233900ff0230131a9394021b081322114f1a9394021b081322114e1271b1102d0c1231102b043231102a0a71b1102902110818409910233300ff2083048c188053a5ae5101ae0f0d0f0208111a938d882e08090230140230131271b1102d0c1231102b043231102a0a71b1102918409910231f00ff2083048c188053a5ae5201ae0f0d0f0208121a938d882e08091271b1102d0c1231102b043231102a0a71b1102918409910231900ff1a938d882f1a938d882e12538d882d00c80b043204c82a0e3204c8290188031f00ff1a929c6c2f1a929c6c2e127190262d043610262a0a71902629008c031c00ff230610263301061214219026310106101a9394025460c190264f1a9394025460c190264e127190262d043610262a0a7190262920c190262804a8c106233d00ff01ae0f030f1a9280432e05042306102634230610263301061220c1902631010610127190262d043610262a0a7190262920c19026282900ff0110121a938d902f1a938d902e12538d902d0c120d902b0a010d90290c120d90280190032400ff20c19026311a938d902f1a938d902e127190262d0c120d902b043610262a0a719026290190032600ff02301314219190311a938d902f1a938d902e12538d902d0c120d902b02300a0a010d90290c120d90280190032c00ff01ae0f030f1a9280432e05040251140211120251101271b2112d0c1232112b043232112a0a71b211290c123211282200ff0230131a938d902f1a938d902e12538d902d0c120d902b043232112a0a010d90290c120d90280190032900ff20c20c4a31050b0230140230131a938d902f1a938d902e12538d902d0c120d902b0a010d90290c120d90280190032700ff20c20c4a32050b1a938d902f1a938d902e12538d902d0c120d902b0a010d90290c120d90280190032100ff00c80b03091a929c6c2f1a929c6c2e1250086c2d04029c6c2a0e50086c29008c031c00ff1660906234166090623323061062321cd494023110609062301a9394022f1a9394022e1d18310609067494024d083394
          else
            if index < 44 then
              if index < 43 then
                0x4c4b1a938c8c2a0c120c4029d2d5464c480a010c8c273700ff184189513318418951321cd494f1301cd494f12f1aa10cf12e01510d0c120cf12b0402a4f12a0c120cf12812500951273000ff22a10c8c32024c111cd5464c3022a10c8c2f1aa10c8c2e12538c8c2d0c120c4029d2d5464c4b1a938c8c2a0a010c8c290c120c4029d2d5464c480a010c8c27008c034200ff184189513318418951320291100833a5ae2c0c120c4029d2d5520e4b01ae0a01ae090c120c4029d2d5520e480a0129ae270402a5ae233600ff1948a9a93940219026531948a9a939402190265214219026311cf8a9a9394021902650234610262f214610262e142190262d2917b9a939402190264c234610262a0a71902629125009517ba1461026470e92804a6ba1461026435a00ff01cf10031022a10c8c2f050d022a0f0833a5aa2c080b1841895133184189513201f10e01510d0c120ce92804a6b9f14b0e500951290c120ce92804a6b9f14812500951270e500951233300ff22a10c8c3422a10c8c32024c111cd5464c301cd5464c2f1aa10c8c2e12538c8c2d0c120c4029d2d5464c4b1a938c8c2a0a010c8c290c120c4029d2d5464c480a010c8c27008c034700ff019213031301cf1003101cd508672f050801aa0e1272804a2d0833a5aa2c0c120c4a2b01aa090c120c4a28004a031d00ff00c80b030914d49c64311cd50864301cd508642f1a929c642e125008642d04029c642a0e500864290064072600ff01cd1001cd0f1a9394022e083394022c00620704029d2d231800ff00c80b03090833952d2c0433952d2a0e50094d29012d0704029d2d231700ff1420152d331420152d3220b4182460c4029d2d5101cd1020b4182460c4029d2d4e10c19d2d2b0433952d2a0e50086c204c85c1cd491833952d2804029d2d233f00ff20b43062311cd49402301a9394022f1a9394022e1d05a0c123067494024d106090622b1ae82d0609183394024918339402281840990b839a939402433c00ff01cd1320b4182460c4029d2d5220b4182460c4029d2d511683048c188053a5cd5010c19d2d2b0433952d2a01cd091833952d2804029d2d233800ff20b4182460c402a5ae5220b4182460c402a5ae511683048c188053a5ae5001ae0f01ee0d10609183100a74b5ee4b0402a5ae2a01ae091833a5ae280402a5ae234000ff1cd494023320b430623220b43062311cd49402301a9394022f1d05a0c123067494024d1ae82d0609183394024918339402281840990b839a939402433c00ff1683048c188053a5ae500a0f16860ce93001a90e080a01cd1401cd1320b4182460c4029d2d5220b4182460c4029d2d5110c19d2d2b0433952d2a1833952d2804029d2d232e00ff1683048c188053a5af500a1016860ce93001a90f080a20b4182460c4029d2d5220b4182460
              else
                0x49c6c204cb4f1aa100a938d840990b4e1421b10b2d043204cb2a0e3204cb2900cb081840990b233a00ff14219026311cd5080549c6c204c8501cd5080549c6c204c84f1aa10d882e142190262d043610262a0a719026290188033000ff01cf10031024860c4a3424860c4a3310c20c4a3201aa0e1272804a2d0c120c4a2b01aa090c120c4a28004a032700ff14219188311cd5080549c6c204c8501cd5080549c6c204c84f1aa10d882e12538d882d00c80b043204c82a0e3204c8290188033300ff14219026311cd5086c301cd5086c2f1a929c6c2e142190262d043610262a0a71902629008c032600ff14219192311cd5080549c6409912501cd5080549c64099124f1aa10d922e12538d922d0c120d922b1a938d922a0a010d92290c120d92280192033a00ff01cf10031024c20c4a3424c20c4a331833a5aa3201aa0e1272804a2d0c120c4a2b01aa090c120c4a28004a032700ff00c80b030914d49c6c311cd5086c301cd5086c2f1a929c6c2e1250086c2d04029c6c2a0e50086c29008c032600ff14219192311cd5080549c6409912501cd5080549c64099124f1aa100a938c81321924e142191922d01120c0c1231122b043231122a0e32311229019208064099122708132192234700ff01881224c204c8311cd494025464c204c8501cd494025464c204c84f1aa8c9882e15192cc82d2515352728043204c84c00c80b043204c82a0e3204c8290620152d5464c204c84708c92cc8234c00ff016612024c111cd5464c301cd5464c2f1aa8c9662e142190262d024c0b232610262a0a719026290646496627008c032f00ff106090672c050824c204c83301881214219188311cd49ca010c8c92cc8501cd49ca010c8c92cc84f1aa100a938c8c92cc84e142191882d00c80b043204c82a0e3204c82908c92cc8234200ff024c1301661214219026311cd5080549c6464966501cd5080549c64649664f1aa10c8c2e142190262d024c0b1a938c8c2a0a719026290646496627008c033e00ff14219192311cd49ca010c8132192501cd49ca010c81321924f1aa100a938c81321924e142191922d08312a322c0c861062014e96aa324b02320a0a719192290192080a012a322708132192234c00ff024c14024c1322719026321cd5464c301cd5464c2f1aa10c8c2e142190262d0c120c4029d2d5464c4b227190262a23261026273300ff18830483100a74b5cf5201cf100d101cd508672f050824c20c4a3424c20c4a3301aa0e1272804a2d0833a5aa2c0c120c4a2b01aa090c120c4a28004a032700ff142191883100c80b08091cd5080549c640990c501cd5080549c640990c4f1aa10c8c2e12538c8c2d1a938c8c2a0a010c8c290a010c8c27008c033000ff22a10c8c321cd5464c301cd5464c2f1aa10c8c2e12538c8c2d0c120c4029d2d546
            else
              if index < 45 then
                0x409910521ee6a4e500864099105101d00f1aa49ca010d84099104e0c1230672804a4b5d04b0c1230672804a4b5d04818409910233f00ff2083048c331ee6a4e5008640990c521ee6a4e5008640990c51010c101cd524e5008640990c4f2083048c2e0c8839aa49ca010c8c4b0a010c8c29008c033d00ff18409910341ee6a4e50086409910521ee6a4e500864099105101d00f1aa49ca010c8c599104e166090672804a4b5d04c184099102b0cb610672804a4b5d04808c59910234400ff02081303091917b9a93940219026541f1610263218419ca01292d741065101061022c20c4029d2d741064f1f1610262e22f741062c14219026290e5009496b9f161026433f00ff193839a939402190265418419ca01292d74106531ee6a4a010c8c9c106521ee6a4a010c8c9c106510106101cd49ca010c8c9c1064f213610262e2707354939402190264c1421902629213610262808c9c106235300ff20830483100a96b9f15301f1120d1220e6a92728043204cb531ee820cb310f0c0208131ee6a92728043204c85100c80b100920e6a843331ee6a8433120e6a843280f041cd50864301d0418242f1a9508642e0e500864291400ff1ee6a933321ee6a9333102130f083395332c0c120ce5009496ba134b14d73e13290c120ce5009496ba134804029d33233000ff2707354939402190265420f735493940219026531f0735493940219026521f073549394021902651213610262f2707354939402190264c14219026290e5009496ba1361026434600ff083100a92c050a01f01201f01101d00f0c120ce5009496b9f04b0c120ce5009496b9f0480e54b5d0232200ff20e6a92728043610265420e6a9272804361026531ee6a9272804361026521ee6a9272804361026511cd524e50086c204c8501cd524e50086c204c84f1aa10d882e14219026290188034900ff20e6a92728043610265420e6a9272804361026531ee6a9272804361026521ee6a9272804361026511cd5086c301cd5086c2f1a95086c2e1421902629008c033f00ff21361026341917b9a93940219026531f16102632193839a939402190265126c8bdcd49402190265022c9c1cd49402190264f1f1610262e22f7354939402190264c14219026290e5009496b9f161026435000ff021314031401f112031220e6a92728043204c8531ee6a92728043204c85100c80b170920e6a843331ee6a843310a041cd50864301cd508642f1a9508642e0e500864291400ff00c80b030901ee1201ee110833a5ae2c01ae090402a5ae231300ff00c80b03090833a5ae2c01ae090402a5ae230d00ff01cf10031024b4182460ce92804a5424b4182460ce92804a5316860c4a3201aa0e1272804a2d0c120c4a2b01aa090c120c4a28004a033100ff1421b10b311cd5080549c6c204cb501cd50805
              else
                if index < 46 then
                  0xa010c81321f1520a1220e7a0cb321ee6a92728043204cb510f0c20e6a92728043204c85201e81100c80b100920e6a843321ee6a843311ee6a843280f041cf41824301cd508642f1a9508642e0e500864291400ff01ee110833a5ae2c01ae0901ee080402a5ae231300ff22f741063322f74106321f073549394021902651010610208610262f208610262e01060c142190262920f735493940219026480e5009496ba0861026433d00ff22f7352728043204c85322f7352728043204c8521ee6a92728043204c8511ee6a92728043204c85002080f02080e00c80b0e3204c8290e96ba08233b00ff22f7354939402190265322f7354939402190265201f01101d00f01f00e0c120ce5009496b9f04b14219026290e54b5d0233100ff01cf10020f0e0813220f2c0c120ce5009496ba0f4b1aa100a719026441cf49020f080e54b5cf232700ff20e6a9313201f11020e6a9312f01f10e083395312c0c120ce5009496b9f14b14d741f1290c120ce5009496b9f14804029d31233300ff01061422c204c83320f735493940219026521f0735493940219026511f1610263022c204c82f1f1610262e22f7354939402190264c14219026290e5009496b9f161026434400ff01061422f7354939402190265320f7354939402190265201060f22f7354939402190264c142190262908c8bd06232e00ff22c204cb2f050c22f7354939402190265320f735493940219026521f0735493940219026511f161026301f1610262e22f7354939402190264c14219026290e5009496b9f161026434100ff023314031422f839aa49ca010c8c530a0d22f7354933083100a92c0a0a01f01101d00f01f00e0c120ce5009496b9f04b0c120ce5009496b9f0480e54b5d0232200ff083100a92c050a020f1201cf10020f0e0c120ce5009496ba0f4b0c120ce5009496ba0f480e54b5cf232200ff01ee110833a5ae2c01ae090402a5ae231000ff188839a93940219026531f0735493940219026521f073549394021902651208610262f01060c142190262920f735493940219026480e5009496ba0861026433f00ff1cd4a8432f050418419ca01292d741065418419ca01292d74106531f0735493940219026521f07354939402190265108339402525ae7c1064c142190262920f735493940219026484100ff1f041824321f041824311d0418242f0c883dcd524e5008644b0e500864290e5009496b9f041824432800ff16609183100a74b5d0541ee6a4e50086409910521ee6a4e500864099105101d00f1aa49ca010d84099104e184099102b0cb610672804a4b5d04818409910233f00ff2083048c331ee6a9272804361026521ee6a9272804361026510106101cd5086c2f1a95086c2e142190262920e6a927280436102648008c033800ff18409910341ee6a4e50086
                else
                  0x265323073549394021902652020f1101cf10020f0e0c120ce5009496ba0f4b14219026290e54b5cf233100ff01d00f01f00e081321f02c0c120ce5009496b9f04b1aa100a71902643dd04901f0080e54b5d0232700ff0833a5ae2c01ae0901ee080402a5ae231000ff1840990f331840990f3208132e0f2c020f0b1aa100a7190265c1cf490c120ce5009496ba0f480e54b5cf232b00ff1f059824311d0598242f20f418242b0e500864291f059824280e5009496ba0f41824432300ff22f41970331ee6a4e500864099705101d00f1f1419702e083100a74b5cf419704c0c88bdd02b1aa100a71902643dd0491ee6a4e50086409970480e54b5d0233f00ff22f419703322f419702e083100a74b5cf419704c0c87c5d02b1aa100a71902643dd0491ee6a4e50086409970480e54b5d0233200ff020b0e030c22f419703422f41970331ee6a4e500864099705101d00f083100a74b5cf419704c1aa100a71902643dd0491ee6a4e50086409970480e54b5d0233a00ff01e80e030920e6a4e5008640990f5201cf10083100a74b5d05990f4c20e6a4e5008640990f4b1aa100a7190265c1cf490e54b5cf233000ff25073d063425073d063320f735493940219026521f07354939402190265101060f08339402525ae83d064c14219026291f0735493940219026483a00ff01f01101d00f081321f02c0c120ce5009496b9f04b1aa100a71902643dd04901f0080e54b5d0232700ff16609183100a74b5cf5420e6a4e5008640990f5320e6a4e5008640990f5201cf101aa49ca010d840990f4e1840990f2b0cb610672804a4b5cf481840990f233f00ff20e6a92728043610265320e6a9272804361026521e83048c311cd5086c3001060f1a95086c2e14219026291ee6a927280436102648008c033800ff1840990f3420e6a4e5008640990f5320e6a4e5008640990f5201cf101aa49ca010d840990f4e0c1230672804a4b5cf4b0c1230672804a4b5cf481840990f233f00ff20e6a4e5008640990c5320e6a4e5008640990c521e83048c311cd524e5008640990c50010c0f1e83048c2e0c87b9aa49ca010c8c4b0a010c8c29008c033d00ff1840990f3420e6a4e5008640990f5320e6a4e5008640990f5201cf101aa49ca010c8c5990f4e166090672804a4b5cf4c1840990f2b0cb610672804a4b5cf4808c5990f234400ff1917b9a939402190265420e6a4a010c8c8bd065320e6a4a010c8c8bd065218419ca01292d73d06511cd49ca010c8c8bd065001060f1f1610262e22f7354939402190264c14219026291f1610262808c8bd06235300ff01e8110309192839a9394021902654212610263318419ca01292d73d065224c20c4029d2d73d065001060f212610262e25073d062c14219026290e5009496ba1261026433f00ff021213031320e6a4
        else
          if index < 52 then
            if index < 49 then
              if index < 48 then
                0xc8c8acc84e01480d2515982419d25009484c00c80b043204c82a0e3204c829125009482708c8acc8234c00ff22c20c4a320166111cd5080549c6464566501cd5080549c64645664f01aa0e142190262d0833a5aa2c232610262b01aa090646456627004a033900ff10a10c8c34022c131cd49ca010c8132e2c501cd49ca010c8132e2c4f1aa10c8c2e1483048c2d022c0b1a938c8c2a0a010c8c2914d49ca010c8132e2c480a010c8c27008c034500ff22c20c4a3319159824188053a5aa520166111cd5080549c6464566501cd5080549c64645664f01aa0e142190262d0833a5aa2c0c120c4a2b01aa090646456627004a034300ff0191121cd49ca01290609191501cd49ca012906091914f01f10e142191912d0813214219ca96b9f14c0c120ce92804a6b9f14b106091912a0a7191912914219191280a96b9f1270e96b9f1234c00ff0191121cd49ca01290609191501cd49ca012906091914f1a939402520c1232514e142191912d02510c0c1232512b106091912a0a7191912914219191280620152d520c1232514704029d2d520c123251435100ff22c9214d49402190265422c9214d494021902653010612192429a93940219026511cf9214d4940219026501cd49ca012912610264f1f2610262e142190262d083129062c01060a0a7190262914219026280a012906270e96a906235b00ff2326102634232610263324c20c4a311cd5080549c6464966501cd5080549c64649664f01aa0e142190262d251610262b01aa090646496627004a033b00ff1840990a10ce54b5cf5101cf100d101cd520cb2f050c184189483100c80b0809022c14022c131aa10c8c2e1483048c2d1a938c8c2a0a010c8c290a010c8c27008c032200ff1840990a10ce54b5cf5201cf100d101cd520cb2f050c184189483200c80b08091aa10c8c2e1483048c2d1a938c8c2a0a010c8c290a010c8c27008c031c00ff1cd50864301cd508642f1aa418242e125008642d0c8508642b04029c642a1aa418242914d49c642800640704a41824233000ff184188053a5ae82cc853184188053a5ae82cc85201e81020e6a92728043204c84f01e80e08339402525ae82cc84c00c80b0e3204c8290e96b9e8233b00ff1065c1cd524e500864511cf41824301d0598242f20f418242e20f418242b0e500864291f059824280e5009496ba0f41824433200ff016610020f0e08132e0f2c020f0b14219026290e54b5cf231800ff23073d063323073d063220f735493940219026511e8610263001060f1e8610262e01060c14219026291f0735493940219026480e5009496b9e861026433d00ff2307352728043204c8532307352728043204c85220e6a92728043204c85101e81020e6a92728043204c84f01e80e00c80b0e3204c8290e96b9e8233b00ff2307354939402190
              else
                0x262d083100a74b5537b9064c26f439a939402190264a0a719026291cf9a9a93940219026480a96b906270e96b906235000ff01a90a030a20830483100a74b5cf5220830483100a74b5cf5101cf0d081321cf2c0c120ce92804a6b90f4b01cf080640990f270e96b90f233300ff208735eb32208735eb3110e7b52728043204cb5001eb0d0833a4a0129af720cb4c043204cb2a00cb0812d720cb270e54b5eb233300ff20873da939402190265220873da939402190265101061001cf0d0833a5af2c01af0a01cf080a96b906270e96b906232f00ff1840996f3420873525008640996f5220873525008640996f5110e6a4e5008640996f501aa100a938d840996f4e01cf0d0c12306749402535cf4b1ae4196f2a1ae4196f2901cf081840996f234c00ff1ee418243320832dee6a4e5008645220832dee6a4e500864511065bdcd5080549c64501cd508642f1a929c642e1cf598242d1ee418242b1ae418242a1ae41824291cf59824280064074900ff26b321cd3401ed1320873e6b30483394025220873e6b3048339402511060906230083394022c26f6b90609067494024b01cd0800620704029d2d233b00ff208304833a4a0129af52208304833a4a0129af511060906749402535cf5001cf0d0833a5af2c01af0a01cf080a0129af270402a5af233600ff01f314208735420152719026522087354201527190265101061001060e081321d32c1a93940219026439f34a0a719026290a96b906270e96b906233b00ff01ee14030f1ee6a8402a4e3204cb540a0c1ee41824188053a5aa5401aa0e0c120c4a2b120b1ee4182419ca0129a95401a90e0c120ce92b01a90a150a20830483100a74b5cf5220830483100a74b5cf511060906749402535cf5001cf0d081321cf2c01cf08062535cf27081321cf233300ff01c80d00c80b0609208304833a4a0129ae52208304833a4a0129ae51010e100833a5ae2c01ae0a01ae090640990e270402a5ae232c00ff1aa10c8c2e050d01c80f01c80d00c80b043204c82a0e3204c829062535c8270e54b5c8231d00ff142190262d0833a5ae2c01ae0a01ae090a0129ae270402a5ae231a00ff166429ae34166429ae330191121cd5080549c640991150142191912d0833a5ae2c0c123228508672a5ae4b01ae0a01ae0914219191280a0129ae270402a5ae234000ff191429a93940219026520106111cf8a14d4940219026501cd49ca012911610264f1f1610262e142190262d083129062c01060a0a7190262914219026280a012906270e96a906234700ff022c1310a10c8c311cd5222c301cd5222c2f1aa10c8c2e1483048c2d0c120c4029d2d5222c4b1a938c8c2a0a010c8c29022c080a010c8c27008c033b00ff22c204c83224c204c8311cd49ca010c8c8acc8501cd49ca010c8c8acc84f1aa100a938
            else
              if index < 50 then
                0x1321f0234300ff020f12031001f00e1420152719026439f04d081321f02c0c120c4029d2d721f04b1a93940219026439f04a1aa100a719026439f04901f00812d721f027081321f0233d00ff01a90a030a010f0e01cf0d081321cf2c0c120ce92804a6b90f4b01cf080640990f270e96b90f232200ff01c80d0833a5ae2c00c80b01ae0a01ae09062535c8270e54b5c8231b00ff22c204cb3420c204cb3122c204cb301cd49ca010c8c820cb4f1aa100a938c8c820cb4e1420152719191820cb4d2087352728043204cb4c043204cb2a0e3204cb2900cb0812d720cb2708c820cb234e00ff166091903316609190321c83048c2f01100e1c83048c2d0c120c4029d2d7220c4b1a938c8c2a0a010c8c29020c080a010c8c27008c033600ff190439a93940219026510106101cd5080549c64641064f01060e142190262d230439a939402190264c0433952d72211610264a0a7190262921161026280a96b906270e96b906234700ff250610263321261026310106101cd5080549c64641064f01060e142190262d0433952d72212610264a0a719026290a96b906270e96b906233800ff043204c82a050924c821cd49402190265424c821cd494021902653190439a9394021902652208735420152719026510106101cd5080549c64641064f01060e142190262d2087354201527190264c0a719026290a96b906270e96b906235600ff020c111c83048c2f1aa10c8c2e1c83048c2d0c120c4029d2d7220c4b1a938c8c2a0a010c8c29020c080a010c8c27008c033100ff1cd508642f01100e125008642d0c120ce92804a6b9104b1ae418242a1ae41824291cd50864280064070e96b910232e00ff230418243423041824331ee418243220e41824311a929c642e1ee418242b1ae418242a1ae41824290064072b00ff1eb321d03201100e081321d02c1ee6a4e500864099104b1a928043204cb7b9104a1aa100a7190265bdd04906409910270e96b910233500ff2296b906341ee442293940219026531ee4422939402190265201060e0833940253531839064c1a98c1062a0a719026290e96b906233500ff22a6b906341ee8454d4940219026531ee8454d494021902652142190263101060e083100a74b551839064c230439a939402190264a0a719026290a96b906270e96b906234400ff01a90a030a1ee6a4e50086409910531ee6a4e500864099105201100e081321d02c0c120ce92804a6b9104b06409910270e96b910233000ff020e110833a5ae2c01ae0a01ae090640990e270402a5ae231800ff2696b906342087b9a93940219026522087b9a939402190265108339402535337b9064c1a99bd062a0a719026291cf9a5aa100a719026480e96b906233c00ff26a6b9063414219026332087b9a93940219026522087b9a9394021902651142190
              else
                if index < 51 then
                  0x6b9e859824433000ff22f720cb3422f720cb3314d720cb321ed720cb310833a4a0129af720cb4c00cb0812d720cb270e96b90b232b00ff1420152719026439af52166439af3001cf0d0833a5af2c1060906749402535cf4b01cf080a0129af270402a5af232e00ff01ed111660906230083394022c106090622b01cd0800620704029d2d231d00ff1ee41970321ee41970311cd5080549c64099704f106091902e142191902d081321702c106091902b1ae419702a1ae4197029017008064099702708132170233f00ff14d49c643420b41824331ee41824321ee41824311c8598242f20b418242d20d508642b1cd50864280064072b00ff020d131ee42e0d321ee42e0d3101cd0f083394022c020d0b01cd0800620704029d2d232300ff01ee12030f20b321cf3420b321cf3316830483100a74b5cf5001cf0d081321cf2c1060906749402535cf4b1a939402190265a1cf4a1aa100a7190265a1cf4901cf08062535cf27081321cf234700ff1c83048c2d050d1ee6a8402a4e3204cb521ee6a8402a4e3204cb511cd5080549c640990b4f010b0e043204cb2a0e3204cb2900cb0812d720cb270e96b90b233800ff01c80d0309168304833a4a0129ae5008132d0e2c010e0b01ae0a01ae090640990e2708132d0e232200ff01c80f01060e01c80d043204c82a0a719026290a96b906270e96b906231d00ff16643e096a84029c645316643e096a84029c645220f41824311cd508642f1a929c642e0c873e096a84029c644b1ae418242a1ae41824291cd50864280e50094d4c1ee41824434600ff2096b9063101060f01060e08339402535307b9064c1a983d062a0a719026291cf825aa100a719026480e96b906232e00ff16643e0a6a4e5008645316643e0a6a4e5008645220f41824311ee41824301cd508642f1f0508642e1cf418242d0c873e0a6a4e5008644b1ae418242a1ae41824291cd508642800640704029d2d541ee41824435300ff20a6b90631142190263001060f01060e142190262d083100a74b5507b9064c20f439a939402190264a0a719026291cf829a93940219026480a96b906270e96b906234200ff02301302300f1420152719026439f04d081321f02c0c873e302b1ae43e302a1ae43e302912d721f027081321f0232e00ff02511402111202511002110f1a9394021902643e114e1c87c2512d0833a4a0129ae43e114c0c873e112b1ae43e112a1ae43e11290c120c4029d2d73e114812d73e11274300ff02301302110f01f00e1420152719026439f04d081321f02c0c873e112b1ae43e112a1ae43e112901f00812d721f027081321f0233400ff020f11031002301402301301f00e1420152719026439f04d081321f02c0c120c4029d2d721f04b1a93940219026439f04a1aa100a719026439f04901f00812d721f02708
                else
                  0x9ca010c8c8c1664e142190262d127190262a1421902629064641662708c8c166233900ff211610263321161026321aa49ca010c8c845064f1aa49ca010c8c845064e142190262d127190262a14219026292306102628064645062708c84506233c00ff2287354939402190265420c8a1cd524a7190265320c8a1cd524a71902652010611191439aa4940219026501cd524e500864645064f01060e142190262d2287354939402190264c127190262a142190262912a6b9062704a6b906235b00ff228304833a4a0129af540a1022c204cb341aa49ca010c8c8a0cb4f0f0c22c20c4a3401aa0f0c120c4a2b0d0b02281400c80b043204c82a0b0920c8a0c120ce50094d5320c8a0c120ce50094d521841894d311841894d300833a54d2c014d091250094d270e50094d233000ffff01ae0f030f1aa100a72e05081aa494e32e0504021113021112019110142191912d0c1232112b127191912a14219191290c123211282200ff00c80b0309020c13020c121aa10c8c2f1aa10c8c2e14938c8c2d12538c8c2a0a010c8c290a010c8c27008c032700ff00c80b03091aa10c8c2f1aa10c8c2e14938c8c2d12538c8c2a0a010c8c290a010c8c27008c032100ff00c80b03091aa49c642f1aa49c642e14929c642d125008642a0e500864290064071c00ff0833952a2c0c120c4a2b0c120c4a28012a07004a031500ff083394022c0c120ce92b0c120ce92800620700e9031500ff1ee41970331ee41970321c832d902f106091902e142191902d01900b1ae419702a1ae4197029064099702708132170233000ff20c5990e3114201527191905990e4d010e0b01ae0a01ae090640990e2708c5990e232200ff20c5990f3220c5990f311840990f3001cf0d08132d0f2c1a9394021918b321cf4a1aa100a71918b321cf4901cf080640990f2708c5990f233800ff20c5a1cf3220c5a1cf3118b439af3001cf0d0833a5af2c1060906749402535cf4b01af0a01cf080a0129af270402a5af233100ff020c12030d1ee42d90341ee42d90331c832d902f106091902e142191902d01900b1ae42d902a0a7191902916609190280620152d72166091904708132d90233a00ff01c80d030920c5990e3220c5990e311840990e3008132d0e2c010e0b01ae0a01ae090640990e2708c5990e232700ff1c83048c2f10b3048c2e1c83048c2d1a938c8c2a0a010c8c29016c080a010c8c27008c032400ff1c8598242f010b0e1c8598242d1ae418242a1ae418242900cb080064070e96b90b232200ff1840990f331840990f3216609062014e96b90f5001cf0d08132d0f2c1a939402190265a1cf4a1aa100a7190265a1cf4901cf080640990f2708132d0f233d00ff1ee418243116643dcd5080549c64501cf418242d1ae418242a1ae41824291cd50864280064070e92804a
          else
            if index < 54 then
              if index < 53 then
                0xc120ce50094d5320c8acc120ce50094d521841894d311841894d300833a54d2c22c820c120ce50094d4b01cd0a20c8acc120ce50094d481250094d270e50094d234700ff01cd1422c820c120ce50094d5320c8acc120ce50094d521841894d311841894d300833a54d2c22c820c120ce50094d4b01ae0a014d0920c8acc120ce50094d481250094d270e50094d234a00ff01aa0f030b22c820c120ce50094d5320c8acc120ce50094d521841894d311841894d300833a54d2c22c820c120ce50094d4b014d0920c8acc120ce50094d481250094d270e50094d234400ff230610263321161026320106101aa49ca010c8c8c1064f1aa49ca010c8c8c1064e142190262d127190262a14219026292116102628064641062708c8c106233f00ff22c821cd524a7190265422c821cd524a7190265320873549394021902652190439aa4940219026510106101cd524e500864641064f01060e142190262d2087354939402190264c127190262a142190262912a6b9062704a6b906235b00ff208304833a4a0129af520a1020c204cb321aa49ca010c8c820cb4f0f0c20c20c4a3201aa0f0c120c4a2b0d0b02081200c80b043204c82a0b0922c820c120ce50094d5422c820c120ce50094d531841894d311841894d300833a54d2c014d091250094d270e50094d233000ff020c121aa10c8c2f1aa10c8c2e14938c8c2d12538c8c2a0a010c8c29020c080a010c8c27008c032700ff02121122c20cf2301aa10cf22f1aa10cf22e142014f22d02120c0c120cf22b0402a4f22a0c120cf22806464612272e00ff022c10030d2506102634250610263321161026320106111aa49ca010c8c845064f1aa49ca010c8c845064e142190262d127190262a14219026292306102628064645062708c84506234400ff0190111aa4940219026445904f1aa4940219026445904e142191902d02300c0c1232302b127191902a142191902902300808132230233600ffff243204cb30050c2506102634230610263321219026311aa49ca010e50610264f1aa49ca010e50610264e142190262d212190262c127190262a142190262925061026233c00ff22c20cf23302121122c20cf2301aa10cf22f1aa10cf22e142014f22d02120c0c120cf22b0402a4f22a0c120cf22806464612273300ffff250610672e05082508b0832e050424e6a9272804323211540211120191101ae941912f142191912d02110c0c1232112b127191912a14219191290c123211283100ff01ae0f030f1aa100a72e05081aa494e32e0504023013019011142191902d02300c0c1232302b127191902a14219190290c123230282200ff020c121aa10c8c2f1aa10c8c2e14938c8c2d12538c8c2a0a010c8c290a010c8c27008c032400ff0166140211130211120166101aa49ca010c8c8c1664f1aa4
              else
                0x2708c4196e233800ff01aa0e030b01cd1320c4182419d250094d5220c4182419d250094d511841894d300833a54d2c01cd0b014d091841894d281250094d270e50094d233600ff268610263401061320c44dcd524a7190265220c44dcd524a719026511889b9aa494021902650268610262e142190262d01060c127190262a142190262926e7b5493940219026480620152a6ba6861026470e92804a6ba6861026435b00ff20c4182419ca0129ae5220c4182419ca0129ae51188304833a4a0129ae5001ae0f01ee0d083129ae2c0c86106749402535ee4b01ae0a0a0129ae290a0129ae270e54a9ae234500ff020c12030d1cd524a010c8132190541cd524a010c8132190531eb321902e1ed524a010c81321904b127191902a14219190290190080620152a6bd66091904708132190233f00ff01aa0e0c120c4a2b080b01cd1401cd1320c4182419d250094d5220c4182419d250094d511841894d300833a54d2c014d091841894d281250094d270e50094d233600ff01aa0f0c120c4a2b080b20c4182419d250094d5220c4182419d250094d511841894d300833a54d2c014d091841894d281250094d270e50094d233000ff00c80b03091aa10c8c2f1aa10c8c2e14938c8c2d12538c8c2a0a010c8c290a010c8c27008c032100ff01aa0f030b24832e2c20ce50094d5424832e2c20ce50094d531108acc120ce50094d521841894d311841894d300833a54d2c22c820c120ce50094d4b014d0920c8acc120ce50094d481250094d270e50094d234e00ff02081122c204c8301aa49ca010c8c8acc84f1aa49ca010c8c8acc84e14939402191908acc84d02080c00c80b043204c82a0e3204c829064646082708c8acc8234000ff0166111aa49ca010c8c845664f1aa49ca010c8c845664e142190262d02300c02300b127190262a1421902629064645662708c84566233600ff20c20cf2310232101aa10cf22f1aa10cf22e142014f22d02320c0c120cf22b0402a4f22a0c120cf22806464232272e00ff020c11030d2516102634251610263323061026320106101aa49ca010c8c8c1064f1aa49ca010c8c8c1064e142190262d127190262a14219026292116102628064641062708c8c106234400ff0191101aa4940219026441914f1aa4940219026441914e142191912d02110c0c1232112b127191912a142191912902110808132211233600ff1aa10c8c2f1aa10c8c2e14938c8c2d12538c8c2a0a010c8c29020c080a010c8c27008c032400ff0110131aa4940219191599104f1aa4940219191599104e142191902d02300b127191902a1421919029064099102708132e30233300ff21161026321aa49ca010c8c845664f1aa49ca010c8c845664e142190262d02300b127190262a1421902629064645662708c84566233500ff01cd1422c820
            else
              if index < 55 then
                0x0b03091aa49c6c2f1aa49c6c2e14929c6c2d1250086c2a0e50086c29008c031c00ff0251140251101aa49ca010c81322114f1aa49ca010c81322114e1493940219026432114d0c1232112b043232112a0e32321129064622112708132211233d00ff0251140232101aa49ca010c81322114f1aa49ca010c81322114e1493940219026432114d02110c0c1232112b043232112a0e32321129021108064622112708132211234300ff02301303111aa49ca010c81322114f1aa49ca010c81322114e1493940219026432114d02110c0c1232112b043232112a0e32321129021108064622112708132211233d00ff1aa49ca010c81321904f1aa49ca010c81321904e142191902d01100c0c1231102b043231102a0e32311029019008064099102708132190233800ff01cd1310c82cc120ce50094d5220c4182419d250094d511841894d300833a54d2c20c4182419d250094d4b01cd0a1841894d281250094d270e50094d233d00ff1065c18419ca0129ae5220c4182419ca0129ae51188304833a4a0129ae5001ae0f01ee0d083129ae2c20c4182419ca0129ae4b01ae0a0a0129ae291905982419ca0129ae480a0129ae270e54a9ae234f00ff01aa0e030b01cd1401cd1310c82cc120ce50094d5220c4182419d250094d511841894d300833a54d2c20c4182419d250094d4b014d091841894d281250094d270e50094d234000ff01aa0f030b10c82cc120ce50094d5220c4182419d250094d511841894d300833a54d2c20c4182419d250094d4b014d091841894d281250094d270e50094d233a00ff020c110166101aa10c8c2f1aa10c8c2e142190262d020c0b127190262a14219026290646416627008c032a00ff1eb3218419d250094e5420c4182419d250094e5220c4182419d250094e511841894e3001ae0f0833a54e2c01ae0a1841894e281250094e270e50094e233d00ff01cd1320c4182419d250094d5220c4182419d250094d511841894d300833a54d2c01cd0a1841894d281250094d270e50094d233300ff268610263401061320c44dee3220c44dee311889bdae3001ae0f01ee0d01060c01ae0a142190262926f735493940219026480a0129ae270e54a9ae233c00ff20c4182419ca0129af5220c4182419ca0129af5118832dcf3001af0e01cf0d083129af2c01cf0b01af0a0a0129af290a0129af270e54a9af233900ff20c4196e3220c4196e311841894d300833a54d2c01cd0b01ae0a014d091841894d281250094d270e50094d232c00ff1ed524e5008640996e5420c4196e3220c4196e311840996e30083129ae2c0c8610674940253dae4b01ae0a1840996e280640996e2708c4196e233a00ff01ee1420c4196e3220c4196e311840996e30083129ae2c0c86106749402535ee4b01ae0a0a0129ae291840996e280640996e
              else
                if index < 56 then
                  0x03090833a5ae2c01ae090402a5ae230d00ff00c80b03090833952d2c014d0904029d2d230d00ff01cd1320b4182460ce50094d5220b4182460ce50094d511683048c19d250094d5010c1894d2b01cd0a1841894d280e50094d233300ff20b4182419ca0129ae5220b4182419ca0129ae511683048c19ca0129ae5001ae0f01ee0d106091833a4a0129ae4b01ae0a0a0129ae29183129ae280e54a9ae234000ff01aa0e030b01cd1401cd1320b4182460ce50094d5220b4182460ce50094d511683048c19d250094d5010c1894d2b014d091841894d280e50094d233600ff01aa0f030b20b4182460ce50094d5220b4182460ce50094d511683048c19d250094d5010c1894d2b014d091841894d280e50094d233000ff1aa49ca010d840990b4f1aa49ca010d840990b4e1421b10b2d043204cb2a0e3204cb2900cb081840990b232b00ff1aa10d882f1aa10d882e142190262d127190262a14219026290188031c00ff0230131aa49ca010d84099104f1aa49ca010d84099104e1421b1102d0c1231102b1271b1102a1421b1102902300818409910233300ff0251140211120251101aa49ca010c81322114f1aa49ca010c81322114e149394021b081322114d043622112a0e3622112902110808132211233900ff0230131aa49ca010d84099104f1aa49ca010d84099104e1421b1102d0c1231102b1271b1102a1421b1102902110818409910233300ff02081103090230140230131aa49ca010d84099104f1aa49ca010d84099104e1421b1102d0c1231102b1271b1102a1421b1102918409910233300ff02081203091aa49ca010d84099104f1aa49ca010d84099104e1421b1102d0c1231102b1271b1102a1421b1102918409910232d00ff1aa10d882f1aa10d882e14938d882d00c80b043204c82a0e3204c8290188031f00ff1aa49c6c2f1aa49c6c2e142190262d127190262a1421902629008c031c00ff01ae0f030f1aa494e32e05042306102634230610263301061220c1902631010610142190262d127190262a142190262920c19026282900ff0110121aa10d902f1aa10d902e14938d902d0c120d902b12538d902a0a010d90290c120d90280190032900ff20c19026311aa10d902f1aa10d902e142190262d0c120d902b127190262a14219026290190032600ff01ae0f030f1aa494e32e05040251140211120251101421b2112d0c1232112b1271b2112a1421b211290c123211282200ff0230131aa10d902f1aa10d902e14938d902d0c120d902b12538d902a0a010d90290c120d90280190032900ff0230140230131aa10d902f1aa10d902e14938d902d0c120d902b12538d902a0a010d90290c120d90280190032c00ff1aa10d902f1aa10d902e14938d902d0c120d902b12538d902a0a010d90290c120d90280190032600ff00c8
                else
                  0x4e184099102b0cb610672804a4b5d04818409910233f00ff2083048c331ee6a9272804361026521ee6a9272804361026510106101cd5086c2f1a95086c2e142190262920e6a927280436102648008c033800ff18409910341ee6a4e50086409910521ee6a4e500864099105101d00f1aa49ca010d84099104e0c1230672804a4b5d04b0c1230672804a4b5d04818409910233f00ff2083048c331ee6a4e5008640990c521ee6a4e5008640990c51010c101cd524e5008640990c4f2083048c2e0c8839aa49ca010c8c4b0a010c8c29008c033d00ff18409910341ee6a4e50086409910521ee6a4e500864099105101d00f1aa49ca010c8c599104e166090672804a4b5d04c184099102b0cb610672804a4b5d04808c59910234400ff02081303091917b9a93940219026541f1610263218419ca01292d741065101061022c20c4029d2d741064f1f1610262e22f741062c14219026290e5009496b9f161026433f00ff193839a939402190265418419ca01292d74106531ee6a4a010c8c9c106521ee6a4a010c8c9c106510106101cd49ca010c8c9c1064f213610262e2707354939402190264c1421902629213610262808c9c106235300ff20830483100a96b9f15301f1120d1220e6a92728043204cb531ee820cb310f0c0208131ee6a92728043204c85100c80b100920e6a843331ee6a8433120e6a843280f041cd50864301d0418242f1a9508642e0e500864291400ff1ee6a933321ee6a9333102130f083395332c0c120ce5009496ba134b14d73e13290c120ce5009496ba134804029d33233000ff2707354939402190265420f735493940219026531f0735493940219026521f073549394021902651213610262f2707354939402190264c14219026290e5009496ba1361026434600ff083100a92c050a01f01201f01101d00f0c120ce5009496b9f04b0c120ce5009496b9f0480e54b5d0232200ff20e6a92728043610265420e6a9272804361026531ee6a9272804361026521ee6a9272804361026511cd524e50086c204c8501cd524e50086c204c84f1aa10d882e14219026290188034900ff20e6a92728043610265420e6a9272804361026531ee6a9272804361026521ee6a9272804361026511cd5086c301cd5086c2f1a95086c2e1421902629008c033f00ff21361026341917b9a93940219026531f16102632193839a939402190265126c8bdcd49402190265022c9c1cd49402190264f1f1610262e22f7354939402190264c14219026290e5009496b9f161026435000ff021314031401f112031220e6a92728043204c8531ee6a92728043204c85100c80b170920e6a843331ee6a843310a041cd50864301cd508642f1a9508642e0e500864291400ff00c80b030901ee1201ee110833a5ae2c01ae090402a5ae231300ff00c80b
      else
        if index < 67 then
          if index < 62 then
            if index < 59 then
              if index < 58 then
                0x26291f1610262808c8bd06235300ff01e8110309192839a9394021902654212610263318419ca01292d73d065224c20c4029d2d73d065001060f212610262e25073d062c14219026290e5009496ba1261026433f00ff021213031320e6a4a010c81321f1520a1220e7a0cb321ee6a92728043204cb510f0c20e6a92728043204c85201e81100c80b100920e6a843321ee6a843311ee6a843280f041cf41824301cd508642f1a9508642e0e500864291400ff01ee110833a5ae2c01ae0901ee080402a5ae231300ff22f741063322f74106321f073549394021902651010610208610262f208610262e01060c142190262920f735493940219026480e5009496ba0861026433d00ff22f7352728043204c85322f7352728043204c8521ee6a92728043204c8511ee6a92728043204c85002080f02080e00c80b0e3204c8290e96ba08233b00ff22f7354939402190265322f7354939402190265201f01101d00f01f00e0c120ce5009496b9f04b14219026290e54b5d0233100ff01cf10020f0e0813220f2c0c120ce5009496ba0f4b1aa100a719026441cf49020f080e54b5cf232700ff20e6a9313201f11020e6a9312f01f10e083395312c0c120ce5009496b9f14b14d741f1290c120ce5009496b9f14804029d31233300ff01061422c204c83320f735493940219026521f0735493940219026511f1610263022c204c82f1f1610262e22f7354939402190264c14219026290e5009496b9f161026434400ff01061422f7354939402190265320f7354939402190265201060f22f7354939402190264c142190262908c8bd06232e00ff22c204cb2f050c22f7354939402190265320f735493940219026521f0735493940219026511f161026301f1610262e22f7354939402190264c14219026290e5009496b9f161026434100ff023314031422f839aa49ca010c8c530a0d22f7354933083100a92c0a0a01f01101d00f01f00e0c120ce5009496b9f04b0c120ce5009496b9f0480e54b5d0232200ff083100a92c050a020f1201cf10020f0e0c120ce5009496ba0f4b0c120ce5009496ba0f480e54b5cf232200ff01ee110833a5ae2c01ae090402a5ae231000ff188839a93940219026531f0735493940219026521f073549394021902651208610262f01060c142190262920f735493940219026480e5009496ba0861026433f00ff1cd4a8432f050418419ca01292d741065418419ca01292d74106531f0735493940219026521f07354939402190265108339402525ae7c1064c142190262920f735493940219026484100ff1f041824321f041824311d0418242f0c883dcd524e5008644b0e500864290e5009496b9f041824432800ff16609183100a74b5d0541ee6a4e50086409910521ee6a4e500864099105101d00f1aa49ca010d8409910
              else
                0x291f0735493940219026480e5009496b9e861026433d00ff2307352728043204c8532307352728043204c85220e6a92728043204c85101e81020e6a92728043204c84f01e80e00c80b0e3204c8290e96b9e8233b00ff2307354939402190265323073549394021902652020f1101cf10020f0e0c120ce5009496ba0f4b14219026290e54b5cf233100ff01d00f01f00e081321f02c0c120ce5009496b9f04b1aa100a71902643dd04901f0080e54b5d0232700ff0833a5ae2c01ae0901ee080402a5ae231000ff1840990f331840990f3208132e0f2c020f0b1aa100a7190265c1cf490c120ce5009496ba0f480e54b5cf232b00ff1f059824311d0598242f20f418242b0e500864291f059824280e5009496ba0f41824432300ff22f41970331ee6a4e500864099705101d00f1f1419702e083100a74b5cf419704c0c88bdd02b1aa100a71902643dd0491ee6a4e50086409970480e54b5d0233f00ff22f419703322f419702e083100a74b5cf419704c0c87c5d02b1aa100a71902643dd0491ee6a4e50086409970480e54b5d0233200ff020b0e030c22f419703422f41970331ee6a4e500864099705101d00f083100a74b5cf419704c1aa100a71902643dd0491ee6a4e50086409970480e54b5d0233a00ff01e80e030920e6a4e5008640990f5201cf10083100a74b5d05990f4c20e6a4e5008640990f4b1aa100a7190265c1cf490e54b5cf233000ff25073d063425073d063320f735493940219026521f07354939402190265101060f08339402525ae83d064c14219026291f0735493940219026483a00ff01f01101d00f081321f02c0c120ce5009496b9f04b1aa100a71902643dd04901f0080e54b5d0232700ff16609183100a74b5cf5420e6a4e5008640990f5320e6a4e5008640990f5201cf101aa49ca010d840990f4e1840990f2b0cb610672804a4b5cf481840990f233f00ff20e6a92728043610265320e6a9272804361026521e83048c311cd5086c3001060f1a95086c2e14219026291ee6a927280436102648008c033800ff1840990f3420e6a4e5008640990f5320e6a4e5008640990f5201cf101aa49ca010d840990f4e0c1230672804a4b5cf4b0c1230672804a4b5cf481840990f233f00ff20e6a4e5008640990c5320e6a4e5008640990c521e83048c311cd524e5008640990c50010c0f1e83048c2e0c87b9aa49ca010c8c4b0a010c8c29008c033d00ff1840990f3420e6a4e5008640990f5320e6a4e5008640990f5201cf101aa49ca010c8c5990f4e166090672804a4b5cf4c1840990f2b0cb610672804a4b5cf4808c5990f234400ff1917b9a939402190265420e6a4a010c8c8bd065320e6a4a010c8c8bd065218419ca01292d73d06511cd49ca010c8c8bd065001060f1f1610262e22f7354939402190264c142190
            else
              if index < 60 then
                0x063201061008339402535317b9064c14219026291cf8a5aa100a719026480e96b906232600ff2087354939402190265422f7354939402190265322f735493940219026521e8735493940219026512087354939402190264c14219026290e96b906233c00ff22f7352728043204c85322f7352728043204c85201e81100c80b0e3204c8290e54b5c8232400ff010f10081321cf2c0c120ce5009496b90f4b01cf080e96b90f231a00ff22f7352728043204c85422f7352728043204c853183204c8321ee6a92728043204c85101c80f00c80b0e3204c8290e54b5c8233300ff1840996f3210e6a4e5008640996f501aa49ca010d840996f4e0c1230672804a4b5cf4b1ae4196f2901cf081840996f233000ff2083048c341eb3048c312083048c2e0c8839aa49ca010c8c4b0a010c8c29008c032100ff184188053a5ae7acc853184188053a5ae7acc8521ee6a92728043204c85101c80f08339402525ae7acc84c00c80b0e3204c8290e54b5c8233800ff1ee41824311065bdcd524e500864501cd508642f1a9508642e1ee418242b1ae41824291cf59824282800ff16609062014e96b9105420859824331ee41824321ee41824311c8598242f1ae41824291cd508642808132d10232d00ff208735493940219026531ee6a4e50086464106521ee6a4e50086464106510106101cd524e500864641064f01060e2087354939402190264c14219026290e96b906234200ff2696b906341ee442693940219026521ee4426939402190265101060e0833940253533839064c14219026290e96b906233000ff1ee6a4e50086409910521ee6a4e500864099105101100e081321d02c0c120ce5009496b9104b0e96b910232b00ff208735493940219026542087354939402190265301f11201061001060e081321d12c14219026290e96b906232c00ff01ee12030f1ee6a92728043204cb520a0c1ee4182419ca0129a95201a90e0c120ce92b120a20830483100a74b5cf5420830483100a74b5cf53106090672804a4b5cf50081321cf2c01cf08081321cf232b00ff1aa10c8c2e050d1ee6a92728043204c8521ee6a92728043204c85101c80f00c80b0e3204c8290e54b5c8232400ff00c80b0309010e100833a5ae2c01ae090402a5ae231000ff0833a5ae2c01ae090402a5ae230d00ff184188053a5ae82cc853184188053a5ae82cc85201e81020e6a92728043204c84f01e80e08339402525ae82cc84c00c80b0e3204c8290e96b9e8233b00ff1065c1cd524e500864511cf41824301d0598242f20f418242e20f418242b0e500864291f059824280e5009496ba0f41824433200ff016610020f0e08132e0f2c020f0b14219026290e54b5cf231800ff23073d063323073d063220f735493940219026511e8610263001060f1e8610262e01060c14219026
              else
                if index < 61 then
                  0x00e30803041a8394022f1a8394022e106090622d083394022c0c8394022b0062071c00ff083100a72c050800c80b043204c82a0a010ce82900e8031000ff083100a72c00a7090800ff20c5990f3320c5990f321840990f3008132d0f2c1aa100a71918b321cf4901cf0808c5990f232600ff1e83048c310a010c8c29016c08008c031000ff1ee41970321ee41970311c832d902f106091902e01900b1ae419702908132170232100ff01ee12030f20c5a1cf3420c5a1cf3318b321cf30081321cf2c106090672804a4b5cf4b1aa100a71918b321cf4901cf08081321cf233000ff1ee4196c321ee4196c311c83048c2f10b3048c2e0a010c8c29016c08008c031f00ff1840990e3008132d0e2c010e0b01ae0908c5990e231500ff1c8598242f010b0e1ae418242900cb080e96b90b231500ff1840990b331840990b321ee6a92728043204cb5108339402525ae7a0cb4c0e3204cb2900cb080e96b90b232b00ff1ee418243116643dcd524e500864501ae41824291cd50864280e5009496b9e859824432300ff1ee41970321ee41970311cd524e500864099704f106091902e081321702c106091902b1ae419702901700808132170233000ff01ee12030f20b321cf3420b321cf3316830483100a74b5cf50081321cf2c106090672804a4b5cf4b1aa100a7190265a1cf4901cf08081321cf233500ff1ee6a92728043204cb521ee6a92728043204cb511cd524e5008640990b4f010b0e0e3204cb2900cb080e96b90b232e00ff1683048339402525ae5008132d0e2c010e0b01ae0908132d0e231a00ff01c80f01060e14219026290e96b906231000ff16643dcd524e5008645316643dcd524e5008645220f4182431209508642f1a9508642e0c873e096a84029c644b1ae41824291cd50864280e50094d4c1ee41824434100ff2096b9063101060f01060e08339402535307b9064c14219026291cf825aa100a719026480e96b906232900ff02301302300f081321f02c0c873e302b14d721f029081321f0231a00ff02511402111202511002110f1a9394021902643e114e08339402525ae43e114c0c873e112b1ae43e11290c120c4029d2d73e11483400ff02301302110f01f00e081321f02c0c873e112b14d721f02901f008081321f0232000ff020f11031002301402301301f00e081321f02c0c120c4029d2d721f04b14d721f02901f008081321f0232500ff020f12031001f00e081321f02c0c120c4029d2d721f04b14d721f02901f008081321f0231f00ff010f0e081321cf2c0c120ce5009496b90f4b01cf080e96b90f231a00ff0833a5ae2c00c80b01ae090e54b5c8231000ff16643dcd524e5008645416643dcd524e5008645322f41824320c873e296a84029c644b1ae41824291cd50864280e50094d4c5ee41824433700ff2296b9
                else
                  0x0c120ce500951849cd4b04029d0d2a0a74182418951849cd490c120ce500951849cd48010d0704029d0d235600ff025014025013020a121a838c4a2f1a838c4a2e1072804a2d0833952a2c0c120c4a2b012a072500ff2508a84029c640990d542508a84029c640990d532115080549c640990d5214219d0d3114219d0d300833a5cd2c0c83a5cd2b04029d0d2a010d073a00ff01ae0f030f1a838c4a2e050b25050805342505080533211508053220a10ce53122a10ce530107188052d081320e52c0c120ce52b00e50800e5032e00ff01ae0f030f015011107189502d08312a302c02300a0a718950290e500950280a012a30270e500950232400ff0250141a83c5502f1a83c5502e107189502d0833c5502c0c83c5502b0a718950290230072400ff1a83c5502f1a83c5502e107189502d0833c5502c0c83c5502b0a718950290230072100ff01ae0f030f1a83048c2e050d227190263420a89d063320a89d0632142190263001060d227190262a0a719026290106072400ff02121303130151101a8395312f1a8395312e107189512d083395312c0c8395312b043395312a0a718951290e5009512806201531270e500951233500ff2505080534211508053322a10ce5301ae9422a10c81320e54f250508052e107188052d230508052c0c120ce52b00e5080640990d74a11508054700e5033d00ff0250141a83048339402546124f1a83048339402546124e107189502d02300c0c1232302b0a718950290e5009502806464550270e500950233800ff2115080538c81321ae5301ae0f0d0f107189502d02300c0c1232302b0a718950290e5009502806464550270e500950232100ff22a100a973507190265420a100a973507190265320a100a9735071902652142190263114219026301ae49d062f127190262e01060d22a100a973507190264c04029d062a0106074700ff22c204c86b92500950540150111a8395302f01300e107189502d083395302c0c8395302b0e5009502806201530270e86b930233300ff01ae0f030f1516106730050822a10ce53420a10ce53320a10ce5321841880531107188052d22a10ce52c0c120ce52b22c20ce52a00e50800e5032e00ff22a100a973507190265420a100a973507190265320a100a973507190265214219026301ae49d062f127190262e01060d0106073300ff01ae0f030f23050805342115080533211508053222a10ce530107188052d081320e52c0c120ce52b00e50800e5032900ff14219ca930083100a92c0a0a083100a72c00a7090808020a13020a121a838c4a2f1a838c4a2e1072804a2d0c120c4a2b0c120c4a28004a032200ff14219ca931083100a92c0a0a083100a72c00a70908081a838c4a2f1a838c4a2e1072804a2d0c120c4a2b0c120c4a28004a031c00ff0a010ce8290509
          else
            if index < 64 then
              if index < 63 then
                0x20a100a973507190264c230610262a0106074200ff01ae0f030f25150805342515080533230508053220a10ce5311841880530107188052d211508052c0c120ce52b20c20ce52a00e50800e5033300ff01ae0f030f015110107189512d02110c0c1232112b02110a0a718951290e5009512806464151270e500951232700ff1a838c4a2f1a838c4a2e1072804a2d020a0c0c120c4a2b0a718950290c120c4a281060919027004a032900ff22718950331a83c5502f1a83c5502e107189502d0833c5502c0c83c5502b227191902a0a7189502910609190272d00ff02711425050805330271120151101a83048c84a71508054f1a83048c84a71508054e107188052d20a10ce52c0c120ce52b20c20ce52a00e508064641512700e5034100ff0151101a8395312f1a8395312e107189512d083395312c0c8395312b043395312a0a718951290e5009512806201531270e500951233500ff27150805342305080533211508053218418805301ae9c60a10c81320e54f271508052e107188052d211508052c0c120ce52b00e5080640990d74e30508054700e5034200ff01ae0f030f021112015110107189512d02110c0c1232112b0a718951290e5009512806464151270e500951232700ff22a100a973507190265422a100a973507190265320a100a9735071902652142190263114219026301ae49d062f127190262e01060d20a100a973507190264c04029d062a0106074700ff22a100a973506091905422a100a97350609190530150111ae4c5502f125009502e107189502d0c120ce86b925009504b0e5009502810609190270e500950233f00ff01ae0f030f1506106731050822a10ce53422a10ce53320a10ce5321841880530107188052d20a10ce52c0c120ce52b20c20ce52a00e50800e5032e00ff14219ca930050a184099073000a7090808020a121a838c4a2f1a838c4a2e1072804a2d020a0c0c120c4a2b0c120c4a28004a032200ff16641c64331cd4182432212598243122a100a7435d259824501ae9422a100a7418244f250508642e1d2598242d250508642b212598242a0a741824290e500864280064070e500951849cd41824434e00ff02121114219026301ae9422a100a7190264f1a83048339402546124e01060d08312a122c02120a0a719026290e312a122801060704029d06233900ff212599072a050823050805342505080533211508053220a10ce53122a10ce5301a838c8132e50508054f1a838c8132e50508054e107188052d081320e52c250508052b00e50800e5034200ff025013020a121a838c4a2f1a838c4a2e1072804a2d08132e502c02500b0a718950290c120c4a281065ca0a27004a032f00ff2508a84029c640990d5301cd1214219d0d3114219d0d302508a84029c640990d4e081320e500951849cd4c
              else
                0xa10c8132e2929d0d5320a10c8132e2929d0d5214219d0d301a8395312f083395312c22929d0d2b01310a14219d0d290e31293128010d0704029d0d234000ff20a4940219026435d15320a4940219026435d15214219026301a8395312f22929d062e01060d083395312c01310a14219026290e3129312801060704029d06234000ff021213031320a10c8132e2929d0d520a0e20a494e332107280432d0a0414201531301a8395312f1a8395312e083395312c0c8395312b01310a0a741971290e3129312806201531272b00ff20a4940219026435d15320a4940219026435d15214201531301a8395312f1a8395312e01d10d083395312c0c8395312b01310a0a7435d1290e3129312806201531274200ff01ae0f030f1a838c4a2e0c120c4a2b0a0b20a100a93320a100a932014910107189492d083100a92c0e3100a92800a9070e500949232400ff012a111a838c4a2f1a838c4a2e1072804a2d0833952a2c0c120c4a2b0c120c4a280620152a27004a032900ff1a838c4a2f1a838c4a2e107188052d081320e52c0c120ce52b00e50800e5031f00ff01ae0f030f2515080534251508053323050805322071880531107188052d081320e52c0c120ce52b207188052a21150805272d00ff1a83c1512f1a83c1512e107189512d0833c1512c0c83c1512b02110a0a718951290211072400ff1a838c4a2f1a838c4a2e1072804a2d081320f02c0c120c4a2b0a010cf029020a072100ff20718951321a8395312f1a8395312e107189512d083395312c0c8395312b043395312a0a7189512906201531272d00ff20718951321a83c1512f1a83c1512e107189512d0833c1512c0c83c1512b207191912a0a7189512910609191272d00ff01ae0f030f1a83048c2e050d22a81d063422a81d06332071902632142190263101060d207190262a0a719026290106072400ff083100a92c050a020a121a838c4a2f1a838c4a2e1072804a2d0c120c4a2b020a071a00ff02501402501327150805320150111a83048c8ce50508054f1a83048c8ce50508054e107188052d22a10ce52c0c120ce52b22c20ce52a00e508064645502700e5034100ff02531403142505086733083100a72c0a08020a1212538c4a301a838c4a2f1a838c4a2e1072804a2d0c120c4a2b020a090c120c4a28004a032700ff0150111a8395302f1a8395302e107189502d083395302c0c8395302b043395302a0a718950290e5009502806201530270e500950233500ff2515080533230508053220a10ce53118418805301ae9460a10c81320e54f251508052e107188052d211508052c0c120ce52b20c20ce52a00e5080640990d74a30508054700e5034700ff251541841880549d0654251541841880549d06532306102632142190263114219026301ae49d062f127190262e01060d
            else
              if index < 65 then
                0xe50800e5031a00ff0230131a83a5502f1a83a5502e107189502d0833a5502c0c83a5502b02300a12500950272400ff0251140211120251101a8304833a4a012a114f1a8304833a4a012a114e1074aa112d08312a112c02110a0a012a11272f00ff0230131a83a5502f1a83a5502e107189502d0833a5502c0c83a5502b02110a12500950272400ff020a11030b0230140230131a83a5502f1a83a5502e107189502d0833a5502c0c83a5502b12500950272400ff020a12030b1a83a5502f1a83a5502e107189502d0833a5502c0c83a5502b12500950271e00ff1a838c4a2f1a838c4a2e1072804a2d0833952a2c0c120c4a2b012a071c00ff23259824332305086432272598243123259824301a838c4a4c232598244f1a838c4a4c232598244e107188054c232598244d2518292500867418244b125008642a0a741824290e500864280064070e5009498467259824435800ff2518292500867418245423259824332305086432209508643123259824301a838c4a4c232598244f1a838c4a4c232598244e107188054c232598244d2518292500867418244b125008642a0a741824290e500864280064075800ff0251140251101a83048339402526114f1a83048339402526114e1072a6112d08312a112c0e312a112806252611270402a611233300ff02090a030a0232130272110232101a83048339402542324f1a83048339402542324e106090672804a4c2324d081320e3100a9542324c0c120ce500949846724b0e54c2322806254232270e54c232234a00ff02301303111253a0cb30050c1a83048339402526114f1a83048339402526114e1072a6112d08312a112c02110a0211090e312a112806252611270402a611233300ff1a8395302f1a8395302e107189502d083395302c0c8395302b01300a0150090e3129302806201530270e500950232e00ff1a838c4a2f1a838c4a2e107189492d083100a92c0c120c4a2b0e3100a92800a907004a032400ff02531402931212a84a93311a83048339402542534f1a83048339402542534e01060d081320e3100a9542534c14219026290e54c2532801060704029d06233e00ff25050864342295086433209508643212500864311a8395319d250508644f1a8395319d250508644e0c8395319d250508644b0a741824290e5008642800640704a84a938a4a741824434900ff1253a0cb31050c1a83048339402526124f1a83048339402526124e1072a6122d08312a122c0212090e312a122806252612270402a612233000ff0130111a8395302f1a8395302e107189502d083395302c0c8395302b0150090e3129302806201530270e500950232e00ff02121303131a8395312f1a8395312e107189512d083395312c0c8395312b01310a0e3129312806201531270e500951232b00ff01711420
              else
                if index < 66 then
                  0x050ce83313050ce83201a80e0d0920a1902631142190263001060d0a7190262904029d06231700ff0130121a8395302f1a8395302e107189502d083395302c0c8395302b0a718950290e500950280150032900ff20a18805311a838d502f1a838d502e107188052d083508052c0c120ce52b00e50800e5032400ff2435080533184188053118418805301a83048c84643508054f1a83048c84643508054e107188052d20a188052c0c120ce52b00e50800e5033800ff25161026342516102633230610263220a190263114219026301a8394021aa11610264f1a8394021aa11610264e01060d20a190262c0a7190262915061026233f00ff0191101a83048339402541914f1a83048339402541914e106091912d02110c0c1232112b0a719191290e354191282e00ff01a80e030912e6a0e50095061026542306102633230610263220a190263114219026301ae494025418419d064f01060d20a190262c0a7190262915061026233a00ff01ae0f030f2305080533230508053220a18805311841880530107188052d20a188052c0c120ce52b00e50800e5032900ff1a838d502f1a838d502e107189502d0c120d502b0a718950290e500950280150032100ff02301318418950311a838d502f1a838d502e107189502d02300c0c120d502b0a718950290e500950280150032c00ff1433a1ae3001ae0f080f2505080534230508053320a188053220a1880531107188052d083508052c0c120ce52b00e50800e5032900ff0230131a838d502f1a838d502e107189502d08312a112c0c120d502b0a718950290e500950280150032900ff20a10c8c31050d0230140230131a838d502f1a838d502e107189502d0c120d502b0a718950290e500950280150032700ff20a10c8c32050d1a838d502f1a838d502e107189502d0c120d502b0a718950290e500950280150032100ff083100a92c050a1a838c4a2f1a838c4a2e1072804a2d0c120c4a2b0c120c4a28004a031c00ff184189503318418950320130111a8395302f1a8395302e083395302c0c8395302b0a718950290150080e500950232e00ff18419ca93318419ca93212538c4a311a838c4a2f1a838c4a2e083100a92c0c120c4a2b0e3100a928004a032b00ff125008643112500864301a8508642f1a8508642e0c8508642b0a741824290e5008642804a41824232800ff12538c8c3212538c8c311483048c301a83048c2f1a83048c2e0c838c8c2b0a010c8c290e312a0c28008c032b00ff083100a92c050a1840990a341840990a3312538c4a3212538c4a311a838c4a2f1a838c4a2e0c120c4a2b0c120c4a28004a032b00ff125008643212500864311a8508642f1a8508642e0c8508642b0a741824290e5008642804a41824232800ff1a8508052f1a8508052e081320e52c0c8508052b00
                else
                  0x99702f184099702d01f00c0c1231f02b043231f02a0a741970290c1231f02806409970270e86b1f0233100ff1660918f321ec204cb311ac204cb2e018f0d0833a0cb2c043204cb2a0a71918f2900cb081060918f2708c6a0cb232e00ff1cd419733405141cd41ca93416641ca9330a0a1ec204cb311ec204cb3018d720cb2f0833a0cb2c043204cb2a00cb0808c6a0cb232100ff016e13016e121ec6a0e5008640996e511ec6a0e5008640996e501840996e2f1840996e2d01ae0c0c1231ae2b0433a1ae2a0a74196e2901ae080640996e27081321ae234300ff01f01103111660918e331660918e3201ae0c0c1231ae2b0433a1ae2a0a71918e2901ae081060918e27081321ae232900ff1cd4197334051401cd141660918d33080e1cd41ca93416641ca93318419ca92d0f0a1cd6106734166090673301070d00a70910081ec204cb311ec204cb3020e6a0cb2f1ac204cb2e0833a0cb2c043204cb2a00cb0808c6a0cb232600ff01f011031101ec10030d1ec204cb300833a0cb2c0a0c1ec204c83001a80c00c80b0b091660918d331660918d32018d0f04029d0d2a0a71918d29010d0704029d0d231f00ff01f011031101ec1001ac0e060d1ec204c83001a80e01a80c0b0918419d062f01060d04029d062a0a7190262901060704029d06231a00ff01ac0e0c838c8c2b0433a1ac2a0a010c8c2901ac080a010c8c27008c031d00ff04029c642a0a741824290e5008642800640704029d0d231700ff0230131a8395302f1a8395302e1071a9302d083395302c0c8395302b0230090e3129302814201530232900ff0251140211120251101a83048339402526114f1a83048339402526114e1072a6112d083526112c0211090e352611280402a611233400ff0230131a8395302f1a8395302e1071a9302d083395302c0c8395302b0211090e3129302814201530232900ff020911030a0230140230131a8395302f1a8395302e1071a9302d083395302c0c8395302b0e3129302814201530232900ff020912030a1a8395302f1a8395302e1071a9302d083395302c0c8395302b0e3129302814201530232300ff1a838d492f1a838d492e107189492d083100a92c0c120d492b0e3100a9280149032100ff1a838c4a2f1a838c4a2e107188052d083508052c0c120ce52b00e50800e5031f00ff23050864342305086433125008643220929c643112500864301a8598242f1a8598242e0a7418242900cb080e859824233000ff23359824342305086433125008643220929c643113259824301a838d4201532598244f1a838d4201532598244e1072804354132598244d24929c642b0a741824290e5008642804a8466b924a741824435000ff02331403142305080538c81321ae531253a1ae3201ae0f120f23050c8c3312538c8c321a83048c2e0f0d23
        else
          if index < 72 then
            if index < 69 then
              if index < 68 then
                0xb1cf270e86b1cf232b00ff1ee6a0cb311ee6a0cb301cc204cb2f0833a0cb2c043204cb2a0a71918b2900cb081060918b2708c6a0cb232b00ff020f14166435cf33166435cf32020f0e0c1231cf2b043231cf2a0a7435cf290c1231cf28064635cf270e86b1cf232e00ff020f14166435cf33166435cf3201f00e01cf0d01cf0c0c1231cf2b043231cf2a0a7435cf290c1231cf28064635cf270e86b1cf233400ff01ee11030f166435cf33166435cf3201cf0d01cf0c0c1231cf2b043231cf2a0a7435cf290c1231cf28064635cf270e86b1cf232e00ff1ee61026311ee61026301cd610262f18419d062e01060d04029d062a0a719026291ae610262801060704029d06232e00ff018e0d01ae0c0c1231ae2b0433a1ae2a0a71918e2901ae081060918e27081321ae232200ff0c838c8c2b0433a1ac2a0a010c8c2901ac08010d07008c031800ff01d31403141660918f321660918f31018f0d0c1231af2b0433a1af2a0a71918f291060918f27081321af232600ff1660918d321660918d3101ed100c1231ed2b04029d0d2a0a71918d29010d0704029d0d232400ff1ed61026301af610262e01060d04029d062a0a7190262901060704029d06231f00ff1ec6a172311ec6a17230184099722f1a8395322e083395322c043395322a0a7419722901720808132172232b00ff16838c4a32050b24b320e53424b320e5331ec20ce5311ec20ce530184188052f1ac20ce52e081320e52c00e50800e5032900ff1ec204cb311ec204cb301840990b2f1ac204cb2e0833a0cb2c043204cb2a00cb0808c6a0cb232600ff24b321ae34050f1ec6a0e50086409972511ec6a0e500864099725001720c043231722a0a741972290c1231722806409972270e86b172233000ff1ec204cb311ec204cb301ac204cb2e0833a0cb2c043204cb2a0a71918b2900cb081060918b2708c6a0cb232b00ff020f131cb30483100a74358f521660918f301660918f2e018f0d08132e0f2c020f0b04029c640990d72e0f4a0a71918f290cb7358f281060918f2708132e0f234000ff01cb121ec204cb311ac204cb2e01cb0d0833a0cb2c043204cb2a0a7435cb2900cb08064635cb2708c6a0cb232c00ff1ec204cb311ec204cb30020b0f0833a0cb2c043204cb2a0a71918d2900cb08010d0708c6a0cb232700ff016e121ec6a0e5008640996e511ec6a0e5008640996e501840996e2f1840996e2d01ae0c0c1231ae2b0433a1ae2a0a74196e2901ae080640996e27081321ae234000ff1660918d321ec204cb311ec204cb30018d0f0833a0cb2c043204cb2a0a71918d2900cb08010d0708c6a0cb232c00ff2705990d341660918d321f05990d311660918d30018d0f1f05990d2c02130b04029d0d2a0a71918d290cb83d8d28010d0704029d0d233600ff01701201f0111840
              else
                0x08010b0704029d0b231f00ff16641c642d04029c642a0a741824290e500864280064070e859824231c00ff04029d062a0a7190262901060700e8031000ff01ee1418419dae3218419dae3116641dae3016641dae2f081321ae2c01ee0b04029dae2a01ae072700ff1cd3a0cb3318419dae3218419dae3116641dae300833a0cb2c043204cb2a0a76a0cb2901ae072600ff019112031218419ca931050a1cd39402341cd39402331660906230166090622f1a8394022e083394022c0c8394022b0062072600ff016f1003101840990d321840990d31081320ed2c0c120ced2b04029d0d2a0a010ced29010d072100ff16641c643016641c642f1a7418242e0c869c642b04029c642a0a741824290064072100ff1a7190262e0833b5062c04029d062a0a719026290106071700ff22f5990d3422f5990d3320f5990d321f05990d31018d0b04029d0d2a0a71918d29010d0708c5990d232900ff020f121a832e0f2e1840996f2d020f0b0432316f2a0a74196f290c12316f280640996f270e86b16f232900ff22f5b083100a7435d05422f5b083100a7435d05301f011166435d02f1a832df02e01d00d166435d02c01f00b04029c640990d62df04a0a7435d0290cb635d028064635d02708132df0234a00ff020f121cd4196f30020f0e1840996f2d016f0c0c86ba0f2b0432316f2a0a74196f290c12316f280640996f270e86b16f233100ff02301301f01102300f1a832df02e1065be302d08132df02c01f00b04029c640990d62df04a0a010ce86b08132df0491ac5be302806462df02708132df0233e00ff020f121a832df02e1840996f2d016f0c01f00b0432316f2a0a74196f290c12316f280640996f270e86b16f232c00ff22f5990d3420f5990d3320f5990d321f15990d30018d0b04029d0d2a0a71918d29010d0708c5990d232900ff20f5b083100a7435d15320f5b083100a7435d15201f110166435d12f1a832df12e01d10d166435d12c01f10b04029c640990d62df14a0a7435d1290cb635d128064635d12708132df1234a00ff0230141a832df02e1065be302d08132df02c01f00b04029c640990d62df04a0a010ce86b08132df0491ac5be302806462df02708132df0233800ff1eb321ae30050f01eb101ac204cb2e080c020f13020f121840996f2d016f0c0432316f2a0a74196f290c12316f280640996f270e86b16f232700ff1eb321ae31050f01eb111ac204cb2e080c1840996f2d016f0c0432316f2a0a74196f290c12316f280640996f270e86b16f232100ff1ac204cb2e018b0d0833a0cb2c043204cb2a0a71918b2900cb081060918b2708c6a0cb232400ff01ac0e01060d04029d062a0a7190262901ac08010607008c031900ff24b635cf3424b635cf33166435cf3201cf0c043231cf2a0a7435cf290c1231cf281065
            else
              if index < 70 then
                0x132db02c01b00b0402a5b02a01b0090e54c6502806254650270402a5b0234a00ff20d5a0c120ce5009515320d5a0c120ce50095152184189512f184189512e01310d083395312c0c8395312b043395312a0a718951290e5009512806201531270e85b531234400ff12d5a0e331050422929c623420d494023320d494023225149402301840990b6c251494024f1840990b6c251494024e168394022d083394022c0c8394022b1ab41c622916d49402280062074400ff021213031301a91018419ca92f18419ca92e16641ca92d083100a92c01a90b0e3100a92800a90708132da9232700ff012d111840996d2f1840996d2e0833952d2c0c83952d2b0433952d2a0a74196d29016d080620152d270813216d232e00ff1ab320e530184188052f184188052e081320e52c107188052b0433a16d2a00e5080640996d2700e5032900ff023314031401b011184099702f184099702e081321702c01b00b0433a1702a0a74197029064099702708132170232900ff020d121840996d2f1840996d2e0813216d2c020d0b0433a16d2a0a74196d290640996d270813216d232900ff02301301b0111841894929d065b6304f1841894929d065b6304e02300d08132db02c01b00b12742db02a1065b630272f00ff12742db03402301301b0111841880549d065b6304f1841880549d065b6304e02300d08132db02c01b00b0402a4e3204c85b6304a1065b630273900ff22d5a0c120ce5009495320d5a0c120ce500949521ab41ca9311ab41ca93018419ca92f18419ca92e16641ca92d083100a92c107189492b0e3100a92800a9070e500949234400ff0230131840996838c402a5b04f1840996838c402a5b04e02300d08132db02c0402a5b02a0e54b630281065b630270402a5b0233300ff16838c4a2d050b166090672d050822d5a0e53320d5a0e5321ab320e5311ab320e530184188052f184188052e081320e52c107188052b00e50800e5032e00ff020d121840996d2f1840996d2e0813216d2c01b00b0433a16d2a0a74196d29016d080640996d270813216d232c00ff021213031301b110184099712f184099712e081321712c01b10b0433a1712a0a74197129064099712708132171232900ff22d5a0e93420d5a0e93320d5a0e9321ab41c623018419ca92f18419ca92e083394022c0c8394022b0062072b00ff22d5a0e53420d5a0e53320d5a0e5321ab320e530184188052f184188052e081320e52c107188052b00e50800e5032e00ff01ab10030c020d13020d121840996d2f1840996d2e0813216d2c0433a16d2a0a74196d29016d080640996d270813216d232c00ff01ab11030c1840996d2f1840996d2e0813216d2c0433a16d2a0a74196d29016d080640996d270813216d232600ff1840990b2f1840990b2e0833a0cb2c043204cb2a00cb
              else
                if index < 71 then
                  0x35d028064635d02708c6ba30232f00ff020e1201ae0f01d00d01ae0c0c1231ae2b043231ae2a0a010ce859824635d0490c1231ae281065b1ae270e85b1ae232f00ff22e6b08132d07188055420e6b08132d07188055320e6b08132d07188055201d1101ac20ce52f1ac20ce52e01d10d081320e52c184188052b04029c640990b635d14a00e508064635d12700e5034d00ff021213031301d11001b10f01d10d0c1231b12b043231b12a0a010ce859824635d1490c1231b1281065b1b1270e85b1b1232c00ff01ac0f030d1ac204cb2f0833a0cb2c0a0c02111302111201d11001d10d04029c640990b635d14a0a010ce859824635d1490cb635d128064635d12708c6ba11232f00ff01cd10030e1cd610265a0e3100a95018419ca92d0f0a020e13020e1201ae0f01ae0c0c1231ae2b043231ae2a0c1231ae281065b1ae270e85b1ae232500ff01cd11030e1cd610265a0e3100a95118419ca92d0f0a01ae0f01ae0c0c1231ae2b043231ae2a0c1231ae281065b1ae270e85b1ae231f00ff01ac0f030d1ac20c4a2f16838c4a2c0a0b018d0b0a71918d291660918d281060918d2708132d8d231700ff0c838c8c2b0433a16c2a0a010c8c29016c0810b3048c27008c031a00ff04029c642a0a7418242900cb080064070e859824231500ff1cc20c4a321cc20c4a311ab41d2a301ab41d2a2f18419d2a2e1072804a2b012a072100ff1cc20ce9321cc20ce9311ab61062301ab610622f18b41c622e0c8394022b0062072100ff26939402341cc204cb41c6201533521cc204cb41c6201533511ab61062301ab610622f18b41c622e0c8394022b0062073000ff1cc20ce9321cc20ce9311ab41ca9301ab41ca92f18419ca92e18419ca92b00a9072100ff26a4940219d060918e541421918e331ab320e54cd421918e501ab320e54cd421918e4f018e0b269280433a1660918e4a1421918e291060918e2708132d8e233f00ff1cc5a0c120ce500949521cc5a0c120ce500949511ab41ca9301ab41ca92f18419ca92e18419ca92b00a9070e500949233000ff1253a0cb6be2e61062541253a0cb6be2e61062531d17b5683048339402521ab61062301ab610622f18b41c622e0c8394022b0a74196d83e2e610624900620708c745f06acc839402434900ff01d11203121cc204cb3101ab10080c1253a16d341253a16d331840996d2e0433a16d2a0a74196d290640996d270813216d232300ff1cc20ce5321cc20ce5311ab320e5301ab320e52f184188052e184188052b00e5032100ff1ab3048c301ab3048c2f0c838c8c2b0433a16c2a0a010c8c2910b3048c27008c032100ff018b0e043204cb2a0a71918b29010b0704029d0b231500ff22a10c8132d072a5b0520250111840996838c402a5b04f1840996838c402a5b04e1683048339402546504d08
                else
                  0xaf0c043231af2a0a010ce859824639af490c1231af281065b1af270e85b1af232a00ff0211130312022f1001af0c043231af2a0a010ce859824639af490c1231af281065b1af270e85b1af232400ff20e610623420e61062331ed61062321ed61062311cd61062301ae610622f083394022c0062072600ff20e6b08132d07188055420e6b08132d0718805531ed7308132d0718805521ed7308132d0718805511cc20ce5301ac20ce52f081320e52c00e50800e5033d00ff01f112031201ae0f01ae0c043231ae2a0a71918e291660918e281060918e2708132d8e231f00ff01cd1001cd0c043231cd2a0a71918d291660918d281060918d2708132d8d231f00ff22f6b16830483394025420e6b16830483394025320e6b1683048339402521ed61062311cd61062301cd610622f1ed610622e18b41c622d083394022c0c8394022b0062074400ff22f7358b41824188055420e7b58b41824188055322f7358b4182418805522507358b4182418805512517b58b4182418805501ac20ce52f1ac20ce52e184188052d081320e52c184188052b00e50800e5035100ff021213031301cf1001af0e01cf0d01af0c0c1231af2b043231af2a0a010ce859824635cf490c1231af281065b1af270e85b1af232f00ff01ee1101ae0f01ee0d01ae0c0c1231ae2b043231ae2a0a010ce859824635ee490c1231ae281065b1ae270e85b1ae232f00ff01cd1001ae0c018d0b043231ae2a0a71918d291660918d281060918d2708132d8d232200ff1250086742cc1231ae53020e121250086742cc1231ae5001ae0f1840996838c402a60e4d01ae0c0c1231ae2b043231ae2a020e090c1231ae281065b1ae270e85b1ae234300ff20e6b08132d07188055201d0111ac20ce52f1ac20ce52e01d00d081320e52c184188052b04029c640990b635d04a00e508064635d02700e5033900ff023314031401d01101b00f01d00d0c1231b02b043231b02a0a010ce859824635d0490c1231b0281065b1b0270e85b1b0232c00ff020e1201ae0f020e0d0c1231ae2b043231ae2a0a010ce8598246360e490c1231ae281065b1ae270e85b1ae232c00ff24b320e5342307358b4182418805532125a0e53124b320e5301ac20ce52f1ac20ce52e184188052d184188052b043231ae8c24b320e54a1065ca1173584188054700e5034400ff24c6ba113401d1101ac941d12f02110e04029c640990b635d14a0a010ce859824635d1490cb635d128064635d12708c941d1233300ff24f6ba113402111201d11002110e01d10d1af941d12c18d7ca112b04029c640990b635d14a0a010ce859824635d1490cb635d128064635d12708c6ba11233e00ff01ac0f030d1ac204cb2f0833a0cb2c0a0c02301301d01102300e01d00d04029c640990b635d04a0a010ce859824635d0490cb6
          else
            if index < 74 then
              if index < 73 then
                0x6e30016e0f012e0d0833952e2c0c83952e2b0433952e2a0a74196e291420152e280620152e270e85352e233800ff01a91218419ca93118419ca93016641ca92f14219ca92d083100a92c01a90a00cb0800a90704a41ca9232a00ff18419ca93118419ca93016641ca92f16641ca92e083100a92c01c90b0e3100a92800a907004a032700ff1aa41972331840997231184099723001720f01720e01320d083395322c0c8395322b043395322a0a74197229142015322806201532270e853532233b00ff01a91318419ca93118419ca93016641ca92f16641ca92e14219ca92d083100a92c01a90a0e3100a92800a90704a41ca9233100ff12538c4a3218419ca93118419ca93016641ca92f16641ca92e083100a92c0c120c4a2b0e3100a92800a907004a032e00ff012e121840996e311840996e30016e0f1420152e2d0833952e2c0c83952e2b0433952e2a0a74196e291420152e280620152e2704a4196e233800ff1253a0cb3218419ca93118419ca93016641ca92f14219ca92d083100a92c043204cb2a00cb0800a90704a41ca9232e00ff02491418419ca93118419ca93016641ca92f16641ca92e14219ca92d083100a92c02490a00a90704a41ca9232c00ff02491418419ca93118419ca93016641ca92f16641ca92e14219ca92d083100a92c02490b0e3100a92800a90704a41ca9233100ff02491418419ca93118419ca93016641ca92f16641ca92e14219ca92d083100a92c0c8395322b043395322a0e3100a92800a90704a41ca9233800ff1253a0cb33050c12538c4a330c120c4a2b0a0b18419ca93118419ca93016641ca92f16641ca92e14219ca92d083100a92c0e3100a92800a90704a41ca9232b00ff016e0f030f166090672e050818418805311841880530081320e52c0c8508052b107188052a00e50800e5031f00ff16641c642f16641c642e0c8508642b04029c642a0a741824290e5008642800640704a41824232600ff142190262d083129062c01060a0a71902629142190262801060704029d06231f00ff083394022c00c80b0a010ce82900620700e8031300ff01ed12030e1ed610265a0e3100a9521ca100a92d0f0a20e508053a0c1231af5420e508053a0c1231af531ca100a742cc1231af5001af0e01af0c0c1231af2b043231af2a0c1231af281065b1af270e85b1af233d00ff1ed62cc120ce50094e521ed62cc120ce50094e5101ae0f1841894e2d01ae0c1841894e2b043231ae2a0a71894e290e50094e281065b1ae270e50094e233d00ff01cd101421918d2e083129cd2c018d0b01cd0a0a71918d291660918d281060918d2708132d8d232700ff24f6b1d03402301224f6b1d03102300f01d00c043231d02a0a010ce859824635d0490c1231d0281065b1d0270e85b1d0233100ff024f14024f1302701201
              else
                0x090402a5cd231d00ff01a91116641ca93016641ca92f083100a92c0c819ca92b04341ca92a1c00ff1c950d8b341c950d8b331a950d8b321a950d8b31143204cb29018b031c00ff1c950864341c950864331a950864321a9508643116641c643016641c642f14341824292300ff01a91201a91116641ca93016641ca92f083100a92c0c819ca92b0149031d00ff1a92804a321a92804a3116640c4a3016640c4a2f12538c4a2e12538c4a2d0813206a2c0c120c4a2b0a740c4a29004a033000ff01491301a91201a91116641ca93016641ca92f083100a92c0c819ca92b0e500949232200ff1420152d341420152d3316640dcd3016640dcd2f0833952d2c0c83952d2b0433952d2a01cd032600ff14219ca93414219ca93301a91201a91116641ca93016641ca92f083100a92c0c819ca92b04341ca92a2900ff1a929c62321a929c62311660906230166090622f1253a0622e1253a0622d083394022c0c8394022b2800ff16641ca93016641ca92f083100a92c0c819ca92b04341ca92a1900ff12538d062e12538d062d04029d062a0a719026290106031700ff081320e52c0c8188052b00e5030d00ff023013166091902f166091902e01900d02300c0c8535902b106091902a0a71919029142191902810609190270e853590233100ff025114021112025110166090672804a6b2114f166090672804a6b2114e02110c0c1232112b043232112a0a7418241894d64251490c1232112810a6b2112704a6b211234300ff023013166091902f166091902e01900d02110c0c8535902b106091902a0a71919029142191902810609190270e853590233100ff020c11030d023014023013166091902f166091902e01900d0c8535902b106091902a0a71919029142191902810609190270e853590233100ff020c12030d166091902f166091902e01900d0c8535902b106091902a0a71919029142191902810609190270e853590232b00ff166429ac2f166429ac2e1483048c2d0c838c8c2b01ac0a0a010c8c290e3129ac280a010c8c27008c032900ff01901103111840996f30051024d520cb3424d520cb331a93a0cb321253a0cb2d0833a0cb2c043204cb2a062520cb272300ff18419d2d3118419d2d3016641d2d2f16641d2d2e0833952d2c0c83952d2b0433952d2a012d072600ff18419ca93118419ca93016641ca92f16641ca92e083100a92c0c120ce92b00a9072100ff18419d323118419d323016641d322f16641d322e01520d083395322c0c8395322b043395322a0132072900ff18419d323118419d323016641d322f16641d322e142015322d083395322c0c8395322b043395322a0132072b00ff18419ca93118419ca93016641ca92f16641ca92e14219ca92d083100a92c0c120ce92b00a9072600ff1aa4196e321840996e31184099
            else
              if index < 75 then
                0x5016c20d522f125009522e125009522d16640d522c184189522b0a718952290152033500ff1eb6106a311eb6106a3016c20c4a2f12538c4a2e12538c4a2d16640c4a2c0c120c4a2b0a740c4a29004a032b00ff24a100a93424a100a9330149121eb6102640ce500949511eb6102640ce5009495016641ca92f083100a92c18419ca92b0e500949233500ff1eb6102641c620152a511eb6102641c620152a5016c20c4a2f012a0e012a0d16640c4a2c0c120c4a2b0a740c4a29004a033100ff24a100a93414219ca93314219ca9321f0928432316641ca95124a100a93016641ca92f083100a92c18419ca92b04341ca92a1060918b7c24a100a9433c00ff024a141eb6102640ce500952511eb6102640ce5009525016c20c4a2f12538c4a2e12538c4a2d16640c4a2c0c120c4a2b0a740c4a29004a033800ff142014e34182462df05301f0110d1116c20c4a2f12538c4a2e12538c4a2d16640c4a2c0c120c4a2b0a740c4a29004a032100ff1eb61062311eb6106230166090622f1253a0622e1253a0622d083394022c0c8394022b2300ff1253a0cb2e1253a0cb2d0833a0cb2c043204cb2a0a71a0cb291060918b231e00ff1420152e321420152e3116640dae3016640dae2f0833952e2c0c83952e2b0433952e2a01ae0901ae032900ff14219ca93214219ca93116641ca93016641ca92f083100a92c0c819ca92b04341ca92a01a9032600ff1660906230166090622f1a3394022e083394022c0c8394022b1a339402291ae49402232300ff1420152d341c929c6d331c929c6d321660906d301660906d2f012d0e0813206d2c0c83952d2b0a01286d291420152d233000ff1c929c62331c929c62321a339402311660906230166090622f1253a0622e083394022c0c8394022b1a339402292d00ff01a91116641ca93016641ca92f083100a92c0c819ca92b04341ca92a01a9031f00ff1420152d331420152d3216640dcd3016640dcd2f0833952d2c0c83952d2b0433952d2a01cd0901cd032900ff1ae49402311660906230166090622f1c3394022d083394022c0c8394022b1c339402291cd49402232800ff143418243422f59824331c929c64321a929c643116641c643016641c642f125008642e22f598242d1f16b92500943418244b0a741824293700ff22d49402331cd49402321ae4940231166090623022d494022f1a929c622e1c929c622d083394022c0c8394022b1cd8bd660906839402493700ff023314031401ae111660906839402525ae501660906839402525ae4f0833952e2c0c83952e2b01ae091420152e232900ff22d494023422d49402331cd49402321ae49402311660906230166090622f1a929c622e1c929c622d083394022c0c8394022b3200ff016f10031001cd12012d0e0833952d2c0c83952d2b0433952d2a01cd
              else
                if index < 76 then
                  0x1060918b232800ff0230131a9508053a064099704f1a9508053a064099704e12a1b1702d02300b143419702918409970232900ff020b121a950d8b2f1a950d8b2e12a1a0cb2d143204cb29018b031a00ff020b13020b121a950d8b2f1a950d8b2e12a1a0cb2d143204cb29018b031d00ff1a950d8b2f1a950d8b2e12a1a0cb2d143204cb29018b031700ff16640d923116640d92301a950d922f1a950d922e12a10d922d0c120d922b0a010d92290192032600ff1660906c311660906c301a95086c2f1a95086c2e1250086c2d0c838c8c2b0a01286c29008c032600ff24c204cb3424c204cb33018b121a95080538d060918b4f1a95080538d060918b4e12a1a0cb2d143204cb291060918b233000ff016c11016c101a950c8c2f1a950c8c2e12a10c8c2d0c838c8c2b0a010c8c29008c032200ff024c1416640c8c3116640c8c301a950c8c2f1a950c8c2e12a10c8c2d0c838c8c2b0a010c8c29008c032900ff16640c8c3116640c8c301a950c8c2f1a950c8c2e12a10c8c2d0c838c8c2b0a010c8c29008c032600ff16641c643116641c64301a9508642f1a9508642e125008642d14341824291e00ff1a950d062f1a950d062e12a190262d14219026290106031700ff20a4940219d060918b5220a4940219d060918b511421a0cb301a95080538d060918b4f1a95080538d060918b4e1253a0cb2d0833a0cb2c043204cb2a1421a0cb291060918b234600ff20a10d8b3220a10d8b311421a0cb301a9508053a06c204cb4f1a9508053a06c204cb4e1253a0cb2d043204cb2a1421a0cb29018b033500ff016c14016c1320a10c8c321a9508053a0640996c4f1a9508053a0640996c4e12a10c8c2d0c838c8c2b12538c8c2a015009008c033400ff021112031220a494e331050416641c643416641c643314929c64301a9508642f1a9508642e125008642d043418242a0a741824292800ff20a10d063220a10d063114219026301a929d062f1a929d062e12a10d062d12538d062a14219026290106032b00ff1a92804a2f1a92804a2e012a0d0833952a2c0c120c4a2b0a740c4a29004a031f00ff01a90f01a90e1253a0622d083394022c0c8394022b1500ff083100a92c0c819ca92b04341ca92a0e500949231400ff01cd131eb6102641c620152d511eb6102641c620152d5016c204c838d420152d4f0833952d2c0c83952d2b01cd091420152d233300ff01a9121eb6102641c6a100a9511eb6102641c6a100a95016641ca92f083100a92c18419ca92b0149032900ff01a91301a9121eb6102641c6a100a9511eb6102641c6a100a95016641ca92f083100a92c18419ca92b0149032c00ff1eb6102641c6a100a9511eb6102641c6a100a95016641ca92f083100a92c18419ca92b0149032600ff1eb6102640ce500952511eb6102640ce500952
                else
                  0xff01cd1320b6102641c620152d5220b6102641c620152d5116c204c838d420152d500833952d2c0c83952d2b01cd091420152d233300ff20b6102640c402a5ae5220b6102640c402a5ae5116c204c838c402a5ae5001ae0f01ee0d083525ae2c184099071a8402a5ae4b01ae090402a5ae233b00ff01a90e030a01cd1401cd1320b6102641c620152d5220b6102641c620152d5116c204c838d420152d500833952d2c0c83952d2b1420152d233300ff01a90f030a20b6102641c620152d5220b6102641c620152d5116c204c838d420152d500833952d2c0c83952d2b1420152d232d00ff1a95080538d060918b4f1a95080538d060918b4e12a1a0cb2d0833a0cb2c143204cb29
  else 0

end W402.WitnessBytes.Diagram2139

/- Complete finite rooted certificate for marked diagram 2139. -/
namespace W402.Seeded.Witness2139
open W402.GrowthProgram W402.ConcreteMemo W402.MemoProof

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def root : Board := ⟨13, 0x1000010000004000080000400000a000902000a040100a0002500040900014000024⟩

def edges : List (Nat × Nat) := [(2, 0), (3, 2), (4, 1), (4, 3), (5, 0), (6, 1), (7, 3), (7, 5), (8, 6), (9, 5), (10, 2), (11, 6), (12, 4)]

def pivotWord (index : Nat) : Nat :=
  if index = 0 then 0x0309e95229202c4041b24da69b44a4309801888038b21124924105b60160a6db4154a930140548361b6c5add500aa8215286c48dd62602455514926db6ab6f94492f49516d4954ab9b44a3924900020060168b6dcce64492484cb2406dc46d2016ec68b8016d186105245918d69e2d100169804006540a95400b32280204a1420f54db30951129907000db0a66484aa2801379821b6de06249236f30911114885494390c8c248852182c9010b48b57cb2931004a4a0db6fd24989321b22c310a6b800e062d0244a107aa6d984a8894c838006d85332425514009b58e0b2c828a25baa1ac4610c04ec124901305b6da08924525b69705aa8adb6ebc3338e6dd40920b6200d70e96c34522835c34d76c401a48c85b581b0441e790bb6e125ca9061442aa11b64624d151d8a1002250cc9347b366736c931921a0633f886da8a4aa64557054c6d0015b65b6803022b805ac9668641009ad1a402d4b0958189518bda1a063a420d21e071c940496606eb6d81086de0db81a61a4590550da0de75940376b8d28d881c8415932324610cb30ed6d271a6da7316fc9332a64c88d172b81196e8aaad3b4dc6ea956ca7ae184fa2486830c6eb465d2d345cada4b176189f800461be27feea830c6eb465d2b0f1b2423128ab0c22b59e24a29abada62598c1bc788fd2704100054040415e436e305c5655d2b2f4113915d55df8d231a3e4728a7d4bc4fe22787568 else 0

def guides : W402.WitnessTree.Guides :=
  W402.WitnessBytes.lookup W402.WitnessBytes.Diagram2139.offsetsWord W402.WitnessBytes.Diagram2139.dataWord

theorem checked : (W402.WitnessTree.program guides pivotWord).check
    11 root 1434 4164 = true := by
  decide +kernel

end W402.Seeded.Witness2139

/- The registered positive list realization supplies every edge of the initial marked board. -/
namespace W402.Seeded.Witness2139
open W402.GrowthProgram W402.ConcreteMemo
open SimpleGraph

private theorem edge_coverage : ∀ i j : Fin 22, adjacent root i.val j.val = true →
    i.val < root.size ∧ j.val < root.size ∧
      ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges) := by
  decide +kernel

private theorem root_stable : Stable root := by
  have symmetric : ∀ i j : Fin 22, adjacent root i.val j.val = true →
      adjacent root j.val i.val = true := by decide +kernel
  exact ⟨by decide, fun i j hi hj edge => symmetric ⟨i, hi⟩ ⟨j, hj⟩ edge⟩

theorem excludes {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b)
    (xs : List V) (length : xs.length = 13) (distinct : xs.Nodup)
    (marks : xs.take 2 = [a, b])
    (positive : ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) : False := by
  exact W402.WitnessTree.check_impossible world apart guides pivotWord
    11 root 1434 4164 root_stable checked
    (W402.Seeded.placement_of_list root edges (by decide) (by decide)
      edge_coverage xs length distinct marks positive)

end W402.Seeded.Witness2139

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro V _ G _ a b _reachable distance cap floor ordinary atA atB near independent _excluded0 actual
  obtain ⟨xs, length, distinct, marks, positive⟩ := actual
  by_contra absent
  have apart : ¬ G.Adj a b := by
    intro edge
    have one : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr edge
    omega
  have world : W402.GrowthProgram.World G a b true := {
    cap := cap
    floor := floor
    ordinary := ordinary
    atA := atA
    atB := atB
    near := fun v edge => (near v edge).le
    independent := fun _ u v hu hv edge => independent u v edge hu hv
    free := fun exponent lower contained => absent ⟨exponent, lower, contained⟩
  }
  exact W402.Seeded.Witness2139.excludes world apart xs length distinct marks positive
