import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.ByContra

/-! A complete marked graph certificate at distance four. -/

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

def pruneRows (rows : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, targets => eraseTarget targets v
  | depth+1, v, used, targets =>
    let choices := withoutBits (rows depth v) used
    if depth = 0 then withoutBits targets choices else
      scanRow (fun w pending => pruneRows rows depth w (used ||| 2^w) pending) 22 choices targets

theorem pruneRows_removed (rows : Nat → Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ d u v, (rows d u).testBit v = true → v ∈ neighbors u)
    (depth start used targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneRows rows depth start used targets).testBit last = false) :
    (endpoints neighbors depth start used).testBit last = true := by
  induction depth generalizing start used targets with
  | zero =>
    have same := eraseTarget_removed targets start last present removed
    subst last
    exact Nat.testBit_two_pow_self
  | succ depth ih =>
    let choices := withoutBits (rows depth start) used
    have available (w : Nat) (hit : choices.testBit w = true) :
        w ∈ neighbors start ∧ used.testBit w = false := by
      change (withoutBits (rows depth start) used).testBit w = true at hit
      rw [withoutBits_bit] at hit
      have pair := Bool.and_eq_true_iff.mp hit
      have fresh : used.testBit w = false := by
        cases bit : used.testBit w with
        | false => rfl
        | true =>
          have no := pair.2
          rw [bit] at no
          cases no
      exact ⟨edge depth start w pair.1, fresh⟩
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

/-- Each 21-bit field lists the vertices that the guide permits at one remaining depth. -/
def layerMask (code depth : Nat) : Nat :=
  (code >>> (21 * depth)) &&& 0x1fffff

abbrev PhaseCodes := Nat → Nat
abbrev Guide := Nat → PhaseCodes

def scanPhase (rows : Nat → Nat) (code depth start targets : Nat) : Nat :=
  let mask := layerMask code 0
  let selected := targets &&& mask
  if selected = 0 then targets else
    withoutBits targets mask |||
      pruneRows (fun d v => rows v &&& layerMask code d) depth start (2^start) selected

theorem scanPhase_removed (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (code depth start targets last : Nat) (present : targets.testBit last = true)
    (removed : (scanPhase rows code depth start targets).testBit last = false) :
    (endpoints neighbors depth start (2^start)).testBit last = true := by
  let mask := layerMask code 0
  let selected := targets &&& mask
  let filtered := fun d v => rows v &&& layerMask code d
  let result := pruneRows filtered depth start (2^start) selected
  change (if selected = 0 then targets else withoutBits targets mask ||| result).testBit last = false at removed
  by_cases empty : selected = 0
  · rw [if_pos empty, present] at removed
    cases removed
  · rw [if_neg empty, Nat.testBit_or, withoutBits_bit, present, Bool.true_and] at removed
    cases active : mask.testBit last with
    | false => simp [active] at removed
    | true =>
      have before : selected.testBit last = true := by
        simp [selected, Nat.testBit_and, present, active]
      have after : result.testBit last = false := by simpa [active] using removed
      have subset (d u v : Nat) (hit : (filtered d u).testBit v = true) : v ∈ neighbors u := by
        change (rows u &&& layerMask code d).testBit v = true at hit
        rw [Nat.testBit_and] at hit
        exact edge u v (Bool.and_eq_true_iff.mp hit).1
      exact pruneRows_removed filtered neighbors subset depth start (2^start) selected last before after

def pruneRowCycles (codes : PhaseCodes) (rows : Nat → Nat) (start targets : Nat) : Nat :=
  let first := scanPhase rows (codes 0) 3 start targets
  let second := scanPhase rows (codes 1) 7 start first
  scanPhase rows (codes 2) 15 start second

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
theorem pruneRowCycles_removed (codes : PhaseCodes) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (start targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneRowCycles codes rows start targets).testBit last = false) :
    (endpoints neighbors 3 start (2^start)).testBit last = true ∨
    (endpoints neighbors 7 start (2^start)).testBit last = true ∨
    (endpoints neighbors 15 start (2^start)).testBit last = true := by
  exact threeCuts true
    (scanPhase rows (codes 0) 3 start) (scanPhase rows (codes 1) 7 start)
    (scanPhase rows (codes 2) 15 start) targets last
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 0) 3 start t last yes no)
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 1) 7 start t last yes no)
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 2) 15 start t last yes no)
    present removed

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

def prunedLabels (minimal : Bool) (board : Board) (pivot : Nat) (guide : W402.EndpointMasks.Guide := fun _ _ => 0) : List Nat :=
  let remaining := pruneRowCycles (guide 0) (namedRowBits board)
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
    (codes : W402.EndpointMasks.PhaseCodes) (rows : Nat → Nat)
    (included : ∀ u v, (rows u).testBit v = true → v ∈ namedNeighbors board.size (matrixRow board) u)
    {pivot target targets : Nat} (inside : pivot < board.size)
    (present : targets.testBit target = true)
    (edge : G.Adj (placement.name pivot) (placement.name target)) :
    (pruneRowCycles codes rows pivot targets).testBit target = true := by
  cases kept : (pruneRowCycles codes rows pivot targets).testBit target with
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
    have hit := pruneRowCycles_removed codes rows neighbors included pivot targets target present kept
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
    (edge : G.Adj (placement.name pivot) (placement.name target)) (codes : W402.EndpointMasks.PhaseCodes := fun _ => 0) :
    (pruneRowCycles codes (namedRowBits board) pivot targets).testBit target = true :=
  placement.prune_using free codes _ (namedRowBits_subset board) inside present edge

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
      G.Adj (placement.name pivot) (placement.name target) → 2 ≤ target) (guide : W402.EndpointMasks.Guide := fun _ _ => 0) :
    ∃ pair ∈ bundles (RowClasses.groups board (prunedLabels minimal board pivot guide))
        (21-board.size) (required pivot-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let labels := prunedLabels minimal board pivot guide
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
    exact ⟨candidate, placement.prune_actual world.free inside (initialMask_member.mpr candidate) edge (guide 0)⟩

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

def guidePhase : List Nat → Nat
  | [] => 0
  | head :: _ => head + 1

def guardNamed (guide : W402.EndpointMasks.Guide) : Board → Nat → List Nat → List Nat → Bool
  | _, _, _, [] => true
  | board, pivot, past, target :: rest =>
      (past.isEmpty || (pruneRowCycles (guide (guidePhase past)) (pastRows board pivot past) pivot (2^target)).testBit target) &&
        guardNamed guide (addEdge board pivot target) pivot (target :: past) rest

def guardedChildren (minimal : Bool) (board : Board) (pivot : Nat) (guide : W402.EndpointMasks.Guide := fun _ _ => 0) : List Board :=
  let groups := RowClasses.groups board (prunedLabels minimal board pivot guide)
  let choices := bundles groups (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => guardNamed guide board pivot [] pair.1).map fun pair =>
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

theorem guardNamed_of_real (guide : W402.EndpointMasks.Guide) {minimal : Bool} (world : World G a b minimal)
    {board : Board} (bounded : Bounded board) (large : 2 ≤ board.size)
    (pivot : Nat) (inside : pivot < board.size) (old : List Nat)
    (oldInside : ∀ target ∈ old, target < board.size) (fresh : Nat)
    (room : board.size + fresh ≤ 21)
    (placement : Placement G.Adj a b (addFresh (addNamed board pivot old) pivot fresh))
    (past : List Nat) : guardNamed guide board pivot past old = true := by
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
    have kept := before.prune_using world.free (guide (guidePhase past)) (pastRows board pivot past)
      (pastRows_subset board pivot past) inside Nat.testBit_two_pow_self edge
    have tail : guardNamed guide (addEdge board pivot target) pivot (target :: past) rest = true :=
      ih (board := addEdge board pivot target) (past := target :: past)
        (addEdge_bounded bounded inside pivotBound targetBound)
        (by rw [same]; exact large) (by rw [same]; exact inside) remainingInside
        (by rw [same]; exact room) placement
    exact Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (Or.inr kept), tail⟩

theorem Placement.guarded_children {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (apart : ¬ G.Adj a b) (symmetric : Symmetric board)
    (pivot : Nat) (inside : pivot < board.size)
    (ready : pivot < 2 ∨ marksReady board = true) (guide : W402.EndpointMasks.Guide := fun _ _ => 0) :
    ∃ child ∈ guardedChildren minimal board pivot guide, Nonempty (Placement G.Adj a b child) := by
  have ordinary (target : Nat) (named : target < board.size)
      (unknown : adjacent board pivot target = false)
      (edge : G.Adj (placement.name pivot) (placement.name target)) : 2 ≤ target := by
    rcases ready with marked | full
    · exact placement.ordinary_neighbor_of_marked apart marked edge
    · exact placement.unknown_ordinary world symmetric (marksReady_all full) inside named unknown edge
  obtain ⟨pair, member, actual⟩ := placement.pruned_bundles world symmetric pivot inside ordinary guide
  obtain ⟨childPlacement⟩ := actual
  obtain ⟨capacity, labels⟩ := bundles_members
    (RowClasses.groups board (prunedLabels minimal board pivot guide)) (21-board.size)
    (required pivot-count (adjacent board pivot) board.size) pair.1 pair.2 member
  have oldInside : ∀ target ∈ pair.1, target < board.size := by
    intro target selected
    have grouped := labels target selected
    have pruned := (RowClasses.groups_perm board (prunedLabels minimal board pivot guide)).mem_iff.mp grouped
    exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1
  have small := placement.small
  have checked := guardNamed_of_real guide world placement.bounded placement.large
    pivot inside pair.1 oldInside pair.2 (by omega) childPlacement []
  refine ⟨_, ?_, ⟨childPlacement⟩⟩
  apply List.mem_map.mpr
  exact ⟨pair, List.mem_filter.mpr ⟨member, checked⟩, rfl⟩

theorem guardedChildren_preserve {guide : W402.EndpointMasks.Guide} {board : Board} {minimal : Bool} {pivot : Nat}
    (symmetric : Symmetric board) (small : board.size ≤ 21) (inside : pivot < board.size)
    {child : Board} (member : child ∈ guardedChildren minimal board pivot guide) :
    child.size ≤ 21 ∧ Symmetric child ∧ Extends board child := by
  obtain ⟨pair, filtered, rfl⟩ := List.mem_map.mp member
  have chosen := (List.mem_filter.mp filtered).1
  apply bundles_preserve board (RowClasses.groups board (prunedLabels minimal board pivot guide))
    pivot (required pivot-count (adjacent board pivot) board.size) symmetric small inside _ pair chosen
  intro target grouped
  have pruned := (RowClasses.groups_perm board (prunedLabels minimal board pivot guide)).mem_iff.mp grouped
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

def splitAt (board : Board) (pivot after : Nat) (guide : W402.EndpointMasks.Guide := fun _ _ => 0) :
    Option (Action Board (Nat → Nat) × Nat) :=
  if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
    some (.split (guardedChildren true board pivot guide), after)
  else none

def branch (word : Nat → Nat) (board : Board) (cursor : Cursor) (guide : W402.EndpointMasks.Guide := fun _ _ => 0) :
    Option (Action Board (Nat → Nat) × Nat) :=
  if highPair board then some (.split [], cursor.encode)
  else
    let choices := deficient board
    let ranked := pivotRank word cursor.pivotBit choices.length
    match choices[ranked.1]? with
    | none => none
    | some pivot => splitAt board pivot ({cursor with pivotBit := ranked.2}.encode) guide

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

def orientedDecode (plansAt : Nat → W402.EndpointMasks.Guide) (pivotWord referenceWord : Nat → Nat) (board : Board) (position offset : Nat) :
    Option (Action Board (Nat → Nat) × Nat) :=
  let cursor := Cursor.decode offset
  match varint referenceWord 10 (cursor.referenceByte + 2) with
  | none => none
  | some (delta, afterDelta) =>
      if position = cursor.previousReference + delta then
        (readReference referenceWord board.size position afterDelta).map fun earlier =>
          (.reuse earlier.source (image earlier.permutation),
            (Cursor.mk cursor.pivotBit (earlier.nextByte - 2) position).encode)
      else branch pivotWord board cursor (plansAt position)

def orientedProgram (retain : Nat → Bool) (plansAt : Nat → W402.EndpointMasks.Guide) (pivotWord referenceWord : Nat → Nat) :
    Program Board (Nat → Nat) :=
  ⟨18, retain, orientedDecode plansAt pivotWord referenceWord, sparseEither⟩

private theorem splitAt_shape {guide : W402.EndpointMasks.Guide} {board : Board} {pivot offset after : Nat}
    {children : List Board}
    (checked : splitAt board pivot offset guide = some (.split children, after)) :
    pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
      children = guardedChildren true board pivot guide := by
  unfold splitAt at checked
  split at checked
  next ready =>
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact ⟨ready.1, ready.2, equal.symm⟩
  next => cases checked

private theorem branch_shape {guide : W402.EndpointMasks.Guide} {word : Nat → Nat} {board : Board} {cursor : Cursor}
    {children : List Board} {after : Nat}
    (checked : branch word board cursor guide = some (.split children, after)) :
    (highPair board = true ∧ children = []) ∨
      ∃ pivot, pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
        children = guardedChildren true board pivot guide := by
  by_cases high : highPair board = true
  · rw [branch, if_pos high] at checked
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact Or.inl ⟨high, equal.symm⟩
  · rw [branch, if_neg high] at checked
    let choices := deficient board
    let ranked := pivotRank word cursor.pivotBit choices.length
    change (match choices[ranked.1]? with
      | none => none
      | some pivot => splitAt board pivot ({cursor with pivotBit := ranked.2}.encode) guide) =
        some (.split children, after) at checked
    cases selected : choices[ranked.1]? with
    | none => rw [selected] at checked; cases checked
    | some pivot =>
      rw [selected] at checked
      exact Or.inr ⟨pivot, splitAt_shape checked⟩

private theorem decode_split {plansAt : Nat → W402.EndpointMasks.Guide} {pivotWord referenceWord : Nat → Nat} {board : Board}
    {position offset after : Nat} {children : List Board}
    (checked : orientedDecode plansAt pivotWord referenceWord board position offset =
      some (.split children, after)) :
    branch pivotWord board (Cursor.decode offset) (plansAt position) = some (.split children, after) := by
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
          else branch pivotWord board cursor (plansAt position)) = some (.split children, after) at checked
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

theorem decode_preserved (plansAt : Nat → W402.EndpointMasks.Guide) (pivotWord referenceWord : Nat → Nat)
    (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
    (stable : Stable board)
    (checked : orientedDecode plansAt pivotWord referenceWord board position offset =
      some (.split children, after)) :
    ∀ child ∈ children, Stable child := by
  rcases branch_shape (decode_split checked) with ⟨_, rfl⟩ |
    ⟨pivot, inside, _, rfl⟩
  · intro child absent
    exact (List.not_mem_nil absent).elim
  · intro child member
    have preserved := guardedChildren_preserve stable.2 stable.1 inside member
    exact ⟨preserved.1, preserved.2.1⟩

theorem decode_covered (plansAt : Nat → W402.EndpointMasks.Guide) (world : World G a b true) (apart : ¬ G.Adj a b)
    (pivotWord referenceWord : Nat → Nat)
    (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
    (stable : Stable board)
    (checked : orientedDecode plansAt pivotWord referenceWord board position offset =
      some (.split children, after))
    (actual : Nonempty (Placement G.Adj a b board)) :
    ∃ child ∈ children, Nonempty (Placement G.Adj a b child) := by
  rcases branch_shape (decode_split checked) with ⟨closed, _⟩ |
    ⟨pivot, inside, ready, rfl⟩
  · exact (highPair_impossible world closed actual).elim
  · obtain ⟨placement⟩ := actual
    exact placement.guarded_children world apart stable.2 pivot inside ready (plansAt position)

theorem check_impossible (world : World G a b true) (apart : ¬ G.Adj a b)
    (retain : Nat → Bool) (plansAt : Nat → W402.EndpointMasks.Guide) (pivotWord referenceWord : Nat → Nat)
    (fuel : Nat) (root : Board) (nodes finalOffset : Nat) (stable : Stable root)
    (checked : (orientedProgram retain plansAt pivotWord referenceWord).check fuel root nodes finalOffset = true) :
    ¬ Nonempty (Placement G.Adj a b root) := by
  let real (board : Board) :=
    Nonempty (Placement G.Adj a b board) ∨ Nonempty (Placement G.Adj b a board)
  have covered (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
      (valid : Stable board)
      (decoded : orientedDecode plansAt pivotWord referenceWord board position offset = some (.split children, after))
      (actual : real board) : ∃ child ∈ children, real child := by
    rcases actual with forward | reverse
    · obtain ⟨child, member, placed⟩ := decode_covered plansAt world apart pivotWord referenceWord board
        position offset children after valid decoded forward
      exact ⟨child, member, Or.inl placed⟩
    · obtain ⟨child, member, placed⟩ := decode_covered plansAt (exchange_world world) (fun e => apart e.symm)
        pivotWord referenceWord board position offset children after valid decoded reverse
      exact ⟨child, member, Or.inr placed⟩
  have copied (old next : Board) (image : Nat → Nat) (ok : sparseEither old next image = true)
      (actual : real next) : real old := by
    have original := sparseEither_sound old next image ok
    rcases actual with ⟨placement⟩ | ⟨placement⟩
    · exact placement.eitherCopy image original
    · exact (placement.eitherCopy image original).symm
  have absent := (orientedProgram retain plansAt pivotWord referenceWord).check_sound_on real Stable
    (decode_preserved plansAt pivotWord referenceWord) covered copied fuel root nodes finalOffset stable checked
  exact fun actual => absent (Or.inl actual)

end W402.OrientedMemo

/- An independently verified obstruction may close a board before its usual search instruction. -/
namespace W402.MemoProof

def Program.closeWhen (p : Program α witness) (forbidden : α → Bool) : Program α witness :=
  {p with decode := fun board position offset =>
    if forbidden board then some (.split [], offset) else p.decode board position offset}

theorem Program.check_closeWhen (p : Program α witness) (forbidden : α → Bool)
    (real invariant : α → Prop)
    (rejected : ∀ board, forbidden board = true → ¬ real board)
    (preserved : ∀ board position offset children after, invariant board →
      p.decode board position offset = some (.split children, after) →
      ∀ child ∈ children, invariant child)
    (covered : ∀ board position offset children after, invariant board →
      p.decode board position offset = some (.split children, after) →
      real board → ∃ child ∈ children, real child)
    (copied : ∀ old next image, p.embeds old next image = true → real next → real old)
    (fuel : Nat) (root : α) (nodes finalOffset : Nat) (stable : invariant root)
    (checked : (p.closeWhen forbidden).check fuel root nodes finalOffset = true) : ¬ real root := by
  apply (p.closeWhen forbidden).check_sound_on real invariant _ _ copied fuel root nodes finalOffset stable checked
  · intro board position offset children after valid decoded
    cases obstruction : forbidden board with
    | false =>
      exact preserved board position offset children after valid
        (by simpa only [closeWhen, obstruction, Bool.false_eq_true, if_false] using decoded)
    | true =>
      have identity : ((Action.split [] : Action α witness), offset) = (.split children, after) :=
        Option.some.inj (by simpa only [closeWhen, obstruction, if_true] using decoded)
      have eq : [] = children := Action.split.inj (congrArg Prod.fst identity)
      intro child member
      rw [← eq] at member
      exact (List.not_mem_nil member).elim
  · intro board position offset children after valid decoded actual
    cases obstruction : forbidden board with
    | false =>
      exact covered board position offset children after valid
        (by simpa only [closeWhen, obstruction, Bool.false_eq_true, if_false] using decoded) actual
    | true => exact (rejected board obstruction actual).elim

end W402.MemoProof

/- Test the prescribed 13-vertex positive diagram on the current labels. -/
namespace W402.Seeded.Negative2467
open W402.GrowthProgram

def edges : List (Nat × Nat) := [(2, 0), (3, 2), (4, 1), (4, 3), (5, 0), (6, 1), (7, 5), (8, 6), (9, 5), (9, 7), (10, 2), (11, 6), (12, 4)]

def contains (board : Board) : Bool :=
  decide (13 ≤ board.size) && edges.all (fun e => adjacent board e.1 e.2)

end W402.Seeded.Negative2467

/- Compose independently checked visits to consecutive subtrees of a graph certificate. -/
namespace W402.MemoSegments
open W402.GrowthProgram W402.MemoProof

def boardKey (board : Board) : Nat × Nat := (board.size, board.bits)

private theorem boardKey_injective {x y : Board} (same : boardKey x = boardKey y) : x = y := by
  rcases x with ⟨nx, bx⟩
  rcases y with ⟨ny, bys⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  rfl

private theorem keys_injective {xs ys : List Board}
    (same : xs.map boardKey = ys.map boardKey) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      have headTail := List.cons.inj same
      have head := boardKey_injective headTail.1
      have tail := ih headTail.2
      rw [head, tail]

def splitMatches (action : Option (Action Board witness × Nat)) (children : List Board)
    (after : Nat) : Bool :=
  match action with
  | some (.split actual, next) => decide (actual.map boardKey = children.map boardKey ∧ next = after)
  | _ => false

theorem splitMatches_sound (action : Option (Action Board witness × Nat)) (children : List Board)
    (after : Nat) (checked : splitMatches action children after = true) :
    action = some (.split children, after) := by
  cases action with
  | none => cases checked
  | some entry =>
    rcases entry with ⟨instruction, next⟩
    cases instruction with
    | reuse source image => cases checked
    | split actual =>
      have valid : decide (actual.map boardKey = children.map boardKey ∧ next = after) = true := checked
      obtain ⟨same, rfl⟩ := of_decide_eq_true valid
      rw [keys_injective same]

def endsAt (result : Option (State α)) (position offset : Nat) : Bool :=
  match result with
  | some ⟨i, b, .empty⟩ => decide (i = position ∧ b = offset)
  | _ => false

theorem endsAt_sound (result : Option (State α)) (position offset : Nat)
    (checked : endsAt result position offset = true) :
    result = some ⟨position, offset, .empty⟩ := by
  cases result with
  | none => cases checked
  | some s =>
    rcases s with ⟨i, b, cache⟩
    cases cache with
    | empty =>
      have valid : decide (i = position ∧ b = offset) = true := checked
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true valid
      rfl
    | value v => cases checked
    | branch left right => cases checked

theorem forest_cons {walk : α → State α → Option (State α)} {board : α}
    {rest : List α} {s t u : State α}
    (first : walk board s = some t) (remaining : forest walk rest t = some u) :
    forest walk (board :: rest) s = some u := by
  rw [forest, first]
  exact remaining

theorem visit_split (p : Program α witness) (fuel : Nat) (board : α)
    (position offset after : Nat) (children : List α) (result : State α)
    (instruction : p.decode board position offset = some (.split children, after))
    (skip : p.retain position = false)
    (done : forest (p.visit fuel) children ⟨position+1, after, .empty⟩ = some result) :
    p.visit (fuel+1) board ⟨position, offset, .empty⟩ = some result := by
  rw [Program.visit, instruction]
  change Option.map (p.seal position board)
    (forest (p.visit fuel) children ⟨position+1, after, .empty⟩) = some result
  rw [done]
  change some (p.seal position board result) = some result
  simp only [Program.seal, skip, Bool.false_eq_true, if_false]

end W402.MemoSegments

/- Packed per-depth guidance for the complete marked diagram. -/
namespace W402.Seeded.LayerData

private def startWord (index : Nat) : Nat :=
  if index < 7 then (if index < 3 then (if index < 1 then 0xd300d000cf00cd00cc00cb00ca00c900c800c700c600c500c200c100bf00bd00bc00ba00b900b800b700b500b300b000ae00ad00ac00ab00a800a500a400a300a0009f009b0099009700940093009200910090008e008d008b008a008900860084008300820080007f007c007a007900780077007300720071006f006d006c006b00680066006400620061005f005c005a0059005800570056005500540053004f004e004d004b004a00490047004600440043004200410040003d003b003a0038003700350033003100310030002f002d002b002a002800270025002300210020001f001e001c001a001900180016001300120010000c0006000300010000 else (if index < 2 then 0x1a401a301a0019f019c019b019a0199019801970196019401930192018f018d018a0189018801870184018201810180017f017e017d017c017b01770176017401710170016f016a01660164016301620161015f015c015b01580157015501520150014f014e014d014c014a01490148014701450144014301410140013f013e013d013a0139013601330130012f012e012d012c012b012a0129012801260124012301220120011e011c01190117011601150114011201110110010e010c010b010a010801060105010401020101010000ff00fc00fb00f900f800f600f500f200f100ee00ed00ec00ea00e800e700e600e400e300e100e000df00de00da00d6 else 0x2630260025f025e025d025c025b025a02590258025702560255025402530251024d024c024a02490248024702450244024302420240023f023c023b0239023802370236023502340233023202310230022f022e022d022c022b022a02290226022502240223021e021c021b021a021802140213021202110210020f020d020c020b0209020802070205020401ff01fa01f701f401f301f201f101f001ed01ec01eb01ea01e901e501e401e301e301e201e101e001dd01da01d901d801d701d301d201d101d001cf01cd01cc01cb01ca01c901c701c601c401c201c101c001be01bc01bb01ba01b901b801b501b301b101af01ad01ac01aa01a901a801a701a5)) else (if index < 5 then (if index < 4 then 0x333033203310330032d032c032b032a032703260325032403210320031f031d031c031b0319031803150313031203110310030d030c030b030a030603050304030002fe02fb02f902f702f602f502f402f302f202f102ee02ec02eb02ea02e902e802e702e402e102e002df02de02dd02db02da02d902d602d402d202d102d002cf02ce02cd02cc02ca02c902c602c402c202c102c002bf02be02bd02bc02ba02b902b502b402b302b202b102b002af02aa02a502a302a202a1029f029c0299029702960295029402930292028d028b028802860284028302820281027f027e027b027a02790278027702750274027302710270026f026e0269026702650264 else 0x3e303e103e003df03de03dc03db03da03d903d703d603d403d303d203d103d003cf03ce03cb03ca03c903c703c603c503c403c103bd03bc03bb03ba03b903b703b603b503b303b203b003af03ad03ab03a903a803a703a503a403a303a0039f039e039d039b039703930390038f038e038e038e038e038d038c038b038a038603850383038203810380037f037e037d037b037903780377037603750374037303720371036d036c036b036a0369036803670365036303610360035f035e035d035b035a03590358035703550353035203510350034f034e034d034c034a0349034803470346034403420340033f033e033d033c033b033a0338033703360335) else (if index < 6 then 0x4a0049f049e049c049b049a049904980496049504940493049204910490048e048d048b04890488048604850484048304820480047f047d047b047a047904780476047304710470046f046e046c046a0468046604650464046304620461045f045e045d045c045a04580457045304510450044f044e044a044904460445044304420441043f043e043d043c043b043a043904380437043404310430042f042e042d042c042b0429042704260424042304210420041f041e041d041c041b041a04190416041204110410040e040d040c040b040a0409040604050404040304020401040003ff03f903f703f603f503f303f203f103ee03e903e803e703e603e5 else 0x4c904c904c904c804c704c504c304c204c104c004bf04be04bd04bc04bb04ba04b904b804b704b504b404b304b204b104b004ae04ad04ac04ab04aa04a804a504a404a304a204a1))) else 0

private def entryWord (index : Nat) : Nat :=
  if index < 34 then (if index < 17 then (if index < 8 then (if index < 4 then (if index < 2 then (if index < 1 then 0x509000000190018000000000000050900000018001700000000170016000001001600150000010015001400000000000013080001001400120000000000000509000000130011000000001200100000000011000f000000000000050900000010000e000000000f00000a000000000003080000000e000d000000000d000c00000000000005090000000c000b000000000b00000e0000000a00000a0000000200030800000009000a00000000000009110000000000080f0000000800000a000000070005090000000600070400000005000600000000040005090000000000040400000003000300000000020000080000000100020000000000000100 else 0x3200000d00000031002b0000060030002a00000000000005090000002f002a000000002e001e000000002d0029000000002c0028000005002b002700000000000026090000002a000004000400290025000000000000050900000028002400000000270023000000000000220f00030026002100000300250020000000000000030800000024001f000000000000030800000023001f000000000000080f00000022001e000002002100150000020020001d00000000000013080002001f000000000000000005090000001e001c000000001d001b00000000000005090000001c001b000000001b001a000000001a00000a00000009001900000000) else (if index < 3 then 0x4a00400000000049003f0000000048003e000010000000000d00000002001308000000470012000000000000050900000046003d000000004500000a00000044003c000000003200000d00000043003b00000f004200000000000000000509000e004100390000000000003a14000d00000005090000004100390000000000000509000000400038000000003f003700000c003e000000000b003d003600000a003c0035000009003b0034000008003a00330000070039003200000000000031130000003800001000000000000509000000370000000000003600300000000035002f000000000000050900000034002e0000000033002d0000000031002c else 0x520000000066000500000000650016000000006400000800000063005100000000620050000000006100000a000000600000000000005f004f000000005e004e000000005d004d0b0000005c0000080000005b004c000000005a00000a00000059000a0000160058004b000015005700000000000000004a09000000560048000014005500490000000000003a1400000000000509000000540048000000000000050900000053004700000000520046000013005100330000120050004500000000000044140000004f000010000000000005090000004e0043000000004d0042000000004c004100000000000013080011004b001200000000000005090000)) else (if index < 6 then (if index < 5 then 0x5e0f0000007e005d000000007d00000a001f007c005c0000000000005b140000007b0000080000007a005a000000000000080f0000007900490000000078003c00001e0077005900001d0076005900000000000009110000006a00000900000075005400000000000009110000006a0000090000007400540000000073005800000000720023000000000000080f0000007100000d001c0070005700001b006f001e00001a00000000100019000000080f0000006e0000040018006d0056000000000000080f0000006c001e000000000000080f0000006b005500000000000009110000006a00000900000069005400000000680053000017006700 else 0x40000009700560000000000006b13002200000000100000009600080f000000950057000000000000080f0000008900000400000094000000000000000009110000006a00000900000093000000002100920012000000000000050900000091006a00000000900069000000008f0068000000008f0067000000008e0066000000008d0012000000008c0065000000008b000a000000008a0064000000000000080f0000008900000400000088006300000000870062000000008600000d000000850062000000001a00000a00000084000a000020008300000000000000006113000000820000000000008100600000000080005a000000007f005f0000) else (if index < 7 then 0x2a00b300490000000000007b1400000000000509000000b2007a00000000b10079000000000000080f000000b0007300002900af00080000000000000509000000ae007800002800ad007700000000ac00000b002700ab000509000000aa007600002600a90075000000000000311300000000000509000000a8007300002500a7007400000000a6007300000000a5007208000000a4007100000000a300000a000000a2007000000000a1006f00002400a00012000000000000080f0000009f0000000023009e006e000000000000080f0000009d0012000000009c006d000000009b006c000000009a000a0000000000006b130000009900091100000098 else 0xcc007600000c00cb005400003300ca003500000000c900000b000000c800880000000000000509000000c700780000000000003113000800c6003300000000ac00000b00000004000509000000c500760000000000000509000000a800870000000031008600003200c4008500000000c300840000000000000509003100c2008300003000c1008000000000c0007300000000a5007208000000bf00120000000000000509000000be008200002f00bd008100002e00bc008000002d000000000c002c00bb00000000000000000509000000ba007f00000000b9007a00000000b8007e00000000b7000008002b00b6007d00000000b5007c00000000b4007100))) else (if index < 12 then (if index < 10 then (if index < 9 then 0x4200e7000800004100e600960000000000000509000000e5009500000000e4007300002800e300080000000000004414004000e2009400003f00e1009300002800e0002100003e00df003800003d00de009200000000dd00000d000000dc000008003c00db009100003b00da00900000000000008f0a000000d9000004002800d7008e000000000000380a000000d8000004002800d7000800000000ac00000b002700ab000509000000d6007600003a00d5008d00000000d4002500003900d3005400003800d2008c00003700d1008b00003600d0005400003500c6003300003400cf008a00000000ce00000b000000cc008900000000cd00000b000000 else 0xfc00000c0000005d00000b000000fb000509000000fa006d000000000000080f000000f900000d000000f800000b000000f700120000000000009c09000000f6005400005000f5005400004f00f4005400004e00f3009a0000000000000509004d00ed009600004c000000000b000000a5007208000000f2003b00004b00f1009b000000000000220f004a0000000009004900f0009a00004800ef000000000000a5007208000000ee003b000000000000311300470000000509000000ed00960000000000000509000000ec0039000000003f007000004600eb008f00000000ea009900004500e9009800000000dd00000d004400e8009800004300d70097) else (if index < 11 then 0xad000000010e00000c0000010d0005090000011300ac000000000000a8120000010b0060000059000000000c0000010d00050900000112006d0000000111009f000000011000ab000000010f00aa000000010e00000c0000010d0005090000010c00a9000000000000a8120000010b0060000058010a0006000000010900a700005701080006000056010700a600005501060006000054010500a5000000010400a4000000000000080f0000000000a30e000000fc00000c0000010300a20000000102009f00000000000005090000010100a1000000000000a00e005300fc00000c00520100009f00005100ff009e00000000fe009d00000000fd00000e0000 else 0x12e00000b0062012d00be000000000000080f0000012c00bc000000012b0000040061012a00bd000000000000080f0000012900bc00000000000005090000012800bb000000012700ba000000000000080f000001260006000000012500b900000001240012000060012300b800005f0000000012005e012200600000000121009f00005d012000b7000000000000080f0000011f00000c0000011e00b6000000011d00b500000000fc00000c000000070005090000011c00b4000000011b001200005c011a00b300005b011700b2000000011900b1000000011800b000005b011700af00000000000005090000011600ae0000000115006000005a011400)) else (if index < 14 then (if index < 13 then 0x9000001480000000000014700ce00000001460012000000014500cd000000000000080f0064000000000c0000014400000b000001430000000000014100cc000000013800c2000000014200cb000000014100ca00000001400005090000013f00c9000000013800c8000000013800c2000000013e00c7000000013d00c600000000000005090000013c00c5000000013b00c4000000013a00000d0000013800c3000000013900000d0000013800c200000001370012000000013600c1000000013500000b0000013400c0000000000000080f0000013300060000000132006000000001310000000000013000be000063012f00be000000000000bf0c00 else 0x15f00dc000000000000db12000001620000110000016100da0a000001600000040000015f00d90000000004000509000000000004040000015e00030000000004000509000000000004040000005a0076000000015d00d8000066015c00d7000065015b0067000000015a0000000000000000d6110000015900000900000158006d000000015700ce00000001560080000000015500d500000001540000000000000000d4140000015300000c000001520000040000015100d3000000014d00d200000001500000000000014f0000000000014e00b4000000014d00d1000000000000d0120000014c0000040000014b00cf000000014a00000a00000149) else (if index < 15 then 0x7d001200006b017c00eb000000000000d414006a00000000110000017b00da0a0000017a0000040000017900d900000000000005090000017800ea0000000177008600006901760000000000000000e91000000175003e000000000000e9100000017400000b0000017300720800000172002b000000017100e80000000170006f000000016f00e7000000016e00e6000000016d00e5000000000000db120000016c00e4000000016b00e3000068016a000600000000000005090000016900e2000000016800e1000067016700e000000000000005090000016600df000000016500de000000000000db12000001640000100000016100dd0a00000163000004 else (if index < 16 then 0x19c00ff000000019b00fe000000000000fd0f006f019a00fc00006e01990060000000019800fb000000019700fa000000000000f908000001960012000000019500f8000000000000f7110000019400000e0000019300f6000000019200f50000000000000509000001910003000000019000d9000000018f0000000000018e00ce000000018d00f4000000018c0012000000018b00f3000000018a00f200000001890012000000018800f1000000018700f0000000018600ec000000018500ef00000001840006000000018300bd00006d0182000600006c018100ee000000000000d414000001800000040000017f00ed000000017e00ec00000001 else 0x10914000001ba000013000001b9000011000001b800000e000001b701080000000000000509000001b600000000000000010704000001b500d900000001b4010600000001b3010500000000fc00000c000001b200000a000001b1000000000001b0010400000001af010300000001ae00dd00000001ad000000000001ac010100000001ab001200007601aa010000007501a9010100007401a8010100007301a7010000000001a6010200007201a5010100007101a4000600000001a300000b000001a201020000000000007b140070000000db12000001a1000004000001a00101000000019f010000000000000004040000019e0003000000019d00d9))))) else (if index < 25 then (if index < 21 then (if index < 19 then (if index < 18 then 0x540000000000010e13007c000000f711000001d3000008000001d2000004000001d100600000000000010e13000001d0010d0000000000000509000001cf000004000001ce00030000000004000509000001cd010c000000004500000a000001cc010b000000005a007600007b01cb000000000001ca0012000000000000f711000001c9005600007a01c80000000000000000f711000001c700000b000001c6009b00000001c5000300000001c4010a00000001c300d900007901c200000000000000000509000001c1006d00000001c0010800007801bf00550000000000000509000001be000000000001bd010800007701bc010800000001bb0055000000 else 0x4000509000001ef010c00000001d0011800000001ee011700008301ed010f00000001ec001200008201eb011600000001d0010d00000001ea000013008101e600000d000001e900000b000001e8011508000001e7001200000001e600000d000001e500000b000001e4011409000001e3000008000001e2011300000001cf000004000001e1000300000001e000bc00008001df00600000000000011209007f01de005400000001dd00000d000001dc01110b007e01db0110000000000000f71100000000000509000001da010f0000000000000509000001d9000000007d01d8008000000001d700ce00000001d6001200000001d5001200000001d400) else (if index < 20 then 0x12300008c0209012200000002080014000000020700000b00000206001308000002050012000000000000050900000054012100000000000005090000020400030000000203002300008b0202012000008a020100120000000200011c00008901ff011f00008801fe00000000000000011e09000001fd011700008701fc00cf0000000000011d1400000000000509000001fb01170000000000000509000001fa011c0000000000000509000001f9000300000001f8010f00000001f7011b00000001f6010c00000001f5005400008601f4005400008501f3011a0000000000000509000001f2010f00008401f101190000000000003113000001f000000b00 else 0x5d00000b00960227012f0000000000012e130000022600000a0000022500540000000224000004000002230003000000000200000800000222005a0000000221010b00009502200012000094021f0054000000021e0054000093021d012d000000021c012c000000021b00000a0000021a009c0900000219005400000001dc00000b000002180012000000021701210000920216012b000091021500540000900214012a00008f02130129000000021200000b00000210012408008e020f0128000000021100000b00000210001308008e020f0012000000020e0015000000020d012700008d020c0126000000020b012500000000000124080000020a)) else (if index < 23 then (if index < 22 then 0x4500000000000244000009000002430000040000024200030000a30241012f0000a202400130000000023f00000c00a1023e01340000a0023d012f00009f023c0000000000000001350c009e023b013400009d023a0003000000022a00000c0000022900000b00000239012f00000000fc00000c0000023801330000000237013200009c0236013100009b02350130000000000000f711009a000000000f000002340130000000023300120000000232012f0000000231005400000002300000140099022f00f7110000022e00f9080000022d0012000098022c0130000097022b0076000000000000f7110000022a00000c0000022900000b00000228007600 else 0x25e01430000a8025d0142000000025c0141000000000000da0a00a7025b0000000000000000da0a00a6025a00000000000000014009000002590000000000025200120000000257013f0000000258007e0000000257013e0000000256013d0000000255013c000000000000050900000254013b0000000253013a0000000252013900000002520012000000000000050900000251000300000002500067000000024f010f0000a5024e01380000000000003113000001f000000b0000024d012f000000024c0137000000024b005a000000024a00540000000000007b140000024900000b00000248012f00000002470136000000024600540000a402) else (if index < 24 then 0x27a00ed0000000279015300000002780012000000027701520000b002760151000000027501500000000274014f00000000000013080000027301390000000000014e0800000273001200000000000005090000027200030000000271014d000000027000760000af026f014c0000ae026e014b000000000000da0a00ad026d00000000ac026c0080000000026b014a0000ab026a0149000000026901480000000268000009000002670147000000010d00000900000267006d00000002660000000000026500f20000aa026401460000a9026301450000a90263000000000002620144000000026100f3000000026000000d0000025f00f200000002520012 else 0x5d0e0000029300000d00000292015c000000029100540000000290015b0000b5028f0003000000028e0155000000028d012f000000028c00120000b40000015a1200b300000159100000028b0115080000028a001200000002890003000000000001591000000288005a000000028701580000000286014d0000000285015700000002840012000000019800fb000000019700fa000000000000f90800000196001200000000000005090000028300030000000282015600000002810155000000028000ce000000027f0154000000027e0012000000027d00f3000000027c00f200000002730012000000000000441400b2000000e91000b1027b0000040000))) else (if index < 29 then (if index < 27 then (if index < 26 then 0x2ad01600000b902ac01640000000000015f10000002ab000000000002aa01680000000000016312000002a9000000000002a8016700000002a700000400bb02a601660000000000016312000002a5015d0000ba0000016312000002a4000000000002a301650000b902a201640000000000015f10000002a100000000b802a000060000b7029f000600000000000163120000029e015f100000029d0162000000029c01610000b6029b0000000000029a01600000000000015f10000002990000000000029800000c0000029700000b0000000000040400000294015e000000029600000c0000029500000b00000000000404000002940076000000000001 else 0x17e00000002cb017d00000002ca017c0000000000017b0c000002c9017a00000002c8017900000002c7000011000002c6006d00000002c5017400000002c401780000c602c3000000000002c201770000c502c101760000c402c001750000c30000015d0e000002bf000004000002be017400000002bd01730000c202bc017200000002bb00000800c102ba017100000002a401700000c002b9016f0000bf02b800000000000000010e1300be0000015f10000002b7016e0000000000010e13000002b6000009000002b5016d04000002b4016c00000002b3016b00000002b2016a0000bd02b1006d0000bc02b0000000000002af00000b000002ae01690000) else (if index < 28 then 0xd102e400060000000000003a140000000000d01200d0000000000f000002e300000b000002e2000404000002e100760000000004000009000002e0018c00000002bd018b00000002df018a000000000000441400cf02de01890000ce02dd018800000002dc018700000000000031130000000001850d00cd02db01860000000000007b1400cc0000015d0e000002da01850d000002d900000b000002d8000000000002d7018400000002d701830000cb02d601820000ca02d5017000000002d400000400c902d300060000000000003113000002d2018100000002d1018000000002d001790000c802cf017f00000002ce00000900c702cd006d00000002cc else 0x7600000002ff0189000000000000441400cf02de01890000ce02dd01880000e202f7019c0000e102fe019b0000e002fd019a0000cf02fc01990000df02fb00060000de02fa01980000dd02f90197000000000001961000dc02f800000a00cf02f701890000db0000015d0e000002da01950d000002f600000b000002d8019400000002f501830000da02f4018e0000000000015d0e000002f3018e00000002f2006d00000002f101780000d902f001930000d802ef01920000d702ee019100000002ed000013000002ec01900c00d602eb018f0000d502ea018e00000002e9018d0000d402e8000000000002e7018d0000d302e6018d0000d202e5000600)) else (if index < 31 then (if index < 30 then 0x9110000031e0000080000031d018e000000031c01a8000000031b00000b0000031a010c0000000319007600000003180003000000000000441400e6031701a30000ee031601a70000ed031501a30000ec031400000000eb031301a60000e6031201a50000ea031100000000e9031001980000e8030f01a4000000000001961000e7030e00000a00e6030d01a30000e50000015d0e0000030c01a20c0000030b0000000000030a01a10000000309006d00000003080171000000030701a00000000306019f0000000305019e000000030400000b00000303019d0000000000015d0e0000030200000000000301006d0000e4000000000f00e303 else 0x1b71200fc033901b8000000000200000800000338018e000000000200000800000337018e000000000001b7120000033601b6000000033501b50000fb033401b40000fa0330018e0000f9033301b40000f8033201a8000000033100000d00f70330018e000000032f01b3000000032e01b20000f6032d015c000000000000091100f5032c01b1000000000200000800f4032b018e000000032a01b0000000000000d41400f3000000000d000003290000090000032801aa0000000000000911000003270117000000032601af0000f2032501ae0000f1032401ad000000032300000e0000032201ac0d0000032101ab0900f0032001aa0000ef031f01a9) else (if index < 32 then 0xca000000034c018e000000034b01c9000000000001b7120000034a01c8000107034901c7000000000001c60a0000034801c5000000000001c60a0000034701c50000000346018e000000000001c40a00000345000000000003440067000000034301af00000003420054000106033f01c3000000000001bd0a0105033e01c2000104034101c1000000000001c00e0103033d01bf000000000001bb0e0103033d01ba0001020340005400010103400054000100033f01be000000000001bd0a00ff033e01bc000000000001bb0e0000029800000c00fe033d01ba00000000020000080000033c018e000000033601b9000000033b00230000fd033a015c000000 else (if index < 33 then 0x17000001dc0f00000369006d000000036801db0000000367000000000003660000000116036501da000115036401d9000000000001d30d0114036301d2000113036201b9000112036101d8000111036001d7000110035f01d6000000000001d50f010f035e01d4000000000001d30d0000035d00000b010e035c01d200010d035b0076000000035a01830000000359017900010c035801d100010b035700760000000356006d00010a035501b9000000000001d00c0109035401cf000000035300760000000352005400000003510179000000035001ce000000000001cd130000034f01cc000000034e018e000000034d01cb000107034901ca000108034901 else 0x11e037801e800011d037701e7000000000001e60c011c037601e5000000000001900c011c0376000000011a037501e40000000374006d000118037301e30000000372006d000000037101db00011a037001e200011b036f01e1000000036e006d00011b036d01e000011a036c01df000119036b01de000118036a01dd0001)))))) else 0

private def threeWord (index : Nat) : Nat :=
  if index < 16 then (if index < 8 then (if index < 4 then (if index < 2 then (if index < 1 then 0x20004001004010020000804000102024000120008004000400100000004004000010000000900004002000000020000800400008004010000000c008c0004000000080018000004002000200c020040001000080040048000241010008800040008000400000200000040000020020004000000200101000820090100820008201021009004000040000000200008004000480804001000800090200820000201001008000040000002000020200000200010000010000004000800000004000200040000000400004000200002000004000400000020000080040000040000080004000002000040008020000100001400a000000000000000000 else 0x1000140203000100200020040200020004000042020040001000004080c0080100000120008010800000400040000008000006000500000080008000400000020000801060010002000200010040008000080000040000080008001001000200002080010400002000200050000080000200004000000800000900100080100004120182010100001000040800004000104806000400800020901c00080100000120080010040000030006000000c00100240104420000008000006004000041000010c00001004002040200000400040204024001000000c0048000003000000900011004000100002000000040004020100400008008804120480) else (if index < 3 then 0x5000201830030004000004002000000040004420004c000200100080401004000000200200000001000022000280000400040202024001000000c00081000040001010000600008000002000040000080001000020000004000010000802000000180018200000400008020100080000014008008010004000810001800020010001104010c00006020000340000800400008000010000000800001002000001000000400001000400020000000080001002000001000000800002000010001008080100006000011202022008000802001400020000040001000000010000108020100020000804010002004800002800600410000000c000c200 else 0x80008004004010020001004000402040000014000108008004000810020804000004000200000200000020000800004000200802000400080008041004800010001008200100002000001000020000080001008000004000006000005800800000800000900000800100000100004000004801000400100004008100880100200022000110100001100008800002000000100000400040000880008082000000400100000040000400020080000400044002000400080008800c00080010000100000010020000804000402008000006000400410000000c000c008400001040008200040000002000000208000000800400000001000020002000)) else (if index < 6 then (if index < 5 then 0x8000008000003000204008440680020020002001000404000400040001000000020000400100002000002000001800000800010002004000100002004400002000000c009000000200020100812000200010010002040200000840024200020000208009040004000101002208004000044000a2100090000484008820000100010000400000400010100620000000800010010000080100210000640002020000c005000020000080000090000040004020c00400008000804100180080000090000490002400010400002200008000100600001001014100180e002000008000000c0020000003000380000208020810030040001000020001000 else 0x4000800000200020000008000004000008000100018000080000030001008008000004400401000600008120402200008000100110001000002000002400100000044000440020000008000008000400030080e0004004000004200c00801020042200c20102000000c00140000030001005001084080000022001200010000006001a000001000080080080200200030010016040040002002002408008000c00410501001800080282084200200010010410040800000200040000080000180001070000200020102402000400010080420042008002c0010610001000040000080001000003000400e000200020010012040080002000100000) else (if index < 7 then 0x400009000024400002000a0000200200040004000040000100001040181000100000080008000000200020000400000800000200008001000000200000100004000401008020010000004000800002000001000000802000008000100000080000040008000001000080080804200200010010300040800002000040000000200004002000000100010200020208000020000088000800002200011000400000800000200020000088001040000200010010100040400000600040008080000880010201040000180000c00004000050000a80000400004400080008080000880030001010000010000000200040005020002c00008000204000180 else 0x100000060200010020400044020002008000080001000002000008000006000100010000200100420002104040022000100020004000000800080100004080800002000040000004000200202082008008082081884000080008000180001000010800200010200000100000002000800001040100400080008040180800200000180202000400000088000880000080001002100000040004080208802000008000004800200000120000920010000040000800000100004008200880200002000000410002000600004002024000040800010401000010400810080200002080102400080000a000450800180000c2004090001000010400a1000))) else (if index < 12 then (if index < 10 then (if index < 9 then 0x8000020000004000010002000200001000000400080000000800100401008004000009000007000800001200080a00400004200006040008000101001040804000001000004000400020000200000001000200080000000400080004000000020000400080000010001000200000008000800008000020000200004000002000000800008004000002000200000040000808018004000800008400808000200000810080100010002020002821000000040080000020000080000020800004010000004000020002000020020200000100000100004000004200400802000000c000201000040000800500000800000300088000004000808008a00 else 0x200000880004600040000110002840000400020080408040880014010180108100001080008400020000200000040000400020080c00040800008400004180010000006000081008000000c000900001000040008000002000002200204000080002004020210080100008400120080000020000000400010000200084000010000108000300400000100020000000080001008100000800020100810080100004000100100100001100048820024000120804004400800020101800080100004020200810200000900004c20024000120800084400020004000100000100004020202010100001100008c2000800000600003000080004010101008) else (if index < 11 then 0x40000040002000000200010106002000400000200020000001000020000080000100002000021020000020001000001000000800080000001000020004400010000006010001004000003000048000200000210002040008000080004000010000006008001002000100002002004000042000a10400008000084004080110000882010011000080010001000000080000204008040100001000100200060000300020040001000100082004204000041000a08000040004002080008008000800430001000040000802000000008000100c00000800008400101008100000080000020000040000802080000400020080208040004000400020000 else 0x100080080811002000000500018400400004000080400180000c100100900004000800010000020000004000004000100000140000c0000300010400120010000102002020100020001010100200400004080080800080000010000100000400004100302004000012000003800010000204000180010000004000200000060002080404000080001020000c200001000080000800080000140024000005000101818030000200010100022000040002000004040008000400000008001000080010001000200010102012000040002020404400040001002000408100000020008000002000021004108000040002020400400003000104060200)) else (if index < 14 then (if index < 13 then 0x400004400200810080000880040002010000010000000404000014000a1200081000200804210010000140002a4000300001900020c000400009000128000280001600025200008000080002000000200008000100000200000200000800080000800020100030000184004060002000020800c08000020002000040000080000020000200000100000600020200018000820089000040000102010008004000041001020001040000880002202000008000108000200002000041000008000220404021010000400000800000200018000600000040001102060108008000020400021020000210000128000040002020104400080000140004100 else 0x400004800300c000800008000408000004000200000200040000500002a000010000200004000008000010000018000400000600003000400000400000400100000200008000002000001000010000080002004080040080000140020400004000081002060002040001800112008000008000001000020000028004100020000004000010002000081004110000c00000300002400040000800100000000800100020200000040000800102000400010200022000010000040802008040000400008100010000140002a2000300001800020400140000b000128800080000200004100000800040000800000100001040000840003000104042200) else (if index < 15 then 0x400004000600001200000900081000020001001080004010000040000800000020000400000100400004000404000180000d00080c000100001200080c000200002000102000080000a0000540000800008000800000200000800011000008000100002000004000008000020004000001000004000020000800010000020000020000020000140000c0000220800001000040000020000040001020001000020000404000800009000148800140000a000101000400000400008200040000480020040000200010000200000400008000300000008000400010000040000400010400010000140004a8000300001a000413000080001000010000 else 0x40000400008080010000140000a100000800080000800002000020000c00000020000200000008080000040000001000800008000400000200000810100040040000102040008)))) else 0

private def sevenWord (index : Nat) : Nat :=
  if index < 28 then (if index < 14 then (if index < 7 then (if index < 3 then (if index < 1 then 0x1000000200800500041540a03a0518103e00010004000810102080900400a4013142f0a0100000404002020200023000142022201e1002000008080040404000460002a4044603d2002000000120000018000190005100898079600002000001000000400008000080000800400080000006000001200022400158020bc19b4420000000c00400240104480828084140336080020010001006002000b000051008900792000200008040000220000780041720a32307c002400002080000440000f00082e4146460f8000800000100000280000a80501c808c0c1f00008001000410081080480400520098a0f85004040020a0000405000032000a2011700fac0080000804000020200003400152022a01f1041000010280080410000460002a4044603d2000010000008000100000080000800400080000004002000200402400160000aa011600fa4000080040004010048002c000154022501ec801000010080000404000068002a4045603f28801000000200000400000100002001001000000020000010000204000180000c0024820c0000080000004000048002c000144022401e4800008000004000001000020000200010002000000800001000000400010000040002000400000008000020000040004000080010000400000000800001000100002000001000010008000004000008000002000080000200000800400000400000a00000a00005000140008401a00000080000100000040000800008000080040000004000080000040000400000400040004800000000000000000000000000000000000000 else (if index < 2 then 0x300000090001120009c0001700194017200000100000500031000a420622016040338c000040004020200c00881204400c404900b8040100001040000a200007080821844820d300800100010080003000004800003001040260100400004100000880001420208d1120a34c02000400040202004088803044018404900b804020000004000002000040008000400004000000100000080001020200c002060010502601002000082400010300002a0002b00138036c000400010400008020000640014400260065800400004400002480000560000b400c684d208090000092000081800015000158009c01b600010000000800002000008004000100008000004000004800000600006400144002600658001000000c0018024110448882b074130a3688020000018002004802089010560c82e346d1002000080400010a00842a0460f02238156e000080010004010048002c000154022501cc8020010009000086000011601023514929778084002041200810c200022c02056a092c2ee110000080004000008000400040004000040040000400040200024000003000018004902380001000000c0000024000448002b004178336880030000009000112000bc00057009b40f72000020002010080204040180008c2020844500000400400200024004003004018204904b804001000200080200910058018aa84c4a0bd9000020004001004012000b0010550889437b20002000080400010a00002a0000f00238146e000400010080000441000f1008268106440f8004800004100000882001e20104d020c881f00 else 0x22010001804032000b8000550089c07b400c0000206000011100021a004a90115a0fca200080000004000040000400000400040004000002000005000015002030015008028100c0020000001000002080004900051008ac07e410002000001000000400008000080004800c0000080000104000248002c800164022481e4c01000000800000600041120006a4041e03388800020000408100208020822250118213e441004000003000018101004a001a90107a0ce22000080001022000801002000d000a024d814401000000c0000604000128002a4041683308800100011000008080000d000540082406601000600003020000b400162000aa010680ce4000800008200003100412902411232094f984401000100400204200904284803460961d3288040000008000080010000010000800010000000200002100000140001a004a80904818c0200400010080002140000540081e006700edc0009000005080002900058800238048b021b80010000002000005000215202033019031960040000003000018100004a000a90105a0cc2202400042080002440000700081c0065006d8000800080100004080000a00102c004e00db00010000002000005000215042031119039160000200002100000140001a004a8210486cc020004000040000002000004000400008001000001000004080002900058800238040b03198001000001200080484020106090120d0391600000100000400021004842046202614073ac0008000004000100200022400150020b0189040008000804000481010060010300492837008)) else (if index < 5 then (if index < 4 then 0x500201000102080024800251008650e601000200022100020140009a004a2010c81cc020004000040000080000100000040001000800002001000804000200888005060805188e088000400000a000022000060002400204102000001000020000081000042000a1011420f80200008000102002080008300015a024b0199c40011000040c000390005c800238040f031a8000100010080809000090c0082e0056420e2100020002010001200040181001c00a4845c400000200000a0006200348488c40442846770400004000014000c400290811c8088589cee080200000180000248000c9000570082f066d10006000001200002400168000aa011680ee4000200000010000040002000004000200060000020000808000302002180402240410832488010000402000085000115000278031c0ab700000080004200900060200060401050023000001000000400008100104020010020841124000800020100004280008a80013c018e0d1b8000020000408008201000c010468092c0667100010000200000010000100008001000040000000200000a0006200348580c40c0284c770410000000c0000124000648002b8041783368800020000409008204100421804a092c266610001000022010001804032010a0211500f98200088040006018088002e000144022601e500000200000100000400200000400000800080020000005000002280004b00071008ec07ec10400100020500071000ad2005a32117a2fb82000400000200000080001000800001008000000004000014000c40129090148484d88bed08 else 0x200004080282001018000c6109281646101000011000008200001500003900b0a12442004000000800001400105402a0a41560e0d800040000022000408002460006a0045c03ea0000080001000000180009c0185884c880fe400004400000700027406172120a2099701fe80020000020000004000002000020010002000000002001008000410001100024006000500000040000012000a080040500014800ac01e400040000040000010000004000100080010000001000040400018000108000112020941980400010000204004100000600027006960f330000008000028008880050500290800b901d41002000000400000a0004220c00626220702c0008000080000010000108000112020941980401080000c00004080000e000228041a033900001000010800001a0001d000550083406720012000090400042a000c700460622320732c000400000080000140018540880c44640e658001000000c000002c0004e8002ac041e033b00003000000b00001a0003500055008b407720040000003000000b00013a000ab010780cec0000010004000000200000400040002000200020000080000014000000c000228041c032b0020000005000000380009900051008b807d600010000000800002000008004002000040000080000004000000600027400146022e01f580001000000180000d00018800288045803e900001000010800030802049004d910c342e7010000100000500031004a0202120013600fa820000800010201208000a3000152022b01e9040004000088000a0406010810a8415149b2088) else (if index < 6 then 0x1000001200000580021d1025118098399600200000030000809000112000ac0105e045a200200020010012050083000514014220e410000010000204010101000c00822020140c22080010000008000100020081020208501006210010001000800902004100020a00811033080040020024080124200129004042102246610400800040800014040000a80008c004c00cb0000040000020000200100000080000100010002000000a0000844000190000aa011180758204002000408010420092a404942322a4ee304008000009002000c0080e8052c8404d04df800002000040880020200080104204128304410200000120000920000148000290011a034820040002048000206000054000560027006d8004000004100004880000e00103c408e0e1b0002000000800000400008101002040020029000020002010001200240080240810048304020084000022000050008200048003000460a0400100020000020000004000008000400080000008000010000004000100080004000000800002000001000020004000004001800230402000080001028000804002004900220a0603440400000480002480000520000a4004680d2080800000c000009200002c000068010d04641010010010040012100485a02425183527b8820001000200000200000010000100001000800008000009000000c0000e801288404c0ccb0000100000080001020000c00006001040060000040000002000020001200002200120032400040080008100014000250000160007000d80008000001000002800302810414818c180b00 else 0x100010080401020200c002460c90112e810040001010000088000142020850920604d2200200010000010000002000004000200040000002000401000404000028000a000420090001000011000008400002200005000820024810240000210000088000142020850920604d220000100000400200808080005000402010100000020000080040101010000a00080404020002000000800000400008101002041020269000020000010000200040100041408a0204c020100800030012010041200248103609060bc400080008040004800900204902060120611080000800002800188028210a3108f0210dde00200400840101904004d10000ac0115c064a2008080003021001804022404118114a08930400004000010000840101084188468508eed0010020042008140200068800056008a602a110004000900004800040100001200012001200000800120000900008020000240002400440000080000040000810100604103060828731080000800002800188021210a3108f0211dce000400004100002880001c2020860920c0cd22000800100040100400024000044002400240000080008040001800102404101860820f3008001000100800090012004092040c0241c20100400004100000880001420208d0920e0cd22000400000200004080803020818304147980400010000204c00103000408120004c481e6882002028200101c004006410045808ac03e110400001000000180000048000890105a04c220000800010000800040040048102208420344040040048100248400252080884c0449cc208))) else (if index < 10 then (if index < 8 then 0x1020002208400700101d00a4a9890a0a3d002100000c0800016000314020f009194678e0004000001000002000000800020010002000000200000080000020000800002000100020000008000810000104000380000c804210848000100000008000028001880212109110670a000200000010000040002000004000200020000010000000800008000400000800040004000010000006000009000016000098041a0c1700000100000500031004242021210016203b0200002000008000420490800cc00346007638000004000010000840121001180068400e87001000001000000c0000024000448082d02611002000002400100b04041a045a0121301a2c0000080001022400809082008c082a404cb044080000080000060004012000624041e8138880002000000800020010080804000808000d0002000002400100b0404224c022341207a2c0000400040200024080803000818024940b80401000000c0002024000448002b0041781168800100010080003020004c000c70095402f810000400008101006000518021210a3500ed800000800010202008080820401500609409b840001000020404010009040402800414012688020200008080006000089010420410a026d00002000200000100024008120080084800442002000100100120400901008908242287414004004004810024840025201088448448e82080200000180024040130800184c0400e002d10080000210000088000142020850920604d2200800008200001100002840410a1240c09a4401080000440000a0010408090102080813408 else (if index < 9 then 0x400000100000040001000800000800080002000000c0000094000244020d109086349620040002008000804000050020160026406700004000004200002a0006280843424058d0680010000006000009000012008090049205970002040084410840e00203a1048f41232643a00020001001001005000710002d202a242e3400800000220012050090450047e0054f8cdf8810000006000200a00210a010e80487a0077100100008008008028003880016901512371a0000080001020100804422022150022340ebc40040006000002c00000e200058405440ac280008000400000480000184000308028831850001000000080000280018802c2148110679a002000002400000c20001a400166012b437b040040006002002808400c20401a4054482c78000c0004014004210021840803480689298d0000800000200004000400010000008001000000020002000000400000200002001000200000040002002002008000c20001a4014490c680000200004080402011088088540088d01af1000004000048002c004144102484648867e8002000006000041c00009a0004660909433a0400001000012000b001051040d21182a19fb0000100010081201021200c0908c204340cf01000004000048002c004104100484208841e00004080108804201406081018402842208c5402008002c00016080011440004e0021a861c0808000018000007000006800009804050c28101020001010000604040d80011b0086a18f0200200020010012040002100404210220c610004000004000001800003400004c0202861408 else 0x80004004004010020880805408089318c001000011000004220001380003b009320b3c00800003000059000208220003508027406f80080000a000012000010400002a0004680d600180000480000401000098000550009d01be00010000000800002000100020000800008000002000000100000400020004000100002000004000004000000880005a00008c004c80cf000100000022000118000350001180099019e0000200028100016400409c001ce016683da02000800000040000400020000040002000400000080002040001900102500071805aa1f2808000020000240016003222009a000e540e5610000400008100c04002510003a801152071e20000800010211008004220403706222cee3c008000002200031500106d0002e8044f81ce8810000006000002a00214a090690584612c51000400000020000200012003000100800060004000001800000a8008528041a412138c914400800000300010480000b00406c420d860f800000400004000004000400008000400040000000400008100804022110041a801112071e00040000018000824000058020362106c707c0004000002200204a000630004e4044581c68000300004010000300009a01833043d03d520000004000048002c0064441134001ca83cac2000080001020100804422022110022340e3c400810020104010180080e04422c044c81ce8020000042000048800018601018804a8058510000400008100804022110006a801112071e202000002400000c20001a40046601294173040800000220002240000510002c4044181c588)) else (if index < 12 then (if index < 11 then 0x200000080002040000110000700033005b0000080000140000540200a0022802108074000800000110001888008348001d400a741e7040020002008040102018080046208406891608001000010000001002090018811045038320000004000048082c0043040116821da07f64000020001000000080000080008000800080000040000022002008010440006a0004c80ce000008800802004110001a40003080289078c00000400008100804002110001a801112031c20200000110001888008348001d400a74667040001000020402010008440006a0244482c70800400000100002001000000800100001000000000801008004400200000110020020202000200000110001008000220001500223406b8004004000214020c0010c40086a0205c82ce08000200004080402001088000dc04c891d8e1001000001080000a00410002188090b21c3c0002000100100008400820004350003640e70000002000020000020002000040020000200000002000040804020000880005c00c8d31ae00002000001000020000010020000008004000000200020000000400001000002000200010000004000014020c0010d0008484205886cc080008000800000110000a40001080089018c0002000000440002300006a000230013203380080000200080984004824024154012e4167840010000000800008000480000880048004800000200000080002001008190401c8083e2410800001000404c00024120220aa00972133c204000010000018000002600015400264067800004000008000002000080000200400010000 else 0x200004080402001088001540188907af00001000102000020800070012190294207982004080000820000c00407002506062601e5401000004000002400012400002900045005280001000000800010002000100001000010000000008000420090040484020280220102408000800000200008100002440401c204cc316c00800000480002480000520008a4084681d208012000092000011800039001510109803b6000004000001000040020100028402210068800040004048000206000054000560027002d800010000400000080000100008000800008000000400000200002001000001000100001000002000002400000300003a004a220130616c000080002004000440002e000464052400ed8000801000112000a80005a00482c084e01db000200002080012410000380004d80c311c5a000021006014020224000780008b0106218b4002400004080041140208e00a1061a244e2e8001000010400010080000a00002c001c802f000200002080002400010300004d808330c5b1000004000048002c002540852084e808674420100001400002100004880021620209c3124403000008400012000081800026c0419862d88020000208004204002091010470803b015f00080001200000880002140000b9011061952200042014028080448008f0081160a0c4f1680020000080000020000010000200040002000000004000010000020002000140018000500001000002000000800000400008001000080000004000100000008000020001000200010000000020000080000100010000a000c00030000) else (if index < 13 then 0x8001010000404010300084c808a30cc91000080000140008440a00c00348020a80764000808000202008180040640051c040ec0574000800000300000680050b8110781a8a83d70001020002208000700128d02352039800fac00080000200000180000048000890105a10c620000800010201008004220005500622426bc000800080100000a80011e0118481a48039b0021000008200001500023c023090349007360002000000400000a00042a04406063200e6c0004000400800021401085408c1e0c4703edc000800000100000200010001000010000100000020001001000410010b0000590089218b3000400400104804280004600120a0206802a42000100000280010a81501408c500c2141ea0401000000c00010240000c8002b8001d802f880000200002404160022a2009b409cd43fb2100010001000000220001500023102902175800004200002a0106080863004250023c412684008000001100008c0001a80488c084c81de003000008800004110000b8001550109903be002000001000000220001700023302922077c000400000088000460000d402446042640ef80001000002080204900059000ac80e490bdb80001080000a80018a0252d01292809f10cda10001040102080028800170012190294a07c820080000060000812000464001cc028c8714c400001000012000b001911004d000f2a0fbb08000200004080602001288001d4018a9078f1000004000048002c00644041300628a876e420800000110001120000288001620220c12ac40000200002000002000200004008000080000 else 0x20000408008200100c001060312024461000004000048102801054008228168403c88201000004200029040000e000036010c40968002000008000002080085804408c2148901d0000020000408008200100c02106031241d6610400000400001000000010000040020020000020000010000000800002008008084006000000800000100000280210081081012800d00000400001000000410000b00001180091003a0000004000048102800054005228068481ec8200800000208008400000c000414010c40968000084008050000890001a00002c0018802d0008000006000004a00412a020a4830f10df810002000081000004400018001080006000a0000000800009000d80109880a4841d110fe804004000004200400a000a2010424181486a60002000000c0002080000120000d00431025c000021002014000604000d80010b000ea01b020000080000905058010a880c6d02e340fac8401000000600010600004900806846088e0f0001000000220001580023502911810d903be00001000202000080802060010990154619922008000003000083000204c0203c010dc017c40100000060001060080098004780219802f800008001010000404010300084c808a304c910000400008101004002410012a0030580a9e2008000003000083004204c00a3c010cc017c400001000012000b000911044900292218d1080020000001000010000800001000080002000000400008105004002410012a00b0583a8e200001000014000018001800030012000500000100000060001060000098000780219802f80)))) else (if index < 21 then (if index < 17 then (if index < 15 then 0x2000040804020810884085400884102b10000100000500031004242023200206010b0200200000010000040000100080008000080000010000040000020000400000200002001000040000410008840044220003d00083930511004000003000018100004a000a90105a60c220001000002800102810014008500c21438a0400010000204020100084400069004c400c7080008000800000110000ac00312831811f8c0002000000440002a00046a00607063223f38000400000088000540008d400c0e0c6447e78000004000014000c401290828c801cd80fcb08000400000a00000a0040400300030000a0000000080004a00008c004c00070007000140200000800010201008000220001580263086b8000800010100004280000a80103c00ce00db80000040002000004000001000020010001000000080000140000140080a00628061083d5000004000042000002800014008500809019804001000004080002800048800038000b0019800000200002404160002a201934118c439261002000000440002b00846a04123041b20e7c0001000004400008201002408150023a465b0400001000012040b0001d10249a0293211bb080020000001000010040000008002000020000000400008101004002410052a00315830cc20001000002800108810018002900c1541ce80000400080800020a000580000a400508034000202000080802020010180014501039005c10000040000483008008500052280e8484ccc2002000002100201402023010012280a47130002000008010042880015800088c0258813d00 else (if index < 16 then 0x800002000000c0004224000d48083c0c7110000400008101004100410184a00d0427c882010000006000030201009400352020f431c44000100002041001004004001a000c049e02880400000180000c0800025000548082d0c611000200042000010100001a000a80104818c02000100000200010082001000810082140a80401000000c0008624010568086e4161e87398804000009000003080006900119814a53ce81000200002100200140401a005b8058681ce420000200000a00062009484146420a6c40f7840000400001000084012108a08848c9086e70004000009000005080402100190810b120da1004000003000018901014a020a91505a3cc2204000042000060400018a000c0a0c404a93040010000040000020000400080004000040000001000010800000a0000d002540282406601008080002140008140004a004290410a0550200808000202002180042350411882430c490400800000110000a80011a80181c18c887cf0002000100801008400a08505006a212c2f251040000020000008000004000080010004000000080000204020008004800058006800a0800000200000500020402200800c80094004140001000000200000500021502a02023c007960001000000080000080008000100020001000000080000204000108002800041004010208000004000800000200000100000040000800400000400000a00000a004050011401084082a00000400008101004000410004a4052526e882000100000280010281101400e500c2503ae800080000030001068001090010681a09970d80 else 0x80000280018802d21071900313005dc10000100000500031004a42163200f0603ab42000080001020100804422022150022300abc400810020104010300090c8512381c8887ce8000100001000000080000800040008000200000010001000000200000100000400200000800000200000a000620094840c6401c4c0f7604008000003000006800109811058188906cb800200000180000c0800025000548082d02631002000080400002a0004700420606220133c00000200000800042001084284400e080352800400004400002080000540008b408c280d6080900000820000150002380210303110099e0000400020000008000004000080010000400000080004000001000000800010002000100000002000001000004000008000800040000400010000002000005000211022030311009960002000080400002a0004700420606220333c0004000100800021401085008c140c07064cc008000024000030800005c00089c08c880cf080900004820002140002380210303110199e000200008040004080004220440e06222333c002000022000018400002e00044e046440678404800004100000a80011c01081818880ccf000020001080000440000a0000440080404200000080000140000140000a00028001080050000400000080000140008440880c0c440665800002000005000205020028010a0084280d408003000018100005800091000150003400720002040100410040c00243220486052200c2a0004000001800003400084c0082c08448085c00008001084000484010068006a0041a023908)) else (if index < 19 then (if index < 18 then 0x40000010000200080000080008000080000080000088008104004418000ad0025800ce20004000040000082020120021242301035804000200000500021102a020214001828919c0804000004400008200020e000768032c00e71000080000140008540a80818700061a0477400004000040000082020124020642109075804004000100200010800242001884006400c68004008000420009080062500190821b802d61040010010040002300095800725063820f3c000008000102002080008300405a424b0609840001000020400410001060080b484961c130801000000220001580063500283821d1079e0000200002100006100409000192058287c6020000200000a00062009484046400a6c03a5842000000400000080000100008000200100000080000200000020000400001000040020000000080000140008100080000300048004400000400000080000140008440280c007400658000010000204084100090410028004100c20880010000100000208080080084810c0419401000800000200000080002001000040000400000080000004000040000400200408040084000008000080000104040048042c006121ca008001000010800020a0004d0025900c643960100020000210000014000180048001080120000000200000a0006200148400e42086c41b6840000200010000020000008000100080000100000400000a00042200406002a4020d407b800001000022000081800062000290014201902000880002060001c0002640011c0007800d400080000030000068005098310581a890ecf80 else 0x10000008000001100003800303011900396002000001800000640000d4006460278867c82000080001020100808422042150026101298400810040104010180020e001a280cc803ca0002000000800008400008d0104e08d243c62100400000100001080001120209411a00780420000200000a00262008c9404642242e06f50408800044000010800001c00181808c801cb002000008800006100000b000115011900396100200010040004020008280060a02320072c004400082080000c40001e000c0c046500ed000800008400002080000500008a008c201d2081000010800006100000b0001150119003961002000000400000a00082a0060602320072c0000100000280010280101000c10042100e800000800008400000d0000a8000a8001a0039000200000180000e080016d0105988c2d1f6110200002100001060000cd00061702a8a56d8200040000420000c200812400364030d01dc0400800000300004680000b80107c02ce01db80000c00011800040e0003d0001c8048503a810000100000500031004242023210036201bc200080000200000100002001000010000400000008000084000184040248006c8121a07380004000000600008d0000170020f8059c0cb700000100000400021010842003210436205bc0000100000280010881501810a800c9445ce040004000008000002000080040004000040000000040002400004400041004020810008020000080000140008540280c08740065a06f7000004000040000082020124030602109035c040001000020408410009060802a00412023088) else (if index < 20 then 0x1000010800010a0200d012d401871071a1002000000400000a00042a0140602320077800c000022000010040002700094c046600ef8008000004000000880005e0018cc0ac881df000000400020000040002000020001000010000000400008100804002110002a001310095e0004000001800003400085c0282c056480efc000810000104000380090e805a180ccc03de8001000080200001500023c003098159103be002000021000008200001500023100b02015c200042000428000428080b4c094266084fd20408800004100000a80011e00184c0ac881df0001000000200000500021500a030119003be0000080000140000540200a00620023000750000080000200008100000440001c000c8014c000081000042000210010200402000120030080200002080000c00004280004c00c040422100c000021000018000085000098018080844200800000200002100000240412803500108840001000020402010008440006e006c0024308008000800400021002480011d0010d80794002000020800004040000300040a01320012c0042000010100000c00902000f00062600e5800004000400000080000040000400200020000008000000400001002480001d001098039400000100000500930004348023210217007282040000030000004c0000e800c8c04f40ce58000050000084000120080c08d02044c006520800020000008000200100811240088880ca4102000021000004200000700061a02b20172c00c000022000010440002c000454046500ed800040000002000008000400080004000080000 else 0x200002400140003a04112429a043cf60008000008000000400000400040004000800000400004200001100002840021a0005c00e4400880000440000a1000c6000560031a879d00000020000240814000ba0411a421a443c7600000c0004140108140841a000380294a06f020000080000902050000e80046d0068d0f1c84002000000800010000040000080004000200000200000010000100008000090000900050000080000020000400001000002000100010000008000000400004000200002400024002400000800000400008100086000160031207910000800000040000100008000010000800040000004000081000240000500009100812061820000200000a0006200048400142002a403380000080001000010800028000008000a001800000400000a00042a01406003a0017d00fba0001000001080010a80028a0454d066d00fae000042000408000c2011184112460c8d41f604008000001100003c0030b80551809e807df00000400000a00042000402000a00120005000002000000400000a00042a01406003a0017c0000100000280010880501800e8004f403ee800004000088000206008188040c40051803488000200004080082001204009148012c00671000440001010040c0000320008e0007400aa00040000018000034000858088240d2481cdc000810000104000380090e811a181ccc079a800004000008000402044040220003081072010040000030000481002062000330006600a62002000002100021400821404b1826560de5800004000400000088000560018c40ac085d600))) else (if index < 24 then (if index < 22 then 0x4000200002000004000400080001000002000000400004100002240009800856061e00010000104000088000228001d00033403b401000004800000c0001022000c28001600118800040000080000020000400200010000800000080001020000c0008140004290010a01d02000180008281110282803403070232148ee0400001000012020a0005500908a08c120e5b000040000810000610000a0000148008500a80000100000200020000400000200020001000000001000004000008000800040004000200000080000140000060000c1000660020f819e800050000018000300001880003c0068507a8000020001010002204002980015a00c480ec42002000000100000400821001e40042408278000001000012020a0005d0210d210d221e5b0000200000010000020002000040000401000000020001010002220002b00005200c281e440000180008280110280883400070032940ee04004000100200040801042000c200c18084b000000200002404140003a0021b401a341cb6100220000114000290003120017800c6a1e740008000006000001200022400370030f44cf840008000404000089000ce000568030a07990000004000010008000200040000080000010000020001010201200402180085c00e281ec40004000006000001200022400378010fc0cfc401000000c0002024004448007e0023e819f8800100008080011020014c000ad006240f2210010000400800102008108003080306020ac00000080000902050000e80046d0068d071d8400001000012000b0009d0228d011d081efb00 else (if index < 23 then 0x82000044000110000ac000188048901cc00100000480000600001220001c8000d2001e20100001100000c0000244000390001a4003c40240000300000910000c10003a00064806680080002040004102008102008600024c00071001000004000004000010000020001000080000080000004000040002400224018a00618000200000200000810000a100070001340003880080000200000280001820005c0008b00cd00200002100001280000cc0020270044e005620080000060001012002224001f0011b40cfc400002000100001000040000800000400040000000200002400160003a20152409a043c76000020001010002204002980015a00c4806c4200400000a00000b0000708003340107c0cf440020000028000180000540000e4024281d40800100080080011020004c0008d0042403221000100004200001080002400018008020410000200000010000050003100124220260235400800000140000160000e1000668020f819e881000010200001280001c2000dd004af03ed10600001040000250000384001ba0095e07da204000000800000a0000708001740123c0fb440020000028000180000540000e4024281f4080800000400001000200000000410000200000010000040808002080110000a8001d2219c0040000008080082a00044c001f0013a44f38000030001054210150080e8020e0424085e40800100008080801022010c204241861017620020000204000041200012c0003b00932079c0000400020202004008040001080018401c8801800004100001840008a90006600215818788 else 0x80000210000200800819000fd004f901df101020004010004200012200090a0086202342020000280000480000604001214001c4006c4060000120000180000488000720003480078800002000020001200112204520146503332001000024000024000030200090a000e2003620a0000180000480000604001214001c4006c40008000004000080000800020000200008000080000200000200000810000a500071001b10004000000200002000120011200450008c0000200000810000a4000608003700026c03740000400001800002a0000a80503430840a960000080000300010141001400c048640d352c00010000040804002820190009a0081b019ac00001800082a0880a8040740107011204176040400004100001840008a90206601234888788180000420000308001152040cc02469110f10100001040020410010224091984087e0a3e208000010000004000001000020008000400000020000008000002000080040001000080000080000020000208008112000cc0042b010f1000100000600020a00202a0141504614265a00001800082a0080a82507411858196047760400001000012020b0009d0012da02518075b08000600020a80642a8b00d4541426c813d9810000c0004140048140482a224280910219b020000080000900058004e8005680968407fc8000001000012000b0009d002ad0125080fb90000200000010000100009000810020801080000000800040000400000800080008000080000004000002000040800430000b0018800cc80004000010200004a000e10026c0204d066a80)) else (if index < 26 then (if index < 25 then 0x10000408000884000185000c68113c233700000800001400001400808002080100804400000200000c000015000854008180860465300001000004080002900058800e38042b035980002000008000004000080000800001000100000200002100000140001a000a8000c801442000408000290001880021800290001d002c800002000005000005000028010a00042003400080000220000300001048000c400029000e100800008400006000020900018800052001c202040008020004400045200029800c84c4284000010000100109000c98022908350807a900080000a000011000018000080400025000a101800004400006000020900018800052001c200000800008008480064c01148458840dc480040000900000880000c0000402000128005082800006000011000018000080400025000a100020000010000200002000004000400020000200000800000400004100002100008400284002000020000000800040000080004000200004000002000020800001a0004c00429000e10008000082000046000110000a80011201980002000000180004600029400042002a4033800020000408000302000580042a412608be408000600020a80602a0121d00815024b107981008000088000010600011c0016d0077035ac0030000090000080c000268001d400ae463780001000000080000800008004000100002000004000004000000300009a000f10029818d60000040000810002400205001099048520e1c2002000000180004600029400242002e4037800008000004000081000860031702390059900 else 0x400004800004c0000624003540006d00a310100001400002800004400006200005200062010000020000030000089000152001b0028c4000400001800002200108809030148083a6000020000081000052000b0000c50005400b200000400008101024000150002a80310844500020000220000430000189000550001b0028c400040000180000220010800902034008f040000080000300000440021001204068013e080002000003000018900014a001a9000fa0166200080002204001140002c40031c0015802cc00080000140020460040c3801670089f989b8801000002800008c000187000ce0153e21b70000400001020080a0211200414a020a8456600020000001000001000100010000200008000000400001800082a0110a80983001c482a6800040000810000600004a000056800c700e91002040001800012800005a0020d0124a064c200008000102020480002a0005180e410b89001000003000002600001120012a4003680518800080000200000400020105002141001a040000810000840002100085008205252027c082000200000800001000080010000400004000000010000200000800001400081414808702080400000180000c48000a5000d48007d00b31004000000c00006a0004f8006070532a3ef80004000102000221000461400338044f80cdc001800002600004b000056000e34049e829b08010000008000004000080000800100020000001000020000004000010000020001000080000020000080000040000100080000200010000001000020000080000140008140480838608) else (if index < 27 then 0x40000500000a000018100048500071001b100800002000004000010200014a000e20036200080000204000140002400220004800088000100000200000810000a10007000134000388001000010800010800109000780066000b210010000040800052000304001b00013400ba000100000140000c00002a00004a00604013040800000200000810000a500071000b40022880010000108000108001090045801460071010010000040800052800384009b00213406ba000400000600003120002b400372019b432cc40100000100000140000e10002e80247063688001000010800010a0010d0047c016640fb210000100000500031001242009e102552079c200100000140000c00002a00005a0061401b04000400001800002a0000a80103000c08026000400000880000440004a0000c48107520b2100010000040000080004020a0040d2003c080004000082000011000128000312001d402c8400040000100000280010280901030c007a2000500000880000440004a0000c48007500b21010000011000008800094000189020ea21642010000120000110000188000950001940288400800000400004200004680063008ba08590801000000800008400008d000c60117430b21000100000400000a000c0a02604053001e880004000002000021000023400318005d002c84000800008400000d0004e000628002a0059000200000060000350002780110b02d14377c00000100000500031008a4002380072301eb800300000a0000130000189000d50001b4028c400004000014000c400290808b80159403a700 else 0x4000041000018000082400062000148006081000014000021000018000080400005000810100000040000410000034000980081200182001000010000000c0002200014000220013000040000003000088000d0000a80044400e60008000004000000300008a000f0002980c5c00010000000c00022000340003e0015301bb8000008000100000440002a00046a036040f30000200002080001120004d0043a020660c3608008000020400009000180000d400099005c00010400008800022000350002b0019100798000200000810000250007000115040224c13000020000208000110000450003a0006600360809000004800008200000e000e40025c183410110000080800006000114001e00053030b800020000001000004000600003c000a60617000001000020000088000540008d406c083e6000000800002800380001a0001500088801cc00002000021000021000212001280006a007020080000900000c0800246000398005a4013c40300000a000018100048c00073000b480278802000004000010200014a000e20036800471002000003000018100005a000b9008da0166200800009000002080008300005a004b0049c40100001200001800004880007200034800788))))) else 0

private def fifteenWord (index : Nat) : Nat :=
  if index < 9 then (if index < 4 then (if index < 2 then (if index < 1 then 0x400200000800000100000008000008000800010000200000010000020002000040008000600000020002000101000010080004100090004200000300001800802000404000c000880210002c000000400040202020080201000890040822100804600022080020120004900418021002420045000400200008000002000001000020000010000100000100010000200004000800000800040001800000100004000000800000040000080008000100000080000800000800080008000200000080010000080000010001000040000020000004000008000002000040000400004000004000400040020000008000200000100004000000800000040000080008000100000080000800000800080008004000000200000080001020020804002004100220a01200481081000c42100210110289003048821112000002000040100000010000000800002000100020002000000100000008000010001000080018000400000200000080000800000040000080008000100000080000800000800080001000400020000000080001020400820002080100040200010080101000808002010201010020100010080100088000010000204400104000402020000440040010020200101008002002200404020002080020011000200002000000400004000800000800000100000200000080001000010000100000100010001000040004000008000004000100000020000080000040000010000200002000020000020002000200004000000800000400001000002000200010000100080000800000008000010000004000100080000400000020000020002000040008000080000010000100000008000010001000020004000200000000800002000008004000200010000001000000400008002000000400000200004000800060000040000010000008000002000040020000800000100000080000800000800080001000400020000000200000400000100004000010000040000080008000100020000020001000000400080004000000004000014000c00108005000010800002040001080008400408084080a0400084000098010808001000100008020020040010010010400001800081000100002040001800410010010801010100000040000010000400001000080010000400000080000004000008000800040008000020004000000040004000000800001000000400010000040002000004000001000020010000400020000600000100001000000200000100000040000800400080000080000010000008000080000080008000900001000100008000020000010000010000000800001000100002000001000010000010001000120004000002000400000400020000040000008000004000001000020000200002000002000200024010000100000040000008000800000400000020000040004000080000040000400000400040004000008000004000001000020010000800080000000800001000000400010000040002000400030000001000100004000002000080000010000000800001000100002000001000010000010001000120002000000401000010000001000000800001000000400010000040000100000200020001000300000400000080000040000400000400040000800040008000000400000020000040004000200060000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x2000020000004000002000040000020000080040001000040000020000001000001000100012000020002000080000000100008000010000004000080040008000004000000200000200020002400080002000000100000080001000000800002001000040001000000800000040000040004000480080000800000400000100000080001000200008000001000000080000800008000008000800090010000010000004000002000040000020000080040001000040000020000001000001000100012000004000001000040000100000400000800080001000200008000001000080000020004000400000000200000a0006000a000288000840400102800084004420420402600042100042802018048004000100010040401004004000a00040401000100202000030001020202000300060000480004080002020000808000600108101006041200248001200400244000070020060007000181090101802000001000004000200040400040100002001004040401020012000002400000800090012000040800080000800000100000080001020200400200040010040100009000005000140002042004020480080100210040a01002044000a8004042100050020600007000106020600070007000058001c08000202002000801020000480004100804020010004800001200000400048006000c0000900038000000040000812000408001020080011000010800000a0000500210008800401004000840008404400800000010000020000008000200000800002000004000400008001000001000400000020006000000100002000100008008001020040080008100014000210040021002000300080000804018c0000002000000800020010001000000100004000000800000400001000002000200010001000001000000400008000400040020004080104000820040010004040000280008400440082000600043000001000000400008000400000020000080004000800040000004000000200000400040002000400000080000040000010000200002000020000020002000040002000200000020000800020000c00001000000400000200000400000100004000010000800001000000400008004000100004000300000000400008110004100010100840121008000480808804041800080808020100800282010803440008000003000003000000c00028010080804000900004900100a0008048000500080620060605800100000040000020000008000100001000080010000010002000001000000080000080008000900000800001000000400010008000400000080002000000400000200000800001000100008001000000040000814000408001020004002008400800410002080080140010144000a4002880108034400200000100000080000100000040001000004000210040020042000042008004008402020066000008000001000002000000800010008100050000880100040020040005000401010100014000c000080000800000400000080000100000040000800408002800005000200400010008011001030100008000001000100000100000040000800010000000800001000100002000001000010008001000000400000080000100000040000800400001000200000800040000000800001000000400010008000008000080000004000008000800010002000000800001000000400010008001000000100080000) else (if index < 3 then 0x10000004000004000002000040008000002000004000001000040000100000400200040000800000004000080008000001000000800008004000004000002000000800010008001000020000600000400000010000020000008000200100000100000080000020000400004000200040001000060000008000200000100000008000008000800080010000200000008000000400000800080004000c00010000002000000800000200008004000200000200000040000020000080000100010000800180000100010000002000000800000200008000020001000002000000800010008001000001000000400010008000008000001000000080000100010000200040000010000020000008000200100020000000010000100009000011000900110008400008000210000110000024000011000240060006010000002000024001400208009000240001080000420004100020400002800004200009004040c00100020002000200000200000200000080000100000040001000004000200000400000100002001000000080000900050000a8008410140104000104210004280021020802820002808120032003408000800000100000080000a00000c000c000a00460002400010900000a400003100004c02028614000040000010000004000100080010000040000004000000200000400040000800100004000200000100000100000040000080000020000800400080000200000020000001000012000a0001100308000400000080000040000400000400040004000800008000000400000020000040004000200060000000400001000080080000080000080000004000008000800040004000100000004000008000800000080000280018002100180000110000040800021000108008100880030000010800003000101020000020800009000004400090008040400100480006400081020040a00012002022081202324000040004000102000084000018000022000088000300001800011000110003000420030000e0000001000040000008000004000010000020002000100010000400000010000020000008000200100000020000408800202000802040008800008400000500002801080044000408010004100040022000010000020000008000200000800040008000008000000400000800080004000400010000200000400000400000300008080001020002400200808010001100001800009000108002800810084000000100000040001000804040200040400068006012180024c01480c620023000b8880f0101e90080008000010000004000100000400020004000004000000200000400040002000200008000080000002000001000000400008000080004000800000800100000080000004000004000400040030000000080001000200008080000050000110080204100004000104000080200004400050202004400000010000004000100080004000004800024000004200002000108000210011001080048001a010002000000c00000c0000030000a0040202010002400012000402000201000014000018001800160004040001010000c00200210004002040082000410000408080020040040006000202020200820000040004020002400400200402000082000300004040200810008010080050000820020040604000200000800000200000100002000001000004002000080002000001000000080000080008000900 else 0x800000800080001000100000020000010000040000080008000400040000020002000060000080000800010000008000002000020000001000002000200004000002000020000020002000040000080000020000800400000200020000004400022000048000010001200180000c000c000780000400001000000400000020000200002000002000200004000400000080000100008000800040000000020000040004000080010000000200800000200008000000400000400040000800200006000000004000048000c000104000480240004080012000001100200100090001040100800500038000000008000010001000080002000100000008000010000004000100000401000010000200006000000010000200004000000200000400040000800000400004002000002000200002000040000c0000040000100000040001020080088020300019000032008088400300180800141000b00032012400000100020200028000204000011000060010100480002080000440000c0004040404004400604000080000030000820002008000a00000a0000a00102004100000a00001080081002800028003000001000000400010200804080841000880020060004c0000600202810003000b000070025001e000000080010000004000002000000800010008000200000040000020000200000200020002001800000400000100004000200200010800060000088000220000c00202002004000c000180090003800000000800009000180008080808000900088000440000120004040001010000c00011002080310000800000400000080000040000100000200020001000040000002000002000200004002000080000040000100000080000004000048000c00240001200000180002200410002100000a00021030100000040000800080000010000008000080040000040000020000008000100080004000040000c000000008000090005000028004400011002000820000801080008404000110004002200022001200010000002000000100000100010000200020000004000002000008000010001000080008000180002000008040000880020020004800402000508020210021080081002812200b0011010113007121010000020000008000200000010000040002000004000001000020010000400020000200002000000008000002000080040200050006020042408800300480a024a0301060380145884068280c28040000100001200030001410101202022089000441000504002808008202400180006200418062800020000208004004002001000420000a0000220000600024000441000040804010080208002800000080008000100000020000001000001000100002000200000004000010000020002000100030000004000040000004000010000020002000040008000002000100000008000008000800080018000002000000800000200008004000400001000001000000200000100000400000800080004000400010000006000002a00200208028014420046081202102050800830080581009101015000d10138002000000400000100000040001000800000400040000008000004000010000020002000100030000000800000200008004020002080200100050000820080081000101010000c000a00030000e000010000021000004400008300804402140002080081800424000410000a4012008404100488010900)) else (if index < 6 then (if index < 5 then 0x4000008000400040000020000001000010000100000100010000200080000080008000180000080000008000100000008000010001000080008000008000002000000800020010001000030000000100000280000280101000c00042000a00006000010200001400002100004802020210007000010004004004000480040801000800480005000020200001400042000a000104018000810018000000020000008000200100020000008000000100008000010000004000080040000080020000600000400000100001000000080000100010000200040000000800008000008000800010004000040000200000800000080000100000040001000800000800008000000400000800080001000200040000000100002000840002800100800040400008100006000030001020202020100005000180013000000100001080001080200120010004200140004010000a000000500001400050000810201006100000200002000000100000200020000400080008000001000000080000080008000100040000c000004000001000002000200010000040000010000100000008000010001000020000010000100080000004000014000c000410020004080080040000100010080100020080400024000600040001010000020000400040001000000800000040000100008000010000004000080040002100030000d00000200008000000200000400000100002001000004000400004000000400000800000200008004000000200000a000600084003000004400001020010042004802201020500202800420210044404040400004000002000000400000a000408004010001200082000820040020402000040010080408000800000800000100000200000080001000800002000200002000000200000400000100004002000020000004000002000008000010001000080000800040000400000040000080000020000800400040000020000800000400000020000080004000008000002000040020000080008000080006000004000004000200000080000004000010000800001000000400008004000010001000010000c000000020000008000200100010000008000001000002000000800010008000800000100010001800000200000080000100000040001000004000200000400000100002001000100000020002000300000200000800000100001000000080000100010000200000100001000001000100002000400040000000100002040401040004040200100400020100202001010004020802008040200020080200110000020000408200208000802040000880100020040400202020004004400408040004040040022000001000005000300002400400120102081080141000a08810212101804180480250114022242020100000040000002000020000200000200020000400080000020000010000200040002000060000080000800000400000100000080001000200004000001000000080000800008000008000800090002020000808008200100440000808080001100008801012200004020480061000301030100e100004000200002000000400008000002000008000004000001000020000200002000002000200020000200000010000010001000100000100020000008000080000004000008000800010002000800000001000020002000400000040000002000008000420000840004200204022000018001800070000 else 0x200000400040002800208010010040004008100002400840000500040082000808400230000080000080000004000010000040000080008000100001000002000200004000002000200010000002000000100000400820000440040010020200101008002002200104000240000080009007000000001000002000200004000040100000040000010000800001000000400000100004002000180000010000800000800000040000080008000100000080000800000800080008001000020000200000200000040000010000004000100000400020000040000010000200100008000002000100020000002000080100020100011000202000a0001040180000c00000208000500004040008800c00b40000000100001200030001010101000420080080040100048000802002002400200204000210010008000020000200010000020001000100000400080000100000020000008000002000080040003000000004000008000800010000100400000080000040004000004000001000000400010008000600000010000020000008000100080000100020000200000100000040000010000400200040000c00000800000800000100000200000080002001000001000010000000800001000100002000400100000040000020000008000102002080048000240000030000440000300000a00420000c00180024000008000020000010000040000020000008000100001000010000010001000020002000100002000000001000080000100000040000800400001000040000002000002000200004000400020000400000800000400000080000100008000200000100000200000080002000008000020010000800018000020000200000040000400000020000240014002080010800044000202000012000210021018100008000020000008000080000004000048002800410002100008800040400002400042004203020000800000200002000000300000a000210005000820004200011000080800004800084008406040000010000004000100080000040004000000800001000000400008000080020000080008000180001000010000002000000100000100010000200020000004000002000008004000010001000030000001000002000000800020010001000000800000100000200000080001000800002000200006000000080000020000800400040000020000004000008000002000040000400100000400040000c0000001000020002000100000040000002000008000400000800000200004002000008000800018000020000008000080000008000020000040004000080010000004000200000010000010001000100004000001000010000001000004000008000800010002000100000040000002000002000200020004000040000020000008000004000080010000004000080000004000040000400000400040004000002000004000200020000010000000800008000080040001000000100000200020004000040000001000010000000800001000100002000001000010008000800000100000040000800200002000000040000800210000a0002021001014000214008180400c0014080808040500034001600034000010000001000002000000800020010001000000800000100000280000280101000c0004200c2000000800008400008401000880080021000a00010080005000000280000a000280004081008010800) else (if index < 7 then 0x2000004000400028020084042040100840104200088006008120801880028080100a000c41010000200000200000200000810000810001000100400110000440000300000a00021001100188008000010000040000040000102000102000200020080022000088000060000140004200220031000008000004000001000020000200010000100004000001000000400010008000200002000080000010000008000004000001000020000200010000100004000001000000400010008000200004000000100000400000200002000002000200020000200008000002000000100000200020001000180002000020000004000040001000000100000200000080002000008000020000040004000200030000800002000000800008000200000020000040000010000400001000004000008000800040006000080000800010000008000008000020000008000100000400000200000800001000100008000c000100000040000010000004000100080002000000200000800000400001000002000200010001800000200000c00000500004000014000c0004100040041000800400040020040040104010200330000000100000200020001000100000400000008000400004000008000002000080040001000180000000400000a00000a00005002100088004400030000084000021000008400012008080240031000000004000048000c0025000480801028200408101800182000908030009040808210006040400820000080000900058004e0014280a00420900908604023000108101802108850104300082a0821040100000040000020000008000100001000080000800001000000400010008000020002000020000080000200000200000010000010001000100000100000400000200000800001000100008000c000080000800000400000020000020002000200000200000800000400001000002000200010001800020000800001000010000010000010000040800040800180008080008200020400050002040320000800000400000200000080001000010000800008000200000080000020000800400030000c00001000010800009000005000002200002c000600020a01060002080002820008600218014800b4000040000020000001000010000100000100010001000001000004000008000400020001000030000000008000080004000008000400040002000008000004000008000002000000800020010000c000000800400400088000024000410009000802000800800050000140005000c000c0000900018040000800000040000040004000400000400001000000800002000004000400020010000100003000000020001000100000400000080000800000040000040004000080000200000400000100002001020004000202020000880010010100108000088000108000840011000840002080400024000481204100000400000080000800000040000040004000080000200000100000400000800080004000600001000000800000400000100002000020001000010000020000008000200100000400080001000004000012000003000040880020a020180012280038800161000518002d000c100601400f000f80000100002000001000100800090000104000208000880012000108000220010080802041000cc00000010000004000100080002000040000008000100000002000008000010001000080008000c0000 else (if index < 8 then 0x80000800001000002000003000018000004800081000160002600023400052000a10105418b00008000010000008000080000004000008000800010000008000080000080008000100020003000000008000100020000002000001000004000008000800040002400012000600004000018000600000400004000008000002000080000040000020000400004000808001002000080040080808100800010000020004000008000002000008000004000001000020000200002000002000200004000800000100000600000a800428020090045000098000806080141020402201040880088021100814400004000002000020000001000010000800008001000002000000100000100010001000200006000000100000400000200004080003000030000120002100050008200140000900000a00041000e00000008000010000004000100000400020000040000010000200100000400020000040008000180000000400000100004000010000800001000000400008004000400000080004000100002000020000080000100000100000080010000004000000200000400040000800000400004002004040408040000040000080000020000800002000100000200000080001000800080002000004000004000200000080000004000004000400008000020000010000040000080008000400004000400010000100000020000800001000002000000100000100010000200000800001000000400008004000400030000008000010000000800000800080001000004000002000008000010001000080000800080006000000010000004000100080001000000200000800000400001000002000200010000100010000c0000010000400000800000100000200000080002000008000400000800000200004002000200018000008000080000020000200000010000010001000020000080000040000100000200020001000180002040008020004008040100003000082000a000050000104000180080200200410040102002200000001000002000200014000840020080080020040800402003020088020c0200484000450004208080000a00001100001800008080000480008400140000c00002200001800005000108008800c4000000400000800080005004010008020020008010200100800c08022008300805010020140018820200004800004400006000020200001200021000500003000008800006000014000420022003100140000300000880000c000040400002400042000a0000600001100000c00002800084004400620000100000080000020000400004000200002000004000001000040020000080004000040001000001000004000002000020000001000001000100002000008000004000010000020002000100018000040000020000010000004000080000800040000400000800000200008004000010000800010000010000004000002000040000400010000004000001000040000100000400200040000100002000000100000080000020000400204040200102000184000029000048020a0098000c08014020300810100000500000480000060000030002200202000300001800040400011000006000300090003800020400080200080080005000014000c000480002400001800000a0000a004004100401020022000040000400000800000800002040002040004000401000440001100000c000028000840044006200 else 0x100001000000200002000000100000500050000300000a00001080001400808006000110003800040000400000800000200002000000100000500070000340000a10001280101400c080260007100040000010000100000008000008000800010000044000280000420000500202001800044000e00000800002000000800000200008000020002000008000010000004000080040000100008000180000080000800000040000040004000080000020001000002000000800010008000020001000030000240000120000208000018000820012000044000220002400004100003001040024001200084000040000020000001000001000100002000000800040000080000020000400200000800040000c0000200000800000400004000000200000400040000800000400040000080000020000800400040000040000400000400001000001000006000002800028000090005000088000c00024001100038000010000040000080000200000200000c00000500005000012000a00011000180004800220007000001000002000008100008100010001004001100004400022000048002010021200980044000e04000100000100000400000200000080001000010000800008000010000004000100080001000030000040000480000300000208000480000900404001010000c00009000020400048006000110018800008000080000080000200000280000420000900006000110000240000080009000c00022003100002000020000040000080000200000280000420000900006000110000a40001080089004c0062200040000100000200000800000a0000108000240001800044000290000420002500302009800c4400040000080000200000280000420000900006000110000a00001080001400808006000110018800000400004000000200000400040000800000400004000004000400008000200002000040000c0000800000200000810000850001100180402110001440002a00014800101000320038000c00118400001000010000000800001000100002000001000010000010001000020000800008000800018000002000001000010000000800001000100002000001000010000010001000020000800020000600000800000800000800001000000400010000040002000004000001000020010000040002000c0000020000200000200000100000080000020000400200000020000200000200020000400080018000004000040000040000020000200000010000100008000080010100020040001000801010101010000800008000008000008000020000010000004000080000800008004008080800010002020102000200002000004000008000008000020000010000204002180405800809000148022840414022c0004000010000020000020000080000040000010000200002000020010020202000040008080408000400000800000400004000000200000400040000800008001010002004000100080101010081000000100000500030001240102811021202900414008286001830004a01011082201600a0c0312020000200000a00060000480001020000c0020200880414040182000860000a1001028014100e240002000020000020000020000080000040000010000200002000020000020002000040008000c0000)))) else 0

private def readByte (word : Nat → Nat) (address : Nat) : Nat :=
  (word (address / 256) >>> (8 * (address % 256))) &&& 0xff

private def readHalf (word : Nat → Nat) (address : Nat) : Nat :=
  readByte word address + 256 * readByte word (address + 1)

private def findPhase (phase : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, index =>
    let current := readByte entryWord (7 * index)
    if phase = current then index + 1
    else if phase < current then 0 else findPhase phase fuel (index + 1)

private def readCode (word : Nat → Nat) (width index : Nat) : Nat :=
  (word (index / 32) >>> (width * (index % 32))) &&& ((1 <<< width) - 1)

def plansAt (position phase slot : Nat) : Nat :=
  let start := readHalf startWord (2 * position)
  let stop := readHalf startWord (2 * (position + 1))
  match findPhase phase (stop - start) start with
  | 0 => 0
  | entry + 1 =>
    let index := readHalf entryWord (7 * entry + 1 + 2 * slot)
    if slot = 0 then readCode threeWord 63 index
    else if slot = 1 then readCode sevenWord 147 index
    else readCode fifteenWord 315 index

end W402.Seeded.LayerData

/- Complete finite rooted certificate for marked diagram 2139. -/
namespace W402.Seeded.Diagram2139
open W402.GrowthProgram W402.ConcreteMemo W402.MemoProof

def root : Board := ⟨13, 0x1000010000004000080000400000a000902000a040100a0002500040900014000024⟩

def edges : List (Nat × Nat) := [(2, 0), (3, 2), (4, 1), (4, 3), (5, 0), (6, 1), (7, 3), (7, 5), (8, 6), (9, 5), (10, 2), (11, 6), (12, 4)]

def pivotWord (index : Nat) : Nat :=
  if index = 0 then 0x0e37b596cba5b2b020c85946424ea4d24ea493994d244aa97089368a26011017241a68090990db6454491531b65b1247c8c36de040254a9b75b72830976db5d0f3db6b819d32084574bf48819004926441694105b5c6c8b6882c56d7080072489802db58052b6eb75b5cb0c2a64941228a8401498092540920136d46db75badb70474b2dba924f5758c342e152b18747b948b81701949acc31d0da0e925920b8c40d5b77328886da100114e15da2dc5b921d276925b00a4b32a3b154516ed6bdb66d8804d921940232db8b46bbd562bec88e0c879dc2ad6947040dd640185546db9248cb20aa1b41bced0315702b2b1536fcdb3f2b8a05dc3f29d6dc99fddf80195a805259db695c61911dfd34d6c076df6c3e95ada61f6f5d56db580fb93369265fbc7f24d977787308 else 0

def noReference (_ : Nat) : Nat := 0x7fffff0000

def plansAt := W402.Seeded.LayerData.plansAt

def base : Program Board (Nat → Nat) :=
  {W402.OrientedMemo.orientedProgram (fun _ => false) plansAt pivotWord noReference with
    embeds := fun _ _ _ => false}

namespace Segments

def segmentProgram : Program Board (Nat → Nat) :=
  base.closeWhen W402.Seeded.Negative2467.contains

def board4 : Board := ⟨20, 0x10000040000800002000000800002000c020000010000100c0004030080000400080a000902000a040100a0002500040900014000024⟩
def board27 : Board := ⟨19, 0x40000800002400000800002000c02000001000010050004030080000400080a000902000a040100a0002500040900014000024⟩
def board32 : Board := ⟨19, 0x40000800002000000800006000c02000001000010044004030080000400080a000902000a040100a0002500040900014000024⟩
def board37 : Board := ⟨18, 0x800002400000800006000c02000001000010014004030080000400080a000902000a040100a0002500040900014000024⟩
def board41 : Board := ⟨19, 0x40000800002000000800002000c12000001000010042004030080000400080a000902000a040100a0002500040900014000024⟩
def board46 : Board := ⟨18, 0x800002400000800002000c12000001000010012004030080000400080a000902000a040100a0002500040900014000024⟩
def board54 : Board := ⟨18, 0x800002000000800006000c12000001000010006004030080000400080a000902000a040100a0002500040900014000024⟩
def board60 : Board := ⟨19, 0x40000800002000000800002000c02000001000010040204031080000400080a000902000a040100a0002500040900014000024⟩
def board67 : Board := ⟨18, 0x800002400000800002000c02000001000010010204031080000400080a000902000a040100a0002500040900014000024⟩
def board72 : Board := ⟨18, 0x800002000000800006000c02000001000010004204031080000400080a000902000a040100a0002500040900014000024⟩
def board79 : Board := ⟨19, 0x40000800002000000800002000c02000001000010040104030080004400080a000902000a040100a0002500040900014000024⟩
def board91 : Board := ⟨18, 0x800002400000800002000c02000001000010010104030080004400080a000902000a040100a0002500040900014000024⟩
def board96 : Board := ⟨18, 0x800002000000800006000c02000001000010004104030080004400080a000902000a040100a0002500040900014000024⟩
def board102 : Board := ⟨18, 0x800002000000800002000c02000001000010000304031080004400080a000902000a040100a0002500040900014000024⟩
def board112 : Board := ⟨19, 0x40000800002000000800002000c0200000100001004000c030080000400080a000902000a040100a0012500040900014000024⟩
def board117 : Board := ⟨18, 0x800002000000800006000c0200000100001000400c030080000400080a000902000a040100a0012500040900014000024⟩
def board121 : Board := ⟨18, 0x800002000000800002000c0200000100001000020c031080000400080a000902000a040100a0012500040900014000024⟩
def board126 : Board := ⟨18, 0x800002000000800002000c0200000100001000010c030080004400080a000902000a040100a0012500040900014000024⟩
def board3 : Board := ⟨18, 0x800002000000800002000c02000001000010000004030080000400080a000902000a040100a0002500040900014000024⟩
def board139 : Board := ⟨20, 0x800002000030100002000000800002000412000001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board149 : Board := ⟨19, 0x2000010900002000000800002000c12000001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board152 : Board := ⟨19, 0x2000010500002000000800002000412002001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board155 : Board := ⟨18, 0xd00002000000800002000c12002001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board161 : Board := ⟨19, 0x20000101800020000008000020004120000010000100220040b0080000400080a000902000a040100a0002500040900014000024⟩
def board138 : Board := ⟨18, 0x100002000000800002000412000001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board169 : Board := ⟨18, 0x4000022400000800002000412000001000010012004030080000400080a000902000a040100a0002500040900014000024⟩
def board186 : Board := ⟨17, 0x3400000800002000412001001000010012004030080000400080a000902000a040100a0002500040900014000024⟩
def board168 : Board := ⟨17, 0x2400000800002000412000001000010012004030080000400080a000902000a040100a0002500040900014000024⟩
def board206 : Board := ⟨17, 0x2000000800006000412000001000010006004030080000400080a000902000a040100a0002500040900014000024⟩
def board137 : Board := ⟨17, 0x2000000800002000412000001000010002004030080000400080a000902000a040100a0002500040900014000024⟩
def board219 : Board := ⟨19, 0x100000400002000000800002000406006001000010000004030080020400080a000902000a040100a0002500040900014000024⟩
def board243 : Board := ⟨18, 0x400003000000800002000406003001000010000004030080020400080a000902000a040100a0002500040900014000024⟩
def board250 : Board := ⟨18, 0x400002000000800002000406002021000010000004034080020400080a000902000a040100a0002500040900014000024⟩
def board258 : Board := ⟨17, 0x3000000800002000406001021000010000004034080020400080a000902000a040100a0002500040900014000024⟩
def board262 : Board := ⟨18, 0x400002000000800002000406002011000010000004030080030400080a000902000a040100a0002500040900014000024⟩
def board270 : Board := ⟨17, 0x2000000800002000406000031000010000004034080030400080a000902000a040100a0002500040900014000024⟩
def board218 : Board := ⟨17, 0x2000000800002000406000001000010000004030080020400080a000902000a040100a0002500040900014000024⟩
def board274 : Board := ⟨17, 0x2000000800002000402200001000010000004030080000400080a000902000a040100a0082500040900014000024⟩
def board290 : Board := ⟨16, 0x800002000006200001000010000004030080020400080a000902000a040100a0082500040900014000024⟩
def board2 : Board := ⟨16, 0x800002000002000001000010000004030080000400080a000902000a040100a0002500040900014000024⟩
def board312 : Board := ⟨19, 0x200000800004000010000182001802000021000010000004014080000400080a000902000a040100a0002500040900014000024⟩
def board325 : Board := ⟨18, 0x800004000010000182000812000021000010002004014080000400080a000902000a040100a0002500040900014000024⟩
def board334 : Board := ⟨18, 0x800004000010000182000806000021000010000004014080020400080a000902000a040100a0002500040900014000024⟩
def board345 : Board := ⟨18, 0x800004000010000182000802200021000010000004014080000400080a000902000a040100a0082500040900014000024⟩
def board348 : Board := ⟨17, 0x4000010000182000006200021000010000004014080020400080a000902000a040100a0082500040900014000024⟩
def board311 : Board := ⟨17, 0x4000010000182000002000021000010000004014080000400080a000902000a040100a0002500040900014000024⟩
def board352 : Board := ⟨16, 0x10000086000002000021000010004004014080000400080a000902000a040100a0002500040900014000024⟩
def board364 : Board := ⟨16, 0x10000083000002000021000010000004014080040400080a000902000a040100a0002500040900014000024⟩
def board384 : Board := ⟨16, 0x10000082080002000021000010000004014080000400080a000902000a040100a0102500040900014000024⟩
def board396 : Board := ⟨15, 0x3080002000021000010000004014080040400080a000902000a040100a0102500040900014000024⟩
def board310 : Board := ⟨15, 0x2000002000021000010000004014080000400080a000902000a040100a0002500040900014000024⟩
def board406 : Board := ⟨18, 0x20000080000c1000002000002000001000010008204011080000400080a000902000a040100a0002500040900014000024⟩
def board428 : Board := ⟨17, 0x8000049000002000202000001000010008204011080000400080a000902000a040100a0002500040900014000024⟩
def board439 : Board := ⟨17, 0x8000041800002000002000001000010008204031080000400080a000902000a040100a0002500040900014000024⟩
def board405 : Board := ⟨16, 0x1000002000002000001000010008204011080000400080a000902000a040100a0002500040900014000024⟩
def board450 : Board := ⟨16, 0x10000086000002000001000010004204011080000400080a000902000a040100a0002500040900014000024⟩
def board449 : Board := ⟨15, 0x6000002000001000010004204011080000400080a000902000a040100a0002500040900014000024⟩
def board476 : Board := ⟨18, 0x20000080000c0400002000002000001000010000304011080084400080a000902000a040100a0002500040900014000024⟩
def board489 : Board := ⟨17, 0x8000044400002000002000801000010000304011080084400080a000902000a040100a0002500040900014000024⟩
def board501 : Board := ⟨17, 0x8000040600002000002000001000010000304011080084400280a000902000a040100a0002500040900014000024⟩
def board475 : Board := ⟨16, 0x400002000002000001000010000304011080084400080a000902000a040100a0002500040900014000024⟩
def board504 : Board := ⟨15, 0x2000006000001000010000304011080024400080a000902000a040100a0002500040900014000024⟩
def board474 : Board := ⟨15, 0x2000002000001000010000304011080004400080a000902000a040100a0002500040900014000024⟩
def board512 : Board := ⟨19, 0x20000080000400001000018200180200000100001000020c011080000400080a000902000a040100a0012500040900014000024⟩
def board521 : Board := ⟨18, 0x80000400001000018200080600000100001000020c011080020400080a000902000a040100a0012500040900014000024⟩
def board528 : Board := ⟨18, 0x80000400001000018200080220000100001000020c011080000400080a000902000a040100a0092500040900014000024⟩
def board536 : Board := ⟨17, 0x400001000018200000620000100001000020c011080020400080a000902000a040100a0092500040900014000024⟩
def board511 : Board := ⟨17, 0x400001000018200000200000100001000020c011080000400080a000902000a040100a0012500040900014000024⟩
def board510 : Board := ⟨15, 0x200000200000100001000020c011080000400080a000902000a040100a0012500040900014000024⟩
def board404 : Board := ⟨15, 0x2000002000001000010000204011080000400080a000902000a040100a0002500040900014000024⟩
def board548 : Board := ⟨17, 0x4000010000184000002000021000010004204005080000400080a000902000a040100a0002500040900014000024⟩
def board565 : Board := ⟨16, 0x10000086000002000021000010004204015080000400080a000902000a040100a0002500040900014000024⟩
def board547 : Board := ⟨15, 0x4000002000021000010004204005080000400080a000902000a040100a0002500040900014000024⟩
def board572 : Board := ⟨14, 0x2000021000010000304005080004400080a000902000a040100a0002500040900014000024⟩
def board546 : Board := ⟨14, 0x2000021000010000204005080000400080a000902000a040100a0002500040900014000024⟩
def board581 : Board := ⟨15, 0x2000002000001000010000004010280000400088a000902000a040100a0002500040900014000024⟩
def board582 : Board := ⟨14, 0x2000001000010000204001280000400088a000902000a040100a0002500040900014000024⟩
def board1 : Board := ⟨14, 0x2000001000010000004000080000400080a000902000a040100a0002500040900014000024⟩
def board583 : Board := ⟨13, 0x1000010000004000280000400008a000902000a040100a0002500040900014000024⟩
def board587 : Board := ⟨19, 0x80000200001000004000002000008001801018010000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board611 : Board := ⟨18, 0x200001000004000002000028001801008810000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board620 : Board := ⟨18, 0x200001000004000002000008001881008410000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board629 : Board := ⟨18, 0x200001000004000002000008001801008050000004018080008c00004a000902000a040100a0002500040900014000024⟩
def board636 : Board := ⟨17, 0x1000004000002000028001801000850000004018080008c00004a000902000a040100a0002500040900014000024⟩
def board642 : Board := ⟨17, 0x1000004000002000008001881000450000004018080008c00004a000902000a040100a0002500040900014000024⟩
def board586 : Board := ⟨17, 0x1000004000002000008001801000010000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board650 : Board := ⟨17, 0x800004000002000008000881004410000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board668 : Board := ⟨16, 0x4000002000008000881000450000004018080008c00004a000902000a040100a0002500040900014000024⟩
def board649 : Board := ⟨16, 0x4000002000008000881000410000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board682 : Board := ⟨16, 0x4000002000008000801800010000004018080000c00004a000902000a040100a0042500040900014000024⟩
def board689 : Board := ⟨15, 0x2000008000081800410000004018080000c00004a000902000a040100a0042500040900014000024⟩
def board585 : Board := ⟨15, 0x2000008000001000010000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board705 : Board := ⟨18, 0x800002000001000001000c08000001000010008204009080040c00004a000902000a040100a0002500040900014000024⟩
def board718 : Board := ⟨17, 0x2000001000001000428000001000810008204009080040c00004a000902000a040100a0002500040900014000024⟩
def board725 : Board := ⟨17, 0x200000100000100041800000100001000a204009080040c00004a000902000a040100a0002500040900014000024⟩
def board704 : Board := ⟨16, 0x1000001000008000001000010008204009080040c00004a000902000a040100a0002500040900014000024⟩
def board731 : Board := ⟨15, 0x1000018000001000010002204009080040c00004a000902000a040100a0002500040900014000024⟩
def board746 : Board := ⟨15, 0x100000800000100001000020c009080040c00004a000902000a040100a0012500040900014000024⟩
def board703 : Board := ⟨15, 0x1000008000001000010000204009080040c00004a000902000a040100a0002500040900014000024⟩
def board760 : Board := ⟨14, 0x8000001000050000204009080008c00004a000902000a040100a0002500040900014000024⟩
def board781 : Board := ⟨14, 0x8000001000010000204009080000c80004a000902000a040100a0006500040900014000024⟩
def board702 : Board := ⟨14, 0x8000001000010000204009080000c00004a000902000a040100a0002500040900014000024⟩
def board801 : Board := ⟨14, 0x8000001000010000004008280000c0000ca000902000a040100a0002500040900014000024⟩
def board802 : Board := ⟨13, 0x1000010000204001280000c0000ca000902000a040100a0002500040900014000024⟩
def board584 : Board := ⟨13, 0x1000010000004000080000c00004a000902000a040100a0002500040900014000024⟩
def board0 : Board := root

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit4 :
    segmentProgram.visit 6 board4 ⟨4, 12, .empty⟩ = some ⟨27, 84, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit27 :
    segmentProgram.visit 6 board27 ⟨27, 84, .empty⟩ = some ⟨32, 100, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit32 :
    segmentProgram.visit 6 board32 ⟨32, 100, .empty⟩ = some ⟨37, 115, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit37 :
    segmentProgram.visit 6 board37 ⟨37, 115, .empty⟩ = some ⟨41, 127, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit41 :
    segmentProgram.visit 6 board41 ⟨41, 127, .empty⟩ = some ⟨46, 143, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit46 :
    segmentProgram.visit 6 board46 ⟨46, 143, .empty⟩ = some ⟨54, 167, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit54 :
    segmentProgram.visit 6 board54 ⟨54, 167, .empty⟩ = some ⟨60, 185, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit60 :
    segmentProgram.visit 6 board60 ⟨60, 185, .empty⟩ = some ⟨67, 207, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit67 :
    segmentProgram.visit 6 board67 ⟨67, 207, .empty⟩ = some ⟨72, 222, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit72 :
    segmentProgram.visit 6 board72 ⟨72, 222, .empty⟩ = some ⟨79, 243, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit79 :
    segmentProgram.visit 6 board79 ⟨79, 243, .empty⟩ = some ⟨91, 280, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit91 :
    segmentProgram.visit 6 board91 ⟨91, 280, .empty⟩ = some ⟨96, 295, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit96 :
    segmentProgram.visit 6 board96 ⟨96, 295, .empty⟩ = some ⟨102, 313, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit102 :
    segmentProgram.visit 6 board102 ⟨102, 313, .empty⟩ = some ⟨112, 343, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit112 :
    segmentProgram.visit 6 board112 ⟨112, 343, .empty⟩ = some ⟨117, 359, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit117 :
    segmentProgram.visit 6 board117 ⟨117, 359, .empty⟩ = some ⟨121, 371, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit121 :
    segmentProgram.visit 6 board121 ⟨121, 371, .empty⟩ = some ⟨126, 386, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit126 :
    segmentProgram.visit 6 board126 ⟨126, 386, .empty⟩ = some ⟨137, 419, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split3 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board3 3 9) [board4, board27, board32, board37, board41, board46, board54, board60, board67, board72, board79, board91, board96, board102, board112, board117, board121, board126] 12 = true := by
  decide +kernel

theorem visit3 :
    segmentProgram.visit 7 board3 ⟨3, 9, .empty⟩ = some ⟨137, 419, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board3 3 9 12
    [board4, board27, board32, board37, board41, board46, board54, board60, board67, board72, board79, board91, board96, board102, board112, board117, board121, board126] ⟨137, 419, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split3) rfl
    (W402.MemoSegments.forest_cons visit4 (W402.MemoSegments.forest_cons visit27 (W402.MemoSegments.forest_cons visit32 (W402.MemoSegments.forest_cons visit37 (W402.MemoSegments.forest_cons visit41 (W402.MemoSegments.forest_cons visit46 (W402.MemoSegments.forest_cons visit54 (W402.MemoSegments.forest_cons visit60 (W402.MemoSegments.forest_cons visit67 (W402.MemoSegments.forest_cons visit72 (W402.MemoSegments.forest_cons visit79 (W402.MemoSegments.forest_cons visit91 (W402.MemoSegments.forest_cons visit96 (W402.MemoSegments.forest_cons visit102 (W402.MemoSegments.forest_cons visit112 (W402.MemoSegments.forest_cons visit117 (W402.MemoSegments.forest_cons visit121 (W402.MemoSegments.forest_cons visit126 rfl))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit139 :
    segmentProgram.visit 5 board139 ⟨139, 425, .empty⟩ = some ⟨149, 455, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit149 :
    segmentProgram.visit 5 board149 ⟨149, 455, .empty⟩ = some ⟨152, 464, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit152 :
    segmentProgram.visit 5 board152 ⟨152, 464, .empty⟩ = some ⟨155, 473, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit155 :
    segmentProgram.visit 5 board155 ⟨155, 473, .empty⟩ = some ⟨161, 491, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit161 :
    segmentProgram.visit 5 board161 ⟨161, 491, .empty⟩ = some ⟨168, 512, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split138 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board138 138 422) [board139, board149, board152, board155, board161] 425 = true := by
  decide +kernel

theorem visit138 :
    segmentProgram.visit 6 board138 ⟨138, 422, .empty⟩ = some ⟨168, 512, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board138 138 422 425
    [board139, board149, board152, board155, board161] ⟨168, 512, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split138) rfl
    (W402.MemoSegments.forest_cons visit139 (W402.MemoSegments.forest_cons visit149 (W402.MemoSegments.forest_cons visit152 (W402.MemoSegments.forest_cons visit155 (W402.MemoSegments.forest_cons visit161 rfl)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit169 :
    segmentProgram.visit 5 board169 ⟨169, 515, .empty⟩ = some ⟨186, 566, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit186 :
    segmentProgram.visit 5 board186 ⟨186, 566, .empty⟩ = some ⟨206, 625, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split168 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board168 168 512) [board169, board186] 515 = true := by
  decide +kernel

theorem visit168 :
    segmentProgram.visit 6 board168 ⟨168, 512, .empty⟩ = some ⟨206, 625, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board168 168 512 515
    [board169, board186] ⟨206, 625, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split168) rfl
    (W402.MemoSegments.forest_cons visit169 (W402.MemoSegments.forest_cons visit186 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit206 :
    segmentProgram.visit 6 board206 ⟨206, 625, .empty⟩ = some ⟨218, 661, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split137 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board137 137 419) [board138, board168, board206] 422 = true := by
  decide +kernel

theorem visit137 :
    segmentProgram.visit 7 board137 ⟨137, 419, .empty⟩ = some ⟨218, 661, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board137 137 419 422
    [board138, board168, board206] ⟨218, 661, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split137) rfl
    (W402.MemoSegments.forest_cons visit138 (W402.MemoSegments.forest_cons visit168 (W402.MemoSegments.forest_cons visit206 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit219 :
    segmentProgram.visit 6 board219 ⟨219, 664, .empty⟩ = some ⟨243, 737, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit243 :
    segmentProgram.visit 6 board243 ⟨243, 737, .empty⟩ = some ⟨250, 758, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit250 :
    segmentProgram.visit 6 board250 ⟨250, 758, .empty⟩ = some ⟨258, 782, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit258 :
    segmentProgram.visit 6 board258 ⟨258, 782, .empty⟩ = some ⟨262, 794, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit262 :
    segmentProgram.visit 6 board262 ⟨262, 794, .empty⟩ = some ⟨270, 818, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit270 :
    segmentProgram.visit 6 board270 ⟨270, 818, .empty⟩ = some ⟨274, 830, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split218 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board218 218 661) [board219, board243, board250, board258, board262, board270] 664 = true := by
  decide +kernel

theorem visit218 :
    segmentProgram.visit 7 board218 ⟨218, 661, .empty⟩ = some ⟨274, 830, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board218 218 661 664
    [board219, board243, board250, board258, board262, board270] ⟨274, 830, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split218) rfl
    (W402.MemoSegments.forest_cons visit219 (W402.MemoSegments.forest_cons visit243 (W402.MemoSegments.forest_cons visit250 (W402.MemoSegments.forest_cons visit258 (W402.MemoSegments.forest_cons visit262 (W402.MemoSegments.forest_cons visit270 rfl))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit274 :
    segmentProgram.visit 7 board274 ⟨274, 830, .empty⟩ = some ⟨290, 879, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit290 :
    segmentProgram.visit 7 board290 ⟨290, 879, .empty⟩ = some ⟨310, 936, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split2 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board2 2 6) [board3, board137, board218, board274, board290] 9 = true := by
  decide +kernel

theorem visit2 :
    segmentProgram.visit 8 board2 ⟨2, 6, .empty⟩ = some ⟨310, 936, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board2 2 6 9
    [board3, board137, board218, board274, board290] ⟨310, 936, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split2) rfl
    (W402.MemoSegments.forest_cons visit3 (W402.MemoSegments.forest_cons visit137 (W402.MemoSegments.forest_cons visit218 (W402.MemoSegments.forest_cons visit274 (W402.MemoSegments.forest_cons visit290 rfl)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit312 :
    segmentProgram.visit 6 board312 ⟨312, 942, .empty⟩ = some ⟨325, 982, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit325 :
    segmentProgram.visit 6 board325 ⟨325, 982, .empty⟩ = some ⟨334, 1009, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit334 :
    segmentProgram.visit 6 board334 ⟨334, 1009, .empty⟩ = some ⟨345, 1042, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit345 :
    segmentProgram.visit 6 board345 ⟨345, 1042, .empty⟩ = some ⟨348, 1051, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit348 :
    segmentProgram.visit 6 board348 ⟨348, 1051, .empty⟩ = some ⟨352, 1063, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split311 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board311 311 939) [board312, board325, board334, board345, board348] 942 = true := by
  decide +kernel

theorem visit311 :
    segmentProgram.visit 7 board311 ⟨311, 939, .empty⟩ = some ⟨352, 1063, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board311 311 939 942
    [board312, board325, board334, board345, board348] ⟨352, 1063, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split311) rfl
    (W402.MemoSegments.forest_cons visit312 (W402.MemoSegments.forest_cons visit325 (W402.MemoSegments.forest_cons visit334 (W402.MemoSegments.forest_cons visit345 (W402.MemoSegments.forest_cons visit348 rfl)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit352 :
    segmentProgram.visit 7 board352 ⟨352, 1063, .empty⟩ = some ⟨364, 1099, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit364 :
    segmentProgram.visit 7 board364 ⟨364, 1099, .empty⟩ = some ⟨384, 1159, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit384 :
    segmentProgram.visit 7 board384 ⟨384, 1159, .empty⟩ = some ⟨396, 1195, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit396 :
    segmentProgram.visit 7 board396 ⟨396, 1195, .empty⟩ = some ⟨404, 1219, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split310 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board310 310 936) [board311, board352, board364, board384, board396] 939 = true := by
  decide +kernel

theorem visit310 :
    segmentProgram.visit 8 board310 ⟨310, 936, .empty⟩ = some ⟨404, 1219, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board310 310 936 939
    [board311, board352, board364, board384, board396] ⟨404, 1219, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split310) rfl
    (W402.MemoSegments.forest_cons visit311 (W402.MemoSegments.forest_cons visit352 (W402.MemoSegments.forest_cons visit364 (W402.MemoSegments.forest_cons visit384 (W402.MemoSegments.forest_cons visit396 rfl)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit406 :
    segmentProgram.visit 6 board406 ⟨406, 1225, .empty⟩ = some ⟨428, 1291, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit428 :
    segmentProgram.visit 6 board428 ⟨428, 1291, .empty⟩ = some ⟨439, 1324, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit439 :
    segmentProgram.visit 6 board439 ⟨439, 1324, .empty⟩ = some ⟨449, 1354, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split405 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board405 405 1222) [board406, board428, board439] 1225 = true := by
  decide +kernel

theorem visit405 :
    segmentProgram.visit 7 board405 ⟨405, 1222, .empty⟩ = some ⟨449, 1354, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board405 405 1222 1225
    [board406, board428, board439] ⟨449, 1354, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split405) rfl
    (W402.MemoSegments.forest_cons visit406 (W402.MemoSegments.forest_cons visit428 (W402.MemoSegments.forest_cons visit439 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit450 :
    segmentProgram.visit 6 board450 ⟨450, 1357, .empty⟩ = some ⟨474, 1429, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split449 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board449 449 1354) [board450] 1357 = true := by
  decide +kernel

theorem visit449 :
    segmentProgram.visit 7 board449 ⟨449, 1354, .empty⟩ = some ⟨474, 1429, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board449 449 1354 1357
    [board450] ⟨474, 1429, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split449) rfl
    (W402.MemoSegments.forest_cons visit450 rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit476 :
    segmentProgram.visit 5 board476 ⟨476, 1435, .empty⟩ = some ⟨489, 1474, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit489 :
    segmentProgram.visit 5 board489 ⟨489, 1474, .empty⟩ = some ⟨501, 1510, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit501 :
    segmentProgram.visit 5 board501 ⟨501, 1510, .empty⟩ = some ⟨504, 1519, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split475 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board475 475 1432) [board476, board489, board501] 1435 = true := by
  decide +kernel

theorem visit475 :
    segmentProgram.visit 6 board475 ⟨475, 1432, .empty⟩ = some ⟨504, 1519, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board475 475 1432 1435
    [board476, board489, board501] ⟨504, 1519, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split475) rfl
    (W402.MemoSegments.forest_cons visit476 (W402.MemoSegments.forest_cons visit489 (W402.MemoSegments.forest_cons visit501 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit504 :
    segmentProgram.visit 6 board504 ⟨504, 1519, .empty⟩ = some ⟨510, 1536, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split474 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board474 474 1429) [board475, board504] 1432 = true := by
  decide +kernel

theorem visit474 :
    segmentProgram.visit 7 board474 ⟨474, 1429, .empty⟩ = some ⟨510, 1536, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board474 474 1429 1432
    [board475, board504] ⟨510, 1536, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split474) rfl
    (W402.MemoSegments.forest_cons visit475 (W402.MemoSegments.forest_cons visit504 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit512 :
    segmentProgram.visit 5 board512 ⟨512, 1542, .empty⟩ = some ⟨521, 1569, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit521 :
    segmentProgram.visit 5 board521 ⟨521, 1569, .empty⟩ = some ⟨528, 1590, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit528 :
    segmentProgram.visit 5 board528 ⟨528, 1590, .empty⟩ = some ⟨536, 1614, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit536 :
    segmentProgram.visit 5 board536 ⟨536, 1614, .empty⟩ = some ⟨546, 1643, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split511 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board511 511 1539) [board512, board521, board528, board536] 1542 = true := by
  decide +kernel

theorem visit511 :
    segmentProgram.visit 6 board511 ⟨511, 1539, .empty⟩ = some ⟨546, 1643, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board511 511 1539 1542
    [board512, board521, board528, board536] ⟨546, 1643, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split511) rfl
    (W402.MemoSegments.forest_cons visit512 (W402.MemoSegments.forest_cons visit521 (W402.MemoSegments.forest_cons visit528 (W402.MemoSegments.forest_cons visit536 rfl))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split510 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board510 510 1536) [board511] 1539 = true := by
  decide +kernel

theorem visit510 :
    segmentProgram.visit 7 board510 ⟨510, 1536, .empty⟩ = some ⟨546, 1643, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board510 510 1536 1539
    [board511] ⟨546, 1643, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split510) rfl
    (W402.MemoSegments.forest_cons visit511 rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split404 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board404 404 1219) [board405, board449, board474, board510] 1222 = true := by
  decide +kernel

theorem visit404 :
    segmentProgram.visit 8 board404 ⟨404, 1219, .empty⟩ = some ⟨546, 1643, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board404 404 1219 1222
    [board405, board449, board474, board510] ⟨546, 1643, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split404) rfl
    (W402.MemoSegments.forest_cons visit405 (W402.MemoSegments.forest_cons visit449 (W402.MemoSegments.forest_cons visit474 (W402.MemoSegments.forest_cons visit510 rfl))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit548 :
    segmentProgram.visit 6 board548 ⟨548, 1649, .empty⟩ = some ⟨565, 1700, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit565 :
    segmentProgram.visit 6 board565 ⟨565, 1700, .empty⟩ = some ⟨572, 1721, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split547 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board547 547 1646) [board548, board565] 1649 = true := by
  decide +kernel

theorem visit547 :
    segmentProgram.visit 7 board547 ⟨547, 1646, .empty⟩ = some ⟨572, 1721, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board547 547 1646 1649
    [board548, board565] ⟨572, 1721, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split547) rfl
    (W402.MemoSegments.forest_cons visit548 (W402.MemoSegments.forest_cons visit565 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit572 :
    segmentProgram.visit 7 board572 ⟨572, 1721, .empty⟩ = some ⟨581, 1746, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split546 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board546 546 1643) [board547, board572] 1646 = true := by
  decide +kernel

theorem visit546 :
    segmentProgram.visit 8 board546 ⟨546, 1643, .empty⟩ = some ⟨581, 1746, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board546 546 1643 1646
    [board547, board572] ⟨581, 1746, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split546) rfl
    (W402.MemoSegments.forest_cons visit547 (W402.MemoSegments.forest_cons visit572 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit581 :
    segmentProgram.visit 8 board581 ⟨581, 1746, .empty⟩ = some ⟨582, 1746, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit582 :
    segmentProgram.visit 8 board582 ⟨582, 1746, .empty⟩ = some ⟨583, 1746, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split1 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board1 1 3) [board2, board310, board404, board546, board581, board582] 6 = true := by
  decide +kernel

theorem visit1 :
    segmentProgram.visit 9 board1 ⟨1, 3, .empty⟩ = some ⟨583, 1746, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 8 board1 1 3 6
    [board2, board310, board404, board546, board581, board582] ⟨583, 1746, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split1) rfl
    (W402.MemoSegments.forest_cons visit2 (W402.MemoSegments.forest_cons visit310 (W402.MemoSegments.forest_cons visit404 (W402.MemoSegments.forest_cons visit546 (W402.MemoSegments.forest_cons visit581 (W402.MemoSegments.forest_cons visit582 rfl))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit583 :
    segmentProgram.visit 9 board583 ⟨583, 1746, .empty⟩ = some ⟨584, 1746, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit587 :
    segmentProgram.visit 6 board587 ⟨587, 1755, .empty⟩ = some ⟨611, 1828, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit611 :
    segmentProgram.visit 6 board611 ⟨611, 1828, .empty⟩ = some ⟨620, 1855, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit620 :
    segmentProgram.visit 6 board620 ⟨620, 1855, .empty⟩ = some ⟨629, 1882, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit629 :
    segmentProgram.visit 6 board629 ⟨629, 1882, .empty⟩ = some ⟨636, 1903, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit636 :
    segmentProgram.visit 6 board636 ⟨636, 1903, .empty⟩ = some ⟨642, 1921, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit642 :
    segmentProgram.visit 6 board642 ⟨642, 1921, .empty⟩ = some ⟨649, 1942, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split586 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board586 586 1752) [board587, board611, board620, board629, board636, board642] 1755 = true := by
  decide +kernel

theorem visit586 :
    segmentProgram.visit 7 board586 ⟨586, 1752, .empty⟩ = some ⟨649, 1942, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board586 586 1752 1755
    [board587, board611, board620, board629, board636, board642] ⟨649, 1942, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split586) rfl
    (W402.MemoSegments.forest_cons visit587 (W402.MemoSegments.forest_cons visit611 (W402.MemoSegments.forest_cons visit620 (W402.MemoSegments.forest_cons visit629 (W402.MemoSegments.forest_cons visit636 (W402.MemoSegments.forest_cons visit642 rfl))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit650 :
    segmentProgram.visit 6 board650 ⟨650, 1945, .empty⟩ = some ⟨668, 1999, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit668 :
    segmentProgram.visit 6 board668 ⟨668, 1999, .empty⟩ = some ⟨682, 2040, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split649 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board649 649 1942) [board650, board668] 1945 = true := by
  decide +kernel

theorem visit649 :
    segmentProgram.visit 7 board649 ⟨649, 1942, .empty⟩ = some ⟨682, 2040, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board649 649 1942 1945
    [board650, board668] ⟨682, 2040, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split649) rfl
    (W402.MemoSegments.forest_cons visit650 (W402.MemoSegments.forest_cons visit668 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit682 :
    segmentProgram.visit 7 board682 ⟨682, 2040, .empty⟩ = some ⟨689, 2061, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit689 :
    segmentProgram.visit 7 board689 ⟨689, 2061, .empty⟩ = some ⟨702, 2100, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split585 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board585 585 1749) [board586, board649, board682, board689] 1752 = true := by
  decide +kernel

theorem visit585 :
    segmentProgram.visit 8 board585 ⟨585, 1749, .empty⟩ = some ⟨702, 2100, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board585 585 1749 1752
    [board586, board649, board682, board689] ⟨702, 2100, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split585) rfl
    (W402.MemoSegments.forest_cons visit586 (W402.MemoSegments.forest_cons visit649 (W402.MemoSegments.forest_cons visit682 (W402.MemoSegments.forest_cons visit689 rfl))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit705 :
    segmentProgram.visit 5 board705 ⟨705, 2109, .empty⟩ = some ⟨718, 2148, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit718 :
    segmentProgram.visit 5 board718 ⟨718, 2148, .empty⟩ = some ⟨725, 2169, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit725 :
    segmentProgram.visit 5 board725 ⟨725, 2169, .empty⟩ = some ⟨731, 2187, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split704 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board704 704 2106) [board705, board718, board725] 2109 = true := by
  decide +kernel

theorem visit704 :
    segmentProgram.visit 6 board704 ⟨704, 2106, .empty⟩ = some ⟨731, 2187, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board704 704 2106 2109
    [board705, board718, board725] ⟨731, 2187, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split704) rfl
    (W402.MemoSegments.forest_cons visit705 (W402.MemoSegments.forest_cons visit718 (W402.MemoSegments.forest_cons visit725 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit731 :
    segmentProgram.visit 6 board731 ⟨731, 2187, .empty⟩ = some ⟨746, 2230, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit746 :
    segmentProgram.visit 6 board746 ⟨746, 2230, .empty⟩ = some ⟨760, 2271, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split703 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board703 703 2103) [board704, board731, board746] 2106 = true := by
  decide +kernel

theorem visit703 :
    segmentProgram.visit 7 board703 ⟨703, 2103, .empty⟩ = some ⟨760, 2271, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board703 703 2103 2106
    [board704, board731, board746] ⟨760, 2271, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split703) rfl
    (W402.MemoSegments.forest_cons visit704 (W402.MemoSegments.forest_cons visit731 (W402.MemoSegments.forest_cons visit746 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit760 :
    segmentProgram.visit 7 board760 ⟨760, 2271, .empty⟩ = some ⟨781, 2324, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit781 :
    segmentProgram.visit 7 board781 ⟨781, 2324, .empty⟩ = some ⟨801, 2381, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split702 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board702 702 2100) [board703, board760, board781] 2103 = true := by
  decide +kernel

theorem visit702 :
    segmentProgram.visit 8 board702 ⟨702, 2100, .empty⟩ = some ⟨801, 2381, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board702 702 2100 2103
    [board703, board760, board781] ⟨801, 2381, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split702) rfl
    (W402.MemoSegments.forest_cons visit703 (W402.MemoSegments.forest_cons visit760 (W402.MemoSegments.forest_cons visit781 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit801 :
    segmentProgram.visit 8 board801 ⟨801, 2381, .empty⟩ = some ⟨802, 2381, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit802 :
    segmentProgram.visit 8 board802 ⟨802, 2381, .empty⟩ = some ⟨803, 2381, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split584 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board584 584 1746) [board585, board702, board801, board802] 1749 = true := by
  decide +kernel

theorem visit584 :
    segmentProgram.visit 9 board584 ⟨584, 1746, .empty⟩ = some ⟨803, 2381, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 8 board584 584 1746 1749
    [board585, board702, board801, board802] ⟨803, 2381, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split584) rfl
    (W402.MemoSegments.forest_cons visit585 (W402.MemoSegments.forest_cons visit702 (W402.MemoSegments.forest_cons visit801 (W402.MemoSegments.forest_cons visit802 rfl))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split0 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board0 0 0) [board1, board583, board584] 3 = true := by
  decide +kernel

theorem visit0 :
    segmentProgram.visit 10 board0 ⟨0, 0, .empty⟩ = some ⟨803, 2381, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 9 board0 0 0 3
    [board1, board583, board584] ⟨803, 2381, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split0) rfl
    (W402.MemoSegments.forest_cons visit1 (W402.MemoSegments.forest_cons visit583 (W402.MemoSegments.forest_cons visit584 rfl)))

end Segments

theorem checked : (base.closeWhen W402.Seeded.Negative2467.contains).check
    10 root 803 2381 = true := by
  change Segments.segmentProgram.check 10 root 803 2381 = true
  rw [Program.check, Segments.visit0]

end W402.Seeded.Diagram2139

/- The negative diagram in this registered distance-four leaf is tested on the
actual marked vertices. Every graph placement at a positive test realizes that diagram. -/
namespace W402.Seeded.Negative2467
open W402.GrowthProgram W402.MemoProof
open SimpleGraph

def Occurs {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  ∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
    ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)

theorem occurs_of_contains {V : Type*} {G : SimpleGraph V} {a b : V} {board : Board}
    (placement : Placement G.Adj a b board) (checked : contains board = true) : Occurs G a b := by
  obtain ⟨sizeCheck, allEdges⟩ := Bool.and_eq_true_iff.mp checked
  have size : 13 ≤ board.size := of_decide_eq_true sizeCheck
  let xs := (List.range 13).map placement.name
  have length : xs.length = 13 := by simp [xs]
  have distinct : xs.Nodup :=
    (List.nodup_range 13).map_on (fun i hi j hj eq => placement.injective i j
      (Nat.lt_of_lt_of_le (List.mem_range.mp hi) size) (Nat.lt_of_lt_of_le (List.mem_range.mp hj) size) eq)
  have marks : xs.take 2 = [a,b] := by
    change [placement.name 0, placement.name 1] = [a,b]
    rw [placement.first, placement.second]
  have value (i : Nat) (hi : i < 13) : (xs[i]?).getD a = placement.name i := by
    simp [xs, List.getElem?_range hi]
  refine ⟨xs, length, distinct, marks, ?_⟩
  intro e member
  have finiteCheck : edges.all (fun p => decide (p.1 < 13 ∧ p.2 < 13)) = true := by decide
  obtain ⟨left, right⟩ := of_decide_eq_true (List.all_eq_true.mp finiteCheck e member)
  rw [value e.1 left, value e.2 right]
  exact (placement.holds e.1 e.2 (by omega) (by omega) (List.all_eq_true.mp allEdges e member)).2.2

end W402.Seeded.Negative2467

/- The registered positive list realization supplies every edge of the initial marked board. -/
namespace W402.Seeded.Diagram2139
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
    (missing : ¬ W402.Seeded.Negative2467.Occurs G a b)
    (xs : List V) (length : xs.length = 13) (distinct : xs.Nodup)
    (marks : xs.take 2 = [a, b])
    (positive : ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) : False := by
  let real (board : Board) := Nonempty (Placement G.Adj a b board)
  have rejected (board : Board) (positiveTest : W402.Seeded.Negative2467.contains board = true)
      (actual : real board) : False := by
    obtain ⟨placement⟩ := actual
    exact missing (W402.Seeded.Negative2467.occurs_of_contains placement positiveTest)
  have copied (old next : Board) (image : Nat → Nat) (success : base.embeds old next image = true) :
      real next → real old := by
    change false = true at success
    cases success
  have noPlacement := base.check_closeWhen W402.Seeded.Negative2467.contains real Stable rejected
    (W402.OrientedMemo.decode_preserved plansAt pivotWord noReference)
    (W402.OrientedMemo.decode_covered plansAt world apart pivotWord noReference) copied
    10 root 803 2381 root_stable checked
  exact noPlacement (W402.Seeded.placement_of_list root edges (by decide) (by decide)
    edge_coverage xs length distinct marks positive)

end W402.Seeded.Diagram2139

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro V _ G _ a b _reachable distance cap floor ordinary atA atB near independent missing actual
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
  exact W402.Seeded.Diagram2139.excludes world apart missing xs length distinct marks positive
