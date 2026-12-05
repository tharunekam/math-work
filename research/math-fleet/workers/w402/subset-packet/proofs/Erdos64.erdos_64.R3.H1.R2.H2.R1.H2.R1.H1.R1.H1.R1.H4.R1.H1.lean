import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Push

namespace Erdos64BoundedCycles

open SimpleGraph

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

abbrev EdgeList := List (ℕ × ℕ)

def name {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V := (xs[i]?).getD fallback

theorem name_at {V : Type*} (xs : List V) (a : V) {i : ℕ} (hi : i < xs.length) :
    name xs a i = xs[i] := by
  have eq : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun o : Option V => o.getD a) eq

theorem name_mem {V : Type*} (xs : List V) (a : V) {i : ℕ} (hi : i < xs.length) :
    name xs a i ∈ xs := by rw [name_at xs a hi]; exact List.getElem_mem hi

theorem index_of_mem {V : Type*} (xs : List V) (a : V) {w : V} (hw : w ∈ xs) :
    ∃ i < xs.length, name xs a i = w := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, (name_at xs a hi).trans eq⟩

def required (i : ℕ) : ℕ := if i < 2 then 2 else 3

structure Placement {V : Type*} (G : SimpleGraph V) (a b : V) (xs : List V)
    (n : ℕ) (edges : EdgeList) : Prop where
  size : xs.length = n
  distinct : xs.Nodup
  pair : xs.take 2 = [a,b]
  edges_hold : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ G.Adj (name xs a e.1) (name xs a e.2)

theorem placement_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {xs : List V} {n : ℕ} {E : EdgeList} (s : Placement G a b xs n E) (i : ℕ) (hi : i < n) :
    required i ≤ G.degree (name xs a i) := by
  by_cases small : i < 2
  · simpa [required, small] using floor (name xs a i)
  · rw [required, if_neg small]
    cases xs with
    | nil => have bad := s.pair; simp at bad
    | cons u us =>
      cases us with
      | nil => have bad := s.pair; simp at bad
      | cons v rest =>
        have pair := s.pair
        simp at pair
        have inRange : i < (u :: v :: rest).length := s.size.symm ▸ hi
        let f := (u :: v :: rest).get
        have injective := s.distinct.injective_get
        have left (j : Fin (u :: v :: rest).length) (h : i ≠ j.val) :
            name (u :: v :: rest) a i ≠ f j := by
          intro eq
          have eq' : f ⟨i, inRange⟩ = f j := by
            simpa only [f, name_at _ _ inRange, List.get_eq_getElem] using eq
          exact h (congrArg Fin.val (injective eq'))
        apply ordinary
        · exact fun eq => left ⟨0, by simp⟩ (by change i ≠ 0; omega) (eq.trans pair.1.symm)
        · exact fun eq => left ⟨1, by simp⟩ (by change i ≠ 1; omega) (eq.trans pair.2.symm)

theorem name_append {V : Type*} (xs : List V) (a w : V) {j : ℕ} (hj : j < xs.length) :
    name (xs ++ [w]) a j = name xs a j := by simp only [name, List.getElem?_append_left hj]

theorem name_fresh {V : Type*} (xs : List V) (a w : V) :
    name (xs ++ [w]) a xs.length = w := by simp [name]

theorem resolve_row {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {bound n i : ℕ} (cap : Fintype.card V ≤ bound) {E : EdgeList} {xs : List V}
    (s : Placement G a b xs n E) (hi : i < n) (seen : List ℕ) (few : seen.length < required i)
    (old : ∀ j < n, j ≠ i → j ∉ seen → Placement G a b xs n ((i,j)::E) → False)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((i,n)::E) → False) : False := by
  let f := name xs a
  have short : (seen.map f).length < G.degree (f i) := by
    rw [List.length_map]
    exact lt_of_lt_of_le few (placement_degree G floor ordinary s i hi)
  rcases grow_one G (f i) xs (seen.map f) s.distinct short with
    ⟨w, member, edge, unused⟩ | ⟨w, _, edge, _, distinct, space⟩
  · obtain ⟨j, hj, hjw⟩ := index_of_mem xs a member
    have valid : j < n := s.size ▸ hj
    have adj : G.Adj (f i) (f j) := by
      rw [show f j = w from hjw]
      exact edge
    have diff : j ≠ i := by rintro rfl; exact adj.ne rfl
    have unseen : j ∉ seen := fun h => unused (List.mem_map.mpr ⟨j, h, hjw⟩)
    apply old j valid diff unseen
    refine ⟨s.size, s.distinct, s.pair, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | earlier
    · exact ⟨hi, valid, adj⟩
    · exact s.edges_hold e earlier
  · have sz := s.size
    apply fresh (by omega) (xs ++ [w])
    have enough : 2 ≤ xs.length := by
      have eq := congrArg List.length s.pair
      simp only [List.length_take, List.length_cons, List.length_nil] at eq
      omega
    have keep (j : ℕ) (hj : j < n) := name_append xs a w (s.size.symm ▸ hj)
    refine ⟨by simp [s.size], distinct, ?_, ?_⟩
    · simpa [List.take_append, Nat.sub_eq_zero_of_le enough] using s.pair
    · intro e he
      rcases List.mem_cons.mp he with rfl | earlier
      · refine ⟨by omega, by omega, ?_⟩
        change G.Adj (name (xs ++ [w]) a i) (name (xs ++ [w]) a n)
        rw [keep i hi, ← s.size, name_fresh]
        exact edge
      · obtain ⟨h₁,h₂,h⟩ := s.edges_hold e earlier
        exact ⟨by omega, by omega, by rwa [keep e.1 h₁, keep e.2 h₂]⟩

theorem placement_copy {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (names : List ℕ) (distinct : names.Nodup) (bound : ∀ i ∈ names, i < k)
    (marks : names.take 2 = [0,1]) (target : EdgeList)
    (edges : ∀ e ∈ target, e.1 < names.length ∧ e.2 < names.length ∧
      G.Adj (name xs a (name names 0 e.1)) (name xs a (name names 0 e.2))) :
    Placement G a b (names.map (name xs a)) names.length target := by
  let f := name xs a
  have at_index (j : ℕ) (hj : j < names.length) :
      name (names.map f) a j = f (name names 0 j) := by
    have hr : j < (names.map f).length := by simpa using hj
    rw [name_at (names.map f) a hr, name_at names 0 hj, List.getElem_map]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro u v hu hv diff eq
    have ub : u < xs.length := s.size.symm ▸ bound u hu
    have vb : v < xs.length := s.size.symm ▸ bound v hv
    have same : xs.get ⟨u,ub⟩ = xs.get ⟨v,vb⟩ := by
      simpa only [f, name_at xs a ub, name_at xs a vb, List.get_eq_getElem] using eq
    exact diff (congrArg Fin.val (s.distinct.injective_get same))
  · have pair := s.pair
    have takes (ys : List ℕ) : (ys.map f).take 2 = (ys.take 2).map f := by
      cases ys with
      | nil => rfl
      | cons u tail => cases tail <;> rfl
    rw [takes, marks]
    cases xs with
    | nil => simp at pair
    | cons u tail =>
      cases tail with
      | nil => simp at pair
      | cons v tail => simpa [f, name] using pair
  · intro e he
    obtain ⟨u,v,adj⟩ := edges e he
    exact ⟨u,v, by rwa [at_index e.1 u, at_index e.2 v]⟩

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

def edgeBit (E : EdgeList) (i j : ℕ) : Bool := E.contains (i,j) || E.contains (j,i)

theorem edgeBit_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V} {k : ℕ}
    {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (h : edgeBit E i j) :
    G.Adj (name xs a i) (name xs a j) := by
  have e : (i,j) ∈ E ∨ (j,i) ∈ E := by simpa [edgeBit] using h
  rcases e with e | e
  · exact (s.edges_hold _ e).2.2
  · exact (s.edges_hold _ e).2.2.symm

def closed (k : ℕ) (E : EdgeList) (i j : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) && decide p.Nodup &&
  p.all (fun t => decide (t < k)) && decide (p.IsChain (fun u v => edgeBit E u v = true)) &&
  decide (p.head? = some i) && decide (p.getLast? = some j) && edgeBit E j i

abbrev Dyadic {V : Type*} (G : SimpleGraph V) := ∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G

theorem closed_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V} {k : ℕ}
    {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (p : List ℕ) (h : closed k E i j p) :
    Dyadic G := by
  simp only [closed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨len, distinct⟩, bound⟩, chain⟩, first⟩, last⟩, endEdge⟩ := h
  have nonempty : p ≠ [] := by intro eq; simp [eq] at len
  have hfirst : p.head nonempty = i := by simpa [List.head?_eq_some_head nonempty] using first
  have hlast : p.getLast nonempty = j := by simpa [List.getLast?_eq_some_getLast nonempty] using last
  let f := name xs a
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro u v hu hv different eq
    have ub : u < xs.length := s.size.symm ▸ bound u hu
    have vb : v < xs.length := s.size.symm ▸ bound v hv
    have same : xs.get ⟨u, ub⟩ = xs.get ⟨v, vb⟩ := by
      simpa only [f, name_at xs a ub, name_at xs a vb, List.get_eq_getElem] using eq
    exact different (congrArg Fin.val (s.distinct.injective_get same))
  have ring := cycle_of_ring G (p.map f) (by rw [List.length_map]; omega) mapped
    ((List.isChain_map f).mpr (chain.imp (fun _ _ e => edgeBit_sound s e)))
    (fun hne => by
      simpa only [List.getLast_map, List.head_map, hfirst, hlast] using edgeBit_sound s endEdge)
  rw [List.length_map] at ring
  rcases len with L | L | L
  · rw [L] at ring
    exact ⟨2, by decide, ring⟩
  · rw [L] at ring
    exact ⟨3, by decide, ring⟩
  · rw [L] at ring
    exact ⟨4, by decide, ring⟩

inductive Outcome where
  | ring (first last : ℕ) (vertices : List ℕ)
  | previous (index : ℕ)
  | copy (index : ℕ) (names : List ℕ)
  deriving Inhabited

structure SearchRow where
  order : ℕ
  edges : EdgeList
  pivot : ℕ
  seen : List ℕ
  outcomes : List Outcome
  deriving Inhabited

def checkedCopy (k : ℕ) (E : EdgeList) (child : SearchRow) (names : List ℕ) : Bool :=
  decide (names.length = child.order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun i => decide (i < k)) && child.edges.all fun e =>
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      edgeBit E (name names 0 e.1) (name names 0 e.2)

theorem checkedCopy_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) (child : SearchRow)
    (names : List ℕ) (pass : checkedCopy k E child names) :
    ∃ ys, Placement G a b ys child.order child.edges := by
  simp only [checkedCopy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
  obtain ⟨⟨⟨size,marks,distinct⟩,bound⟩,links⟩ := pass
  refine ⟨names.map (name xs a), ?_⟩
  rw [← size]
  apply placement_copy s names distinct bound marks child.edges
  intro e he
  obtain ⟨⟨u,v⟩,linked⟩ := links e he
  exact ⟨u,v,edgeBit_sound s linked⟩

def actionValid (db : ℕ → SearchRow) (idx k : ℕ) (E : EdgeList) : Outcome → Bool
  | .ring i j p => closed k E i j p
  | .copy c names => decide (c < idx) && checkedCopy k E (db c) names
  | .previous c =>
    decide (c < idx ∧ (db c).order = k) && (db c).edges.all fun e =>
      decide (e.1 < k ∧ e.2 < k) && edgeBit E e.1 e.2

def SearchRow.action (r : SearchRow) (j : ℕ) : Outcome := r.outcomes[j]?.getD (.ring 0 0 [])

theorem geodesic_position {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (i : ℕ) (inside : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have initialSegment := SimpleGraph.length_eq_dist_of_subwalk (G := G) geod (p.isSubwalk_take i)
  simpa only [Walk.take_length, Nat.min_eq_left inside] using initialSegment.symm

def pathLabel (d j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = d then 1 else j+1

def pathPosition (d name : ℕ) : ℕ :=
  if name = 0 then 0 else if name = 1 then d else name-1

theorem position_label (d j : ℕ) :
    pathPosition d (pathLabel d j) = j := by
  by_cases start : j = 0
  · simp [pathLabel,pathPosition,start]
  by_cases finish : j = d
  · subst j
    simp [pathLabel,pathPosition,start]
  · simp [pathLabel,pathPosition,start,finish]

theorem label_position {d name : ℕ} (positive : 0 < d) (bound : name ≤ d) :
    pathLabel d (pathPosition d name) = name := by
  by_cases start : name = 0
  · simp [pathLabel,pathPosition,start]
  by_cases last : name = 1
  · simp [pathLabel,pathPosition,last,positive.ne']
  · have first : name-1 ≠ 0 := by omega
    have final : name-1 ≠ d := by omega
    simp [pathLabel,pathPosition,start,last,first,final]
    omega

theorem position_le {d name : ℕ} (bound : name ≤ d) : pathPosition d name ≤ d := by
  unfold pathPosition
  split <;> first | omega | split <;> omega

def namedPathEdges (d : ℕ) : EdgeList :=
  (List.range d).map fun j => (pathLabel d j,pathLabel d (j+1))

theorem named_path_embedding {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (positive : 0 < p.length) :
    Function.Injective (fun i : Fin (p.length+1) => p.getVert (pathPosition p.length i.val)) := by
  intro i j eq
  have hi : i.val ≤ p.length := by have := i.isLt; omega
  have hj : j.val ≤ p.length := by have := j.isLt; omega
  have ranks := congrArg (G.dist a) eq
  rw [geodesic_position p geod _ (position_le hi),geodesic_position p geod _ (position_le hj)] at ranks
  have labels := congrArg (pathLabel p.length) ranks
  rw [label_position positive hi,label_position positive hj] at labels
  exact Fin.ext labels

def followsTo (E : EdgeList) (last : ℕ) : ℕ → List ℕ → Bool
  | u, [] => u == last
  | u, v :: tail => edgeBit E u v && followsTo E last v tail

def shortcutOK (E : EdgeList) (d : ℕ) (tail : List ℕ) : Bool :=
  decide (tail.length < d) && followsTo E 1 0 tail

theorem follows_walk {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (E : EdgeList)
    (edges : ∀ u v, edgeBit E u v = true → G.Adj (f u) (f v)) (last : ℕ) (tail : List ℕ)
    (u : ℕ) (ok : followsTo E last u tail = true) :
    ∃ w : G.Walk (f u) (f last), w.length = tail.length := by
  induction tail generalizing u with
  | nil =>
    have eq : u = last := by simpa [followsTo] using ok
    subst u
    exact ⟨.nil,rfl⟩
  | cons v tail ih =>
    simp only [followsTo, Bool.and_eq_true] at ok
    obtain ⟨w,length⟩ := ih v ok.2
    refine ⟨.cons (edges _ _ ok.1) w,?_⟩
    simp [length]

theorem shortcut_impossible {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (E : EdgeList)
    (d : ℕ) (tail : List ℕ) (distance : d ≤ G.dist (f 0) (f 1))
    (edges : ∀ u v, edgeBit E u v = true → G.Adj (f u) (f v))
    (ok : shortcutOK E d tail = true) : False := by
  simp only [shortcutOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have less := ok.1
  obtain ⟨w,length⟩ := follows_walk G f E edges 1 tail 0 ok.2
  have bound := SimpleGraph.dist_le (G := G) w
  rw [length] at bound
  omega

theorem placement_names {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) :
    name xs a 0 = a ∧ name xs a 1 = b := by
  have marks := s.pair
  cases xs with
  | nil => simp at marks
  | cons u tail =>
    cases tail with
    | nil => simp at marks
    | cons v rest => simpa [name] using marks

def guardedRowValid (db : ℕ → SearchRow) (guard : ℕ → ℕ → ℕ → EdgeList → Bool) (bound idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order ∧ r.seen.length < required r.pivot) &&
  (List.range r.order).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
    (guard idx j r.order ((r.pivot,j)::r.edges) || actionValid db idx r.order ((r.pivot,j)::r.edges) (r.action j))) &&
  (decide (bound ≤ r.order) ||
    (guard idx r.order (r.order+1) ((r.pivot,r.order)::r.edges) || actionValid db idx (r.order+1) ((r.pivot,r.order)::r.edges) (r.action r.order)))

theorem guarded_row_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {bound : ℕ} (cap : Fintype.card V ≤ bound) (db : ℕ → SearchRow) (guard : ℕ → ℕ → ℕ → EdgeList → Bool) (total : ℕ)
    (impossible : ∀ i j k E xs, Placement G a b xs k E → guard i j k E = true → False)
    (checked : ∀ i : Fin total, guardedRowValid db guard bound i = true) (none : ¬ Dyadic G) :
    ∀ i < total, ∀ xs, Placement G a b xs (db i).order (db i).edges → False := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih hi xs place
  let r := db i
  have good := checked ⟨i,hi⟩
  change ((decide (r.pivot < r.order ∧ r.seen.length < required r.pivot) &&
    (List.range r.order).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
      (guard i j r.order ((r.pivot,j)::r.edges) || actionValid db i r.order ((r.pivot,j)::r.edges) (r.action j)))) &&
    (decide (bound ≤ r.order) ||
      (guard i r.order (r.order+1) ((r.pivot,r.order)::r.edges) || actionValid db i (r.order+1) ((r.pivot,r.order)::r.edges) (r.action r.order)))) = true at good
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at good
  obtain ⟨⟨⟨hp,hfew⟩,old⟩,fresh⟩ := good
  have act {k : ℕ} {E : EdgeList} {ys : List V} (s : Placement G a b ys k E)
      (out : Outcome) (pass : actionValid db i k E out = true) : False := by
    cases out with
    | ring u v p => exact none (closed_sound s p pass)
    | copy child names =>
      simp only [actionValid, Bool.and_eq_true, decide_eq_true_eq] at pass
      obtain ⟨ys, childPlace⟩ := checkedCopy_sound s (db child) names pass.2
      exact ih child pass.1 (lt_trans pass.1 hi) ys childPlace
    | previous child =>
      simp only [actionValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
      obtain ⟨⟨lt, size⟩, links⟩ := pass
      apply ih child lt (lt_trans lt hi) ys
      rw [size]
      refine ⟨s.size, s.distinct, s.pair, ?_⟩
      intro e he
      obtain ⟨⟨u,v⟩,adj⟩ := links e he
      exact ⟨u, v, edgeBit_sound s adj⟩
  apply resolve_row G floor ordinary cap place hp r.seen hfew
  · intro j hj diff unused next
    have checkedOld := old j (List.mem_range.mpr hj)
    rcases checkedOld.resolve_left (by simp [diff,unused]) with excluded | pass
    · exact impossible i j _ _ _ next excluded
    · exact act next _ pass
  · intro room ys next
    rcases fresh.resolve_left (Nat.not_le_of_lt room) with excluded | pass
    · exact impossible i r.order _ _ _ next excluded
    · exact act next _ pass

theorem route_guard_sound {V : Type*} {G : SimpleGraph V} {a b : V}
    {xs : List V} {k d : ℕ} {E : EdgeList} (place : Placement G a b xs k E)
    (geodesic : d ≤ G.dist a b) (tail : List ℕ) (ok : shortcutOK E d tail = true) : False := by
  let f := name xs a
  have names := placement_names place
  have bound : d ≤ G.dist (f 0) (f 1) := by simpa only [f,names.1,names.2] using geodesic
  exact shortcut_impossible G f E d tail bound (fun _ _ => edgeBit_sound place) ok

theorem pathLabel_le {d j : ℕ} (bound : j ≤ d) : pathLabel d j ≤ d := by
  unfold pathLabel
  split <;> first | omega | split <;> omega

theorem walk_end_positions {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.getVert 0 = a ∧ p.getVert p.length = b := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons edge tail ih => exact ⟨rfl,ih.2⟩

theorem geodesic_placement {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (positive : 0 < p.length) :
    ∃ xs, Placement G a b xs (p.length+1) (namedPathEdges p.length) := by
  let f : Fin (p.length+1) → V := fun i => p.getVert (pathPosition p.length i.val)
  let xs := List.ofFn f
  have size : xs.length = p.length+1 := by simp [xs]
  have atName (i : ℕ) (hi : i ≤ p.length) :
      name xs a i = p.getVert (pathPosition p.length i) := by
    have room : i < xs.length := by omega
    rw [name_at xs a room]
    simp only [xs,List.getElem_ofFn,f]
  refine ⟨xs,size,?_,?_,?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < p.length+1 := size ▸ i.isLt
    have hj : j.val < p.length+1 := size ▸ j.isLt
    have step : f ⟨i.val,hi⟩ = f ⟨j.val,hj⟩ := by simpa only [xs,List.getElem_ofFn] using eq
    have equal := named_path_embedding p geod positive step
    exact Fin.ext (congrArg (fun t : Fin (p.length+1) => t.val) equal)
  · apply List.ext_getElem
    · simp [size]
      omega
    · intro i h₁ h₂
      have range : i < 2 := by simpa using h₂
      have ends := walk_end_positions p
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> simp [xs,f,pathPosition,ends.1,ends.2]
  · intro e he
    obtain ⟨i,inRange,eq⟩ := List.mem_map.mp he
    have hi := List.mem_range.mp inRange
    subst e
    have lo := pathLabel_le hi.le
    have up := pathLabel_le (show i+1 ≤ p.length by omega)
    refine ⟨by simpa using Nat.lt_succ_of_le lo,by simpa using Nat.lt_succ_of_le up,?_⟩
    change G.Adj (name xs a (pathLabel p.length i)) (name xs a (pathLabel p.length (i+1)))
    rw [atName _ lo,atName _ up,position_label,position_label]
    exact p.adj_getVert_succ hi

inductive MetricWitness where
  | none
  | route (tail : List ℕ)
  | crowd (mark u v w : ℕ)
  deriving Inhabited

def crowdOK (E : EdgeList) (k m u v w : ℕ) : Bool :=
  decide (m < 2 ∧ u < k ∧ v < k ∧ w < k ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) &&
    edgeBit E m u && edgeBit E m v && edgeBit E m w

def metricOK (d k : ℕ) (E : EdgeList) : MetricWitness → Bool
  | .none => false
  | .route tail => shortcutOK E d tail
  | .crowd m u v w => crowdOK E k m u v w

theorem placement_name_injective {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (hi : i < k) (hj : j < k)
    (eq : name xs a i = name xs a j) : i = j := by
  have ib : i < xs.length := s.size.symm ▸ hi
  have jb : j < xs.length := s.size.symm ▸ hj
  have same : xs.get ⟨i,ib⟩ = xs.get ⟨j,jb⟩ := by
    simpa only [name_at xs a ib,name_at xs a jb,List.get_eq_getElem] using eq
  exact congrArg Fin.val (s.distinct.injective_get same)

theorem crowded_mark_impossible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2) {m u v w : ℕ}
    (good : crowdOK E k m u v w = true) : False := by
  classical
  simp only [crowdOK,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨mark,hu,hv,hw,uv,uw,vw⟩,mu⟩,mv⟩,mw⟩ := good
  let f := name xs a
  have names := placement_names s
  have thin : G.degree (f m) ≤ 2 := by
    have which : m = 0 ∨ m = 1 := by omega
    rcases which with rfl | rfl
    · change G.degree (name xs a 0) ≤ 2
      rw [names.1]
      exact atA
    · change G.degree (name xs a 1) ≤ 2
      rw [names.2]
      exact atB
  have uv' : f u ≠ f v := fun eq => uv (placement_name_injective s hu hv eq)
  have uw' : f u ≠ f w := fun eq => uw (placement_name_injective s hu hw eq)
  have vw' : f v ≠ f w := fun eq => vw (placement_name_injective s hv hw eq)
  let T : Finset V := {f u,f v,f w}
  have count : T.card = 3 := by simp [T,uv',uw',vw']
  have incl : T ⊆ G.neighborFinset (f m) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | other
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mu)
    rcases Finset.mem_insert.mp other with rfl | last
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mv)
    · rw [Finset.mem_singleton.mp last]
      exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mw)
  have bound := Finset.card_le_card incl
  rw [count,SimpleGraph.card_neighborFinset_eq_degree] at bound
  omega

def fullNeighborOK (E : EdgeList) (k m center u v w z : ℕ) : Bool :=
  decide (m < 2 ∧ center < k ∧ u < v ∧ v < w ∧ w < z ∧ z < k) &&
    edgeBit E m center && edgeBit E center u && edgeBit E center v &&
    edgeBit E center w && edgeBit E center z

theorem full_neighbor_impossible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) {m center u v w z : ℕ}
    (valid : fullNeighborOK E k m center u v w z = true) : False := by
  classical
  simp only [fullNeighborOK,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨hm,hc,hu,hv,hw,hz⟩,touch⟩,atU⟩,atV⟩,atW⟩,atZ⟩ := valid
  let f := name xs a
  have names := placement_names s
  have edge : G.Adj (name xs a m) (f center) := edgeBit_sound s touch
  have thin : G.degree (f center) = 3 := by
    apply near
    have casesM : m = 0 ∨ m = 1 := by omega
    rcases casesM with rfl | rfl
    · rw [names.1] at edge
      exact Or.inl edge
    · rw [names.2] at edge
      exact Or.inr edge
  have differ {i j : ℕ} (hi : i < k) (hj : j < k) (ij : i < j) : f i ≠ f j :=
    fun eq => ij.ne (placement_name_injective s hi hj eq)
  have uv := differ (by omega : u < k) (by omega : v < k) hu
  have uw := differ (by omega : u < k) (by omega : w < k) (by omega : u < w)
  have uz := differ (by omega : u < k) hz (by omega : u < z)
  have vw := differ (by omega : v < k) (by omega : w < k) hv
  have vz := differ (by omega : v < k) hz (by omega : v < z)
  have wz := differ (by omega : w < k) hz hw
  let T : Finset V := {f u,f v,f w,f z}
  have count : T.card = 4 := by simp [T,uv,uw,uz,vw,vz,wz]
  have all : T ⊆ G.neighborFinset (f center) := by
    intro y hy
    have member : y = f u ∨ y = f v ∨ y = f w ∨ y = f z := by simpa [T] using hy
    rcases member with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atU)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atV)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atW)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atZ)
  have bound := Finset.card_le_card all
  rw [count,SimpleGraph.card_neighborFinset_eq_degree,thin] at bound
  omega

inductive LocalWitness where
  | ordinary (check : MetricWitness)
  | full (m center u v w z : ℕ)
  deriving Inhabited

def localOK (d k : ℕ) (E : EdgeList) : LocalWitness → Bool
  | .ordinary w => metricOK d k E w
  | .full m c u v w z => fullNeighborOK E k m c u v w z

theorem local_search_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  cases thing : advice i j with
  | full m c u v w z =>
    rw [thing] at pass
    exact full_neighbor_impossible G state near pass
  | ordinary w =>
    rw [thing] at pass
    cases w with
    | none => simp [localOK,metricOK] at pass
    | route route => exact route_guard_sound state distance.ge route pass
    | crowd m u v w => exact crowded_mark_impossible G state atA atB pass

def belowMask (mask n : ℕ) : List ℕ :=
  (List.range n).filter fun j => mask.testBit j

def triangularIndex (a b : ℕ) : ℕ := a*(a-1)/2+b

def unpackEdges (mask n : ℕ) : EdgeList :=
  (List.range n).flatMap fun a =>
    ((List.range a).filter fun b => mask.testBit (triangularIndex a b)).map fun b => (a,b)

def unpackImages : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | left+1, j, mask, digits =>
    if mask % 2 = 0 then j :: unpackImages left (j+1) (mask/2) digits
    else digits%32 :: unpackImages left (j+1) (mask/2) (digits/32)

def leadingZeroBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, bits => if bits%2 = 0 then 1+leadingZeroBits fuel (bits/2) else 0

def variableField (bits : ℕ) : ℕ × ℕ :=
  let width := leadingZeroBits 64 bits
  let scale := 2^width
  let data := bits/(2*scale)
  (scale + data%scale - 1,data/scale)

def insertNeighbor (j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | x::xs =>
    if j < x then j::x::xs else if j = x then x::xs else x::insertNeighbor j xs

def saturatedMark (m : ℕ) (neighbors : List ℕ) : Option (Outcome × LocalWitness) :=
  if m < 2 then
    match neighbors with
    | x::y::z::_ => some (.previous 0,.ordinary (.crowd m x y z))
    | _ => none
  else none

def saturatedNeighbor (c : ℕ) (neighbors : List ℕ) : Option (Outcome × LocalWitness) :=
  match neighbors with
  | x::y::z::w::_ =>
    if x < 2 then some (.previous 0,.full x c x y z w) else none
  | _ => none

def squareAcross (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := old[u]?.getD []
  let nv := old[v]?.getD []
  nu.findSome? fun a =>
    if a = v then none else
    (nv.find? fun b => decide (b ≠ u) && (old[a]?.getD []).contains b).map fun b =>
      (.ring u v [u,a,b,v],.ordinary .none)

def forcedLocal (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := insertNeighbor v (old[u]?.getD [])
  let nv := insertNeighbor u (old[v]?.getD [])
  saturatedMark u nu <|> saturatedMark v nv <|>
    saturatedNeighbor u nu <|> saturatedNeighbor v nv <|> squareAcross old u v

def maskAdj (n mask u v : ℕ) : Bool :=
  if u < v then decide (v < n) && mask.testBit (triangularIndex v u)
  else if v < u then decide (u < n) && mask.testBit (triangularIndex u v)
  else false

def maskNeighborhoods (n mask : ℕ) : Array (List ℕ) :=
  ((List.range n).map fun u => (List.range n).filter (maskAdj n mask u)).toArray

def rankedNeighborPath (neighbors : ℕ → List ℕ) (last : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, reversed => reversed.reverse ++ [last]
  | steps+1, rank, u, reversed =>
    let choices := (neighbors u).filter fun v => decide (v ≠ last ∧ v ∉ reversed)
    let next := choices[rank % choices.length]?.getD 0
    rankedNeighborPath neighbors last steps (rank / choices.length) next (next::reversed)

def extendedNeighbors (old : ℕ → List ℕ) (u v w : ℕ) : List ℕ :=
  if w = u then insertNeighbor v (old w)
  else if w = v then insertNeighbor u (old w)
  else old w

def neighborResidual (idx pivot j : ℕ) (old : ℕ → List ℕ) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then
    let (rank, rest) := variableField (bits/2)
    ((.ring pivot j (rankedNeighborPath old j 6 rank pivot [pivot]),.ordinary .none),rest)
  else
    let payload := bits/8
    if bits%8 = 3 then
      let (rank, rest) := variableField payload
      ((.ring pivot j (rankedNeighborPath old j 14 rank pivot [pivot]),.ordinary .none),rest)
    else if bits%8 = 7 then
      let length := payload%32
      let (rank, rest) := variableField (payload/32)
      let route := rankedNeighborPath (extendedNeighbors old pivot j) 1 (length-2) rank 0 [0]
      ((.previous 0,.ordinary (.route route.tail)),rest)
    else
      let (delta, rest) := variableField payload
      let child := idx-1-delta
      if bits%8 = 5 then ((.previous child,.ordinary .none),rest)
      else
        let count := rest%32
        let changes := (rest/32)%(2^count)
        let digits := (rest/32)/(2^count)
        let names := unpackImages count 0 changes digits
        let used := (belowMask changes count).length
        ((.copy child names,.ordinary .none),digits/(2^(5*used)))

def closingLayers (old : Array (List ℕ)) (last : ℕ) : ℕ → Array ℕ
  | 0 => #[2^last]
  | depth+1 =>
    let layers := closingLayers old last depth
    let previous := layers[depth]?.getD 0
    let next := (List.range old.size).foldl (fun mask u =>
      if u ≠ last ∧ (old[u]?.getD []).any (fun v => previous.testBit v) then mask + 2^u else mask) 0
    layers.push next

def findClosingPath (old : Array (List ℕ)) (layers : Array ℕ) (last : ℕ) :
    ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, u, reversed =>
    if (old[u]?.getD []).contains last then some (reversed.reverse ++ [last]) else none
  | left+1, u, reversed =>
    let reachable := layers[left+1]?.getD 0
    (old[u]?.getD []).findSome? fun v =>
      if v ≠ last ∧ v ∉ reversed ∧ reachable.testBit v then
        findClosingPath old layers last left v (v::reversed)
      else none

def searchClosingCycle (old : Array (List ℕ)) (pivot last steps : ℕ) : Outcome × LocalWitness :=
  let path := findClosingPath old (closingLayers old last steps) last steps pivot [pivot]
  (.ring pivot last (path.getD []),.ordinary .none)

def ranklessResidual (idx pivot j : ℕ) (old : Array (List ℕ)) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then (searchClosingCycle old pivot j 6,bits/2)
  else if bits%8 = 3 then (searchClosingCycle old pivot j 14,bits/8)
  else neighborResidual idx pivot j (fun u => old[u]?.getD []) bits

def ranklessActions (idx pivot : ℕ) (old : Array (List ℕ)) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::ranklessActions idx pivot old seen count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some act => act::ranklessActions idx pivot old seen count (j+1) bits
      | none =>
        let (act,rest) := ranklessResidual idx pivot j old bits
        act::ranklessActions idx pivot old seen count (j+1) rest

/-- Number of subsets of size k in an n-element set. Each multiplication is exact
before the division by the next cardinality. -/
def subsetWeight (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => subsetWeight n k * (n-k) / (k+1)

def widthFor (choices : ℕ) : ℕ :=
  if choices ≤ 1 then 0 else (choices-1).log2 + 1

/-- Recover an edge subset in colexicographic order. The last argument is the
number of subsets that skip the current highest position. -/
def unrankGraph : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | p+1, count, rank, skip =>
    if count = 0 then 0
    else if skip ≤ rank then
      2^p + unrankGraph p (count-1) (rank-skip) (skip*count/p)
    else unrankGraph p count rank (skip*(p-count)/p)

/-- Packed bit lengths give random access to the sixteen rows in one block. -/
def finiteRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let width := block.1%16
  let sizes := block.1/16
  let count := fun i => (sizes/2^(width*i))%2^width
  let offset := (List.range target).foldl (fun pos i => pos + count i) 0
  (block.2/2^offset)%2^(count target)

def subsetRowFields (bound basis bits : ℕ) : ℕ × ℕ × ℕ × List ℕ × Array (List ℕ) × ℕ :=
  let gap := leadingZeroBits 22 bits
  let n := bound-gap
  let (changes,tail) := variableField (bits/2^(gap+1))
  let width := n*(n-1)/2
  let total := subsetWeight width changes
  let modulus := 2^(widthFor total)
  let delta := unrankGraph width changes (tail%modulus) (total*(width-changes)/width)
  let mask := Nat.xor (basis%2^width) delta
  let old := maskNeighborhoods n mask
  let eligible := (List.range n).filter fun v =>
    (old[v]?.getD []).length < (if v < 2 then 2 else 3)
  let radix := 2^(widthFor eligible.length)
  let pivot := eligible[(tail/modulus)%radix]?.getD 0
  let rest := (tail/modulus)/radix
  let known := old[pivot]?.getD []
  let slots := if pivot < 2 then 0 else 2-known.length
  let extras := (List.range slots).map fun i => (rest/2^(5*i))%32
  let seen := (List.range n).filter fun v => known.contains v || extras.contains v
  (n,mask,pivot,seen,old,rest/2^(5*slots))

def decodeSubsetRow (bound idx basis bits : ℕ) : SearchRow × List LocalWitness :=
  let (n,mask,pivot,seen,old,rest) := subsetRowFields bound basis bits
  let actions := ranklessActions idx pivot old seen
    (n+(if n < bound then 1 else 0)) 0 rest
  (⟨n,unpackEdges mask n,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles.LocalDistance5

open SimpleGraph

private def rowBlocks : Array (ℕ × ℕ) := #[
  (0x6ee9ea048ddccc78e8d1f3891b337,0x34c080e21ae9b269b006a825877a5b0355ad5e4072f9d0136650d603a3328d6db6cd0bc41e9adb02a188f2c92d8000005241052126d9d6d81018f0d10b2db605031e1a216743caa0d0f8caa1ac46551ad83bece9adb03ebd30f496db052bd30f49),
  (0x8b0e978d76a5d0a6651ba7aca6bb7,0x3581d401d86b6d8221ad82401d86b6d822346128f333edf0349c4c4d18e78c0009e238c2dce3d097e58a2f4000013440d18b1985415634e3b19893a08827dab1e72d48e810793c3da81a00544d6c04da7aedc1f9cc8e2c13ad91cad1864210e323a026c0d02145bc1a08a00010f04786800011e10dad5a3406a1b30ce24d0000009a20af456b5961807658630a4a9),
  (0x2e31353e2e25212b78b54233526648208,0xcd50af83553a603ac709024d3602bf4c61996c1a3c593a7abc522ec7a6c94fce851465a83402696a1a01c753d923412800078c080004384707f551c5934000009e2e78c0009e20001e10200010a105fd4b8bfa5b6824a84dcf0867cc1d09b9b5aff9d00001f6081073dfd66935866bf0003e410d8910c72b72d82abe5c51bdb54731d01773a0),
  (0x64b97f0b8d1533748953df4d54af7,0x34c0807a4d912cc140f49b2274940426a2ba6800009e309500009e20243590496c4e00004d134a58fd3e0ccec0b6dbf1a4f4e8098f6da49a0d861b3340cb60132782e40ba9d00b89aa343944e1ab4d02a4a3cc36658973c3000292e7860005311ca1eee4ab3a003386bc7bb2a161af1eece80386bc4932),
  (0xd07c503e261792f0a4d158c85a259289a769,0xd2c540345ec5406af05362a0680a0a2d42ce3241a000020180821671921a1214000100404311bd8f6469946280007ce02000048e0522b83a361528a4d00000990800004c4173c60004c410000f940400009140800004dc1161510484bca1228000565a73c60004f8551e231fd4a90e911db336c36d519d2aab2bcc79e300026c20d519d16e6a1cc74000004b410614af534be4d6c046c57e0b0e76c45eb01646569502e9c98ec0c99833121924dd947400007aa02000049416a1cdfeed64),
  (0x813a413a3d44263139875742413340478,0x3280800149a400009e2075bb4c592a673ac03753c3aab796cc1355de35906de74c144250011ca4d31830d07f0b6396db05382881c1d808e8189f05a1ac1150f20c48d65604f88572326cd00004c8672c00013212a0755796c452d8000014900b074eaf8273ad804725e384f7b96c0d42c978e13dee7405fef8f8ad26b6c0b0c6bb834796d8192b333a3a0a411),
  (0x138a06c5a431f60669421b4cc842a8d494659,0x340d2aa3a0680e3551d06890a02e66a921a514000044e04322b619646c9000091823a4a00048c100781ab31f49aa928e92800121054a405b51b666d72e922000525074e5a800149000005319200012e13a4880014610e4df0e351b6423a2480004a8421279b5a5bb8c22e92800126100000531046330dae593431d667494000910812157b46a1b11669200012c4378053e39adc463b36b960009226b8600092206253c477a5924000252212a717cdfa9d0020985886a46b656074c28c2f0edc9a000026422a0ad3763f31e422),
  (0x88944b493643454e433233363e4b4a178,0xd54000024430400081820abb062995d622a4908e00012c62800101041411ca832eade31d60367ba2e30691d0c5b0161b643f5d3ee451d05c66617c9f23401d47db45f2ce226804f7442321e9218b404d5d914da191bf9514f9f2f7a1966dc2e3a019e94d69906804e8a20ee90d01a2dba079f234025a6886b77044d604271505138dd2cc5b0288e2a0a271ba598e85d80),
  (0x2b2f1d2f507830322836341b376f5a818,0x34023d24f0960d924d34a19d001994686506cd2734d000013210a8188d3912d94800013c68040014910b0f875c59d0078e6c0ab2d80bb5a44e5a740ef5a3c934c0818ecaf732d8140c7657b99d026a81b62836824fa48340002120b5cc00109042824fa48694b040008382119049f491a4238000498628001050420df87c7364),
  (0x424c2c3e4451571e1713418381cb56488,0x341bddee76e5d5062c6e6e56c42eb2be9d71d0eee75b990d606fe08d1061f235b03ab051e435b1135b18687bbe6f7e1c60c5b6360ab1f870129cc4854744851c0d013c1a03c3408a0001e3021a31a00000970b5c30004b840003c2040a45342ad7030005114840009509293903ef529e0000526536bb180029298800126194f000029892b6cf6b2741310002442c6d7a596929080012c492a776259),
  (0x58643c3b2331393939255352629d423b8,0xd55b0000244205869c6032a4b708e00012c40aca13f2ca9d6c0ab84660c7d2d9851b84660c7d3a01c403a3580d7861ca49ad813986a78c32d6c07769577d14ec07910507f4be74c502daa1b18000444100e4600b1236300008f08120938f064d1500004684256be13186f14a92d703000524000116100000298d1b84c61bc53a0c1075bf57691f960a5c8bbbd48111),
  (0x90a5a6e52917f4c8a54a970d59dc7,0x340f8600023302708a3580d7bfc69ad81390d92425a000049100001218168929ba20c8bb4abc13a740c509aa34650366907a6800002642d7060009908244696496b830004f16c3557092a3c8ac8bb5a3e27a45dad1e4453a04bd67624d301018ecaeab2d80a063b2baaceb74a08c5d4e8d6e11c00024c2083c1a8d24),
  (0x1d223a7d2b31332f283d8a62946b3e4b8,0x1a0141a8d00b74fd34d81525706e9fad81ae06000a4b5c0c0014c5a6a5aa84e8005fcd892c0888480d56ce980895fcd612d80a15fcd613a0122e5b41a0041533d2e6590d8470000950d28e280003db01167a5ccb23612c00024c2012b9f3a332a4d84b00009108272c000476056e14259f6a022d0000242095688ccda810ed7c6230eb32da3f35528ca8461d665b4660f551),
  (0x65545654a2365d2e2e2a2e23387b5c458,0x6ab39600009b823512919495f66800026a08611b6e0c727739600009982025774349d3400013104046573c5898525c00027c309500009f08920001290495cf14275500948c6fc3aa48129e0000531236d8ca24eb00911db72580492a4346ce808c4242251b747940a14e803e0334d546c180898532a20000525b5100009622aceff84cc53a367240002489ee8bb432a58d9b12631ffd016b9),
  (0x2f1b231f412e674d24293123294065a08,0x3636d8968c56e8129d4d301e29d5982829d74000008882145ad1a09436a8b5a68000013c5ae0c0013c4528b5ad9840009a2296d45944d9265954ce816ed934934003abb64d254abb64d274011a8d9a1a0e1446516de5d91b628000024502271bdc1f7be4d9a00009c8339600009c820529c1d7ced4d44c62),
  (0x41345ea8a216731e1b262320241b20228,0x19b0496337ac6f779d000008dc0818d7c540004e4131645f141b735f150001370400004c4100001370400004f41a50bbe6a00026a0ed27040014619900009f0aa4aa5d05b533b74149c10005319900009b0ab6a65edb9ba992bd531f7418c8b4cad981ab1dbad82d4a9a0c076a558296a575985a8534db0350a),
  (0x8a79b7537351415474713622302422348,0x1f128000a4800005242480004a856e47104e9b698800120819a000126123a07feb40000288b5c0c0014452100025e0c9000091096e470e4ed9cd000096252bd32009d0000012b05253864009582303fb598d70c00129044cd189dd0000044d01020d4692be2a00027c3ca0706a683e6a00027433800013c426c472d7cd40004d8670000268b4b726fa27360d92acbc299d0137f7d34007223b9a4a4abb029674028f634d1b08b81ef012),
  (0x3c2110631178b85248149a8885d64b5a9e779,0x68010645f139579576cb00565cf44268c3dacb49330aa85b7d5cea69cf526616c5182cb49330aa85b7d5cea69cf52661d105e20bec006882f30bcc00d082f61798034950152e01a2880a0006c9802701a3f8145ac0d00003fe8040003934013e05183494140001fec021c34e29a14000118c044c15a31a000024a08000092c0b5c3000496040001184040000248808cd7c4a0002842a92f2b5c0c0014e14840009240c9000091824edb2a537c7a000298ca7800014994f0000298ca7800014a194daec6000a50a6200048e0668000484125aa676e86d31000245033400025c21e8201a),
  (0x66bdc38708102e69e19c882f50a07,0x146c11ff2711ceb03ebcd6d24d6c1378675d032d6c0aed2961c29d816441406f4f9d00d5750d015ff68d0232e61c893550063aafa2ca900001498d2800029204dc389b7167407d1b4423e96b6a828b19bc1396fce03fb32ceb89820476094c609d7b9d73a00d5250d015fce8),
  (0x525141504e494b4e55122c766a9e43338,0x6b6d8247b111d82484cc5b6cc501ec44760921331d182ff5a615508226b6c191b0bb6c12307316db0a436176d82460e63a6c17668214c9dc888d36c2ece86feea49189acc0e6af8d5171f56516d8199905d5fd1439b21c74060d0e29214e30d0d7180022a09ae300044e04d32aa3465000022608000112810daeb4d000004c84d7180022209ae3000446041f99044b6d8355808799f02ca8d823fe4e379),
  (0xd5de8a8575b71b52df83970c6eab7,0x34480011e100000a48724c42e19d2300008d0c5aeb00046846f0cc925c880011610d71f356399d0022de974d005051ad25b89000228e8928a53590cc60001198b5d60008c8e294d9533a1219434316288651a5298a1af419d3400001361d400004c410e1aa8a4a642d063f4f0533b6c05b6ddaa353ad83860cce32dd100004e5b0c9542922e94eb62afbfe24),
  (0x47575a6258141813181f215b2581cc588,0x341be36919a8550b88681017efdb3a8ea0e25d88d300512db3b784de6373d134010deb5b858cf4a2032f7e2a30f5adc2c67a510197bf1d0600d03b00d0b01a02181a010538356283661a000046416b8c00119042634039454a9a2ad7030005118900022a0928938097a8c980002931935ccc00149910002260c64c00014c44659edc89d3488001110586c7866612),
  (0x272a2e3a2e1f2e3d795e9c423e4548478,0xd010c4f7a1a0180c8424680386a9fac9a004b741af64a952ae835ec953a075a50340de243b920d018aa39c6674c86982963120c0d4c8882b10515483523404a00004784da74a235ee4d18000013c4a58c4830353234222b158e13dc22d00ccc91b7d0cdcc4444ca3469440d51d0106fdee453560226b00dec38de3de6d31603ec3ab52d4fe2831),
  (0xa09e187c322b65518d3a2e2e353a38358,0xd36c6a58c4836a630b0130365f94c99fd2d27b62db1b52c6241b5318480a806cbf29933fa5a4f6c7419e034a159000c14058b18906d4c60a02b0340003c604160d038ab10aa1a02963120c0d4c8a82a34ef68d032800011304596a1126800000264252c624181a99110453e51f6cb4aa0276747e2691424195fe0e45090657f6f9d00f8e195da326803df353d46fa5a04c0c7bde46726b4dcfa8e1b11),
  (0xcc95ce67f2992c761b2cbc91c3e23a087a499,0x8c272f0000a4c6740001499c00012e19461373d8dff000a6328c26e7b1bfe0014619461373d8d52c6241bff5328c2236cfe064ea500004a84d89c828629284b000093080000525b0a4a2a58b3b37434000910ba0a00048840a0a1624a500004b16c238d06194ce818003210118285812db6c18dffaf5f33a052ca3592b000063603caa3bb169a6a58c48300d4c9e2db6d4b18906d4c63202a58c48300d4c9d0ac3d2f18960000268b0d00062e02000026c25f527ae33b6c0e733a38ee74e8c00189809c045224d6cdb6d4b18906d4c62202d655da99acb6d830cce8e3e2d3a0000186809c03fa24),
  (0x4e29142b47e940b45c2fa0c90160b86cd76c9,0x1a0000182c02a58c48301a992e151b58a57d3dc9a01552c6241b5318240200004a844563f3e94b8454900060700a963120c06a6498433324be7de7731d7c4a000288ba307b1a7e001445503aaf76368cd6fe62f894000525d183d8d3f000a4800005261173d8d3f000a48294bdd8da335bf98e9b6063c5e8b9ad0bd516db60cad1d6085f6d7956e3a000033d0121e6937b66791a000033b0118511a1b2391134014b18906d4c6720217c0a1ede5c73113a8c739ef60b9c638e80ec1a083c354502c6ca00009183096000123040a9d4d8494000288aa0000484194e1173d8dff000a10ca708b9ec6ff800528653845cf6354b18906ffd4ca5089b87b9a),
  (0x3c3a284f4a2e293629368bb0d6d9ffac8,0xd6d80f95e61cc32db60522bcc39867409433bbd340000009e2343b263c9680000268820917e8b2db42fa943f4e802b6b40934003b5e5fd7b2a55797f5ece99028a1b27401a000c2e0152c6241b53185c0213859764034640030a804f0562c6241b53185402dae8fb9220220346c003098058dc001c680b563120da98c2601639f36787b141440dd14640030880400071602c58c4836a6308805419fd70b1d08c9106800042c11b000c1e0163700071202d58c4836a63078055fcd31d884861fcd10d014b18906d4c60d0088ab113311dab8b32e0310108),
  (0x5059585f121711171255a2723d782f7c8,0xd0150462016a766654a2db6036a6fb8f338b0b1138eb6d8026cac2e831d1d3716db607462c32fac7fc961391d160342260689834043868071a025062800a35005828d4d0258048027884b009004c416400a3300525fc8ea68e8000013e10014620085399249db00fd42faac154e80258048026c2c80145a00a4e7d5a681507c45292a492c024013c590028a4010f5b3ae19),
  (0xa1cd7365c8982e52814b973ba2e97,0x1a1a8000049840f87d4253a600002b3a000001444412ee16649a86f7182a9d0036d792318c99afdf809229d0015ffa340076d0a64934018e80fc329c8469f26ce821c150681e1d18243401b91797d2a91a01ec8f2a136e4d012c01200a63aaa215af39ef08b44e73acadc1ccd6632c01200a480d014ff66b602251),
  (0xd4bef16daa29ac27d0293031432e78478,0xd04b012009508c18906d3150e00a5809004b416400a8700526894d0000024c2a83120ca62a140100002560800a8500420d7ea580900488400000a4b06241b4c541802960240129059002a0c0109ff9913a025809004b1000025887c3fb92f88a0002b2e8c1ea58c4830f3532b3a03a42794f16652d72d88d3a0306241b4c53d8029602401210590029ec01495751a1a83531d3400000134583120da629dc014b01200950b20053b8021d960a49b60918a3b3a003968d0449a0098e82f0b2db6d0525dad3958d32b75f530634e8728c483298a6b004005358020a1468000004a8468cc674),
  (0x452e70548a3b3a2734343c3f7f70a8bc8,0x60a9197d45da3104c740a55366268d360a58c48301a9926158b302824d00a8000122134f95f0b2d8000005254b18906035325889d9d226fa758085741da73e96c0512e83b4e7d3a0c5c5d923402371004d193403e6a953df4b60f18ccc83617e744c154a862256406852c62418d4c72202b3532327cc8440d321400038f0152b6117f52dca20d000010b812963120c6a638d0130fab8ede80fe710d0e50624194c544803e2800a89005813f72ca2eb6b67488),
  (0x90d5cba8eb57b380f102362d5ac17,0x1b6f4080a120cb03472231a05561d211d008dc422407526803dd32dd3cae580f7197ed604ae08c740470825121a01917cc7323401c4604575268c1f2ab66abc5b96c29155b355e2dce807cb50680e3a0d0d0ca08b8cb24680246ba524d93402733f3d4ea5ad8456332cb25db9),
  (0xcb52303a2e1d22303143372e2a654f898,0xd1f018000a22a800011904624194c573802002b9c0110d9dd25f418000a48267b03fe0ce802c363ded96804ad721852953737fe80695ce801314340148a68d001caf8e524d004c72e111969b0566eed6894529d83c882ff43bf2f19978d783ce80c55896a1a02963120c0d4c8882a34d268d009400011e1165a1049a0000004f152c624181a991a114f9460b2),
  (0x57574b50544348494e5a4c191f827faa8,0xd6043b920b583d34952a45b028cb920b583d34952a47411aa4dcd394f9e0e26806e497311238cf72910f2a4b69e721dd44e5ae8e803a1f25afe94110d008e74fe49795f188d005cfb6090415f6a268029332a854b6128dc5ad84d3d3e0efae27d7d7c8b9bd3e0cf0a0b0b5bc8e8193037a1413068000436054b1890606a64441117c51e1a0a88c483035323c28810023c2db28a34947000217022a23120c0d4c8d0a204008d0de2c74),
  (0x6bc84d6a4571243827158cc521d1995072389,0x1a152552c62418035328429010012705258c48301a99270672191ea53c0000a4ca7800014c65352c6241b0353298a6040049414d63120c06a6494195b68c993a1552c6241803532889201cae4a8e94f1200293474a6b18906c4d4ca49249412436742420004b849010012e192c624180d4c970c8072a929810012a129601caa4e8099d468024da334d00911c6225a052495204e66564a090233a013328d6d4a0b9b45e9ad800004d8750911c612544434325481359db602ed6b8a0a9),
  (0x4f4e404d4b29333d494a4878171e2a998,0x1ad8086befd8fe975198b6c05197dfb1fd2ea331d0069086c3e9b844d602317dfb1fd2dfc316c05217dfb1fd2dfc31d04d1ebc906815597801690d052ce0281f7c4468024c6124c4f6fc31340251003053f0afaa21a79a8687951a06571d0624194c50c400820a002862004c0d013c1a110a7868116c514b1a000009708000129054b18906035325208a9d4),
  (0x9ed934372f2e2e3a37222643b57543338,0x1a544a2a63120c035327429804009d0c2be2ddc95261130000a4800002988a98c48300d4c9b0a6010026c34af8b772740cee215354cb60d57fa434cd4e80b686288b21dbf9235cda74d80bce7c24d3603e53f946acb6c0a453f946ace9856eea1a6c3b52f46b604ae551c3c2f24d36c2963120c035327894b1890601a993a158abc32a996c000004d1d000009b0999d1ffa2a76cc1ae71f8907adceb605fd471864),
  (0x3d34483e57323e46b2464467233c3a658,0x1b12d6bdc93a5a11d0241c7429aa4d033611eb6f0a1e772cd946d6de143cee750400080820eb9eaecac86849a1497b691a023b658cb3ecf26ea035a9c75e215445420000a2349d00005116c1000204212330525981e198ec2c39680b3abe4ea3a048124820bb5d8c5b0000f0404566ad94466b1614744c29d306c8a000021102986800022e0839751a2963120c035327c3ca2daf34),
  (0x67979cd0e14270365b2f5155503cba928,0x6b8b07e000432042429d20b7d0d000045418200042e043e1800089c09d60b7d1a000089824b07e00042a04000022502985f3649a00008883193e1e000278c1000213021f0c000446052ecd68965193e1e000268800009a3aa58c483003532b20001088118ec99269ee9fb4045760e421d8e7504000834087c300011d0537f5d355009484a9912a4ca7800014900a484a9913a0262366cacb6000102811db70abb853a83f00020302098fc6890d410002010208c7e3448d04a151faa91064d1193e1e000278c64f82963120de35327889de11467314b4000009a2a58c48300d4c9a226327f6ff039),
  (0x4f4e313b495098b49297484848248ec58,0x35b0c1e564433ceeb9516c009b5703ea2fa362e3a1d6b13d5520d013e549dd08f21a01f2cef6063cba988d65013d4fa73e422dd44d6d82a189065314bb0022c569252de7b860ae2db00000052583120da629720045a54138105f1d2d4d91d6d803120ca6296e00415e2ea60d1447bf48b6c060c483698a5a8010a934a8b70ebfb2f358e8039b3a349e78c462680e893d7829cae3514f367071c49b17fc38e83a02cc06f60a0c483298a5580176050014ab002e181bb0a0001fc8083120ca629520040003dc8040052a4008eea0),
  (0x3d2c2e2f63487e783e673d468a5b5e628,0xdb36d994eda8dc4e81853be2d0680730bbb121a04a1d356b2344b009004cc118a6a1d356b2680544a93a8072546952496009005240000298d0b500e4a8d3a0060c483698a6c8012c7cfd8be8e5493239b69621008e80960090051154e3e7ec5eb72c9b19b7dffc4d08eb018503b8f533b445b60306241b4c533c008818ae420b8ec298e80000e08102d2540770fa4d00001de0aa056a6d3d4b5cb600000149086460d3f229211),
  (0x72da95e806d6305ca1dbb866d1267,0xd3304ebe99a6196632997d334c33a6000397016c1c71551269cd00009508da56bac789658c1b115fbe1c22d3a0904a3598d8208253598d8c1fb86b6d90cff3cc9d071c76048d6cccca11c76049ad861251c932acb6db310d75976ccb4e81cc28d604c985358648bfda),
  (0x1b254a21293b66bd6fd2305e614436448,0xd01c129aa811b04aa4c64c000149029609740b17a35826dca1c09d0000864088eaa1be2c20002170270a785131d546800012d06100010a81000024502000024d02e29311894935ca00009582a8c4a22ceb1189497380002520ca780001491a53c0000a6329e000053865a482508b3ac160078a865b129e00005249b747bcaf14eaa9400012304096c00e4b2ca92d8c75ba3ddf29a758779c88d8a52cc199166150850339),
  (0x78c4954b6290d43c1b49ac0628b238a050309,0x1b19600009f0800009f0c200021180800009c820000130814b009004e41268c8c000159d4b009004dc14b02401148125890038c8055d4624194c5514009296339658048026a0a58120089c080c483298aa18010530cdd92c090044a04962400e2a010624194c550400aa14b1b662080002230202552b1d88408d16e951eaaf9d593a0498535b12c090046c136a8c483298a9b8016609856c0000464136960090052583120da62a6a00592e6c6eeb6060896856b64b02401150463120ca62a6200429a7844eb7080008160212114d6d804d08adb06b556cd8d081dc7a149),
  (0x2958316612212e2f407935843c69adbd8,0x657a7b65a9d04b120073900808dad124d001a3902d9966ce7e00040c10104ec61ba253a0306828f5b43408d06f9448d010706f9449ad8055470955fd65b6c0a58c483006a652562781d322e9d003beea72ce960ea2963120d9a990912b1a3044946c88ed60a09f3ab25906800042901885099d420c7f6e43400021380800022f024b024011781249a29a04bb111b1960000988222c200021280d8a185133bd425d10305544),
  (0x32592a6f57382954342997989979ce948,0xd01961352e2cb0000eb2013614f03cfffd3a0388a3b246836845cf4b3d2009624b88a3b24d000075300b60b09a86e65854a68ed718d73a0910f8a48d2300010c5b064887c524d004b84d2fc32a56134bf0ceb9ea58c48366a640a05cfc0008140a8a4e4a0d0e7aa03120d9a99018173e188010181247250d0e7aa03120d9a99008139f0c4008040cb51b4680000870a589003a08044a142d46d34000042852c4801cfc02000013c54b1890601a993c407618d12e7a963120d9a990b04000009a3aa2f5824b59),
  (0x1721b933bdc08860361a23d302f1f0d8aa419,0x449cff7e04a74960f4b34802130222d8a30a5852a3928d000012c6300010881845cf4b3d2009040c22e7a59e9004a41845cf4a96c18906f7d32520c22e7a59e9004b8508b9e967a40124813ee23111268000092307a59a401078100002542000049c152c624180d4c938200004bc10000123814623111294c600020d0308b9e967a4012d061173d2cf48024a0c22e7a54b60c4837be9925061173d2cf48024c2845cf4b3d2009140a72ca14a11e9d025a8da3404801bd5193430a90037aa32c156e8f770929d8c000406061173d2cf4802460b6132238d1b180008040c22e7a59e90048416c2418e654c9a01c18e654cb436256c610dc729d819c3353014e7507a59a4010904121b5d1adb661320063c364),
  (0xadbbb7c559b64b6291128b2e3bae7,0x2936000243020b2adcb059d00000482052c4801c320080405341cf52c6241b35321a80818702d12ea2963120d9a990cc0407e7836fd6a9da500852853400004d8612a000136100a50a848a0001596800012705505371df83000125043b2dc793986a8d91898931bb5d859d017845d340a81c22eb80c016c000029229fae413a182aa2c515725b6c6d4b1890600d4ca4ac3fb5f656740300c3bb32),
  (0x54111a2dcc8ba9568433a35c2c241a90be409,0xdd415cf52c6241b353206402e7e00040c8044dcea0d000086602123bcd0d000086202e7a963120d9a9902a0173f000205403f0a488d40246c25400027c24bca00004ba052c4801c6a00b8ba28614a0f88f8f326c25400027420000278800009d0800012d814b1200719802000026a0800009d82a58c48300d4c9d820000130810b55e439d4a13a00013619a00009a3a4c04004e414d63120c03532720d1d6abc873a9a4d800095c0c274000264334000139075f4a964f173b09500009e3a800012a81007fabf05f49a213a00013440dd4b84d37cfca13a000139a4d80009440835c2ba659ffe23a3e0c00049e0473d5018906cd4c805009cf862004028063fd47b95a4d0db9ea90c48366a6401804e7cb100200c02cba009f666fcb4000092c08000009882165d3f42d9388ed83120da62b9a004c8015cd002a3235af7c72a18e8000048e045283fd46fbea4d0036d2e1289bb72),
  (0x4d2edbb1c1c92c7e3a592a87c3a249e8809f9,0x1a0a80c48306a641c8060080107201248b871246839ea88c48366a641b80795cf8e20041b80655fd226764d54150189060d4c83500ce1173fe0004e860080106a019c232b3be95200002932a600005241cf5446241b35320cc02000026c2e7c710020cc033962e9ccb34e809b336bda5bcb5501495a4dd55680088ec3c0715ac944318ead0135d221c47439ea88c48366a6414805cf8e200414806c1c62f8fa4d02a03120c1a9904e01d60080104e019adbc06187cb5f69d79a8cc6b11b047998197b3cc740aba5760ce6ea044529c22e7fe000525f6329db0a9af798e91ee982897752316c624194c57a40080057a400b04653be5e724931),
  (0xa75795e57347927458602b50d2845b27c5b28cf5a,0x128c26e7a59fa401498492c51200a4ca708b9e967e9005252c01200a4b9f800100404000200808000e7b0052c01200a50a54b60c48300fa6528400002842c18906d31413800a580240141059002827001a1c3dcdd1cfc00087c0800043e0400073c802960090051852a5b06241807d328c260c483698a094004c801412800c9c142b8969cfc0008740800043a0400073b802960090050852a5b06241807d3284260c483698a08c004c8014118009c13b6f0679e966900436052c120086c0a5890039d4010000053152c6241803532988c483298a084004002821001808276e28ce839e966900432052c12008640a5890039cc010624194c503e0024a00281f00110507825cfc00085c0800042e04000738802306241b4c503a00296009005316400a0740053d7968b6741cf4b34802150296090042a052c4801cde0083120ca6281b00100140d80088283692ea259a401098103ef5e5a019d073f00021102000108810001cd600aa4a29c14154973f00020f02000107810001cd200800005254b1890600d4ca480000531287050552741cfc0008340800041a040007338020eec547765d4c00082c081fa1d95913a741cfc00082408000412040007318022bb14f8197530002070207a876561f29d28552c6241835320f402f40a96090040a049dd41ae7e00040605cf52c6241b35320ec02e7e00041d805cf4b34802030247750),
  (0x3f1bcec8443910d4aa168f518828a39e31d49,0x19b614c1a64d4ccd26da97b7df7cb4b0eb19ae14c0608f2034efa7996908d66c069f8f990591d82e63be75561346db6091a2137ccf928ef95949029cb0b666c6caee14b9582bd70ceefed830bcd0e87a00ac2f6178c0068c483298a0ec004417882f5801ab18906d3141c800aa00507200220be4a01585e7006882f6178c036240514a0153301a0003a1c0112c4801d0e008000e51801981a70a582a963120c1a990c601c60513306800040a05cfc00081202e7a963120d9a990c20173f000218402e7a59a401024043b8680004060400020380a963120c1a990be01000085f00a58240101c0498d00008040b9f800101405cf52c6241b353217402e7e00042e805cf4b348020280929d4d9461373ff000288c24a000144653845cffc000a22ab9e966900403014b048020180a5890039f40165e51890653141480098a0028290015087b9a),
  (0x2a1f597c815a24527331392f3e40273b8,0x6c00a75dc93ac019553557c98000910b18f709675497c06000292f9300012c58ca384b3badf06000248b6e941c00092227e6e892df26000252db6d467adea674e2892ea358000125058f94d865d4d6000048c1612b000013a133096f5bd540d4e1809de985984fb44acecc309f3e199d6db6d8cdf84be4b6db36d8dd724e32746c05929a6b360ed5d51dd32),
  (0x43616c90633e3b4944144b644b6438288,0x680000113040769e8d1f030001361650105abbf326aadbe66000264211b8a16311e95263260000a4b6f9980009e214ac50b188f4eb6f9980009a22efe978c01f2c00b93f8ed306c475b0022154924d26b6c18897a59c74bbcb6c1948bd2ce3a5de7400c35f060002520c8a06cc6be0c00049c1000024e0a94266b6000026c21a8c378ad800009908d000005110d0d3ddb00cd0a2f8019d0d808a03a),
  (0x31535d4e245f5c2458902e302736333f8,0x6db0dd4e93127633a0000a1092803ffcd682a8d2800029891b536012634a0000a22b2bf21759b0b3ceb99d66cd202004520446f002e259b348080113816a37801713aca00ac29adaa24040088c08f908735b00000a4be0300014912020044204a48439bad823f365096180927a300ce8d80adab4d1b61b1f004a4b6f449542502ce302f65de5d14479),
  (0x5c434f5e526614171227413e72b06c458,0x360e1611de330e43f9d426c758754f9b5f54b4c4698dbb3805a3180a55c4d6ccca95ddf6c9f77cd64c8b41949decf05a0b8de5b1db6d98632bfeb6820c2ded9f474160342260684c1a0041469c34342800008fc0831a245000011e81066aa194000026e0800012481226d55498ce8000292000002842000013504000091c09436aba35000009982000048a04309e75a1b00000a2204279d),
  (0xa2a1d587ee5f4862f621b6556cda7,0xc6d49980012916e48344eb331519d46b6528b58f9c849ad8000026c3a8aed23d265b66d63ae229ea9a7662b5ae08842f3adb04bab295f9a96db601272f8f6a1bdceb02830d6d9935b00eeaca585aa5b6067ecbe3da8a973a121d43594c71dc5848d94000122131aec7716126b0000258b33426355b16cb940001244f476dba9465a9),
  (0x988882622c2b49852120bce3892b0e87c2f9,0x1a03836a141b70d8a00023302f143c6c900011881000046205c5099aa800004d41094a522aed549467400014900001330400000a62000005184a2bb5d00000988204a2894facc84d80004f84b53aac274006224eb18196a749c4ec6740001444a800009908062236b7ce4e8c18d52c83288e941bffff292d29bdd1831aa5906511d2837fffe5266f7460c6a964194474a0dffff27880a9d2593a6c84580004d1142229896db612e3f28b5b3ac600004b1030aa6b1b05d8325a),
  (0xa4bed4cb165daa62c11368301d277,0xa4b9e1800149194709ab7598dbf2f7896ce12c00024208e3eca51b3b196000099092802d29adc678000278b60c9087b5b8cf00004d16f425c92989db6c1725534c5b3a6c15d6d9a69b18e222844b6c1495152e6746c042a8d1b61b31110c9359b30d971e03a2659b6b0edfefba2f53b31330bff95abce832215b40),
  (0x240ec8c500a0603ca7829f4ea2c1a921402f9,0x180978239537077ba63a1b0111c88ed293436c36db94dcb7ff2cdb30d9ae273a7cb1711d0060d01b30d1214263794000091c092298d52c83288e941bffc77e0244e6800009d0c6580002742000048a04000013704c6a964194474a0dffe3bd010dc2b5cf0600056632c000136109493a19fba0000264246460000ae23a54e1809d0709f6dd99d9834b7c43194c6580002720ea70b64e8000129046531aa5906511d2837ff8ec40434ca68a8c7384d5a),
  (0x431b263466292e2e2358606b836944418,0x36d98cf94c1c3c534e812f28d018b683d346a2760a1164b451f25bb32002888525151dd9979200ced4e812ec7e19648b7653d5d34e800f1cd0d08820041c1216399f30c8de508820041412c392e244a4d6c00004e840946cd6face378e5b000013613400000a624a75edd5fc80479e0c000ace808239c6880dfe6380b32b7f8bca076a3a012bb7c4a868422),
  (0x44589a92a57651343f4c28703029313f8,0xcd802cb3dda4a1911d0228f744007fa0210af58d0e7980012e11e1001fd80b9e60004bc173a75345400004a847ba2003f901000025a0a87b9aa49cf300024c23c2003f70173cc0009582ab13f04e839e600048840000910aa1050a425d430002588db04edb999d6c0176325432d8d83252ee67c353a039e60004841726751a1283b99e9a000009e20e7980012a1300ebf25a172292bed332b857589e9d6c09df9f6126b6d80918ed9a5b2),
  (0x3997a207414a60ba41178f8741c130d1042f9,0x35b1cf3000258800012c4041429096b6750c00092221609db7333b1ee8c18d52c83288e941bfffc948f7460c6a964194474a0dfffe48c122e4159acb3a07840079900b9e60004841726751a1281dccf4d000004f10f0800f2a0173cc00095098075f9295280001596b6008a4afb4cedb0bb6b2d80fc4e74d805f9f6126b6c188ecd2d8665b60c77f1d3c854e809794680c5b41e9a1513b0508b25b00000a4947c96ecc800a480928a8eece809763f0cb2),
  (0x895a45b32981834941574041569c94a78,0x6d9a000047101000025209018ccae5322e61118000567402ed67642e9db0d20f1995ff3e3cd15160801399aa2c1002722a304008d60216ed67c67a9d0363cd01268958000046701000025c230e3c71feca98b3400008ca0200004a8434c1d47bb4e6de991b57499950fe7601cc7e325155a23a000008be021e737d3bd4b41b0157499b07ce76da4c7e3254c3423a3947ba2003d3807c57ac6873cc0009508f0800f4a0173cc0009682e74ea68a800009308f744007a300800012b0543dcd524e7980012211e1001e8402e79800129055627e09),
  (0x484633343d3f3a38626c8eb580c07b4b8,0x35b6d849adbd01109cb6db352b5b7a022139d00eb4008b191a04868c29b149a04b681e0a63d72d025c8099b0124236534701517d598e81f0154bfaf406a78140001c3a00a8c4a74c81a00003e6804b814699d57eaaa41a7a0a0000f960100008150086da8fe195c86830a0000409804d05214e9ac152a008a8cca0bf6e8623445090200408804869ee36802a50c513400004f8611600013e1090200407804d6a81500b0550f38b9e0c000aceea0446cbb3acf3473748e8179a54c3e1d46c271),
  (0x8501bc290e5d3d88713aa6f76c647,0xd6011b61f66767fcb601b8842fdbd5c474005fb0961e526b008cb0fb33b39e5b30245c4217edea223a600899037a4c8d3180e0c4abca9346008bcaf1af7e5b022c38ff035e7e23a134281a01cdeae834098e8e090da502318e8e091b08e00012610215faa42e64d540000910813845175b52a4c2380004b1025d9ad94b879),
  (0x8f0e486c0429d0dc531f0e43444240c4a46f9,0x42728b9ec6a964194474a0dffff9494a708b9ec6a964194474a0dffff949004d07a15f53a6c0b5516d1252db0623c08236120f3a39ec6a964194474a0dfff90e10001c48080015ca0086651a0c6a964194474a0dffe387016a0c0f34d09a00041853008013448e7630812c4d00020429804009c94cec6102759f0001e502194dded926b6c6072ea62c965b3002ec9f3e669d0f22834f8000fd0414d91434f8000fb046286c8a3400caa5b9869a015000004c853d2e5096c00004a8400000a4892ff966899),
  (0x109f488a42ec659fb467af5505f4c150e25f9,0x345e0b301a8828c6a964194474a0dffe3ad014c0d0000f3c0510a2e60d3e0003cd011cf6354b20ca23a506fffc83c09570d000079603e2800020d024c68f8000f240508b9ec6a964194474a0dfffe4b4139ec6a964194474a0dfff905814a753633a0000a225508b9ec6a964194474a0dfffe4ac10ca2d43dcd42728b9ec6a964194474a0dffff9494a708b9ec6a964194474a0dffff949000012904253845cf6354b20ca23a506ffffca10a8e89ca84e99800009382129c22e7b1aa5906511d2837fffe531538285f92845cf6354b20ca23a506ffff24a09a0000144427febd9ace6108b9ec6cd64194474a0dfffe48c16a65d8e4f6ce95000009082025828283192a4a1250000a480000970800000298d141418c9d000004a84155763ea6b2d80003930100000a4813bd4e7b74ec6740001444a8017627e332),
  (0x97c17d348e9c1d52994569eb5e3a7,0x6b0a800004c841803dac502000292a004009e22ad4d88c9d6182ef30225b66180004085315b53e275b01e22d35b6d8307797212db6d8503bcb909d6031506b03a83cb435b0507968d1a8083cb4d6d3100013440fdf6d744b69880009c828df6d744eb601642a0935b63115cc6f2ccb6c6ca4b98de599),
  (0x45695d2730474ec6474c373f1a44424c8,0x355009dd708a31a6e529e0000524025acc1822d996119d30000153040bc256dcca968b7641c90d604abb20e48d6db668688e0ab5349a4adb6cdb77c67859796c6b1aa5906511d2837ff8e42010000418550d990d6512aa23b6071984fa215094c76db011984fa210b48c7583bce5bea7296d9b096dbb72d169d1c518342008010504fdf143584010020609be28d6c65000020209e1f14),
  (0x332c3f5ac288844b45443f4d474c38388,0x1b361490d874274b853d67e83418503b878deac868000088408716b0f1bd591a356354b20ca23a506fff1d1c0200008440d2860a2b7d5d26b262000268930080136123a976584d8f96c9880009c93008013212994bb2c26c7ceb6c6a34ef70c675de4d36070c657aa785116c01f28e4e36a9218eb600ef70c598be4d6d80db0c657a99b3116f4048c13feebd1131d86065849e70c53b351d022a7bf6bdb48d02f378eb767e4),
  (0x3c2d383d256c5b5684353841731c30368,0x6d8039086a7b4f4eb6070a10c934d86054047f8cb6c010421a9ece53a25324128d6c00004b100002120b623dd3b4d6cdb4808009224af4bb225b36ce404004a695e97644eb31aa5906511d2831ffe40c11b284d746b33112bc41893599b263960cacb6d86d85dad0e9ad3a31b05906511d2831ffe41851f143406f8a359b0d8f748d35b305486c3a12),
  (0xa0a6397895b541635f3d4a48a7c7684b8,0xd6c6a964194474a0c7ff90c4000218b6c23e27b4d6c6a964194474a0c7ff9044000208b6cce0a54c4b66310e294de0b3a6354b20ca23a5063ffc874089d541a31b05906511d2831ffe43606214ab7ee1490d3c56360b20ca23a5063ffc8640800022f02b32e2c66469aa94906d22df2935813010013463b265c681eb96c09808009cd33265c681eb9d6c0f8303b9c0726b6042c5ba611684045b6052a2dd308b42023ad8c6a964194474a0c7ff90581328b3c181dcdfb935b18d52c83288e9418fff209025400004c8430c7475b3a6116c000001490859949846f67798e9b002db3915c358062),
  (0x1e12d34a124bb05a9c731ea1cc71d9585c999,0x1acc3d6de9b0b3e5b63361a1cbaee8c1c4758d52c83288e9418fff20302000101816d8498d6354b20ca23a5063ffc8040800040205b66950a6b6a80000910921eeeb68458d52c83288e9418cfff2928458d52c83288e941b3ffc962962c89275b090515725b6331aa5906511d2831ffe41501188a3f0d0e33b16354b20ca23a506bffc83826c6c564194474a0c7ff904c0485b55746b96100010504804004110198e75a49a000013a18b1aa5906511d2835ffe40c136362b20ca23a5063ffc81e024bf4d28d97ad8d52c83288e9418fff2020800040415751294edb3362ba9d8c3c0a17e625739800021420f02698194bcbc09a60651f3998d52c83288e9418fff20420eb4063206b411),
  (0x239485290b8a7718daf3cc112472a151bb5d9,0x6b6602d5dcfcd0a222db6c0aca2132d287464c7435ad32481a0828000eb601f4140000e4900677ee84641ac6a964194474a0c7ff90f810001d64026354b20ca23a5063ffc87602c6a964194474a0dffe391c0124b9f141290db16100010e811c2a010010e4057744fc7dbce4680000948316354b20ca23a506bffc86c098d8ac83288e9418fff21b80c22c6a964194474a0d9ffe48a04ad474ba68f20226800009383080008640aa000024302804004350157ba0f2522d34c525062c6a964194474a0d7ff90b814a708b1aa5906511d28379ffe5258d8ac83288e9418fff21980c22c6a964194474a0d9ffe48204b66555b4ad28bd474000048c18b1aa5906511d2835ffe42a04cac6c564194474a0c7ff90c404b3527286249f2a8b6e500004841d546afae7a111e3839ff0e360688a3ebe281122476c120688838e0d8fea2476c120687c4ee5b91e96475b6354b20ca23a5063ffc82c080004160556654acee729f78aec5c5b6354b20ca23a5063ffc8240800041204000029329c22c6a964194474a0de7ff94966a42b3b9ca7de2bb171),
  (0x6fd79eb5596e252b3439492a3645444b8,0x354a0001e5020001050448b871246800004985f0001e30273d8d52c83288e941bfff206091e5a85c64d1cf6354b20ca23a506fffc8082152d54796014a1c24a708b9ec6a964194474a0dffff94929cd49d1be73ad800021420e4ade712a72db6d4400083081d8ce21fd3c60475802cc3d1a0ca75124935818d594988cb03214ce7cbde53a7c00078821537a7a0d01e3a362435809676bfd2c8d6cd99da1d8b94ad26b18a877796bf94796cd811e0f0499670211),
  (0x894e6274a084373383504627353a4fbc8,0x1b00000525f018000a4800021a0850c4eadd6c00008582061845a4b6d883e1002120902faf170d9d6c00004d85f018000a63a8089c1adb1f0001fd02d83e10020a08000051140ca34809db210001fb026f80c000524f2de6d3b59d6cc0a50b86025b6c0c68987967431aa5906511d2837ff8e7f004d4118a68d89804009a22a3f7ad6c4c02004e4a47ef5ba3602638d346c39cefafa259b3093925fdccce80007a40c8a1f28efa0d3e0003ce04e7b1aa5906511d2837ffe41c11d72773c190),
  (0x8a3e6444425c426b13171b8e794d4f518,0xd1f0001f2809960f84008740b4831d09d935b054f5654b65d2d8d4200046840fd0c77588ff9d6c031e4e10e4bdf2d8c146c9c21c97be74840007b602691192e87e935b0d9e826ff8e0f2db6d420004640f467ef44bd0a23a03c34025c681a2dcd06354b20ca23a506fff1d3200894450de2a53600005674a8a0020053847e9b63bb28008014a135b70849d850010028c26b1b2e93ad95000043c107989d5a),
  (0x4f4d3230afbecc7987a95c3438423d748,0x682640008c4081f81fda9900022f0235ee470c4e81fe54f119338260945055d3ad92be180008a82f8000ff40507c2004150114b665d35b000013c40001130610001fd80a0080104c04538283692d800009a2f860002220be0003f9016c1f08010440451a0c2199d800009cb20080103c04a25d8c578ceb67c0007ea02d60f840081a022bc58824d6d08000fcc04f8180009a300400816022bb1b1d996d89804009c89964c860d14eb604f19414b26b603b607c6ee96d8c439ceb8e51bf3a0001f480848650d1f0001f380a0f840087c0b2a4328),
  (0x785e4a797f674957684e5051a551a3448,0x6b1b13010013453e4df8b62654ef516d8c6e10fed5b666e8148ee3ad87e957ae03d7e2a269be0003cf8058726cbd73d6b2ccb8b718000f3a016c49b45ee4187a9aac38e908000f3601123e0869b1d088d00ab9eed4155a7e626801aa95112f8fca7780a2d00000288a5678b93d452fa071c2715360763debddd5c740036cca159bc8450b8b3136a9b03b1ef5eedee3a0001e34024a0ac6a964194474a0dffe3b5c01260d1850000f1601b850f986800022102f86000221020001e240200008d40898d000011981194e9d4),
  (0x1a379bc283d42264c9748e488522b0c8a85d9,0x3603aa01e9d9a75b7c6800095828c0007c3009cf6362b20ca23a506fffc85c08a976adbe340004a41460003e0805ae7b1b15906511d2837ffe42a0495013760767fa8275f1500013e172a0e48008440b86eb4d3540000918200002742f8000f76016e8b1af5906511d2837ffe41e04537fca312df1a000242080000525f1500013618c0007b900b73d8d8ac83288e941bfff20d022a4524261674c7c0007b700b55d1635eb20ca23a506fffc82c08ed9864765918000f6a016f894000525cf6362b20ca23a506fffc82408eb83c047a9d30c79cc2526a96d836c3019a8f96fceb68c0007af00b62a41a9ada30001eb402db2452dd6d8360b402a13ae30001ea40261da3ccd1a420003d38075160cab8a64),
  (0x5150583a93630cae4f40331908c5f27a02c29,0x1bca840007e5009d0500024e0a010010640579914680000950a30001f8c0273d8d8ac83288e941bfff20b80c1ee8b1aa5906511d2837fff92504a7645340000498508000fc20154e82800123050080082a02d143b5221460003ef80529c22e7b1aa5906511d2837fffe525cf6362b20ca23a506fffc8260307ba2c6a964194474a0dfffe4841358b6e89d00003ee80400004b8448616992d18000fb6016b9ec6c564194474a0dfff903c05961ee2e933f0001f640234aa117862a740001f5c02c4a4b4e346a10001f5402ce8280012c4b001c90b2687c0007d3009a1173d8d52c83288e941bfffc9229b67c0ace9460003e8804d07ba2c6a964194474a0dfffe4a52d712b580fcebe3400048e04e16a1610001f3c02175dd46be3400048a0400009140800012981840007cd0088a2bba9af89400050840000944092907240043e05c466d6f400009040800005317c0007c9009d1635eb20ca23a506fffc87408a758a822763e0003e3805ae8b1af5906511d2837ffe4360470f633c19),
  (0xf4fde5d49c053dd30942b33419b2931994459,0x6908b9ec6a964194474a0dfffe491741400090408000120817c0007828027458d7ac83288e941bfff21c80c22e7b1aa5906511d2837fff92b8129624b6bdd18780012f061173d8d52c83288e941bfffc94be340004bc18c00078180273d8d8ac83288e941bfff21b80c1ee8b1aa5906511d2837fff92a8129ebb7284ed28f8000f01004e8b1af5906511d2837ffe43501845cf6354b20ca23a506ffff25302558651a000024c28c0007ff009cf6362b20ca23a506fffc8660307ba2c6a964194474a0dfffe4a204a7dd4b494df174000551000024423e0003fe805ae8b1af5906511d2837ffe43101845cf6354b20ca23a506ffff24f02586c3f12d000012c518000ff60139ec6c564194474a0dfff90bc060f7458d52c83288e941bfffc93409b0d198d65f1a00024a08000125040003fc807400004960507240042d01825a01e49f7461e00048c17414000918308000fee013a0a000492050080085602e68fd4246ce80001fd4024a38541c90010a4065987a34840007f300ba0a0004b13a0a00048a050080084e036f3ad89341f0001fc402845cf6354b20ca23a506ffff248ba2c6bd64194474a0dfff9094061173d8d52c83288e941bfffc90c0a5f91f58ca30001fbc0283dd16354b20ca23a506ffff252e7b1b15906511d2837ffe4230183dd16354b20ca23a506ffff2410295c6415074e908000fda01162e18091a1f0001fac026e8b1af5906511d2837ffe41f0168fe912b32688c0007e9009b9ec6c564194474a0dfff907405a6abb44faa586db12e0417cb45f9),
  (0x3f1e0c665389ccd665170b07cb14c549671e9,0x303382021e929acd853cde0f3f850a21d826f518912ac7e4a3b7c8f8d7e561d011d711ba8aee1ccdf4a8c21a0afaaac49f7c14606e7e4708d00924d294c16744f5ad6b1812426802cd2f98a6867716e2bbe4aeac29c851326b13c746eec8efd13243a214e9ac15fd002c2f6178c00d10bcc2f3803442f6179c037b40505b00ab980d0f0140007758026354b20ca23a506fff1c590022ae06be0003c34010001dd200810280001c57003306c20003c2c010000f0b00400077380273d8d52c83288e941bfff21f80b1aa5906511d2837ff8e2a801261af8d00012281252850000f09005b0a83920021e80ae635ee8c3c00090c0ba0a00048604000096308000f07004e8280012c814020021d80ada9d4),
  (0x72a3482e3d353d3d3f201c1f34592e438,0x6b280000226080001128158789e49a000026420f8600022209f0c000446055d9c67acb6d869570b264a72fa45d839e7ad39db011364c94dbb4eb0327f56089935b04df08ce2aaa5ad81632801bb4b9d815ad7b92e56e23a046e4a1a037251a0b7e6d35502320a3dc4a9319300005240a4828f713a04c88453596b55828aff8e08269),
  (0x930b73a9b31d4b92e5cd0964967c7,0x1b6c043abed223d4c31d6c1ae64a66fa588b7440001396c2e3c3e10b54c1231d6c5943e9ea47935b6c105732e7a676445b6c6502b9973d33b223a187263b5715f26b6c1726f7a257e2e22db31489bde895f8b88e804ca54f181d23402d727c49dfc9a198547163d874cd4cc59b1487163d874cd4cc740e0d071490b0b0d07c300011504f8600022702f76b5e8),
  (0x2b89d25d6f7c5630305b731b2d3f753e8,0xd00e53c0669a2a6381400288c48001150494937e6ea128c980002928c98e65000a4c8800113063260000a624647d9699674c910002220b192cd75e865912000478400002923bb0ae2b8a748c00023428b1d50008d09d9aebc8cb48800116118eda7467be9d0022c3c0924d00576717bb2ce240008a3a4957112ee75318000465163aa001193ae225e0fa7424328680b14dab5a34a518a31dcce71268000026c2d400004c411e197002ca642686db7170329),
  (0xa766fdd9d3e962b060993307d0e57,0xa1a4db55ca9023c605e3a020e280b934bb85c43ac4d008487ba65aa85861e67b45809b821d08bbddfb7d9fed1d00cdebd2f30dd0b5c43402c9f0d6eb62616644680451e63afc2ff5aad89a008d20a40aab09017a141f1530905205558480bd0a0f8e83b0068300d0701a01d81a010518356283261a0000464131c50008c8224c28),
  (0x35353af66e6f604c401f2638725a933d8,0x12d43124a4108e807c766e42193401f7834a1c852f9c5b0638853a57e56154e014e8f8b60c710a74efcac2a9c020470694390a740a690a74f58316046ada57cd90d029a429d3d60c48128b33214291a014cc0061c09c9f747fb3c9a0047636f7e08942cc54731b7bf044a1663a094150340bf75da0d018ad18e84490d018d214e919584441619586af3234094000047843c15b0d4a4d0000009e231a429d232b08d08b6a3f241fe5a025a86251e5911),
  (0x60919477765755186d3b316d57903e358,0x36d81cd9f887dcf32bd7076c74029a429d3d60c4405b16d6bb0313bf41389a0629a429d3d60c3c05989b0bc26bcb39ca45a99800c34041a008ed31e863c40ac740299800c2c0436b5557b671415c4d6c08583defbad276ad5c5b6058f85f633a81d9ed91d05380d185214e92b060602000c0c0460680001e1020e6a0d028ad10db68680c690a748cac2260b0c1ad51234194000044410ecdc90b268000004c84634853a465611e11894fb7aa969580ab1a8da447225a8624948711),
  (0xb0845679bce88c27f399150a59149c5e8a29,0xd01d8341070ca1aa2815987a365000048c184b000091820579d6c49b0928000511540000908329c22e7a97f980142194e1173d8d52c853a7ffac284329c22e7a97f98014a1137763ad2328c272f0000a4c6740001499c00012e19461373d4bfcc00a6328c26e7b1aa590a74fff585319461373d4bfcc00a3088db6bc19afa75280002542d84e6aa400baa509600012616c0000298858c4178ce2e74194d214e9eb0646023aa8f2c3a96db310756ba191ace766e868001245d05000248816aa3cb0ba528000252c31dd833fbcdb9d028c158246b2560a660031901e5687c54cd9934d8d214e9065613c5829a429d3d60c5c058d214e9065613a161c4d70fff4b000013459a299800c540400004d84558da53a779),
  (0x389c4ac8e41ad134d346b152cc7546608e519,0x1ad81fbbcec09b60090f330679942db0518ef3b026d80243ccc19e650ea97800c1e011e05105401aa590a74f58306804853a4ac18340220a8068429d2560c160100060b008e0ab20a80d14b214e9eb060900a97800c120152cc0070a02a30540d145214e92b0607008003038040007060220a83400008182a590a74f583028054bc0060500a9660038101108168680a66003018062e7f00022c80b4405859234029a429d3d60c02018b9ec690a74fcac22b80b0b9cadd0c9a0545330019f80c5cfe00045501193e9c2429524534853a7ac19e80c5cf634853a7e56114c04531c2cca4b9d7c4a000288ba307a9679801445503a5e475372bf294df1634853a7acac29329ba307b1aa590a74fff5852653634853a70cac29329c22e7b1aa590a74fff58524116ca7083164711d36c0cb3034dc41c45b6cc2abe72251f9ea631),
  (0x364135192333314ea67249473d4c4b3c8,0x34003e0afa4fa4d0007a30a23a95396b7f0e5479b0474b4281a01deae834c439d8408c869b167610232359408a0e2bf67d8dca4d000013218cb00004c84000009f08339ffc620fdcb73800013c41a568e9d0babac2611c02320899d7fc21698ec01c111a32cd07a31d1837914a98d0726b6062750dcbe1946116c0ce8d50dcbe194611d6c6eb9fbb183e4),
  (0x8501c2260caa2474fdfc89d2e5ce7,0xd36db6325b54d30cb6f5b64bf9c1754a76c197a5a084fe7400d98e8d000f9c2b724d001e37042ccb60001f60848bb58eee6a74276dab435b188a9da9eec8d01ca07c15f7c949a6d450ef8cdd4fcb363d1a620e3c293c476d81ec08b1d80879731d001ca32fe18eaec045a003922034b5f3c38c7000e661d8c340249351),
  (0x2b37291a325961404fa7534d4666734e8,0xd0017033449a000e49723eeca9125c8fbb3a561406fc2958dca481af8000fe8115dad58d4d20d7c0007ec08c28d6b56353486812280b5ab1a9a46928072c2445e03c8de4d000013c611600013c40000004e8659fb2797424453611a0119787de761dcc76d80c38e41cdddb08a3a03595713c8be4a226800009a2c00811a6d2708a8c5b60290000272f8d2174644413e9474db6c418c75290c6444),
  (0x4b533ca0b7487446445f2c57593e3e3c8,0x35800043847ac82fe486b600010a114b56d02348d00065298df9ae4d36e0fa000810aae7e000e08120597785743c422db810004317c06000292e86000ef047a7c2240ef9f0263a6c142a6f6a31138c5b51ee878004246a7c2240ef9f4e63a73f00074822a685069b9f80039c1234286b0001ca0b9b80039411b428d014a0d79f4d36dd0003841542d60b325b6e90003b84c4b0431bd59d6db64dc7cce7ccb5b6d8ee9ef503a9d80063350a70879),
  (0x204551ac8eafafb94145515b6e71763e8,0xd1c14580d74000e14046ccaa06ac2ba000706024de9683604001048183e80020902e8001c080d8a2d00229643483e80020703cae7e000ef8120da00452c8d20400102817c18000950ba18003ba047c7ed2320349a5507d000406040000930b9f8003b60479ffc8a147ca928100040205f060002442e86000ec811d0d816c85ee23ad998936c6b96b52d99ea9718e01fdfdce6db6db0b2edbdfaea447483e80021208d57270bfa46893dd0f00083821bd740d6557c9a20f958004141276a0e85f34a222d127ba1e00103047191a9c2c56fcc663d8b1fe954b451),
  (0xa249535757414d50533644505a515d178,0x26400027339500009c80381689797f99756cdfeb1d007e9f7ad98d766a26b0184dc7c49c77a42ce2d8f427ef6cb054bfb6ad23b180f27b7e2b21b5b7eac742ba5e66f6ab8311a01c7cd1a5d6fe7e944d0c0c5cec8d1b72d24e2d8c2d013dd44d9bf17723a08ee8600edc86b0341ae244cfc0c46b19078ad395429c10a26b66c84ac655273982159c5a0088b6091f56beca691d8048461d79f5fd7a7b7a58e8bf00),
  (0x7b79fb84a99b2f77112dbf4e7c387,0xd66daa0bf419b196db6c00002922050f5058453ad9b62ddfa0cb2cb66c4b6ccaa64a74cc856851a300710ba698072cd9e1c258d04a83078674c0397e1bb96f4ed8189330b1c1b5dce9e285914351100047415148589466246b2a220008d82000048c12c121a80c9a0a8b84c4be452c0000029200008b8220d8521b25139d00eb7e6b16bf2),
  (0xc848a9a8f852c2a2917f463add297,0x6db611c22ce0d19b105938568e8b01a00c0d004983468571001ab808d7869e2800022b02e200355011e34250053a9a00000013c53c20d6c00002520e8c35d31e24c4fe52d675940456d25a680000990c658000264201424f3c96cd046873e867719600009a26f592364e87c674ec61bb1d7ef84f3a02c457624),
  (0x9acea4036bd52fa582bc55afa0517,0x1ad800079081ac835248d0303af8a40c9a6c0003d10c4c9a4262a598c41aa6cc048073a05a503402503c3890680a0787121a19420787123400001221081d5928564d6da420004b118f3e172e3d2c00001245a0c609b38f7f3b018ecad4c75db411d0074528b646b66267a60f2f149ad9b2dd7da0534e5b7ad994acc7f72ad2411),
  (0x47804b9689a135333b4d595429bb6a4b8,0xdd15afc000f48137c1a00010b05ae60008582d7e00079c09e1a52c10002120b8a45e348470000930c500020e0c2380004941212a54d5400002443040008282000048c11c553d524847000096314000818308e00012104762dff275b60970d93825b661c94dd24674820004284e11468847000091086f7f8d343e50e0002589390d92425a211c0002488e4a6e8832ef2f03ae6993e19001fc317c32003f85f04800fe18200042562d54091a6bb0003e854f764007d09775069afc000f615906a490),
  (0xaafdd174ec9f4db05d32c630e65a7,0xdb00000525814bba87ab4eb6c0ab55c51bdd2db0526ab8a37ba74f7506b0423ccd0d630a743503235b6103c392a16a4d6db6d8ff3f2d186e396db6db670971fee04ae808e8d0a0d6138acb435b6124565a35b6c17f59449adb6db1add94370cb6db6db684b6bc45c3a75aec000f5815856be7b240),
  (0x68d572d72e13e8c5478f3931da377,0x3400c7e48ee99340065253d62a42acc460801ce807e474e5934026652536e1a5800b580df01af3b629c2838361000109050200081408fa194361000107050200080c094328d6c00020102651e6ff5a6b6a800043c10000099081f9b844b6d8000404100000a484884fb578ceb6d989d79fdab579cb6d9b29979fdab579ceb661ae1904926b6d51766c7bb2),
  (0x32453c3a1a22262a2d2d2b343a4e928e8,0x35b0588961d32d6d951456dc1a08b4ec0cf0348b7a25ced8465b5624a4d3a028a86b03c5151a00deceda68070d7a225b0485a00889d3414697fa06848a297fa0d004ef444f590d007df5cc3cf72346b4a06907e4145c844d69880009a29820009b0918d98149064fa98b69880009ca608002642521b302920c9f531),
  (0x6a24555761334271886d69713e5650a28,0x35c60008d08000234210f33d79910f33d659d635d1e000f7811f6d1ba6b6488003da049b86bdc92d6c6ba3c001eb022929b74acec0af2f0353a9d60001e702105d9435b5d8001e5020000890822543091adb7c00078c0b5cfe000f1810bb43106c9adb35d2e000f08114f54c1d93d2db36ba5c001fe0946d530764f4ec14dc800fd05ea6e4007e8215943580007d821e2b28d6e2a6e4007c8224f67bd3556c0003dc1021af4e4a900001499530000292dc54dc800f5044d55f25c9),
  (0x198744427181dc6441198d8629378b6e32ab9,0x24c650699b9f3a005150d6078a2a34049eceda6aa01c35e88951000029349e0000525b0485a00889d6c061b3602cb46544e550b096cd387903899f01e7461171050fb59d8b55e92f754ebe180008b82e2b5d8001fd020854c2b83a50d7c1aef00045416b8c00115040003f604d7180023e09ae300046205a4e946be18000898200008982cad760007e40800011d0400008bc08d97f4d7c1aef00044416b8c001110400004c840003ee04d7180023609ae300045a043f309c96db6b8c0011e100004785f0001f503a55010f33c999),
  (0xb181ae5b5d60543382515053417e5b358,0xa4c64c0001498cf00004f136518f8883b8952760c2d8ec678000268b672e68a81ed435a78a68b709cb80004e5c65800027227b42910c4ff859db5cf1d6db6207433aca4758a7b89adb6d8493201bf5b33baf22deb0456e82bfef97f22290b18465f7ce6d6a096eac6d1d941588146b81a0001f180b5d8001f18080007af0087068d71800222088a2850c340d8980023c212573ba340d8980023422638fa926802bace61b2050ca53c0000a4ca78000144656ed2bf3e29a46464008e202709a998fa5a01384cd3a5d2),
  (0x6a8d66823f3b515a82563e31312453608,0x682a00002742000388c011a2d95496b81800292000026c200038840105003dd0000013210001c3e008205f6bd1573020013c664006bc80246539dd89db60125106f69253b6330c4137e8c6741ae0c001310445026a9aa8db66180027c246415ad5263260000a48db66180027424b91f113a6db30c0013612449cc096aad828a55dcc633b0aff8af5029d6c36428148ca9270a62cec65800026c2ca303fcb4d5633c000132136477d2dd12),
  (0xc2cdce552fb2378d0a13e2a609bd7,0x1a1b406000a2223a867a17669c6c7d890900f3adb301536fc4b2db619480008182ab01c9fe334e80103bb89355361195af9e6b2a4c64c0001493612fddd92269d6c274469c88a5a2a623330bef2b01cedb1ddf9d8cb99023ad8975ebb1c95108ec1dde917c976e23a0260d01130d0131a1ca0006c08020c),
  (0x302e2261817b42353634222b7d6497428,0x1a00abd3a7d64856469fcdf4e8014bfd1a1918440023c2258ab4c5924d0c88400234284580004f183bf0353d968c8c22001161000009a2adb2ec56a9db303781311d3b3e74031b963810c9ac05c16a9a429613b6285bff54e804aeaa1a02c770d12340000da70040003d701114bfab020c9a6b8180028c2ca0dfd4bc5ea5b35ae03000565599001b460094b4c1e57e60e76696470b79b65211),
  (0x5035352c367d585b4032423e488860768,0xd06c860009625c75df24d0360c78d4f996c03a20b39daa75b03119eba35b1942baee824d94f0000288aa000004c840b71f92994a980001490ab439305cd4e83a510002688f3eac3de52d86226305244f939d6c077ebecd935b6c04f285e4add2db60a3650bc95ba7400004741a50d074a34000046c1000024c2d70c00126103514d34046110008c825629f139e4a210008b82844c0002930719da7a19),
  (0xd3a7a854877e62327281c6512f5d45358,0x6800008aa0200002642d70600099080001210400075180218363a86e02d7018002b3a000025702000628c008a7434933a600002b3a1204002543220037ec011d20977c233220037e40125107269ed3a000022680800012210001d36008749dd358720400258c8800df5004757c4ac1285a02d00001268104938d4467602ebe9a7a69d000085202d70c0012705c5009aa37941b2180024a092800084e030b7c3e9a0000274308b00009d08364300048c125000109406c4557496b80c00159d04951949674176b168db4c2230000ace818cc714588e76c0d83c663a3ce273b012ed632b2a9),
  (0x749c907a66657172272c4a4829446f908,0x1adb28254667b5bbde6db6fa78c309adc658000264208b83855884290e898b75e2285ad800009e205058ce1869911764bb38811c3bd609a8d625961f3cdd2cccb402890ba3761006c0b782662cdc3da43a053c93d80d664477c3799284d607538154f1d259973f5aee8ce16c1462702a9e3a4b32e7eb5dd19c3a5a805580341a01462c036bc050003416004580d0e40a0015da8009c0d00081597068d828000043f01b868514000d018010000f6601e8538d0000115c0594000091820003a94011a6914),
  (0x858c272a4236786768452e2e3e332d338,0x6b6daf52c2b0028f20080a2363cf5bc88b6db5ea58560051dc01330e75a5ff17818c740634cbd068e282997a1a000022a080532f46814a977027e49a09c640011104000026c2f0c9f7265b09140002b2350a4b6dc437da744e980000aa210b81a41304ae760515de369ac8c423302de1b187ce81bb0d93cc9a011759fc529b3952b59fc529b39d00e5857c486814dbac92748),
  (0x342d5623514d554f6798363e1c2e36478,0x36c4c140198ea743310d74225b6a200009c85c87bb482ceb62d8574d630000248986435d04963000025267410d741275b39f06f80042843e7651adb4480020c21cf7ead35b559cf837c002042143645896db94e1173d8dff000a4a240010c428d1725eceb6c070d50e265b6db0638fd43d8ceb0da506b0bb0f1c121ad8a6e0c00da46b6ccdaf0a0e18d1e4),
  (0x96485b5aa7359f3b2c495e7191824a708,0x36ce7b1be0010105cfc0008082206a7542cc29d6e8600043841d2d28d6dd1637c002142127be769aab6e86000418414363e895200002932a60000525b7458df00081084d5881e89d6d82c46ccf994a908b1b73000aceb6d184f2002088edb855d269db32c0d23220b73a90a07b9d41a00010381017eddc90d91400020502011a08090d235b1151200080c087bca05cf155c9adb2800009f0a2400100810eb995a52fe422db7b49c40005084a9490eafeee54e34c76c25d991f07390c951d0a4e2000288a5d968c8b8885851),
  (0x2b970b4180916d468963c8f6e91423c9202b9,0x1a362ed175bfc9862da7913401b34242b17b035d95358b6c997ae186618d71692ab1d02180d03035cfc00081c09c286c14d306b9ec6f80040a058d300081408634c0020c809870d73f00020302000101815140000417010c6b9ec6f800402058d3000804080001230431a6001054042954d94613637cc00288c24a0001446538458df3000a22ab1a60010f0400021e08954af109a7528c26e7b1bfe00149849cf5c000a4ca708b9ec6ff800525cf0c000a4b9ec6f800434173f00021a09cf0c000a6273c300028c2e3588852746e7b1be0010b05cfc00085826722fcb2825b6dd0c0008482640c0021208a290a21b3ab9b1aef8008382b93b20020e0ae2c6bbe0020e0ae0ec800838203f2c1496db9ec6f800414173f00020a08808799c08ce8007e58012),
  (0x505abe342929293529222e303d1b1e378,0x34f8300012304c50108a340f9300012104651cc16b4d03e4c0004b840000132183e2d649ec0029eb003222c604b4ad24951a1c665daef92ed32ed7308829d0254d751268012638b492ca5feee582d3a0188cf4680277f49649a00f1db9aa65b601a6ed6c99ea9d016941a0f12686806367b0492c8),
  (0xef328be7943c6aaf1a14ea460eb97,0x1b63e030001490f35705578f82479475b0135659cc838aaa8b6088d232e1bb58ba86e3ac0f36e5c169fc86b601b72e0b4fe46b6328811dbd56015e226b63e0600026421e5c4c58d78a1e316f4000013c40b2d7312dc9200a3b6d089b86e210fd136cdc67aa9a273b0398b191d00b14d9766c55313582245f709395a326a2d828db86e16e8c53b11c740d7037c501c1a00010d0418450),
  (0x619c3443333f35252a3829291c3033458,0xd150000232082578c363e559525f018000a480001170400000531a061b1f2ace801c260f77696d982c55c65811ef9d0070983da9a5a0129571960447e65d8e54470be23a023e2c74d00e23d0e4b40abc4952273645dadcec5522ed6e755a9d005a50d607d0c99c48d6c1411bb50c9adb1510384c341852),
  (0xded593e8d6fadbef5715d709e5d87,0x3729be1b0001445e949767452f34ec98c7955fb9e740f6c9276e52db0a78c705db04e740001e980b02d9ee8d66e08001e8808c570f6249acc0000922f4000f3c0437e2453b2c88c002342db15718e1bf53a7c00079602f6378003cb01134a9a34e08001e4808c57e4d849a6df2c000f1c049cbf2cd89969b8200078a022bb3a2032a76c790be8037ce7478a34298682220008e822758568d04440011b0422bc716224),
  (0x100bc6e371b86c7c79372222efa829a4da599,0x1a0e30ad1ac18f0c7b8935b09cc35408596b60eed2af3c69d83c8828402a73a182a036f0519c37435640d0000fb4058d6000fb40470dd0d59068634600115815850e9f3a8b1721a25717c57a0007d20231538290170d4311a0000258be0c00049417c18d6c0024a0be0c0004b41820007ce021bdc13443599f45134000049100002460b1a180048c100002560bd0003e501151df3a57f2cb2ae294be0c00048417c18d6c002420be0c0004a41820007c6024d33c55c7428c2f138e9b7a0007c20229423a979382234dc10003df01162fff47d5dc989a6f5621c9981d22134cca2),
  (0x470de5352cdd2fab4b03fe0b99b37,0xd07295951a6c00002542348fd34db0d595b344c4b6da00000288d9505904c8bf80efc1a74d85935bee193fdbfa4140a2e23a62b611676a3611c0002420b6109bd7e9aa800012e16c1c3636c952611c0002542d838d171e8ceb666aa786ad1332db5929c23e000144692ed2b1bda998caa34e5ce7467c236676690e63280498079),
  (0x7057263e2c2126368b232a243339202a8,0x211180005674328060014e1d278b76d8c00000a509a2c651c4e9a820df15a000014440e9e2eec072cd0ee4e80d611eb61599d289d5409472c8a32a9329e000052400000298800000a50d0a32e8018415adb015380f2740007f5eb5b0252a0be04e0044c0db5781a74046776b042d40bcc9),
  (0x7789ae5a5f575a5f17112e8399cd7c428,0xd7c0c0004d85940654d76ed2161289aab6f9980009908464303dd68f1e069d22a4c64c0001496df3300013c42908607bad1e3c0d3a475b625877e065693c410362db60719ddc68fa5015307ba3adb052c7dd17ec4fca97135b604db2404fd5d9c23b62db1930e9b5ce30c6a44a2d63a089834261a1a14d8561c68000024b02c68600125810000096409cd21130000a50d2b1a060014705c5000025702342230000acec286000146154ca018005141a010012a81d59b0961430000a10b66500c00286095d4cf771a060014104d0d9d),
  (0x2a37364e529259772e2e492f302928318,0x680b3ae3249a603ee372cf0cb025aff741cd29d18d180045c17140ed4369432230008a823e1da8d000024c2f8300012610c88c00226093858d34920001221151390d9842534000258929e00005244ac94dd706740986cc7e321cbb4b05cca74322300089092d0fd1a00731cd9c9340263c658cc9ddadcfcb53a0069753a1a00669b9e6c8),
  (0xc0ce2297579a2e4af1a557ea58b37,0xa4c64c0001490148b3133a59d02745cf5a4a5b6c042cc306f74e73a01b105224d1503ed9893d8ca92f80c00052414ab3127b19d01773589bf5219801c0c76e741c52b2a1a00000454105951a6c14acb817e9a6cd4000009b0d88b0292a22342224a8cf8b22ed638ece9d000c749ca19475355c621939),
  (0x332940ae6c26315a5c3b2422274f232d8,0x3407e954c896cbc12922c4a74c51228185894653400004c418cb00004c410000026e0800001308128caf8060002b3a000013504d4505ddd01510cd276d820f2312b319180002b3a352029ff724e87c0300015449184157b2cec020a90d088b29106f6c9d9d0075c5d34d8035c5d6d94040013912d371f49d0007f5e9aa808c1fd7a),
  (0x2a2a124ba92220b829149d89e48179345a529,0x34441400076b00a70561c34000044f01634600113c04000769008000119404e3418d0600130810850000463010001d06008cd1f018000a22aa94c9830009f8330400461019159a139ebe0300014900000a48000028c2c6818005184c9830009e833040045f0100000a3834d09cf7412b1a060014213260c0027609a0b8f64b428040014c4ac34aaeed766e08a0b2952b00eb1c9e9d1f018000a63a818d060013304d7ab47d06000288823a8636fd060002921adbe6c4eb6038077dfad13040046e0569c54e4ec1413ff6e67403260c00278e7e8f792),
  (0x629d562f3031642e3d3b29323e785e738,0x1b19600009f0f281453cc65ba6c6580002742000027422500000133045f71ea4b4000014c5511309f17bd9c0d2decfded3b052dbdd7653a0c163a841b2db8cf00004e5808e86d1547e9d61821867c935b6c18eba467e65b6d851aba467e67400c19f249ad80adfc76196c07cab11fed07f3a7102a97800c0b8018d014c5d90901a1c4003b7804729b2933d206871000eda0126059b81f1cdf8220),
  (0x6e338c4c5a4c224d24212931294426228,0x341d0c0008582540c0076c0a3da8d0ca04538bda9a000004c85cf180013210000027c2308ff5cf0600056740a9c2213b4e7e00040c17184f80f0cf3f0002020a84f8104ce802ee2e9a0000010a1617d9c69250f2da319d003b43a6801ee4b84b41d213bfab332978210a29d0538c007040abca0d00f8cb743407196e8),
  (0xba3835755280782f30302525383576858,0x6000014931a60010d04c6860012c58d0c0024a09a749093acdb0a8fcafc259b6c52bf2bf09d0cc6980041c131a18004b85891946b35634300095081ae2e9ac1cc20004d164c30009308ccd609125839840009cb2618004884a66b04893a0072df734934026193800cb03b6dc400ba7430214551a0c0d7134d6db0537c53f92d804d8faa688ceb9f80010f07c52966003be0413141a0e8600043412a06003ba04933df77990),
  (0x7eab5cadbc655e765a7e52593b4ca1888,0x3495cf180013212280008c825c7e5324d8cb00004f18c9cfd80013c49200022e0970d9c8665b9880009a2d12dda584ab531a4d900113062f9b200226093100013921c44b2e069d06d4b3001d9808000ecc054b214e9eb06224008c3ba824d03654cc00762024e8fc84e596cd533001d780a991f909cb3b1800045862e7f00022c22e1c62126aa4900011211d70d56f7654973c30002924900011c4b7695878f4e9240004512f08ff676a519e0002323ee3280e0a7b9d19030008140ae1a1800020302a5b15a71a198d3000804098d0c0024c2c68600129058a954d0d5000043c100001221000024e0984d3a),
  (0x178c104ce228fc824a2f98d94826223e46ef9,0x1a0104304b9234007c3c9d593558458d52ccf0028892813b5578a8cd294f000029329c22c6a97e78014994f000029881278c422a141e75b6013c9c241a1fe5b02b8e74c138dc4740251113bbafe045b009231d3be533b318e852cc0070b00a94cb90ec80d052cc0070900aa75d4495c81ac69800409012414a5e00313a004000707009c1c782b25031068c28c81800407011d698fda370c60a21a00008840b9ec00088408c81800405012cd8254e451118711baf291400047c151475d1dd881c1699a8913400004d18cb00004e863273f60004e849200023a0c658000266087a848bdf7b2fc1ea7b14e400004d85cf180013612280008d82000026209358a53c461deaca874b1),
  (0x85416657574950121b2b76407b373d3a8,0x2880001493e890001491893af917d9cbf3a18daa0a0af97422cde8000418430c90d7b0e154c76c00d395691f62f8be138eb180004310f4a288df2e4d301132d2c20f6ca116c6d8aab9c73d51862a8e81c1a0611434e500ae5b4680538c0072700800012a113a63849ac60a86edaa27e658c00000292a48c000910bbb180f4ea75b079e74089a9668a38c1108e4ee5c62d23ace10b31),
  (0x4e4d343f29326140326d3c3c9a232b7d8,0x29c6003ad807554e1c89d800002742084fb52aceb00d4bf363896d9b34490f342359953b0fe194eb602cd5a4165b62808002722b531ccdc4fb9d0000095081df3b4d05401f9b2c4a9c6003a480400002921bc63c333adb188ecd5a4965b63d1dfc76582d3987b551a418e9ffa0051f70011272eec08337ce8c3ec2a8d14a01c5169aa80538c0073d00800009b0a6cf1c92),
  (0x69a14ca969d178d2622f0548c1e1e1092ab49,0xdcf6354b0fc00a4800005316c0032220040c524531ebde72e1763a055b000c87801050a6523173e3f6f762d8cc283006bfee07f560f55e8eaa325635cbf001d4248a14ca4628bed1ceec5b9ec6a961f8014994dcf6354bcfc00a48dcf6354b0fc00a62f2001cc22cb3359bb0e636dc67de8e9aa08ddf6f09efa2cc20345b36c2b5765e8b24df1237a60f1d6c60b542993f642397fc558b630a2285327ec8472ff8ab1d00c06814e3001d9c024981a642870690200085c08db86810b020008540971a000012f0431400021302d80063d40088aa54d000009682000009882000108816c0031e60075284dba),
  (0x2939382464438e8ae7524c48714545838,0xd62e3f2c126b6db063c7b6ecb361b815c5d47a74007cf683402a0600384c0125b775db643445003beb3ec3ce4680540c0070780200004b86314b0ef964089a0a92b1ae5f800e2811e9d5d72b64edf3160e7b1aa587e0053173d8d52c3f00292f2001c30239d1fa3f798735b51d060e523d0dde5a82d28b614491e86ef2d41694740323d0dde59deaa8b6c0032320040c7e801b60a068ee3a0112745266de7088d009b3d2842394e62682ac959000c8980104d5f4b674ced6a2),
  (0xcd4aa3f409dfd78ee251c5bbb0337,0x6b6da9388000a222964a91383349c4000524b76c00c134eb0000248b6c3c78f45196db6172b94edfae9d0766768d03809cc49af56c29d7bd38acb00000a22db4775f6ad2b4edb13aca1614690011d6d8f1435944d2db606db2868a5f8284740b18a34940ebc54e9a00002789d0280013c42c479fc96b6d3200013443a592a44d6ce616ed8018129),
  (0x50862f3427334d38282c2a2f3022434a8,0xd6c00004c85507189dfad800009e20000149740500029214313bf75b60c3131896d9818a61bc2ce9994a65d4d6dea0f906935bd60000144425b40509db60b924e40299d047c56892d8524e3af59d660dec82d35b60c44960966c26ab87004eb9459151a2440004a847d91535a92200024c258befa),
  (0x40323636af623f8550143062514f2d2a8,0xdb6c17aec2a935a9d00599f0b33234011533e16664d005e58914434b55d400020f80b600198900200008b09c7198702c93cea800041d010d98ca9241b223b61b319524661847a014000ace8000419010598ca921c6823b1b0598cba4add93e663a0161a070a0c15f71a3140000122810000120406e68e80a0005112a2505e2b60750500029209a48e6eb601ee2846b600d8b6d09),
  (0x7451815b3e34328b812e4e233835222d8,0xd0e80a000531d4000201c0218a09aea0a000511d1faa76124c2890010060175050002927a6b50266a741adc9001002010c2d9c894ac1d0021edcb8b3b00d50724b753aca2280ed2aa680000990800009f0ba050002642068bf7ad6da64000278cc40004e84569ada8d64e61a4a9780b384c80004e4592a4a44ceb06e0274d6d987688eef92db6629a23bbe4e805bb0e9ad857e69492),
  (0x411e90e9623134d4c9901c52633361305e2d9,0x36db6db67db537de6ecb90f59514a08a1da205000673c0094b3001d7200b5e03400074f00a97800ce68010001c5a009606a1028000e9a01000672c0094b3001d6a00ac1a0b050000714802386811100044901642b7634042888800223808000095c0ecd000004fc15594c5000081900b60019c3002000088a0272bc54f4100000a4800005085d014000a4800005041000081700b60019c1002000088602a15e2e800002760be50000815008a297eb4f7320a58ee0052857048008130092a76684ecc4d0a348019d000004d416c000203c0228a41ac80066dc00b4d4ec949d0061464b13392bd7910e69),
  (0x4b4c757e357b38a3374e40643b2c32408,0x6b31ea5f800e1811b30d008aa59800ed900418d009020012e1548c0076b8024d38a680481000950aa46003b540125d180b54c41a05b51c89d8d19000cf38010000244224a8ca133b628ddac5a3353a366a59800e5040007282c800678c0088222c904b36db26e9ae544e80c800677c009294551a0000025881a8fe9a618a99800e3b0049ad9ab625b6c0124a82d12675b6151369a35b662c189824d6db60b57e6cc732),
  (0x8f59d58f8378506362604245524b52398,0x6db73d4bcc00878200010f04055ae6ea8e79d6d8f52fc00702024b03f46818d060013616552cc0077b8020003bdc01000658200230109c93400c983000990aa66003bd401268fba6e1964c18004f154cc00779803bafc0169d29db6db64003007001d34658395160f9db6db186dfd23db1f311d0064003003001d4be22126c9ad81533001d30286af748a196d81533001d102a657ba450ceb6d8407fa21b2f49adb6c05e73a5ad5f2deb2ac9096ba96abf9447618d5cdf6c7e714c18eccc7a9c76fb13716fea3ac76000e281260),
  (0x1890c7c3322128634731b7975357b27d40a19,0x1b16bcd58a929d6db6316b0d806e65b6d8ca261b00dcceb6627c730b24d6d9b6d198f193532cdb6dbd95bfdfa326a75cc986a5797327c5798010983e2bcc0084b1aa8f800e5405513001ca80b22a5f800e5404a89800e06801885d0183235e158ec001c9808c837cfc906b9ea5e60041a05cf6354bfc008340b1ea5f800e440485a4a3e52d21bca00010581634c0020b02c76000e3c0492b51727518446ca0000950c2580004a85cf52f30020902e7b1aa5fe00412058f52fc0071a024bcd6cad1f7a313406340c00288aaa59800e018010001c03002000cb34004460e1ba030970a2ca01800525543001c010024e7326ef17984730e349e00005141003200180a800e971519a8b7cd8c5adb73d4bcc00804080004020420287dfbe65a422),
  (0xaddf939bc4a15959393968292f4e76648,0x6dc22e7a97e6004a412a327b97e6004a410467acac675b845cf52cf300288b1f1a00024d02845cf52cf3002860c0bf2f7496e1173d4b3cc00a4be3400049410714853e19d6df128000a22ac22e7a97e60048c100fcbcd25b7ba303c000a4ba028001497460f52fcc009082061e676633adeac00002450283dd152cf30028c2f56664aa32d6c0000288b036d38dabf4ec0000292603857e87563e75b60650681cda5b605abff4ac879d01d183d4bf300256087e5d2921d8799d48ceb638a3e3b28d74ac000024a093893d3400004d85d014000a63a8286cdf92db6d75050002888db14c8b699),
  (0x4a270e8632e0c4623521120809f7cbe764819,0xd6cc86000e4601845cf52fcc0091e0239b428d6e94c86000e4201845cf52fcc0091a023df734d7c4a000298800009b0ea184a8c92db7afa140005111561ecc0c33b6df428000a4ad5988cf5d3a0017e75d7b2c490276167f4eb6d89f0c86c935b6d99098ef8bd32d1b6d9876ff7d88da9db6d997055a496a9d7c6800090c0ba307a97e600486046141c0fead1af8d000120817460f52fcc009040800012081845cf52fcc00904080b7c5e24d94f0000288aa4b4b08b9ea5f98012f047460f52fcc009540ac578b32d7e194a6e86a000525d014000a4ba0280014c5ee8c0f000298800005185d183d4bf30025a0908b9ea5f98012981740500029209154ea96e853adb7460f52fcc009582326b28a42f8d2),
  (0x330e4be46461b0c0c27b5253c955f27948a19,0x1af8cf50004e437243d99a2a88eb6c311143c16934da410004984ef4ba2dc6796c029d94f502be1223a0c6a97e0039d8058dc001cec02168f2049a00c6aa7e0039c80476cc812a658d54fc0073700a9566409533b07ba2a5f98012305d050002460c22e7a97e60048c13141c6be2a00026c2e8c1ea5bcc009b0b2c1ee9297e6004841749400090823ad329af8a8000990ba307a96f30026420000264308b9ea5bcc00990c1ee9297e6004b85d2500025c258c19adb7af9a80009e2e8cdea5bcc009e2a94b6d47c276dbe6a000268ba337a96f300268964a9616330a3a4a9f98012213e6a000272e8cdea5bcc009c9a2496e4eb707ba2a5f98012c4c8a97e003948058e9bb969adb845cf52fcc0092305ba4a7f980124450d89e25b707ba2a5f980129322a5f800e4a0164dd739c09),
  (0x1486cc52cc95b1409d5c2a0e6953f0fccc669,0x34008d180b54d180b741614640030ad0014c14a328d7c540004c85d183d4b7980132125000024902c6a97e003ae8058dc001d740218571b67b624d7c540004f17460f52de6004f1000013c61173d4b798013c4000091c0b1aa5f800eb60163700075b00800004c204d9942a0ca0f7454b1e600565d00a0005661173d4b1e600567400004fc1000024680a9660039220040007244008a5bd0c2ea71d8003ab805d183d4bf300240c021565f9e502e75d2b322a5f800eaa0100002404024aba01d40c9bab0000136166454bf001d4c0200004bf012f05f9928a5d00a000565a00002428080007224008c0b01c0a2f34966482000958224ad1a2abb910475b600004a416354bf001d34021d70602280e5396d8f52fc0074b00852e46230e5d08e92b623aa0b9a8a4d373800013c589bacd7575b9cb7380001345e96e467c6eef411),
  (0x43397211c5c1d5747e4936cb69018aa070759,0x3439464830009140aa46003862007c567cd0000013a163418004e84648300090c0aa4600385e00400004f417bd563418004d860f7454b1e600565d00a0005661173d4b1e60056754b3001dfc020003bf8059000c3340040000904092b46a6aecc84d6354bf001df402c6e000efa016c0030cb00163430009782c680c002b8c0ada87a4e98d52fc0077b00b6001864800b1a18004b411929fd42cedd183d4bf3002494021bb551a58a6966003bb80400077700b20018628008000129045b506c9d01920c0024e0b1aa97800eea017a6535f128000a22e8c1ea59e600511540778c19af894000525d183d4b3cc00a4800005261173d4b3cc00a481478c19bad4063430009082a253624b6c000028899152fc0076d00b6d2c2936ab676153093d27d3accd4b3001da4020003b48040000498467220f7b659b62d1078a0bd3a00c9060012c5523001c13003a714),
  (0x180847638110a87a431494954d19949ac30f9,0x360d47eae5c67433c4ce9adb618961b3144b6d8674b0d98a274c143228d30303a84935b6d832ecb58f65b69b1cdb2647981a707ab162293a6f802b930055283ad00680030dd00152f00186e80080019c8800aa4766b201ac6e000e0d004340552f00186d8008ec02b1402ad30689223c80d6354bf001c1600a96600382c0100061b2002a59800e1c80152cc00730c00a9b72862bead310358dc001c12008000e09005b8154bc0061ae002000386e004000730400acfd4bfebaa26e20d6354bf001c0e00a96600381c0100008350080030d500152cc0070d400a96600397e00536227b89d2b2875886831a180048e04e154b3001c33002000386600400548d0009a0bf7eb8b4f9ac09788),
  (0x1512181c1c36c42d28282a212f2968588,0x1a13c0d01834012c340c2863400c57355251d288976af9240005262f9cba00029200000a626f9240005184295269dd3362344a9d6302da6324eb6304497d6c61aedca93a0088c7ad8c29aedb093a4a0cf5f14d000013c5f2900013c4198a4daf5ce00004d161a95a01349),
  (0xbf369cc6aed1376a791a7858da3c7,0x35b00002260c5f2001e1022c68e8140009b09940a8534074ca0004c84123b73d74ca0004f11b2e3bf64e80464a833666736db982a62b654e801b9569ac046db971becb602956e5c6fb3ad93aa86b617baa8d6cc7c4969ad56db64dc366f89729e0000525b6d92925376a99d6cc786cde632db6d88725377759),
  (0xf1f305bcafe3cac592ae530718a47,0x1adb5000045840aea75ba54ac998a45b450001121342eb5ccf016c20458f63b3064da5a97f85bdeba089a3acc6341da080fc5486f658b6db3085089b468b4082824963a06b0c95ee870c4358266b0c95ee870c46b18f8a671a224af289adb19aa32b4537b58903ac716db6c6d5bd71d367e55975c48eb6c15e0cf5575bfd76c8b6db05ee8bc0ef182eac6edda3a0ab01a70a381a0000f2810e0d6ca288b0),
  (0x86b98d2bcda5de47a2e3136c695d7,0xd9b6c2a5fb0d43753acc313b55b46b30cf1ceb8934a8000040c1186c8f0b2d9d0200029205c9a3084d9a75b0784c72ff52db6c2ad0e615b741023a60001cb020000418563e2868074eae8d1800071c0b00002188c38b924d194b3001c502c1501a3932c453b3c56014e8060a0d1140b25fe486b000023c218489f10d91ad140004684113fbb931ba4),
  (0x5f4751503b1d486d90b17634315829368,0x6cdb34c7a994530709542b91d6c0514e25fab00189ad81645d9a6a27767ca2d9851a2ecd3513bb3e51d538c0072202781a0f0a60d04010020d0230aaf0d05150040082c0800022102e61468000048c10000e24069400008240bc7019a6800004841d400038701000013610000207021e199c4b4a59800e140400004c840fa841919d802670cab769d060a80df91960a004009c8e93b3c5ce54e8030efe49343067501bd932),
  (0x7aa59a940a93bdbed1ca34d0f45d7,0x1e90202ed5c4b669176ae25234e80478eaadbb277fbd8ce74eb6020a86b60eaa2cd1adb0aa2cd35b66a89d0cb5825b6729e000052449c94cf44675b616189786cb6c195da4dc49d3ac0f0c5435b0150e68d6c4ac204174cb4c9ad9f0300013c583ceac9c8fea5bd000009a2c05d83d7b4a79),
  (0xb2603a294b4e73ad4b7d2935292935578,0x34d80007920252cc00719008a58300238a8c42d8557a4d00544180114658a3fca2a7246ac859d1509c474061510a61ad844100110811f24a35b08820023e088ae494d150000fe81000011d044af114f35497c060002920001fb020000236080000298d0453cdd00003f204c10cb0825b66840007dc0c04003ee042fff64599d00432b0096804a3ffd8ce666060a4c553ad837a7934d6c4a1c43ee89680007ac082af12544e999),
  (0x52bba4cea3b9084646130bd3e54188e0aa929,0x1a000004b854b030025c254418011381000025e0ccd14b03002542f80c000511554b1800f9c0400039b8044a00008940ac5e2a4c2f8296318014952c03002920001f28094b3001cd40252c0300298a960c0088c0a8ce78dd0000091080007c60252cc0073300b296018014454b0600442060628eea9606004b152c6003e10130293aa24e80000047411136f44b44f532740a883002320a49a8d6c06c93535b128245f9d6a963001ea808000725008a80002260bc5b51a49a58c007a6020125450bd98f0892a27bcce8db02c446fa096c14b06004584bec1f7e674da963001e580800071b0080000890ac4628),
  (0x43765d66693a4c5765677b4e508b49588,0x681c0cb00b2a83510d64410020423a580811f9bf83992235b63109602047e6fe0e6489adb6616e51e072aa55f7a38b16db1b1520f939926d58d78ca347409e399ec16220d6625c0713e9581b510d6c12bb0a3f5d2862b4911adb18ae52ab9aab0d23a5b344d6d9b07306279e43d2bf7413c5b6db6db41ca8e6950b9afd7bcea408754b3001d0c030c0a780dc4154e3001d04022bc0d0000fbc054b1800fbc054e3001cfc023c1a0a5830022b02b0a30d0114a883002290210aa98),
  (0x44b56c386b254efbf7d3178fa8c57,0x6814743a1ad811719848d00dc98ba326b6d80bafc84ae152db601bc5c8210f573a0428791941aa2800010f041083e8692800021a081f86dc91adc880009624810021608fdc32a3064d6e4400049124080109047cd4f4bae96db00001290000468448c6663af89f3ad823570d0c8d6c153fb3cf40a4d6c65bb4bab5f9cb7acdb2959903ec05d823b194666710a802831),
  (0x85193c45ee5f7f84f5cc162f5da07,0x35812d5d89a244c22d89519847ca23650c74b14385b0684010021209bc2286b306c96ac68d67ca0e639d812682a25070d91e365b28100014928008014c47d9e0b8871a75b061e384c738252d83140e131ce094eb600e131cda34b18c489d0445fa6f3a30e09654464d66047b6a0bb5a9660e91b6a0bb5a9d00e98a0),
  (0x4ed18a44ee5f3a46ade546ae9eb17,0x6b603d55b4d6c0658494992d8c296125264e98171314698c4e1a74d6db02943665496d8d8dda29915833a00001070523286b0122328d60a59c31e9adb06aa70d98f25b63400000a22e345cd433b002ca1526129d0362561b0536cb6c77b5dc5be43f3ac064c6ca024),
  (0x46536b4a534c121e90aa2e4d55332c358,0x6831b5489f7c7f4bc9ad863555ad65312f7688b61b400000a2363287e9eed2d98ec00c3680bb8ed034a3acc3110f53def4c4f718b18c312eddaa63eab94744c0d2e1418340000e0e0162005a3f000f8a00010a8152c3428a000382805880168f400200008e820001098158d6c0a553a5535b0d40000136171253544400004b8743c58b500995082343938b3a0010929925b00c8fae58bd9),
  (0x7cc5c2860c1c3792851d056691ac7,0x6db619b654d11b33a6d856d05792db609b2a0cc2d9d005c2e7b4d5401878ba12a486ffffe099d6c07f8e6730b2db028d8e6730b3a062005a5f0009a328d004a8ca68058b59ad370080082245db50709d8e4a866bb3a27450680237450d6011803a48),
  (0x6b624a4afe5758757da3b929ecf27,0x6802508a209eeb40500200298ab2b44bb5268010014456576f08b35f6a259b3a2a6e01001098122e0a76a1130000a49b884004220484b14fd13a1b1bddf2c971080083408a9645f59894eaad8120f5983254994f0000292d8140f5983275b00581fc16cb600d53b7de9334e831002d3b800469aa34d8a509aa69b61300801361d555d8c6b6c6a60100264200001446dc76809),
  (0x5559a134453a3821337c78d36b6e63608,0x1a6df19000fb40494df9b4d54dc04003eb011c3644895200002932a60000524dbe32001f48093762092274db1e2366accb551b651db70abb0d3b1130348c885dced91b6d9954f94e89531d0345828a9531d06800020480a9618010240499ff710c86828531002d4d8007a14a6cffb886468000024302a581801218131002d4c8004000096c09b9f45321a4d014b00c00a10928b681dc66ce5a5500300298aaacd4179ef6c608d500300288b35d8ae28bb1d31aa0060052728c20c09a25431),
  (0xbaeafc990a9ab567337d8cd938c87,0x9528000159d1b638d18a46ce8db259449a79d328600023236cb9c4365980e74dbc4003c380470ea1a6e02001e140238751a3629eff7a68db2721b24e4b46d8e4a6e89b3b63bcbc0ebca759c04003fb01151d143580001121788007f20238ee19246b60001fb808c2f8bffbb26b6c9c0007ea0222dfc8e445a5b64e0003f301652afe47222d3af8000fc405ea5cc007e20237250d3808007de0229b928),
  (0x179484c24110a4402a2e8c0dd03744493eb99,0xd0a84a168c15491f018000a6216e8ef6e83048e17582add4193a011959d2dc45fc3c6740458c534058958612debc4003ce8048392a5df0cec776bfe79f4e98af15215e2001e6402299369a1a000088827c300011d05f052f18011d05f0c00044e0602001e5c021ca2d66fb23400011e100002360a960c008d8200008940bc4003ca8047d95d95c3f93400011a13e180008c82f82978c008c82f860002230301000f26011bf12bd46dae862d56300008b08dc41001170493b33ed1e7458aca33a464f87e0002b3286000224236c9c7700313037686971),
  (0xe0e5c6380fde448728b9bc5c66737,0xd98f8060002b21e6ae5bcac0d711d80efd39c54ebce9b0a86c68015966dba200009e211272be5a4e9d6d80cdae70cb352db18519ae70cb353a6c2eb50b5127c9adb03b75a85a893e5b6c14675a85a893e74188016bf400230af0d00971a038b734000008e82a5806005084946d52c018015955e2001ecc024160ae701000f620114e46a6fc0007af00bd4b9800f5e01148d2d),
  (0x495b7a8c5a545f374a2f3936172f503b8,0x68000022a80a45060a34d8480400938222aaded5a69b1aa402004941000013e1b115402544452c6003f3805a000012306224a8c96334b1800fca010176b159974e950000009708c72fa6996ca10000524474e8cea73679d361f34ac338a5b6c09b5a69e4749d88e9b059d6f024d36075c6e593d96d82958dcb27b3a6c0635b0c512746a692b60000098821c54dd6cda5440da01d09),
  (0xcf1a3b7f3af6495cc235c86fa5fa7,0x292d89020023e08b03205a4dbceb6cc22ddeeddffde58cdb12b9850fe348e76940445a19c926800009b0c65800026c20055c2768cb719180002b3a351013b5814854ef43e018000aa224684d7238d3cec30828c7f5f2324c44509ad0ca3b9d001d15ae064dd5b309abf517e5d4b40000288b6078054ca74be76cc289bf4a495d5ceb662b14997c89e5b6c30eac85a38f1704740001cf200b1002d988004b82b3050),
  (0x5b994f793a2a39291e5362855a8059378,0xd5409808009982cb1aff4b5498c9800029204c04004c4100000a10d2bfd2dd026020027c2b125a825b000011c81000013a17b112aee01198dc08bfe20bbca7405787de92d0a88d9534432cdc1548465a7dccd349d8cb00004d85940042869aab646780002642463c72d095263260000a4b64678000278948f1cb4275b233c00013449906e09b2db6000013944100112811aaff89333e9d6c481001118123bf92c926aad858cd8dc32),
  (0x6a6825388a94fe6c58904d39244b23328,0x1b61b36b22ea8b991b84f43e178e3661a083ee7d47963cdf1e210ee980a0e03748151c051530340003f38040003d140152c6003d1401260d15050001d9a00b1002dc28004481558154f0d0000114c054b0600453010001d9600b1002dc18004000110e010000454805e34000008a700a960300262088a334054a980c009f0b2ab572a92a580600524a980c009d08000050869ab97402a6030026c2d04175a2c50475c8e349d2c587459d0054c06004d1cf09f48d71eaf274051490a0c14),
  (0xa9a1559f8ee74a8d01ace92c224b7,0x6d10800848ab76b3d4f54e800070c08000b75a00110f45068171f8b921a4b12007782a288c7e2e48d000076820002dd38006945cc8af464d03505a8a8da4a5b303550d38eb23e7488ecc085181f460636263ad9816295911567396d824e712fa6aefce800e7cec74a935b0c18d96e564098422d8614665b959026108e800cf5a5d646b61b0955e97b62d26b366c35ee33e4140f2),
  (0x333e3d59574a3c5c36464445272b80558,0xd361abf7da765b60c337f01dcc74eb6ca5156aa10893400004d85b1a8b1c67a165eb600000a2219e1a5e2fa76d9b62250e97a54679d66c0399bcfbfd2db300001396e69ff9459529d6d84717c2ed935b6db1539ab4cbb52db6db291cd5a65da9d00002ddc80044a1468026cc674d00d118ef25aaa9600c00aa2804004312324a8e6db3b44200208876ed67b01a9),
  (0xd52d262a30454e6fa6605e7f404156448,0x253847c00029329e00005244a7800014c65352f0300298895a8bbba0d88d6f73ad8971a41275b60468f7ac3626db0bac9d00005be500085014692c4801cc80c8a1a029bab6e59804009b8262959f27d24a88b600000a50ecc02004d4100000a082d2a899159db628800014917afe09a62e9d6cacc02004c413642a690cb00000a49b36000027c2c337fc588094e9b36c3d146862a96cdb333a4417a06e75b4c02004c84b609c38b2db666d72fe0aa4b69),
  (0xd07b904e2d4f515f332f51582f5035818,0x1a0000705008000092c0a96060049604002e078004000092e0239a4b120070300a96018014304c53457a11180005674000014b054b00600571d4329765360000564051cfc8ddb1b29d7ba4d2c30020c809ad44f7dd94d8000159d00295e104edb13020025a08d7039c7d99d6c090a55c013b004127f6e674844c000298ea6501315b6e1430000a220d5e9159bb6c0d290ec275b0600004841204ecdeb6db04ba3ae793b08980005115412a96018014211388aa),
  (0x2577844b37593034262a3a2f21357ea18,0x1a008b5194d04b09003dc152c0300298ea113c35a144b29003d4115400c00a2296a0139935400c00a4b4ae94cf6742a03cc2ab449525f018000a481430aad127400e0d7c32cb6009e04b4a7a7404599234d0162183c4b41b14b2544029993dda2b47ad3a2d2b340d29050ab4acd068000109c054b0c0084e022e7fd81b21a0000707009a14002e08800590528f325ebd8dc8),
  (0xd14b7fa5fab3336f117bfc1160a17,0x1a4a08cb00004d412ac17b50ec9a0000278809ce720d0a94d10d46580002620a606501ad7f9db27252f06004e5854ad383968ff04743525b0d6926b62329af06004d11531d210c65b1a329af06004e4a463a4218ceb601d145c164d6c05d14ae56a5b6d822a1213bce573a0482f5a799340a8a9c26d849a95254b00c00a4948e136c24d4e8d80b1ae0c31297cb618a06b830c4a5f3a012a328),
  (0x525829343e223439343acf9654845b528,0xd0f8180009a20a07b264b664c04004e58e4681dac67404c714e49ad866f6f99d658ccc393be9e0574e804d96e9a016ee4bf5e65a017ac9720d429c1e71035f1239dd439430a542853400004d108cb00004e863252f06004e85196000098408ec4d2d4e4000004d854b01801361000009f829ca881ba04aa580c0099089c22e9a119600009e3192978300278890d97125a369808009a23e494dd5d6769808009c92ed3c82169),
  (0x495346464ea080a54a31503371545b288,0x1b0061b4d03d9be9951d66c0587b41707f4474c5b1225f00467a0eea8e84b120077f00811e1a12c4801df4020b82bc689612007de0252c06004e8694002e42800521466aa269652007da022a6030026c28eb455263260000a489a594801f5808a980c00990a9ad174054c06004f168c35ad3620ae51444d15380c00a482009fb26e84aa28168d94d000004f17c0c0004cc102dc36bd4d1000013105a0ac582e4ce5f0300013e105140d1309d1a828e2f4),
  (0x37374a132b6383cc586056702634465c8,0x300b2e98d9a37ceb01b1925472d2db6057b8a386f149c4740786808a2aca28d0000025c2a5818012e12ca29a0a92a96018014219010012a127629f6a53c0000a4ca7800014c65352f0300298cc080093092d6d3ae2741552c0300288961ad344b748ca7c1001490ec94da86675839810012445686afb12db2500004a6404004a4b2ada1499d3605623a34d8482870dd9346d8d55384cd35fd2db3400001446632834cb9f9),
  (0x17929145622930a85913b2e1a29171e4ca7e9,0x1a018b219c3235b66a21f5c2e53d2e4d6db2324a96cc3c0134444aeeb69398d08b6db362ac65409adee8831d1b015a44d7ab602269b6090c61e436d4f316db3132e57939fc261228e9228001730400390a52d434026a44f4680000f4e014b12007198024a00008a824b024011a8153a44f4d00001e9402962400e3100400004f152c06004f1000044c125812008cc09bdf73896ac12e4106516869a9ec29d00001e7c0212c090045a05bd1d0926b09c00079d00ea2bd731100cb09c00079b0080000511d1efdebe4f29),
  (0x69398e55465670ad5e3e6243353f3c238,0x35b124b29003ec8058bb0b80a25b340f7252efd99840007d500904b29003ea804e7bb44a921a74258900397c01914696a1a11020045c11552d46872c408011504b8f32849ad8a92a72808013a12770d97c765b253c0000a4ca7800014c530080136125aed2c125e9d04e5010026425e136dc714b183ee3283be9839d6d939404009a24e13674054b6c31931941d8c55ce8d8082cfd79934d80b93336f28296c3148999b79414e804b6dd0),
  (0x69357130552f38294d5dd6645e6561548,0xd892594801fe402c548ceaf14ceaa04a23609eea9319d0000524000002988a5827bba0a8b1271325b04c02004c84b254abfd9d1b00f892125b63475f5465bb366b9943629d1f0300013e1e50098a68460003f3805525251d8beb092594801f940319254b630f005318c92a5b1878029246d9d8f89d092594801f8c02c546aa819292594801f8402d948d5503274c492ca400fbe010a8d547125892594801f74026523551c49d6230001f6c02c545b7b4),
  (0x2f9706a886db221e9a60a3904492618926469,0x1ac099303401121176196c44b0d264c0d004712c94cf4e676685da4dc4ed3b2748c9f0fc00057e046381c64e32a1cf3a0000788802962400e9d007e158801749c00296048023380951014344b09003c3c01000023d020017494002000044e804c1e7e12340000f0d0052c4801d3200942800023b02c400ba460014b0240118c04dd69382ed2687c0600028c2ca28a0000899008b68fbe3a8e5f00c0005675f418000a108a0020050c1555da8301c0ac811dd478e0005310000005314fbb651a0e19cc7624965200782803a2aa8c20ce7bf9031d811a75a3a1106eca8e8d40f720dcd75234116800005110381c003eae44e63b6000004d41600000a62f164d1532b64c2547401b1b0382d1e1c62),
  (0xbb516f2c817168523246aaa044d61a48b0449,0x340001e7200a589003b14014b0240114814a96c0f0045204000113058801753c002960480223c02960480231c02f98d12c2400f3700400076180200008882000089c0a960c0089c08005d4d000800022340200008c5008e680001e6a00a589003b04014b0240112814a96c0f0044a0400011e162005d4b000a58120088b00a5812008c3009da2be018000acea5812008c100a9600c00aa2a8000230402140076503dd398489f8060002b89a2b054e5d6250a090af0b3a07b82425b0cc20003ca4012096520079480272c121f6a6740000eb3005c552c18011704002e9e8007d0514b50d0962400eb10052c090045414a96c0f00454162005d3b000a5812008f602696a340962080089822aa5a9a1192598480278c64952d98780278a64c0d00444127a27aeb4000004d152c06004d18820023c22db4d949da64c0d004684b26a10219d08820022c25a8db4),
  (0x43402e3d421f2e323e3d4f42694891f78,0xa62d989d1c4829373a004434229517a232934174a3b4eb001bbc842e25cb60312dafa3f589b9d02c6341a008b013048680650c3f3d91a1b0b1fee1353d2686c1a00aebc93cb66de8a54e860ffcf888ec41d358166d16e23a962400ecd004cd0157b012480d3f01426d7a75eda40d0000f3d0044b09003cf4015d826f98f61106896120079d8020003b1c01515614002ea880048816481545f2a68c3f86310),
  (0x266d0a5656ed466705faa7d4df5d7,0x340606a8a060d01fc0a86b01daaba340941c3c3924d6c4c02004f11d2af0cb465b3530080134497ee0fae14ed82adc6a5614bea23ad807f52f7d934db0085d40b474a5b603a05d40b474a745143c96a0d000040c11843343591040080823b80b15246b36c2e41107dec9ad92800010a1039cc965552),
  (0xb09d658ed8aa38c72e1c266f1f417,0xd18d214e9cac1cc80a4ea0d015c3dba1a1450e1edd1a000012304a50f1861a249a0000121075000004d840a80b22996db7a000014442ccce18fc153b0000029219c696bed4f3ad805d3da3d1a5b6ca004009c8e9424506f45e74000025880fd14e0b26b6db0b2e9ec92b52db6d8a05d3d9256a75b02a5d86c246b6c0b6f73525326b6c61707df4d2a5b6cc26ab48f94869),
  (0xa2e5a5d5ef5e2a6ede22864d9db77,0x1a0000132102670c6cbe9d80271a58c6fbce80174f22a3a960a004009c8e94244f5602e7400fc8995b26b0c2cba78f7814b0d8a05d3c7bc0a7400b263448d018936c1784c9a032e08b2c954b6630b5815e97e67e741cd906243460589b20c48d00236d546b99343181c11370da96604e80d2d2cb9),
  (0x7aa54afa2f589d54a1d455732f7b7,0x6d9ac2cbebcdd664cd15e22b53ac065a5534d618b10f2a25a540001110452544c599db198376add53b4ec00c95101067404e4a1a186cabc346b6c155e1a6b6cc6ab044f825b6cdb6cc92ab5d519d03c55696a1a051400008e82ed1fd1a000012304a50f1065a6eb26800004841d40000136102ea80eb952),
  (0x910bba0433254ee3eef37b2d1ab07,0x1adb61d3302c1ff7045a06085f2e74fe798edb52c6003e460cd97a520050ea851dec145c0d0320a3069429e14000041701186b45000111810259151ad14000442041c5b22a69a80007e203ca00008a408a29deb635400400a50a8200014455a9d7e64eca2973001f6809a167c76b3adb0a8e194f04b6c1400400a4936345548b3ad80308d86365b00268af2d6e9d6c008652012),
  (0xdbf5d6c60c1ac646b172f76f29bf7,0xd540000970b68040042411c4f5d52611c0002542da210010704762da127756cc6b8672592d94e11f0000a22d994925348dd9d92ed3937aa9d6c786417632d8897693df794eb7008008308e31ad1acc5486535b32762986b5b325b4e809d9924d4221b3a788007f093a283580007d0b0dd1435c60003d84c648bf8a246b6c29c4733c2ca4),
  (0x3f478b465a4347478142282c5cb452728,0x1ac1267506ecbcb9355605584ebfd23a115200002932a60000525826a91dfe44e9a11d604fc81282ef2a98b6db06a8dd9bc7ababd2a512e7c1666ce07bbae3bb0aa58c007ec093035614f1000fc81153068000412054b0c0082409e2001f7024c3432800178f400238d0025e05b4d00588ef612d6d00800804091725487619a400009b83380001370400004dc16d008008782237fadd315b4020021a091696a3611c0002420b68840042c12112d4),
  (0x706ea7912e34403b242b323a3a39202d8,0x3400011105f0c000474102dd8dba3400011e1000046c12502c3b5124d00004685f0c00046418c9f0f00013c40aece23f65b6e327c3c0004d1000013443546c99298c693760e74ccfe75b027f4657d935b605adb37c5e34b00630267f961dceb051c2e86b051716048d3610f0eea0934d993986acedb2d3663bb4ac6aba7663c8828450773a1364fa1a05d160a448),
  (0x5cb35a72512e4c553529492f36352e348,0x3414aa8830023e0a8aa916a340000049854b030024c2a8830023a08000123067151a680480800910ab390d9d42530200258ca7800014995929bb80ce8090100124661b28a0c932ed2c04829d02a20c008982953b68d0052c18011104e3867126800dd5e8292ca8d57a0a4b3a054418011619346e8d00898d9ca49a008dc78b11196804bfdf9d00a667343248339d317c502e3050),
  (0x7e5b212d393f1d333d444840403d459b8,0x1a6420003d380501000f4e0113d21e896270001e94020c919ca24d9d6c0105469b008f332d359b60490d45e25b6db027494d84a6740060a1ad809bdec79235b60264106cd2c9adb02527398df24a5b345478c668635a673b005990b994eb823b005990b991c7223ad81eef669bdff2d80e75a7060fbc908e852c18011081085634853a72b071d8020b6dd0),
  (0x7d6e413a2e1f3d75cea55d4d455956608,0x29600c00aceaa20c008b0a5dacf9ecd3b346f1000f8a0120b199649c89ce07197d38eeb578c7401179a02b69d2a5734056d3a74030a186848a000044204e3594450000f72010000127043cd1a9a00002642000027c2f8180009f080007b7008000092820c0fad6264000274338000f6a01d2a9a00009e34b4992e270c9d30000159279ff51e1b33200013210aff985419d00003d78040e84da684e0003d6804255e91144b09c0007ab00852bd22289d00007a900800012c41d05b4),
  (0xccf79c23b1892c603c3a22c5e791987860389,0x6c1ee94e2c690a74ff95851183dd39458d214e9ff2b0a22a5818012105f018000a22aba728b1aa590a74ffd61210409562268ea0f74a716354b214e9ffeb0a4c1ee9ca2c6a96429d3ffd6149000025c2f8296318014952c0300292e9ca2c690a74fe5612e1052c0300298a8d13d249d6cdf39458d52c853a7feb09509d39458d790a74ff5612a1142ebb896db30ab14c10259d00544296ec95002002923afaea5459d00180e6b132d981f277ff0fc29d230001e7402a88300236099749a8d36000044d0111634853a79583ea804c9a9a36c099fc0ea488362c690a74f2b07d1008b9104938d804a9524b6740045a8d0025c79d424d0025b8f1c99b2),
  (0x61514c5e5e5d3787797fd29c452452598,0x6636e90a17f0963c7352c7ac7581746c554e540a8b711ac02362aa72a0545b89ad82562cbb11553339287b16b60718afbeabf8d401487a3b0480a028c4c148eb2130f1d8205f6050ab81a0001efc020001fe402a58c007f9008b8340003de8054b060047607616f05261a460003dd807c554418011c81242ab6348c0007b900800012d054b030025a0aa20c008dc08000091c0ecd1f018000a22a800011a404000bdf200165378afa0c00052409e6d8ee801c51cd6c04003f580453aee0d13b6404003f4804714c2ff19),
  (0x313d35302e2c403b3239243b666283528,0x680d4e0051a4b6cc346a3ee5a933980b71f72d3d9d0016c84edb2869634b67ca7580a0d66c935b35412612a79ccb660e95c7d9d4b4e806fba0f71a5b0212b8fb21669d60218ed0d74ac11222c4891adf1a00024c2c0fa23397ce526aac0000910b00d708130d0e580000525f1a000258b01a1cc54c8c9047598d8dbde54a195d2e62),
  (0x54323d40b668545043514f181226282a8,0x3400003cd0138fa7904c8341c393eb8a90d02138852ff95e46b2811c4297fcaf26cc80004c8672a00013212a00001e28085680bdc7b744586000005246162eb31a1deea63adb30227a370e73fba4c5b304dc9c9bb56e690ce3a6004ece3a410d1135b605b562677ea600cc5b63146562677ea600cc7409f0340e0d162860d4340125603a3414a1ac074),
  (0x5ae1b9e776296278da03d60da3447,0xd360558a5126b1837b6e02b196360efe73c5a29d605dd4340045608bf8d2468128000012e10d74daab268000004f105a6c9e05a59aa400040c1096978fac00fce0b31ec31ad2088e8c06ab09f5149a3037c27281164e5b051b09ca045939d0068b29a8c8d600e9a7b1b6935b6011d2b5d4812f2db0351a95aea40979),
  (0x9ae99efe5be2e863bd4a45921bb27,0x1a000020080807653712db0d3a41230b067601430009654e800003d101000078700928d2074d1b000047c1000025c2181d94aa4b600008e83a00004a8408779aa8cec0869b9c5a87170474031a429d39583856004745dd34004af891825ac690a74e560e1380104aa1b74645fbf363e53a00606651a04a019abe9a0000013c40ec92b25b680ec122f6d676169c0a692e9),
  (0x1b2627386b2e343d2e405c3f95cd753e8,0xd0b06a1a066b3034685c731824d6a12f7e9a0732d46937c3e00028882dfdf526553b390fba223ceb0db974862696011d9800e1a81e749c14d16740d1e0a1d388d43b20d985000040d0111c46a1d90d0214193a5676291a1ca0000f7c040001e5402e2b85e1496aa8e4d0d400004e840001ee8080003c980400004d41101336707181140501d000004d840c47325035ec0c4412b3df535e4951),
  (0x5eeef5a68e9e3266b9db648c5a657,0x35b18a17019a6ead94a37866712d6d9480000a2227c3c0fcd676d800004e858b03f602269d6d8d6fee1832db1a2bfa14ceca76c0397a3e83f6e74305501beab2d80d0c69e38d3ad8161e02126b6c09b6e85b332db00bf9e7c22a7431dab1a3580ab79e9649ac3171d8eaa65b6cc0001ebc02d86ed6bedea9),
  (0x72e8ea9d377e347085ab96685d5f7,0x69b02ee3a55e0cb36c06ff7a6eb29d01b3a86d280facea340000930be0c00049840bc4269adab24000244209d86cd812dca780001499a00012c412d25376719d6c0b86cd8bb2d81f6ed2c1f9e9d05b4ef468319471ce4c934d81d691d97865b04bacf4648a7403b9941a285066c8018486ac500004460434de2688f48),
  (0x86b9ac03967e4184e9c689abdcad7,0x36db304b759d3b6b4eb601784f049a6d8148942eb2d9b619666d06d569d01b228d372200046c128a0f6a7da69b910002320800004cc1397446c5094c410dd54951f006766f412eed69dd56974b31f2900bd8475b00bb5a774fa674c00005674db058ccd22c2ee7630458cce7fd0053263a00e3a4d2ecb603ecd200cc7d3a6c5b6b9124),
  (0x452e5e92253836a6fd535a5a29292f378,0xdb66d90b7f81d69b4eb7ab0499b29adc658000268b046438140952727c7e000283200b60000272c0e4a721e33ad83ad234d6c0b787efa7b2db03bb4d4c1fa7632c00013e1e55149690a766560e658010782c734d8cb00004e8400004e8400004cc17c0c0004cc125a429d9958399200400b1cd46460000ace8544f227c9c8cb00004c843dbcf11df677a5400004f1124f215cc99529134a8b4a9471e698a75b003d1821268db0543d18212),
  (0x39bc4f8e446d881c254e23524e30253c8,0x36c61362ea06333a3e06000266098a08500007a5802c690a74e560e7b80139a2a7ccc0004c41194fda92f80c000524f9980009f08000014216d15d0f9980009d08d76ad9800004ca040003d380742ad1eedb67c0c0004c857381880099086e4d4e4e806af5680fd565f76d800002720d5cd6c89d09413929a13200013c426c165a094c80004d16965575e233811a5562e133ad828f1f4d6d98c97fbd48b2),
  (0x37362d55301c2e63da893427383c2b398,0x366cc066e3d264edb0d66b8f1b93b032b4592d9d6c000027a08222e3c624ec009505628ce806ae56008fb8ef493b196000099092f29450794c53632c00013c400004f1000013a17c0c0004e8400002660817c9fa92db719e00009a29900009b09aa57adb410cec0b2c38c6bb4eb601a4534d36c076051e3b2db0176da411f4a9d6da8304669adb605604d9fb2),
  (0x7328464c6c5b60cd20775174742f1b528,0x19b662c3bcd292641ab395daf9f187437815cf035b81400003f6805e0d0f81400020d4021330d0000113a010000833008081498d0000113601142e42a50579a2b3200044c804ca117c57fd497c060002933200044b80400001421000005384000029a0d1fd0d4f76ad9800009c40980003dec01d79ab47bb36000026f0205c9a789d6db000025980800007bb802336aadb600004b10100000f750074cdaadd80759fea613a03d7aa3230000567454955597d),
  (0x4312655aee1eb944cdbdd38b5ab87,0x342452061bca000008b8209251ad9800009508b5a12e9ad9b5000024c22848b112a22d00002220823438bdb3b6c05939bf3c53ad8cc4f7ddd51b2d8cc77f7a56bf4e9829dbd1ad808acb4fc935b062c312dc996d8d202004644ab6dbef7da740105435998a699ad1ad9826c387e24d6ccc386ab58b2),
  (0x4198587b3a4d303746492e3b3e4e45128,0x1b4a0a2902f3ff048d000024c308e000126100000246085c2e87164d150000121042fcd265fd2a02000524a010012e11d9c7c5129df3a002c232d074f96d810aefdc1686c474c740192449e3234d81c46cc2e526b6c071aad9c3ec4e59b010e9ab964da6c11d008721ae3235810dc3ba93e526b603dd320de38e5b335947663d5cc31408ec094b26c18825a4474060),
  (0x5960974f3734207a78732c39382d3e3d8,0xd6d210002542639bd20e096ce6a5898012613291e90704e94b030024423000086c094b030025a0c4c128d06a58600432041a5c69adb0115e12f44b6c194af097a275b04caa3750a552c30021102000024608da2b4d69c00009a24c04004d8484785a612da700002724c04004c84a4785a613ad877abd649ad8c4f8ecaa532d8d946c7655299d6c05daf7126b6cd89aae866965b66d944aba19a59),
  (0x519d0f43f250fc7244228fc4a6244bd5bd109,0x1aaa9600c00aa2001621e000941484d8683e49b5476001621a00081905d6401801f41c701800588580020641759006007c571d02d5818a345e889a0119da5dfacc4d431531da5dfacc4d431d017c1725319e46808d48449239da22680b01f99d73ff918a7e179a997ec4418e8582851834000081202a5860040901030d8470000950d294514b0c0080e0248558c6c22a5e180126152c0c0093094b030024608000101404a581801238151a353611c000244200004884000048411552c30020180800009140881f5a8454bc300258a9606004b129606004b8400000a4800040101296060048604512dc89),
  (0x38293b515a5b28314c589b2a6b563d2a8,0xdb6c1ac4888309d005aa9bf46b631920b731a64d6d9b66dbf6504b1e4396ccd9b6e9922f162d37be63a5850a78c0079900dd7768340756bbb437c501b9aeed1a00004b4138a0cd7769b29e000051156940a6bbb52a60000526900004a4150100028c208f6039a27405614e912a62d52c0180154551324816df334b0060056747746bcbc34ed9b55ba35e5dfa740430b4112),
  (0x8e5231e3745639331a29612d684e4a2b8,0x292a580600524002c53c00100000531a17c5d00002c5340012a4f056b315de604ca33a07b1aa590a74feb07bd00bd8d214e9e560f7a01000b14900040ef8ebd8d550853a7f583dd804ab3db742740d80058a2800219b08f4d06c45c3f80a996cd4ac3f80a99d1611434228558451a000025c2a5818012e116114d0a928548455240000298a96018014c452422e8aa9601801444888b75a8010014915aad0924eb6c184459a),
  (0x3b8a8542a1a09cc440919dd38721188060719,0x366d28008014c69000102c055a4506ecd6a77ac138182f72b4ce9b30020435b6305ca094413a06a0b17d35b304e00021f02ab494de432db6c18afd5032129d0634853a72b07012002f6354b214e9fd60fa6017b1a429d3cac1f4c0200162be000813a9aa80f63553214e9fd60fa2014693aa93193000052407b1aa990a74feb07cf00a949d740f63553214e9fd60f9a0158b1ba25b940a93a0757c51bca0b8fc9049a02a00162a200089547890b75ad2),
  (0x7e432b5a70aa4e4e525c77362c3c56668,0x6805400004f4152c6003c0c01999a4bb800009d8234a55927600278ba64e8e2a96030026e09614a5a9a052c030028c2ca00002690212d519180002b3a54d4aa00600508690001084055a455eecaa006005316b41e913b2a801801445ab1d8e4ecc2a801801496a506f93a0352963001fc403322c1f5a00000028894b1800fde0134633b276db00ff8b5e59d0000880a92db01d66d14c0469d0e5000b1730004a2940534000040d0109400004cc1080a),
  (0x31333e2968532b2631395d35536fe8888,0x1adb18724e8b4d6d8c2f280625b6d98467d45738ce8094534b53400000278a9603002788e163eb5b4c04004d1296b11c64ecb0f472699d030946ad35b604f28ce25b18c390f0af359d14f1800f0f007705baf4d069b050256bd343400008b2020182d6bd3468528c280058ca8002b85516bd34d00000136100001308152c06004c204002c64c001000009d409758641285a0252c0180159d0000139810f57db6d9),
  (0x3619144d508f702649583e31594852488,0x6ad431f2b78047401361a01b1a51421400007b1c009cd5404a000026608a968aa4800000298a96018014c400004c4128968ba0aa960180144400004f8490cc35b0eb12984e86a000026e08dfaa6b6db3080013210ad4e60c276db183d04df4899d36013aa8fc96d93080013962abfdb84d6742960300278ea3645340d53018013445682e3adaa60300272534171d),
  (0x12884469f28430ae521890c4028229645c239,0xd018b611468075845344a058456a9600c00ac80058f480020001ee7002ab8d3cddc00163ce000b4d974b49831aa590a74feb07ac8030634853a79583d6401000b1e500040003dc60045974509d01b000b1e3000432b0af5b000b1e10005a67d35c4e969558a24ca75080008060219f14680ecf8a69280e77c5520000298e80d525375b000b1d5000431b5d4993b61919170ace8068bc5a),
  (0x51e95b5c2451572b5f2b2138456c49448,0x1a9080012504a8caad30a8467a00048c14a708f8000526538454bf0c00a4929c23e0001421a3cc2e984a708f80005315f699dada253847c000288bdc5d589b2a76e399d000004985ab6262fd2d488400001445bd255d7b89d8e1b5441b3a06d80007bf40098134b0e4b637a1d734ce835ab5a34d86e832d4619340daa4e0b45cb5ce50a600012c5b637c918a36072823a06d86e22e9705a822db27a0e96cbcb0911),
  (0x3b4d3ecd88c66fccbdebcdb2857e557a8,0x1a14d8132f8678e76d80585680591336223a0d5005dce1b24068000e34c0054b1800f9d0067405938050014c4a00097386c9034340a29e3001f36008180a9d588d8f94834000101601190553c6003e64010000800803a1cc3b7bdd110d11550a0382bb54a302957bd5511a00004b8508e000129810847000090a02e7741d9c0c37fd2b89a00004a8550000128810000024180b576e916af612fb322930ca708f800052508e000127810847000090202cf9970a5a3737a6b963a0000488508e000126810847000097c0b50913b788547270b62d52c0180159000b2190004ab05eff97d557a1b2579b47000b2170005a2d6ac074ea0e4a70f8de308e0001238101c2273d31483ce7c9d8ec8a06a3000c77e0d7ae23611c00024e081b48758cc6423d3644),
  (0x52ba5cc4b329bd70eadbc7489aba7,0x680223ce123401b4c04464d6db6d9a25f8c2492a5b6db6681baadc245ef3a18a13228d244000484104dda274d2440004b846ab11c5f252a168a5254812d9db60aed6ba2529d02a2963b294eca92a580600524a263b294eceb60cbcde13fe296cc52b9bc27fc53a026f474683622afcfa49341b1077e5a6fb2),
  (0xa655407a5c346a5c2b6169384c4e5a408,0xe7980012973d4b3300252e79800124811c758b6f274e539e600048e04536651a000012a105b9969a000012616ae79800121811403af896c99000122168558a4afb2cec095c2b2b9f4eb24f52ccc009226152dcc17b65b2640004a4c2edd8d1725d3a045137a7a341cf92ccc009708a97e7d649a094e7c9666004a8498ed9a532d8d06ed6c806a9db66d344e333c422f39db66341b3206337c7c475b600004913039c2131ed2db02dce8dcffae79),
  (0x2b9d4dc502815c9c5d2e1fcf43087486448e9,0xd014a3cd415c18a7998289a350000013610c187c7126399ace2d0000099081898b06da3f2445a46518750479d557d15e6c7401018dab11069a92c8b18028d807bc12b205c6d8e800510c9c9801576389ac602640636ac435d426d22db05a93e5496d3cca9452b1d000072602634853a72b0724e00252c1a0000e4404634853a72b0724a0025868aa9661452c7ba30634853a4fcac298800004a4e79800126173d4b330024c2e79800128810dd3a9a1ee8c18d214e9fcac2442f7460c6a96429d3ff584884f7460c690a74fe5612781463ba8d0f7422c690a74fe5612c5ee8458d52c853a7feb09627ba11634853a7f2b09340a177ebd340000049152c0c009220000496047a8aa7a),
  (0xadf3a3046c97a257f712e70e0d9d7,0xd6dd160004741128944b535b74980011b0519600009e223627aeb5b745800119040000268896d36527026494dd80675b2546da6b60e90cb6225b614b0cb6227400ec228d00b8fca049a73c3000298ea0003b3010586ce41b2d0ea06000511096a1faa11fa766ceae685f9d6c0384e1a39d2d80cc34c1802b9d0b0ca1ac0c328),
  (0x603f29373c3a124d676ac4636e6524348,0x69b465800026888ca3608d1961b6096eb2bbc129d023f932126b60c984884bb2d6c196ed19f59e9d9899ccf7765fe74160d73d800117817850cb86b9ec0008b40800022d02f14b8d0000096824a000389804e51cb3400002560800009e2e78c0009e2000388804000013a115bab9e0c000ace800009b0828026f3d800112810000139072a741493a00001250400070b009a89d54d0038305ac011f1472c7d9),
  (0x39f235583839272f4db288446b51493e8,0x1861a3cfb0827d99d2100116195210011618d21001161a020022c20ba420022c289aded342a7550031dac2d65480000a4b602761c77e6b3ad80746d64eba5b01dafd9038ff9d0121631a1a04a70cc1b23756ca2864839f847349a0000268b46580002743196000099821d75b7a70db794e5b000009b0800009882273136869cc3ceb62513b2bf61d9f26b68cb00004f112bbc045c5f622db7a11232a097f2f3498ed8986f33c52788214746c070a0fefbae4),
  (0x473942406953947f5877472f3d26314f8,0x1810af9987873fadcc74d8073400a7349a6c0bb2457468df96c3289922ba346fce8e7980012304c50001d74020e3594748c000908210b4aa680000990c22c00026423a460004b842c60bd6c2230000ac85668000278852db51ec9c3a200009a210d254bc4599c00009cce11e0001390164a95ba33a3a460004b1178c2d346c0447a6096d9b28ebec222e675b02533a8d6cd836ee67a698000023c3a888e8492),
  (0x120e06823271204e313c8b60c47349187e319,0x6980ed53a6b36644be2d9096c06d8a3a8fece800d9c74d300002488201f16584b600004a4140f8b2c275b0145dd46b614507551d34d400001330400011e81e50f8a0c25a3afaa368999d210011c8195210011c818d210011c81a0200239020ba42002390289aded342a75b65599ceaf4e16596da53c0000a4b3393bafaa529a75b6ccc3f12b85dd52db6dacba04025973a0015e9c0bb2),
  (0x40be3c52583e2935291b7eb5844e352e8,0xcc644e332bf8c579e7830002b3a000388c01124694eccac1c46008bb59dcb1a700338ccacd720e74748c00095086c0b6d24d36000009308c58ee56632c020f617722a9ce740d59a3449a008d8e463cb2a663918f2ce962858d422c00027434a18a00004aa0479a753508b00009b0800009b0ea00000988200004a604306d35b29388000a2309b00009908da5a74361309b00009e25825ecdece98c215f16aa4b6032a876c59),
  (0x191048421140d45e291f9994a866f44539089,0x35b0586c32132d831aad7718badbce82a018010a18f8a1a0223e28d0085e2674d03625c479bc9680914d9e29995cb027f74e80e815495eed120d0ec14000103601524a53a0a43473cc0009783e2aa0a000042f8044e498078f4111a08ae9180012d0438aed29101112da06268000027c2e78c0009f0ba460004ac10000026a0ea13a3798c954545088c0002b3aa8000e2b0044a000048f01248d29d995838ac017179a54fd515403971d73c18001590001c52008188d97b2263100ed918446000159d0001c4e0095000024580924694eccac1c4e00988d97b20f7e797291),
  (0x937826232b2e29422f23452225585a318,0x1a0000278812040045418cb00004f85f62a9ea68e811040044c1000013a196d3c327524364dc9d009c6369a0121b3e44b449253777999769ab33b4e81104004719bffe9a01321b2564a961b2564e82a018010d0520d43403e41a8d6027141a6b5029618010704c36730969a810001444255fff3ed338170305625a9),
  (0xac4e3e2537353c2d363729343a61bf708,0x27000027880000292e7860005249804009f094b03ab742601002742582d7912d9b3640caaed4e674d89a64e9a6db1322353e4b6de9255d67db3b6c0e5ff0fd5c53a36023a8b34d1b06ae10ed24b6f45b8d0cf04cbb273e6aea746c05f19214cb6c08e686ef00a9d0b15500c0085c0ac2aa33a86800002320a960c008c82a8060042a040001148191d89a48d2502208008b8222be447368efa4),
  (0x6e4c887ec650ad6f5c54662a32472e778,0xd39ec0008ec0ec28000ea50042c343a2c0008e40c8a2ae343a2c0008dc08000127054b030024e09734152552c030028432020024a093b78a94f000029329e000053194d4bc0c00a6330200246092d5353741552c0300288962a7ea53c0000a4ca6a5e06005269194f82002921db69df93ba84a0000950c80800950962a76a8886cc08009308ab6d3be266a5c18012212c94e6c967436c54030020e80b548959212d2c690b3d67602ca69930e9d0e8b0002210259351aca0314326a6ce00004c84a930080131047581d5a),
  (0xa79d423a37382432353a61131f5434398,0xd119600009e2dc810011705280004686370c809865a000004d16e208008a828c00022c32ed27b5a29d845b305fdcdd6c4741b155ceb51a64d1b2735f5dd5a5b64e5acf2c92d3a014427a1a0c54836072468364822bb859340d8b84c1cb4d2daa018010f404ad771dc57bce80b0d3029451a60ca58600437013bb069a0d8a4f4bc4259986a31f452259),
  (0x492c6e74583a643e442d3d4341358b828,0x6c181197fc48c4844c741141583da34c000117040000970852b63b824d30000454100002542d4576055332910001261d152b88615f69d8076b5864757e75b348800096235cd519e7cb4bd60063100200379db312cb5c67f6c411d061885662469b035270f377d935b6c097b58a5dc696db0ca36d629771a74c53450a49aa1a0000888200002360a960c008d8215597a3412b71040046414600011e194b626524),
  (0xcf75b14c296d86601e282c40704d51518,0x3400004841000025208000090c0a9606004860400011840454aa68a800023902000049c12514a0d96a9200008dc08000125040000298a96018014c4a28365ba00002350204f8a1c249d1474cdd9d6c00008c40800012e113e282497acd2200025429010012704d5228e99233b30e4040049412572b621fd3a00a11468012eabda6802c46cd0944a04c5292a3e40ce86552c0c0093080002248089d5468390100122115754fd341b9010012c4b11b25254b00600567452547c459),
  (0x8366417bae4d4c2e3a3fe899676a1d598,0x6800000990a960300264236ef32e027f2d5400011b0453b3217f9a0fc47638cc245fb5e7263b6cc000707c0086a519848bf6bb4cc74cc0007074008491a53b32b0707400ad75c5e3281e4d6318c722102d280e116363286910816940708e834f3900591a021a1d97b56d26ea036ef2e4134f2e08801d52c0180159000046d01248d29d995838220060acc85f52a5911e07801124694eccac1c0f002a33090d017d698e81b00004511eed618575d5a22db9ec0008c8e8f1314e506dd0c75f0a1e1a316c51428000231808a58),
  (0x3b33b895584e27245b732e2e312947298,0x96826852ab42493b6c1432d4f867439e180014a1a50001c41002248d29d9958388200526ab9e600049c1d54000028c2000046e04529f35bae7860005084c53a64ea13a2a00008cc08a984e44e5025f6419501e9f919d1ea39ec0008b408a6534b58000051135cf60004560475abd02760511889999d180cc666a4b4162243e28322b008b1d29d3a2c0008840869751a0ca15a5d4),
  (0x2c168b854562b8bab273cfd6a4471224ec239,0x1dd12d801da447623348087400730a9e981b7fb06bac4d00fc9ea5c7470d397bade29c7bffdf4a605452936d1d124694eccac1c5d002a5860040a401290141601460d73d800114c053056e050002d21400100008024008c3510ae8b0002288080c15db1a000024f02e7980012781745800113c040000120407668ab9e18001421250001c55002a2800022c402491a53b32b0715400a96a4b9e180014c400002988000e2980100000a182a58060050c100004578049234a766560e29801a17a39e1800144550001c5100209234a766560e28801508aea0600052413cfd1dd350001c4d0034aa5806005284000115201248d29d9958389a00533aa4302d52c018015973d800110c04839f69bb02801001421a080005249e9825a4e802445ba),
  (0x371c2c353f333635212b458b774c2f308,0x6db0ab887dc3e9d003228d36071d26b4d37a80c13a8896db61a3714a5ef59d8172294aebb3ac033baf188d963051aebc62367401e96a1a01c76189234129ca49bfaac4ec9a232c00013c48cb00004e848ce119c15f4b4000009a2000009b08f19400d9afcecc13232a097f442918e801cc3c0324d0098efdb132),
  (0x59404666506092372a292b33292c322f8,0x1b6c6636e19b2b655e13a71d0000728c0082560d00007284009a142c35cf300025a0e8a00004560418d0e78c00099826282894d074c60004c4135659581f3ad074c60004f8400000a2200001421b7238127010d7fc4efe94e80af5341244b2a796759d00af4fd125a042ca9e22d66e09f44a953ad81039abe9adb00c1357c9680114a59e99),
  (0x2f178682f0e8e0f6eb97a6d56bb32a34744f9,0x1b0000010a404f176ad7c194e8da5890039860040c1ab569a360d8ecb3e25b6148ecb3e27404cca1a08a12a24f5491a000012e125809004b845119ce17e935b54952c048025424b120072dc00800020a0800020d8098327091357796d2c01200a4a58024014c40000930800072d40092c120081824b048020c809260dc262b60e11d6960090051160001cb3002048d1317c48f9045b25809004b1000021c2000082a020de70de7978e4c75b000024884b04802142258240104c051344c5f11b5c116c1800020c20de70de7956c4c7592c4801cab002c000040f01404f4aa9191ac0bac7f7367726b6d812a8976d572ec22),
  (0x6a373721227a863470331b276a5752a48,0x6c25890039ca005828183ac3533ad98060acabccb66012cc224874e80258b534058be3ad5400011f0496004802a88f56d461279e0c000ac8e7a580d200ac8e72543efd9d8d052543e819d9a962400e6a8010202ed57dba2922c65f5db3c73a0b20a342949b20a68000009b0a58048026c2b17db5cf060005674a8996d4662752c0090056492544a019e7830002b3a000398e00496090040a04325449f99),
  (0x56607d8b99a368b38fcecf36803b76558,0x1ae7b00022480920a0c12868745800111c049851da9b746874580011140400002510230b6a6dd39e0c000aa2375114000110c0425432e6496855cf0c000a708e7a581a4014e10de12571aca92000014a1000047e0496009005284828a62968ce855944b0048028c22c24a5d1973c3000292e786000508473d2c0d200a108aa84685329d0e78600053139e960690053116fb29098a5b639e960690051125890039e6004000040b807582d755273d9cf3d2c0d200a4a58024014931a429d39583bc500105aeaa2b8d39d0d4161252c8cb40000288b9ec0008c4084aaa11a13ca6920ac2741c9a7ceb6d52c4801ce90020406fb20520a5a0000051114c3118c2df9),
  (0x69555a5fe4e78d504f393f3f49463a4b8,0x1a00000a2205a35a7c24923c871db603134046820f589dc8e9b6c248461549149f471c5b6cc08db6eca16a07bd32247580001d1d00231a429d39583bf10012582401082018aae4d9df6b41135b00003a36004634853a72b077de0024b048020fc0298f9c16710d231698d214e9cac1df6800812b15aa46621b14761a968d69f0921f785c760b134046820f589648e80eb336a786d2343322d336a786d269502e0c1e8864f2a48cc7598d18e84e08e800e4d4c1f3bc4c45489a983e778988e8960900425019414e0),
  (0xa4ee8347cde835df634f5e8e57377,0x363a02000524275116d49d6db0092d445a25b6600000a48208554e33a6c0a2d442b25b6c68988748e54ce6d82a4fc4f1a9d0960120098821145b14d0544a26c00ed524000014c52c01200a6252c00edd0552c01200a22580bcd12d2c01200a4b6d8c36095553ecceb60000013c4000013305c1f29924b668000013440000131043d6dadc6766184b0e3ebe53ad8024ad91a6b60d417b5c192),
  (0x4848576f4b532018209b6d4f26344b2e8,0x1b9fcdee830ac3f31c740d12125d4ee94028b6c3133fa0839bf5c3ec38e80000b5890004353485bf2938c4d60068c19aba03d5945b0135459860ce6249d9c741305783401ec3400c17634000024080d8a4b009004ee0400020680ae146684b0048028c2ca000013906572b754b002401591da92e6e86aec5c938c60a2931313349e00012b8100f04177454251767ba),
  (0x6a63403f202e3321688e6c391c4a5b5d8,0x6cd831002d6bc0011264a82b2b3b42230000ace8030495055f67606889bb549d0ca7660c719760d5cbce82f129a6866311e6a258626bec22006740b826e9acd82a0016b3e0008c111623259b04b00480292c400b59d00044a7b0b86cceb360c400b59b000449c6e0a2196d860a2088724a7408eaa3439f8001030694dd54d1a839f3c80080823d0bc754441cf9e400438775c95e49),
  (0x403e2c819475534f392939341d318c508,0x6b6c0bb64c7049e96d8c52ac98e093d3a28b50a1331a000012304000094c08960240129814cd000009082960090051173f00020280aa774aa100012e1073e9900100c047e8ce6e800005ae18003a88733a94d8000159d00a008e139b0090f5e50499d0040b61496f40403eb311b676009a0bc157a74037751bca051615dd4d000013a184580004e84000002660d8bbba96004802b2d54db51349),
  (0x54cd4d07f81a3e84858ca70a29a77,0x6804ab17775a0554b6d44d27564a96b73329e0000524164a92d933acd80558622c464b36012c01200a4a53d85c3667406063704f2cb30320259dcbd7a9d6c0001074048eaa34529baa9a6f505685e3ad8000051134d72579276c030caaa9ff6741a0338a4b6c00004e40619555842ce9b016b9b4),
  (0x3d505050a56b4f24656f50754c301c218,0x35b02db247cecbc9ad9b1ce48633cb73c845b363958c2f7f9cb0c063a38ab0a000100e011331a0000125040000924080004028052c0480249024cd0000091829600900518594ee95b4200024208a90f467374f68cc3276da580900482040d61aca49138d214e9cac1c29c002044150d36755000009682024a1ccea9329e00005240000256080a28733ba0000129040505b7925b30609e0ddb3a037751a0095dd4),
  (0x2d4286323a333b26a2e93631253b3b278,0x1b0dbda25549d6db36a89628caceb6d9b844c000292844c000298c1d808149d6c368a9db24b6d9895174bbc99d6c1b44b77625b3662545c978f67404523ba8d12800012e14b120077d4008000b61f000481775340000278c22c000278800012a14b120077cc008000b61d00043016f125b681d7aeba08cec4963b4625a74c0349fe9a3360edbf1ceacb630ad7639f68b4eb602defe8),
  (0x9e9c14aab5e27562b14a3f0a6321a1acde5b9,0x341cf4b0d20092296024012452c4801c12800b1a429d3958387c80040016c9e000852652d775b845d44b0d2009481e62ca551f5c0c63a2c28000424805cf3000241809cf30002404029b8d000009240b9f800108e010000240808000097e0299a000012381000084500b9e60004be054539e60004bd014d2a500002b2d73cc0009740800012e8154252cd5db64b12007032002c000b6430004000217a00a46928eedb2589003817001d0005b20800200010bb0053347eb72ca940000ab0b639f3c80083d008bb5a26b2654a00005675584460001544000028c2962400e04c0075000010b700531477b76f924000508412b943e4edb680adffb13ad8094ad10293b00000a48000085780237348127473cc00092c08000125811aa7256f4750c0009240b643ce2ed),
  (0x87c5ceee7aaed65cc61da1070433a0f8e8689,0x34000024880001228173f00021b40200004a7014b0120091408000092500a4142b894a5cf30002430200010d60173cc00094a02e7a58690048604e798001246019a55f3089d0215182a58090048204840b20b7d1a39e60004bc139e60004a10173d2c348025e09cf3000247c032f0aa8934844c000288aae7a5869004b414b012009682962400e0f4005ca0016cce000800043840191586ec69986508a5862401494b00480292e7980012b0400009582000383b001258024014a162005b328002960900437c014b0048028e0a4e592059f69d1cf3000252080001290400070720024b0048028c2ab1002d98c0012580240145062e0a1484b9e961a40127052c048024e08000029200000a108304edb999d0c6e36ec649965a0000e0cc0052c01200a2215d94e8b4d3802c620b6731f3ad8351dd54106e54b6094dcfcc000a23b4d8c4140f9ae7016cb4bfa9afe11d1b062005b2980022564af92f3af2d92c0480258986474fc796ad11),
  (0x3712c9a6a2a14c68d14b93d344c1ca58ff299,0x6b6962400e1940040c8dd0dd1f91a6d88c79c18bc1e71135aa0380534bc493b0c580000524db0eed20945301e0a8eb1984e896a293a914151633351a896a293a914151d0049436d6e90d11825aa590a767f584186304b4853b3cac20c24f833d8439c44682304b552214ecfeb0810a36ab12857212cc4d0094a19329fc15b3145a08c12d548853b3fac208ab9f643a476c96fb89240e464b25f4826e48ef50282380ae783400021cc02e7e0004398040000208a00b8150d095215cfc00087100d60a52054c8151a000012c5cf30002470200010de0173cc00095202e7a58690048e05cf3000249c0285da9b4),
  (0x2e2e30292f5884ad54495b6f456638618,0xd0db1f2c0bd346c3888f092d88b1fb6a999d00e15a6a869b48a2aa6a8d36000024e088a5c7b7f24d000024a09cf0c000a63a994586ccd932d0ea06000511a400012305400400a1092d3c1720814d001002989b35f791271ceb6cca861e1369ed14b6cc0000149142e1369ed14eb6da58900386f0010384da355d2db361b661a5ee485ce9b4b120070d60020417b434c9a360dac9dccaa5b0e900004a422d08772a0fb9),
  (0x494d64b6744f744b5630554c7481332e8,0x6b60617f75a3302788b06c6c6a5ed4625bc063a06144b04802045002482a9e1a00001108152c1801108112c1200810c00800022380bc6b9e300027c3ca962400e274004066aa1d3180013a111d68aa4c64c0001490e98c0009b08a6b45d0e98c0009908d186b5aa9b000013c59eae51444ec439576f6ccedcf180013921cabb7a667632c0001361650264534a800004c84dc410011e11ee1706a928cb00004f1372040046847cb3f0393a06d8e0201a4b6c71f763499),
  (0x51301c6ce5ccde606e52803e464d67668,0x29600c00ace924a8b813398ddac03cf53a08eea1a025714002dba40011423052491a04b012009282952d80f0049410000258b1002db9c0010dc424afbda4d00000124400009182a5818012304002db9400105b927118472960240121052a5b01e00908200004a588016dc60009352e0b8db54e740d8005b7080020a30a39b2340db1002db7c001175907d09de4d0d5b62391066b631508a534b30480288b6f5491860fec90660c66159bf6baba3651d6c6c7c8d09c1b118b6c6bc2ae9415e3ba4a3a06c400b6d3000453a30a3432340c002db44001075e196d7be4),
  (0xc2a35ba449397c3464353520215e2b2e8,0x960480222808000051134000028c2c400b70f000474eba22654b600f0052400000a108005b868002082825a0ce81a8005b858002085df71296048023f02d00000a22c400b70900044f6008059db6db6cbb2cc19d394e82a128a158864b61408000a4ba0020053112c141285675b3160a42d8cb6db6c0000149618ae3a9c43a75b003023be665b0026894bb7a9d0076614d02c5fed6a9600c00aa2ab54cb6a3713b2495170b676d92545c259),
  (0x2951503a2e1e474da5bcc586d3b52b928,0x8d24100a99d7458001121068ee2b2469cf600047102c7715926800ef1791fa1a54ae2f23f434eec28261b140004720410b2ca35216280008dc082cb292c00900551000008aa03a6bca0016e3e0008a12cad012c01200a50a54b600f005285562005b8e80021b5833a8a20200000524000028c2a5806005184002dc6c0011e27f1ee82a12a9601801421000b71900040afcb52c01200a4896009005314a96c01e00a62c400b717000453e975274096009005114a96c01e00a22c400b71500044882f825b140be93a674258120088e03a94ac400b71100045357cfa),
  (0x9e6664663d583c3a3947b8589251744c8,0xd000008b0a960c008b08005ba78002189b2f332341b8820022424a758d52210e4d06e408008e246bac6a910872d06e208008a24b1801b72800476c64c474cd65f73a0002dd140010de88a1b21a0c5479bb373e91a0d90f3766e7d26b0623cdd9b9f4b666a714dd4eafd508eb9ec0008b82e2a5812008e202620aa8060042280743286d2ba2c0008a82076b56b468000126173cc000930ba2c00089820d6ad69aa922000244209e5ab5a94f00002924c8000962093daef289d2440004910661e1f12),
  (0x39efcdcf2453932d4e5c574c323a48538,0x6d99a94a9dbda67412831aa590a74ff5843b80650634853a7cac21dc020016eda00086a03a6809418d54c853a7fac21d40339418d214e9f9584620655a80eb404a0c6aa6429d3fd610e6019ca0c690a74fcac22f036e2f124c9575a66ce8528005bb2800228baa8d0000024c2a581801261000b763000439b369a0a85466cdaa4a960180149148cd9b75b0296060049116558e804b606a5818012928558e804e80005bac800216b0b46818ab56f4449a06cbd083190a96c18ab664e55092d88e8a5000b7510004516750),
  (0xc54e4e1e3f5cb02758523353304a532d8,0x4a708a59e24014994e114a96cf1e00a492d8571f18270d454740613dc4f17fca1b6a2cd81577924057912edc7590a170d185000046e04131a0a5000b785000522a8d2a9a00000136152c06004d84002de0c001000009b826955a2aa9366b76ce440004ac10bb3f2f02754b00600564494fcba09db189e951cc33a0000b77900054a751ad35835159a8d6b000000511d35c5e889a5860043e804a54ce1c33ac057a4bf12),
  (0x2b3d59302527648a423c7f5c42222f6c8,0x68015971112cdb0ab2a3e22cf4e8d800002125002165c124b060bd2741c6740c578c51aca0778c53400004c85cf1800132103c62a5421a0016f4200080004236005550d4a4db79f0005a36b4b227973001076b49927406c002de6c00100008454008ceeb1a68000396f0016c4c82322d947846c4d20a41b833a01a5534680e0b3f0e64d0554b00c00a224eefe977fc9f2),
  (0x1d0784c5e1d11c5064559dcaf191297924389,0xd86c2848ba19b655add7c9d6c134c7d35ce0000922db0bf90a470b2d9b06bfe2b99da7474580011e811a51468a50ad28a680000136152c06004d8469454e980000ace815000b7bf00040002139003aa8d4acdd8005bde8002000109b8011b66f913b00005bdd8002d36b92e26306354b214e9feb08218031831a429d3e561043004002dee4001000084cc008b5c8a93ad86d32b4d06a0000425e0059665a656b4000001444000084b400800005084cfc9349db183cf5842c59),
  (0x54b447036370b0c2301db7f6c293a964b43d9,0x1a000009b8225890039c5001d4002dfbc00118a280a9240b9e0c000ace8000e70c0040000144496090042ce004e69aeecd9b21e7a4904e82a128e22c5f54973c30002920000053128458bee8008f3e4096cc52c30020da008bded3266741b042204a4b636c657b82776ce8000129040001cd98008c690a74e560e50e00125824010ab80164ea9c948308d29d3e5610aa801634853a72b07285000d20c6a96429d3fd6106500690634853a7cac20ca008005bed800200010aa80113dd3743942bc8a9a000002742a580c009d0878958892a5803002b3a25192a5dface800041740154ddaffb2cd3b6c1633833cd539),
  (0x79a091a9a46a30bc936d4c9127e28134e6249,0x12c01200a4a54b600f005258801701e00092c01200a6299071f5c6c997694740362005c0680022a4f38e2514b008a2c002e02c00100000524ad648a7858faf6b8e8031a429d395839598004539e71c4a295fad458d214e9cac1cac400251a79c7128a57eb51d73d80011f407d051500c008478032c0bf0d1d1600047b01f850e82a7e3474580011e40400009740890a000024d80be6800002670225890039d50015445000b7ff0004000217900230aa1d328112c4801ce980080000524000029c2a5806005384002dff4001000085dc00800005020683e825890039d1001a552c03002942f14a5aa5360000567415a00400518752bcd40ddd002002842abdb6ec09d85002002989e94ae84ca6c0000ace8500200288bd01bbc9b2602b6d9),
  (0x2e295f662b4b4d285d7b2a8a8e2933a78,0xa22c6db494b704dae5d013ac31b000b82b0004d85a56eb0c6d880170520009a64fc8c09d3141ec33d1b22000242081fec33d3496440004b840eb0cf5a05b5d5193b000b81f0005ac32324fa59d8d214e9cac1cb1c00229dcbcc139d3a02b0112c94b024011504360017032000b5861c83a53313043634853a72b072c10008a751f332c74e82c60af12341622de1fad2680554b00c00a22001702200089586e085adf2de22),
  (0x4335111f5d928b494e701e22721e1e2a8,0x1a6ccfb4d65c10d2e6c916dec47d223a0d8d1c50ad9a000009a82a580c009a8236885803a96004802bc2a5803002a424bca341674c000056742a360017086000a9582a426edb6db6daab36cdca276001707e00085aa014996004802a8eaa00010c7004d448d3696c02745a50dc9d00634853a72b072e100093750ff5db77909d366a4534d58c3b48a),
  (0x5553404e61b75c594238563640385a658,0xd0631002e1bc001213a3d4b024011a404d0d2e96c9db6cd8bd017a6299d4b009004dc11c55975353800025a0aa650af0e43f25380002560800005240000142152c0300284228f0e43f274d54b00c00a623e227034cb5400800a222bdfe9546b5349030f35f804f41ceeac65c44dab5968000051102ed72358c2538d6d78cc9f5bce80d895c5be96c696d944e2df4b634e819880170a60008a9650e9a06cc400b85100049884fc7b2),
  (0x446b9267613889f8857673655e99582d8,0x1408000a508d8a357b408000a3094b006005674f468f764b0240110e01d150005c4580022c5652649d81b1002e22400116e20ab24b3b19a000b8870004110558899d8c0aabd619969d0529552c03002888005c41800225617754b0048028c24b00480292952d803c014962005c4080024b00480298a526b66e812c01200a109b1002e1fc001150dd6ea9898005c3e800200000a48d309949d00634853a72b073250008a66e5358d214e9cac1cc8c002519b94dd0544a62005c3b80022a322a9200000a62a58060053131002e1d4001288c8ba06cc400b873000486b9b5b63fd306789),
  (0x58515f355e2ec954b84f589e3c7f928c8,0xd1310001344d88886bf2929880009c9b35221afca4e80d8005c55800219bcec424d0d87a44d2a596c002e29c00168dd6750bcd2b1682e7d27cec5cfe0004586300008b0c6000113e0122964480227c0278c53557498001121039e29b6a53847c00029329c22e7fe0005262e9f000238829114db75d2600045103c36210945d3e0004640f7929b8e0ce95028960480225402a8060040460057c05f0ca1a682831057f8651ad0a000048b010000012bc05f1f94893400009120222a58024014d04d14b86ce42b2a4000121c068100014e168aaa2a85851769),
  (0x3b4d91b0de382b815c7826c961ad01260810f85ca,0x680000754a002db1002e33c0014b04802024800a580480278a6523c73eca589003aa3001d6c002e3340010000808e00200002688d0bf741dd3b734b2240118e013750bf6e65d3a00001d4f800b634853a72b0737300092c12008086002a7063e6032680000753a002db1a429d395839b88004960900404100178a1ac626946496612009ca580480272fa4d8d214e9f958460805d49b1a429d3f2b08c100d26c234a74f958403f001634853a72b0736f000d26c6a96429d3fd61027801a4d8d214e9f2b0813c008005c628002000100fc00429cfd84e9cf180013304c50262514d39e3000262080000988219488bf5ae7830002b3ae8b00022702000004f417b6a35134c4354b00600564002e2f40012af192a2bfacd11300017176000b46ed5f01c698cb00004c840000ea3c004634853a72b0736300092c120080660031392a2b20cea3273d2cda4013c6324b309004f103c4656c974c60004d16a9600c00ac8a3c7ee22067630262dbc2ad4e9d6ae8b0002320b6e57dae74),
  (0x2d248f42e75395ef49644a0505847a08a6c39,0x3a630002642d1553db4f1098c9d4d80013c42748cbc0001595c494e61967a6300026894b006005674d253823591ebb4d9b3aa7695d2600044f018cb00004ca048c92cc24013281465800026280be2594d0000136174580011340400004c6044b009004c604000026180bc5fcd4c875d2600044b018cb00004c2048c92cc24013081465800026080bda048c98c92cc24013f052c024013f042589003ab7001d52c0180159000b8e10004000202d800aac18fdcbfacec0000ead4005b1002e37c0014b0480202c8009496ddaced34c6580002760800009d8200007566002634853a72b0738700092c120080ae002a76ddacea14eb283f167a6a620002642542bc47a2494c40004f1000005254b00c00a48a3c47a249d000009a2e7b00023d02662b64218ecca62000272d8f5cad0e9b4e812c4801d53800b600171a20008000404b0012561c7dba24),
  (0x42a909a70548b48c997a2962498b0444f6ad9,0x6b6c12699e05f7597fe93351fc8936d30b66c062fc5e36dee74ebbbf35caa2d850aea1f6987485e42fd07001533001b21200290bc85e002b4140019801ab400b90700056ac00b907000485e0d6002b0bde00d085ec2f5806db200a1d680153b01a0003ad700112c4801d6b800800073ab000ec0d0001cea4002960900407900152c30020890028900a3c802800acfb0004e0d73d800119406505f2051500c00821c00e180a9f86b9ec0008c60200008c60200008f700896048023dc02a80600410a00400011c1005f1bab9e3000266098ae8b00023080dc285c152f9a0000268c64e7ec000988319600009882e9300022f80c6580002750246496612009d40c65800026a80a22f153973c60004f8400004f85d1600045d0100001398112c024013981000009a60337d05d73c60004e8695d1600045b0103d529b1939fb00026c319600009b0ba4c0008b202078aa9a),
  (0x32357c338f32536d575757191d202c3e8,0xd08ca1d3573234941a874d5cc9b3800013c633c00013c41ea01c952a5a17602ded7de76db6d760007f080007f08a34e446313f408e837fb97b0d49adb6dbd4a5a00afea51cb6db6f400002889467e634c3d823b6db603ad6040ba1b9d8c75b6db60b35083fda0e3116db6d823336d4015da2c31d3b2a0683eca83438ebb435b145c6c9235b03e4245aa08a4),
  (0x7726ac096b5bbe951b0cf9a6e3ac7,0x1a0025981d1fb34b661b31ecaedfc468f3adb00008620a676ab8fa4d360057b645d4672db602243d73369da823a08963a5920d6006e65907321ac31cdf8bff46a46b6db337d3f17fe8d49adb05436e8d62c0b96d8000000a486aa0556c888475b6c085668e3e15e0116db03a259a38f85780477451e06b5d8001f608f7c7a0d03785ddc90),
  (0xcee1d7486959b18995d4048b57407,0x69b0000848200008b08d14c4e8d301f20ba5c764d3604e136609f4b6000103074000114418163f186ce760d55a3923f62c08eb602143435b03b7f259246b6c0dfc964935b6ca84de122118cb6da53c0000a484a5da33eae53adb07c14b156a96d81af1938ca305ce8c51e650680e61e4424341298854cc8d01a87657cecd6e4),
  (0xbb26c53a15a9b95ae9ba1534d7257,0x1b600002788d906b8f5a0969d000010b810c31bf0960000008d83213c1701d34eb61940000464190a9db4d2a000002642177f9c12e88000149603f3fe0d46674d8000013440a7ca64d96db0399c21c8ba75b0101f8249a6c074a702de996d8148a702de99d059a3746b01f668dd343600010f0434c4318c96c09da3f6093a0a503050),
  (0x2733364a1f24345c4450707e984d5f4b8,0x3418b0fd24680cdda347464d0c3e6d5ba5f4b660202cc7e70186c11d75a5a01a2fad2d01b78285c569681a0001f680960a27cf9da641a07850df08a7edf21a0142aea9776a91c5111a0314000048606ebcc09f694f189a1f018000a22ad28a6ad548581d62517d0600029348000f8c042f2fa6c007191972b8e8055a31d82583e4a38b66aa293a3c66553db5dd948a75aff4305ef454acb1),
  (0x6c855244473a60334224294a3f5741ba8,0x180000292000044c105d75eafc53a8b8c001110517b9c00111041573357b29100023c223a9b6de87a74000011a1065365a340000116105e5d2926aa0246dc9b07654994f000029202856e4d83b3a01dcf6c9334b618265d929e23139d60736550d5282b28b46b000024c20579d2a49ad9a8365d8eb06cb6d00000511097653c4a74ed80d98c41a37cde692a000253395000129910001296f950001290af3ecde32),
  (0x2e1921243530402c374350a270affd838,0x5910508a0ae745dd41a02e7750d1856a5e8d6d81c61e17926b01b35d72596d81fac122f2461ce85cd4fa240681c5bf882da40d01a6e22b43b04441af1403c16cec767c2a21b12000474145ec0008e822282d0b83ef579ffdc468000012e101552d6f6c8d90df226953e2500014449400008c8248362be6cf34c677c362e922000524e7c64d8001497491000298a440008b823a32cbb2035df21c0d0e8e82440008a823e2c44ad89fd89fe1afa2),
  (0x7d3a6924162673e5f9ab440b57b97,0xd039935b3d7981135b02040688e32753a62db028101a238c9d4e98e8181b62836c1a00010905ae60008482161a4100020e0d28469751a4500020a0c238000498420f80bd355208001030400009108286c9b92a4914000808308e00012c41468b95067580db0d5a8265b015da563a953a0acc0d1a00ec3ba424d00b0d59d765a026adb73f78a9),
  (0x18134b8989d15b4e30342337557d35378,0x3401f834078681140001e302344ba8d000004b85ae180025c20000f0810699ba6855ae06000a2321000254209671e92624a53c0000a4ca6d7630005266200049844a7800014c65649a68eb3a13100024421b6d5d4e76ca420004b112fdc05fde9d0095701d832c1b2ebadc2029d002ca3d1a1941b2cc01c93400004c842a071cef6665b5008002934800013c4216a8959cfa9d007cd526ec696c06333209f679),
  (0x4932595767a245503d4d2c3a3d4c531e8,0x6c07900a0e9e7feb9474c500e5c7c90d8c0002220803918bfb3646c600011e102438ed25fa4d15000011a1256bd6fa8d393e5496b81800292000022c2000014c68dadf51a727ceb663aedeecfa2408b6c609304738be050ecc741d76f6e333e44586f6e56b300569a6971d0ec3a6fd90d606f3335c23d235b03e942b7383c9ad8c3457712e7642445b6360cad6390e929a68c742428c0),
  (0xd4a54a974e19dcb191e3b46c5cb97,0x6dae0c0013c5b1aa9c24a8f1cb22ed68f9c69176b4799b4e812f59a8935b00b98ecae4b2d86148c7657259d6d4a11885fd1ada11c00024c210782e8649aab6000024420b0d357665496d08e00012c4159427cb453ad819708cbe45a5b60a3708cbe45a7403840346b01af0bf90935b02730d4e1765ad80eed2aeb9e9),
  (0x32876c9ed3d23190a5a6e52917f47,0x1a02260d0020a986c2380004a869438a0000f6c0463612c00024c2022d1a9b096000122104e580008ec0ac609d6800009082ab45b51e49125476ed9950892a3b28ce81f0c00046604e0946b01af7f6d35b02721b2444b40000491000024302d12537439917695761d4e818a105468ca06cd1df4d000004c85ae0c0013210488d2692),
  (0xa365b229d41739448dd6164c95397,0x2840001496d81da482813a36c8470000970a6232192db32247a0f0867403df974d0d703000511541bf2eb6d018002920db49019274180613fa92db185c84869dece800e8351a00b74fd355362508b6e9faa49b4a7800014c4232d8b7e4eb360711d25259b0392a4222ce806c0c2e25981b2e8c3c0729),
  (0x86463e30413b181e3387833822a4232b8,0x1a000013c5f1500013c407564a9cf93511686c822adf763250632cc5608150298a8e806e188c4326830d9a55f8d79dcb6291a55f8d79dce80b98680c2931b4a038a8ba953400004d8632c00013610000004d413a954e980000acec6580002642151ac9d257d9e218525771449d55cf0526908f00009cce11e00013908470000938275cefd27401f039a6aa3607039a),
  (0x42cb7c2e293531243732752234313b298,0x692f2828ae2bdb329a0000278800009d0be2a0002742000002660800009a82e22aeb6c4e00004d19a00009b09b4b62d012760b1a1e21d9d0529efb5a6b601f612a2e4b06065593b9b3ac0769d69a1b0df2114ee4b1b03252398d99c300077b00ca18003bd8041c14da6806f1869ad80fb07b6d25b6052c1edb49d00000222083f51a2501ecfd4),
  (0xb7507351415474712f2230242234373e8,0x1a00001445ae06000a232100025e08920001221b72387276c4d00009634af4c80274000009582931c38004ac10c0fed666b8600094821334627740000088a0208351a4af8a80009f0f281c1a9a09c00009e2f9a80009d083b11cb5380001345f35000136136dc9be89c1b2559573b3a026fefa68012447734949576052ce8051ec69a3611703de0259b04949441cc67400001178103328),
  (0x1911482261f188a49c3da6a1714c62c588b39,0xd00e9a0548a935b603fbc90bbd36e5b6051af242ef4db9d35e6848034810147abcd0900d0000d7f005140571530db20341cc0ab35321b8ca0440d00007208020000fe201260512b61173dac8a20d0e8280001fbc0212397c010903ae21a714d0a000045b012c14d09dc1e65c0277b6446800009282000024b02d70c0012581000022c8080001224041daac24cf8359406c4d7c4a0002842a92f2b5c0c0014e190800124811240002460ceac1cd4f6d7b51a90ba294df1e8000a6329e000052653c0000a6329e00005286536bb180029433100024702268000484196722d7606585cc0f7ddf1d0dcc4000914093400025c24d0d140ac939b2b64c7f17c4a00029200001490490000950dc68f7fa7303549108de10e9b7310002410226800049863a18ee9d05833f16e7fe2),
  (0xad253d6872a79148a9c3a98994b27,0x37adb62946609fdbbdaf31db0b0ead605778f128e837498090d68880040843b995cd0b235b6c12a1d46626d26b6d986cd042403efe5b6db065b2eaef2af7c4741c1ad85b08a1ad82eb30746b6d83261dd2926b6db071dfb0465b6db6d9c25729baedd3a01cfefd068162e522435b02877b12c8),
  (0xa1394a433f1a3774548382813640464b8,0xa4000052654c0000a4b6f8e0007b089b8c8375cceb6c3e3190e274b556cc51e05cc1bcc39d82656a1c55a54423b311b81342ea49e747a140d1851e147ba141ae280004020400008340870ee1121a4a00010f040cabc43d91adc880009629080043410f8f0565216935b91000124521000858226eb5f9020f2db600004a400011e10b3663f2be41888eb6186ec848a91ad833d8c9ec61dc9adb076a6d0d838a116c03446609fe8fef831),
  (0xb51653274e9d48c73aedbd32abd87,0x9430001196cc5c12a2ac7a75b7a0007a40870ea1adc10003ce043b31346b30c78775049ad989cc35676d96b661dda56355d3b30f220a1141dceb704000fd04323b286b00004485e8001f60876a568d6c0003e4160b01588935b738000f704136cd3efc65b738000f504c52acd3efc675f0001e60bd8de000f3046e8a1ae08001e20863b2c746b6f8e0007f0894c3b9524d55b820007d08786ace432),
  (0x108845438148847a7f3fc21d70e4fae4f8589,0x340256c51a05e2274d00e1b36a4b4d84e43ddcb466361eedb1b3a0c2d680df850ce1b59db20680007f40b1ac001fd021ec543563720d317c54857a0007ec08636c543563721a00008882f8600023a0be0c6ec0023a0be1800089c0c10003f2041c362a1ab1b91a00008f080002360b1a30008d8200008940bd0003ee043a1397f349a113400011a17c300011905f063760011905f0c0004460608001f5021b8bd67577c1262d56300008b0b68880022e0893b2d97c884f9d6a33a464f87e0002b32860002242d989c76fd06853fb8fe719528000159d6cc36e6587eb2b85fe71d6cc47af7bb4cd0ec00b91),
  (0x905cda5eb726a46f7183652b1b297,0x36c050e7fcf5929acc7403986834598d00c5750a68000009882c68180050849421926b40ab28060014c51d3b478272806001445a4bdc32339f75c0733aa8020601d444a924272000149014300ea227400dc13880cb660297441c7a9d000d6e5fa68014251b096f424a343a42b2ac9d21d3a9),
  (0x190fc362d270a86429189de1e441f1007c469,0x1ad80aea93f996db609a96ac3f729d013629a0a8638743aa4b1a06001491470e877403822c312d82ec7e0e4b674006d312d1a00e001efb64d94f0000288aa4a528316d9ee88da529be3d0001497c4a00029200000a627c4a00028c2f8b1a560014610376b89591e1e7436137a05e24e77cb60ab404e5e70e11d06c1681713c4072d82a1b0ed1ab50475b3031e816efafcf2),
  (0x3c30c88e4e7c554d54405d692765602d8,0x182ddcd2eecc1e23ad4e5030ac59a000009a27c540004e85f163558004e847c540004c20492e9539000004d858d060013610000027e0cd67ae82563418004c8414ba9a1f1500013c5f163558004f1070f335a6d3040013444259fbcc9dcc10004e448fde4cece84a0f8a80009a82c8eca6800004f1014520d4d1687c540004c4175dc1e276ce7163558004e4192298a9db3a350ecb3d35b1f19b558004d10c90cddf25b33e336ab0009c8a4866ef93ad808c01f24),
  (0x64c6633e35ae28a5594b2789d5397,0x36d649dc9f949d84d956e48acd26a00048b01034055d692828a1ad294d000009e2212a0001330436c439d4d1340000131043b69549339109500009f08a483fe893a6a07bdf69a4254000268824253ec96d9304001390724a4c73b3a04c317824d6c0e3be1aecb3304ca60e5bb5a74036c217a6807106e125a01beca3c0fca9),
  (0x588b8369616e6e233c1844209457944c8,0x340593399467d28b856fd1340c681800511541aa9cf2cf11cbb7077f16500c002924c788c5749175d024705c21d00544d464a9ee815832fda4210eab78f631dde180234ca518758048685db2bef79a2650b030c2d80500d0bb657def344ca160618743a051c0680001c6c020ce0681130680000e2e012f0538680c82bc6800004970163418004f8794000c0f005614669506564c18004e84fd66aa49f128000a4800000a10b260c0026c2a6b35d01930600132168abba),
  (0x2d2c1b2c8b29321c242f3b5d3b4b1c218,0xd0c0b58df8962484ae0f0ce816494d150658a79a94df1e8000a4ca6f8b1bd6001490a68a79ba0586b9e92c036c94db29674121d43460c70ea346c1e076212682a0c96e6f1332a4b1a06001490a45b9bc4cceb66133f0d95652db6db61ec06c2cd64f3a08e2a1a00eb8a8),
  (0x5713522e8054ecb6497b4a76648168278,0xd0a58c4831a98e3c046b01a0703414b189063531c5808e0d4850b8574c3400011381742800113810000046a066375296300008940d8a1973400004d1232c00013618c98dc6001361940002230319600009c820f5e2a7200000990b1a0c002643180004420400004dc1135d05d3563418004f10b54a6919600009a31931b8c00268858aa9ad304001390cb6d3c427494940002320c65800027c219a554d000013c48c00022e0858bf7a9a26ca0001150632c000136116d02444ee7263718004e5b0658fdc814ce8d80e2cb4),
  (0x6101a2058bdc756c691a66959bbd7,0x6b60141470496d9b43a48a535b8cec095c4adbc54e81f201468d845f13ba695048295292a49b071f86da99d06ca58c4836a631e4010bb4680d96c2540959cc9d3a2412869831c128d360f74ed342a18e0a2ac4a92c68180052451c145589d6cc02ecaa9a65b301a204ab28aa9),
  (0x5b52513e454a4d12233dae577a51352a8,0x1a000012c409d7ce9a9201135b661431d1e165867c62db36280c747859619f18eb18449bddacc291ad980ef0a24c3f4e4d6c664aec264719e08b6cc1ce52e2bdabf3823a0f0681851130d0000088409454c6831a0c0026c2ca0003bb0152c6241b53192600854a9aa80c983000990a35dba6a931930000524064c18004f152bb74dd03260c00268ac4852896066bfe092a6a75808adee74),
  (0x3c1b6a707862603546525e806c60446f8,0x1b6042d1db1741d3a13428340e7a963120d9a990581646850d021439ea58c48366a6412063428d0d4a58c4831a98e4e01529c0ea524d609a00040a048ed6827f2b4b609a00040604a66b413f95a75b003e89226c9a6d8203291cf6d4f96db18856f3a9ca12eb263a00001230694100fa246e3269a80001210400004d84032e8ae4a8f96db00000511d0d323ba00656d88ec00000a485bd0215f08cb18eb60148d1111945116db5008004e43a39dafc938bd231),
  (0x13921264f561dc4a2e27e1390761a8a48a2b9,0x34150668b55258d03000a485345ae9b4a708b9ec6a963120dffa99444728849fad9800000149689d9d193a8494000298b5000080e0252c62418d4c7470081155a21450000a22510002028091d31d3706b977e13acc010a005d662080010f8115458289d9461373d4b18906fcd4ca23092800051194e1173d4b18906fcd4ca22ab9ec6a963120dfa9901058d30008082094d03ea9461373d8d52c6241bff532930931aa60014994e1173d8d52c6241bff53292c681800525cf52c6241b35321c200010e10c68180053130cf6cdd6da0c6b8004286040010a1090f2eb6db065b054893a02a0131daa01000524969608c4e8000ea3b12),
  (0xb83f184393e41c0b4350e0460fd132851e55a5ba,0x1e3339d0c3f9d05431f3782668a5496340c0029228dcde099a29d00f7641d088b964e8d849d17ff8002aeb0033a361273e3fe000abac0080d366a835c8976d947406c6a3436115bebe9a1b07b828ef92d031adaf1b7ea9db301a381061f548e75e146c14c883fd069cf52c6241b35320d02e7b1aa58c4837ea641a0473d4b18906cd4c832024b5f6fc90d0000416058d300082c08000105c05259aa654a468e7a963120d9a99048173d8d52c6241bf53209021cf52c6241b35320a80cd1ae582a7c9b19d00005112a73d4b18906cd4c82602c68180052869400075300a963120da98ceb005c5143efde93fb1142728b9ea58c4837e6a652529c22e7a963120df9a994900008220329c22e7b1aa58c4837fea6518653845cf52c6241bf35328c2a58c4831a98ea20100067480200001450426c1058a21a331),
  (0x4b672338f1eabb42a23475752c427,0x3411436851a1d09357000970864df734d094e849ab8004a84488ed912d9a064a90cf33b6cd6389bb5b5059a76d8c6f7199f95883ceb600004916c063c070acb6c0d7441610434e80445da3402d6720935b6db63896649b132db6db1bcd701071cd3a31414665a341240002420916f149493412400025c2d6e3b0908ca543a18eed6bc5529),
  (0x108c44648924d26aa05b9a0a68936914f66d9,0x680352cd340038fcaf42548fcaf4274aa9498531136fd1221173d4b189063cd4ca6200001297414000930ba0c6ae0012611d05000251021c77d7795934845cf52c6241bcd4c910c22e7b1aa58c4837fa99221108b9ea58c48379a9927818b632e94b23483dd152c6241bcd4c96307ba2c6a963120dfea64b1107ba2a58c48379a9926817d7ebee80349a00000491634300092200001258141707a8a60a5d05000252e831ab8004a4741400092409c961468bbdce74e51d050002470264244bb4323400004a840a065200f52680000498751d050002430278653403b5cb66a68000488432d387cc53b0423b0240fc6528191131d634a0c6ae001244324e19a075e6045b1a680004a436c62e995d530631),
  (0x3ad6b3468f9e29ad40eac64c199b7,0x34019551accca573d8534d67a98000026c2e126a24b6f40468736a67618b2741ce3a75b318477e2c8132d98cd46bf164099d01dcc0112681308002489f6fc58f86584c200094a957e2c7c33a00c2a8d66025d8134d660d6237b44b635c951fc66760376b576d34e802928),
  (0x253544264b242442ba6d9c463e4659358,0xd601bee3d61837c50d7d76740e92800126169d535500fd3aaa49f128000a4814d3aba00b151f5a3f4d0933a629c282215e58d4680001210400009140be3400048410000012781373e4e49a37a8000121811958fa2ec0be52d80000511000024103a000005085ddaa26969f9d805da782de944f04746c16ffd8db4ef2d805da782de949144740000094823dffb1b198e469e0b7a4d4011),
  (0xf6a27e92494a4826261e462e613722368,0x1af8a80009a8200002742000026a0ba0500027423a4a00049e04000026503b69f1140005643e6a0002660cc80004d84aeb4da0b83e8a0002620b39d300001545fea6a6cdf1d00013e14e00004f844c80004f16a997ba0a100009a23fd4c6dc65080004e4f6e2672741d25000243026a95359803d52acc0dd564745c77f09d0749400095826a8535a81951d50ad000005110000005085aac86edb6c275c9f689d0161eeeb6c0dd2ab8e1d9),
  (0x912e789834308a2f8da5ac953023e49a8,0xc108b9ec92963120dfea64b41d7c84f08cccdab178cea8f3a600002642331a18004a410f8034259a108b9ec92963120dfea649c1561213c69733981d2d729a7538252d6115e53adb0845cf6494b18906ff53242092a9bfa68d8187d5a92db0845cf6494b18906ff532542e72ab5f64e80845cf6354b18906ff5324c2c68600126161465340a908b9ec6a963120dfea648858d0c00244261056a92422e7a963120de6a64b100002588a9c0793a003afa5b3254afa5b3275d050002530330a52c62418d4c74980200039140100062ac0082dafa35f150001370795c51d2500025102385765b5f4),
  (0x43ba9c35f6b5861e7784a7e483718275b6d99,0x3407ca8000962c9060012e81d5fb0f3229683a337a963120de6a6491845cf64d4b18906ff5325b027ec58afe47873d19bd4b18906f35325308b9ec9a963120dfea64b205acc2b9ee5ec11d21173d8d52c6241bfd4c95c0c22e7a963120de6a64ae054b189063531d92008000e7b0040018e1002840a31a25740a0004cc118a422e7a963120de6a64aa0561400009540b46698d060013c5d0634b8004c4131a0c002620908b9ec6a963120dfea64a6058d060013481634300094c0b0dbaa68ba0500027c2000013e1d21173d4b18906f3532510200002670200004a20428676ed3400013974ca0004e843ad4ddb09d3a0c6970009b098d0600136121173d8d52c6241bfd4c934098d0c0024d02c328a6854845cf52c6241bcd4c92c08000092c0884b1ae831a5c0027898d060013c40000292422e7b1aa58c4837fa99248131a18004920453a4409d1b6048fc0a0259b0649e24633a0c521173d4b18906f3532430200002430219d4d12800004c4121173d8d52c6241bfd4c904098d0c00241030105d354c74000027c2422e7b1aa58c4837fa992f04c6860012f0454dde49),
  (0xf0a71f4d655a4441ac1249533b8a3425031484ca,0x68a1017bc055ac0682963120c6a63bb40152c62418d4c74f802a79540d02202800074e8020003bac015a73d0680000403c012963120c6a63ba40152c62418d4c74d802ac7f9921af8d00012f07c5634300092a02a82a963120c6a63a64010001dce00a963120da98c7f8017e051227937646ba307a963120de6a64b41845cf52c6241bcd4c968308b9ec6a963120dfea649301845cf52c6241bcd4c92602a58c4831a98ee500400074b802000c7e801000024f402387a9b731f26be2500014615595d014000a223e540004ac1648300092202a2cf3e26d9d6dfc4529c22e7a963120df9a994994dd183d4b18906fcd4ca10ca707ba2a58c4837e6a652653845cf52c6241bf35328423a337a963120de6a64a41845cf64d4b18906ff5324780ca708b9ea58c4837e6a650c193c5eece42d6ed31d03e5400049c1648300091a02d3e45f89e7cb41d19bd4b18906f35324a0c22e7b26a58c4837fa9922c0653845cf52c6241bf35329c2fd644ce4367188f466f52c6241bcd4c918308b9ec9a963120dfea64890168cad3f5ebf5263ba83e540004841648300090e02ca783a9ec59c98a88b43a337a963120de6a64b861173d9352c6241bfd4c90a0276c22d7f7b24b52a34907466f52c6241bcd4c950c22e7b26a58c4837fa9920c059e5d6e159c25339c741832d2121a6303374a2d852a9090d31819ba51),
  (0xbe5fb95acd6665567a73585360542d7b8,0x3400004d1214e92b06682000013e105bb2b0779d5adfeeb1d980ecb76560e63a6858b563a0104594e9bb0648242c04804d8504fa844bf051c9ce44d0150d54fee1701872f2d8a08b29d3760c504000029242c04804f10893caacfade1b36eba3ad981d15c5b19871de8a344d16cd82905716c661c77a28d134740940fa844bf04b476e44d00000013c4a2adffd916eea1643d8b400002688a9a2513ccc72131bbe8aaa2eae775c59ca56266f8e804b7c898e792e4ca2c4d0012ab8b6330e3bce0559a2a515c5b19871de702acd1d2160146b0068000c8480152c6241b531909002b00),
  (0x2f35673e63475050562028292d2e7ecc8,0x680e8759d6c8d00deffe9ec526808580480531d4e4ade746b72d46881623df4784616012014905b286bbd255798e802a287df0bc70a22db602aaf706c0d9edd31d6db0038a8b54aede062db6c0e91ee030db483e54741c8aa0344b708890341adc22241a08ab708890d05a48042323401290a749583020462ac41caa93aa4d0085809009e2822ca74dd833c121602402620a1503ea2c4772),
  (0x6d219fa9f57c2e77115366cb902e7,0x340139aa1bbe52db6685263331f0e93995c5c873f9bf3a1ca429d2560c5c040018b808acc746800000254251a95c124d035000012611ab598f194e980000ace80000051113b56b9954da13c4609e73a0055bef6386f4b6d80bd9712c152fe740308c6448d002570e3aad9340179aa1bb35218ccc7c38ee7408ed2834089876d090),
  (0x17194aa8d4ebddb1114431086ce22bc4864a9,0x344c15ad8280d0c690a74e560e44059296ba06b2140001c780b84eb24834000085c08c690a74e560e3405de42dd321a07290a749583350100066a03e2ac45a5702f48d010b02402542822ca74dd83330142e4019980a1604804b4142a85e05c8fc9a02a00004984853a4ac198808003310100002560845499b4535c450b02402442822ca74dd832f0100000a4a17200cbc050b024025208af41a2f4d02f31d010b0240258800012c42f60a685538a62f88a0002b2e8c1ec690a748fcac2b3a03a444bffff21a85518a3218d66f0efb0e3a0208b29d3760c9c050b90064e02858120121050744fc5f88e4681a884bc50242811340411653a6ec19180800009a285c803230142c090095085337fff23808c4ab1cfe9a310e02d47400728be7bda68d8c4),
  (0x4c373d46494a4d4848954a4f5d9250528,0x14a40a1e316feed62323a01f64c7bf34834074e571e830721a194134432c4760446801d8d5c9d91b44313402d08ec4f67538aa2d01bcd26e8f32e256b88ebcd26e93d0d74b38eaa055d5890ba4f8c4464c00014c6500004a5b074dc507d77125e5135b0ad3961e0eb34a88d6c2744c1a159ad1cb89ad80ab4567812dbfafe08e2d80c690a7481958525858c2910537210d12474015db91909fd042f48b00915ab1d7390ab7cf71),
  (0x4343352a654f89432e343a2e262a2e408,0x1a6c159bbb5a8c4ea700fb6b604d880788cb31f1cd9aec474062b43f50d018d214e91958444161aaf746812800008f08b973124d0000009e231a429d232b08d08af5f04196db3420296b79bba9156351acace740127669d3d934010f83498ebd29aba17141fa74034969d0d00c23ed923401d9cb5264d0022db520e93a72),
  (0x594c191f827faacb52303a2e1d2230318,0x1bd09a7a7c1df5c4c034691737a7c0ec23fd0aba91d02e6069d0a260d000086c0b1a429d232b0888222bc51c34191214e919584786210008f09564d4684a380010b81644853a465611a1884002342bc5869a3e03000144550000232090a7495832780400193c0221b3b84be8300014903cf12ba6d9d00586c773b2d0095ae4309bea6e6ffd00adb9d0026a86802885d1a00496c03e49a0098e8fbf32),
  (0xcedc2e829b9c869a298afdba6,0x14446836d43e276024a7f8433ac08711bbd25b028e2377a4e8267f7a6806233a2489a98343c0e9d013328d0038cca6801d62e66b40b72854247655dd8a33a0073628680371827c48d005099d677e9340161a1b8dcdf2),
  (0x27130f0170f0b11eca8993080823e87452489,0xd0096c9f7c2738581b886a2376cb375b3bd4e474214e92b060c802000c19004105303403f0682215e1a04528518b1a00000970b1a429d219584b84000090c08b342ac690a7481958511259040012a149a429d219584a853972a94f000029329b1a429d3865614994f0000298cc2000930a6d214e90cac24c295a9a3ba04c200091083b0c8b5308002588a58645ba242000491931a429d239584912431fd4c200094a6d214e90cac252396d18f274026851a14a1b1a14d1a800004d8448b9da),
  (0x222643b375483a393d303c3e1b292d3a8,0xd60cddd435b076a5e8d6c129cad38785e49a6c31a429d20cac2788c690a74832b09d0b157c421ccb63400004d1000004d84d2d745f653b602acb517b7029423ac038afea38c3269b00ca52c1814b601cc507525da53a00bfa8e20c9ac04662777bd9a5b01672e850e9a3ce80d8a0d02c8024486829db2e2b23400e3fd47c9da4),
  (0x464467233c3a659ed934382f332e3a378,0x6c0c39680b3a7df4a3a048124820b3524c5b000078202166ad9446630ad4742615d306c8a000010881986800022e0839751a31a429d20cac27c3ca0daf34d2a09593214e9065613a19810009d0a15e96404a9308980005240000053164c853a419584d866040026c2a57a59013a06d710695365b0295fe8ed07d3a02d63b7f2c87b2e4504f29ce9b0179cfa49a6c07caf6cd7196d8148af6cd719),
  (0x2a4d484228a8822e21392d45283a3fad8,0x68090e59225b00002050271fab95d9d107e0004060448750d1040008040890ea344a06487535193e1e000278c64f831a429d3ecac2788276298eb40000268b1a429d20cac268825b4e849d8249a8444674095cce9a03661b8666292d9a8e1998a4e88200040411d5b14342477089234047427328a5a4dd406ddd1cb461e5420000a2349d0000511690400081092cc84b55c5111),
  (0x58595c248ebc578784be98311e6a2e538,0x1ac0326c961e062b42b0489a060d5f9fb06f2cb452762c609b73ccf64e2d3b81c5b1d06c05380d3d05214e92b064a802000c95005e815c3037a140000fec04853a4ac192600800324c010000f760118364520fc00086c08b0ae986800022e090400086408f8600022902eb8d000045416520fc00085c08000089c0ccd000044c18c9f0f00013212080010a811f0c00044a065d2a327c3c0004f1000013c755000042604c74cd77ef010b162492ac588e4e88200041a047c300011d063ba9aa804a4466d52653c0000a480524466d),
  (0x2a7e9cbdb8c43c383a3e465853222e2a8,0xd58a0c1d2834000109058d214e932b0848201ffad0d0a58100041c1834853a4cac20e0a2e9b6818c8d08470000930c480020a0c5a429d26561050508a6da06326aa0000048860400103060d214e932b081827bf74fa529524211c000258c48002020c5a429d265610104eecc12c57fce8c0c9be6bf2ae96c14adf35f9574e801c9b0613fa91a075c9be600b422680376a4aa2d71c4c5ad812ae7691f5edb7190e3b1ce52c70cffa96e00247401d03a0d007d4401243402a880248),
  (0xaf828b376d38d178a9c39458de377,0x6b610b2401c38086886e34d6ca8859200e1404073ca892d800000149197849c20ce9b013e5fb2b2db03650b4e200d3ad804ad30da69a6c0634853a419584f1627bb3792d8d00000268984f06d2ced80a74b4ffe214e802b5e7c49a60226b7941d65b0152969ffbee9d01c37da346c859200e6811110031e6326860c9611d60c296c291611d60c29),
  (0x5b442c8ba52e56249a334391b5d7aa648,0x336e100010104cd6ed9a7c4e9142d24021c364946b6d98c924a6b450b4900830b1a164803a10135688903ad142d2402042da6859200e7c0400000a22276baa4e061e22dd5b3ad142d24020880421ad491788b6e8ce8822ca74dd833b401217200ced006214ef8b41a01cc9a1526434050b3c12824a7e468c690a74832b09b0b29453df42bd32f54313550c990a74832b0990a6040026428d8ca5e709e524945498c98000292193214e9065613c53020013c54a8ca5e709e5249474326429d20cac268a60400268addc7bc6b0b3348e29d0b60889064b8284bd98dc91),
  (0x50c62515a6d2a9786d0246a696ae7,0x1a0d0e4fd25803d2addd659d1b0001c0c0206414d4e0000928219cac0e7d636c37236f274166146b601d98535b03b17fb5b6c6d818b6a3713a0928a34084945358122fd6b36cc63b6a3513a124d46b66636093535b061c7d9da),
  (0x1b63271b4454ba6bd0305e35323e57448,0x6823da8d1b45e85e48040f01089bf7e9a0075bf7ea95bf7ee80004090108d79e868429216217214456bcf46800012f04000048e04000093c0800012b8148ab8c29649ad59200012d0409696758c2964b94f000029334000256084a7800014c653c0000a30cb490653767582c18d7cacb04a7800014c616e92762d69d0086828ed4d960299051da9b3af56096828306596b00000a22c1afb2df3569c6198de6152eb7339),
  (0x22271b7533311e1ca39f541b622c2e658,0x1a027019a6801c7019aa47019ba2307b1a822ca74feec22302242a8d6cd98c9bfce9ad9b6646ff3a7673202740706a34708b9e85f92012c421173d0bf2402420b1efefa68dc22e7a17e4804910845cf42fc900970b6fefad90b2401ccc02059cc789d038051a6d17a1792010640421efe9a68d84e37f4d68d84b633213b45e85e480413010725486d99),
  (0x3a13c6e29110c0d63d380e85c79eb4c784229,0x119180002b3a000024e0aa0b165d13f1a00024a09c6865ad6760d688d08a2cc8b2695952a7404de4f4d02a084a6812d8000eb601000005241e234c7b3a302ad17e6bcd32c0c690a74819585258687a770da9d0089db280fe54855ba473a439d25116458400043b01042961591c5468000096308b9e85f92012e1845cf63504594e9feec25c308b9e85f92012f062f42f24021c80a1173d0bf24024e0a1173d0bf24024902eb88c4249a0000248800012a1634853a432b0950800012506100010dc0400004b41000012381986b22a3294c22e7a17e48049861173d8d411653a7fbb0930c22e7a17e4804ac18bd0bc90086a02845cf42fc9009182845cf42fc9009140ce464263a674096a2e8),
  (0x97c632ea6cd753d997644533156d7,0xd13200013440acfb2f532000139293a0002550235c854c9d0840004168044805355008e88dfaa4c64c00014900a688dfba366c62548a4b401000e14d9f8d000124810e000e4e33a0000091c08859200eee0102b29a0c690a748cac22b80827d23aa31a429d2b2b08aa021354d2589d00000904086a0fd4d002abe7ad52740004b4116e42044ed280460fa9a000026c319600009b0804881da),
  (0x100a0e8a5389f0e67e1caa99af0d03ed76759,0x3403d1543403e5a33a35b1a8429d2560c5c8011631cdc4935b085809009a2208b29d3760c5b8011068381bd650b0120139000009ca4a7605e12e9d60411653a6ec18b30022260948ce64d6c0214e92b062c40085fe0ad1ca5b0208b29d3760c57801131236241e94ec102848850c483400020fc02c690a748cac23b80ee0a2255c9aeaa90d000083d00b1a429d232b08ea0200008ea020c1538ce0705de46c65800026424bca000048101b142150b2401c2200870ac13a9245f08a226c658000278800009e20000274200004be0400004e41634853a419584e41000013f050b2401c1e00800002650214e68ccf621f314678000268cc80004d84d9820009b833690a74832b09b82a394e68ccf621f31a4e800096c0c6780002733200013210737fb54c0ffc3aa3ba800012c81078a3181a3635850c4),
  (0x1d904806a8b86842221f1cceaa62e8c474859,0x6b61295f125c464d6d803dc202c13296d81bb304635289cf3f00020b020192279d53efa26338e00023328e00023314000465f1c000464e8e00041204e8a1792010481c9179f1d693438ab0d00925146809c58e9a01512a1436774952485804805240000298d14367749d00411653a6ec18c90021c363d8996c73d0bc90085820429d2560c638010c4f05c2f853a0216012014455586c7ad32c8b4bfbf4714e8618709825eea5b30411653a6ec18bf0020c49f611e57f9),
  (0x91add145e2807836a2620c5301b1292842299,0x212280005650b012013081d73d0bc9008220257542c900733802429d2560c7e80112ac67ac2c04804fc173d0bc90081e020429d2560c7d801053c9de7a179201034040853a4ac18f900214e7f67609cfc00081602020d393de7e000409010d34d368d1642e72740b30a6b639e85e4804030135590a7495831de004d62615b1cfc0008020268580480525a08b29d3760c76801341998fbad830195a3dad9cf42f24021d026214e92b063a40085215489d024a29aa810b28aa4c24a000149029651740b17eb5822dca2089),
  (0x594c50b9aa4c4756874cb17a1e956bef8,0xd5405239d9f4461fa514b88ec0eeffb9e145db2c8c742347ceb56c82f91d8e8e7b22429d3e5610104e7c74002020def5230155a8d5134190214e932b0870a020010e1d61dea4602ab51aa2d7d6cdb1fa07bd7be71af2e0f206106df3d23a055d0f0b3ec5a7bf3d714a708b9ff8001497d86f527c1e2da38d91d21b59ea8238322c322d8853a4ac1909002000c848012c437aa05ea710da448e9cfc0008360273d0bc9008360275c1b30a098680002310273f00020b809cf42f24020b80a63612a000131044558a50ad0a22e6c25400027c2000027c200001390400004c60400004d604858090098c0ae),
  (0xbbc78c4b58aaa4baa72ea7de28450b1e0a2f9,0x73d0bc90081100a16120102201634853a40cac29200001492164803a9c01214e92b064f400800327a00500ffd7b7d9d073d0bc90080f00a16120101e0110b2401d4a0090a74958327600400193b00220a0ee4ba885e4804068043ef1094d99d073f000202c02000101601540007508022530c14130973f00020240200010120100000a4b1a429d206561490001d3e0080000298a830504c2741cfc0008070080004038040003a740106ec584c65d4c0008050087e77a93b6a9d073f000200c02000100601000074c8022ec50a165d4c0008010089a77a91cbe9d634853a4cac2050250bf8290b090087e029dd41ae7b1a429d3e561018173f00020302e7e00043d0139e85e48043d0147750d0c810a749958402050100080408e3ba8d0e7b22429d3e5610f04e7c740021e0f2caefd7a6aa190214e932b086828080043419c22e7fc0009d0c86c8b92a4000052654c0000a4873d91214e9f2b0858273e3a0010b0400004d8672c412e4e80988d9adb2),
  (0x14c4b13c6418c8d0f48c20114395168369061d87a,0x6d735dbe631ded0d169e3a039c37ab3bcb452e23407a3ce404f5fc573226b6d986e848c78fbe9567b8b16db33a42848c78fbe9567b8b1d411653a6ec1953002429d2560ca9801380697602b5402a0e0340001d7200a164803ae4010001cd300270346158d214e932b080e02382a10288983400020102e7b1a429d3e56101405cfc00080a02e7e00040f804e7a17920103e0125c3400021e0b1a429d2656100c0400020180800040e80485848040e80531a00010d05cf634853a7cac20080b9f800100405cfc00081b009cf42f240206c0294ea6ca309b9ff80014461250000a2329c22e7fe00051155cf42f24020640285848040c8058d214e9032b0a30b2a164803abc01214e92b0651400800328a00795621ee6a5184dcf42ff24029309216a12014994e1173d0bfc900a4a16012014973f000205c02000102e0163504594e903bb0a10a16012014210001d5a00a08b29d3760ca180142e40194300285804805285033b53027473f000205402000102a0163504594e903bb0a6285804805310001d5600a08b29d3760ca0801217200ca080148c142b4969cfc0008130080004098058d411653a40eec288a1601201444000754802822ca74dd8327e00485c80327e0042ffd7aed9),
  (0x2e3b412a373a4a1a1f28365d629044448,0x71999e71bfce981539b05cea52db020730a236599ce9852e41891ad80f7b52b91935b06f9bef9cfd2db6cd8838ccf17fc7e7478d40d01f8d41a03a4771a1bca074e868c646ca000095080eaff9e7592936500004985501eed489490729400012218c272f0000a48129de659c4c811d026ed4e476b38c22d01c3b9a322156131),
  (0x708d4ae6fce13b8d04e285552d5d7,0x1b03cc2fff809f3a028ca343581f2328d1ad82634c012681a8186c3d9b2d0000830800000288bc40a5d3a1d3021061fc861516bce86c0384b0743d2d36c1294d2a6d089e76c25d7a766094223a019d41a016bb6da1ae50076db469c880009508125aaa81269c8800093086b31d14af65b600002442d206ed6a05fe9),
  (0xa0e14c8f78685aa8adcb8489d9327,0x2743a00036b0114e86b2763440412f0b66450d537e253a000041e04353b01e9a03a1800106814040020d029f157c4b041f2001058145591aa06dd3a3e06000278ea01ae269a37ccc0004d103e3e29fc96df330001390495439b6ce8c0b873b24d6d833bb0b8a596d98a35d85c52ceb01f169469b01e1df4d18255f1a644b460b2a87e399),
  (0x80a0505d63605c5c6012243f243e74cd8,0xd6d84a000004e8440f057df04ae149228c8c000159d2a000014c4061dd92e2f780cef4b1c196266c5539652a2a91d8125adf5ce0f79260ac478e8d82aafd687e3bcc254e65a2d8ca517eb43f1de612a732d1d6cc10b4846a0a8d4dc2e44d6cc0c6ca4cc4b77d128f62d98c9966ad8a04095b599bb1d0e0346c14cf035f0a0000f6404f0685850c5868f14000114810b1a3280004320400009682022bcd329a00000990be06000264200010b81000025608000009f098367a),
  (0x413a4a69ccceb28d3e2c838856c97,0x34d4271535b09810009a285846badb09810009ca9611aee8098c8969ad800004041043fba096db00d9fe3e19d0026286b0091f99cc91ad9b3076233457ed26b6db31c76ef880b5cf2d8d0372700e256888ed80648ff24b277418e803050680ccc143430e3abc491adb072b442732585a4),
  (0x870edad5c9243648b733b5ced51c7,0x6800002620d28574add4000217020a1a3bb6f4a0080050849b5397f27616211e3f33a0202a72e848850a374ceb60000106810438fd6db6025921b793ad82e3b29ad89448bb9adb0f4ac6110008c83156d44c276c181b92a16f6cec0a4a84fc33a3618da6235044b652446a089d01b8a8),
  (0xa2b21308874ec280d1722adf24ec7,0x341a80007660230d9a225a01f5ee9c33b602067410c13a5ce801c35d08d96db02069a54de6bfce813b283406eca1a118000f21211d9468460003f127127a6b6029c366fc96c0a386cdf93a12aa3a068000073602082b0d54741a26140001cc80800043e04e7baca321a030a35ea346f709c8d0c50000090408e7437980db044),
  (0x425c9dbebc3622535546494c3b1d21248,0x1a000082c0ac50c786800020902114000119043c6b460002070212c60003e60651840025c295a6535a500010281232c00013c650001f1032040025428e8aa1ad68c000406040000134630001ef0328c20012612db4f009d8c2ac94dddb67405d8434d0940007a4090b0d73c2584e38001e70253435cf09d0460003ca050ab4a358230001e302bc3be9a0000077a0230d9a325b00829a307b32a7406b2a1a042aca8d605e1db4),
  (0x1781e210853e6ae2dcbb274962e86821c3711c2da,0x1b0000f5c0416319300d6dbce80060a1a1163468228a23a566fff8f4c04443051a1163468228a23a566fff8f44044e1374d94f0000288ab163468228a23a566fff8f3c05f018000a30b2872b44365e4941ee94e2c68d04514474acdffff942183dd39458d1a08a288e959bffff28427c1d39458d1a08a288e959bffff29307ba728b1a34114511d2b37fffe5240003cd0183dd39458d1a08a288e959bffff29421860a1fddb3b07ba538b1a34114511d2b37fffe5311b6c30e1b332aca2c68d04514474acdfff1e480b6d00000142114bfc08e74ed9263468228a23a566fff8f1c04557199116fe75b8b1a34114511d2b37ffc78a020186bf9eb2db6383dd39458d1a08a288e959bffff292380a1fa83d9a75b31e8001e080aa4161adbcacb66410003fe05f018000a48f75c85d1794e860b849cfaa52d8635d0e5f8bd9da23ad0a064caa0),
  (0x532ff533abe857a901d30b7058377,0x14ab3065299d00003f501035d60449a03d0003f3017c0007e6021b3092719410003f101144b3092719d001314680a58dbe1b4dd40000009b0d88aae12d80000511035924a8ca43348e00041e04118db017b3a1b661071e353d65b603a563c6a7aceea004eb86126b626800026884b5dddf5b2cdb06cd7efa594f4e806beaa5eb26b00f8066fa2d2),
  (0x59505da97132352f2961627592a34e318,0x680f4000f2e01105f70ae4bd0003ca805942fb857274d47a00079300d29047c8e9a3e06000268904000f22017c0c0004d847b814cc92d8f8180009c800009c818d01364ce830f48446a49a31857a7195b2c0d936538ed3a023a22924d082000785008d7a488b1da963e78001e0c02533491163b53a3e0600027434a0001e0402184e94d1f030001361000013610000ffc075060ff6be6600026426ce0003fd01a4e0400288a96a70064fccc0004f11613f0f533a001d7d2d392),
  (0x2527436d8b6c4b7045322d54ab7b4d4b8,0xd0980a1c06b502854c0d0000f6601760a4c1a00004390100003834017415870d000021b808105000070580200008b60271a14ad0a00008b2020006c080219aa809810009b0c7572a93193000052404c08004c869ab97404c08004f1d18535b7a186e51384ec0cabb356674250000f42017287945534000013c5f0300013c40003cf804000027420c209d7c0c0004d11e8001e7403a40d4e0389f8180009c8184f777ece80001e6402d418a3f4),
  (0x9cd1ab240d191b5089655a2bdf3c7,0x6c68000099080a742413b6c02096e59b3ad80247bb3992db00caa08cf6740218fd35b004deec944b601d1bdd9289d033541a0134427a1a02884f46b6d404427a6b731000134410ddedaa4b6e620002720a377b6a93adb01745b0935b6631d733c2d32db31ba4b99e1699),
  (0xa329cc152b9a45d2cdd1a89024677,0xdb00d4a3309f46d43118ed8028cc27d1b3cd863adb179cb8d7852db609703276061bce82df9db243403abf3b648d02c470767da4d5402775c229dec794a780001490096b30608c7e844740bc257f4f690f5982dd8674c23a914706820200107047c1a8682020010504e0d468000040c1a50f306a68d40001010400004d8418321a),
  (0x2d4db57e7a40393c36453b43324047bf8,0x1a1214458550d0000089c0b8a5b567468d4000213034a63468228a23a566fff1ce80830f0f4935931000134426040026c31d1f90e732d9310001390981000990d323f21ce675b035527f53851934d80e27782dda59b02a14c52728f3ad804fea6f6b26b6d8c55c4ef056d4b7a072e850f75dcec302e27103681811d6c2ec72191235b6c686825743193495b6c6dce68171e96c68000424154c68d04514474acdffe38301063343647bf9),
  (0xafbd344047475a3846525459545b121d8,0x6b6e7b1a34114511d2b37ffe42840c60df1c79dce0a2db6c7518d1a08a288e959bfff20c226af898d2a0b81f9b8e80e53fd457a4680d332916a5f0726b3306b999a2d65022d8616b1a9778717263a3e0003c411b2d1f60fe90680f960ad54dc86b00ec64553bc56111adb06edb2c9e4ffa5e626b195068936ad028bb0516cd813d59e5608989fe41c75b3016d2e83399d9da38b6c03f1e38a9fca468f0a48e8b81a321660),
  (0x4da106e314099ca6271b0e49ebc3a380c9179,0x36c68000051100007f40c1ca00105060693a464ed87405000292840007ec0b717ff8808ceb6306285ac812d9818d12b52ce86a63468228a23a566fff1c640209353466000083080000268ac3b5ed63309810009cb25388589d198151869a66325bdfbac966364d4aa11476752280001e902f9b43d069cf63468228a23a566fffc83827c00079c08eb92ffe4c86a94000105040000f2818c97ff2646800004985cf63468228a23a566fffc81827c00078c093b09a542cf2680000808254544c3a07b011173d8d1a08a288e959bfff21c2129c22e7b1a34114511d2b37fffe525379c354db55631),
  (0x6659444213171b8c794d4f4d6f4a60748,0x186840007ba027716a048c4208e8600007b60251164f10a935b00b786c51fbfdcb61851b0d8a3f7fb9d0261a02ee3468a2e681288a63468228a23a566fff1ccc020bc54a6c0000ace95050040029c2ed2473761401000a50eb6bc613b02802001461d631c82742a000043c10e313ef5493a028001490000434114313ef74000010b041861a192db020e5000848303050a6159d6c00004d85d014000a63a8089dfa),
  (0x2fa6baaf737ea55a30383a426f2959808,0x61304a498ce9d095d0a000454100001fd80c1ca00104c058b71dd34000044c1000013c4420003f90180800411016380754929a2e850002220b40000fdc060e500081e02a33f76133800009c84040020680d12dcbc506743500003f30183940020580abfb3824d0740a0004d1210001f880c040020480ab732a6996c09810009c8e592a474653a013dd4490c9ad80ed8d6bdaa4fb23dcd81ace08e8f8000f9c04b0ea1a180003e50183940021d02c90ea340257b5669a634d00011a134f7e63a12c3580003df018394002170272a97b419),
  (0x6f5858454e4f547823a856a8444f4c328,0x6c00000a4806281467a9a40a3191d602144893e8f590c33322d80a222449f47ac8619991d0028748da52568c4680225c08fc2cd607289a0096b4ac48dbd89038b60169e69a5cee754579c7418d1a08a288e959bffc77300b1603468140e06be0003c5805182863468228a23a566fff1dbc027068c2d429f0001e24023ae1a00008840ba1400088408000233027c00078700971a000046204195d429a04d0001178113e1366b6680008b408f724f42740ef2a99ee99),
  (0x2f293529232e37341c2f34459bc5d84d8,0x165d058d6f79d00df4b81268022d7b9c9ecadfbf9f85d3a00b5c1a34180b527a24d3008eae22f56580e8d57117ab3a132a81a01c88f3648340957270bfa43400456a55c9c2fe91a063468228a23a5660fff25c20c7824ee42bf934000004a85563468228a23a566fff1c0e0084afaccfe61c458d1a08a288e95983ffc930800070280200000a484d5201bf0e5e63a054033de5ed98a8862),
  (0x3741e989746e53363b1a4448506f36368,0x1ac02d5466c294b33302cdb5e0bd7d3ace7b1a34114511d2b37ffe43840001c7a00a90312ccd4c6b1c008b428d06a63468228a23a566fff1c76008693da6809a000418660400268c7357da89604d000204330200139a66afb513ac33e0003ca04ac6254935980175dfc1b2cc03ed0ec620fd3a1de50683e0003f4131af2868628f8000fb04d7946800002420832b4ee55a68000025c2a80000099097c5f292a482cc12f227674010b5ee73232),
  (0x45135687593b737ed963ac8d2a32f230d32a9,0x1a882863468228a23a566fff1cc20096aa0680003cf012215b1aa83473d8d1a08a288e959bfff20f027c00079a02658c13435e280003cb01000020d0322e0bc91a21173d8d1a08a288e959bfffc9682e7b1a34114511d2b37ffe41604f8000f240522e0bc93633a0000a225508b9ec68d04514474acdfffe4ac1032b55d2be3aca13945cf63468228a23a566ffffca4a53845cf63468228a23a566ffffca480000948329c22e7b1a34114511d2b37fffe508418743acc7734e9980000938329c22e7b1a34114511d2b37fffe531063d407d1a74a1173d8d1a08a288e959bfffc9282d000001444aad6035ee3ce6321173e6d1a08a288e959bfffc9182a663eb0198573a540000242089420b500db6752a4a1250000a480000970800002988513500db6753a00000950950b24fad327b96c482000930ba4a000498492dd7e8a36c08ec6740001444a8018f9f610f3ca13945cf63468228a23a566ffffca4a53845cf63468228a23a566ffffca48024736d040b111),
  (0x4c3e3d8f9391493a43504e8936414a4c8,0xd0012b1e4c5becd7262b969907159f25d474650199cef91e91a325000088832080024422599373e3c001135b1800012c4000383804dca03448a39f0531632500008d0c82000923ab3a7a2880d43d1448ebed4a77eaba080e3a60faf07b3d0e46b618d3af07b3d0e4d6cdb06e532200395022d9b63a34a6440072a047441a34114511d2b37ff8ee4065c2cbf321a60e66e2806a46b3308699b8a01a935b6cc42ea944149d72db36132e453945d5211),
  (0x24242b31bb8ab25da29f453641323e8f8,0x519f87b99719f75e99d63049196e9ac61c8848192db6dba2c68d04514474acd7ffc8ca240008c86e4a8677b3a342a0d1a08a288e959bffc72500b2bba86922800022b0283468228a23a566fff1c8c0363b87091a0000229024a22818ee1c24d04e000113819820009e33020013e13f5577d2ecb49c00022503304001346604002742d7eda5ea74ec06fb8edfbe0ad4475b0094ed55364d6d808b91ebbbee96acbb15f3f9f3831715b53bc7908e818d1a08a288e959bffc71100854ed54764),
  (0x6ad50784b5ab00acf71ba89cc6883b3462529,0xd6d56e8b1a34114511d2b35fff22b028900022b026c9b67bdea696c000029329ba0c68d04514474acdafff9496e8b1a34114511d2b35fff229028900022902748db3def534eb60f40b88c38f96db1982b404d6f0b611d6dba2c68d04514474acd7ffc88c0a2400088c087a1946b6dd163468228a23a566bffe442051200044204f63f29126b6a80000244330d9c8565b3a0c68d04514474acc2fff9497418d1a08a288e95997ffc9624aa16145da75b09c270d5f6963063468228a23a566fff1cf40235abb3642cd473ae831a34114511d2b35fff22e099068d04514474acdffe39d805d17946b9400011504e8001ce4026bca69d063468228a23a566bffe44c1000013a1320d1a08a288e959bffc73700b85b5af5ababa2c68d04514474acd7ffc88828900022208958ec570c4ecc1c68c41f6731120004684719f8c559),
  (0x1c12c603218c094299c935bfd3643948a4479,0xd03506288ee812d00000a220a149565338272121f83b3a001c77c5ad9664dc243f06674c68d04514474acdffe3b28040000fdc058d1a08a288e959bffc76b802722da0d7418d1a08a288e959afff91f81f850b65426cc86d8a00008f409d0003b080470ad9cb6ff990f234e831a34114511d2b35fff23b0200004a413a0c68d04514474accbffe48a05068d04514474acdffe3af805965bad29802844d00001270400011c8154e8001d74020000243028ec8e3f15e1098ba0c68d04514474acd7ffc8dc080001250529ba0c68d04514474acdafff9497418d1a08a288e95997ffc9040a0d1a08a288e959bffc75b00a51fd84cc4e09d51d3a0c68d04514474acd7ffc8d40800012304ca41a34114511d2b37ff8eb201926171ac837e628b6d2b240002420ea46b71bfdd2fb767eb8ec08f57beafaab852b123b0e3d5ef27952a47a448d7abdceb1d96a5f091),
  (0xb9de373d5b5e39474a593f4734593d278,0x34c2a000041605ed1a08a288e959bffc707802edd0b086587c4a0002924600020903168d04514474acdffe38340175c250bbf4e980f3f53a9152c6c6701b1cba7fceb611800080c0b64c31a524d6c64600020102e61a9fb0cb1b605b6e79f1d3a32300010d04ed0ea34d50800085825e2934d6339820009a20fc2578496d9b32112aca0f59d00000828298d46449adb0eed112065b32300010105270f503859d0840004385219468065dfeb4),
  (0x2c1fd8cc545af53aee560a5c0dd149e5f1279,0xd33a1800102c042596a5e8d342000204808e8280012c6c007268c9a0e1173d8d1a08a288e959bfffc922000080e029b67c0b1a9707ba2c68d04514474acdfffe4a51800080a0296b895ac1ae75f1a0002470270b50a84000403011b57946be3400048a0400009140800012981115080008020255e535f128000a10800012881253a000711802711375a0000482040000298800008740bda34114511d2b37ff8e210058eb14d24e800010d817b468228a23a566fff1c3e00b87b19aecbaa01e8d9a747c68000958211800085c0c5a34114511d2b37ff8e1b005920f2104be340004a41348c00042a062d1a08a288e959bffc70c80323f20e6b2edb2253029d7c540004f85cae8001c2a009c551a69aa000048c1000013a10000107817b468228a23a566fff1c2600b1bfe8d096f8d000121040000292f8a80009b088c00041a062d1a08a288e959bffc708802c91490d3d9),
  (0x87a2da797cb14564bc2028e70c2d01d574509,0x1ee8c3c0009182e8280012305080008560308001c9e009d0500024902e6b6dd0856a74253a180010a405d0003934011c2cb30f468e8280012c50800084e0308001c96009d050002450360038ac64d0422e7b1a34114511d2b37fff92461173d8d1a08a288e959bfffc90c0800021280bda34114511d2b37ff8e490066d9f023ea507ba2c68d04514474acdfffe4a60f7458d1a08a288e959bfffc9040a3000108c062d1a08a288e959bffc7238032d712b5725ce884000421012c5c3112341b000041f017b468228a23a566fff1c8600c8b86224d06d1800083a03168d04514474acdffe390401974afa832c6d8c76dae40d6e9de521000106406100038f4013a0a00049c16e7751a0000254241ee8b1a34114511d2b37fff925051800082e03168d04514474acdffe38ec0163bba9a000024c2550800082a0308001c72009d050002460b4521d488494e1173d8d1a08a288e959bffff29307ba2c68d04514474acdfffe48414600020980c5a34114511d2b37ff8e37005ac5b9a4e874300020880800004b852187da4b35a3000103c062d1a08a288e959bffc719802b0f71bb19c0001034052a84733029),
  (0x110471105c450c3600f05460c875515c9a15cd20a,0x6b6056ab0c3e74c116d8272ae0bfa86a311d3ce015454d316900d690145b00a28a2a698b480d31a34114511d2b37ff8e67004f20563468228a23a566fff1c59002e54d84b3554440d02050001cca008000715c0080007f700862c2809f9a2d441b0800087e02e8600043f0131a34114511d2b37ff8e630040000fea0163468228a23a566fff1c550025161404fcd16a21af8d00012281252853a180010f405d0003984016c2b632d86349a1aa9711af7461e00048605d050002430200004b14200021d80c200072f80274140009640b5ad9375af752531644d21173d8d1a08a288e959bfffc922e8280012081000024102845cf63468228a23a566ffff25702000087202f68d04514474acdffe39740162cb50a1f0cca89a6362f7461e0004bc1845cf63468228a23a566ffff252f8d00012f0507ba2c68d04514474acdfffe4aa051800086e03168d04514474acdffe396c0163b6820e6ef13a68bd568ed28845cf63468228a23a566ffff25302000086a02f68d04514474acdffe396401655066040d6c319722340000498483dd163468228a23a566ffff251028c000433018b468228a23a566fff1cae00b1e7cfdda61fa3194ec494df17400055100002442361173d8d1a08a288e959bfffc93c0800021880bda34114511d2b37ff8e550056203d5fc66f1fcee3d168000096241ee8b1a34114511d2b37fff926814600021780c5a34114511d2b37ff8e53005b51bce236a024cb547e2f8d0001250400009283a74300021680ba000728802000024b03047bfd712bcdb5ccfe9d1),
  (0x8a3b3b343b2936341c3033486d6556418,0x254c0000a62c230a700009b08eb1a2e7e99d6d81f49e3a9ca5b6078ce11c6c4e75b01e1b392ecb6c0b7769612cf4e80f1cef093580e77e9a5932d8148bf4d2c99d007ea0d60756d90090d6c152f6a8991adb1284a839b06b149adb4658000278845eb6f3c24672d6d800004d105660ac0163e08edb3644c36dcd5f85b0ea3ad81bf0a05c6d0e4),
  (0x628e2a960c6c2e5c91735894fe457,0x340048f1c242548f1c2427410b09008708306a1a071d7ac48d00248ebd624d004c6aacd596800008622ae176b0300b48c66293281723198a4c961ce8f143550680aecaba921ad8088b2aea48d6c0c5244701217a4d5695b605cd708a134be54994f000028c2db02ed983045767623a0a8ee22e90678e22),
  (0x5e9ff2d05074417f362536324e6970278,0xd00000894090b048044a0663442c1201118173c60004c849400008440922ac66800008840b9e858c9009e285809009e22161201078110b01201370506cd50b048047c173c60004d100001344d000083408000026a089e6fbba63000272074a4b5713a000023608858480412044a3cb1a9a0000013c408175a8b83a21612010281000009a209d907138607c7860728ce8605332d34336597f55f12c68045233d9676cd811a85bc79a6b511d00001161042c24021208823ea680000890821612010704a8c076d5245262a89),
  (0x48c9ec436a573f7361c4a4ca74477,0x1a606141d1a3313d9252926b66c20e39c808cb6db1842ae525edba74035506b02a7fd7435b1846ffae8d6db66d098cc9a49ad95018f12d632cd800005241a2787070ea9d36039cb38ac52cdb04ea1e7a61015047407ff5680d07574f1206842c2402170370a6d6a658a9068385225bb342e0b90),
  (0x794e53101e21266f904c3431422a37428,0xdb7c06000292c1e6ae0bb1c8a390a8eb6c09abe87206e8b145b60b1a4667f02769869c74f034010ae0d011c128680a2b8251a000012304a5000085821e37f6d3400002420ea000009b08000424101d1f1e4b40000132103c2644e67600922b168ba74602833e626586c15683ea770bbce80185fc849a181bd067c60cb66d8112fd12bbb29),
  (0x6de172656bdd4277899be4ecd8427,0x34d80647410b12da162401e50200001144d124a180991cbabc8e9da7406283550d6c0ae86dd1adb011286dd35b604a48872192db7aa82cc95122f676db0376ad7ed34ed9f0001ea0872c66074f5373ad81e38a4b8cb603ae0635e024b9d6c00fada1ad81d3f8ef9235b609fc77c935b6ab08184880932),
  (0x908cbc4a1599df531539f8b229188d844749,0x34780d14144781a0001e18090b1200f0c04f068216090088408214e1a05148924a340000048c1216048048c1924a6885812012105f018000a22aa162401fb0200002360800180440024ab114f352e17c10b18900a4a1601201490000fc8110b04804641217200c01e00142c0240298a0ceda409d180007dc0885824022e0990b00900a23030caf6250b024024c28589007d409807ffb208ce80a800180240022195484875e24fb1b3a001847351b2c07c9e06dd31a740953ee8d368589007a4080000448418a9f74),
  (0x5c813b264c502a6fe78e38cc20397,0x12dda42fd753a12320d1a6112320d34c69d8622612d31a494c838671a5e5dfcf0d3a046e6a1a038ee182468194428ee1824d00000099090b012013212b289ec996db085809009e2d1558a5ba9290a76d800001344106acaf16747cedb0041ab2bc59c6f3a0129da702c9a06622647aed29a59b29191ebb4a69),
  (0x2b10e1e35369747a471793c945a1c1a4522b9,0x3600000a221b6fd86c4c69db0097cb7bbc843f349e0002290329e0002290319e000229033400045205f3c0004520479e13b814b508b4d803ffcbd6c9aa8085c80302a80042c236d27d2ca2000052421283eb34b87ce9b05410cfdccdcb6c07f6458004b2b08e98a634628a8d847000090826342a8a9aa800012e131a44fbd52611c0002542634b16d393a63d4c90ce5125ac729c23e00014454b25348f59b769c19c74e8985796f32),
  (0x1e2c392f2e5e64853a5440323a2545328,0x1a94d504e8012841f9d6b60a92b3b34d2760595c8b52cec15f75b71b3b29e0000531d5b003e767896b6d2a600005110947fd5758ce129e0000524da4f08002923c0c01c68a741a89766226a32d0000005110efe36d6429c1823661839f0db9d03cb79158f4976e2ea2be1fe11d038ad6546800004620432959534db50457ff7a),
  (0x4a4c55525264855f59161e2e8371281e8,0xd6c01d95aa70ea1822341a9fae0f6f891225134607e76a9eaa318fd99c5b0530ed53d54631fb338eb6037ebd71b8a3283389adb1509baf3221834f7f4ea45b64a780001490948c3eaf5fcfd40c06b1d6c074a17a4ab97ee92772c5b038cb10d6f8d326c198d1d0a9834641530d02856c2a1e340000090c090b02402430200004b205e6800002298090b00900a10894dc2b4548d39d375652409),
  (0x3f263430532e766381373a293a3a3a318,0x19b66db64002c36674d84cf234d3607488ccf12db0524466789d10b048045c17159f3ba1b4a07d3e7746800012617c1800093082c15e60ec9a490000910aa09de134fb1f4a680004b194f0000292096c650704dbf3a0bae0d82309c896cc1804b97411d058d10524680258834a9d349a01777b0f8297948cc2620fa76463a00a4728d090),
  (0x50b1030847512d50756cec976b307,0x1a04e79d325b06332cf633ad80c829adb60db039f5b6db18b89539e7cce8007ea346c00fd4d1b03a3fe1d6d8291ff0ee8006aa35b1ca461aa9a4ad8000013a12459bd6b6e93a0000a6215232da8164edba4e8000288824b166676653c0000a4b609254a0c99d1b0088f1412),
  (0x3f3d293a7abc7e778361643b4a4058608,0x6b6c113a0a13c4d2db1948e8284f134e80a0ad654340a15a14442ca8dd140000090c080001258102e7c7493495f018000a08222800002410285c8030798004573e3a4b5b000005312a00002720926feab4ad9d80000288b400004dc11cf0559ef538fa0c0005186840001490969cda0db6a7653c0000a22ab60ddc184b65b6c95300002923adad5de2b53adb0388a455ef4b6d811ac607d5b7b311d6db50f4ee043732dbd000005110ac54f31829db600000125045ccae1c68f9),
  (0x6c22a66123333654688c5f8e325a63328,0x5263260000a48000002842529aae80b166f5b000022102c000026c285c80308c8007622e50464ed885c80308b80044ab7edc67402bfd7d6b6046dc897c9d8c0c4b160a367632c0001361650007d6d3556d19e00009908465625fd4ca931930000525b46780002788522b12fea675b467800026889d107629696db46580002726ce588002723cc2f968cef3bab613f8ef926800009a2d813710e8ab3a5b6e700002720b78ca8216dbe75b0a086ab964),
  (0xb6885f9357bb3f3674546d2f375535428,0x340001c420080002228090b0480445010000444805caa8d1f0300013a1a510b012013b05629d8534d07ccc0004d84548cf0ad625f3300013210000029242c02402934cf0ad62741f3300013c46ac76d45946460000ace810b01201330442e40184cc0026fdcd30369db304b5fb9a0cf53a4a045dcbfc926800009e319600009e203bf163bd942c0120159d564e839c34ed821602402642113763a4c9b2e74070000f7b26836b6cf65c0d2db6d9b66d62d712ae9abce803142e5eec935503291b415303b2),
  (0x8b645f575a695e515b5e6d6436414b588,0x6d9be250001490796d05cc957ed036b1fd1d6d818bf83238417c376dd5a2db00d6621646516ed5afc3e3a03aac1b75c1ac70c39b1346149104005131c73391a2f58629398a88af651bfdde9078e126e59150f671f12cff6be3ad85b2314dff20c46488d6c1d560dbdf559579fa589adb0a4882008b29478183d17ad9b149cc54457cb3217e936fc76c24dcb22a1ee6e23e99dc3c74a40528405780d1d000389c01126068e8001c4a009b81660d0000711802382858150f0),
  (0x50c9b3e74d59b28749f4848eacc87,0xd0039537e8d029471c31c93403576ea014b2cc1a22b6ace434a73018edab390c69d0019fd7708294349d388bd639d6028221431935b02a23c2603e5296db0cdb353af6f6c71c23adb075becb552f96db05f4ebdbdb87988eb01102e868c5144622e2491a3000009182655fcf57f64d6d9aa1136cddf88d2),
  (0x56ddc4ddbde94fa36e156aa609267,0x1a3faaf2ec83404ea4f231948680fb10dd590e46839442a411e49f6411340000027422526cc06dd45f9cc5bd0000053102b11475da815cf18d47660063c39b5e03153271d800c786e67ff7ac9ee3adb0042e2841842780a2db00929e5898cb1aed38d23a059f973fc5062626b6c01885c50830853b145b18444a0e6a384f131471d023c0d058342c518450),
  (0x653de3966edbcc54cbbdc72c5db87,0x6804a36d4a249a0000009e2055c7598cb63424925612f2a7604936b18ee4f3a6c07432cc593430579ef879ce9631e5e5bc5daf9d0000186bc002587750d0145eed123402518bdda24d0000004f100030d480042ab8e556589c0004185a0e4929b33dd398249b581c54b9d180a28d49b268c0af39936ead2cc28d9cc9b7569),
  (0x45342e866e6d2923696e2c392d3c41248,0x3400004010100fa7b5b60d74a4b6913b007fb41aace800007aa022963120c6a6389804941fa9a36000089c08000093822c3e7ad6c00011281000012507415849625f21db77b33a06501f53400004220550000026420f96b54800083c0a8080014909692d1c4e80039af5c96c084a985b8c5a75b60583e069adb660a8fdf4c25b6db0ceb2a9c6a19d002c33a8),
  (0x64383f393c3451502e34503591c669358,0x1b70898000525841d92a30d1d3ad8167d2fac1a5b60b575dff1eece75b01fbcb32a8c9adb01f376420fa5a0c6674e71bf3b6f5b112cc803e904411db03ce1cad7944655f51d2b056ff6d034f050747fb683761400020680843fdb4344850a2948491a00001f180b94000c3ca001715c1cef0fe64d0d40003e101000009d08001878c002000026a08b02bcac54a0280e8000013610932811c69f21f919c05a0e11),
  (0x8f01a3ae2d1d4e6f05f3738b5bc37,0x367a32464ca47d493cec02fc8f8c5f8408e80760da01e29235620f1064a023acc00009620000088821ef8bf064d00ac1b402a5275ac41e20c8b04741c50003c604492f468d6c0cb58d88049ac66cc3b6e9dd132db0d32bb1aa872a71942cfe9283f4e818fa86b602d58b9a35b0ca15e727926b6d561156e4ed8b2),
  (0x276099ed45fd613729306563337c9c2e8,0x1a0f0a716a34022c50003cf0191513757d340000027c314000f34059400004dc190d8832509140002b200001421d0000249022a0006237000800023302e11fa8521991c0b6816db9809b4c2450000ac80000511d00002450214b189063531dbc0200008bc08b6dcc00ca71f06000243021c0b1169b3f3a000ee1a3e1cca95868f8733a02578051c49a6d800031148004b1869060b2db1a00062270008495a7c73d23727d6c7f96e759800012504e5000011f05c2ffa94935980001230494000013a1000011d0450619e2cb4e48ab945e9),
  (0x854e8be85cac32bb067eba84cbbf7,0x680e7e5de2fc94989ad80f90b8a1144f2f228b660a442e284513cbc8a3a016bb147f431e468c0cb82d9308d089a60e68001e208958e2797b7b38316db06d9b2d2a1979488b28e82a9f06c8521a114000f6112e4cc2ce71c8d60954d4cb13a0226b603b3b4a8dfbcbce62d8450003d16ccbe2e00e9f78aa3813b200de8622338e3523a0f0341130680001dec03b0a30),
  (0xc6cebb786fe3c272ea15fb91a5497,0xd000079100800071c80215941a06855d76974340c2800008ac0d8df0d24687289fd490364d004a21e2777dcca54c7476ad6e2720e7d011b429863f4f108e058ef6c746caa063a01db7fafbfff25ea14c31fa94c47414a20c1cc79c9a4d0000009b0b51c339c3b85e5a0000144404e0a0fff8ba23b001e0ce0bae6c898eb601fce1e830cb8c45b3028d387a0c32e311),
  (0x7902b55afaee378132b53ef4a94b7,0x6808fa2c81571f268076aec4e4b5f116db454788cc23e538d9a63500dd1e1cc106ccad8651d00d5a3c39820d87334ca33a600002b289875d160d51e81476cdb6cb18738d1c8faa81475b0597dd49ec86b6c0ae40203eda46b6d999d3a3d882b3f26b64ad99a5abb9bc978c454c5b3411984852a8544c674c00005675b60b0e60a1ccf62a28edb333c3ae8b4ac4448a3adb184e048e143a489316d81661ba9ababa6751),
  (0x332f1b222b3329475558649262643c378,0x1a601f21c4324b602921c4324e82c5a8d00458b53402c4ac2c9680f5254bbdd9576bfe6b14e80003ed0102143f50d0450003eb011383c6b2468228001f480b95c1e35926b67c0600028422a3c20f1ac96cf80c00053100000a6200000524a041e3593ad9f018000a22a804b15d6d96db7d060002920f950699e674eb6604a4b17aa596cc06c2908a6e9),
  (0x424047213c468344622c3a4a492935228,0x35b03634611fecb72d80edd8d3031ae11d0585000316c800461a078aeb8d1c50000025a0dcd000004d4154a50f5a66080000525f018000a4800001461145e80000262084a28656800005312a000047c10a2d1bb600ab4af93b6604a8661484ce87c06000288aa05995be8300014903ed148dd6cc09bd3d6db60b95b2d1274d802594),
  (0x9ee97417e72a5771a269c46be0e27,0x9900009a268e5562adb381372f9d38f2dceb6c0c6eb449adb31536362901d2db365236362901d3a016351a64880011610f97ad1849a6c910002242263b2bd6cb5b00bb5b02bba674c00005674db058ccec50cde76604d8cce88651ee463a02cca1ac07ecca35b01e3e71926b6ab04de1b362ccb729e00005258252ed2c1f9a9),
  (0x2427353026343e6f5e9b533b292e28518,0x23c26770675b00510ba68d814dd003c4b63146e801e275b0080374d6db0173bd312db6045b1f41372a747c0c0004f8794000011b8107ea68a9f3300013a104af8f9eb5497c060002927ccc0004d84000005319721022743e6600026422426edc96c313aff0251869d023a4a8c90edfa2d99ed3a1280c7be9a2640002788238197f92),
  (0x543a35305c946aa534673265416ec3938,0x1a0000011940441886a4c9a00e9614cdeda960996a0430aee741105109154340000113c041829447a01234000044d0108a28542e4018ccc002623d0093454990002258084afb55afddb2a4be030001492640008920200000531a5556bf76ce80bb928a53696ccc00004f411bc65ffec89179d05c025b23f4b5b000002720888cb8e1e90bf3b002e21dc4c0cf11d8cb00004c8497940784ef812d93632c00013c400004f1000013a17c0c0004e84015e0b52be96db8cf00004d19900009b086d24991bca0839),
  (0x2a3a2f2b33333d3b2232cece396d593f8,0x34d9aba94b4d6db0162196fc4b61a727374c4e9b04599a74d1b2a910c3f25b03747ed504675b601e319cfd165b6c050319cfd167402226a8d039531f328934000013a17c0600028424a000109a01000008e202e186cd7eb29b0be0300014c40000298e8000425804000023780892b57323a747593ec40603730a5000423804332181f9ed62d31d000008450081c26ef96a93a2f8a57fbd90431),
  (0x2d5533381d6fc2665b57343d363536468,0x6808949b4d2719800002921e1fff929b3a36c0200f424b608c928274c4a74026751bcad8e2c50003e1c01d1513541d3400004e85b000004d418a0007c28024a00002760c86b3692d6e7000026c2c0acac7e9f3267738000132160b82801fdd4cd00004f16c16db78892e9d3603863f3632db00d93c14e9f54e8d80b18f73249a6c0941c4f2b2d8d1b6532df0a736cc25dff7da86e79),
  (0x8b3f383e536325262a2853513a501b298,0x14a13e018000ace800009240928856d47d268c235d292a40bccecd0376b5d3e54ecd80c66736b6ff3f00c00056740c95204d67660000022ec02b176b5d3eb4eb60475eab5b0355a5ddb0b728aa274651b6c2d34130800132147447260968261000278b4abaef4674023aff9020269a040009ca7eed8010769d014ea9a03518633a),
  (0x86724735352e3634333c518fa6a3a8c88,0x1a119600009e28cb00004e848cc3568a9968000009a2000013611dda5637d53b3044b306097c91047400e3faab10c9a0139c6ff21d278cd018a6be740071fd546564d00f9c6fe90529cbf3b9ab65f3a0ce015672b4901a67014bd015119cad240d00007b28021580a0001f7600cad8d4d7a41a00007dc8037828000e308019a050f3b063dbb8886bc280007b0802b82800008da02956f4269d86188d09080012681920007af802715dae28af4f6770144d1ca9080012581920007ae8020000135075ad3d2ad3745a4e2),
  (0xe2ed37d3c8b4ebee3bea18ff6,0x6810b7f01dc2b4dce4200d2e73ad8103529c449adb00dd677a0cb400ae20b6a7a76d856b59c50c5e740152768d36071b61e824d37a80dd811accb6c688eb8860eb69d8192b883a3ce9d6017ea8c745aa583146d518e8b54e803cfd43403b44f46812b9493c3bf724),
  (0x6140293d413f4357836977a943403f418,0xd6c21612010a103aabcfec296c01f6863841649ce81441fc923586c223e22baec9a6c190b9c0df4952c3664e58b46ce4d3a000070e02106b28340000e1404d0a1bf5c6486b9e60004b41d14000115810245c84ec8d0e78c000998262819cd16cfd2681d3180013107532cadb0e1d07572d03a6300027c20000144400001421b713167ea8108e021ae4fdd3727e11d0164a07738dc8221d91b3bc5bd48463a01646d7ce266222),
  (0x3577625da84a663e3a1d3070427f35338,0x1a29445c716724d0000026c242c04804d8571e30c665cf060005675508976b73b2d4e885802402b298cd0ceaffe79e0c000acea16120102810000eac0438cd0ceafce7630062cc85e4d33611d1b10b2401d38085882e9d359346c152c294dd8d2d98a458529bb1a7404cea1a04510ac0ed1a0000097090b024025c258084c49a2a12842bb2ac51952400000a62216012014c544bb2ac519d005aabe87e2912dd836f188f9),
  (0x297531684b66373720227a842c6a331b8,0x34350514435a00001444e7b0002310221562cb09a48287b8fccceb6d42164803868044042f3fc96800000a224f1246f99d81a16480384804503075869675b300c1593b196cc024ab4f44a9d0116314d0162f96b400008f82a90b004805513d5b51889e7830002b273d0b06480564e725441299d0525440a99d9a10b2401dc80880bb561c5ea46b197e4c9d7ce82c8a8),
  (0x76655d634b4c506d7c8c955ba885c43f8,0x68000014440d8f8ac64ae9348f99a3b183216c7c7eaea4a7aa3a6d1d30c17fd5c4df5c0b2ff7d16302f5ceca10809b283bf97f1d10b090084a03282bc1ae7b00022480920a161a0e8b00022380cc28971a0e8b000222808000128810c2dce7830002a88dd40000886022288578ad0a8e7860005384e7a16192014e1238a61aa4800011f8100000a5090b00900a50a0a9356e854652160120146128a43ae78600052473c3000284273d0b0c900a109562cf49d073c30002989cf42c324029894311c896d8e7a161920144421648038b804000c882001d588a61b1aced80106b8f2c0aa9),
  (0x203643323a4f97427c3a3b667b2532448,0x359b2a7534a9b30588369ad8000029259d98413a36603e2e0496cc3109e1b02033a73cc0009082228120a34d73e285dd2012e16c50b8a4025c2063c9c126854095ceaf49b3654973c30002920000014c68d57a4d9b3a01577f89c1de961815d583a528b9d66ce9180012448cbfc4e0d94b66cd74e285dd201291b7172abf929ceb605137a34cc20ba4d964d36a3207142ecd152),
  (0x403e34441d4a6e4f28358b862c504d3c8,0x14440d2dfeee293d3b0d0f30b868a17ce80bd2716fea96c10d7285f4677008e80c2b634e78c0009b82e2846cd39e300026a0800009a82e535eab9e0c000ace8d516a6aeeab6da8b84ec6c04950d116698800012705a550b2401d7c021c2da8a44d11000024a09a859200eba01024a83feb3b024b6a0a93a074c60004f10bd181f5ae98c0009a235ca23c99509b012aee4a99),
  (0x26322128241c212584503332837e2c2e8,0x685b8ab413b023953b340ce81b60fd34c1d9b07eb614cd83f740b26a34022c9a9a0114b26a9d30000159d1cf060005515412a254abde7830002b3a1a5b4bc89d98f59b5c7093b603918221ccec0000298b4aa164803bd804385ae35c9d80000511350b2401de402048c0c30676248c0bfe6775004565c7a),
  (0x2c8fa43d7635335d5b37482941522d288,0x31b29a4838a75b000013504550b2401c6200878c89faed96c00004cc13000005250b2401c5e008a0644fd76ce854095d22557e4a92e78600052400000298d244aafc9d00acc8a107d96666ca6920469d0e786000511544c89fa51963a818001491daca690a1a9d0c17497e08ba5863254e44dcb199a23a39411a414d0000027426a690551139e0c000ace80a951bb6c05adc2c9d005d65c1a),
  (0x403f2d342f57535393d0c896a79e51668,0x1a6d9b36f4795aa25b66cdb9c3498a96746c8df4ac49a360aa6fa5625b194a6fa56274f8140001daf0020ffed0680000207402f0b100190d1d0a6c14468b63d97691a0000096c0800009320270a6ae4a0a71b91134000096409cf0c000a30b28a2a17200c9d6001157250538dc88a53600005674ad2000095c09d40c000a108eed37b23d4fd28c75cf06000564ea060005313e315a4f90d9ba51d800009f82f590b2401c7600860ae40d2a7fa11aa3b3a4000128813a818001491fe36900c9ee625a8e806af86f9d83a972f18b400000144658860e10bed4051),
  (0x68d72c652c9bb58486f7760a58a47,0x1b325d7de27d53a360209644c64d3719600009a2119c43e111a961b361dc6541883773a048ec9924d6c1711d9324b5b05d919e10aced84c14e6141a740000ee480108350d0497eb468d9120008350088a892fd69a364480020cc02ca000027c312fd6b750896612127523cad99b3b02d6aee032971e3c88d9),
  (0x463e82392e8bae2c31367c5e712d5a408,0x75030002926b9a7293a4adb5402c432bd42c0240298b6d0b00900a480419da3f93a6d8041809bb12d813ff218467550042e40194cc0028580900990c4beead5263260000a480217200ca6200142c04804f1a17dd5ba002e93b625b360ff687119d256dc505c1f53400004f16e32c000135041761b82c4a68b600002660e84e5b25689a400005284000029423601aa9ac4eb64a1383cd35b8cb00004f10987409db2deb6132ed2fb82e9),
  (0xe9562a1e26637d51472224595a32794c8,0x1cf0c000a480000524000014a19900040240142c02402942000014d069bd06521601201461b175cab40abf55a1db7342327435cae849db0c0006553000962583939b3a1cf0c000a30b2a6400107c0445d6cad75030002842551aacf6f503000298adcc7089dd72b9e244ae4cc6675b6000032a38004c10ccb5b63400032a2800427690c4ecc01e1f67633a1cf0c000a63aa16012014e1e5d5ead1d40c000a223b5597d),
  (0x4127512639535c3e5f3d422a3b84a0b48,0xd0748c000962b54a68d808c21ad9d080020608969d9904eb60426651adb6055c0cb424d3000021422a31dcc1365862840010611351056857d3aab601ce1149869520000292db0276a3f085fa9d6c0380a2a229396d81d0f86b8f5f023a0674aa09068c8288a74aa090d0000115c0485824022b80acdc910e348d042c04804ee04000703a00370a299106d8c5444d0e78600051155cb32000805803e2a3217e7fe5f56862),
  (0x554a6c3d4b3642383b3f6b498d7752718,0xa100042e044b43282bc94eb6cca9a75e549a31a5b6694f0000292693c5be4132cf3adb158343edac72db66095935c41069023a001794bf3de96042d09498f9db623ad81b8f735dac9ad8c3e41887514b66c0e376a3391b4e8e7980012304c5000076f80218d650748c000908242e680000990c22c00026420e9180012e12deab611180005649a00009e254296a6aee5100004d13086b6a4913380001399c23c00027202db52309),
  (0x2584bd8a543a372c3a352b533b2d397d8,0xd2c5098d46a11600013a1a518a0000129813c6d11a6a116000136100001361d400002620800004a2041e95d84b6426c0002642a4e2000288b54aff963e9984d80004f11676b98ca29d31842d5d19becb630a555d19bece9805e1cc9269b0156ae941465b062fdc013429d00176a6649a6000049104055d0b5ccb0216d5561d42fceb603037a1a35b0c50163e6849a2a00008640800009882a5156f7d7b2),
  (0x507c5eb7f07be93bbd374a53392130238,0x3360082be5bcd642abcc7473cc0009783e2930500032ed8004634114748c0009682715da854d000004f85cf180013e11d230002560800004d41d181f5088c0002b3aa89400070ac008000091a0234284b31a98e1580170b6a3b93ae7830002b20000e1480104951c956611180005674a8000e13801000012240468509663531c2700224a8e433398689bb59b876a79e0c000ace8000e11801068509663531c2300224a8e2fb38021bb59ab2ba741d2300025426ddb74d36000004984b511d43258041ea89908929d0365d9a680274463089534463089),
  (0xcb014caa7dd7d166a9d41e946f507,0x13a600002b3ad806333aeacf39d9849e2e4c99b3f9d394251fb46848800095084aa3f69a000009308a90a1f4a84a4420000052485804805268a1f4a84e8058ad8f8b2910001244d95c9659914aa5af7fbd9239d012210c923400e407a48dca4d004b376c8f526396d088c0002b3a00b166415e3e4408ec069131982ee443af0c76d8636a79a8b23ea1e9a271d66c0162d512fa099222),
  (0x862e3a33381a30493828385837363b3b8,0x6db6844c000292e1130000a6283b162913ad8140eae496db610a340d6933ad866a070864b6056b25d3f4aa7409d54d36d4558755ad80000288b56e4c644ed8058955d8f6ce82c16e2896d8058955dbccceb610b2401c5d0021e1dd46b63055bd4ba24d00a963b2832cb021ed7cdd9e97ceb660f9bc0f8a52),
  (0x2e2e9b3d4133287899de7956383a744a8,0x2daf18c478b9b6b3a1f019e69390001399880009c8f9c80009c8cd11a15e14e9b00587d13e95934d8020d83b4409a43941f4e0f7de7458504cca34000024902d14e7980012b814266534000024702000013b05cae7980012a8150e6f53a600002b3aaea000014a10950b2401c81002000012440602bb5324eb60000146100000123c04452a1c467648800090408914a57659db668114a2f059d6c04dc527781676000014900000243808bc8fe451a75b6d9564a8a8199312),
  (0xeecbdd6bd734c02967288b388030ad418,0x1a000012c4e7980012905cf300024d02e7a16648049a05cf300025280a5e680000491000012704000092c090b024024b0200004a301574a949cf300024a0b9e600049204e7a16648049205cf300025080cd662e8314e14858120123817c153ba8d0e7980012105cf30002450273d0b324024502e798001274053ba9aa804b090eb3529b9f980014994e1173ff00029204a6e7e6000531a58759ba048294e12c334a6e7e6000526324a2b4433a09049b925b21604804a4168000cc920012c4944da5670081bb27a7c1a7439e6000494139e85992012504e6cea34a50b03a909340000136139e6000484139e85992012104adcde0665a55aa16b84963769),
  (0x392fb46aa95e3d5b42363bc1696d43598,0x69b18105d1e044b6027fb3a20ce873c60004f8794859200e67801000333c800416247126aa4a0e98c0009d0a1a79d2da654900000a630898000531074c60004d854c9e74b699d01d3180013216e814f72b4b0086cc2ddba46f3a074c60004d16e212bac54b0d82ee60ae9596b9d0075117b41d9346a0bc75a570a96d088c0002b3a000107500410b0240243402f18cb4a21eae76600010730040598a88a5e2623acd800041c40103c6ebd5cfd872c7d6b352dd9a48e63a12ac57854e0a845891248),
  (0x2ea2562c51291b582a782b29204a3e318,0x342572a4545cd000004f1000009d090b012013a1000013706deaa688d21600900acb954d5d9c815b51289d1a90b012013c445b50a6800763076a963076eb6216120109d0040b148a6802a2fb7f5b10b090084c80200000a480a4b8993a30dd181c49524947fd33a6a2cea9a09880009a212c603d4c40004e4a58c07ba6c6058dda74),
  (0xa65552263b32933d1ea222373b5793918,0x621612010cb004000014c50b2401d130020a407013ad800002618098808197adb000004c1013141032f74d81349bad8cce72291d7a33a3282288aeea6800002642000009f090b012013e158946492d18d5a592a596acdb6a26933800013927000026429a1702402642969282d74ce809ba1e9a06226439c5ccb6012b7fc67dd54e80342c0900949009d2b74d6c642c90073dc00800004a380562e0187365b19a1648039ea004000025140340b8061cd9),
  (0x635e3a5b453c2775cc6d1b682cd8f9518,0x1445a42c012015952c3c939a6742c09009008026a71fdbae9d02a2157f0204ca9242c0240292a257f0204ce9b66058c58c031d4b60c326fb254ffe7478a2a1566ab089800050849400004f4152885a93089800053100000a62000027608000028c242c024028c2a2f40000139044a42c02402842aa144d495b74000026a09542c0240288943ab19395da0127494000043440142c04804cb010001d19002a521604804b4804ba2b4a90b09008678020000264808000051850b2401d17002000012ce01809df1bb3000004b2804525b8c9),
  (0x429c5fd3d2f5a4df7359424e4898664a8,0x34a980537200a8580d000075440090b2401d5100200039b700159540d24c050380529402a2680341a0000424401000080140090b0900801400800041460065f34a243400008284009702a160480486c010001cd88008d80a265b516c8d73c60004c604614000211a00a16024027d80bb050000245402961b3b79d26854e98c0009840cc800211600b95ded697fa8fb9525cf0c000a49d3180013f0664001089004000014a1a3ad697fa8fb9d074c60004f41197d22f32ef398453b074aa148fd973fe04431d597939134103f5474043e5e4e44d0409251da82f3eb5e5bbee171d1cf0c000a22a9d3180013305e46c906b90a22ea060005252f2360fbddff8cc77501375edc27aa1062),
  (0x9cbf5e6c4c58785d619f9062635e64148,0x1b29b5c85e348051155b00585ef46a3afb59d6c5b6ca200005252a35c85e3480525f137f7c1a212fdb32d7475b6d23824e7c68c6b029ba2db3630f71e8a1d284e54da4a5f1d00a481aea9ed373b88d61a82dec21979e0840e44d1b0000013442c72152c8072f75f62db04aab28584487b7b708d8e9286429531bc4ac379fe5b13400004f184580004f10ca471364912a542d74d16e1160001344d3223989d1619964b6286678ec02e7bd159dafcdba548a843ac66109337869b27114b35d135867170eb73d26513cc33e2c664c69c8298da320606c2cf1d0b00),
  (0x65423a3d1f26a8dc3c4f5b343f2d34228,0x6800006805000aa1ca2712e54b6c02250b099539b9d1b00ca17c83b4b607c9ca7dde4cf3a008516340a28a914d000002660800009683aa169006ff2002e5988641ad000002620800009582000014450b48037f70010000052844ed1d09db61886f0faca99d54000009382100bf725b6d480000a482a3c3e0b6675b61dbeb6cccb6db05f7f4198454e9b02017c24b0635bc3e0a067400d2674),
  (0xcce04634395043775a97693d334074b78,0x341ae42c6900930a1604804984d0b48034128005aa85b8e0cacb5c858d20122142c09009109ea1690068230008000028889284488ba76d8636c9d2d8f43f9d0173e4f4c452d8c31827aeb61ce8f1474001aa80911a1468000025a083da374d000004ac1395d0006a2026fcc5525088c0002b3a0a98799ea8ced800000a309ea169006813000862a755d23a9de8aa62000494110b53aad10d4eda0b6154aacb2e742c1391a567cec0738059f462988eb5409485a401a0240020b33c37194a6d72178d20149600003403800400002988649d3240a9),
  (0x1e0c88426171b5aac26023972738c1b170469,0xdb6d0a72ac26359d83bfba5f9aa740001bd809d32b40d045a656834173fec8590d04a08536000dd40486cffb21646800002589ae180025e09ae42c69009782e800373011c33fec859340000124400004b4121604804b416c001b8808f35ea731d2949ae180025609ae42c69009582e80036f014ce8f0197fe9d091485812012905b0006da026ab882a352341ae180024e09ae42c69009382e80036b0132ae20a8d49b0898000511546508b80e818e05ca53845aef6000a4ca6d76300052494daec6000a10a536b90bc6900a1094cc0740c702e75a90b00900a6259c349d377b08b494daec6000a2294dae42f1a4028894b18ba7057a990c73261aaecc6e657d51),
  (0x3f643a46442b635cac2d7a6860222b3b8,0xd986dcb774373bf3b6000004e40c5c39cabb79c23ad8060361b7e526b6c07cb10be45f9e5b6c0a45885f22fcf3a045084e6a34000012e121604804b844e6a6ca7800014455094214237d4a7800014900000a48000014c442c0240298a8a11bee8cc9f9b5e4b6db66685a401a1440026b119eb7219d0310b48034278004587dbbf12cc85a401a134002503eddf89d0133e9a35832d33e9a6b66cc7583b9892),
  (0x56a59af6dbd7bfe53b44f44a963b7,0x6c635129b2dd01a80f81d6c1a4ece03549d815f74235b3ad5022070dc89600001498c98000292050070dc89d601f62d6865b6660cb16df15aa7410b012013a1a56c001abc02d454d8c98000298ea04328aa3260000a220000144740d54e763460000a4809ae4d904e80913ef58c72d00444eb60949d31a6b6608b680e7a32),
  (0xa898c07a2250966574372578514b482c8,0x68000009a8242c04804d416c001b7c02000027102f46460000ace800009120221600900a90894e5aedac42c04804c416a85a401a284002000cfb20015562854eec000009f090b00480551081a8ff71382a3efa4ce980000ace80d428266ed80001a264002aa17200cfa2001da0a9a3a93b6c217200cf9e0011099acf599d30000159d6c000009a2053f76c9db026213949a33a068ad654d464c000142125000012a810a52b2a8d180002989aa91a70aec68c0001444353d33498d180002922d299249d6601c5365a),
  (0x376d98335abea6a12f3a2e3d432e3c758,0xd02292d8771c49aa89c22c7f90009f08b86ace0b2a4000052654c0000a48000013a126b1906e9d9d02f18c870ca50b00480565a702e60de53ceb9fc001f42d760007d0e8d80037a805571d6808667d6e23e4001ec20001ec23a000de6013521cff994cf5718f900079080003c8474001bc40285ad010ccfb4c4740afe9473b268023708cb36fa54ce11966df4e8000dd2011e750340e8003738066750681530ee0921a0f05250eb3e191a0e29b0006e100cc2a1bfdcc3d0a4),
  (0x49b7964845466c414639397f71483e268,0x36663f5983006356423b29e00005115430000fa813a000d1d00487adfb8e133cb72a6000052433a10007cc093a718cc0317111d6186abbb8b748d022d989cf803ef0b7a98eaa0093d6fdc7091e54994f000029200a36b7ee3848f3a00ec5606ca0c222c364f10fde7af4a0c7401c8786137749a026ef364abbf2db50b48034678004aac5990c0a7ace23b0001a33400220c66123e7de8931d820c66123e7de7331d0f8000fb055b54340ab65568),
  (0x1f8dc703b1c22526201a34700cb58245763f9,0xd000025c2096ade9a0ca15a08ec64a842d34aad9bf6742add7f62338f4e7bb3775233b7cd08003cd016ba9c001e6808d99635bba3e693c00025329e0001299a00012907bc0ce9196807261468061663f32126ca780001445504ad7600078a02229b00069680322a161b392eca536bb1800292d703000524000005310000f0c05ae06000a70b5c85834805385d000695802d70300051c153a5fe0775a742a6b8180029426b90b06900a509ae06000a28337c27121769525aec000ff8100000a3090b00900a308ac2914f3b3ceca7800014455066d8003494012e1387f054a536bb1800292d70300052419ba000d23004aae3340c41ceb331eb8480bc372),
  (0x61672d3632323d90aba848393664757d8,0xd0464f8780009f0af45fc49269a88c9f0f00013a1d8d3f7432d376afd7714ec0c6624e3f9f3a09cd52c2f6969c0c7c4c6d73b02b4d54cedbf11d06bb0003e90166d80035440125738bb1524d00000f9c059ba000d4f005ae0c0013c5b2c9f4af65ad760007ca02cdb0006a680200002689d4e93643d39927781c63dfc10863a0311144580864d0ddce6356954b6d8003514014acc64903560474420003db013e1800088202fb0ea1a228840007b2027c300011f81b6ade8),
  (0x4172cc7abeaee1cb9749a58354ebafb08,0x6c00d78ca0c6c2ee74a8140006be80203015ac9fa6240d0000f26016bb0003c98040006bd8020000f01005d335c03d20d170af8000f22016e0b0aa66b807a4343e180008d40c20003c7804f8600023a80bf703a97975c8de5000008cc0be0003c680400008e602ae0752f2eb93400004e843e180008c40c20003c5804f8600023880ad0391023d8845aec000f1201d21600900acb6000d7100495c70400257abd54c740003c3804e80035bc01212cb399e79c94928e8db856267aaf0d35c76dbe180008a4080002290202f5269fb84d3f3c723e04023a000d6900509659ccf39ecfd1474251c54549989d873311348c9f0f00013c48c9f042fc4804f18c9f0f0001350679e8e2f5ecaf031680000268885809009a200002660ae1b09b5fa6560518c9f0f0001392327c10bf12013957cf9217bc5c4ad71),
  (0x5cbdaf966ea1a760f30e374c1a617,0x1a01287e4a246809387e4a24d5402c2671f595200002932a6000052404d4605e6367405c623272296018c0b9658f2f3a0000d930044b5e8340464b5e8680648cad32469280e239a3bad26ce00004f100cba09dcfe2fca700002688d077202fd599788d1aa23f4fa72e23a01c12875ac9a01f098ce35a5ae0300056742d63283169779),
  (0x557d72802c5a55376c4b3434342e3e4b8,0xd04100021a08c58bb5634682280010b0508e00012106130f0f09355041000212080000970b61e1e12a48228001070508e00012a1719071559d0351b6ff1a94e11f0000a23b496c6682653847c000293248b35833a0d9969883704b666db36000daf005b844e8ad3674104000830b8e3aa2468086fea6d0326809c7f5368196807747574e14bc87a03ee9f3a0000da30046750680e800368401622dd0),
  (0x4c5528343c41633b5e414850424351a78,0xd6db3622af0671e0ef2d8d998da41ce3d9ad6298e85aa61c48680cb2a265b6468e5161d01c83d2682a06c8740720f4a92d7030005241488740720f4e8023a2a3f119f2d5400010a10a041867521c476015020c022ed423b0557bdf938ec21a63a1b0000218840b97d0c9a181af62fdcc5ab96c136874cc923be11d04280006e180310ad306800021e0b5cc0010f04000370401000083c088450),
  (0x555aac15ae9c29e37ecc484f13367,0x1a0940b6d7a6b64c20004f10f8fb13325b6a61000268892a90e3d9d80dc72fa690499ceb6050b468934d80196a7e3e32d80740b53f1f19d7281b61d4680000950b5c30004a84171f94c9341ae06000a63a80c36721996b80c00159d039e0b9314a76cc0ab437af0185e75b0c18b84e1afa52d8c0d852299dc39d060585da358cd1ff998864),
  (0x2948729b303829355634344d577a55578,0x35c43a7554e8000049a04a288eea6800002660aaca00008320210eb35b1410001310680400149a008005084dd49be0274d80606b9c4b606b842842c86452eaa77c53a6c54081ae112d850080029242c139c04674d805c9c8f6cb600a5d54f59a7435c180026c2ca1ba29a15366180026421b61d4ea92d703000524d9860009e22dc98c49d0d7060009a2c14173e096d8d9860009c890f57fdd9),
  (0x5d1c292b3f3b99416376d0a2705a88928,0xdb0e420008c8856db91f914e8034286b01356f5a3581638e9126b6db06b86c802b2db6c28586c802b3a310542d200d3f2001000609880021d4bcfb20d02e0afa752f3ec86fc280000115406cbe0cc4f48d00000974088a2850d9c2476fbaf934000025b02000027c2d7060009f0800004c6044a235c4c8c988a6102d7018002b3ba80002138083e89cfd5bf3231d1b000689c008d5989479dec7351db60061a3811188c0d579c75c06000ace8000d118010a1969650990474000026883a000d1080144be89cfd66c5c31),
  (0x84e2243248624cab5d93d72899b77,0xdb1946ddb1bb115e75b00fe8d7f1e9358cc45862e64307cb19b289862e64307ce80c1a9141030de5000022e0804aa8d6d800012a1072d8534d6dea000049841424d449511d00004441011a1cda99d80b2741ce5a75b3189efc590265b318efef726fa9d60572fa35b0135e6c5126b60c58675deb2),
  (0x583ddd9122f19936551e0e84c8a3e9e4643e9,0x1b08e00012a1a551435cc00104816c001a7f002709051b08b5db0004985ae180024c2d70c0012304000040e05d00069f4009a760fd3611c00024420000488400009082a86b980020502d80034f6004201b364a116bb6000962d70c0012c5ae180025c2000014900001018174001a7900210a06a559d6c9100012a163ddb8c8eccb6c9b5c70004985948b7191d99d6b86000910b000010d05d00069cc00a268bdd1a61ae600085820bcab024d6d809b66822532db0652acd044a675b0545768dd4a51ae60008182d80034d2004300318935ce00004d126100026c2212cd3a6065b9c00009c9308001321148b34e9819d6c37d09c01935b608f9c267ddd2),
  (0x516c7340a87f7a38453a353d4040235e8,0x61b6db86db9ac075cd9475c06000ace8786db9ac0759354760000010a405630db216985bb228e8095dc4d8b19e116b5c06000ac9542d200d4ba001281f5194926f9e98e0342d200d4b6001055c17585e1cb251d90b480352c800415705d6178547d4740bd29ff409f93402354412a2df34454ca882545be688e80b3703cb35234046e141ba455c9a02daac32fca98453885e69ea5902663a685069834000105816b980020b02030),
  (0x1c1c2a2f345739495b39496a7bbb498a8,0x34038a83409c543460b95c1e8d1b098e3b649a0a830d900e65b000001490709e0b869ca75b0070985ad9a5b6021648299781de11d0d0a0006abc00943a88241a03ecc5b63a290d010a15baefd1cece468000025e0a4535579809fc2089b29e000051157940af77c4e141a098a54c0000a48a400012b05408000a5091eccae5d2ca111a8e80b35a7f060b92ea8a842d7018002b3a5444798bb6d7738d4571),
  (0x445c8a2a695245242b4e32232657362c8,0x1b30ca56b6e34a4ff3be280003076c001560558c1a00010d0418a00060ec80020001052011868250599051a000004b11d0006b5c00bd5ab4d009820012447e019ec4a608004a5478067b13a0c289fd1a002cb00c935b000010e135e887132c6dadf28bb9a740381fa868c02abdd1a0c74001ac50026d895c934004b6e18dcb2d4ab70c6e59),
  (0x243b24435261c1f248484e4fce52424d8,0xd0058b67a8040b442b6a1192a4a820eb3a00006be400899d434420002160889128d248d10800084823152128447e526b6000013105a994000c1f10004000210402f1a0597813dcb6000013e1d00000511000005084000c1ef000400020fc021fc1c1dd5de11d9802f7d543fa62131d00546a1af6fcd0a22db0082d6055a8ad058c75b660b550d7b7e66e116c0000268b452c624186a63dac0100008350087d2c7808281a63b6c6280ed0aad17a0f98eb607ce3b1e1457c9ad98116bb306652e622),
  (0xa329472b364c2325453227212e361c228,0x14911800080603089800051862100089c090b4ccb740549069750898000524962a51274023e083c96cc17a3ea56a33a0230880047419063b48962a3a2749401baa9a000009e20258755a9a20db6d21a2719289c7ece817741d3403188e8b92db00e4002b25674029aa340095354),
  (0x2d1a86c97a5151579c603a598790b7af8,0x18c5239f5cc9d0b26a34a510b4803580800400184720009a24d4d000004d85ae0c00136110b480357f8004001846e00083eced6aa000366e004000101201689d81113a000366a0040f095aa99d7018002b3a0784ad20cec000001391e6489b81b69d042d200d5ea001835ca58c48376a64310a93b4d60c6c001b2d00261740f392d8d836c268ee1674d05074001b29002c94541a000102c04f0a1d0006c9c00cc9a3106434000045a046140006c94008f5dff9805972343140001158100002410200036460045bb5faf62df66268a88400040501a58c220011481223cc8191bbb3daa2),
  (0x7e303b96aa5352575c3b87c62c2da1608,0x6cda00036be004000106201689db3093b681e24495b3b6d8192ab6afca746b8180028c2ca2963120c3531fba00889d3a94d8000159d2ba80006d5c00800020a402d13b63d2760001b5500207895608cec0006d4c0081e2485633b30000da880103c48aaf675b300000410805c215f644b6d8c5b8282be8ce82510b4803588800400184920009a22d4d00000278b5c1800278885a401ac3c002000c24700041f636b40c93b01a27611e131d7b3a042d200d612001835ca58c48376a642c10976b4d60c6c001b410026173eb992),
  (0x2e4f2b32272d34702a2c76334e9bd5b88,0x682a0d713a75496b8180029214713a77401c2f36096c1562982f9b3a1b04594535a80cd0f275444686b691c93b636db6c001b71002dca4a29b133a0341484096c2928abf8ce8d83000403018080041e806c387a1a0d0a0ec387a340000092c09a2d870f4d0554a85a401acac002000c2630004d10c2ef25496b8180029200000a30a169006b290008003098400150430bbc9d012a169006b27000c1ae52c6241bb53219021836a4bb2),
  (0x763a959353191d52a054956250503a348,0xc00000438806218eac11d4af6289c7400f64d647eee4d3600006e6c00800021b402f138d57258da116f40000dcc80100004358043790471f932f31db602495d2e515aaf40a3a00cd8d1a2836699418a000082f8022f15ae030005675500000504142e401851a000899d7bb328100014c4769db2b93ae0300056740006e2c00800042e8044ed92c9d8c3a000dc48013cbc485dd67435c0c00144550228deb1b406000a48dd49d4f275b6037085d1e92db30305081fd9),
  (0x168f47b1433280b23e1d9e8ac844310868409,0x6b60111a80935b660e2b62b7f65b6014e969a59769d000009140b5c180027c3ca42d200d6fe00152c624186a63c7a004000210e0084ccb4d054d9860009d0995b9cd5964a92d703000524d9860009b08000028434ce6acb2740d9860009909adf3a2d65b668c77f4155d34ed81e5e8652f339a4f000094820d9860009cb5089894cb439400008030092733724d0000013a1d4e8003752004c361d668b29b0e800005113a000dd38011a9cc24a9a73602cd81d80d3db9d0071b7b26352d9a30d81d76590b9),
  (0x49167af47dfecf9eb20daa7e58b87,0x50f57df99d04c40004f13432fd6c6800004d131dc96dc9d80a55544bb3a394471534000009d0928d73000416805c3a6d680000053154d80037a6004c5589c2276000de8801287abe78cec001bcf00230f4d8619d0028199412db198cb4ba9732d4eb6328000080d802d2def69a6ca8000099081ee1324b18a0100052680400278955ff3f53b3a0035b15c5b2d807310714e999),
  (0xb2774b4c333c2d86436c8f547152544a8,0x14900000a62d7030005314c20004d410000050c1a3b8ae855ae06000a2298400099826874daca020005246eb931713a354c20004f84f0bb7544468972575276636234aa855067430705cf525ac6b830004f16c001bf10026287abfe8ced8db116a7e446ea9a4f00009320213080013977679ad0a2a6150b48035d8800400185d2000831a9a35a54c40004cc11bd8d5444000028c3a98800098823d54bdc35cc00107a017724af274186b980020ec02e1cc6b531000136135626d09),
  (0x2f89d868050392a6a14e288982c2d1ada65d9,0xdb6c036e784906f1a724f123a0a100ab035ae600087300f302b680a0001e9f0020006fc7000f480a30685e056c180021c403010008358028d8680000456805b0600086f008302c040020d200ec680000480804c55853a0a85a401af6c002000c313000400021c600b466800004bf0100001310400004d205ae0c0013481000009b60285a401af64002000c311000400021c20086d55ae030005514c40004f866100026702a5a3e32ed4100013a1a040009940ce980000ab0922674ee86a080009b0d020004c6053a600002a42d899d1bea8200026427b97b813a0a57eaa4b3b0000680e002381da63c14d2780004b10109840009d828ae5d0000095e0322b5c1800272090b48035e480040018602000838a9a15254c20004dc128adee2a),
  (0x41212a64478367458d8e4841465c484d8,0x1b6c0dfafeb4d79a9d00e33a868123b5d891a0858090098822293faaed8c9a1512845ca52e2294a9200000a62216012014c54aca52e2294e85442c0240288ae5e73430972c023171def9259088eb6000009e20000c32d0004f17dcf0c79dcb6d000009a20000c32b00041fb07ca790e11d8602f5d70a282e831d6c01060e825bbd26b606a1b12225a74e5a00000a22046409c98e7023b6c06a8ed907512663a6d98822ddb2fe9d022),
  (0x93815f773f323e4345596a2974572b398,0xcdb00000970885a401b0940022c5fd7bc3553a010b4803611800400186b60008d7274d422600014c7500f0e8d6225089800051100000a23a003fd9b706736c0fb3b01174d4e9802829c4d6598c7093b0125b74e94a00008a8212b28d0000024c2216a61a681220002443a89609e704a440004b100000a22db2514c91947928a6d6cd2540008b0ce540008b082adab8496b600006c0b000882d6c68d00563c7849a6c03b75e29532),
  (0x4242304096967081436c4157934895488,0xd66d81bbcdc8ad3cb6c0234d130b22d11d01916b7a920d3a14251cea48690d10b02402470270ad80034770016a39d490d2343280002390285809009c829156416120aae4d02620002643a89a41ea602c6e229880009e200001445ba46ae7d21cca98a365a9111ef85b151a4e8001188103329a0e8fae7062d0051dc152614222695012c2b898b5ab742062a4c226000149000000531a53898b5ab742063a059e6a087bc1351459b66d90b48036148004587f968a9f3cba2c71d02c6a9699aa5afca2),
  (0xc2c66d168e0f3481c5ca47705fea7,0x1a1842d200d8ca001086cc992d9807895ca4ce839100012210778add341c880009623b11e8325b340a4a9137b3b1815dadcd9a53a06a5d46b6d9991eae3a6b6c6d98f424ab896f58c85a401b14c0022c4ab250a676c605fdecb0cd3ac048c6a1ac6d98ec76b91235b6cc43412cc98c9acca80e7341e0f4b335c858348052404a021989e39),
  (0x764c3d3a293a604bcf5757594ac5dd538,0xd8000051136a240008908896d43d276000014901c9514146759b660b111e5a259b66c28223cb44e83c28da143430a08b129fc48d0000120812452c45b9795a4d14a062ad707598c9e5350740001138100000a082a90b480363a800478920a92b440446660b3d01bdaa6fd032898cc41d54037b54df9fb5431db6ccd625927a762a23c28ecc09649e9d874320a3ad800009b0b000023a0ea42d200d8d6001162bbb8998d7c22d80000990b0000236080000511d2169006c69000817c52c6a410b18ecc190bedba015f745051),
  (0x8b54553624778e2e4d2a516d3e4721288,0xdb000004c8442d200d94a00116233edb7b3ad844800113810b90b1b5b1a8900022502259f7b49c302147dca86674a5026353413100013619880012105ac34170d68988000990cc400097080000288eb91fc138039566212ce826200049859f212e49112a88ba59d6112000454162e35cba6b61a4e42cd2011304d16178224b6db18dd252fff59d074001a62800a6751a02359d4dd4058b9ba),
  (0x446a3f754a494b7a9554744d315533308,0x1aa808dc30660110e5498ce80002920295860cc0221ce816dfae48431822db0600087e02f5ee33304ffce7d18e99bc3a9d593a9e3ea39a79b72d03eb43c471d3a140000439016b2a1a000023b02d0a74001a7880090d6546800008e4080001258148ae80034ef0013595346a00004920408aa16aea8100014468200048e05b0f4e98d268200048a05e0af8abb3a35027f93392c000005110d428a47704ce00ab82c82029d0056b845032),
  (0x2f723128374f345f5f372ca43ead56bc8,0x340cd4449ec96800004d12160240268920a3c5eb3992883e47329d7285a94f4d66a0fb0cb7f25b4000014442c94cf6b6701abb4a8d6ea751935d980027884c312fa9966a62000268b172ed26e2ea9c04c6567bf00f3a03517efc49acdae42cd2011704c42d200d99e0011e2baa45d65b360b924c4f9074e86b8c0011305ae42cd2011304d730004058054d694340d80035030015129e048d0d7180023c26b90b34804784d730004038053e963f54a4),
  (0x4acc61738568dc6a951aa1d70456da80deaa9,0xd0c5d853414d800353f001000084500a1bda86800008882d7180023902d7180022580b5c859a4022580ba000d4f4005ae600084300aa571ba340000478400011b81000044901216090089202d800353b0010000841009de6c0126800008d0b5c60008d40b5c600088e026b90b34804470174001a9c800b5cc00107e013b341c6996b5c60008cc080002330285802402b8b52a9d57ef2a740ac11ff2e8bca9bfa5dacd0447410b480367b8004001885e0008b047fcb8d72a6fe975ca3311d1b0a42c12011d816c001a968009bb6fa1a1ae300047204d721669008e40ba000d4ac004e170a491a2508a115e54c1464d464d7660009e28c9aecc0013e1464d72179a4027c24f7074d69ca5a000013440000274242c04804e845c64f43162731935d9800272665b5af6c59aa44748c9aecc001321464d72179a4026423f3e02124da4),
  (0xbf163fbf33e856bd165549d1ca507,0x340000d57c0042da8cb90fc8680847f48b937ae2235809b1f5c61b960626b503a000d564004cd5d6ea944ee8a2d628200014444ab20ba54a41f77338e0593b7eeee3bbee1e91d6c1568fe815809af2e2db305eb8f4a54789e2164740000d53c0045b458ce6790d0088fe90b1cba44468032ec7d70059e1189a0d843a24c02f6d090d45a02373a7ebe20dfba38c7b21167559a2ea491d02c0d6b9800211c031c0a060),
  (0x3633365ebc70aa8f3e3135373559453a8,0x36073123ccd7d9d3612bdb2e165b039891fa3dcce96280006af2002b0ad0e8a1a00002320b5c60008c820001abb80080002290220f94c91a4a08900022e084584888939b949a000027882440008a828cb00004f86175c17a784394d1d04480011304000027432cc17f7460011ca457763176c404740239d1460c9a01382f0a5c52d1cc64e8d070732cc2bc827b811d02240008e33af001e6ff268044aeec522e1388a955dd8a45c2711),
  (0x6f4d46472e77ac4e3e2135343b2d35378,0xd2500004b1935d30004b10b153b5a4c400092236db4ef89988001292c94e8386743e380008840965946b2862814b29b3800013215498200098821f61896a7000027880000525f018000a493040013e114b0c4b744c10004e8458502792d99b3314ab32ab67409b5de9adb04488e4892db3492aebbb59c360da255db81b3a36018b03f4d1a82e3e0328951168924e12d99),
  (0x271d1f2d5d318664a695e094897542488,0x64a58a8189d002ca86861aca8d181b86f9ba68c636000d6dc0045f19104b614a13ccc133af8600023b03b0a00003e5c010c6eb44869229f1c000472046d6375a2468000049c16b8600093827c700011b812c0d6068c9a2ad70300051172a42000494127784b1d5e5294f000029329b5d8c001494a7800014a14c400091824b6328271b939d544a7800014614c40009082376b8399d92f2a4800000a10a420004b84b7238bfb79e88e86c0001ad2800b68b88b98add088b42b7c888de95f631d80cb45a46b8dbec51),
  (0x3f3c4f4d4b657fa09d382c2d2e244e308,0xd60370966da25291a0c1c32c91109c9ad8cc4395fdae78ae08b633351a57f6b9e2b823a6b8c0011b06c5060c34d7180023208000232088a031a36256c4c001170651840025c294a45346d19600009e2d9180022a0c81000950a362a76b46c0000268b626000898328c20012614b69df13b026dda5830c53a198dba6469a6c488d4f12d993966fef27460d89aa343600035c30010e1ab4d0d827c69292),
  (0x88a4df0993a6344d833ce4969d247,0x1a000045205835a6a9a001d8879aa58879ba6b86000930b2800004470108351a19b21800244236c1a9a1b36430004b12c5e9d6b80c00159d0eda8b24e037092a191ece845005951a000045c13000025c239aca9a00004541d4c00009508e2246b52400024c23a58b3d0971a1ccb99d6d89200012c59b2100ca4b181b1125211459325210f59),
  (0x2e3e46f99a6c701d7ca88f96236185608,0xd06a29267b23403375c5d3569e4d0d46b5818daaf288b5c06000ace80007fe8020000467011a1425986a63ff401608cc26beda2a663ff600834284b30d4c7fd80230e61def52c9028e86c0000228a1204881e0d97c316c3e180008c9f6aeb82715b55fa8eec284c34e2b5c300048204214000045d0130634000049416b86000978200004bc1e50000116c04334000046a05ae06000a63a80001230463b6546605ae06000a22000014474000090823a663a8d62987274000045e0400004a84703735eb62480004985b2180024a0b3a58a6209db30d90c001230491a41b2d9),
  (0x79565d732a292a24452970772e2c37ac8,0x3e018000ac9f018000a2267ca398793b03e830001491be8e7f44e8c4a3e180008ac0990d33eb0000053169f0c000452052c06264e8e2ed90232ac0d1a9569d00cc2bf649c485f166743e380008f8269851a1281ba614d000004f16b830004f1068958c12d7018002b3a000023209724a9782338976bff54b4e9832e6d7ba69866988b77c32d8cc0003c0a0041a1425986a63c0a005c2b91ba73e9),
  (0x2c161745b5843280427221464231d8ad74939,0xd61987de2ee54420118ce2c333a32f1772a21008c671d7c3000112c04b05148150b480371080040018ab20008c356143e3800089202d857ec68000124817c18000924087c7000111c0400004b207668f80c000531d5ae06000a18262800078e40080001146011a1425986a63c72005837c06000288800005116b818002820800005041d0000f1b801000022840234284b30d4c78dc00864afd060002921f9da3ba35c0c0014a1a5d40003c66004000089d008d0a12cc3531e330021d152f04d7018002b3a7c300011e81324ef8d96820947af2274019a5bd4a416835d6c5649c0e242f8533a3e030001421250000789c00834284b30d4c789c0085957c180009182ab4000029880001188141ceddd),
  (0x254a77a24b3f50643b572e57512d36508,0x1adc8a0db8d6c000093822285aa53400009282f80c000531d59414554d68a400012305f418000a23402000a10896ac5b813402000a6234b01dcc675b6d502cc3670096db00000a482861b3804eb6d885890079540084366c496db60aaf12b9c19d362162401e510021c5969a6c0ba412c96c52000094b09b0ee4d299d6c42c4803c9600425946b61a332e6d35aad8388c5e12c0000292d8671fb86059),
  (0xd7835e8358613c6090abaa45566156578,0x34000047c16b8c0011f04290312cc3531eba00a16090088a0259946be0600027c3ca10b1200f408010d2734d540f9980009d0a39d186a4a9319300005240f9980009b0a99d186a4e81f3300013216c812e5196b6a9800009e282bfe1bc50a76097985c3e006e767c0c0004e497985c3ce4be75b251ae300047846c001b478009c2c7208935b6b830004f1000011a11d0006d1a00269b31587196c00004d169ae300045846c001b45800854ea66fa53b6cc2e582364ee1f9d6c0000471069704eb85935b66b8c001144067ae8e23a5b3000023213149634b7f4e8148189661a98f3f00470),
  (0x552b1c99c0bbdb82a3555e6270494da58,0xce04001efa00c92a298acec9254530d9d048750d0d70c00121044510b480373f8004588ee2c24686b90b1a4025c285812012e10000dcfa00110620d390852686b86000950800012a12a42d200dcf6001058a364086f2d7216348049850b024024c20001b9e4002000014903f45b7d2c9a23adaa19b6000dac4004e1173af20ea3116dae06000a4866e80036af00134b9a96674813031d6c331a57e81b698c1b316db6db61ba345d4097612ea3a0000373780058e34edd38646832169006e6d00083ae3376e9726b61817c743d6d7708b0d854731627fa9af663a0428520625986a63d7c0142c120111c05a5accd0),
  (0x2b8ba8ae65a049397c333435351f21808,0xd89ffe79cb3a3521609008f408000dd46001a51c62806a88b50b0480476040006ea1000800005184349d34275c858348052400000a1090b480374f80040fff0ebd9d06a42d200dd3a0010430b1496a1609008d408000dd3600100000a2207892f08cedb6db36d92aea10fa742a25010afb225b0d410000a4d01000298875ffdee033a0c060d85f4cb661a5f72dd8a75b00703cb6d65b002a8310d169d022ca29a058bf5ad7018002b3aaa04001efe00a25b51a89),
  (0x29230906841128aa34148a09a535c4156cca9,0x1aca1f1c00044c11fa5146800012217c1800091087c700011104d28a682a9200012c49e9454a780001494d000092249ea566c2728bc0002a3980082480004a4cd5bb5a1f0c00044845b5a34683e380008e25832d4999340234196a4ccb5f6712f153b30a08eaa1a2300008c408cb65968d0a151800045e04b65969a1535c0c001461650000447012169006ead0008b0b2cb50b00900a49ae42c1a402842858048050850b0480445010001baac00220ce78189d06b90b06900a6285804805310000dd5200110516ac04b5c0c0014440000288800022080e90b480375380040fdf0db99),
  (0x37a83b336b403e482f393f464e4a3fa78,0x1b0f486107489e6810008f0d00400292510b01900a4991015d859b7e746a048ef674a2969d217397cab9d980001efb0020c7c328d1cea23a318136715451fe59a3152cebd8f188ed80e5152cbf773b88e809efa93d90d021616d495fa4683346216d495fa4d2a05b1ae46502488a9219a43b28d735be431d0038fc9071edc6318a90fc9071edc6318ebe180008a82a28858240230808001b80800c20ab0),
  (0x2c5f61372c5a3f2e3844584c475d9d5e8,0x1a002f7efc25b10b1200f9080103fe8d0a674d88589007c7c0080f7ee525b182dbc353a467756c02a35d35ce00004d16c61d740e712d8cd8d1a548a1533ad8054a62926b6d80ab5950196d8ccd014b3ba03d4eb450e800372b0018dea686811080046c11e6f53468110800464166f534d0a800011705942142f400952400008a820000142110b00900a10a850bd002743510b00900a6258378c5b2),
  (0x2993ccecb991386696188ac9c45263a2362e9,0x129b00002b3aa80ff402775f00c0005641edbcf24c6204679000786400a1d8e2d49d94f0000288aa0000484125528520625986a63c2e004f313d3529e0000524000029200004b840000298be0300014c4000014610a40c4b30d4c785400a8627a6e800012a16c030d5ac25b6303ffe3ba675b000024426148189661a98f0780118615c92db007ffa18ece8008586112d80001296c03c485816743e380008f8269351a00006e8e00222949a9a6da800009f0b2a162401f2900285a401bc2c002000c64300052106835ad80000288800009d08000050850b1200f9380142d200de120010006320800213b2f427600f0d71759),
  (0x831e281e9659751e29752428295ca6b48,0x343e180008aa0268100078f400a1c3ecd6b164c13a004d06535ae48384e8f8180009e3a8000123040003c6a0044d67e9a01f3300013444f7b7c512f9980009cd2720004b84795403ccce801a6a9a6a018705af8600022180e8000051110a9376c497fe955ace8140ee60960c681bb167468af8e00023b022335d3a34000012b05f1c0004720485812012b05a0c35b664d0858048050840003c3e004000dd8400494b84de01f52),
  (0x22958a88952b3254b4428bcd2524a9585e859,0x1ac02fdec87d6ed8c4d61b038e690f69af58d28b0d874873487b4d7ac69475f0c00046f01bc141d0006f32002c8eaa1af8600023680800023680a6143a000de5c0063aa8d1f0300013e1e5000025103e28000794c008001bca800909d54d1f0300013a1000013a1000024f02000027a080007944008001bc9800a16024027a08a0c16b5f1c000467012542c012015994610009340a4b4e83a27423230000571902001258121a0972aeb3a5a1ab5a33a76d86c001bc5800aa624b024af328c200122815825c874ce81140003c8a004000de1c0050b012013104b3751940f2000f2180176eaa220d86a4cbbf0c00045701338100078fc00cdd762e89),
  (0x4c62227c565522242c7b9fbe4f7d35328,0xd7018002b3a0525b909d8c6b86000908240bfd8083674037d7dad8d90c0012a19ca08004f14e5756f09d0d8d90c001261271f57eb63663000488495b668f93a003c94a680245b0d6c172bb95c4e810b48037b980040018d5600082b28d3a500003cd2004000deac00400008ab00b8ab29a6000026c3a80001e670020006f520020000454804c163d6d800001321d1d3a06c9c600001491d0006f4a00281825aac2ceb18159ed32c4b186533da6589),
  (0x7430c903672c29324a150bcbc4255314543d9,0x292d7030005242169006fa500080031b740010000461401a0739c57e0a74042d200df46001945ae52c6241bda9911404377b95f847961b0eafe7c1bc9a888e8197c162676c9a0000132115085a401be74002000c6d50004000117d005a39cdddfb529e200000525ae06000a4842d200df360010006369800200008bd80340739bbbf6a7402169006f9900080031b440010ddec4b48ce5b031d7cbbd6f844298e8018ec5249a0050708eacb5ae030005642967605ec0e9d8c6d142f83a32be746b86000958362885a401be34002000c6c50004c18d1ae18002520800012904c510b48037c580040018d8600086692d2802cd5a000014611cf37d),
  (0x74807f5356593549262d2322306646ac8,0x6b80c00159dd4000637e80022792ee9b00003d76004000047e805c2915b44e18d80037fb0010000463012ffa55bd9d0d80000288883a4567139f018000a486c8ada7d2ce86c408003d66005f59626b6631e31327eb3a07c9800092c09e954dd4033d2aa888687ab1ba3d7243a274078a9fadb442dc9f5c9d90b1200fe480162c4ab68d66740f9300012d05a914d0a842d200df4e001000636f800200008c3802d148a),
  (0x179305e386625930a6332c61ebd5eb29064d9,0xd016fa6612653200013935717f074d3a057f83c499340bc0acb7ae5cb5c06000aceaa42d200dfba001000638a800258a7844b96468461600900ac8000dfb6001638c12f658df6ea3185a401bf64002000c7110004412f658df6de31d7c18000916025828d8980023c80c42001111007e343c56857c9800091202b8547cd0000013d0400004d605f2600024380a9400004ea05f51846b80c00159d550b1200ff780142d200dfa20010006384800200008d8802c0d05a108d42c4803fda0050b48037e780040018e0e00082a376eb80c00159d2162401feb00252c624186a63e8b0011515f76000026a0be018000ace80001ec30020000220a00b85a73d89db600007b040080000881802244054a33af80c0005286940342a),
  (0x4bbb7f8a564f1b25495825224b5089358,0x1a10b00900a10896d4aa98b5c06000aceaa42d200d00300040018e7600096292bee85802402b200034004001638d73b209a482169006fff00080031cdc00115cebc274180006ffd0008696fcbad80006ffb0008a16fcbba06a8534a81baa15496b818002920a6a85d06702000f758017d8649acdac57a04ef283ce29a4a264000274233ce2a989a9900009b08f5613616048048c1d3630006390800258b921893b18832a85b459),
  (0x50bd4950a82e6362b8a87e6c522b78518,0x1b0334e6f90fdd43af263ad80000f8d801000342e800400008ae802ae1f017340c22d9a01be434dc6a2d98ed9b025a28feff778928e8382b6260008bf00a160480487018840022ae00fc68c280d0b0f9aa280000984080000026b02fa7e0e84a85802402bc2e55d05a56b80c00159d5485a401a02a00080031d340012c549fd85802402ac285802402b20003404c001638dac86c985a401a02200080031d2400116b20f275c06000ace80003e0e004552377485802402b241daa5309c0e440843b3ad7018002b20001a012000881a913b8000680380020da9e389),
  (0x1b9a8b42b271844c2f163f062aa183765a369,0x1a3511594213a2a8880000538400002842d15156ddbe0c00048a040c55608d27415312343d6c00000a48341ab4af93ad82162401e2c80088034ebad0538bc927601773d590ce806519b5fd4a6c0000acebe018000aa2a80000f9580100034368004000116d0050aac2f64ec3143855f867600003e4e004000d0d2001d000045a40150c4c2359c069e06746e9d94f0000288aa4a00003e46004000d0ca001000022ca00bd109fcc94a7800014900000a4800005317c0600029880000f908010003431800400008b180344427f3275b0c4e539e832),
  (0x3324b0a3897c322b56403e1f694430348,0xd01d3e844d4d2a198748b3a1f018000a50d2b428d800344d80040001103004dd95f00c0005674000028b02a9d0006899000907423774d72160d20142174001a25c0023a88f413f00c00056743a000d12a0013a88b193bd02838abe6cea8eb448e29d1a88a10b90063c680023b4a080005111df2572820001493d344dd1a920d5800000a2200001490742152fedc0000052415829589d6c305846a5ad80db8ce52989),
  (0x840ad142f41128a68d6e8c0de585d39a10de9,0x3e0d70f000525ae06000a49ae06000a1409ae42c1a4028502e800345f8004741ff7452819b5fd4a6c0000aceaa094000046ec0142ab0bd93a0143855f8665360000567463000046dc0150cb57899db6666358a8d49698a700000236600a86255b8ceca7800014455025000011b100508c2de64a53c0000a4800005240000029888580480531000046bc01a230b7993a009cc62d0659b6180018f52000b58a0b9676ca740000011a90051902e18cb6000048b80400003c8b00110b90063d2800267ed46ea29d0a9ae06000a309ae42c1a4028c2e80034528005ae30004434017a2d2a92f80c000524d7030005084d72160d20142174001a28c002d71800221600d1169741ae06000a626b90b06900a62e80034508005ae300044240144653a),
  (0x539e0f86131b24aec180afe32bac1bb9deb49,0x729e00005259b24daf9a694119e4f792410caf51a1d6c163f46b99e5759be10ab6bcbb42d9b11303fdd6cb659d416477867f561d42e4018fae000beb800a70068d700284e800a48300150b00d000346a8004000d09b000485a401a1360008001a902000ac0699100a5b802b5700542c0d00003f1e0040003cb50012162401e5a80080007eaa002b06b5c600089b8026e02e780a85824022750020001fa98008001a8f60009d4028c35f0600025b80ee0a3d02b62600089a8031080047340147c6be0c0004b501000025a808000049d805b1300044cc0142c090093b00c420011cb005f343e03000144552528578536000d192001000044c40141ef835c3c001496b81800292000014c5ae06000a0c0b5c0c00146816b90b06900a340ba000d18e0016b8c00112f0054996ba156b8180028102d70300051604d72160d201458135c600089680304765524000029e08000051204858048051205b00068c300080002256009d158dd0f80c0005115470a42c024028702d800346080046d0a),
  (0x25272f43863a33354330333832282d428,0x1ad8328550d648a08551adbe5076aad35b6152524424f9c96d87c92000292f9240005311ea296e8133ad8642bf2169596c02ece7c9d69d6d80bf2169196db0255ae1e154239d603dbc4c124d6c070ce2f465eb245b6e437fd38302c2cbc25ceb0408ac346b602feb20934d566c9d7650db32),
  (0xd76e9d6d3996339afe1d6b644b137,0x6b6000009a203fb03f93f8174a2db660b89b873f5cf54764e3adb020e5028a2cc5945135b6184993a335b07e78e2deb6ccdc9b6fb201041cefcc48edb66636dd0575a933335e5d63a291dfe2c81a00e91dfe2c83400039841a7994f3521a019d19de482c2234018c8f3542666626b6c32d688770c8960ed45b6c616dcc2161907e5139c74301a0be06b060),
  (0x4a6e483a394445218a3e602f3a262c3c8,0xd3e0003da05628d5d4347c0007ac08000ec81528364a68d0000049840b990824d6182e521fddacb0da25fa937d4d3e9b084cb90cae19f39b372ef07187f7011d00825d46824e7b1a34114511d2b37fff22c21b5e69ad8a98e240392096c844c00029263818cfdcc2ce8016e4f0b32d860cb2546208a740ed9f2d0d6071b6b448d6c3505fd455064),
  (0x613c3d484c6f87527a534f4d532f45448,0x336d8f8f9ea09f5a56cb7b163adb09b569c6da41acd8ead5a71b690d6d9b1f74e79c0e3c8da56d82abad040c2444d000013616d9b171a195b631e0c5b184f80004c85566c9575a52ec89ad354759b282f377387020a5719528000159d66c1ce9854188c7375c76cd839cc69119cc637b8eb6cc4767b4a008dc4c4d66c2893f305ab1f2516d9b275880c0316e25351d04141357501b10a0003be0435d40d3e0003de042baea0),
  (0xb764de1a0d9d2461decdd94c9ec27,0xd6db30001db023190d9ce25b6cc00076408dd04367389d0704a1a3600010210001d502084128d192d8801d30261cdcf4d6cc111f92764b6330932a96e5d9d28a096a0d60657603c90d12a5b100392040001010417603c91ad22000258b08dd75b8664d6d800012440b1cda0110696db66c75b5f2f56caf3acc0bdcee3646b6044fd5b96ee935b6606ed0038bbf2),
  (0x60bdac264fd33a872d53c72652a87,0x36003d613d16746603b36e896183a426dab46740000412040df2f4d0c0bdd9b3e4b66cd84c952bff6ceb601bce69adb63123b35c096db66669b2a57f319d3696c400e240418151a3611ec01a6b6db029446f5896db6314511bd627450aa1ac30742a8d618ee28b4),
  (0x673b3c4b484264373e202d4980b8eea08,0xd6d92d8801dd8099b810cddb25b6cc34c28dad5675b0000fe1015d435b8c0007d083aada746b6e30001ec2156d3a6b6db54c810cc9525b6dbe0300014931e6298ad833adb60612ee14cb6db092b8fbc7869d1d4df40d0d853537d06850a78527c9bbea643400004460400008b40d8a733fc539523400002520d2800042a040007420218a78ae4db105ce1134000024e0ea000026c2000109810001cf8080000262082bd23ae2b988628e83a4b620073a02000013210412dd3446fcec51),
  (0x65504e515b9f363655387534311d28258,0x6c6c0003e6040938cc30d3dfe75f0c000464191430a0c35b7c70001170419c8a8d6df1c0004541e50722a6b6d512800011304698a77adb00000a49f018000a627c3000111046aaee1c93adb630c329ec96db1862989cb33adb7c00078c0818653412db18d314c4e0d9d360001fe0a5b10038380408561fa69b039bf035c96d81c93c4c367582e4a1ac09acafd1ac62b2bf4),
  (0x591f56888534383920942e2a1c2223a08,0x1b25a220088c085042917c9d3349751adea30001cdc0236d12ea6b696822009a234b6200735008da4bf85d6db9900009cb9a5b8801e5809b74afe1775b0ccc66cbed35b36361f850c4b6199b989f52093ad849551a6d2d4400f040400008882000394804104aa9a6c03a3f83d6d80a47f07ba049251a008924a68048bf1ad8da5a8801f50200008a200038e804d345b51a09),
  (0x1217c946166bf2aaf94f8c058301994caa5f9,0x3730509f0340003f10125a8801f8808f0684b444011f817c28e1af8300012d07452c2a614998d7c18000958200004ac10000124810000128814b422009240a668968440123817c06000288aa96a2007d20200008e408000ea2010944568bc548a05f04b4688029296811005240003e7014b444011b814b620074f00896811005314b4088029c29336c77460001f280a5a22008d40a5b1003a6804c96811005114b40880294303147352d08802410296a2007c602c000119810153b212740a84a22696b604b40255274360215fe24b607485179d6ce8968440127040a889a3aa25b11004941076804a84e864b4440112810788522f92),
  (0x46c7ba250de049c7222ce7d3ead77,0xd00b16835ac645db5040984000424825b4401093e5daab6cdd3a00cf650684c803848681b698c803848d605294243314ba4d661a93adc1b2925b9660000014475ae27178d8ae11d8c148d9ecd6edee31d366d256b20cd40116d806891b48b29e13c63acc038db30215726b6c619604db07413422db66c13a45ba3fbe1fc18ea5b1003ae805740a5fa80),
  (0xa10153b66fd550acc17317510e217,0x144400001421d5b91f713b6c0375fc0fd75d3a023f5cb896c0216fe488afe9d361ac0c92265b00ff974c1c3f5e740ca03e5f4d540000026420752b592d9440000a4832426b26567401521c3e0ca7ae842dc029d031b0e5421268330bf1389e365b1b364a5fea7d4fd3a013a51a0074e94),
  (0x6a3d9863663b5a3d603230542e2b3b478,0x680004070112d220080e02896a1a2451b0a9364468d0000049c125a110049c10000096409b2fec24d012d02200a108946ae006765aa896808802a891543360a074e30dd306b09c3b9e100010d81054c1ac2689e7454940d4f49312549844c00029881ae3394a533a302ab805299605644b8a794e908000844082ab802899355912e24a53a00c52611234008a2e1f69db268353293711f110252),
  (0x8742bb378fe632811a66b9748dad7,0xd6c0d20909b691089adb02f718630ffda44c58db1f9fd3a0ab4905c89c75b054b8ef3646b60bdff252e5d26b661eed4718c3f2db6c12acc8226d97711d0756802e7a435985fd8a72375f2359b0eabd549a60c44d0a80bddf18275a8062a0400052585c9d147cae6be5ea3a0c3357c74d72da8a8b605f69199e8dca45dd71d125a81a48284c96a0),
  (0xab89d54388565fbd24db7a2c3adc7,0xd2a00008282c0c36720196d408000a4867e986982f4a73ad865c270cbe296db6c36e34398adef7d88e824128680f904a358131f938935b6000038880449c36720596d868000e1e010cf05c987d3b6c362150debbfaef9d012d41a9141fdd80f24379400008b820d7603c91a6a02bb01e49ad80001261000013440836388d4b2db4c40004e4172b7f232029),
  (0x2a452f1d2a39242b295f3e4838ba27328,0x3600cff39c9d18000026c20bf2ed60c2ed4d4cc9d004e4a6830eb08db5b336c375c92f89d065015d4d0c088fd1758d25c87349db3000039680746254b36133b660837eaa7a254eb600007290081dbba6b6d8163c8d0494a349bdd063468228a23a566ffffe56bc016d8c1ad2ed93acc0b902a359984c7e4d24),
  (0x212b29303545673a49283844659ed46c8,0xd6c09d286b60775a668d6d81d699a680544331e096c00e3ffda86675b6a8d93b09638e65b729e00005246c93bb46d05ea75b60b834a9ad52db18876607e55cbe88e896b2012068020a4b590090684c2932942fecf486800002310250a9d843e1b5f2340000243034a628000436041637d06ccb3860c4d000009040800009b080000988200010c81d403475ac9562640a2d000004f8414d69cb1685f61871),
  (0x2d43863a3335433235424122262837348,0xd6dca15489a6b6ca8944e865b812db4a780001494a7800014c449c94cf5c675b18778625edb2d815fe6de4bd3adb0585f2abb2db605bc64d8760c73ad81d4345b126b6c1634502acb46cd94aed5e53969db02531926fef3bce832876a1a02ba89b468d80544da6b360747dff712cdb0523effb89),
  (0x987fa2795424504e27353f272c3b33258,0x1b19600009b0b2be0600026e0b8a000025e0819aab6f9980009a8319e00009908465c2a931930000525b7ccc0004cc18cf00004f10a4b85d6df330001310633c00013442461ed6db46580002720ee514c4eead852aa6b6d3800013441bc53fd60000272d8c4ab93e393ad8cb8b2d35b604d11e8825b66c95bfdfa1baa75b6042eca6b6c30c465d6f5b6651d8b4449db0c84b15cf13ad81b2ca8),
  (0x3242494f424d2f424c574e6f474d54878,0x6b01516897d91ac31ab6ea179b5f26b62a3a84bb5ed8888b6c61761cfe4294b5618eb6662d00d8553de5b6db08a9d0ca0f0e511d024b399d591ad8173ae227b87f26b612896b0303178b116aadb02e466135de92f931db309a1f4bbd56a35d4764a78000149130eba377509e628e8db010eef26426ef2db6363b2e7d193f8b88e80000e230076145056986810a0000e2100400011c8100004430118),
  (0x64925aa03758363d5636287a572d3a428,0xd7c1800090408429a142e48a8d7c18000978200004bc1000012581314491535b000025a0aa2946a8a77adbe0c0004ac100000a487c0600028c235d770e49d6daa050ca7b25b6f80c0005240a2989cb33adb02c23679996d8c5cb2809dd8a75b3e0003c180428653292db03545313806775002a7cd35b7c98000930800004d104b79f7012e70000272d81b249a16633ad83b2de024d6d81be39da7ecb3364b661413f4cb9),
  (0x353db16f2e62622a36745a465d385b1f8,0x6b601761a4ec935b04a171a289a65f00c00056752d4400f5e01000023608a962ed5e55aa9d8c7a5b8801eb4023c661ca4c672319872762fce8db000022a081073545a6fa5b25a220089820a61fd10c0dce8160f66091a4a03ec1ecc126800009e2f8180009e205c67f3dd96800073580224ddabb4e3d3cd2008719861b0efce830000e67004497f29e3993461dbfa817b94b30001cc600933747428bd4e8f85030),
  (0x61a5590a98a1609a7429930482d27924361c9,0x1a000012f040003e98052d110047e04d4968110050c141392a5a11004b414b51003e88040000288b40a113b2b0580007cf00a5a22008ec0800002924b4088029c2a132d3ba1f018000a22aa5a8801f340200008e409294a0aeaf825a34401494b408802920001f2c0296888023702968110053112d02200a308cd4cdd0c7a5b8801f240223301ad9800000a4b6e80cc06e800003e28052d11004620408eddd6290001f0c023ed41388996808802ac20d35050ad0011d8bad8176a09944e80968880227020444ea968880225021aa81f6935069dd02caa8),
  (0x4515cd27326970e075128e1104e1720dbb4c9,0xdb00000910834e3f4eccd9f0da70306b08746037de031d11df9c1f6269b0665da62446662bde28e3f8b6d98c4ec7dee0a3374cdb2e2de10e80296f83f3e90960e234c055bf96c0b73a49220b135b199b66f2790eaa74621472478b6db3314f20fcef311e4dafd6f8043a5780a180dc2052580a4cc0d0000fbe0100007a480296a2007df00a60d09688802248089052c341c2ae149b8d0000048a0400004aa052d088024502b9a25a110048605f018000a22aa5a8801f5c02ca00008860238ba2ac69040be0968d1005252d02200a480007d500a5a22008820200000a1092d02200a282968110052c15ac75),
  (0xd7a0ea1476d8b282aacbe8f7e9c47,0x1adb0858048052a4011b5ec6844b6c642c0240294e0094af6342274001f51a00787d4d00d16175aa92d011005511196d3f52730764a865833b04d92a1856ce80000e081063b28340b8fa6490d10b2401da0a8a263e9924680a5272157de349a30d49d6ce686479cb000000a23ad713420332a08edb302348d9e39e7b9431d361a4ac3d0b5cc22),
  (0x6cc5d3a827a72ac6918b866f61247,0xd8332bd5ad436740540e62ab25b6c0657ab517cceb6d80278b76965b6d811295a4891e9d000aca3442c90070a026285594d00d46056eb5442e024029720093a9ceca4d859e8bece81a81e45ec4b6684abd669096760b4586db4b4eb6c31b548fa30cb6d8cdaeeb87a7a29d0013a1f4),
  (0x6252a74f743324294f5c573984373c308,0xd00008220212d2200822025c3424280003af01060a918d0000048e040001d680a5a110048e0400004810119a025a044014a152959aa5a02200ac90b2401d480eb534003760d1ba9ca664e82f5e6ace89d4e52e265a044014901859e450cea94859200e7c04114be86d4a6c0000ace82a0525ae89db03957fb31c6ceca6c0000aa2ab60000048c107fae91ecedb129bb77db69db6189aff66df59d6c007339812),
  (0x5a7b363c4a30468a82735640555312268,0xd02a0000126124e290ce0ca9225a044014900002442a16290ce0ce800f1d6cd75a5b06ca1c74cc74f3b0175acc32d46b7c18e802461d0f64683284cbde3aeeafc9a00000264225a0880264296995db97d3116d2d044013c5b342a688cbf916e268263b00001345b009387274d3af96b94766c024e1c9d34eb747351d0124c5a69b2dc44d6c6613202e27ffcfbc316c66652202e27ffcfbc31d17035305026e0),
  (0x58ddabca541b4546aa0796f1552f7,0xd6c06cd18b4d6c650911a3825b0d0125478919db0d02ed68f9729dbd61b8ab31e74f8a84476d8637197ea8225d54c7583018eb01ab2db6198872cf21a354e8007bc68d002ab160935b62a11597cbe4cb6d929a50d5e15805242ddd84a96153adb2c9fa23bb4b6db3622dd8508a753a1ca01f0346801da725024),
  (0x9b3f5e5b456a7776d15dfd57383541548,0x6e1118000567455342e4803dd0113676005b129db465a1a99da9e73aa80000531082859820aa5ce800005110232d969fe4611db601b683e2d4657ceb6c6940007a602265803d4c0a5b6c4d0b9200f44058db8b17760e8e7412d0880242080007430088a78518d04a1ab0ac025c242c90074100a1604804b8485812012681342a6c2260001445509413207c6a538450bf0900a4ca685e048052494d0bc0900a624a694357856014c4a581f1ba544b4088028891e98f24b0c6424935065675b00daf4a8425b6cd98bd2a773819d0314859200e660109628),
  (0x1e8884e341f8cc522f1a20230f188aa8cccb9,0x183329194d5deb29d0484bb43438e2962468046f8ba3a3268012eb5ff649972a56b5ff649973a12c1bb240d0222c1bb241a04ab8756fd21a04ad1400075f008b0548e337bbe4b91a085812012c4859200eba014a1ab0ac0258800012b050b024024480913a856c8201089a0000049100001290400075b00a5a11004910000121c042f61364a6f20628581201292164803ac805286ac2b009480001270485812012140665750c3b05fad18e810b2401d5c02a290b024024180a549a2623d2a111a0000024608146cd05c5fdc626810b2401d4c034a0000484121604804be04b174cdbf41638a2),
  (0x5ba433463a422b49453971323a2d363f8,0x1aa81f0c0004685e1ab38eca9000014995300002920745fc0008b0cdc641bad67407c6321c4a96aac0a3c0b983797f2d95a8715695088e04ad69375b866423a1c51f1b543694000022a092d41d1a000049843c3c2524d01575bb38c4d952780004b1000000a4dbfae53cfa741758537935256b8e9eefba2c47403e394a891a066504af02326b0611329abbd652),
  (0xf4c14dffeb154d7ad50395c724cc7,0x21648038c40121600900aca0d8b0049db60158b0009d008ad70ea6ea08c9f0f00013e19c8a63ada464f87c0005110000009d0bb69d09380e4d422233ac1c35cc897a0000013c5494db1e67d331f5da511885399632b3fa15f9d0397fb4d003dbde3c8f695337bc791ed3a06e6a1a0f860002220a1b9a8d03a2fe000478651cd4),
  (0x4d59484e4c795f4d6c542f6e5c917f6a8,0xd0c2357e9eb3a9ac1316d9b18bd9656e92c6c27d4743280ae4cce4ab51135802629ef20f5691e62c0d26566949f1ca6d51db60000116168c3f63c9aba05777b8ed8cc438f410e8c05604bd91d6c06fbe805f984d2626b36000022882899460d750ea516d9826a6bd42e2e3a2c28e838532160f0d0f86000225023e180008dc0be63694000022302000023502f3400004d843e1800088408f8600023302ee950b1200f8201d0000e35004aeab14cd77df804859200e3300420d8b0dc9),
  (0x5c913e7b842f2e391c85bc4a304b59238,0x2162401ff40268bb574d3ca7600001fec0221648039bc016a0ddaba69dd3fe402376ae8de34e842c4803fb8040001cd600858d32b4d08589007f5008a8000e6900407463192a481e1309133a03a08f1b596008bbabfa93da740b26a369442c4803f5804628000e5f0043449a9a000026c22162401fa403a800004c410001cba0080fb3b5a0000009f082760444ec03784c242ce80000026c20740ed12dce00004e40c4c7fb1fd0ce801cb8f4),
  (0x60817230232c3661531c2a6f5e2a24bb8,0xc0a40001288125a782da67e9d0042c90074780242c0240288a0c4cad42c9007468022160120149a18995ba02a251132743d3b61d274002151d84b600daffedbe99d0042c90074180210428cec942c90074080250428cec9d02ca28d03144594534000004c4121602402620ac5fad7c03000159d2a6a42b6a35135292a296cca92a2932ced0b0120132108589007ff00800039cc016aab125452499),
  (0x1f08cae5c258ac909f7de09bcc734981aec39,0x22c2086ed7fe2fa9d00da65e9a360000238810e452aaccb64b44401144d3967e423ba766db319a6226242a3ce8ac1414b50d070a28288b07a0e48d0000048a0400009060242c090090602b07a0e49b29e0000511550b02402408088589007968034a0001d42008c57156107a0e4a5342f02402928580480524000097c080001e5600a16012014612164803a7c012160120141050b00900a28282ef047199d000025d0200007948022164803a74012a42c02402860ccb475c7eca1604804b60442c4803c9c0100000a6200000a4813943499b4eb0490b824025902467477f874b36180000525ba133a3bfc3a74000025502000079080242c90074a80221601201461414b1e71d94a6040000f1f004859200e93005a42c02402842670a9c1569),
  (0x241c4b44273f23234b241c2a7581603e8,0x4f3614b19d008e6ad0f80c0005114ca443bf018000a4cadcdd93a06a3eb6ab4000005111697468f5831b89d00a84bb52d01100565a9609da24c5d6f2f6740d2aa3414a11a554d0000009b0885809009b0b44ac5494b4440111050b00480564dd5c952f016766c00004785a59bb5ff8c3a766c0e338367fdf9),
  (0x5c499b8f6fb287f47d6f4846605959468,0x1a42c900778802f101546501a0b015ec0522d00340d00007848020001ef20090b1200f79006d00341a00007838029688802228085053cffa576434342a30001e0a0093a1c15967a468000024b028c000781802968440125816e8ae0b5c3c9a151c54b40880288b4584aee00a3d1488be030001491f018000a282f825a34401493e0300014b05eafa8c91829f20c742a3e03000143044d7bbc056c3f14c549000000a382966570c7c73a9d4740ca4aee0064ad288b4d5c11ce52ab59831db0c7adac5995c30dd7b6d51db198e372b5c97779fa038c5e0588366570c375e5e147400bdde00f65d8e62),
  (0xbd2e4c39f967da9dfb04fa9369607,0xd0ab3d51937e4cc031808147322fba14fd30a91ab8e717b43bd9fa61a99c62f44f33dd485d6b8e802510e901bb14ed044d0000009e205a0a2e84635f314d1d1416fe455a038751db06111370f2a77ec17ddc740328b3eeb3d150d8c4d6d80000132132aa0fed6761018a328b6d8cd87527d40c0eb4bdb9c740062dc6eefb7c611716adb02a6c3949cc0eacb8eb600e8511e38aa045135b0035018301847024e2db63361c557e8d2820234471),
  (0x8e33592a3b5b34331b221c33a872568a8,0x68000080820000278896822009e2903de325a04a45286fe66300010a1105b5a81bedcf3a02320d41268a812973744b328c98000292046db5b4650d3a0269f989ffa44980f9d721ce742775068048eea1a047751a0d4628417753404b411004c41000009a2943560ac0262086dfb2ea72000013e1216024027c24cd08edd029485809009d085bc4d3404b411004d84943560ac026c22758cc12),
  (0x6046476bb72e2a2b3c5c36431c4b454d8,0xcdb0db597f92210111876171d0024a72c58d8bd1134011eebc31a1c7a3142c012015968dd91818cefb4f51db306354b20ca23a506fff1cc808a2e7a1c719904e72e3a01c885ca48681110b9491a00d10b9493405420d8af8feca9242c024029250ac57c7f6740071d40e7152db065c9801e243cf3b2284c1a4200020e08258f6f434840004141163dbd1a000020609284c8f6f4),
  (0x2e5f2d8a45639a3d533e7349354466468,0x148db37d7f34e8e7906c56a0c42e0475d0a0d1c2891dee868000112811cf20d8ad41884c0922350491a1141628df11f1f64d13400013e12a23651d38c7a53400013a10000052485804805254cca3a718f4eb60d7dcd85703cb402ba8917177bc2fcc88e0935fc464c83e63b6c00004d166c472397324c2d30c62f1cb7dd1a604fcaa3a023fd69ebaa4d05422eb5f84ff772a4885804805254ad6bf09feee75b616c3159999fe22),
  (0x87a5e02633a96cb2391a2106656708bc603a9,0x6800010705cf20d8ad41880c09cf20d8ad41883202e7a4836b15ec3101814bceb624d0ac200020a08952d02200a2211652ec75a465092800052650001030509280005318492d52200a4a1250000a70c1ac990e65a9d021250000a22276aa3cb0ea508000870800000a30a63105d5cdb9d2a42000214226aa3cb0ba5440000a482bdd833fbcdb9d01726891986f90e318863cee9ce8820004041412d620080829aa8f2c1692add833fbcc39da525a44010a1060b3ba834e7906c56a0c4184e7906c56a0c4010173d241b58af618830a468da1a01245c389234047f4899d93400736cdf5fcd2),
  (0x169248c251d928946527118b22e1b19e66d69,0x345da9012653b7a6cce8eed4335969db3661f8cdd6a57be7418d6e4a1ac36db2c60a21235b366dbb445bc3dba4d6c35099bbe0a9f2fcb60000014474253bd59bd67e23b0c17a09516c6c12198eb6c25ac21bd8d4c45b6d986c59ab6138b754351d0140c09320341d8d5d408e40dd152147c1532a7e85f39d8c41a00008582e7906c56a0c40e04e7906c56a0c41d0173d241b58af61881c0a2e0576733f8a99c43400010904000205024b4880205020000836030c0aece67f153388),
  (0xa0c21d16482bf066a52214caa74f7,0x6e8400014901b6c575a4eb6c140139496db6c13adaa562be9d6c3e1800088409c2ffd6d986bb15d593ad813229a6dcc40009308d5161146b6e620004884d00000511b724b0270086954cdccce815fa1ee484aa6353675b026851ad80f8d0a6b6c09173b5b000045874086da87c4ec00011211a3253fc159),
  (0x3529374538382327354a6a63bc484c4b8,0x6600bf43a5bca75806e309d1a61b17afec849359b36d9ff1dba806581a25fef959e53b00cc29827cff3a053fbd0340993fbd0685c2a6325e2435b142825cdf3203b48d6c0000486047147a3b46ac73935b559284509737ff6dbc08116c0000292e1130000a62844c00029c213207b9245edfd98eb6d530f0bf3ea8fb96db609d4e1dcc22f308e8a8136463e52819262),
  (0xdb9625298689a250a983560d153a7,0x341308001344755f76eb743404c5a610002725297ddbadd0d0131d00b3427a703bb8c4d060990b7402affdd4a8b194885ba0157feea547401ac0d04c1a026c32868018aa194681949a5e69a02a1091f9258c0acf119ae19d0037df3aab2c60297b148ce9d002c9ad09358c0ab411a8032),
  (0x6286a397ee11abbbebb3584ea33a7,0x34c66efc19773a02350e8d3600003ce044ab0a0524d3601db6f659d9631a13eec6518de9d82e3dd3570779d0038e2a1a024770b123400001fd0272b8bfab018c9a3500003f604000013a137f52f16a96800005110000f7044aa1373c3e77263204e4f72411d360c36244514bdcb465a2e08849811d800e6a4648edaecc746a0c1d07b35a4),
  (0xbca18286555a44514a63354ee0b77,0x609ca20004e40e607ede5ed3a003da4e69a06a711a7225b61f0eb8b388d544ad4774e9b0000446040639ae8ccb60092c4af6ca74000047c1145074a34250728ad3409840009e21e7a377129840009a2dd2a76529927cb8e2dea373a0153f74926aa009b6da725b2a48c0a97f397e0f4e8c13a35fb8352),
  (0x2c242d332f354b626975939a9b4b53618,0x322c7dd7a867430e8e6a35b0c97c4869ad86ce12b9a4b4c38d0ebccce062b274f75aa75f0500814a09b4ab2068f8000f740445b0551bede41a3e0003db013a16ac1546fb790d000007f60268ae5521ea8af4ecc468e500003f901000009582ac542271cb4ad44d06a000027420001ea80896f85ef2a66bbb6b8a88800009b080007a603a1b6cd3076c4cf78cc8a6e1e8de40b54d54eb1d0027957809bb1686d645ad80966e1e8de40bde266eb1),
  (0x884cc133cbe82ca311b4b6ccd12b7,0x6c3326f124021c19ce80c0d02a60d00e1ac58a3c6b60315d2a14d6d4a000002620c8aa5ad0945a01e49c00002842da08fd4228cedb7a0a56db95f334ec61db7006e2d38000052580c7ea0e4675b606c86c4712db60a486c4713a016eafa68c38077192),
  (0x76a6dfc80a1c373c795adb0adfc67,0x36d804487c3d26ce8250b519d343a485c49009e2240329497490b89201344000009a2d19282122ced9b045763305514e81da662926b6027c74309196c3146c7430919d000aca34005594d600d902b758d805b3c749d00000f6100007d4087150d0062f75091ac3096e434f8b2935b0c3ae7cc43ae772),
  (0x6521181e869f3a2b262b4a2d3342302f8,0x36db088f7acaa49c17cfd8fda3a0082ac0d022e0d04c2dc340000462052140001fb020000f9404b18d000011781000024702250000fc8100007c60219a0000009e21b356c06bbcf37dd8f4a14727408a0da7ea6865000013e10b16975b1a15b50549dbd024a7f76b3b06b38976a404c74e319768bb6fceb0c188dca12),
  (0x56bcfa866cd9218ae1b3b89823357,0x6b3386b4f12c1124a6d4533acc70ca34c10e337d34c64e43118c9698c7253213d9c63bcbbf9f8a742699741ac0003cc118da65d0d6c10e8b274ac8d6c635164e959340a83b39174de96c19896612f1119dceb6d58c000790852be6020196db6c62edb649245d3ad8b67260cd52),
  (0x2c672430313c942545455437982f2b2e8,0x35e14112ba83400020d022161201068122ba86865055d468012e2116126802e3c0316cb58c8bbb5b6e5ba61000101812085c480406047cb3211bfe6cc475c56322f1b08e000125058c84cd5400009182c63bc552611c0002420b18e99beeeacacc538a85a94e11f0000a2329c23e00014217a6525b4ec89c66e4a72a933acce1ae864b0892536cbd9),
  (0x72a1c3446d9a3342ad440c4d5e617,0x1b3609314c57359d36c0ae974d1b6c13760bc92db61d1bb05e49d002b9dd1a004905a0abb26807ce6fa84a94f5fa720eaab9d6c02ba86b607552168d6d82a90b4d6db6a84e865b712db6e53c0000a4849c94cf5a675b60b0c4bd965b6c195da4dc54d3a28290b1200f14052cf2e240),
  (0x76a6e3e82a98b48701dcfd1d6e337,0x6d81b6ed24782a9d058e9df246b00007fe02c6dbcc74ef9269b6616eabba5a65b6c31b6b784d4c69d02bf493923580fafd24e49ad81719a88665adb60a5bb571556a76c0dd8ce0d3c3de740003d604d14586918000f481062ae4aa8d230001e702ca0000090832554d6c00004c85f018000a22a80c53fd6db6fa0c0005241b693ae64eb6d818665912),
  (0x371c2736ac71572e29429165a7325d338,0xdb3062231adab3a069351ad804e93535b06a68958992f8060002b3a10b0480448442c4803c14015254bbfd9db42c4803cc8058c70176bfef754e8d800004510f1914a07b2a6749c8e13a74050a06aa1a2289147d7e91d246800012e17c180009708000024e095fa474935b9200012a1541293a7e91d25b9a000126194f0000292253c0000a624b48bed09675808ecb64a32dcd000096218f9742db2c94eb60ad1ad2ab2),
  (0xf3e25ca53f138462c18a71ac4e291489a2c9,0xd4fa109d10b024024102f80c000511550b1200f820100001178100007958024ab0aea9782f8216312014942c02402920001efc0221609008b4090b1200f290050b00900a6283321b7460001ef40221609008ac0990b00900a2302643f50b02402560a162401eec026028e2864e80540003c8c0103af343b3801027400034b964b01f1f859ecb3a00001210550000f620121609008f82251e95952e100000a4be030001490000f5e0121609008e8200000a62512b2e8c0003d68045448667548000f560161ba8f39a4e87c06000288aa023a1b5f418000a480ed19ae89d0011f64d12),
  (0xd8d0784625919567e2a25d5d5286c3d1c889,0xd006aa1acc0b9fa47491ad9829bf8a626c9ad86d899c22f766e96d99b6436327fda70f9d2a05b20508a808d0340003c98040003eb80442c4803eb8057666da803906810b0480443010c153fa8655f2a0621a0985231fd432af950311a000002510242c09009440ef19df41788925134000078b00a16012014f05cbe29d68b118cb885c0e2d10b024024d02f8060002a8aa8589007cd00800005341000023b020000f370049561a23f43a113a9426464b0200007cb00a16012014b048582402390221600900ae284d5a96aeafba9a3216324810000f920142c0240292090b048046e05a42c0120154609a25e5cb7c378b4dac70de85c9007c70082600d848959775bc2cd1d8a4000781008d5f6897972def716d9cb1),
  (0x892ab532670ca5ddc98ad68c1d3c7,0xd6cc13ddc2d994ae4d6cc63b4c175dce308b667a651c65fb5c7353431d9984cc3a58af56fa9ea3a038340e29c34c1131a614b2a94d000004d8435000044412022aa6a643a00000144400011e104edaa09c0557895d10ce80021b3104b30263c4ae476759b316b8add34d998438081c92d86d89d19fc1499),
  (0x6bd4d02d6d3329213431242c3a3934278,0x1a0000013e1216024027c36304ea1602402743088c0002b3a5400002460a16120103816ab16d4792721600900ac88581201210400020502c85802402a8c4c951dd56760a4a8edc333c7410b02402542550325475d19c00ddad1305522ed680f029d02e9b3a6b0042c46abc96c014b11aaf2740ca06aa35b0153285d35b30c4588c2d92d987a5957556ecec097fc374734eb6003eb68),
  (0x7f260458afdcc693aa9db497a32a7,0x681a90892473b844d0119ee8b90a60ab3151cf745c85305598e8046a41c902ad511340580fcb7d63768c53b0bcd35db99c0c7405ee9a01e7791a188b2e1da4e90c226863af6dd2c9dc2198a1600900acb55d907fb48971851d81a0e79ece213f7c56e3b60cc60681747c969af56474885083834000083c090b090083c0870d042c09009482914e340229168d4),
  (0x3a3a3e242f44432d272b70b4a93b573e8,0xd8632abc4986a675b0c63837fa9b2c366699e04f5e1a759ad4e1a35b363654e1a6b6cdb6db34007f096ccd9b6ef2aa51619d2c28db63d0681d9b63d0db1419b63d1b4a4a320004a4118a4b4194642c9b19600009b092100024e0a32c000131048bf09c2da9a519600009f0800009f0842c01201596963283ee7479d059830429e62232105a097195048a2088cc561b6e4f50a99c51),
  (0x66a5ab47e853ab5c694e5a4a12327,0x184696619ba5a74308b611e9a18c8e888fc92d0c6b2ae91559c645df9a97961623a094eae8d00894eae9a01221f564b0832544e5d9d1615434628458551a000024208858120121056154d0085804805316aa297eb48d44fa7274035db56740150861d592),
  (0x3d46ff264b21232952836235646a4b478,0xd6db06ba4f316d96db619b3d4ce2219d3a0c690a74e560ebe8017b1a822ca74fbb0782400bd8d214e9e560f048011275355011c4eaa4c64c000149014c4eba068b1ba26b940a93a68a3abe28d31400002560971f92093400002520842c0240298b55c485bad6952000093821a469d088a398f3a3a93d3b3f511d000004d85a82dec37254d0f299080000288e839c68f21a9e4476c0c1e2111663e1498e80166c1b6c8205e22),
  (0x4a2d4d2d362a34353e2d2d4632302a8c8,0x8d180002920d4a647275500e8a6c35800005243312dae0809d182443e1896361164a89b933a00a80ed2d6d8c1567004c4eb6c60034bc24b6d99898fc2cfbd9d0a50c5280a6b6da82da02b6c0000144741d122ddb008b55a7b275b06118a966b6c1dbded09d00c6a904194474acdffe3b06004503b774),
  (0x22342f3c5b5bce96774b74486d77a1718,0x6dac60c93831161f0c5333a0b02ddb4e835682812d90e9243400008d6020382d590e9246808a90a6c2a0c4700d8ba4d0000013e1000013381216024026702000013c8134c1816287ca3230000567410b004805716a60b86ff19f4119d30000159d00e6825ba5a707c9ea3819395e9c98603e81c674c0000567402a0c47933665768c700904c9f5e3034314760000004ec10825ba3e9ff296a3a48a42c04804e415853d9388a3d39351930000531d410b00900a70b94c0adbff1590451a300005110d23331f7317fead31),
  (0x969d92b44814ab6ae17ae646cfae7,0x1b6c00000292740293274199450ed6c1845a9d8993a0310a280eb3514501dd0096494d0096c5f8d6aa0db51a09ccc976ae03914ec0c4292a26e4ce807588b1f12d02caba89a676c6ff8ce03e9d059751a01d975340664c8bfba),
  (0x568d53768a7431e29dbb159570fb7,0x340c234228d66534228dd6c3013acd35b6036b9ad1496d8c295cd68a4e809443575340000027890b012013c4e169eb58ca5ac47793308001394d0b09201393b561e009d00c4a3b69ad8c075e51b44b6c0a54dd9b33a30a0558251a0000482040455c7e4e24d1ab280001e5e009c3672059680000288a1600900aca8e59a5259a9),
  (0x191f4b59b1722649725b555a23322b488,0x3402b61a170a3635629c280000f67004e6aa02531400004e41225a2a92000000a6200001410400004dc142c0240298a8968ba0a800004d4142c0240288a4330d633ac4a613a0000013d07537ea9adb000024902000014210d353559276d3080013a107584d6e44ceb6c00009140805d54924b64c20004c8588afa6b77d9d004fd4f5a19a36a6ab04e6b0a4c88d9d085809009e2d4d914),
  (0x148a53629170e46cbbbe9fd8aed1a8ec6e3a9,0x2a79166469153c8b2b54e806354820ca23a566fff1c1e8008316df36bb27e787c1ccce9b056314e49a6c0fb6df404b2db052adbe80967611c00024424a00010dc0431a429d395838330014201f468e931a429d3e5610d4058d214e9cac1c18800c98d411653a7dd83d7a0064c690a74f2b07af40080007bd8026dd1ec934272634853a7cac21980877a436981951d3931a429d3f9584a672634853a7cac2188087bf524b1ca74418d411653a7dd83d6e0060c690a74f2b07adc0080007ba80257854491a01d9abbd1964d003af33c65d4a5a0d818e04df1e49ab4db062f9511),
  (0xf62dbbc13837444f2b354044b333569a8,0x74d8d52083288e959bfff209402e931aa4106511d2b37ffe412805b049cae9ad9ca4a41e8d6000009509d26354820ca23a566fffc821008a1701ee49ac000012613a4c6a904194474acdfff903e01d414147a1b2f406e48a99da69d83932880bb4f3adb1995d81b2a1aa5b6db6d889969cc2312e74002b2602469b006788e61934d8c26b9c3185b4b6d80378b6551855e740c6a904194474acdffe384900142c4803daa00495d469b72852d2374d36000013a1128a018324b4c6a904194474acdffe38430012aa10f43c619),
  (0x51323c404a8842283426813d433544428,0x1a0342c4803e1a004a9d4d36c0a24da84b0d8d8fc2933ce6742420004a846a45346da800009308a748ad800041d80400002888000093c0e95186dd80000292144d233746c09a4f6b36c09b57aba27408a23228d000004b854a8589007be40095eaa41269b352e87e9cfd4b0f407aaea7a2a39ce98fc8d82ae8475b0109bf4d12103cb6c05237e9a242079),
  (0x3f363ee539528561332cb8284f2354328,0xcdb012d4632d1453a6d836f87ab9966d81354634b435339600023d80c6580008f6032400047b017cb00011ec043c8ace944be4d0b0a88293829c6871642000492074508f9a000004d419080012381000013b054a3e9c8234d50b1200f8f8011682ed8d2a28547edd8005a8b949dd2727b1a34114511d2b37fff92f07400004850115457dd815a8e6c9d0c42c4803e2a004a855a0013c97736f400004ba04349710276d82ff6617d9),
  (0xb0368c5d564c292461347c2e2422344c8,0x6800008a100a4290b0240249020001e0b0023c0a55d46848a285232ba9a0000026e090b01201370400004c60595d5088c0002b3a575e521d46fdad2a1600900aa276b19627485802402b276a3b3274aab51731224358be33b0340001f3d002a121ac5dd9d802e1ffaa7698446000159d10b00480551555a8a0497bb90d6738a4486a23067406d2374d1b7a853691badb00000a22d1d5eaa49),
  (0x8d3ba6535d314f2a2326353d3e3a3eea8,0x6800008c100920a42c0900912025e052c8a343288ad148ec8a6800001321000013e1216024027c2000027609d9153c421600900acb4951f3761a42c0900902020b511493b00321a3b099d1a90b012013c4db44e9a0c233689d66533689dd6c0f49ad34351b2189c16544434eed7bda469c0cc18cdd0859ae75818ba2edc7152db03943b708456e672c00045180632c000451806480008a300be580008a300842db19abfa4),
  (0x901f9da78421eca476290a8ae351d0b07e7d9,0xd000011c20100002410200004810100002548090b0240254808000792c008000129e011cd0ac8400097824a42c02402843a2a6fa53c0000a4cc4000968329e00005314a685e048053194f00002960a51a0ba1310002560b394f000029208e29d52100025208000052485804805247ab1fbba873100024e0a53c0000a28244522a888d90800125043d58cde6200048c1394f00002820a8edb277439880012104ca78c15add4572892276f4000024d0219575952ced81bfde48aca76d98a72aeb29d9d0008925a9291a0214964361c53496000230c03396000230c02087f17a),
  (0x7f635b5e866d6f56576a6f29923a6e9a8,0xd000005110e878165d0bc5e34e8a59e3b6e2e41b8cbb683afb78240875b304b9aa7b6a49391b4b166d86bc83ef8bdd29b69c9a3adb4b620077081caabeb44fb1b64c89e26b6db05c32aafad13ec6d932278b6c604dc540037ce2bcff08bd810eb6070f1e0d4f844c3ab11ad8130f1e0d4f844c3ab135b6c22e88966bcef09fece85e2d8d8136e391704661fa8231c9043a10b005b80d0001c84800a162401f950025300b9500a303496029aa02a760d00004124016502800021a600ec340000471804614305ac140001e4d003440a838),
  (0x262e7d5c323e205a3d1c212d6324759c8,0x3436150aead8d98ab321b75b73c3000288aa96c400e981003af35b6dba8180014905c9e61f93adb600a198096c318d53a2f9b5d3ad8148a9ae700004916d826c38e0496c66c374ab75dd674092aa340264aa9a0c48958a92db6d2d8801de081a64a9780b3a14559351a000048c16e952d8801d6082464d4dd400009082d800009b0a5b1003a41018705692),
  (0x409a212a73c2512635090bcbe673811c50519,0xd23000088828a5b22008882b065917326b9e1800144552504d832c8b994a708b9ff80014994e11f0000a4ca708f80005314a708a5be44014c45320cb22e67529c23e000144529c2296f91005110ed11d9241696000014925a0440149172ac4e83fbcea296c880238a5a22008e2db604311d84e1a9452d91004514b44401145b6c68cb8428fc7799044624516988e82e1a042921426e34000025e08000091c0c8a2e6800012d05cf0c000a63a8ca16dd200009583aea06000511076cb5d9d40c000a486a4f3bad831cda15b6d800005258d8cd216d),
  (0x252328358dc4a0718e3e2c322f292d338,0x1a0c384efa4db3ecf13a366d015759b36475c8b749d4b4440114816e952d8801d7808315203ea6ea96888022702d800009b0a5b1003ad0100000262083f0dd44a05cf0600056740007560200001321027f9204edb6e696c880223023523d5f0f2674000110816c00074e020000134407647212db6d84a426d5de6758a50cebcd35806c857f412c60a4857f413a6d810caf4d1b03e63cc96d84af5b7c199),
  (0xe787e35f58b890c3696661a22034632f8,0x4e5cf1800136100001361000013904000026080a5a0880272089ad4addd73c60004c8495c525a088026e08bc5969b1939fb000278c658000278c65800026a0a324b711004d41161b3bc4b5ba630002689875929bb94cee98c0009c98b769dbb7b4e92c65800027c28cb00004ee06324b711004f843f5879a6800009e20000274225a088027422c4484894d1d8cb00004d8519600009cc0c6496e22009b08b1fb6b5d9e7273f60004e580fb6ddacf7d4e92d044013c4db1b6d38e52849a00001344db1b69548ec3cb2dc6696e22009cb6e696c88023b026dd3291d8796746c08a33437ab652759ab6000014458000050875aacdee6cc05c88a49),
  (0x1c8f88840108a87640321009a231aa010f489,0x1ad8cc8abf37224d6c6641df968d0cb6db4090b6cc5873a7600c78132f697be7403a74a1a038eb8d246863175e5db7864d0a813b83ab30052a484b40880292519c1d598029d6d836b5584b92f2db6304f6609249f8a88e80a7f7a0d190509a9fde86800008ae0225a22008ae02b4e2266646eae78c0009f0f2e8a141426c1cfcb1ca4d000013463273f60004e8632c00013a18cb00004ec1465800026180c6496e22009d820f6b6f4e62872),
  (0x6c5b3a29312237293828685f853831218,0x68000026c212d044013613460dd48414b40440159685b51f49d00acd4952013655e48690953b0aed6b93829d01b6cbd35b60134472849684abaefd673600bfdf07b9a7452894c6a340000126125a11004984b72fd341512d02200a22454144dc942260001492114b4c88029241c6831506746025dd94366cb015b5e22df53a04dad68),
  (0x2f3b29316aa4403f5d553d2e293c42518,0x3405c858fc196c01b6ff8b52b29d001d7feb468058329ee19342a000040f01095c784e192052a4b9e18001490000206808000014c685c270c9029d0054eb844e6cf72c25468c69874c423a1cf0c000a22a8386ce3fb2ea060005243d3c17261b4e8184be13864d9495aee4b6f039d00353f4d0680785570a328c8680e2bef1cc2d9391a52813b51ae76bbd48c4),
  (0x644842232a2456ad6c24232e3746365b8,0x1a00001228112d044013a1a519a39e18001445506cd5d40c000a487e79bee8027d43ad095584bd2543b75f5674940000e0b004e5228b14d000013c632c00013c40000e09004000013a1141f0d73c1800159d0000136102a6fea4884f6c88ce802d6af4d0d85f96e64b3661e7fdb302ce8000077d0082764e9aa8046be924495263260000a48052be92449),
  (0x65545c60c08567346a4b585233362e378,0x35cfc00083202c8285c0a48141a1d0c00082e022341c3a1a1d0c00082a02020ba0e1d1a0c5000020440258ae5070e9a000004c4173c60004c410000203c02000009c824f354525b3100013e125a02200ac9968eff90d4d9d009d3000015214c4ee732b6d3a7cd7bfaf32f3b000025502d8d175af258da808ecd8049eecf9f1d6b31da080009a226276b84ada9a080009c9159eabd954e7400952c7d71268007ea8602965b47550c052ce650d803f66369),
  (0xa745ec4a14273076e9ec7811a6d37,0x35b6db0c911a8d84d1f116db6d8a4446a361347c47405c749d4d7ab91ac1ef91e90204b989a60958ca56b5d2975545a606fe9ef05584b65ae3824a5803a4ed4f09048e8e41f5d2e906817f2315a6cb90d306e462b4d97234d423918ad365c9a005c999cb0bd4f08b0a44cce585ea78475b604837fae6d4444d6d86175c7037cedf316db6153e6240a85b3af51),
  (0x586d523dea983e8ca59356efa33a7,0x300c33b4fd27406e4a68308b0e9f58d4b0e9f7410b0900830885848043204c1a8680e3af5891a00991d7ac49adb064ac6aacd596db366335728130653a68a2f6aa0d303263f592435cac118fd6491adb0d418fd64935b6c0ab3ea6d2b2db6db046bf3ebe61a75b6c00cf681964),
  (0x53454d374a4e4749215b268043921c718,0xdb000f353f2d4a804c0e3adb12d5bc9b534422db31121dd079a329e98e8268bea80c9c8d0d81df3b0a04b113134021b71cf93b1ce1ea2ca3371cf93b1ce1ea3a085848040a04a14e0d091489868000022e090b048045c198d0257290f34000004f1000009d0a1602402789dd2a1600900acb4a9346ec0000478400004e442c2402120841aed4b13a01ba29ac6300008282000080602708753a),
  (0x965b37392942431629333533353a40628,0x36500004b8400004c85cf180013210588d4f92db7a000025421124a8f45b3b0d4bb5a5b38a7600c6663f324f3a05c0ce124d6cd9b2963b9880cb6db608b544c88314eb6131adb3132a94d6db191b18435adb632dca2609db19255dec333adf2b0b951568d6d9b2171c20893756d9b2e3c5fc2cb6dcf06000567402ed6e72c69),
  (0x914e545a635c372f3a38363b3b3c31538,0x84e3c00027284e285f09009c94ce118babd4ed291800046410bbfbe9a000026c26a08b0d92325321000002889a5929ba1ecf3800013c5b1b176ed2b32ea9d0921709008882b86b18cb2c02f5da567f4d3a1a971f93c935b188b8f1ed732d8d94ac78f6b99d0d81832ea45935b60175408c9a96d8049a8f1da5f9d1d0c0008540970d3141a28a4d46ca00009082ca075d3274),
  (0x2e343b8870ad57edb875a25782436ca28,0xc66851c2f73ad8131e3d6065b304cb6ede16ba75cfc000852034828000ef10043394e6483474300021380cc288b3ccc734a4347430002128080002310242c1201188154f331cd291ba8229c508bbdbe87fe393400004d1232c00013e1465800026a0a3242f04804d410f575c678fd004539000004e840000266090b0120133049ad8b3d258fd023a0452160240262096b8ebf90a4044d119600009f0a3242f04804f84af7968dfc32698b4cab1d70db72c2d905ea8e9d232f00005658fcf3345ce5ec6356e35e64eaf2227fcc9c746a42c04804f15a3a6b849c011344658000268a3242f04804d10ebdd07af31afa62),
  (0x9d5744563b432a3638402227313c39848,0x6800009e308b00009e23a460004a84363ab26ecb9e0c000ace8176b58c0f4ecd81cb199bd44bdce8e9180012c434182564c9ac6c0e73976db4b1b609a62061ce09ce8023a82091a0124d762e8326b005a9b3a1d296c01f2d6ac72391ce80a86aa1ad808a6aa35b3190dc2969a4ad98cd11e28254c434925488519d873c1800159d0001df20086ed6e4df69),
  (0x618530a4345d653b382e38418496d26e8,0xd073c3000298ea19543673894a6c0000ace81d40c000a22233ebdd64671ebc294a34a75b6112a4306511dab37ff8e18801543861b0e74cb60192b55f60a7653c0000a22a8030d870a65b95300002926c1564ad57cc29d66c1f09a9071a5b18c65070e4cf3a360e378a926b0d81a4753e9961b334599b4c7f2a74112a4306511dab37ff8e0f801141d2834112a4306511dab37ff8e0e801b1416d8ec90d1cf3000242088a000383600444b0a76e560e0d8015360d2dfd23494748c000970843653af1d48e4),
  (0x3152395032534d5497344134343f222c8,0x6b1b061c7324ba63000278b4cf60a6b19c1b032cd93f894d27800049c103bf5b20968250e55bee69a04c40004f1119e193c4a620002689ba54cf7d33b00000132105fb1fdf553ad844a90c194476acdffe388e0041e30a39c934d80d066e66cb6db02b4aef720c53ad80978480a49a6c02eccaf365b6c0569294a319a74022c2a8d028a5e28b4),
  (0x5f563d38423c3f45c33541f9aad77c438,0x34010b00900a63a9bf3f225942c0120159694d0ff7c0d3b0c04e762eeaef9d350b6cdf108d2d0c12b6118a138de705bb44a591e94475b007408f8bccf96cc308cfd4026fdc47408952183288ed59bffc719c00a1612010310049057545d06806ec3c16b64344850699e63fce91a000048e05cf180013304c50001c61002112c29db95838c2005f09a6e8b7e4d8c9800028424a3a630002620f28479675cfa8c788a3260000a62000014c474c60004f8400002942d1e470e309ba7698ee3460000a226811f2de83b64fdae28f8200f594004cc571),
  (0x46507db95a2e3d30363c2e3a341c2a2f8,0xd2280008d820fd22a3462a280008c821b8aed34000013104559400011704890d9da253e100000292000014210000454142c0240292a24367689d6c00004e85b5261b1b8ecb4eb90c227a9db006d771cbe1fce802c36371996823550b02cf53b606b20fcdae873a199e3993126831a16dd4288658235d8d57ac53a08e4a1a1844b2bf468664c3b9324),
  (0x148a4762f120f6310e1c0dc70381e8f5a24f9,0x176b3620548bb599d69a74003fcd2e45f6951dcd2e45f69d0003eb68dd414a3c5859d126bdd08b1a429d2fcac268bdd1831a429d2fcac268b9e3000268800009a209cb6f6a7196f7422c690a74bf2b09cbdd1831a429d2fcac272e78c0009c800009c82916ded4e33a0638bcff64ac9a300d54c3b934b0c98a8f072fda7580716f71fcd934c33232ebbde765866416c98e07669d0001c9b00350a560542c2402150244b0a76e560e4d8019513d06e8a00010520105513d0),
  (0x151bc71281517c5c2a1492c542f130a066f59,0x1a018a8d46a68000002620a1602402620e8c13ad2a65215b51e49f7460c690a748fcac2b27ba3063504594e91fdd8565ee8c18d214e91f95854851925477319d0c951dbb67473c180015448576b420bd49c665c77c273a292a3b72cabb5a17d1a74042c09009620e9b3a680af493d2448baeb746aa7401141aa8d0055ca174d0094b1185b25ee8c18d214e91f958565ee8458d214e91f9585674000012612ae1254711d9),
  (0x6f3234355a5a807f8b322c2a2f372f578,0xd6c0000930b9f8001074047b4ce9a0054c1428496c0467d6a86ece8d805d8c648cb6e440004a412e4a50ed2a9d1d0c00082602cd4b18eea3474700020880b342380004986177ebd3551d0c00081e02cc0000488643645c952474700020680b342380004b191a2e4c19d0c1161b2704b194d0d938274188aee368d06678c83c49a0c235da1618cb677f5cf7914e8085812012b06c529bee8),
  (0x5d547da23d4129352f331b74b75557248,0xe7e00043d0103776b3ba5b4e8e91800123043e05b69268000043901540000484121e3b9598ca1b808000052400004b850b00900a4a86c772b319d6d987ce0faff296d80dd617721d78e740f59a3449a00af8e463cb2d3dfeefe9ad28d985e06a86e747143c680000494173f00021380b28874ea68000048c173f000212808000099090b01201321387b9a91000121074a916bb5b44edb4880009708b14a67b19b14a67a99),
  (0x1f0dd608a188f876f8b728904db752e0ec4b9,0x1bd60e37694161b4ec0e3276b30839d0000e9980131aa4106511d2b37ff8e07a00105b37d0d36354820ca23a566fff1c0ec0020366fa35b3035702e49a6d8c24bad7c1596d8cd48bad7c159d73f000203c023c0a0003a5200618147202912c29db9583a52005105054920d73f000203402000101a010001d27002000108201000040dc0142c24021040244b0a76e560e938019a6a5bf17e435cf30002430230a00010350043414b4d4b7e2fc8d395d2300024102245777844bd49b71134000013a173c60004e85d2300025e08000013705e0135622acbc3173c60004d84000080500e92800012d050b00480564f3c391db97c8e58a332135cfc000803009cf30002560908f34a3f3324ea16e3cf30002520e9c46c9fdd8bc4876c888c6273b6987e0404b1),
  (0x42342f242f3e41b9f3b85856367b3d428,0x1a36000012c66709a68d83342430496cc534243049d00353668d6cc172dc049acd868ba43f31596c6d824bace6995a74e28000ea480131aa4106511d2b37ff8e0a60010e280a1a0000454173d80011504000751c0098d52083288e959bffc70510008280a34e78c0009b0b2b1aa4106511d2b37ff8e09e001035bfd3439e18001445509d97264b3a818001490eb19aaeb19d36c0521ead0cb6c00011611cf18001393998712504ce9b6cda4ee0028934db66d19864f1eb2),
  (0x2e83bf4c312b244f274a4a33353d339e8,0xd81428d1676755000025a0804b48802068092c8c52bd52653c0000a4800012b04025a440102c040000298d0c52bdd00002520801871b892db60851e0d6ce800860de920f601f419d08a4b42200908259651a1299c9653426200027887d890bad2620002688b7270d27007595666c8ce9b6c0da2c2ed34db60692ec20225b199c26cefc67495b4b620075640080002220800010881344aa8),
  (0x64506343343d434e56ab7a4c475fad648,0x39e0c000ace81b318ccd451c476199071973aac270e4c79e0c000ace83663199a4cb88b1e1c54cd49a84751d033c0f75e1a4d1b1775ae4067796c19a9de2819d4511d09688802208081051c34e7980012f07c578509b8d39e60004b41000025a080001268125a110049a04b9a1cf0c000a63aa5a044014e172cbc569d40c000a221da99bef503000292358ec589d6d92aa0000235020d114c35b696811005314b4088029225a22008cc0824d00acc9d6d84b4440118810498623692),
  (0x5d317423922cd248eda9b55cf2de7,0xd0a8c560024a8100014922c5a901a67404664d6232db60068ac02159ba740d2aa3473c60004f1d4595534674c60004d10ed0e5b025b3a6300027229a1cb604e8c1d731a68318898890abb2cc6a562242aece834928d02284e92534000009f0896822009f0b44ac48973c1800159d5412a4c952efe67496808802b26a6ed7fdc6a9),
  (0x7159531e699a3430302e314842272c6a8,0xd0e786000508494000089e0215956c35d40c000a62a89f3b77760ea060005111aa89c44fa532493a3d59496c400ee780107828f1ac0000288e80000508496c400ee6801013d1fb2763303cb05db675b004ad3704b600c1d76b26746001593192d8c0793f0ecce8e7860005115413a575030002921f9d7dba06a8a2ceb409d55a75276c25b1003b720040f110835759),
  (0x767b58492334372a489d94fe6b5f2e8b8,0xd00000264212d044013211e256264a5a02200ac90b048046874292a5dfecf3c1800159d0b76bfef0d4ed9866d18ce0d602ee7403ec25a68d86c8a5a7596c19eca696a3e9d084140d54346428705273f48e9234000012b8100001214052d088025702cfd23a49a1cf0c000a22ad28000116c0430a927e91d25cf0c000a480000524000028c24b4088028c200008b20200000a040d04fd23a4e82525a044014213c528e564c32d25a02200aa2564e0d519352e7cdbcd8bfcec0000029212d2200831008ccf9b768cf39),
  (0x160bc56b77342cf8b82213c482315090362a9,0x6c7858f0c0ce83321f8a312cca187a22b3a031aa5906511d2837ff8e0e200121609008a40843e6eb9e0c000aceb1aa5906511d2837ff8e2320014b6200701e00205180049db36c6a964194474a0dffe38368004c6a964194474a0dffe388b80059e1f8c6bfb3a0000121042a42c12011181652487d52e10000014921609008840a5a044014900000a10a843eba000012a10043daf5aa400012611314679f27c2c74996740087c0d684fa2ffa13e16367733a0f26a3432813e4d4),
  (0x161ad896b73279cb0195984ba705c4dc6e819,0xd0e8523c928d0000025b0242c090096c0bc929a21604804b204e7860005115494a280002258092152114f352b8139e85864805250b00900a4a16012014c50b0480449014a1ab02b00a62000014304858048050e05853b69027400002550242c024028890b0480447014a1ab02b00a22228f28657412a48000029c24b4088029200000a0c083ffd8f667400002510273c3000298ea42c120110c0694858048050205250cadb25278139e18001444000028890b048044101d00000a3090b00900a7824fff63a598581201268139e943561d601494a1ab02b00a480000284200008fc08000029a0b41ffec69b3a216048049604c018479ac32d10b00900a4823256196fd4e6e885c1201238113e4f9276791ce839e1800144554b4088029c2000046e0794a28432b10973d0b0c900a4a1601201494a1ab02b00a5090b048046a050b00900a5090b00900a1822f127e0d9d0d40708f21565b408000a224b404401591fe781ba28e9),
  (0x4e563d72703941465430df8f46913f788,0x6b6d8079f0529773ccc58db186674183702c77128eb000b494d6ec3934085848042360045e8bcce919822d98748000252233524dd52165d31d0170fca8670e468608ac3f2a19c39343196cd6d114dd822d8d8da2465ce964225a31d0132797bd90d08c18d411653a7eec210d0031831a429d3e56108680118b80613291a04a30634853a7e5611218eacb978fa8c113401c08f95bcbb2262d0251831a429d3f2b08a36914727e04106a892bc4a639b653731d0000384c80050b048045101220ab0),
  (0x669d6af6cc14acaba294078e1fc47,0x6d86cf0fb4619d0664a3429a0cc8d8a25ad0664b69c113a6c54929bb3ace69769cb2a14e8070a50143434508c80a34000009582514d8f31249a1a800070c50008ca70d97bc65b4000014447346115694ec6d0a741151bd5ce8c0d7c26ad0f2966146e13568794eb602a384d542bd2db302b49f61bef239),
  (0x3d328424447c27293d282a471b2d4e608,0x600c58be63d639e7416144415070d000004520485824022902000044f0138d3174503cd000002760994770aa10800070ed000a1600900acb4d19add5eac40a93ad0fd13619d98cbb56138f7f4e804d4229d6802aec93933100013966d5daeb27406eca682a11a1796a9221601201495342f2dd6c0d0b048047845080c2c92),
  (0x6ec96f2a234d2c44f32b241c2962b0368,0x680000938204a0000847803ca839a000024a08000009e242c04804f1000084680200002742368ae7830002b3a00038b3001039b53aa67abe206ce806a5014d6c000715a0021bf2ed6c156a6a664e800038a9001084ea6827063504594e9fbb085c400ce0c690a74f95842e200400020fe00983d7ad0779ffb713e2b2444b3a019151a03c79da24d05485804805114ed9b66e8ca538452df2200a4a53845286afcac029296bb0b2044a7581729be4b452),
  (0x30538936bd2ea2342d3d7529332d371a8,0xd714056a7974d000013504294d10fbb25cf0600056745496910042ac0172544e9d9c674bb571349a674c0000567425b10038cf00142c01201544a8ddab899c523f76bbd7d14ec0c6a964194474a0dffe38ea80040c6610204e73a009b1cb91565baff78a7469d01db30b19578dce96c400e30c005841bb6ff7a40e84740d8719249a00f63bf050cb75fefb4725388d98580c00de7448af8),
  (0x492864804c2ef1255c90382b3956314a8,0x34745800118c0469551a294234aa9a000004d8442c04804d85a5553a600002b3a05400010c9007541a95bb98000431c011b66f993b01a6d73844c60c6a08b29d3f7610da8018c18d214e9f2b086d4008000430c0136b9a9275b0da65e9a0d4000085f802cb32d32f5a000000a22000042f40100000a1099f92713b61879eb085933a00565d6c4b36c111e93a64b3a36000010b5004acba74960313d274b06743a2c00088a0234928),
  (0x6755688ca52f384335292c324a2b2a2b8,0x1b9c000120816d85e967d36d3a61600900acb64b3e9b1853a700004b416d85c98878884f73b380002560b6e98c0009f09aa5b217e1b65b380002520b6e98c0009d0800001445aff8bbb5e9c61655288c33a362f46062e2a598d8a9986115bdae740117217e16654ac85f8599d06656a4c34d063d5d54986b58c0000288ad700b89cc624fe6c33a021ebb8896630d2c7859),
  (0x2799500d11ca75aa2d1d0b074e0c6940ca5d9,0x94d8000159d07a037d932a25b910049d011af05c65129d000004dc1354b6200726600218a280a96c0b9e0c000ace8000e4c4004000014449691004012004e69aeecd9990f3d2af2741518d52083288e959bffc7237000928e03b7754973c300029231aa4106511d2b37ff8e46a00100000a62500edddd0000e85d496db01e9dbbb1a33a0001a62025b1b05576af5bece8000125810000724200231a429d39583915800496910043e40142754e4634853a72b07229000d2046b0a74f95843dc01a418d411653a7eec21e90034831a429d3e5610f4801000087b802340fb75cf180013b06c5049153410b00900a309954530e38125aa90b004805653af60a6519),
  (0x3a138905129950b66138af5630944964562a9,0x1a0216012014c5aa7e256b7316ccc5a44291e6c6e66752cb8c301da77a39bdd5cc8e802a13ce389452c3ea8b32ba7d3f03051e3f7648e80cc6c867531ea05e8716c184c5ddfe8b9c54d64891d73d800116a016a0504405f868882ba2c0008b300af050f02a7e34000024780ba2c0008b1008000095a0290a0000243402f9a0000099c08aa5b1003943001114000100d80118540e9940800001494b62007282002000014e1216012014e10000806400800005020683e825b100393f001a5216012014a1f14abaa53600005674156a479a99b9aaf6dbbc27603d296009),
  (0x244e69252e762a24225b89213024212e8,0xdd143c628d48800095825147f8c53695220002520800004cc11e315a6a2d4a4dcdad36b4e92731a429d3958393b80048922bcf719d0996b4d72648af3a4674056eb1a96888023a0866d69abeba131b04331a429d395839368004890e405019d03683fa68023abd8e8951d5ec744e82d993a34160c479664),
  (0x5c6d4e39aa9223baf122a54c1b447,0x2d5d56f91e39d069651a08a11a594d000004f8442c04804f85a595a21600900ae2d554aedd0996ba7c2648c88cc6742d74984ce980000ace8198c8c7546676604cbae8aea5a74cdb4ccd3400aa6999ac68d43f442740c6165e804b58c36efc0ffd9d8630da245ae97169),
  (0x53364e61b75c36433856364a492c373c8,0x25a22008de02346a13684ed98060d4a0b33a96822009b8238ab2ea6a700004b412aca11e1c87e4a700004ac100000524000028422160120142151e1c87e4e9a885804805317c44dd8d96823dfe9540fd34900c79afc026e9e775632e226d5acb400002888176b91ac6129c6b6bc664fade74d9b0cda78b7d2d8d2d9b0cd3261c07a291ce818225943a6818c988704e32d319f698052dea9),
  (0x5da9875936314b472e3c3e306b2a2b278,0x3415194858048051842504752d02200a4896811005084943560560142114f46509d025a044014c494356056014c443bf612529b00002b3a36506f316d9c632a4dcbc1da75b1a8d84feb5b340000144495aaf8276db66db1e88cdf72ceb6063bf4a258c34d0a230432b3b6d8c3573bcd354e82a25044645524000014c442c0240298944645d03190dadeb31fea22c04e8304275fa),
  (0x724368232b43f0324e5b5373668a8eb88,0x14800025180a810001461d1544662d0200028426c51abda0400053142c01201596c51a3dd2ac9861399440bcf46740d0aa894a5417754b4088028b024b4088029880000525286ac0ac029892d02200a30a926b66e80662526f135992d02200a62e7b28e4e812d02200a1408c44375baa0c0b000001491a88d913a00634853a72b072eb000910dca6b1a429d395839748004a21b94d96808802a884b4440112a01d6a11420b2ab404b4088029c255286ac0ac029c21b331da96888022440200000a480000294242c024029423cd07cd),
  (0x39be2a39323adc68fa59939561346b7f8,0xdf762fad0a7408d2000119a01512d9100466805480004774018ccaa9621af3a0361c61926801ee93bff634b766193be2a791eb943211a2c04762e7f0002343180004686300008c300a296c880230c027832b91993553a4c0008b089473c195c8cca53847c00029329c22e7fe000525174f80011214a708f8000531290832b9199d3a4c0008e20f11d9ed0a945d3e0004514a708f80005247be277a81dab9a422e9de0005118043a4c0008c8d11d5cbee96b70292d110045b8058e02fc3690500702bfe3490500002538080000090500be68000129406952d02200a640b45c852e),
  (0x947f3b695e504e31263730295554553b8,0x6a3273d2ddc4013218c92dc440132103c608d74c60004f1d5485802402b2a3da04bc9d8662623f77ca33193a896ee2009cb08f1fbbb7d9d12ba2c0008c40b32857a7534262000278b32a22a8ea62000268bd345c9f649c04f956e7a2ce8c6fb5e69a019866239244b368bd862a565cb3c9d4dd3b4a1d16000442046ae934d9c00009b0805786668129c00009908347956be58ce8553eff463d569),
  (0x2508915c9e308b41b4e138e941e89e25c670f504a,0x9880009e2000014910b00900a4a8ec78c7cd9d000009a2e7b00022b8098c8dd0ffaf2a973100013933dafcda547b9d025b1003a510016600010948012569831f4b993400003a4f00166969100424e0052d044013c532d653fef52d4b6200749a002cc000212500200002688d56f2119f39ce696c88022060098f4afccb614e800007492002cc690a74e560e6a60014b4880212100289119ce51e93400003a470016634853a72b07351000b4b4880211f0032f4c2b856f946496e22009ca5a0880272fa4d8d214e9f95847e805d49b1a429d3f2b08fd00b1a429d395839a7800693235853a7cac211d00349b1a822ca74fdd8410f001a4d8d214e9f2b0821e002000108e801184f9bf6ce9cf18001350545232c000132811319a73c60004cc10000133048cb00004c605948bd573c1800159d745800110404000009d40bd4d5da621a42c01201592af1b6a3613444c1a325456a598cb00004d840000e8e4004634853a72b0734300092d2200844400c52ed5f03b29),
  (0xc7cd910dc2ca44f22e8cb964c51150c050589,0x1a0000268c64e7ec00098831960000988319600009d40ba4c0008f2028cb00004d9018c92dc44013a818cb00004ed01445e2a72e78c0009f0800009f0800009cc0ba2c0008ee020000135c052d044013981000009d60337d05d73c60004e8694e8b00023a8095051ea94d8c9cfd80013618cb00004d84e9300023980a32c000134c0478aa9ae98c000990e8aa1eda7884c64ea6c0009e22748cbc0001595c494e61967a63000268a1600900acb5e4a7046b23f769a3c234ed2c65800026502e9300023480a32c000132406324b711004ca0519600009ba02f89653400004d8400004c605d160004670112d044013181000009b602f17f35321d8cb00004c205d2600046501465800026280c6496e22009840a32c000136405ed02464c2c01201596947ee5fd67411fb69dd9cc6dba753129d6507e2cf4d2620002642a84788f4492),
  (0xa2737a677977616b79785dc3cb76e5a58,0x36668c980002924549ebebfe99e686afc1af7d921d6c05ca56f93cbbae2b414d1b5485b30535b2824eeb3681f6d3fba2a2b0e801560bee3966785828d7c284d6d8026e80d1625d11639d0fce40e16d80a30e80d1625d11639d0fce40e1d181bf0c435c07f56a43d0846b301505f3f2c4a054f384dd284d3630848c57c36037e2319e3377ce16c66510462be1b01bf118cf19bbe70ed0600a5c600538d002a6e03400075020020001cb8400296c400ea0400400039c58006e06a5a44010ab8010001ce240028584804149001ab80552401460d73d80011fc07f0535014228054fc35cf600047d01000047d01000044cc0125a220089980200004486005f1bab9e3000266098b70ae8b00023d809b055e0a97c),
  (0x34202a303d3f3c471c7c2f39e65e3f548,0xc014ab74fb6d9d00f58a0d01e3e4f243402a1e6c3323580847bffe8e749ad809bb153005fcb40b320108a07c476c02330335c92fa98e807ea068c4a904194476acdffe3860412bf50681077e52490d71407438880646c90000928328e000125046254820ca23b566fff1da0b9417fb93eb149a15000013a102f3a011db3952420cf4beb01d11d6ccca926595790921e22),
  (0x375d943a46273336486a3f463a282b368,0x35b0626637c3126b6a8000044843c63c5dcacb600001497c06000292000011c45031e2ee5675b0039cc6e16d2db6c03157496a2cbe75b00a3b686b60450a5d048d6c328232f09935b2ac64ee130ac954b694f0000292c649e3282f89cb9d6c32d7069ea3fe5b3045660c01491788e8000020c20b2a1a0192921d1a0071bde4934012b6e9f6db2),
  (0x3d3a3058683e654d3f515a93535f3f488,0x1a6022b3f54c16d2d80a267ea982da741a0a245f5034000079603d0a0753ea4835458850000792023550abcaa43402ae0d3f1f4dc8d000002220ea5549547647c2268004cd9b2a1a156098a98d9b2a1a156098eb6605cd8d1f83ac4b3135b2a03c5125afabc7598a2d80000292f80c0005240a05125afabc7598a3ad8016d28b39be5c1d38b6db012b45ae4e18b78d31c8e8e5073fa0431f90d6c0cdbc720fdbf888),
  (0x46c9b357ef5e2246eecbd6eeddb27,0x1a025a91a34004ac3c2c24d02a0d9aeb8cca920cb149155d3ad8044ca52bed74b606523294afb5d3a3e0003e419c941a012392868096a368d6c294878785449ad8000009b0ea76e85c632d8d0b553cb06c94ec1582f6326739d360067ea982ca580db274d6eb9de75b0dfd44eb64),
  (0x48dd92356c9f567905cb48321fa27,0x1a00b16ff505811a36d42f276001253e4e99d00eaeca1a01c770d923694048ee1b24d6c3522df35e22cb600000144756ecdc6f869d8c1631adad4379d6d8087b560c15696c036114661d1e7403253b73499346c311df264120a5b60db1dc0265149ef3a1f0001e9033a28340247450),
  (0x86445d69654438253822243c4d241e228,0x1a70a00010e81000040d013e0003e501b86800008940ac504bc68000088c0800009482e50f34000080e02a800009d08946e154800080a03404000a4b3cdaddd000001ed80a8451adb010f0f2f2019d00041f0d6d80877871c10ce800eaba9a00b16f750381d151b6a1693b00003cd013253f8e191253e2799d004b2a340075654),
  (0x449d92e76addc989152bd7f45bf67,0x68021afa9a054a1ca6b011f0f528e99d00c605d0c4b6d80788a4ef42ce8c32ad4028d666c63b88b1249adb6db66ed8f027432db66d12eff7dd6929db009726f0cd3ee08e8d9403fa3599b224005810c9accd9ce721a9874b6d8c612599094c271423b482806a4289037e147829f0001f380b6d2993d1520),
  (0x181e3185564f452e2b1d332a2e202b2f8,0x1a02261a04854c68e51c5d150b34000009d08000026a092800009d82ae55ad9310001361055f68cdeec4c40004c842dcd08c99840009e216b128c4eb600fb0b7f5b3014b0b7f74013ba9adb60162179eb4014ed11c9d823c431ba6741a966534034cc2e2d6c03e5767809),
  (0x4d49ab9c315a478c8d0b5712249d7,0xd314074283484000404104b7e7c890d3064e5f9f2246b6a02819cb31935b131000134413e5328c74a5b0366c65db8e15b39d01c3399930a4d004bd1267bcb8d0458028ea24cf7971a08e80b323a0d06cc8e86808ba7698f32358070741ef52935b6c087a049766edcb3663f5680880e69223a02aea0),
  (0x2d9b5e3840264540292e38363b30303a8,0x68193199b8935b2a8312a5906511da837ffc7f6021c36128596d81404000a4aacf05bd97d3ad80f0954d57a5b6d80b0a41bf69f3ae281f65068208001050495d943408200040c1aeca343283bf569a0a9bb36f896011f5b8e39d54e9b00291903165b605592396857a7401070a86c935815b9f2facb601d6b849d1529),
  (0x5878361c273b313f232b48995e3b3d308,0x1ac9c00012c409efd349e65800012441b1400087c0adfdf52ad538072feb24b01ce815f1468045e2674d6ccd91d11e6f25b6832aec32d9db18215fefca3ed3a01155943414a5ada346800012610061d2612685536254b20ca23b506fff8f0e0105069130cb6c50200029209a577bd5f69d6cc05843b64ba5b6c0d07d5a06ff9d00990bd1048),
  (0xf1663c049bd6d552e8ea75afab6e7,0x680001221042380004b415c3569ad96800043d01541b6dcfe76a7633311302c617c6bcec022b02c617c07ce8295455c68211c00024c308e000123056a54d0a822c553d52442c01201544b6d3c3274090d9442580cbd76959cbd4e80b00a3402ef13ba6861623ce64b6c63647254897d9d6504500020280a35aa1a34000091084100020180dc73a824),
  (0x28353863522a3d3e4c515aa498d3cff38,0x68ca7150e868064a2f82532346090ef00bda935b0000228862035bf5810ab96db1b1b73f9125032d423a01be4b24868361f19c86fd5235860746e80f74e4d6d8661f1a5f7f92022d8d8c91ded0d3234ab98eae0b6828160521bbce9241a000105404000215808000080900ec29e0e967321a2290800082602142c100021480a2b074b3991a00004b848c00041101211c000243031400084e028d050dee12934000095090800081e022a000048206080010940575b575f2e3949848c00040d01253847c00029308e00012f062800108c0569d7926186011),
  (0x5152424b2e373a3f393d2223323ca01d8,0xd6000012210445c68d126b6000012c402829b6665b6cd0f32454e7194edb0185f91af92ad211d61b3e412da35b0622e17bd126b60a8b0d4dad65b6c067aa15c585a75b0070895e33a5b6c049f5d6c6939d01826743401826746980c97851849acc314b1d81eb658d8c4a904194476acdffe3ae40163c594aa2eed3a02aea0),
  (0x1b2222295252292a2f384eb2d73f474e8,0x1a13ba8340247750d00faeea349409c4a69b3800013c403f42574494e00004d1d012559416b348bf4d0099d0131f90c93404c3671d99618897696128d4e96140003c240103c941a4b51003c1c01f14000104814b488021f0242c7e2a48692d4400f0500400011d04000103811152d2200874094dd1e9bd48d06a2ca7acd8cfc9a00669be2393ea988b6c03bc8ec9ee6a0b131),
  (0xecb314fab2feda809d733bf51f647,0x6d80969100435014841de95c160e23a11409ae2a1a000047844b444011e115c546825a0880278b54df974d04e0002120813403dc494e00020e0853403dc49d6c00011c409691004290121e1400126b600003cbc0106cd619a65b6c3234b14873fd3a3658aef4358d84b15de8d6366b8d22649ad2d22008682541e1b0e8ccb6c00000a482a5fdf224a75b036b84afaded2db00008382d820d852109ce79),
  (0x34a228306a3a361e29685d8922373a378,0x6c1a59575c0ecedb69c98952c83288ed41bfff21f0205ff0fde253ad800779e9a1500ea4c725b000086408000029207fb65aaceb0609a88138c658305758b00b94e8003f51a04a134fd4d0000013c496822009e258b4ba8340a5a02200acb4ada82a4e59d3000015613600007a38020494fd5767405d6fb4d1b62a511b94259b307d87c3d26ceb6c018e9fb432),
  (0x375ea882298229464f3f5e4f503a23358,0x3df4010292da64e854949681100511114fa87508980005261130000a628452d32200a4883b13a693ad800042f0130000f7700464439e924925bd5c05c674412da200856030800085602273ce2921a8ccb3bcce800004130104f9ef5480008220204d5849727400004620401594692825a8801ed20084512b29ad84e00004f115a10d6b61b380001344d724a2276d80b12a9a0719d00baeae9ad804d88dd592),
  (0x5e61312d531c242859306bac77d6a6a28,0x1a1a825a44010aa0121450ed5110d4b4880214c02553b1327660a1460e933a00185e43929691004268045ec014d33a059551a3022caa9a306b17ef5b068000108a013cdb51ac9d80325454519db4152d220080100808148b7d41a00010ac052d220087e02000087e02682ae7cf96b21a000022580ac55c2891e0971141723400004490100001290400004aa052d088025208371523f1df2cc4d354b4088028608c50000253022c79aa764297ca8a1180a5a02200ac80000511d2557f56c42846d971),
  (0x3e4d4b3f43505237215d588623202f248,0x68c6277e11b11bc9ac3307627450b7e3a22c331d2a27450b7e3a23a00e3df8bf012f23409b94ce07573c626b3006326dd75810dc51660ca9bf1171265e7a8e3a10400081c0dc34b141371a0000129044b4220094825cd04b408802942d6948778a9681100518400001444000028c3a7467b47ab16524e81c510d6804b562cb09d2c076219),
  (0x46855ae66898417879c5c83b64cc7,0xd032d7351a0099cd4d600ff17675b068ae50c24ec3012ae48319d013419a34007cebd39935b182ed83aa3b2a5b1852ac1d51d953a01c3a86818a458ed012468000012105956233c8c5d26802a5ae103257fcb6194800045412b468c687ff0623ad8602bbbc757c0422d9b02855dde3abe0211),
  (0x72dd8cc7905f2b90a59b06c91cb67,0xccdb4395771f4ce8c336b7aa3b92ccc6878aeecce98000021780a1b1f1a6b6ccc26bfc21096db1b18f493f470674000089c082bba8d014a243ba9a06a000026c24facb5a0fd25b9899e2c98a533393ad802e734625860467ab72b2ce8003759a6b636135ce68a4b636652b9cd149),
  (0x538d5a762c5a4c2a362d3e36332d3a538,0xd000022980b4281051171a000045101000024b02000025f029156a14d000001370494e51221eeea6a080000531000002943a04ed4c49d02f1096fd9db0000080b00a92946b77a74000004f84020a26e4b42f1097d99db0292946a5fa740010511325bd0a84e7884ba4cec1b5bc9e4eed3b05a6b490b0a7432945b9ee9ac351cb3d2e8496b000000a223d2a777f59),
  (0x3b4037d6eea866835a454337414044488,0x1ad801e12c889f4b6011d30d2a6fe6e74001c259113a96b6d2d110046415598d52083288e959bffc743c00834b84b222753b600008b8296808802b2cc4a904194476acdffe3a1a00412a61a54dfcbced998952083288ed59bffc742c008289adebfe2abce84b411004e84a522410bac8c9a12d04401361000004d8754cfeb614d4a5a02200acea582f8f888b9c00873829227f7988e8302761ab09f0672cc2cbcd2831273ac6021c3917c51a4d6180de91a9232f2d861cfcb80969fa39d541441000205c03b0),
  (0x1b2c4f502925353227303681283a6b5f8,0x14cfd877412f28271535b0261000278ab40c8d6c349840009a3ae46a04c34a9e6d3675b06c8f69ad80857f85512db014aff0aa275b013223a6b600bebb6496301f1eb7a7633a90a4b4440114814100020fc03a3c7d0d00ad1e3e8d03146832ae15934096811005112a4a5c270d8369520001122012bd0debc06079),
  (0x98a982e8b4f73ba919dde4abe1a87,0x4e00011b8151e0682a4e8047bc2649a002a6ae8e64ab249d0d694e800008bc0945b15734000004e412572868ba54dc100000a63a00000a508099d3b18201d033b4df276c00004328053c4033c674000004c41008731a8bb00e819da761380969100427c0117880426ce80021ba6b601ba769904e8000010990045cd4d001e7ec3a),
  (0xa8231e243340306925243325332b72478,0x1193000052400002920000053112d02200a6228ee2ba01e28deadc9e8c9d007846bad83047b925e93a00002268082bba9a02a65121dd5490000050852d02200a4940775d0001bc3d68671a2e4ed800ee043859d0001bacd6866474e34009cda4bc87633a000023b024b411004e86975ae6a6809c000239023ee6a),
  (0x6a707778792759666eda87d2552716578,0x35b6c4b7dfb8655cc7588dfc108d6db61d8befdc32ae63ac46fe084d6db6c098d7a76377e233d84988285b7ad98733aa7963e32b3f9f88ae143b6d826645dc0fb0369aaabf92244e1d62c028301a4b51003d62004b100a4c0d270152d22008738027380a18367051e05fe052080010250053b0d000046501000044680400011fa0125a220088d00a080010230076340000463017152d044013a81485a8522e6800008c202000026a0a5a0880273020000267020000273024a5d4c74aa5a02200ac8e0cd5a2200a409a28f6eec64c0001445509409ee2a),
  (0x74957356cee6cea2bdfc9a4857417,0x8ab31de7ce6a447522825a81a06504658906b3613c11962435b32828232c48d6d8363c20302c9adb6cc3b6ebed491672dbd6cc6b93639b1910476db04d92496066180c63ac03a70283235b30eddafc1e35269b360d9bac121f05cb366db256e4d715439a11d01dd1a06b0791ef5641adb0a75073f08b90),
  (0x7efa84f348a465a2fe73a868d7b07,0x341b099e1cb8585268362dd6e2fc6ce5b6686e2598fcf748b823b00f38729e02b0b0794743eca0d008dd943400007b82394e0eca34d40001ea080000254219b3e9adb6000004d117649d92db6db1b61de61d33a4b51003f84055c1d926806ce4d61c97a5b60ce775b0240c2e74006c7f468024ab7ff24d0098e3baf32),
  (0xe238a678a72d3d4f365334396a278f358,0x4d112d2200824080001290740003c3010000026c2000026608a9acd1386614e136ca533a34b42200928296a2007fc084b411004f124ed8fa689691004060400009182c03f323c96968440121052d4400fd81192d04401394c4fd1289d6d8366c9ba6b6db61d6238464b068000026889575cfecec005fef7069d3a04b51003e20408764cd3580095f98284b6d81f2552f3833a000040414b51003d60409591468d40d78f4d0000214296a20079c08000026880ecbb725b00e709b62c59),
  (0x1f10c864a2712472452312096222e9194f1b9,0x6b6074690f014d49adb509b9e6218c5cb6681663b64da2908edb008cbe6d1f7b2663adb60b96a431dbc21116db0a45a90c76f084475b00298583e691adb009dfe2a80e9e4d1b00b4d27450b288b6c09a9546841ec8c47496a20079e021e0ae06a61427c1a00008440896910042204f0d096844012f05e29634944b488020d0200004b410000f1c0472b8ad14ea6a5a08802788000105814b42200958296a20078a0212d044013a14b411004d41497f2ba),
  (0x314f322e34383f7b5a975ea07a5c66548,0x1a150286ce692a04000524196147363b3a0c2c361b1d92e572180cf53a68505b784481a01cb47edefa41a04866629d340443425a1100484108a769cd3823926944682504d673a817714c2f389a000004f125a08802788b7216096ba8757048b598a58c6612ec99e6f9acb19c00009ca696c22009c8968bc9d7c257c393b2b1d096844012c4c2bf473da60cf8629135b608f7f1e726e40071358b6db04d8382e9a558d567716d1d1ca028ad8ee83eb50388),
  (0x42ed24e9ec533464a15b16c712a87,0x1ab141f30d11400008c82131a128154a9ada62000278812c26dd6d3100013446adc93d49c04d954c88cceb605bf569ad8109051f225b604955c89cceb631121d46b6631e2934d36313d342096d81d628cb11b3a0908a1acc224228d6634e2874),
  (0x8847302d352236323d2732375b4e451c8,0x3400002460ea000026c200010f0401f96eb400001321027f9604ec007abee3ace8c01d5e784b0c1d2135e1b33a001db9a5436856ea4b025a19bac5d4ad96cd8c264a9370c675981160546b306b8fc9a49a1501e1b3900cb65020002920cd4bfc0ebd4e800010440f09c32fca5b6ccd8cc34c17a4f9d0196a0),
  (0xb78901f307a251d4cd5383ca186b7,0x6b6c150c213db9ce4771d62db30aa106459d79fd2291fb47528297034190af06809b868121571a00003dd015298a59ad84e0003db01d49d6cad84e0003d901d00000a22d567b76601bae47264eb6c01041b5b6d8c1e9d92d13a00280a69b003f2ed618172761044e800004941a50000804081e0fd4),
  (0xeb719b94cf1c235eed9a156a20627,0x1ad80000990be0300014455018a7badb6df418000a482ed4ed089d6db030cb8d25b3308314c52a19d3602ba5d346d80ecfeede8cb6c1d2a7f76f467400a9df4680e0b0de164d000df09a9869a54ad70339569e75b007ea1ad81d56a3a35b60ab51d35b6a9b13a198fa4b6e53c0000a49b12725341a59),
  (0x65759bb52bdc3e54c5a4380fe9ec7,0x6b0130c4ab665b9a00012c461f2ed26de1a9d6c170be43265b605dbb495102a74163aa1c91ad8123aa1c935b036df356facb6c6172feec70e69d02c1e89923580fb07a2649ad81719fc7265adb30a5bb576942a76c0bd8ce0d9029e740003c780468a38688c00078d008c53649a8d19518000f160100001210524d4),
  (0x31542e1c27385c32803a2e29429165a78,0xc07c833659cce8096888022a081087c8d6c026a7ee693a069551ad804695535b0095a2562a4b600007bd009aa94952f0167602ed7fe2b69da5a8801ea80800011c4082ed7fe2b29d0026e938b9a34a99d27173469d050a0a5a8688a9141f60f41c91a00004b85f0600025c2000024e08583d0724d6e480004a84a8944ea0f41c96e68000498529e000052529e000053112d23103cd9),
  (0xb281b84c279489a2c1bb624ea33d0c0462c9,0x4f46dd000009140aa0001e0c0296888023502250f480a90c080000525f018000a4800078100a5a22008cc0800002988a2405d180007fe025424515ae90001fe8085ea8c4793a1f018000a22a808eddd7d0600029203b504e2274004843024b6cc1888cd538ce896844012505f018000a22aa5a8801f98080002250209445683f548c17c12d1a200a4a5a04401490000fc4052d11004460425a044014c52d02200a70a4cd34dd180007de0296888022102325a044014450265a352d088025c296a2007da02c02a1eda4e81509407c9d12cf15309d0000d2ea12),
  (0x222236373b30344da77a589cb0b6557d8,0x34022b628d017889d343502486cda92a22352345ce733b304db28546b3a7401e1b0e82cb618b2854b33a74b815ec0a26d857c481a0001e54020000ff2014b51003ca804b68fa9d7483425a220088a020a0ae00f2a8e4b110d130a13aa50a2c24721a88d000004a2044b422009440b3d9a8b3194a941c4d00001fc40296811005184cb629578aef5451d85092294d8000159d0aa90001fbc03a93d7383be20ddfd41d2c6af0ec2299f1d0ab72c9a348000f0e01d763565c4307c3973a4d1),
  (0x13213b432e4330c8233039212437411c8,0xd02c1a0d15d30d18a000008d8331a000012104653a85340d44e8649ad00000a226b92d613b00a5554bf3349d000122194e8000910cc80009109f3a00024421edf53a965a007730d35b605d9a084b66c196136cff33a0123ba8d01ce2534d6c18a70d9c025b636d8bd1a2e7659d046c50),
  (0x5369fbd7cf1eb37932bf0993ed247,0x1adb04b1974d6db53e0003f410e113444b6f5b09c8a5a57acedb065ae320a25a75b6c0b57cb8a032db6c144be5c5019d000078602064506b30398670890d66c096987c48c8d66ccdc37657ce854e4d6db6a321dac30ec234045b6c000014447a37d60e10e6cde639b01abae256c003c6a3adb605024af8ab96f98b6d99b1355d712b60042251d00d3af40),
  (0x6ae993a590ddac64fd0d06f164ac7,0xd98d28a59998cedb00571694d453ad981420ed496cd817629666833a005083b025b7accdcdc52cccb6761b675c6408674e8cc26cd07a68cd8b10c5925b366321c9510456740e687d1a63e0003d2058d5343e9ac60c6e0811e4b6cd9b6d963f04aa33ac7c00078c086b2850d6c0d9632e8),
  (0x1b2424346230364748502d4f335c76a58,0xd037251a60cc3929a602fab75b06c41a9a5913a0a58c4831a98e6b400490286801c8102b24680488cd696b49ad818d5ae1016bd3cb63462a1cc54aa0f4476c3092fa8d0970f7c0c74642a520f41a00007f2023850520f434f4504c520f469800012b04a289002b48b26b66253e0003c301a525ed9f2023a5b3000005313e0003c101d00000a309dae25725df9),
  (0x46b972e8f52ac6496291d50b1cb27,0x1a0121dbeb6037d8b18c9d0c12075124b0bf1a06a899d300008340b128b8a9ac39a00041604cdb032358d73400082409adc8d409db66d81ebf91d7b3a758058f7d34da640004910c71f5d7e4b6990001290dd23ebafc9d00dd946b6188aeca6b61b2c5dcd6d999ab96d44c276c092543ebd9),
  (0x42a163971a1b79911a8ccfb230c37,0x1ad81bb28d6d8175d94d6db058bb9adeb6c296da8984edb05692a5adace814b189063531cf580090cb3468026be730dcc9a04e4a58c4835353238979c22094d2d9b68256333df35479d9b01b320a6aa3344740000f76012a1426fda1a0214585224f0363591a00000978200001248111513c0d8d64d035651134fd1818d2a2200001421d12ec04ca8b9cecc069c87b7fc9111),
  (0x58525a3331b15540622e361e2a3335348,0xdb9c00012705826db49249d94f0000288aa0021baeb6dca9800014900eced3249d6cc3104c9825b6050a166499d6c00009382156254b20ca23b506fff1d058008c374d6dd08000928203b53979275b6daa112051c84b6db844c0002921031a023f59d6c0a076104b6c0d51a06c859d3092ea35b331b25d4d6db30bd121b5b58cd85b4bd89cc63125237d99),
  (0x7293234036312b672a2967ca9592353c8,0x1a6c00011540794000012504f138a69b25000045301000013a10000048c107f15ad49fe8693b33d6225eb090133b3032bd95df54e9b601d8b004b5011d8b004e9b000044701000004b10be474d00dd8aca49fe4964b7b3a30a6853e0003e5804420f93a3400009040c23800048204000049604f8000f920111f2412d64d94f0000298ea000087a023298a5aac18f4696c9530000288a880010ec05a6fa18e197a2f3e374f4b77c511d602e4c0d91cf72),
  (0x78fd56463e9144546d1359ca78a97,0x699986ba2a8e1196666176d9691e3e9d0114d153734000004f8465000013b06deab4a835a5a9abb3a600002b209d3000015467ada9204ecb6a47133800013c45b6a4293a0012c608d52c608dd052ca6534d9ea03118335b300000a221a28071e4a23d8618f675b0634853a59583c4c01111bac2446f6186fd9),
  (0x12c441e41e0b8460a42c0c04d2cc5ac8c390c08ba,0xd8c00004f1374687d7ba09c00009a2d09eb58c000112201000004910134dc94089d000a45340357e7dbfad000000511d7216725fa5575a1b3a30ce930825819a5492b233b08b00009d0d2801014d0d66c68d04514474acdfff1e760080000902020f9ef5b84d80004c8435f67f7fc4d26c68d04514474acdfff907a014a6c68d04514474acdfff907a018cd8d1a08a288e959bfff20f40309b1a34114511d2b37ffe41e8066c68d04514474accfff907a0174d8d1a08a288e959bfff20f4029b1a34114511d2b37ffc79b8022151336d3685731d6d980eb9c40896d8095206bcce87063468228a23a566fff8f31004080034),
  (0x363e504f5b594e364d6c54547b9832508,0x1a13a8b599a1c86b0317516b334391ad980ec74b2696e64189a02a14244e156b5a4a8b36332f1e7514ecc9dfa8b8eb6ccc36a4b791ca51d638b0168b00f4e18705d591d310143080b30340000f2f00728144dc1a000079680200010c60146052e1a00003d6c01420a5c0a31a228000217c0268af0a59a35654d0002174033800013e127db2a888000050853400085b00ece00004e84f567b76cc0f5c8e4c9d3630000132131e87d7a),
  (0x765450494d85392455564146263a593f8,0xd6c00004b85a5a8801ef026a417c534cdc600011f04131fb56b371800047413148fdab7591800046c10421429ad91800046410489a5ac0003ca04d112c29dacac1e502acfff24edb06c47e78b6674ca00c8a3589200012210db7a45a49ac39200012c45c76463196660da5bb5afe5ca7301becc911e494b11d661bc5da35b01b2002a1764d180003cc1185ce434b4a96303ad5d23a65c39),
  (0xa5054b878d21363a651cdcec622e7,0x96808802b268c950d8d676db0365daab2dad3a06c6a2324d60c638f14c132c18c7a4b1806a29d6cdb6b903f24d66d9b12e3a9f3ccb0366dbb3cea69d8850b869a2a634a5062866b1acc80004d844b57ab5800000a233200013211aacbee618dd7289d27426400026896139eb06225c93ec9),
  (0x89cac684e2d8909e232d1b8b8342787c7c969,0x680000462040001f7809ac08952d83288ed41bffe3ef01225853b59583ef01828549ad000045e040001f680800001446044a96c194476a0dfff1f680912c29dacac1f680aa9c5493b618614037c33a000008ac080bf994496ca20002290210b09fcd2d9d09401914d6c26400027889cef775a171e6527360000884081012a02dd59d6c00008f820001ee808129e2ed35b39a00023a081d9f67ec4b6d81caa46526752292d110046412c3a8699a43a8d2572813b03b1093400004f1000009d0896822009d08d8ee711b2),
  (0x8157501430844459511e345a5223393c8,0xd800078f00e82546348cd8c649a1c8d8ec28443d0e79f70d8850d1d160525a8801e2c024c0d01e0d885120a1370d000045e04000088e024b4440111c04b8d25a088027e0bc54cd0ca968110050c10c50b956825a02200aa22a1276b6ca2dbc99b82344a2ba09d804b4088028c342fdb652740968110051115085f1a1e9da2613ad9b06d7fac112d9836ed2aa1f799),
  (0x6911ed693b9e3cbef98bea6cdcbb7,0xc35d831044039d00003c1a00406450d6c1c56d88fea246b6e5000004941b11fd449aab6604adb84d70eb2a4b66129e00005316ebb471aeda75b185e934adb14b630b8ce0de300e75b46580002688bc02f306696c065c64bfac20f3a0053d8a8b64d1b075b3f71a774b6db1b70770a0e9e79a88eb616783fd4c8d6c0ca9e0ff5326b63179666452d2),
  (0x7edda3d6c9943bc4cd9d66b5efb57,0xd0d82ef099d651a5b0a57099d651a74d858292ec99340c277099d63aa5b14ce133ac754eb606d2851adf2829429aab64ac1b62696a92dca7800014c58375b4d089d6db0b12aa825b6c2c952e94675b8cb00004d10586bbc92db065929b6caceb667c0007ac0b683aceb4d6cd08000f4816cf90454225ad9851a0956d9),
  (0x324b45302e73883745a6ddbc45754e228,0xd063d6162a0eb46300000a236da7624e6db199b4c94dd2367405421a1fa4b09cf1296f19d6d2d044013216cc355a30ac2fb65b000013c5b30d2d02200a4a4cb3337f053a300e004c1ad4b6603789864b4636f3ad8000231034a96a2007dd0098a000012905232aa6ead800022f02000026c296a2007db008000098820000127045fc1ebe018000acea5a22008b4080007d90080000990833fd06276db6d8e95eb03b7b3a25a22008a40b000013441764ad12db6db6db82a5809939a7404ada74),
  (0x7940474c4a4d7157b5addd699e9f46508,0x3696a2007878020688cbf872e8aaa63a48cbf86ff0d5063b018727252b68b7147586065b4cc53bc9d08b0d82956998a7793a11d12d110045901320a986896844012f810000f318017c28634f818000988222942826e69f0300013e1000013e100001318125a0880263022de2be018000aceea4af9980009d0a5a02200a908a6a80bba9d30000154674c00005717d0c0004d86744b7044015c443da022c9d9b000044d016cdb6996225ceccdf0700013c668000278e92d011005646b4045139f00c0005676680002720be660002688d680892766db6cc331fab7799d28a4b411004d41165d4),
  (0x5abe73148a59407e95a30c4c1c447,0xd829a1958a4e9b011534fd4d360ca000027c362d2eb4a84cb6a0a92e4a8a89b3a92544d699d80bb5715e6a74db636e0a2320c4b6d8db7b8a6c442ce9b16f79d34d819622a9e4b6314b1154f2740a58c4831a98ee740049028d004db335a24d0194b8e795cb2d8d2a132ed697e269),
  (0xa941ca25eb9c2a973a8ba64ad0b17,0x187d0600029206fb91c993adb1800009a263d0faf5b6cc6245b496c9d3600a45346c60f3edfd6c66eb90b393b6317a5492b233a1ca0da80a6825000009d08589d5af8060002b3a01680112740000288b0063f4174b3b6c016db88f554e8309b0cc7e25b14b0cc7e2740b4cce9a607e8656292),
  (0x363037352133383668b7ab53576fb4cb8,0x36c0c925375d19d6d81c71a924d60192cdab4365b062fe3c6ffe9d025331a6b606c8656212d6c0db2533ac19db04c1563f6ca74052c62418d4c77ca002432cd3426a58c4831353228934a96d1890637a64510f3c5e4094d4b1890626a64649a54b68c4831bd3232533c5e409d00003e78055052aa29a1a00003d6e00404142a29a369400004510128a90a4f35642b268f80c000531d49900022780ce00004d849f7ef8434e97c060002888000051126400089a03b3800013213e5c5bc272f9),
  (0xb41e0d46f30cbf15c5228e780dc751682e0b056a,0x6c0bc3ab8d674001014d15012bebe7bd525f018000a4800000298d2be7bdd3600007c38029b1a34114511d2b37ffc7b9c008f109bb825b300007c28029b1a34114511d2b37ffc7b940094109bb82747c06000288aa2ba4a9097d0600029209654928033a6c26c68d04514474acdfff1edf002405de7324ca929b1a34114511d2b37fff23c80d23363468228a23a566fffe47901a426c68d04514474acdfffc8f20349b1a34114511d2b35fff23c8080003df4014d8d1a08a288e959bffe3dba0041559836e6de7495b28a0d87ea6800009e2da32c000133041b6274ea68b7a00001310425b4d649d80494d069675bd41385cd35b8cb00004d10486cc412),
  (0x1c8b8c09c160c856242e25188381ac48582b9,0x34d980930555425b02850c49cceaa0096822009d092c4bf9cd5263260000a48025a088026c2000014c685fce6e800bb451496cd82136f1fb3a001da1e0483d61703674000044d804314a1487c9d347c06000298ea990002264026537d607bb6cbe0300014440000288ea64000897008000028427bf71ae97a76039778d507be7403eb6e607fa5b60000f95004732254b60ca23b506fff8f9500489614ed6560f95005eb2fa3eb2efce8003c70b4968cf0bc3b19),
  (0x1e27295653492224979876794d4d3e828,0x2dcd3c09d06b963193304af72269d1f018000a30b281175c2b5f418000a108553aad06fd060002988b733572775cb184912ba66e19d6c60c6a964194474a0dffe38228004310fb75b1831aa5906511d2837ff8e08600168a00b813b018d214e96560f8d801262801be4e8f80c000531d49681100538797572b47d0600028887eab2dbf018000a4801dcd6c49d256d5301a21f1ea5a044014c5b4b408802926024d005989),
  (0x2764b1f4ea2e82d5ec8434c592762917cc917433a,0x6cd8d52c83288e941bffe3d94016c02060b5164a6c6a964194474a0dfff1ec600d2532354b60ca23a506fffe44a80691991aa5b06511d2837fff225403484c8d52d83288e941bfff912a01a4c8d52d83288e941afff912a01006a6d104e87c0600028c2ca6280000266808a02a3230000567557c0300015440001122010000fe90040000141044ccd35dd7c0300015900004478040003f9c0100000a70833e8d5276d009f00693483d8d1a08a288e959bfff9116014a0f63468228a23a566fffe445806307b1a34114511d2b37fff222c02c025f242275aac0001112010000fe10044a224cb4eb00000a4c64c000149600008870080007ef80200000a62284cb4eeb6000088500950570bba4ba4a0c68d04514474acdfffc8830080211c96bb3463468228a23a566fff8f9c801931a34114511d2b37ffc7ce400c58d1a08a288e959bffe3e720060c68d04514474acdfff1f39002f63468228a23a566fff8f9c801001dbbad1f018000a22ab94f1538fd5f018000a480000524000014a112d02200a50800005341a63f5d0ca25a04401461b174374d680ac35c97f09),
  (0x5eb586829b6a93f84f2a224d24b656368,0x1a370280007c2802160289b86800008b50080007c1802000088480296888022d4022e3425a08802768080007dac00ad055a050cd65000011050052d02200a782f166145be018000aceaaa1000220600d2000028424c64ae896808802b3480000a628a4efbf00c0005675420004558069000014451438371a5a22008a90092d4400f0080128c6a964194474a0dfff1eee008f35e7de274096811005184650b6568157f99cbbbec6b224fc03000159d0f3ba6a2545603856747c06000298eb36354b20ca23a506fff8f6b00468107ad1f418000a220fd7230b27600f32c2ee2d9),
  (0x32341d334c3b2a2c25305e623b3f6cdd8,0x6b36c091056359b604ca9bae93a001194d3606ac2fcd35b34000002889a9a9c9383094a58182a1a74017518992c0109ac0359d60205a146b600deb9a926908980005115406bdbc1465b70a1800052410b4b5c4de54eb6c071313f8052db04cbac475195f3b120284c028b98054c732cb4c81a0001f0e008000784400896a20078440080003ee2006621a1fe9720),
  (0x974ed1826757ebe6d162a64b1b207,0x6281a23ac62249d0691d006cad0aa6cea8fe7dc5981b1c81552701711f6bc8e8073068130d0e143c69b03164569cd3632800002620800009b826dd5a00002410200001421156b03401365e0b034e85a2688814e81c27600d3a05c9d6d832560b3eb61a3723ef276d8c51bd92dc9d36012d4),
  (0x69a59ae5eee6b7aefdcba7c854357,0x1accd409514bb5a000005110000102811d4eccc9d831214789333a600c30d68960c3050a6719d00000434138551a08200042c14c458e24d02a0afd068465b00000149099a5ed7162a75b00fbb67be07e96c0397f4ff117e7400002020b8650d082000438490ca340264329a0d4914c35b0da49da015c9),
  (0x584e5c88436982655930241e2e24304b8,0x1ac6c1d99189e70363325c5b244346b27a49b88cc8e82963120c6a638888005606820a52c62418d4c710f00080007ee02306bc28000087c09af0d0000116810858200043a0465c6800008ac0800012f04c58200043604b9a000022902ca000021902776a958200000a109ad58a8ceed31d06b14c44887ae070caac52e93ad80264457d68acfefc4ec028a0e5004eb07180004641156114),
  (0x2b393721272a3c918835a04845344d708,0x1a0130e988935b0092fcfb5865b03522fcfb586742554b41a01d554b4340b1ad7448d1ca191fd40b064d000002742c690a74832b09d089aaed8d5296aaa40c4b31a98e24a001d42d6b641951c8a196966c0cc471aa4106511d2b37ff8e24200168a196966c09c475b092a196966c024470637d13a1a651ca63a048397ea1d49aca9b1ca64cc4850672d1930000524d8e36b39b7dc9df11),
  (0x82e89214ac29385cc9eb06730f297,0xd00b660ab7820388d8f55454d2eb063a130681c564c3430469751a05284bc5a69a0000009b0b52c257c496c33458d0ec14ce2593a7c06d3ac02bf4d01d96d8079a5ed9ee5a75b60b1cc58935b03b36b2c196db6db6cf9648ae1454e806d8a1a01195bf68),
  (0x5eb19c356e5c30bd6b34482a5cbe7,0xd80a37b24413a350467f5e9a0c1f21eb824b66d9b695957103aceb63b7c5f24d6d82fc74eef996db0a363a777cce8a508d6d8f4688470000930843400bae2c9aa8000024420bc23f9fe6952442380004b105bb35e061273a6cc25d6e8d1893e5b335335ba34624f9d05590e3246803b09bf2dde93404f6b744e655f2),
  (0x3a922c4a4b6e1ca399d2e508d6ea7,0x340f0b31b4a245079a4e00004d8404d70a9c000099086b55a0dd000002788a8c9724fb2735258b19fb39b3000013e10d2655321f33a02d329a06000026c26a228c19ac00004c8400000a22d54ecc42706cc9905207759d0306237404b6014ec692740254b4a69b01360b3eb6000009a2d0000f9c045c8fbc9),
  (0x32398443b354bc92d945b0516744485b8,0xd6360e183c64b66c18e3f455433a31a429d2cac1e8402840a32029999681a7c1408146499968340001074058d214e932b083a0200010fc049933144c868714141593bff2f644e468000024a0b1a429d21958494100000906031dff97b22726815634853a40cac28422546504897b23b045089800052611634853a4ccac298a1130000a6282c100477ce8df31d011c0c28dd519431422c690a7499958525089800052472cb3cacba083b28e835108e06146e4bc018b40000051112eb1c3f48bb2aa8e0761c7fe0dad6e18e8122a3f24cfb1b5516ccc349739079c5ccedc871),
  (0x54ff134726d6c0a121ca56b492ac7,0x3406c7da624d546c27b0d9bd96529e00005246c24f769611534e80dc2712652960cd8ca0fd5bce742c0a86b08a0c902a3400004b844a3815358c9900012a115a17eeb00001261687725852731814e55454eb3a180829f4d36035b618f8960000252c495b0dd693d3ac0705be8d6306382df4),
  (0x3b2359954f2f292934733e3d47491c218,0x6c01fafe0811b69d39411429aa8254c40004e848d8549aa4c64c0001490000014c53100013612961526e8262000264258943d12c19655dd6b33a0580bab121d9555364ceb6c1ab4372ba69b60c690a74832b09a2617b82812db63326c277d4a675b6cc6c286e6449adb6cdb12d8ae198cb6db366375fc370c453a0d04a1a00f4128),
  (0x3284860984947cd892269fc46501221c9e4c9,0x6d810dcbbc26ce1c165179ebc74160d190a38289b0d000008dc0800022280b1a429d232b088a02d8d18d214e9195844301194c558a0001ff40233400004410118d214e90656131058d214e90656132131a429d2cac1fec02000027208af56cd8d214e9995847e04569a6d26d200011e81274634853a706561599f9fffb13480004760433cfe6a89d000011c810634853a59583f98042929a005fa06a700008d409acb5354526c26ddeb67400004620418d214e96560fd6012508ca682700008bc08667e69ad9c00022d0235c86f09),
  (0x7acdd24448a9f360ed0b6753b8c47,0x6d8055aa15ff8ca75b01c35e41196c046d50af86e53a3942aea1a00715d46809c3a69a15000022421e21b3404a92f80c00052400008e22821b3404e800c361aa19603f534a9a57df9d007fe686b01fcd42cc591ad80e1d58eeed26b6d50c9bd6fc51f11e5b729e00005243252cc175dc70111d6c0ebbb159071822),
  (0x3e50a74b29402c2a3e352a25284190348,0x3438a00002270238d09400004941395e2994d000004f17c0c0004f1000012304000013a1106cf5b3200013454b4e86b267a097d48b3a0000095081b01e9a004f8abe254757ae6b4ce8000009621ae2e9a004f5ead81b2a3abd5b03675807c5a51ad809c3be9ad950947986cd192d80000292f80c00052400000a6250c3668c9d6c0386c3da32),
  (0x5e8e44c486d1a56cccda044d1ebb7,0x6801b86bf192a486bf193a04a00011c439b5b69a04a0001144911c8c24e4a903c33a0619434189e1946b00b8a3d35b606484af012db60a484af013a059943401ecca3403e20f4d6cd8086cd792db630808287fe2ce81214c2766b490),
  (0x889d425a422f414d5d2b7c559d8b38218,0x343e0300014c75000044c1070e13130a54be0300014440000288e8000222080a6954ad2a7380fb2414d1628e08e8600008d080d6fcd92e1e586032414d1658c88e8129d72a4c8d6331661e265ff526b6cd98f186b291b75cb6c6db66a76f2059d71e9c63b22830a3dc3400011705f0c00045c10000110810e3409796300008a8249d3a9a119600009e319600009d0ca000113048c8aa3ad00000134400004d863000088823b69e093b6c06e4a6eee33a03dadf4),
  (0x48a571d5d3662b5cf1130529dbfc7,0xe4a8a4d33a0088b031274a2087f95a74017651ad814ae0eca6b66a0000026c220c1eb00000288e9014e83b2700825acb4ce8c00f701925b6d80661e398c33a00367ba6803abdbfe09614af6ff827448a0aba86f280f90cf2248d00002542f8300012a102444ffdb4a4),
  (0x89b93024775d4d242d37402327305c2b8,0xd095f018000a08222800009c8214570b855317c0600029c2000014e1d0000137040000050c11401774012d4e8e3274af7b3f6747c0600028424a00001310404258d6aa03e8300014c52d4e91027e830001445a57bdb63364158eab3a360598473adb06c57ac42a93a0000009a21082b44d4e8c2274d804ab4a69b012ac5c0d4e980000ace8541d2da8604e09254bb199),
  (0x49222c37321d3031abcc696d3f3a89aa8,0x6cc07991ba5474860474092fee8d005bc7f024d0c192fc88e66588d5c64077b4e8119943400f449ea923403412195ec9a0ab1a429d2065614460fc00085300884e1312e6f4be030001497c18d214e91b2b0a4c10002144021eb6bb8f408be7410400084f0087dd6fcd3ef9e5a41f800109a01129d7b95daa111568239cfaefaae63a0105028141da86be0c00049605614000023f0230c09861235f060002490200004920562800008f4085d9968364),
  (0x417b7f303f373d4a8d719b5d362f372f8,0x1b6011d31d14050f9d360000452040001001004d58decc49a6f5000022702000087f0095ba7d90cb40a9e5b6a0a766c02c17c74ad7ce80033fabc9b52d81369940c7671cea8a000023a087c8b51a000048c17c1800091820000236084dac34d018d214e9032b0a30b2b4038f097c18000970eb1a429d2032b0ac856091f75c059c1f00c000565eb6d58769b4e862db561da1d2980d74fce5e740049b725f899686872671fa9),
  (0x616032267a3046855d337c2a7d22534f8,0x1b082000408c0118b0f6ec959d6c4100020420086585e8092d8024689d1a674121748a8d0316c500004530100007874008915340195b9e056b40000050875c7a489cd55800023d02000080a8027a954c85cce360000404c012bf90393ba76c37f20723b4e8d800011b810000403c01353683cc969a1d51f933b3000046604000100b00544b3b6a359d00691ad343600000278b83efb8896f4000004d1104c94919),
  (0x2d18ccc966f24cacbe5041516290f9ed0eb09,0xd6cc0d43975263b67de07135b3631328874a0521c4a73916d8cd88b1814b6f42964b27f63a4f80ac690a74b2b078fc008fc02adc02b8e069d80a00007ce802c690a74b2b078f400800078f40080007ad4009c1b0828c690a748cac2388080007cd803882ac342240008be0362860a4f8d08900022e808000129058d214e90cac25208000120405f347c06000288aaca00008b6020000819802625e2be0300014900000a48000050858d214e9032b0a10800022c808000206200a8978ba6ac690a74819585310000205e0092290eb448ac59e931593cd2747c0600028424a000040a40124512d6c000014c5b07e000409c011582562cb89d9f018000a22820004094011f00c000565eb0f6fc559),
  (0x45431c262f378082423c4542444f21368,0x1b3d1b28eed6a9e2e9d98c44c66e874ecf3a015941a0e28ab28680990790448d052a4116ab8c9a000009b09a8000222084070983fe4a5321d00000288800023c20261a58d6f7ce032c1d2bf5c04823a000d6fbc65d0e5981120e95face8111d66c0890e8a99be9359b069bbc986457cb6ccccd56642f26d0d88e803a4b43580ce2a1ddcc8),
  (0xd02d6d3329213431242c3a39342735398,0xc96808802b2968440121046000102814b404401545132547c759d8292a3e00ccf1d12d088025422a40c951ec46700376b51e0748bb5a728ea740bb1269ac010b11bfa25b0052c46fe89d0ca025a8d6c064ccf34d6cc3136232244b66359655d5b733b025ff0fc95d3ad801dd1a35b30476f6b849ad98c78e9d5db2),
  (0x24272a231d282e5239422d75684789f08,0x28f0d9372740237011a680b11dde253b6732f274058651a309bb55e9a31ac35f5c94b4044015934e3f504e33b0d06db721d2e9db0665816166d0ce7510a091d141a000083c0896910041e0418fa5c90d096844012905228cd845c3748d02284dc35169c17c9a000004f844b411004f856d38292dd0e2296822009d0c2230000ace9500002460896910040e07534465ff424e9f531),
  (0x314253541e171b5ca295522c462e212e8,0x359acca5ff591ad999721d45554d26b6cdb6dab61abc3632f2d9b666ddee33684a07d11d1a14d8340ed86e8a0d8de51454a320004ac125aa54d8cb00004e848cb00004cc1484000948245e2a9eb400004d8400001310528c800127046b69e1932d01100564d3929bbbcce81929b9aecc8411a21dda55467d2b193f45c85ce81b80bd3404686c9b92),
  (0x5ce8da146a502fd7698296efdfc37,0x1a3196e51084e188ce684592373a0928a340224a29a0122fd6b048b6a3513a2c37da1a31426c37da340000484125a110048412c37da6812d02200a626a50c2ea25a13a0a149633a9c12502a9d0150706d20e65b0c66596627ef3a75b0c63bd1bfeb6961b62cd5c113192f9),
  (0x7f95c3a3eeb54a3d369b162bd1ad7,0x355011d614e664695263260000a480a658539991a740dbe5fa4a9bc87ae4f409596511d68a1d71a628000095822e6800004a4125a044014c4d4af154800024e09a13a804eeaa30713a000009b09a86b89eba990b4000014443ac5889381830f6e5899d003442d6589609cf1229559d1826cb29a6188e8bf9a),
  (0x33302af07c4d4a2d4d2d2b2a34353efb8,0x36c1896ab6bc4eb618271475d6d83b7b7e93a312a5906511da837ff8e85e00131aa5906511d2837ff8e85e0019141fa9a8c98000298ea25a044014e13944fd51a3000051134274f8cd8d180002920d54591275500e8aaf7580000524330edae4b49d18244424c966725451fd9d0150058b6b6c60cb3c899275b63001a92125b6ccc448336c36ce83d2a5b46241b7a63e48054b189063531d05c002f52c6241a6a63e48040814),
  (0x424e20254336a070572c5028472f2d468,0x36d22da87cf800751c13590f3dc568dc899c740a05b8344e0a0ee1a00001194040416e3404568b50a48cd0000013e1000009d8296822009f0800009cc0868c8c000159d12d01100571351c659d30000159d00e69ce0c13819e272acb33a600002b3a054098f5b8049d84693b00000027213803c27414a50a0aca6b6cd435ab2b6da00000a221d138d),
  (0x8a9d92b46814ab6ae19af746cfae7,0x18000000a49ced9989d066314375b0c13693a824e8184a89d3ac6a289d3ba00eca29a012d8bf5ad2a0b6a35139952ed5d51029d8309525451fd9d318eb115a4259e94aba8006763291cc0c336e9d059751a025975340c6448bfba),
  (0x3d373d46443d7a40823a3c4d223d4f698,0x3418275fe40e35a58ca65fe40e35a75b18088e08eb349adb017698303ac4796d862954c181d623ce81284b832a70d934000004f112d044013c4f3fcfe82d2dac52d82fa0ba0799840009c934b431004e4ed6013e43d4e7406144704951a4d6015e989f8b2f2d8c099e07472656f398e8c281971a0000482041145cd1a9940001fe10022f15a25a02200ac8000051151ccebd),
  (0x3a232f676dc48436617e424f35423d5c8,0x7ab4dafe9a4211d00cce2a1a542835a8ba3522850a0000f05c00461e14926aa04a22800004dc12650694eaca920000014c4000029c24b40880298800009a82a22834a756742a25a0440144400004cc14d0e13b6f4b30d8317b3ccf9d54094000027c296110e38a96c000014926100027424eafe19352f73adb1871284fea7b96db6189a333cd6676211d0036110e386968c68da0fab822af38d634e5b0316111d096822009e2d45fd447964),
  (0x228c08c5c2590094d15edfcfec5768d476379,0x1b6046659bf3c28131d019dc1a8364d1b6d463e6d9867d4b6da0000144476175af4bae736c03b38fa0e059888e9b60f75ce127cf966d80f4e3e83815962339600022a0c6580008a832400045417cb000115043b3e7b807a4d847000091092800043501052c62418d4c74c5000ab177468e92963120d9a990cc064952da3120dbd31eea00a963120c6a63a6180064a58c4834d4c7ba8020001e158008b2fc124d04e4a58c48366a6431011de823e0d65474e4a58c48379a99294e4a58c48366a642f011efd0ebb269d20952da3120dbd31ede00a0a58c4834d4c7b78020001e1280088b68e24680766909f1993400ebccd342069683606362e27b9),
  (0x1721af94e2c8983d9d64368a8ea1e1c4aa6f9,0x1a030a3c2a766800000984092d044013081000009b40ed3a600002b3a96822009f8235656354820ca23a566fff1d3c40026354b20ca23a506fff1d3c40026280007d1802d1a0b3d0425a02200aa296808802a426b12a5906511da837ff8e9de0014b40440151052d4400fa10068aa666eda5a02200ae26a16cdb5274528547cd36a21d2674c0000567400004d410c4a904194476acdffe3a738004ab12a5906511da837ff8e9ce0014b4044015214b51003e640171a8c7b330418952083288ed59bffc74e5000b52d011005711b683f933a600002b3a0000262080c4a964194476a0dffe3a7180042d3ab04e1a7000027c239275138ce800009d082a12b12a5906511da837ff8e9be0014b51003e44019aa881b3610d352b6f57933a600002b3a0000264200da78f49db00001f160089275302cce980000ace800009a200da74d49),
  (0x360d47e948b4e9b64d26149bc6034ac099379,0xd80000149000012c4c4fea24219d1b02750c2c5966d8116a372a2269d6c6254b20ca23b506fff1c61400224e66e48d03a4c4a964194476a0dfff907a016254b20ca23b506fff1c60c002114c0e41bce3e9340e9312a5906511da837ffe41d804958952c83288ed41bffc7181000800004f842dbf82b6f8622d3a4c4a964194476a0dfff90720125a8801f76009631323df10b6639a11c1d906978968a51d834e57801030ed8471d6d80cb04e294ab29798b5d26254b20ca23b506fffc8310092d4400fb30046620e0c0c7b0d51c6db6c4c7fae4448101da971d0096a2007d7802af7893136f269b18952c83288ed41bffc7171000820c6e2702e4a3166c020edd7ca2e73928e8000088a02c4a964194476a0dffe3a7b8004c6a964194474a0dffe3a7b80066140003c5f00118),
  (0x415c966ea2c4335c315f3e29603c46e18,0xd070af85c414159468516c5484000914089eaca6800001330400004e4148400090c0b28f16f35370468a92d4400fe1004eda8584ed8d6254b20ca23b506fff1c68c0021824a7f8233ba4e4f2254b60ca23b506ffff25a0e800004aa0464a7c5ab3b02bb51d9d6a743096a2007ec802e2323a4b400214930bb39b7a0000126810a610f358a71b0055d47a1a4f9d6d80ecf7a6b0192d4400fcf0053d2b7c9618db2684eafb2ce82420004984daeae9a6c000211c02a98952c83288ed41bffc718d000800012081188dd592),
  (0x893bad5b5f364f322c263038393539ea8,0x1a0000228c0210a4b4220090409102831a8d0ca229a2a7b1a9a000004c8400004f8496822009f0800004ec178b93a9e212d01100565a4b6a1c93b1a25a11004a410494fd7b67600aed46dc769d1a92d044013c4db4469a182744717896329a238bc4eb603af169a1a8cf4a462544434e49a7193383182ebaef5e29d6062abaa14196cc24a59f132ea672c00044280632c0004428064800088500be5800088500842c4760f7a4),
  (0x9623df8873f228c0842f8dcc641220d87a7d9,0xd0000118601000024102000048101000012fc052d08802408080001262010000f3740042854d0a92a420004bc14b408802842d166efb73529e000052653c0000a629880012d06534b70880298a53c0000a58328b66a613a0d310002560b94f00002920921d1cbe4a9290800129052d02200a48f2a482ed9dd434c4000938294f000028a0a61d1b724a888d48400092823ca92015674c40009182d29e00005041a3a82e65f67434c40009082ca7c813461969a8eff86f7529dbd000004ab011cc2e2278ef3b606e4f3d8b6b811db3331e617113c6b9d000e84938b34a45021cb3e1c1c534960002294033960002294020865d9a),
  (0x699a9a50565e464d5044454c593a6e9e8,0xd00000918214a748435a4fa422686a000009b080003cfb001495f7ec7e56d80c544400001321d000079f20025f353a623a01828ed8024e2bf61d4a86438eb60c55738a2b073cae545b61b1af3f758594b55408b8e800e7f3882e1a7989a6c131cdceda33cfaa2c04d633acd960b65ef71d0132767c5179a088d037b3db2bce01a626818e17b640225cc8516c33111cdf7c3847e636dc742b0155e02a360d0000205200a3814000215a00ec3400004628046143050102b302800079be002918),
  (0x2d3b7561a8a669393e353843411b222c8,0x340315291fd1ad832917004dc93580000990800021702a830d1f6a65b6c5100004f117e1288e42a9d6d800012610a40c4b31a98eb5a00120383fe19352db600004884290312cc6a63ad58004a0707fc326a759b180001e88800b83e0a03ec9a6c12c1ba241d2cd8637fddb2ca0e7586071ec3dc91ac30e3f835dac9adb0624db35c8ff4b6c1b5236cd723fd3a17b283405d7650d1450b6a568),
  (0x76f1c3370cdfbd42bdb3b8aea39e7,0x343505dbb463ad9511d0b76550b774e13b1887aad5fce81756519cbd2d81e310f6feff9d06c411c350c9acc04d9dfc88f74b30652a77f223dd3a0f5d368d00bf8e3fc49a6a07c78c57596c0696ed6e78b69db0607719a1a2e3dce800f739c509fa580684b937fbe11c0474025750),
  (0x2933365435358e6c8766715b4b4c4b428,0x683409e29235b023409e2926b619b19d32465a000086a0205dab9ffa5381e330a3d8e39d220a08d4e9d06800020780930a4b51003d3600667db98321a0c288c00040d015f8b97a63691a000012081e511800081602e8b97a6369340000204808252ea77ff560f2d9a00008ac08a9054387e8ee8a88ec000084a0205aeae56eb79db6017d3e4cd4c88c63ad802ed67087c5f5c45b06145567087c5f5c474052a352b8e5b4e4),
  (0x6352e586711f9c6ac5ed884c59bb7,0x6b042bc2071234d400010320101e103893598262000268b748f28d6cb3309880009cd3247946b67460484b4b4326b33604ba71e30329666c295a71e30329d036350d6c11426a93b46b0d8d7ea4ed35864ac6f1102425aa8000201402024a8a0833b6c60a776ae793b4e03bb572d99a75b06c73b445961b07adbb244729),
  (0x6a345b82616260453a4743353b4d4d468,0x6d98d25a8801ee7002655b1e7b39805fe627c253a2c500003d9900181517b43445000008c8200007b2e0026795382c8d094000106601019d9f99cd26804c40004f16e8b831e33ee5a13100013475bf727c2eac23b0048e3749e6f7431d005511a7e4db934010b42a6d5cbde116029542a6d5cbde11d00a44e8478a46830e513bfc01e4d36310701a3599871116c18430d4351015030c7400001ebf80096650),
  (0x44976a73982b5b3e431f215643402d378,0xd9988c62c70b518f9d08b22852c62418d4c765300080007b7600271a12400025c248800093830d42a689449000095092200024a0e8c0fad0000429804aa963120c6a63b2680045b51dc9c0a4a8e3fb3b6d8600004b1354951c3a675b61b62388ef592db6db307e29b38333a30500a3407affe9adb03000024891424cf096db6d983d14b715d9d0000108201038a8d06c26608fa68d9876868b992),
  (0x322e57699b3d3b48583c37394b21413d8,0x18c659577adace848ac4e7451a0000049c11159b1ec08935b6000009683ab2a070d993565b7a0000095820000144400002842192b5715ba719b193ec3bd35f3adb01e13642014b6d86cd727d877471e7430000091820e13641e94b6c0527d877465e74308b05d2bd3268665e7389c6b4b6db3308719a1fb4bbce83539ba35b66610c174c16c9a631bac294d37d2),
  (0x9e222c46402b3726595150333d1e2a2c8,0xd98a498d52c83288e941bfff2036008bc4a254674295a494d3507f8a79ad00000a220f727c426026008c4ab774f6741b438e0896c6cd92add7799d6a069e9d359b09880009a2bce8182259b09880009cd33a06089d0000080380207e95924d660a47f9b6658cc072b5f5d2369d3059153430968a77ad0c35c9f0c9),
  (0x524292ba7e3954ac357d43235d743d7c8,0x1a0c14000110a0123053c68a2810b90a235229a000009982000009f820000277034a3454ed518740001152010000093a03a9280007c2e002f1b403a93a0000126c0580003e1500118fd3d4eced833b6dbe5d3a70000228c0268c7e9e53664a80c94b189069a98fac8010000f83c00447e9e47675830df0d5f225a000089d00800007c1600232ada1399db6d812dfe6dd7e53a01b4cdd3460000048b01d4430d5f925800001224040000288e85e2555c33b00df24ad0986a9d3092963120d3531f49002386270032),
  (0x7f19abd76f1e445381fc18ee60d57,0x1ac0ddbbe08757dcb33092e4e0106ed611d0636c8d5eb2468633497c59f25934150d60e170b69603a2ffbb88895ce8c02817c25be7963182db2055a2dc88e82c297a9234000003e2b001598232f3d9346a0db613f00ce9511d0b8b1c34c5be7618d96458f9202e08e80b414ca09c1cb02759163fb59a023a00004268043815881570),
  (0x4d5131332e2ebd339d4e7553443d40228,0xd00001fa700226f23a4ea08000524363b57a936741a98467fff5444cd75b6fd249aafcc97d69d054caa16c4b6d8000052418d52c83288e941bffc76e90008862e9867b3a18015a9c2ccb6c31aa5906511d2837ff8edca0010412133db53a52a4800048c109d22a68000026c2920001210751a256224b40001065004092a5dfacecd98c8976bfed214e866322645281acb0c6381b29a57ffa7406dadb4),
  (0x27150402e190cd14311b12844ff8ca48b10c9,0xd800012140407393ca2740e2aa0000f9ec004c02b10f32bf75b15023fd9aa49845515f12742a3015428c96f831aa5906511d2830dffe5249b72549b3a0325378d732cc27b01eb5a0a741a80003e6b0012acad0ad3217766518952c83288ed41afff210a00b12a5906511da837ff8e6ea001086a85144e94a6254b20ca23b506fff1dbf40026354b20ca23a506fff1dbf40020000f9940049fab4000108100548189663531dbec003a84c6eddb6680000142125ce22449db66c6a904194474acdffe3b7b8004c6a964194474a0dffe3b7b80074d0ee715199),
  (0x1d0c04a371d0f8902b1f0f860423f1e559da9,0x950ec1c951c526702bb59adfda75816878d1a330c8f1bb40934661b7768adf32db184cae229095a74000042bc01031f1a35814e03f126b6c610eea676c65b660396d7416ef4e8560a8a416869e0a6c14139482d1a000048d010000126405b0a362d6d12682548af140001f41800a4e1af21aca988000028e08000029a0e80003e81001192b55133a6746354b20ca23a5066fff24380ca8c6a964194474a0cdffe487016be8c6a964194474a0c37ff9444518d52c83288e941afff213a00949f5fc229b9),
  (0x2435322638632e39303c3a3133936f718,0xd307ddc34d30c27c47518961994788ea313a1ab6c47a68d8335446fe49632080010610058d8f6188319d3331af4d3d34c4acc704edb25a556294bfb33b6034d710e18653b66015c42b16f4e81a5d7b53cc89b187ed744bceb28c56254b20ca23b506fff1cec40020a028d4a0000910848800090830d94869ad280002588488000970e88c3312),
  (0x303e3c2777ca77354c896e4e4f3acc448,0xd6cc254e7324d6d8c2adcbeac2cb6c6c52ae5f5616742a14d8d469c8be2a4400089a0250a4fbd68c24d300001370400004f4148800112c04c50000131813e3b2bd6ca6102d000043bc016bca176b605774e878ccec3f93e76d8041b3202f7345c474d40000924080001e0a8009c66761da6f3b69120004558049664060a70a88ec66318cc0f4512adc63b6c666ab3202f05a20470356333b0ed179d0000098826000086f8023a4a58c4833353228c0239bc67af52c1b623419545da3b9),
  (0x2f3a2ea4dda82a29552425332c74534b8,0x340031f2943268007e92207cca546d2440f994ec65800027c3caa2852062598d4c778f0008f076a6c6580002742000027420000266092852062598d4c778d00081f3b6b4233c00013614c80004c4129388000a629d3afca274d2b908999d8108338b4e81320001361139ce118494a902e8675801439e9a06139d00184b334a91268675bd452062598d4c777b00081ffbd340262000268bb39de5096131000139d2a427c19),
  (0x940b87827164784e34158c8a4302489054299,0x14c5bd000023fc02000014616354820ca23a566fff1ded4002000009a820001e3380089b49bbd6027f2fa4edb30447a998c0ceb6067f3bac03f5c88949dd5b000023d402c6a904194474acdffe3bd5800400001361634853a4cac20310021de86b4027f2a64ec052b43e9694e800768d212c04e4511abf675b294000078a60020a14d0c35857e2dad3000000a236e433c499565d5ece80aed17524fb2a58f459),
  (0x3d120783a1c28980361c8d0849a1d0e09d0d9,0x36000014c40000131c0742b86dc1529d9836d1dad16cd4d79d832dad7b400639d6c03adcbeb26cb66052ae5f593675ba506354b20ca23a506fff1df2c00221550e824d6c00004d8418d52c83288e941bffc77c9000ea3455b66b2d86995e663b2a760097afc90f873a00d964f614a586c08ee9f22347fceb631aa5906511d2837ff8ef7e001095a9c90c9a6c0165ad43e296c0209687f051ce80000407e0056164519a4ad80001101006958d52083288e959bffc77b70008000026e0800078d2003015ea),
  (0x8c7b7a13caa332739519e77f293d7,0x1410000a22d13eace6fb97b593a1320001350754c40004f207ddab487ab47bee5ee44e8a803128f5b000000a48e8044c4e9b60109cac25b0c6d2de65a719d09900009e29880009ac0eb85682355a0dd73357275b0c5050a4700a6b6000009882000004c60695c1630c96800009f0854a2950ef33b34086b89270a29),
  (0x2246e9e5d4a0dc66321b990f83a1bd9cf0959,0x6cc3291a2f086e79cec658000266098a0000249402c4a964194476a0dffe3a4480052280003f7b00179207f4d8cb00004c410000131054a00004918058952c83288ed41bffc7487000800004dc100007ef20022207f5a544a0001e608008cde5cc9d86254b20ca23b506fff1d20c0022ee4c8799db41e9dabd74b3b0290679435a69242ed1fd219d6c60ae39ab725b1949c800122a011e4f1689b3a6000048980400003f690012eef9e49a6661919ddf3c96661ba19ddf3c9d3c50c158952c83288ed41bffc77fb00098d52c83288e941bffc77fb000a963120c6a63bfd80040003f6300139a128e2cc80004f414c40004c1014fd4c400000a2833200013b0753100013f817d15),
  (0x17e484a2f1a090625c17134b6331795c4e379,0x60c2f5812559a3d8d52c83288e941bfff204900337b1aa5906511d2837ffe4092005b83d8d52c83288e941bfff2049002000009e4084d91eb40c505b69a6c01d6d144b003ab77b07a674005b1fd340048eb0f3259b0000026d0220254a1a7b3ad94a096daa6b6000009b09a8e22e6b719180002b3a0122c5a104ec0c11a197ed9d6c0507dea25b3a100009c822c288ae4675b01456fa6b6604483ffa12),
  (0x6b4f332d313a32564a2028572e3368978,0x36000014c400004ec10cec58c24eb6000026208a548953adb0c4fb16aa93a6c1538775ad9811ac58cc4e9b3604503cd2259b017af05cace9b3180003cf900150edb5b000013610ca802724eb6010ea69b01bc00d6cd0000098a02245892b09d80465695b67465011484eca68000026421a800009f093f64d46460000ace8000013e8100000a2240cff39c9),
  (0xff0e89e2412969143350dccfa7e1e8ecd8a49,0x2936354b20ca23a506fffc822c00ca6c6a964194474a0dfff90458018cd8d52c83288e941bfff208b00309b1aa5906511d2837ffe4116004000009f6020c1f0d8de80203724742746a1166200026e0faf56821eacbec4afc41b675b000011b5005504184e7ad800008d980200001490000029894309cf75b0a8bf466096c00004bb804000005240001fe6800bc3d717ab66936354b20ca23a506fffc81e400ca6c6a964194474a0dfff903c8018cd8d52c83288e941bfff2079002003f45b496b6000025cc0200000ff24005e1fceeb6d000025c40200000ff1c0044ec3c49db6c64e7854cface922842970b1d14dd5b000013704ca18a4482d6992a22d800009a8200000a108000014107491a0ebb19),
  (0x1f51807b8284334a414f5661304a453c8,0x8b98e013a529aa6200027903176ad9bd000009970080003ff900148d5a3ddb000004ca8040001ffb8009b936693ad9b000009930080001ffa800b4c4a3d6cde800004c88040000ffcc004676bee4edb00f11c5019d1509880009b40c5d2a82000149098ab45ba0000013ea01542254eb62900001410427ca33a49d6c600001ff3800b442826896c01788eab2ce81966200026103ee151c300745754155a0d8e0802d15c928c9),
  (0x770a85e617cb8490ad559ed08c252b26207d9,0x346254b20ca23b506fff1c16a00098d52c83288e941bffc705a800203f50d0c26d0efa34332e3767926825a04401421129e1b1a04cb6de800005315431aa5906511d2837ff8e0ad00040001eaf800b4572183ecd3b6c0c4a964194476a0dffe382ac00125a8801eae800a4daee38f3979db6c024daee38bfef9d6db06254b20ca23b506fff1c14e000893c25e31ea96db06c4a964194476a0dffe38294001285c25e31ea9d2e40280007519000a5201640d01241a000020b70030202f580a459818482521a000020b500200008bf80200008f4802620297672df419e468305000045f4010581518143c05396bb9861021134255142153200045ec0158598800098202985f492f925240c54c4000028608000053c14c800117900740000289033100013f818cb2880ab754dca3b0a08000511d0987ef3de43bcfcb471),
  (0x5d36353841676342395658aeac3b3d4c8,0x342a4b408802888e81a34d6598a763f2ce7f4e8d425034698cb344cb1f9673ea7602d340adcc1e623ad80968440124488afd4e5f34b6c04b4220094940afd4e5f34e80000226082a41d1a6ca04ca94d124d6000013212a15f6ab8ecb0a100009e24faa03cd9fa75b2516254b20ca23b506fffc85140082236a11d0ad2db2516254b20ca23b506fffc850c008281b508e8569d06626b46fcccc9a0cd9799a1390d2db366d8e63329ecd279),
  (0x365d4232353e26293d371b3b69ad58958,0x34c30678252812f49691004110101955b958ced81b2c5fd5ec5ed3ad80dce0901269980d95f574cb36c06e589a9e7e9d600b2c9a340556c8849a6cc0d96dc2d332d982916dc2d333a03aa8340b0a587d750c86871400008a40891de3f52bc7234000012504000089c0a5a1100494103a9d3c5cf4089a152504c52f9f8948f08c54900000a6225a044014c4a214be7e2523c231),
  (0x42685986389b9f9c32806e7e373625478,0x34000021502d148d8d0000084c0800009582a29aa14d000010cb80125a5043ddd6c0000131074540001e1dc002909460e93b601bdbca593b3b18c6a964194474a0dffe3842c00103794b03675b000009b0852062598d4c708480024441443c96d800004c84290312cc6a63841c0012820a21e4e800bb050fc2508404d112c29da656108404e3f0ce0b3b63180001e1a4002e16d7863ad4e9800020e808c4b51003db10019b9ee9a366175f9a0a4b60c39bd9c9909d01141c946800008382255c1234),
  (0x2b6a353c302a36542834718a3a4046418,0x3422813e1d468000097084b422009708fc5269a004a386ce812d655890fff9f799cdebcd58ad6989ee9d3f4a740cc386c40fb2c000203809924ad581169d666f5cce8d0c6dbc71f124d6dab4b488021f808c72abd09b196c000014475a5a44010f404614b0577a8d3b00a5f8e8d5d5ceb66c657f80fd8696db332697e3a357c73a10800085c0f8550),
  (0x99b67c83d44033246a55862e29373b448,0x6800008f824b411004c41000086a0211486a95340000474125a088027c200010cc04000027c2ca687bda96808802a8800043ae007550576b709a62148189663531c29e000922294d69331b814b411004c840001056013489614ed32b082b00a0e294d5fb31a810157111fb753a000e20a3da4a91051ed274000047840001094044a6df9b4d04e00011a105c4147b89692d220081f0080000f7cc004a55722532b37f5c80374e8170a1f8934d802b73df8196d809e58e293169d04200020b80f8750),
  (0x40332c3e5851262c35803e3330b26ece8,0xd000000950adb1b4d0609900e52258ca48072913a0000025896571a68d8e4200049126c0291096c721000252d4b00a44274633e31a8d18c95df5f4dd4632c3640c9510000288d2780001445a6348fd4390cec6311db6e7a6d53a19a61b38c4cb32b2856054a77b0572050001d74400296910041c805e100b20663920d185060a4200021c80a7c0cc724340001108100002208092d1100441014200021b80bcdad892748),
  (0x5b2d178bc259088e572a97a645255a090e379,0x6b6198d52c83288e941bffc70ca80020576122b57c64c58d8c6a964194474a0dffe3864c00107c93fc5f687d2a3ad9b66354820ca23a566fff1c3220009a84ebc768628889ad9b66354820ca23a566fff1c31e00098539af265d8acc5b000f8eb95b9d6bed474602cf79552a83c8d18c0bd2d610ff0889ad866c86ada95413b6b98b619b6a32b6a5504edae63a02963120c6a63860c001586a458a54b68c4836f4c7c66002a58c4831a98e18100062a58c4834d4c7c660020001e3a400231aca08a0000127049542a6800009908000027c225a088027c2000049412863ba9e3a90800123052d011005650b589392740452a5b46241b7a63e2b001187a2156ce666db0f435c19),
  (0x302d913127272e553e403d243b59343b8,0x34054768043271923f4ff133b12a5906511da837ff8e1b1000411fa0dc19d0026c32e249652c32e249d3032638a9a60d5a42edd6d8000122161ad958909276c6c0b30f401cd9d6cd8db1d7f85412d9b1b6e95fe1504e828b661468652841c464824d0c000013616a1a46b0b597a092bdab2254e02dcbdd4a76fb9),
  (0x44442457882d372d392738383e3c242d8,0x66cb9727a03092a08ed42882000439016c68914e16e6b3000010d40497948974acc00004330100000a62000014a1d2519cdcc34ab13684ed8d810f4c0e99d661a9c39bd6d9e8c9d589b7275884793eceb6db0aaec399d66c66122cfd804eb66c6c8d03fe325b3636d4681ff193a302eb929a312858a39a),
  (0x9b6fdcb90a492e9ed18395c6d3237,0x1a4a04a0000950e8bfdaa83693a0000a62a6b6a37133a600002b20a100005114fc9528956693a0000a4e92a5c92ce8000092202c47a2c922c7ee7506740b8da500978c6d3400004d840d6c47a7096d64492a4510ce6776b754c34e8046e73ac1214a99ce7582429d02d529a022c610d6adca2609),
  (0x291895755181084a2f2e0d04e35300dc4c449,0x683000009a82f9490c0f533052d01100565aa8ab123e4edb36c4a964194476a0dffe3b438005a6a10f3f8819d156254b20ca23b506fff1c41e00098d52c83288e941bffc71078002000088d00800079770008879fc3ece6953c7aabd4ecf4645d4efbf4a52d0f43fb19d0664ffb44258d408001345e9fdff84a93399bcf3b75e153a0cce3bbd343312cffb4725b580003cb28006425546d1b3866532d702236744502cc28d02500004b863a614),
  (0x554a2e54714d234b3b2e4e2b813a8c308,0x32880004a301047a87c213a000025080831b5f1d645e11cff133a352940001e65c0021c5529b00002b3a1404000a223bcca0dc6300000a4a8edb6204e8033237a96808802b2d1aaf9b93b6c024c30a8ca6740a84a31efaa4896811005254463df74010e9f0c96db6818d214e932b084300d0430aac2676d8029db635829d0850e0a8200041f8052d088024380b4c28d06715912614),
  (0x232166d57357482c2f351a1d2b2475908,0xdf60504c1a1440a30dc856415f82a080010ee0127634000095c08000125c0400004bd014100021d40296844012f404d9a00004950125a044014504a2f8abb54400024980b28a57466aea880004a20422a0b6e8cd2d1b424e7a520ec4ed9d86609071752cefa4efba4526fdd048af3219222b7502b3b29e0000531d400004a7010086e4a94f00002888000051100001294041a1d089d),
  (0x4c39358c59975d3850433e283d4865428,0xd0000081f60020643f4d36d82635fa9896db1948d7ea6274114c6a964194474a0dffe3b7280042b2a349412200025c30d66c1a49a0000278c22c00027882440004a87639ead8cb4000081de00205dad311e53b02c6664ffa1f3a09100012c74175dcec9adb034ce738af454b6632dda721ef379d6c02c88e8d6c6c4ae2ff353268db6cc9dcd5a9c9696d00001037c004198507a01de76002e4d4ce6b5311),
  (0x3734c35aa0af4c3733325e93774f2d5c8,0x6de983e54e1289db30709f405d9db6cd00004f12726354b20ca23a506fffc8740aaa5a9bfa93b6a200009a209e8504cecced8ca498d52c83288e941bfff219029d84fbccece800010e900400009682a5189214ed32b0818802e554d6c000026c26a284b3ad9b34259ffee13b3023d71003675b6037e08312db0d080008340bd47d89cb674653a4c6a964194474a0dfff904140042aea6908980005115400010db00417d25a850c00029209ea9a4b93ac0273d1d12d834600020302f5199694d9),
  (0x2c960663d2a8c47c3a5f0bc743716b4252839,0x34844c000288aa04e8a562590a1800052421a2869b8b3a301503393ccb60d8e72313735b3a0940000f42a0011452e8d66315499a9268c6d916eb3a23658db3a55d67446ceb60000800c00b12a4106511dab37ff8e2a5000412973dd1a6c0ee0ec4934d80cd76154fb2d8c29976154fb3a1e146a4168d08a000087c802000049a05a28c490a76995841040183b17e624d000009f0c22c00027c2000087b802000049604000027608c490a76995840fc013b314601942230000ace800004e41350a96f2f17a9),
  (0x76cd5e565f69635c4f58533f32385eb58,0xd65000020040222800004b41839d53400004c861160001321000021f80800009f0800004ac170f4b5a1500003d1c800602bb5a04e80001e8dc00222949c4b3b6c12200024a0b6c529338674000086e03a8000048c17836e9a660c0003d18800562094ea4b66c488000970c6bc41f34675b0488000950b76095a6b6d42440004987445880942230000ace8725468319d9b32c5dac7bbf53ac01c75707596c0b12cf212054ed285140000f442001806d51a0000498611c00024c200000918200007a1f0008caf74),
  (0x9b7039584a4750263a37467456c9c6568,0x149844c0002922136000132126200026a0d1ecd74213600013c49880009983e2aeeb6637a23b93f29398c84580004e5255b91ab3ad421000103201900a6800004d1606c88dfac39a00009c82359fe589d3312d54d35b3631d8674012d9b1ba58674013a00001059c0040e2a6a1130000a22a800010160113bead664286000149086ae97413adb00002039002c4a904194476acdffe38b6c0010496c4ae92db00002037002c4a904194476acdffe38b640013142d895d277c5000020ae80080a2f68),
  (0xab97cf8961c984bc3a6097888321e10d84769,0x3508b0000988200002620b2800012e404000027a0b1aa5906511d2837ff8ef1600100007a7d0008b99c9096aa0000419900100f08ef8d9c000083d008000014c760a48a2760e9db1c26c00026c3ad49c4000511a692222a0ba76019355506f5f3a6c426c0002788af3d5837b2d00001063c0040bf3c212ba763165a5bd049b9d6a18d52c83288e941bffc777b00080003d368004aa285926b6c63000013448e7c535765b33631c56d8e71753a608533501b269b003b114ce56966c335cc23657cb39d422c00027434b22852c62418d4c717c80020001e984002734a884d80004d849880009b830f66a),
  (0x289d05c321716c564a2ec00ae3210168791b9,0x34c370800086100becaa9af50000412200400001361071213598696a75124ec60e144aecb3a61ac24d4496c370800085700ce59c4ec9d0a56272ba9a0000026c3ab345bdd6db6000004da074436d42d268f6354b20ca23a506fffc835200337b1aa5906511d2837ffe41a90010023b2775b000040fe004144647896011614930c33a0d9f569adb000040f2004144670096db0c218524d74cea11600013304c5000025d80bc56354b20ca23a506fff1de340020000f4fe00179699f4),
  (0x4d6333303c5dd64c538d573a4d295c318,0x2900001493d36d4e9ed3a09a5a31004bd0135a0d0c6ca5f2ef173ee7ce803aa310a996c0c8d644110394ef2b8a000082a400830a20f3400004e8400004d4184580004d410000414e0040000130810770a8446000159d0a9d0cfdd8000026208684a9c2813b6a11600013e11570800086f00c554e0d89d9800004e8410e13e34233b0c68284f86dece92c22c000264203a6535b0c509ab5ad9800004c1016219fff693b302f5c47ed9),
  (0x3b1f2624d07a327f8af521702b27c6798,0xa400005248a1bfba0335c2bd037d4d0dc3db80289d25a50000419600400004d70128a312429da656100980136c29ac0000298b4acc40004c2060f52c1926888f09c5f419d98000101300400004f4110a12d452b3ad98000013b40580007acd000a4bf2f7096cc000009d60349b1aa5906511d2837ffe401200580007acb0008bc3a09b6745416555800002921b84000402c017ca7bdbad86d16b4eb6d2c2c2a4eeb0898000518594000105b8010c490a76995843fc014d75b50a18000508690000144744bd4af6c9),
  (0x2d8f4765e22920b46b6c539fca32ba492a659,0x1a213600013c46e8c216794b5856cc309021a7386bacf2002b20474c00000f5ee00159c236724d6336cfd816a580696663629f00bfcfc3dce8000080bc00b302ed02971a7428000126201c4143c0a3a65355659140001071801000013bc04d0a312429da656101580181d32a920000142100000a383089800051c1000041c200400004ed010000051604624853b4cac202900343a65dd545844c00028a0800020df002000027580a428c490a769958404e004e1356b61118000565440000a23420000a18264a2a70de4e508000282099120c04d19d25e5844c00029c20624853b4cac20210027b61118000565420000a50d20000298aa25196b420000a30d20000288845414d),
  (0x2d248a9a28f8a848502d9d8a6282a1985c2e9,0x1a0544a0000f63a00149a95524000014c52d02200a480003d8d80068352ba02a0000f6320012df2b546254b20ca23b506bffc82d80236a312a5906511da835ffe42350014b4880210d002d42254b60ca23b506bffc843400a067523c4e8312a5906511da837ff8e3ad0004c6a964194474a0dffe38eb400100007b1500096f67ad09f3a90727c2bb601676116000139064507a65346a22c26c00026e084fa6551100000a70c26c00026a0e87ab1dbb25a11004a41077221c274351e1916a1118000567409f725aa276637180008238030d2c2f8a99d6c0a02e404b604f5d74cd9),
  (0x358f89c57581f8f2789b0c2885b120b468509,0x69b000021020086de7c05bdf222c0fad2893c3260c7425a110048901120a98d84580004e4191490a09f9b08b00009b82000026e0800004ce04968220099c087d088c0002b3a54ca0000f66600148e82e8952d011005640001ecc400235263611180005674d40001ecbc002351bb76d8312a5906511da835ffe41c40112d2200848c00b12a5906511da837ff8e03b00043cdaba189d80b22eefa998446000159d312a5906511da837ff8e3c10004c6a964194474a0dffe38f0400100007b290008d457dd2a25a02200aa285b5737936465c8b33a0b23189759cd2ee62fbe8e9d08a4b411004c411ea54),
  (0x79551285237b9c6a9e2d208ce393418c82589,0x1a6525a11004ad010000854c008456254b20ca23b506fff1c0d600090680a6800004c86116000132125a11004ab010000854400800004f858952c83288ed41bffc703480021bf597c96c9a00009e3b34b4620095202554784fc6b2ceca200009a2138a9c0493b1a8968c401294049fa5c0f495a744b422009460200010a48016ac4a964194476a0dffe381840011d6a5a6b302da0f2a0cb36c4a964194476a0dffe3817400106da80756e9d3600004244013948ceddd34d8000108f004000013a125777e517b2a6200004267001685712a28353a005ad9650a1b9db00004276004245ad9883c2f9d1b000021390020eb64360aa5b1826d5b187f2a39d360000426a00413a17524),
  (0xbb495b66284459757136587c556126368,0xde80000288a5a44010b980100001308100000284229b5bbb0000014613cffee49d3625a44010b780105086f53100025f02000014c5a7ff3c4e9b00c1ecd6c00000525a7fede4e9284b408802820845057aa11180005675440000a62a84f99bdb440000a23a4b404401593d8d6289cdb3095542e3274a9800042b4013209e0d6a930898000524c0002156009944f06b74600010a9004c4d987e258cc68c000429c01713f86659d3619dd2eb6d98355c78b49),
  (0x148e0805551ca8f0481e0e0bc5f4b0fc6e9e9,0x3523b139933bd005a810043d3b6600be433b326f3a12d044013d816c28d8d4d422600014455a57153100024e809429310184625089800052400002920000146100000a28298800126c052d02200a2820000141815220308c4e894c512d02200a18210a8c0364f1953c1698c17f8493f14e8ccf3005f7b63ce31b3005fa5e1cea1130000a63a822f0bf3465b0a18000511098bfb22ff0a76cd800009a4080000f19e0017966de488c2b9d0c63f6e8f88c6a58c18143370e3e74db54b48802175002000026302329e57052f232),
  (0x44653840cfff545151534e35712c2b2b8,0x35b1aac4e0f16498cb6394f0000292c4adc5b0f8e53ad82363148c4a5b184cc47d26a7673b29e00005084961130000a70f2852062598d4c722680023c1daa53c0000a62000014c61130000a508000052874290312cc6a63912c001026356ec286000146113e7148e4c28600014213c2b97416761130000a63a800ca2f5b0a1800051109f3a3df261430000a48f0aec3659d0a894269ffbd524000014c44b40880298a8a7fef7401516a4c4b348ecfbd6ce80542f3692),
  (0x43286431d8d0ec6a822c9594e3c2a0d46c409,0x3412d02200a08200010bec005214450e2a8446000159d25a02200a908000403e00494a4c96eb6ab5000025a402969100439e0058d52083288e959bffc72388002000005284d126c0627625a02200aa2c00021cd002c4a904194476acdffe391bc00112d02200a30925ecd90cb3b25a02200acb0000872c00b12a4106511dab37ff8e46d00044b408802842496e16b3ccfad8a8364987689db3046f3f2c0cc92d1880257c029080012be01593e2213a422600014c7508a231c1ad21430000a2210d5afde27660000437e004112c29da65610df80149906f146ceb606a4498dd0c96f4000000a22183c887acec00a4238962a75b00066c61032db181328ef7dbfa9),
  (0x93542a24247742382a5d423431353a398,0xa48000050840000141044b408802820a8b00ba1ca4b4088029c28b5535a09acd0f64e9049c9ace802acbdd4b40440159d84000406e006599f909d9b68dce4767eb067661cb588d29ea7425055725aa626c2000202f0032ccd724ecdb46e723b13fbb38c25ac43df2d3a01524767d12d8025841f3e8ceb600f14e82e665b3014053a0b999),
  (0x1c1647a3b2a3a06434d029942a31a8cce03e9,0x52901077cb170ceb360000817c008d507104b6d9809e266651b3adea2305010006b6c1a000014450726840276000013f4058952c83288ed41bffc7090800200003e09800436e48d9675b6032a65f12cc0cf11e57659d21130000a70f2c42b12a5906511da837ff8e4a50004c6a964194474a0dffe3929400152c62418d4c725280020001f03400227ea8446000159d15850c0002942a0400051e053131bb761430000a30a5a02200aca81000146818b1a8d13088c0002b3a4286000142150200028b03154273275500a36914633b04b3a36d91a76c4b488021f7002079b3a364c9a7455946284d3fffa),
  (0x1e1796a591c0f0b2c38e46a9b953f2195a7c9,0x1b03414a0edd2cd3b29e000051154328241a7bd4a7800014900000a4800000a10896811005084138bcf2746a25a044014c40a850b25a63215df2ce5338c6494959bdb253b29e000051154001fab412953000029251ec4a964194476a0dfff90398011b9dbe513b3ae4f6254b20ca23b506fffc81c400b93d8952c83288ed41bfff216b0026c2019f66a065c9ec4a964194476a0dfff90378016e4f6254b20ca23b506fffc85a4009b0129f6270b4eca78000142125844c000286098a0000264c02c4a964194476a0dffe384dc00168a0000f85200178a02a53c0000a62000014c61130000a082000014107400004c88058952c83288ed41bffc709a800200000a5820000f84e001198dfb2a60000511850c00029c3a362714984ca98000149a25a310048cc0121f746f133b08980005185975000013160100000f84200116521acd8000103180168000051121ce8f909),
  (0x8c5b1289e18c601609f0bc72aa85616c5109032a,0x1359a2089d6f50e1000104f8018a53f5b00000a22352c23f64ed17b12a5906511da837ffe4136004062fd06033ad8c0002025800810d1d56e4b630000809200219468eab7274844c000288aa06521b92a1130000a4800005240000014c400002842a1b92e8057534579adb0000029200000a7c0843518c1268f6254b20ca23b506fffc861c00cdec4a964194476a0dfff90c380193d8952c83288ed41bfff218700317b12a5906511da837ffe430e0060f6254b20ca23b506fffc861c009d0af4a96d18906de98f326001132ffad21130000a1092808cbdeb4850c0002988561aa1f004c28600014443482d8456742a6eb5675b0312f96292),
  (0x9d17918c53c14940612f8c3125a3b0d0624f9,0x9d18952c83288ed41bfff21bb0032a312a5906511da837ffe4376004000007c7d00089ed79f45a65a11004a2c010a7b5e7d069d21130000a18262a5a044014481242fc2a694d8000159d00000a74092d011005710000872a003af2866aec2230000ac90a18000538427e925ee00000a4e02c98b46b913088c0002b3a00004a040154000079bb0009a3adbb4b4088029e086b44d6dd989d6c00000521012a90ad2e193b0022857bcb317a963120d9a9905680183d4b18906cd4c82b4009e952da3120dbd31e6cc0020000147405ea58c4834d4c79b3000851cedd09496811005284a522c3aa9892d02200a30800001461d2d3d0dd9a027d98f989d830905cf12ce84b408802889545ab7a),
  (0x2c8851c4750b0a325c43a088f2805c14c5d30c45a,0x42230000aceaacaa0800126500545a0400050a053392ba4a25a02200a9098b408000a0c0cd344d8446000159d0a0400050206693becb40440159000005318074163b23270e46dc5c36611180005674a0800125b005968100014b0668706eea00004a840125a4401021c004548958e630994f80268a369291b33a31aa5906511d2837ffe4396006546354b20ca23a506fffc872c00c68c6a964194474a0dfff90e58018518d52c83288e941bfff21cb00200000280403452c6241a6a63ceb80040003e4680046a896a4edb30000029f8080003e458004831b4945198446000159d4b40440152112d020002820c4f46dd12d011005511521d8dfc8996808802b268e364102b3b000000f39a00131b2078199684401291004000203b800a5a0440146405aaea7aa52f59301d4005a300c54259),
  (0x691d8ea7b37244da7b4091944968d259a0a29,0xd0c4a904194476acdffe3955400114a4ca7ee630e178c0600421340d41135249a2354959897bee5942a223531d179d14d877e25bc7aa670edb03dbd3dd8f0ccb41a4bdbec52921d0017c9e1f8b12e9e924cc61e70b6d8000027207a7bb1e19970210f61aa2ba43a60185e20d1dbe73788d083d184d6db00d44f0790e5a3f4018a28c3385b630daac377fb830801deae357664d21d0dc800a543001660352d4400f3e60010001ca820009f3002ca90028c0d75805f2805274014000386d400178a00a9983400020e900200010f1801000081360020001c366000a5a4401026c00400010f0c00530d096844012b300400021e1002d602d980a42e3425a11004ac4010000877c0080001269004000095880216029734385000024ce00a5a044014dc05b829302eb029e),
  (0x6ed8663595bf4e342f43c85b3c3f922b8,0xd94f0000288aa128515358e5084a53c0000a48000052400000a6225a044014c40000143068ac7284274544b40880288845b0659f532c09f6308efb94e80c4a904194476acdffe395b4001128dc59eb600000531d6354820ca23a566fff1cad60008a9e6a5d704ec00000a2206123fa233b6c02123f90b3ad8118e4ac4b6d999b638c8a4dececa78000144553a0943576b008909d042e92011215824148d94a98000149007ec60324569d0c13a2398475d2c0117ca9b6df2c73a18952083288ed59bffc72ac80020471576868030c24048),
  (0x38c3c58dcf384cb73f3f4787e452282b8,0xd2ae05aea7d311dcf2206b62b74620e0b9e41b15a8310705a655c0b5d41d6238e791035b15ba310505b9e41b15a831050492ae05ae9f5511d06685848040c160001030491d954d2763960ce791035b15ba310105b9e41b15a8310105b166b82370ab011d02f06662ac9e4d1504a4eb83331564f294e1142fc24029294e1142fc24029884b58b5bfda57223a0553587e89b1088762ce71ec476818e802594b485a241222c19a161201096000109225bc2fa6ebf823a6254820ca23b566fff1cafa0008c6a904194474acdffe395f40012c1a4b4440111810c2a42a86801eb0b346806c728424),
  (0xd5a1218d7ab2695c8014910743d3fa918c839,0xd73c881ad8add188640a1612010c816254820ca23b566fff1cb6a000800076602c6a904194474acdffe396d4001106c52830ecc0561a38a7408362b506217028200042e053b1a42285e12012504e891035b15ba310a81845286af2b0092828a1692010a8193d4a9aa8000048c13a041b15a83109814b4220091828200042605a2a9ea90000149953000029242285e12012104e891035b15ba310881845286af2b0090828a16920108819b5324dd21142f0900970908a50d5e56012e11a1cb884b5542c24020d0296808802b200010681d5e91faba259d42c24020b0200010581552db855d5e916dc2aead4e8c6a94b6dc2ae9d4e04ec0d23220df3864be05cc1d4bb9d0e8106c56a0c40205040008040e8551a08a744881ad8add188782450b490087832dbfce9aca000009f09d12206b62b74621a09142d24021a0b436494969542c2402160800042c1d5291fa87a99),
  (0x2d0f4964a1b90c9248191109c551d11087979,0xcdb6d8cc123ec13ede4f8c74601e89c59ffdc9ac061d96936d9c6b08b030e48e2014f5c3431d363880673da91a0663ba2766dfd7935b6605a8c25f61c445998051081ac71a7263ad86ec968964686acc79ed45ebb526b6db3377dd8524932e5b636db4a2e4d95e7d4a11d30da80b702a39358c0afbb24fbc09cb18c51dbb24fbc09ceb9e41b15a8310d81d856254b20ca23b506fff1cb6e00090b2401da80b1aa5906511d2837ff8e5b70004440d6c53a30ed404e0),
  (0x68c1d414ee68385af122664d9fb07,0x1b30cdeb03bfb3b0c9eb03b833adb1b12bb052896db19b274a953a6675998d6d3a69b53175d827a4b000005116b2c92c529671846bace0182a741690fdc265b6c335d67354953a0a2e9451a314a128a68d4669cf03754447a7ae3d2a4e6db0c4d2a590f59d031e82b0a92),
  (0x6cb8e288f812326e81c3436ca9c97,0x1b69841a7fa104ec0deb08feb3a069651aa50434b29ba800004d841a2fe6b5b0e9390000a22d4d6d46c274952f02674666588ef012db1896347efcb3a0bb0ae9a6ccc4b11beb25b336a588df593a0d2aa359f2b19c6554d664a00002742c62fe0f5aa8000029894ff4189),
  (0xbfddbb266b595d7afe1c4bca583d7,0x1ada992400024c241e1c9e44bd00000511324800048847929d1bcce60c6ed3b74429d603622dc96cb033769db6374e9b666cb30a3404a7c7dbc24d6000013c5b6c668b1f6f0966de99abd3c3cf676c063b2ad056414eb3336d5e0c7e5764d66c33705a2ca4df2db6db66df104c0f17742a4c740b82f9751acdb6c10cba9acdb6c618705892),
  (0xf386f751952432c2ac3c6a4b4658512f8,0x1a000049604000096c0800012140400009320200004b50178a0000488805f355528c59100012c814900009240a4583ea4a53c0000a30a53c0000a08332000257029a000123814a780001470611a0baa89449000091408f7aa94f000029294f000029889a000121811ea6aee983c60fd633647b944b93ac94f0000298cc80009340a680004b414a7800014a197a6568000014464400049606480004ac1000005185aac76ed9988895761eaceca00009382940001214041e915a268000494120f52f366800048c135b43609d6c717499000280402938ac2900004920598e28bf6eb36d9896454),
  (0x9d31bb3c3c244b3b3b2927313442a3748,0xd36f746044a96c194476a0dfffe498583aee61a68a80e128da4b600001497ba302254b60ca23b506ffff258b0487b2ed8ce86c66cbf2f10596c18ad6d98c0994e8ca0d7d468244000488466da134d6db0cef11c5a25b7ac33cabaeb6675ff19f15d3ad81b799a34188b7e7c849a0c771db34365b3198d776b640274e8000385c0100004118048362941870b802945fd0d685e851c15b05dc144c0a9ea2fe8),
  (0x1c462184b7732419e0632684b2581c425123fc63a,0x698e9106c5350623d0277fe4e719358cc00011d8112f9c81e2bd2c6600008e40b286e72078af4ec22943579580488496114a1abcac0252088a91450af98d422e7a4881b56c57fe312c5cf20d8a3506258c22e7a4881b56c57fe312705cf20d8a35062430273c83628d418938273c83628d418970b969d4d1cf20d8a350624880001245ee8c08952d83288ed41bfffc9040bdd18112a5b06511da837fff92504f746044a96c194476a0dfffe4a85cf8c1891ac8a288ed41bfffc92828b43dcd422e7a4881b56c57fe3129845286af2b0094bdd0891aa4306511d2b37fff92617ba112354860ca23a566ffff24609ee8448d52183288e959bfffc9782e7c22c68d04514474acdfffe48c141ec59104e86673c83628d418910c6c328d0f742246a90c194474acdfffe4b1663df752d3400000254224361f897ba302254b60ca23b506ffff24c2161eedbeb3a036751a67ba302254b60ca23b506ffff24608dcf8c1891ac8a288ed41bfffc9627cda334d198f742246a90c194474acdfffe484173e1163468228a23a566ffff2489f6127924b9f08b1a34114511d2b37fff92973e306246b228a23b506ffff252008fcb91cceb639e41b146a0c4a84123228),
  (0x6c972a5252572a608194be95575f5a2f8,0x1cf20d8a06a0c567413e55baf0b3800009cb63a441b14d4188b602c43cb01ad16749406e2cb4d04c80004f121a23d104b41320001344d2aec3919c00004e5b31adff1e30553a02e3f30926833000044f01623bf4fd5d960ce7906c5350622680b364aa05b72fa75cac74883629a83112c052200044b01778c53400002742f381474883629a83112405220004490178be5ad3a241b14d41888e03ac4800111c05ada8c44e68000222808972545a2d9d8cc00004a84385dabf3e1d3b680002208087b92a262cce0aed5baa029),
  (0x354d44355f443ec8eaeb378c526eaa298,0x68351be23d164b4000005111e55d873b3836db11dff17f4c53a2a0d9027d6b284653f0000a483594c09cfd3a0cdb11f4142ab8a5b66d6c3004b869ce839e41b14350626502e8906c5350623780a240008de02f2ca69c6580002789d220d8a6a0c46d017196000098c0c880011b4060f15035ae32c0001344e9106c5350623580b8cb00004c206440008d602f6d3b027600d7929ba44cef2874483629a83119c051200046701d2aa69aa70000274210f14ff5a000005114e00004d841ee4f8e4cc84d9d220d8a6a0c46101488001184053a55bc0633a07871c292),
  (0x27cfd4915682dbc34cb23e060161bd708b11c469a,0xd07e02a164803acc0111035b14e8c3acc0135941ae7906c53506226c026c0a0001d6200800040f401106c52830eb10052a016d0d73c83629a83113201000044c8040003abc018c1400020760088362941875780250143e48d25115cf20d8a1a831348148588573c836286a0c4cd0174483629a83112e0134162400089700a5e0287c93400004f18cb00004f863273c8362b6a0c4ce0632c000133818cb00004de063273c8362b6a0c4cb0174883629a83112a018cb00004cb019100022540298c24a14994d1000013a173c836286a0c4ca0400004ca0400004da05cf20d8a1a83132405d120d8a6a0c449807400004c90189000224c02f768d2a454ee32c000135813a441b14d41889100a4400089100d1dbed0af2a9d251214e8906c53506223c0244800111e0178220be593632c00013c48cb00004ce04e9106c5350622340248800111a017e1301b034b44c80004d120f8ca0b99a9e6640002726b30e39d17144763273c8362b6a0c4e418cb00004e418cb00004c2063273c8362b6a0c4fa05d220d8a6a0c44380519600009f40c8800110e018c29c5d02c9a4b1939e41b15b50626e0c65800026e0c65800027e0c64e7906c56d4189ec0ba441b14d41888500a32c00013d81910002214031cb7b5cf295310e8906c53506220c03a89000220c02f8cc526364e71eb000044080422598d23946ec239b000047f011c65d9667312831),
  (0xae746650624f4d676e92687045534e498,0xd000013214254000264221612010081037580b945fcb6cd9c00009e22aa696b1faf11a44709c00009a22b9c3590670cb31db0c4fb9c0af5aed8531d08584804241039293e6693935b6304d2c2c48027c116d8c6a64b0b12009f047612a000136132804eb06b93526aa109d0000990886bac047f3ae549424a000149109d00009e229975808fe75ce842740002688d6f52c29fb6116db425400027216492169b618a18eb6610aab03ebbff935b6cd8e96652cdcf7b116f5985876b0769162c63998dda6a7400baad51),
  (0x4d57332935327490ce816743604335688,0xd60000278b61ba4474d6da9c00009a2646db4b909d98664a51b933a6619dfe74d3366c403e1496cc69bc84bab3a0c51854a1ab2b008540803521449aa8ca42c24021302000013081206870eef6549424a00014900000508485848042204000027e094150e1ddece821612010781000009e821b5225e634b66f40000136118aab71deb9fcecc0659739c150111d042c2402090206c82ea9452db0d66aad01cde373a5f66c4769211d65085848040604204677af664),
  (0x35403e42517db9555733507d1f2a34258,0x361952bde27353ad8cd99a8dc6f865b6cda17e9e6f694edb633cb5d0e58b73b09500009b8222b8a01cd549484e80004d414d00004f8486b855240000298c24a000149213a000133053400013a129ae1755213a00013104cd187b5b6c00004f8436f7728a6274db61b14562d6dbd0000134592bb8c04ed909d0000990a68000272d1b5d958275b092aa69983114ff5b66061946bf93a4ac0e154),
  (0x39677f5b873e3a5dade23c7c37337c3c8,0x6d9a344a953b4676cd0b090087e020899544ceece821612010f40425a088026480a2d914d0250d5958043b010308a35a10b09008720212d044013140453ffab276ccd044f5c1d459db30196253fd7a742c54a1ab2b00866020a5a9b092800052875a521612010c404000027208797e73a849400028c200001444000028c3a42c24021780800004dc1035353e276d8c13c26be106761250000a63a9800004cc105d82624b3687284d9c56ce60a95f8a80a9dd442c24021280800004e84175c3492db358e509b158d9),
  (0x983e334533602e3544386590cc60443a8,0x6b00000288ce00004e84c0000284279549176ce6cccd5ff1733d53a61b5a15dd8cb6db36115fc90fd453a31b59d7f90cb36d800009cb31dbf903084a758c4b8d0b24d6cc5bf1380596c7a6c49767375a34e06718dd8c699ce81286acac0203402320a17253552525a08802720a161201016010409fb06a92000014c61250000a492d0440137050b0900809008284fd8375510b090080700809d978a4b6c66d08a5815eeca75b60cc8760ac12),
  (0x230e05424759fe063b180b59e2e3309d165d9,0x68000014447b85d393b6db0655081b33a02ba02e0968f892faceb4b411004da04968220098e0285848041c804a292d0440130a0148e054d65000004cc1250d5958041b80406055ad2d04401348125a088026180a16120106a010000098824b411004c0804535db7d6c5411e7e7064ec067b0c3d2ce033d6d0ce6749682200984092d044013d8142c24020b40200001321192949d68a82a8fa713b12d044013d05b322847b06cce01d45af09d115896822009cc0896822009e202504be9acd67000027c26ca97412fa),
  (0x31bcd630365e86ce9742904f4786f291e82e9,0xdb00def6f83daa292d3d8dba3a42c240217c020001c910029435656010be010e80520d8a5061c9100247834000040360050b2401c8f0022206b629d18723c008e1a42c240216c020001c8d0029435656010b6010000806400883629418723400963612a00013081114214d0574167054a1ab2b00859008940a68e6c2496d22009f8296822009f0a5a088027e0a5a088026580a5a088026d80a5a088027280a1612010ae0112d044013460124e13c6a12a00013d0400004e8400004f41000013240400004d901d0000138c05286acac0215402000009a10086a70fa4eaa6b09d00009d829a00009b092a0f09f881d9d109d00009c829a00009908f4c23fe954edb06c3a6015e1ea613a00013505340001345a9704e1e2984e80004cc14d00004e5a9701d8729d12d044013e814b411004cd014b411004d70142c2402124020939153612a00013e1000013e12a4a1ab2b008470080c8aa5a08802790296822009920296822009a602858480422804000014905361b740d467523fa),
  (0x18a50461f12d3d229a20090462ab4c62ba6e9,0x6c0133667cc27412d02200a62858480402075000080409b3ab40e28a4ec5657409d00094e9d466a0000acc2728a16f0900ace9cf20d8a0d418a22e791035b15ba310904e7906c56a0c4241414f49b09cc42c24021d402600010ea012652c0e4ee94e82a968110050850b090082824a00010504d7d5408000a48c8a283ba0066f3343f5b2ca2740540276ba8ce8000298c2728a17e12014c40000298ca708a17e12014c439e440d6c56e8c4184e7906c56a0c41848a7a2704ec6740001446139450bf0900a22a873c881ad8add18810b9e41b15a831021408a25809467400014984e5142fc240292000014994e1142fc2402921cf2206b62b746218b9e41b15a8310c542289602740e891035b15ba3104454547012),
  (0x5f533bc9b7770a04b0733807d63c9c15158688a3a,0x1ae791035b15ba3100c050b0900806028584804084010000e698014a1ab2b00810802000102f801106c52830e698012cd9461342fc240288c24a0001446538450bf0900a22ad288a10a85848040101000080202d0a94d28c26e791035b15fba3149849cf20d8a5d418a4ca708b9e440d6c57ee8c525cf20d8a0d418a4800005185cf20d8a0d418a70b9e41b141a831458173c881ad8add1887c0b9e920dac507b0c5385cf20d8ad41887c0b9e41b141a8314f068beaa1cf20d8a0d418a50b9e41b141a831448173c881ad8add188740b9e920dac507b0c5285cf20d8ad4188740b9e41b141a8314d062b0caa4a33a0000a48e7906c506a0c5185cf20d8a0d418a1c0b9e440d6c56e8c43605cf4906d6283d8628c2e7906c56a0c43605cf20d8a0d418a58345865d04a42c24021902968110050840002190248777ae7906c506a0c53139e440d6c56e8c42e05cf4906d6283d86298b9e41b15a8310b81256275c9d021612010a81000042a042151dd5cf20d8a0d418a782e791035b15ba31098139e41b15a83109814a2b3ba02542c240201e008000100f0046d0a8cd400015984e5142de120159d1cf20d8a0d418a582e791035b15ba31078139e41b15a831078173c83628350629c304a0ffbd12206b62b74620d02d8a16920106816a915513461000041604a106447b3b19d000051184e5142fc240288aa73c83628350628a0b9e440d6c56e8c41204e7906c56a0c4120506551b519d0000526139450bf0900a480000526538450bf0900a49cf20d8a0d418a182e791035b15ba31038139e41b15a831038150caa36e81d12206b62b74620502450b49008140d4553892),
  (0x2410c8e472888848321910474c15fcab6da39,0x35b66d90b0f083c6293581503779ae6b5396c01ba489840d30c11d6d805abc382d02845b6d82039fd1c63269731d00771e834c03b8f434c02309aaa48d3017f2dd2d93433612ed9b80dda59b142db3701bb4e883629418737400c0f800a2206b629d1873740088d2e1203400039b6004859200e6d8010001d03a000b939dbb1122206b9e41b15a83102404905270146500a859200e6c80111035b14e8c39b200525273b76224441ae791035b15ba3101c050b090080e028584804094010000e6b8014a1ab2b00812802000103180120d8a5061cd700243c324683039ca886b9e41b15a83101404000202808000408c01000040c20050b2401cd5002969100408c0111035b14e8c39aa0045bbfcaf60fc11b88),
  (0xfaf604088a1adeae9dbbe84957be7,0xdb300000a48000123040935c42ffd94eb66a805d80a00cb66d8759647b1e5a75b600dd516bc574b6c60498102f4648e740ad78349340236ec04fb659b00001244d1137f5aeb6f4e660000252065f0f153939d010a65cd1ad831aeff9d0935b630397e5fb532cd9b027b6cc6375a7445011941ac1ddd80a2435b3613297f8d8c8),
  (0x7c51443b431d2e3e432e4f634e6e804e8,0x1adb00008182f5000004984f111e3925e80000005112f6191319db6d83740c8531f59d6db3031e10d465b6d98559679bdb9a74002851accc126633a6b619b69b118ef25b6db19cb4abab4b67404856ac8a0d000010381064f551b21a68a0000102813dac5491ff2340629aa2ba4f99ebc44d0250000098824e2431b5788f18a74c00005675b02ad7565c0bed6098547603692849cea027d071),
  (0x50ae65e7cd9f36b55d83b78b54327,0xd068ab0a18d0062a6cea9a029400004c41b180f5bd2ad400001270526da8e64edb601824a8d1633b6d0192a341aced9a19e24a8cf933b30376b1c7634eb6d9800002542931196425b6cc6000024c34311964274db6193072d34cdb64343467896d03369956c7f4ce1bfcc6643a75b60988ca359b6c85e18f4),
  (0x62899a75edd53e86b34b45efa2227,0x3618dba187d3ba02bf9dd6011d2a591059d6c6a0aba9adb019210deb6db01b6e49464eb6d807fe69adb6db1bbd92dc96db6d98c92a7dc4d9d6c0d5a09d4d360634853a419584d130c134d6db0136a6e724eb66061265b4d6db1b095f3ebc4b6db366374aa31ba67416272d0),
  (0x9fdc638e3c353e46394645263264b9348,0x3696888023f02000004d840000053114b61de514eb6c00011e814b488021880a5a088026420968110051149ad6671996d2d110047605802969812929d3625a0880268825a08802620bcd657bcccb6604da5a328c4a75b1a80222b849adb6064a19dd0596db66c26dfa3f3fed3adb60023084364d6db6c2bc69e43d74b6db6c51b1a790f5d3a0114d1466b6d419596d15b000005116800000a10dab39bb60000026c2c4a964194476a0dffe3a2e40013cdc91249d6c31b1987d3a),
  (0x3697c6a6e1918d54382b8a5183f243368ab19,0xd000045f01096888022f80951946812d044013a81716a141194d02a52a73bbfd5244b4088029200001461a6777fba00973f461c96b6d950000027c2932a98f8d9db6c18d52c83288e941bffc7474800218c0d4a885a76d81bf901fd8a7409681100511573682a09334a83304675b000044b0100968220098c08d5260d1acb6d80934b06e2d74e812d044013304314e6aada5a220088a024a00010e40400004c410000027a0d2b45baa5a04401496c000110c052d02200a62969100437014b411004f8425a08802760a5a04401461499b59badb4b488021a80a5a08802742096822009c82898383a),
  (0xad568419d53bd37f2df48af3ecaf7,0x35b36c46c092b6edf5c062d6cdb1730dd8a77085f28ec623fdbbaddfd8fb8b8e9ca0b8a5505b15235b1b216b8ef6e1af844dd5b1b2c0929a81d38662db73c1800159d00c3989a7b90866a3b6001e6a7e5fbb2ac65c74096adf172d58116c62243ba0ffde8f331d1b03a35f620d7234d83d3a2370108f313436308e6a95ea895b53516c651a6a95ea895b5351d25a440102e011702a46506c20a04d4650),
  (0x2952585c3131539657373929414222358,0x92c58d6b74e839f80010d8112981ee9ac1cfc00086408904a4525c2200e8000092262949b03380ab87f786e9d3141a2891946ca00009082ca075d7174d9400012e10000132173c60004c8416237364b6000012a1684c92a3f0ecec352ed6b0b529d803199bb96e3ce81703774935b6d81831dcd3c65b336cc52cf2f4434e812b58d1ad8c44c71b024),
  (0x393e3c3e1f9dbc3124295c6960603c328,0x34036f08c00f9a5a01bb193ff1a43ce0b77e585e09c88e874300020b80b61a0185063473c60004e419140001c5a00800009040a4cea9a39e300026e0800009b820000e2b0069400004bc1306ab5a542653a1889704bada19d4825d6cccce980000ace801435176fb4ec0ea0c0009d08db4c51a2eb2e741a9d318001361139f09b84a889d318001321d34aa17386736025bf821b90a75801685f3b32),
  (0x37417e626a2a548a667e3191942f3b308,0x300db76960edb4e928d141b713fbc93400004f1119600009d820dd86b711329a26800004e4105bb4adaf2a672232c00013704295c2612dae9d39414997d348cb00004e8416155864b61cf0600056740003924012ad3252babd9c0e7e00042d01134ba40a214a7719600009e200002788d0aa55b4d089d80192969cace254b20ca23b506fff1d2be000abb3fe1e2a746312a5906511da837ff8e95d0004a1202493404b26068d96d8116ec1bb9ce9d016086c7a64),
  (0x5e1e5a696570212d2a262e367834932e8,0x639d232f00005647eb69ea136da79a4e9288cb00004d4109dc5969a00002788000013304588f44129a2232c00013105a58fdce9acf3925b8880272db189b6ddbba914e86a595535b188b17ef5b1b2962fdeeb6019c369ad80bb256896c3602136b2a33a46000117812296c88022f02bc5869a2a09b0d9dc2529c23e0001492538452df2200a494d0d9dc2740b86cd4eb2),
  (0x9a80873629292e5f5f293ccf9953873d8,0x1a1cf0c000a70f2800074b802000013504bbd3d6854000014a1000083b00b292a9c5164e9cf0c000a309cf0600054849704de6859d0151410e7a06550e5aaae52a84c559129a49410df266740e7e0004178044db5e9d89681cfc00082d008713f0e459b5c4738774eea08a28509a8ca6800009a2465800027c28cb00004c6051925b888027c21e89e1a9c80000274200001308125a088027424d6a2f6e8ca25a088026c25e18f4d232c00013212324b711004c84b0d98f25ac6a8eb25375ed9),
  (0x725d343f515a6e63795391a39ce9964d8,0x35b300004041056a1131a605d94e2db182aa7ca40d32c14d7548e8053edffe54868067025e0dc1088d6c035dc68fafd8126a26b6c064a406f9950a30d1c58d00004110444a47ddee4384248ed805183efb8b5eb899e111d1d73f000213403340a0000e20c004b069a829d0c00084b0093b0d000011cc04e860004248052d1100473016c6812d0440133407c534154b189063531d37e0008cd0e78600051154940003a7c01000009e82935eae7860005240000292000014c40003a74014b40880298800004ec1a0d7ae8540003a6c014b40880288800004e412ef835cfc00083f0089a4fb4d),
  (0x3429313c23293327223336e4a05544338,0x6cc6a4ec59ea4ec0762cfe274d98107fe12598db155e22a5033ac01da9d3406e7542258c0e466555b67438a123286806d4651a528071d9d0934350948ee2cb2a23a00008f0b1234114511dab37ff8e274004000026421c6d98601929d9891a08a288ed59bffc713600260e001b0b6f79d3000022c2036b2139a296008b2cbe145d8588e8c120a2f4364),
  (0xe33eb49f7897cca0bd4b244b94477,0xd86c0000052427873d88211361b8eb00c512a5b38b3d5ca2db3193902a9a4b02c1554740000778802242b5e1a0000089c08d0a12cc6a638cb001063418a0001dda00800008940acd128529aedd54c468000028c23a333bb000002888d6dac3c893b02c3c875c675b18106d3598cdae766104e80505c35981aab0f184e814ad8b4a686a000009b0c8893a),
  (0x392ae054518724241c465551403239e48,0x36c612e0d6985b3a1509402c57418d52c83288e94185fff2927418d52c83288e94185fff298824a6eeb600003822004389df6d6c60000e0780114277db7406354b20ca23a506fff1c0d00210d25d682a065448832e3dace81e554684a000041f010caa9a0d3080013c46786ffe12db3080013447956e4b0ce61b6db7fa444f54eb66d8cd5bae9a036a191460032d6c000112136c68d04514474acdffe38d500100000288a0212de96829),
  (0x478b940768a5b259ed537f131bb97,0x1b10a027e34000093c084b4220093c087cd1aa5a044014f04000101a01f143b5404000a2232319680800149228d46e839518d52d01100571d6a14517746649d565549cc70f5cdd59db600000a620001c25002d69aac9b93a185ee28ececc069d0ef3be9d04b408802988000707c00ea229d1a96808802b26852ee809db01aa03161833ad9804a1630892),
  (0x148a4742f120f6310e1c0dc70381e8f6e0649,0xbb59e451a45daceb29d3a003fcd8671ba951dcd8671ba9d00077468dd40a53c5bdae126bdd08a963120cf353268bdd182963120cf353268b9e3000268800009a209cb712af996f7422a58c4833cd4c9cbdd182963120cf353272e78c0009c800009c82916e255f33a0338bd0d68ec9a300d54d1bd74b0698a8f0e31fa75807174fdc41934c63232ec26ac658c6416c98faa7a9d62468228a23b566fff1c8b8008000722e002c68d04514474acdffe39170012a051a142598d4c722e002df3d1920d12d110044901120acf9e8c90),
  (0x151bc71291597c5c2a1492c5429130a066f59,0x1a06289d4aa6800000988225a08802620e8c17ad5465255b51ec9f7460a58c4830f3532b23dd18254b68c4830fbd32b27ba3052c6241879a995218c92a3e26ce832547c119d1cf06000551255dad3c865271999d873dce8a4a8f7fb2aed69fe669d04b4220096203b1269a02bf2fb090f493cfd8674045025a8d0065ccf34d0250b1191225ee8c14b189061e6a6565ee8454b189061e6a65674000024c254e125473f99),
  (0x6132293158557b7a86322d2a2f3730578,0x6800004984000107404f69bd3400a982851924e8276dcace8005d8c846cb62440004a44396481108a746840004130174a8c7751a34600020880b8470000930a177ebd3551a1000103c0580001221486c8b92a48d1800081a02e11c000258a468b930674604d86c9c12c629a1b2704e86135e41d1a18cf19264934304ebb42e1d96677f5cf8874e825a11004ac12c52989e8),
  (0x435487a8373f293531331b6aad4b2b548,0x21e8084776b3574f4e83a4600048c13e056592682a73f00021c80800012104978ee51532a49cfc00086e0296811005240000970a86c7728a99d031f383ba78a5b00fd61771ebf4e740f5345a49a00cf8e2cc632d0f7fbb94914a36617f882ff9d1c50f1a00001250594000109c04974ea68000048c1000013210000425014b411004c84e1ee6a5a02200ac9a6bb5b44e8114a664d99100012a110eb8874a829),
  (0x3a34318237514f2b299472cfeba56e438,0x360d1310e3bffd9d81eab20e65e9d0027ad61a994a6c0000ace8000040ac010caa382a7d38092dccb7a33e7653c0000a22a800dccf52a6000052409d27f732740230215493ac900c41675cf30002430230a000080f802341413a4e1234e51d2300024102915dd9de5d464d000004e85cf180013a11d2300025e0800004dc17e05059434e5cf180013613495cfc00080500a5a02200ac800012d04f3b32b278f0904664268000200c02e7980012b04948cccc82d30d463ae7980012904f0eac92dadb9828879b837249195b571),
  (0x9d39636d2f993ac789bf1e3328377,0x2688000107a01d1d187dd8a080009c88f57b682740114f551d359a8ca4e6aa3ac00000a226800005085ae2fb24ed8d991654aec0b3ad8aabf2c649525b0c2552ebab3a6370800082d00b229b35d04b1b8c000415805907195ec059d6c18db6a6f249adb3708000827009a2fa3e519152db3718000825009a12ed5518e9bce800004118042553a346800004108042df680126835a545f68012),
  (0xbb9c792f793629362e3b4c302e3e4d608,0x68000013c4e7980012d81000085d00b9e300027a092b72a9a2000025902e7e00042d807400004ec125267d9c800010b20173c60004e415121706e81cae291dd4d01cf180013a173c60004d41242f3d6685497aecf893ad1498b899c0d27c525c97675ababa210e9c660b67b5b20d73a039e300026428de8e9a00df035d925a07955906acec1b36dfd8e4a1d3a0940000841009318d4d0000027880000968238731a),
  (0x4a4c8b4d5159892a3f6d645e684a7f7a8,0xd6c6310367823c17fcb60128e6cb840bd5f8c749140003a660052d08802520af053537f468000021dc021154dfd34000010ea010b02ee7252d01100565a4a9149e00999d30000159d000004214015435c31d0914bd712471ed3b00d96b3faca08e755354200021ac0225d70c73f2d3a300010d20161cb5ad5fe0773a25a02200ac8ed69fb6cf5cfa2300010ca01132d68eb4ffbcec618e50c7e0b63be23a39e60004be07e140003a36004b829e3412800009740b9f80010be01f1494c),
  (0x383844545144534b5f367e625e972b2d8,0x1adb0c9a99c6765b6c2524d03a2d3a1a8000090408ddd54474000101700493a2b3b4900004054011d587fc9d04b4088029c2729e94d8000159d150949f9aba25a02200aceaf539776f58e1000100d00592e93ceedb19b3af3d69329b00002b3a342000201200b22a9386e346000200e00b2722a6988b3adaa2100010050044a6b7256c000029223000100300508980005313652eddd6c606b51b5b181d857c89),
  (0x2a98cb181ec29224b37ea2508542b8a8b2979,0x1ad862dd2a53b5952130e2db7ac14b11db8ce66a0e9d123b18b18fa073afbe112d963a6e02b1234114511dab37ff8e9340040003a4d00163468228a23a566fff1d26800e580a34284b31a98e934005cf7a1a0d000081a802e7e00040d40162468228a23b566fff1d2580080007496002c68d04514474acdffe3a4b001000086480234284b31a98e92c004dbd0d0d1cf300025b03b0a982800075b4009481526de868d1cf30002590200004b2040000922020001d6b0029684401244040000493804dbd0d3415000025702e7e00040bc014b40880288b8a7a1bd0d73c3000292e7980012a810000816802e7a5a1c4014973c300028a09cb561ec27415000040ac0173c3000286092a442ea2549000025102e7e00040a40112234602b3a06ae78600053848553f529b00002b3a01315ac4d2711266c0e59d94f0000288aa010f027c94a6e7a5b9c4014973d2d0e200a4804f2c1ac99),
  (0x514579e549d2a54ecd4c45b2d3ba7,0x1ad809552d5088c0002b3aa8355463ddb303b5908126d54504eb010accf35b014accf37408a14651ad8139194d6c04b9195b1ac554d517b7606b67e1939b6cd9c564942db33ad807d666fadb0000129020b8adf93ad809fd7a35b0175dccafc64),
  (0x9a753336a712a770b149e5cc4e267,0xdb0663f391408615a08e802eaa35b0139d54d6db6cda31d55b6db3682d2f0dd00b3a8d6c09acea6b60caaceadb55a6a45d47fdd800dac4849d80ad64584ab578b93a6cc4cb358d6d80f95ca562740096a35b01352d4),
  (0x5ab174fb0b20345cdd53872f1ab97,0xd36027c1a9d6c35ae48624ec0a57c42413ad884b000097084e5a535b109600012a1129a2e06b61a36d430276deb052494f9be67604bb5e90e6a75b0088c9092db017614930db3acd8c921146b6d813606bb126b1a80e1a5752cb363d3a1fa3045a702a694a1c1af3ac60b841bb1052),
  (0x3336403582f98ff8d4bb355c37622f398,0x12f974bbde79e7400bac23d6da4d000f5e4b2f2c0f2d7165390ccc88ec23800049a05a1761430515059415a71b08e00012581000024b0200004b204000090203a280000493010000251809cd6c425800049206440004ae055655167add5b109e000123819900012a8194f000029329e0000508653c0000a18327a99fbad884f00009140cc800094c0ca7800014c653c0000a0832d06bf5a109600012181910001288100000a22000014e1b72437276017655dcf0b3bab6213c00025e089f06bb5445b1ad724362692d884f0000958252be21349d6c0d1278425b3304d2aee7819),
  (0x46b922fead1baa6cf91a882a52227,0x1a019f9ceb40435c87049d2c432f19d128104a6869a000013c611600013c40578083cb2d006b8962d429d83b5b3933cd73a01454fd926b00eb78b17ea580116c1ecdc5f5ce87285194d004b2e8cad00000014c5ea976e80d72834274b16678674067e69a),
  (0x2927296e43245a95252f4e274c506a718,0x1a00974d0dac01474d0dba056f67c24d6d8e91800120c0485e290cbc74b6d81bb19577e417ce81ca2cea68a839e60004ba04960d9d549844c0002920e7980012d8100000a6343675d019aca4d627114729e99d01cf300025502cbb2eb0051cbb2ee873c60004f8794096a680e98c0009d0ea964b5680e98c0009b0800005116aa67bb6000026420000125813cdca0e49),
  (0x9b5efd258e57d15ea616b6ab14287,0xd84580004e8694034aa6ea084d80004d844f8365aa22084d80004c85a7b921d13d2300025180d9544d54ce803449e2096db0134abb9e46746c18a3d08a68d800001310695a2976b4d406d00aa4ea47e9f4f6766d8122db70707e9db5b3a46000493011b63f4608b3b006db73cd0a9d0018639392ca3c31c9c9d1a819a1b4),
  (0x302f16f0f584d568d066158a05a3b090ae249,0xdb0c8b8c664db7ca4e2958b1d00001da8800a963120c6a63b24c00142c240200a00a560d00001da780094b189063531d922000a16120100300561ae7980012060106052963120c6a63b23c0018c06b50906cd4c80080200010010046364584580004ca04a15cf1800130c043051105b415a73400004dc184580004c60400004c605cf180013040400004c101a5000004cf01000013ac046dd5a084d80004c205d3180013f81567000026a0eb47a009b0a300009f82ea0c0009f40a900002660ce980000aa338a766a930a300009e82ea0c0009ec0d200004c419d300001599fa743c93d4180013c81d4a29d0e64c26c0002720e82ecb00ce8213600013705a92f059f5a084d80004d41000005111ee47de499577332ce821360001310467ca019212a8997d9),
  (0x6b353c60a63a3f474a444422332e3d3f8,0x69831a429d2656101811b8f2524d6300a43d42996d8047084c1d554eb1a429d265610104452f4506b9ec6a08b29d3f7610e173d0bc90087093200d121a02166f13455a46804674aa035cfe4d2a02d44132475d445490121d01ad7ec8818e8d9893410b2c06f96d84b65d5e2ac0588e816bdb41a04cbe0f9864340d7c1f30c8d601b5ebd1b42d26b302eec11e120f2),
  (0x8f42b357cd1fa554d5a297cdd7a67,0x34000010381126fb7a68000020502d641478c96c00011210688e294d7f33b00ab88916169d36c0255d99a6ecb601a5dd3815a748400042c1342a86811490aa34608edaab4d25183447200968a8392a40d8ccbb5af9b9a7606d2eed6bc31a9d6660f1e3c616584a60ea73fa75807158e8),
  (0x2e3a43283c3e4c435e56b17d4c73464a8,0x1a6c010e7b3a69b0cc4efc9a125b6db367a4aa5bfd675b009fd7a35b0c457732bf1935b0cd79b6b9dbd2db7ac652e33383ff7f9d86696c5f3e386673b70a0858480415c015a4dd06ac58400042a0433349ba1a00004641634853a4656119061000109811a9b5cbec8d0c690a74832b09b0b2938ecfaf5e726aa011f388e3b6fa8115263260000a48051d388e3b6fa811d00f069cfd0695698b032e62455917e88b51),
  (0x331d6cc3516c6d3e243938272d3234308,0x36d8136a70604e80296a34dd28c690a74865612304714b534d800009b0c22e7a16f24026c231a429d2195848410c20fd6aba800009908553814276d08b9e85bc9009e20c27cf4a676c845cf42de4804d10613e33133b661154b725fc14e980b685a6b6c0d31f62144b6c312c93b4f6674045051946b604a4e46535b0c6678b59ad8d633dca0d09d80d2aee6159),
  (0x158dc66c8f3ce3f648258e87448260ad6ab79,0x1ac0201b4ed35b6039bdc02496cc04c5959d49d845cf42fc900950d2c22e7a17e4804941514d1510ad4d3de8d422e7b1a822ca74ff761261634853a432b0930c22e7b1a822ca74ff76123058d214e90cac24608c690a7486561278131a429d219584ac161ba2d378c9a845cf42fc90091080001221845cf42fc9009082000048415400002520800009340964fd8364a508b9ec6a08b29d3fdd84b1634853a432b096308b9ec6a08b29d3fdd84b858d214e90cac25c2000014918d214e90cac24b02634853a432b0938254c70e4566e75b0cc9d7930e7b25cb61988f65388ff2c108eb18cd8d747fc91a1809e55def752698d8ccadab54c4e796db012f2d435d95b988e8047eaf248d00c690a74865612b04c690a74865612c609d71cac5d268c0c690a74865612904c690a74865612455e4c39ecff2),
  (0x80e9e2e914912942b92b197517a97,0x1a60c22696a49f8a583148d2d493f14e808a0000486066681a9953ee954474000014217ab45bb6000026c20226e4ce24e80f0fab43f2abb1ad9d03c3e4d66067b933613a05289d94d6c1ac7423ad7ac0000014475c93089db6c00004f1012add7099d6600fd10924bcf5c5c719),
  (0x716ae74d2a19ad50b56cca135c267,0xdb4d89b59f5c89cc36000043080447d953967612a00013a1d694042b57534109d00009b0a6800026887a1c66a13a00013214d00004e4a68719bacc0164a69a061b5b24564b60e541243b3a61811d669a3026c4a192d818cad2b8cec25400026422500a4a68213a00013c4333f40d6c2740002688d721c8276d80c4aa2657674c62824b4),
  (0x6b3d4635692e403a299a714c21303a318,0xc690a7480cac2b3a25dabf292d3b31863311ff76f9d000002518091be3d340544f035eb2549634853a40cac292a3c0d7ac9d035deb14acb4d9864bfb0c961a76626721bfd6a39d01451c29e6a1250000a50eb4a000012540400004e6052e150a280005185b420000a22245266d851400028423d792ac9d01c25bd60349ab10ee4e6601ca1e6a14b3a619b7d8497a),
  (0x8ba9246d656fbd589e512450ad5665318,0x213a000137058d214e90195856762bb5d04e8427400026a0cc40004e3019a00009b0aaf5dae227cb06d3e675531a429d2032b0aa339aed7093ac690a7480cac2b3315a5dd99a31a429d22cac26d80a22b2540b3b09500009b0b2942b1a429d20cac2650200004bb01165d4d04274000264254488799a84e80004f1000005258d214e9032b0a4a910f3374213a0001344f0598d2565575f4b3a37220002588087443a9ad400002720b1a429d20cac2720800012bc0458bdbad6e440004ad010f5dceb26327410be92013211229b2ceb3a1b078894d12),
  (0x28a40b25841170ac4c2b1350aff5238b40bd9,0xd01caff396ce2d4722a26831a429d2065614c751ab4db6395b5ddf716804a1eb90bae01f623ae47031a6641c40a6e65f01ec74042c24020760085796646e035a93d22d8d6f3ced3ca8cd4061aeb1d9cd9fed4a12dfd2b8bb4740cfc24c2aec97d8713404f5293f3432a4c8d72294444aa4953b029c148e8000383f8005740a42c2402033002f7834000085b00a16480383e80058d214e932b0816802000102d00400020310023868f028000383d800400010b20121612010178012c6c25400027a098ba2ac2dc28000121a01634853a419584eb01ac158b9b09500009d8200002620800009d82000026902000027502c690a74832b09d408000121601634853a419584e901000013a4056e9509d00009c83ac690a7480cac2a8cd00004f85525a45268d),
  (0x2b1c76a88e841b80d9304e2b24853d288,0x3630eb83b64e80d54a681a161201088160001088155f2a95b9e85e48041e05b9f8001078173c3000292e5a319ba0cdcf42f24020d02dcfc00083408e387cd66e7a17920105816e7e0004160691c3e6e816554d05485848040e0494000207034ac72aaa49cf42f24020502e78600053173f00020502e7860005185928bbee819895ab89d6673c3000298bab8d293a0c18d5bb6b3146addb740dcf42f24021609cfc0008582e6adc75b6db6310d709bc9d003f162e8),
  (0xefa6fed9992e4960937624557e8ab5318,0x9d300001547400002542c690a74865612a174300020a80800004be05a155a42285e12012618458d411653a73bb0930834474d6b1a429d2032b0aca161201044058d214e901958551000082202abd23f5732b3cf42f24020780b9ec690a7483cac2b2e7e00040f01316db8508b69d39e85e48040d0139f800103405896dc284494bc0b951458f3a1d0c00081202985d8d514f15d142f24020380866cd000013304000013d0595d142f2402028086da42c24020180aa000100c0756267ae65529e06e73d0bc90087c08c94eb7773d0bc90087409cfc0008740ba53a8dd631ca708b1a822ca74f9dd85116abe4a2b18e53845cf63504594e9ffbb0a4b73c3000292e5a2edbac6c34c55bba),
  (0x190f8fc4d129bc4aea1b091e73f1d11cd5279,0xd66c0e65647eb6d9b365c534d1c9d0d4950b09008620200010c404caa5ea810001445a98aadb39310fd82299f9ca2e83f0002b9402006442e625a00944bea8cd400015984e5142de120159d1cf42f240213809cfc00084e030541db76606ccd48a8493082cf719d8ce8000288c2728a17e120144551cf42f240210809cfc00084203024723519d0000526139450bf0900a480000526538450bf0900a48e7a17920107c04e7e00041f0135a8c62759b06984537992db6cdb6d7a06069ab3a08ae860004190103056654af46908a1784804b861163504594e9ceec25c2e8a17920105c048450bc24024080c9dfee9b164),
  (0xbeca18afe12ccd2ccf9de146248338d1db379,0x1a39e1800142173d8d214e90f2b0a10b9e85e48040a805cf634853a43cac28502e7e00040a805cf0c000a140ad6e8d49a62c690a748195853142c240204c02c690a748195850604000204c02000014181825738c89d010b090081100b1a429d2065614081000081100842a1bd5d73d0bc90080f00b9ec690a748795853c173f000203c02e78600053c14ab0f893a0094a29e8cd400015984e5142de120159d1cf42f240202c02e7b1a429d21e5614b05cfc00080b00a0996ba0858480404804000202402000014904e8576f3d0bc90080700b9ec690a748795851c173f000201c0289d0d0dd8ce8000288c2728a17e120144551cf42f240201402e7b1a429d21e5614505cfc00080500a0d5d519d0000526139450bf0900a480000526538450bf0900a48e7a1792010060173d8d214e90f2b0a182e7e00040180543575d5401152c94d52000029209eae5604eb639e85e48043d01328021012cc63114934ed9d8ce8000288c2728a17e120144551cf42f24021c809cfc0008720283525467400014984e5142fc240292000014994e1142fc24029239e85e4804370139f80010dc0543525),
  (0xf4420f8372d88c0c43e0ed0f61d686ada4a91a7a,0xd36cd9c9d8b569269b66ce330c34e065bd18e3769343614ec0e3271243579d0000712b00098952c83288ed41bffc7736800216993434d8952c83288ed41bffc77358002034c9a35b303509e849a63661cbacaf8996366748bacaf899d73f000208c028c0a216480389080058d214e932b0868803a202b5402aca30842641ae7a1792010420142c2402084020000e23e00163504594e93bb0867802858480433c0142c24020d3002835c656bc0e04435cfc00081f00800040f8041c150b2401c474002c690a7499584334010000866802000106880112e32b5e0702235cf42f24020740285848040e8040001c46c002c6a08b29d277610cb004000090a02858480432c0142c24020cf002513fa4d1f348626ca309a17e12014461250000a2329c2285f84805115597950b090081b00b1a429d2065614581000081b00ac2b11c9ca0d7f8908514a309b9e85fe4805261273d700029329c22e7a17f92014973c30002920000142173c30002942e7b1a429d21e5614a173d0bc90081900b9ec690a748795851205cfc00081900b9e1800144811ab1bb14965ca83d38e873c300028c2e7b1a429d21e56146173d0bc90081700b9ec690a748795850e05cfc00081700b9e18001438192bddb3ca4d9026ce2),
  (0x44aa42342f242f3e3ebff9ba5856367b8,0x6c337187e3fdead88e92b60000888242c900715100080001082801589551a36000012c665cba68d82b42408896c6534240889d0035c968d6c6165dec49acd838ba08f50996c6c2a5d5fd50953a71400038a08004c4a964194476a0dffe3ba0c0011c55943400008a82e7b00022a08000713f00098952c83288ed41bffc7740800215651a73c60004d85958952c83288ed41bffc773f800206919a6873c3000288aa13a3094963a818001491d633361f33a6d80a08d35596d800008b09cf18001397330e0a6219),
  (0xad642e89c54c312a2f4f274e4e33353d8,0x36d0b00900a628580480524858240233020419db4213adb10b0480462040830c46c25b027ffa4f4ceaa00004b41004a8584804242006462956a9329e000052400009582000000298a16120108f801a18a55ba00004a410030e20325b360fffc0459d0061824e4b6007ff9e6ace845216048048412cb28d0946e4b29a0e620002789bec485d68e620002689db938693803acab3364674db60cb161769a6db0641741e392),
  (0x3d452f5c635d37453e4e56ab7a4c465f8,0x1a362ee9a3df9872db0ad4eef882d6c08e81a69f4d2c8d1cf180013c751534fa6964d18e98c0009a23b6cd3c3fba5b1d31800139299b34f0fee9d1834675ad5f49a0662260a854c35f2cd948c150a986be742160900882020414b0d39e60004bc1f15e1422e34e7980012d0400009682000049a04858120126812e6873c3000298ea42c024029c3cb2f15a3a81800144476a66fbd40c000a49ac762c4eb6c9550000235020588a61a),
  (0x2a6e2e4d2e421b2a73655eebaf572e218,0x3423556d689db021648038d880043c44170716742a316c8d92a04000524258b57268ce808ccc3de65b6c00b158047d6b4e834a28d01144694534000004f8485809009f0b44ac50973c1800159d5425214952f0067442c0120159d4aed7fe1069e7830002b3a0001c674002c4a904194476acdffe3bb7c0010ddaffc1953b198952083288ed59bffc776e8002c6f18ce0d7b82e79e0c000ace8576bff0574ac6706be2473a06d32b4),
  (0x7195ca834180ae4170421497b181a12084279,0x1cf0c000a4800005240000294200004530142c02402942000014b0542f4328858048051864526854a6c0000ace8a81fe83fee19b1dadbdde4e99a0ab2d364e6510853659d10b024025902a9298952083288ed59bffc77848002859200e38e0010000217b002e0b2a85812012b8100000a48000053173c300029898952083288ed59bffc77838002859200e38a0010000217900340595d0ab9e18001444859200e38600104033ad8ca04000524ed3916d275b1800071bf000b12a4106511dab37ff8ef0100042644750b024024f03a6254820ca23b566fff1ddfe000a1648038de8004000085c4008a38a293b6309fa2e4fb3a39e18001445509495d40c000a489e834ee81aa2a7da),
  (0x118a4601b151d8f6588808c6837151213e929,0x68021d8bad11ea09944ec07858e7e6ce83caa8d032847955340000026422160240264278958a92968880234285802402b268e4a9780b3cf0600056742ddaffc61d3b606254b20ca23b506fff1d83800b12a5906511da837ff8ef2500047ac6706da56f3a01f4cbd346c36452aaccb60af6534b2914e8d828296a1a2614b0511a0f41c91a0000094408000122404858120122405a0f41c93439e180014455e5000022a80e8a4241e8392),
  (0x3a8d85e2a8551968525ab82167c5c1109e249,0x1b408000a2285802402b23fd426c89d8ccfc2c78db6740d990994496ca2337b633a000012f04aa5a22008c408958952c83288ed41bffc765e00296811005384e34054b4100000525cf0c000a4a5a22008bc080000298b12a5906511da837ff8ecb40052d02200a50a8680ba018952c83288ed41bffc76560029681100518466cdf52d088025209806a22784e80968880229026254b20ca23b506fff1d938008876eeb9e0c000ace80007201000b1aa4106511d2b37ff8ef4300043504e2276cd8952c83288ed41bffc76460026354820ca23a566fff1de82000b3788357516ce800004841096888022302a994832854b8425a22008840800005240000142142c0240292a1942e800004a84018f74d520000930e8445415e49f0b1d2899),
  (0xf324fe35408b91a3f3fb5afef95ab1e90489,0x680440a1a460952da3120dde990110048c14b18906cd4c8088021505e8d025182963120dcd4c890c74161aeac9a00f9cddb1852d025182963120dcd4c8a36c2f13cf59c8ed51265e953a25a220089a020001da58009a0a78754c90d321427cabc28191a000012b8112d08802570274abc2819344b4220095409cf0c000a22a92800022380b8a2852077dd3d945294c09cf4b4388029296811005252d1100445014b4088028a0800005314a1ab02b00a282968110050604a398627535ff3a00001288125a220088602968110050c12a9435605601430479ea6ea81f172a480000282090b00900a082000014f0432e34dd7f0e08e839e180014455000047e079485804805387450ea6ea81eaf2e7a5a1c401494b4088029296888023d029681100528494356056014a14b4088029608a0e74136c8611d0d40ab340cab5de22),
  (0x6535dd766cdf357abafb85ce23c27,0x6891413a88ed1a00000938208a6a23b4d6f565030c9ba258c000005116a63ffd7c8670c73c0d378b4e8cc7845423b2d81b4eaa11201fa75818b08a25865b36d2a97e434da9d6001f01d893404b4880203e00aa34996d96db014afb22734eb60619c0091ac048873844b49ac1988bae0a786b3cb06652b5c14f0d679),
  (0x54dd42a8c6d6cfc0cd3ad5ed58297,0xd343f8be167618156661b694e804d40bed6802aebde13a62000272dabb5d24e80dd14d0a82742f0d5244b408802925342f0dd6c312d110047846080ce212db0d9ebafebb3a18c94665343191b14435a18c96d38027d31924a6ecdb39a5da6ebf553a018505650),
  (0x354589643150a4c4b11b0f4648412110f4279,0x34000072930008ab22b91688044d138254b68c48377a641c40127052c6241b35320e200800040450010bf40d9846d718b41ddf357dabf393f28f6a9555599a5e6c71d00473b29234031ceca49a1512d02200a229daaedf8194a708a17e120149253845286afcac029296bae924b0a75816fd8e79552c030b1724ab6a5ce8b0a0d052461a00002290212d110045204000112c0431a62e8a039a0ca000027608ed954214b404401590000ee6c007468cc6eb7561af89),
  (0x256094382b395a31247cdc8434295c378,0xd6c36c25a68d41940002032800cc3612d6800000a22000001421000080c6002274ecc4ed8626784c4d4ce8005cb5a92cd8c4c77ed6e8ce8d80000405b0010b967f258184efdacf99d0917c5a8d000012704251ca00010154005222d4d000012504000013c425a0880278800009d08000405300108924e12e7830002b3a0000e53a0010a4b20536e9634a03eb370b9d01a84b9ba6b60001ca5c0021c80f31596c1967878cd4e9),
  (0x292722376b2126222f49286484522ef98,0x7649432133a0079ab76b75c5fd89d631da53f94b339a164803965800448c1111a11a740dc0469a0133808d6eb8d48138274a82ffb6741d160004430169351a5282749a9a000009b0896822009b09a4d53a600002b3a151a8000406f00148a957b86000080da0022d9a7c4ec0d0b5c589318254b68c48377a642540123052c6241b353212a0080004069001122fde119),
  (0x170e4501b130c8942c150b0a03029a346d659,0x1a362bd4df8966362a4a9e5da674011603bea9603bee866333329a0cdabac5ccd6b3000005115aee65138c229a56233a0243f4e8963087c0072ce83a2c0008c2026ac3b46a8a033561da680000998219468887212e7830002b3a1542c2402046800a92a29a0ce63a5dabb460d33a600002b3a18952c83288ed41bffc7005c00090b2401cb54002c6a964194474a0dffe3802e00042ed5da26a9),
  (0x338dc6a5a383ef46462b140b84b31205382f9,0x94d8000159d0a8d53de24f31338cafbc020b32a7603d35a84a05329b00002b3a0f261f37b34ca885e120126810d689ae5e33108e80001224040000730900094b189063531c04b000285848040bd0012864c2129c948254b68c48377a6439c0152c62418d4c70124000d2035a848366a640bb001a414b18906cd4c873802000102ec0041ffebc933ae78c0009d8362816684b4088028c232a8a2d95aa92d011005649d99cbbb9c00012f816cc6e9d928932d01100565a93b250274e000096c0b6cc98f0c7a7d9d9c00012c816c74c60004f8754b4083d6ce000095c0b63a63000274200001445ae46164e0cb2aee2d59),
  (0x2f0d45c3c1d100926f44b459b244dbbca1459,0x1a09681100531353bb490099684ea1da289ea7568b5fbcf39d0150756534fcd2cccb3075e9590e740665938317751cb60c224b76ffd6bc423ae7b000229c029c0a7f02f8d4b4340a0b182ba2c0008a500808151db48dc91a000009060200004a10174580011460168a00004bf0176d23724d000004ec11532a16480398f8005c5000081a600290c1fc1a994e410000029200000a10a16480398e80052d02200a4800005141000081a20034060fe0d4ce8000026e08d50b2401cc6c00262837bc710fd293202e7830002b3a0001cc6400200000a2285848040cd001193e329ac873b36c643bf8bc59b30e23a0c4a964194476a0dffe380ae0004859200e62a0016354b20ca23a506fff1c05700034a37bc710452),
  (0x1a4469252f7b2924225b8d1b281b1b288,0x37450f8d28a9100012b047fcda500000998291000129047bd56b50b535771e962da89a4e2963120c6a638116000495254153d9d112da87a4c92a086ece80b183b50b0480474118f4b158c2a263608c52c62418d4c7020400092a1f0fe0b3a06a5534011a305ea9a305ee82cba8d05c7d1424),
  (0x48857f2b6d1730cf216375cda0507,0x15ff2d24b3a0d669e8d08a09d669e9a000013e112d044013e13444aa496a5a02200ae26a72545a559d112ed5fb5a2998cc4a4813e741bb57ed4ca674c000056740ccb19894790dcec608966535a2a7b88e8db5cca3926802a78eac53324ea20a5d42a740079b576a7d2d1991cc3ffc639b9d86619620efd18ac5611),
  (0x4454a42b28434f2c562e383238262a318,0xd10b012013b0562dcd4e00009040aa3289f72a9c00012f0400002920000050852d02200a4947b95d0f56f0cd35a05b92de139b361b2c4aaac546749681100531353c331d6813ee4b724cb40880292031257e5c933aa82c05f8895240858a4c1face8cd6dfe3ba658042dd8ea84553a0c094c6a68318502eb5ac63ed263b89),
  (0x462d176c2184023f012c8d8606b150ad6c259,0x6810b00900a22250d5815805116511191fd42c120111a01000005240000142125a04401491e2775ee80000445804312a5906511da837ff8e1a6001d47a29b7a88900e86254b20ca23b506fff1c34400200001444546d0f269203f300fd67415312a5906511da837ff8e075800118d52c83288e941bffc703ac00080a626a160120149312a4106511dab37ff8e074800118d52083288e959bffc703a40008670c304e818952083288ed59bffc7039c00098d52083288e959bffc7039c0008474eb84a536000056746c9f95ab53398c539d45f914e82a4a04a635524000029889681100531142635d06308d38eb31fe8e54a4e88582402398086354b20ca23a506fff1c2ec00204d33580ce12809),
  (0x6b7f724268252443eec1b8304d7769888,0x3410500002518080000090100be6800012840695a2a160120149814c2aea4000127c074a040005184aa633168100014216c51add96808802b2a04000531d451a4dd0eb27a64b88213face80e15512a9490eea858048050a050b00900a49286ac0ac0292000014c50b00900a30985329b740858048050604c4a964194476a0dffe387280058c46f0f50b00900a0408c4a964194476a0dffe387180059423787ba031aa06eb358d0b00900a48ce34009d002963120c6a6381f60004946e3754b189063531c0f90002a11b8dd85802402a8842c120112201d6aa5090cea),
  (0x37322921373429ce63f4568e542e6b448,0x1a06188223a704b0f40f13c7dd93258b36c94e81b570d341863c446d18968066789e00ace92ca2a32a762e7f00023c318000478518000460805142e1201182017a9db4d544a74980011a11cf0cba22529c23e00014994e1173ff00029294e11f0000a628ba7c0008b0948865d113a1d2600044847c34830594a708f8000525174f80011c47bdda546c8d3a0e930002289b0c8043648f7693da274e9981485824022cc036202f8650d941400c0aff538e8),
  (0x6b5fca36ea5bb3d79dea56ac94a67,0xcdb421ee4fd44f4980011d811eff4968929d096811005113a6300026c2abc561d23dc9fa49d0d80c70e2ed25a30a3bf9d9c6c0d3008e7353a1152284796534000027c2000013704253c5fcd5313425a02200acaa785b51b09a2261a092a2b7ec94951589674318cf118bc25e8c79575630c8fcabb9e0674c67dd8b4),
  (0x188de386a815c52328ba0a8340b4332406929065a,0x334d0b8480443c0153d25ab89d030000e86200152c62418d4c705cc000a16120107940052b1f5109340c0003a178005a963120c6a6382e200050b090083c6002aaf4dbf651921782402660a1602402660be9352c6241b9a99109005d49a963120dcd4c88480349a54b68c48377a6421a0054b189063531c16f0003498d6a120d9a9907840069352c6241b353210d002000107840041ff271cb3a4a0e8b00022a809ac3bd36700002788067866b3929a3a8cb00004e848c90bc12013a18cb00004c301734ab5fc36632c000136123242f04804d8632c000130405aff3a4d0a9d01b1ca4c93401363c63e4cb75fefd157524d9858e24a3e74e78c0009b82e28e8b00022280ae15ec3ad342aca74c60004d411310cd66254900000a109d31800133052d02200a4948866b313a6f53a6300026209188701ab2),
  (0x3f8ce1ade8e1344c2b11140e67f2625178ad9,0x96808802b274c60004d1d3dda614a6d24f8ca961adfe769519600009940c65800027502e9300023c80a3242f04804ea0632c00013ac05f19a000026c2000009cc0ba2c0008ee0242c04804e60400004e9017bd54c87519600009840c65800027102e9300023a80a3242f04804e20632c000139c05ea036cb40440159347681352740da03609cca3f5ec1b3aca0f54a695262000264227c610d5249880009e29681100524a3c610dd000009a2e7b0002338086c9d1284425cc40004e59e29b8afb3a0642c9007439000b25000083da002b1c62e9a060001d0dc002d0b012013c50b090083d600284e905e25b50b2401d0d4002c00004d1000083d20020ff679b19),
  (0x1c1185a381e9009e9b85b3b7160563fcf6af9,0xd6c0c38f13b032db6d98489679d445a75861246a5a1ac330536dd9191ad83033c500dca4d606cd280ad24a72db31b1250821cf2dd023ae7b000223c023c0a410143f00a8e73bf8d5a435cf6000446804000111a010000227e0090b048044fc010000447a005c73bf8d5a46eae78c000998262ae147057458001116017a0a87dd4d2a333c9a0000268c64e7ec0009883196000098828cb00004ea0632c000131405d260004448063242f04804c5018cb00004fb014c5759435c384453973c60004f8400004f84000027302000026180ba2c0008870090b0120130c0400004f9019bd8b2403f31223ae78c0009d0d2a214e8b0002214023d71736ba18889b1939fb00026c319600009b0a32c000137813a4c000883008ef7962975bf718b474c60004c84aa5f0db725e5292f28c64ea6c0009e24e919780002b2d87997d713d0e98871),
  (0x1794c9e32c9128442a180d46623148b89a389,0x3406d4495b4963a400022424d0f8a1b19d6c0001130418f3bd069ad8603d3010952726354b20ca23a506fffe44e06938b1aa5906511d2837fff2270200008f0d26f6354b20ca23a506fffe44e04181e18b11b3aa521609008d0a4328686618651a0c2266efa6833244653496998dc951d39661319965fc81cef2858350d618c760d46b0d90dc5069a0000112115388f3b12c30c3f0f885d59),
  (0x583c2b4a4ca34a3e2d3342369267496f8,0x1b6021604804a4a075c9313a00001150414051a52b04440534000013616354885fad800004c84d158b36c9db06354820ca23a566fff1c1eb00022223428dab3a000009a20d41f4f496d8c6c9a1ec01e33a0d8458c3f4d06ccb108e525b66d9b1c92a19a2cea8a04288aaea1a00008982000023e090b048047c158ecd12468216024026c2650c230714fa4d543323a97a04541f95263260000a486653297a04541f9),
  (0x7d46dd5b07e1ff5daa82b50b5add7,0x34036733e97fddc8d63303da53c2138326626998d9c3d11947dc8a028a2d80d0bfd2d65e1902b638e6c03c3fd2d65e0c644638e83428f0d000008ac0b8a1071a000011481000024a090b024024a087342a1288968aa48000014c48580480531512d1741521601201444dfba6b318ec50404e8d423f71d7a0896281d27602d902afb453ad8085812012448875c9312),
  (0x2aaa495a3c2432534fb7b0b32e473b358,0x34c045ca2f4d6a8290312cc6a63846600040000854a00221a76e4b0000005251e2543b33ad860000092270c2ec4d9966183b2ccebc374e838b0a1469281ca3b26e9a13800013c4099d98424a7000026886e952bcfacec00004b8442c90074e1000800010a5400562fd51ca169d3000012a110b2401d37c0020000429300158bd50c24d3000012611a164803a6e800400008522002282e3586564ca35c8dbce8000025880ba5cd24d36017682b41965b014aa0ad0659),
  (0x1f6f53737c36343665402f31b43738998,0x1a0582ec340000449010000456807454850c6824800088e022291e754d04900011140400004f8494f180f5b000013a11aa800004860481b6a3993b005c92a33f8cecc6d92a33dece8318af118c325a10b2401d40c002c12aeac7d9cd831a2ff772b929d0d98dd9c769a02a786a5d12c0000292c342c90074fb000800010abc005c125362999d6c0cb0bee0065b0604f04f24753a0a40c4b31a98e11b800100002154800c41da8),
  (0x85367dd97938293f425b3338445756368,0x1ad89c14b18906cd4c80260023543d1f32cd8192505264a769400008e820000ea5e00128a45b1a9a000026c319600009b0800011b040001d4b400200001330438175a8c8c000159d0000231808a82931dc4cf10857fc91aece8bfe358d676d80f33b465f294e80001110407a4ce9ad9a680008f0b1dde91fa4bd0c1953b6b2ceccca455be804ceb60000448412665a6b669a00023886e793cb12d9ea680008a234a9b9f2670156fe4747b29),
  (0x7c87c9cce24d535924553537757ec7368,0xd800011160100004778074109b17759d8148189663531c29300024452bdea3953ac85824023d0218d52083288e959bffc70a4400088960a7124d6c85824023b0218d52083288e959bffc70a3c000833e8c5eb2c6a904194474acdffe3851a0006935206259b35320158008bc23b35674216024027c2e513229b19300005084940dfa96a3460000a63aa847a9aab93e16798233b468c0001490f0b292019d0c642bb05289606c4d24b14d99d00001148100003a9d8004412705a69a8000227020000753900084f27e62519180002b3a00000990a9352c6241b353200b8008bfe35f4676c0676a128ee9),
  (0x17abab0344d1d9389824150765c1a97056509,0xd80869ba9713a6c0a58c4831a98e159800142c2402192800c083d2d526a58c48366a6404f0016e9052c6241b3532027800814b189063531c2b10002858480432300117fdd2d8ce8295c50850ca68000004d8400004d41216024026a085017002519180002b3a000004c8437aeba26cedeaa85824022a80800009e4086cb32c767b674ed8000114c050b012013b810d88a60a1e97ddced80d88a60a1e8cffce83290b012013611464da681508d6fc42e32a490b00900a494cb7e21719d00da27b72de96d8000004e58b2f49fab5fce809428c3f4d6c000013c476fc422b2),
  (0x724f27234b334ee129f0be5441231e4f8,0xdb60342c24021a3800913d5feb16740ca42c024028c2257569523cd4cdd7a52c0130b00480565ad406fb276c007b601bece8000004fe075328901519180002b3a000045e80400011210050b00900a2820000142104d35dcd8a7c78a4e9b42c12011bc0431aa4106511d2b37ff8e16180010000219a800c08eddd6c18d52083288e959bffc70b04000a16012014e129c01893aa810b00900a108944a15480000a4813cd1ddd00cfc5b4ae433c4e8000004c7010a807b5a),
  (0x30cbe6032138b4783a202bd1a8f821dc92e69,0x19b365080004e6561245a1e69d66c6a964194474a0dffe396a80040003ad880058d52c83288e941bffc70bcc0008e1714d449a36c6a964194474a0dffe396980040003ad780058d52c83288e941bffc70bc400082ae5ae565b053b58a2e74e9b0113b68d6c1ce4fe126b36054bea2bc9966c62917d457933a088156c0a8ccea1a0000111e01216090088f008000236402d2d26992d23661442c04804f1015c171055d94722a23c9aa8000009aa034ae28214829c1d6a92fe88a920000026980800005184000028a090b00900a282000014f05424e0eb5497f4474000004d1011a289b8e25e72a0431680706208f2f328b1476deb0000139c0442c9007595000980004349001594de60d3e16356171),
  (0x15d90a8614b964ba4b1f10116543a98620339,0x340055fb29252715206259b9a9917813e715206259b9a99178174e2a40c4b3735322f029c46850966cd4c870a00203a2b14968e78c0009b0b2816695a6b153a6300026421d9e8f5c4b00000292e786000524e98c0009e2299e8f5c4eb0e98c0009a235dfdd38cb6639e30002721dfd8afac53ad8000025886ac5609358c36e540dfd232c36c08eb6dce9ee9d5146354b20ca23a506fff1cb8c00222c51a36000048c114ab9ad5e9a36000048416a000009b0c8497412990b9e0c000ace808d0e602cedb31aa5906511d2837ff8e5b600118d52c83288e941bffc70be40008f164e805f34e8d817e276cb2),
  (0x22d398c9a298ccc29c2a1045e381b8d074369,0x19b6c464a44c295f79d21604804b160001d7c4002c4a964194476a0dffe398a80058952c83288ed41bffc70ccc0008eadd1093466254b20ca23b506fff1c3310002000043a3001356c3dfb2c6c4a964194476a0dffe39888004192555fe5a740d0a00008196002a414688a58a3e2b74d152509900009f0bbbf39d49525cf0c000a48000053109900009d0d1df9cea4e809900009b0fbc1d58d96cc6642bfb1e61fa7407b431c099680ef7f246f7d4ec266fedceb479d1b6a0c6f1524d1b02b498fee4cb6314c931fdc99),
  (0x488cd1c92198bc663faf6f1d2432e16870369,0x35b6da16024026208d0b0120134482e7a4225b0da3fd88506748581201228106685848043c30017189ab4d2160480486040cd0b090087820025e6d9c4b66c37fc89b8ce8d80abf5624d36124acfb3658d985db1c293a5a748581201290494c50000ec060016254b20ca23b506fff1cc9c002c4a964194476a0dffe3868a000473cd1f4d216048049c1000013c400004c4173c60004c410000ec020016254b20ca23b506fff1cc94002c4a964194476a0dffe38686000437a3d592e7830002b3a6254b20ca23b506fff1c3410002000043b300117fcab72ced98d9ce76addcca9d216048048416cc3abe7924d0000010eb4004d5b1de8cb4d819255671aa758d80f0c2af19),
  (0x5e82d77b312f353534358763845b5c4d8,0x6a8a216024026b02585142a9b3800013304e786000511559423bf73d4e00004c4139e180014900000a480000508485804805084a3bf73dd9c00009f0b5216012014c4f016ff25a3312aaa56d9cddfd07c54d3a1b0a87a9eb92d8c476f09b8ece80c1ac622e596c609daf7f47a7473c60004d85948580900988211466eda68a9ba6300026426766cc8692a4b9e1800149374c60004f13533664349d0c0e78c0009a2eee3ffb6586e98c0009c9ad711dd6953adb6cc51ea58abf8924),
  (0x88f27f692c3130545955b0b6cf69a7398,0x68e7860005115795c52640002610288b8573c3000292000014900000a508000051412160120145053200013f069170ba0c52160120143053200013d06219a6b454e7b00022ac02cd05b92de1399658364733a6692aab08d9cd2fe87e6ca9d04a42c02402842884f7ae7830002b3aa8222e4a064e885802402b244b01af3661601201491b000013e8136000043f300180caf2d0b6746c00004f605aa164803b1e8004000087e20030184f5ad6c00004f204000014450b2401d8ec002000043ef00119d9e713b66c000112e0136de6f0ead799d36d800023a600a90312cc6a6386f200040fd65e259b0688de341399),
  (0x3c6332315539233445262b316bda967d8,0x3553618951620bea926c34a7800014c51ada50e4e9b0cb129ed25b0cb254b7659d36212a0001346c2327c96c0a7bb37d14ca74013fd1a68d846bcd13096cdb36dbd4a9c6a8674d8aef968d360aaef969a6c35881e412de90b2401d96c0021624a83da33b0000ecb2001312a5906511da837ff8e1cd8001225663153d42908e842c090095a02e8b00022d403682a21a3b891a30a216024026980930524472e590a4),
  (0x498f6d5b4e5a224c2c272c326b292f488,0x34d8528000123072ba9a0000484173c3000298ea000012b0422236b9e0c000ace800004a4119464313b30510000950a33796ada674600000494118378292d8d480002530203f401d127403805f4d1b00000970879a3d92d846ca245c9d3615e21d1a6c0aaf10e9a6c32c40fdc96f4859200ecf60010b12541f8d9376a7ed1d4e9b0e2a29428d36394000092834a14),
  (0x9cc67a513362315247737134223639308,0x1a2ae7860005119400012740522000254227ad1529e00005265373f30002933800024d80a64000498449ea666eaa4e0000932029900012210eefe5b54909100012c435c88789d198c51256c259b1b9e60004a5b9a80066f4ce8c5110a4e4a346594000123c041d9c94d0000132115091763598a020005269000027888f5dcd62740000134650000489010b101b52586c924a82d0b3a02ee7da6b30cf711d14259b308b0f8804d9d360a2a32ba8),
  (0x5d3b5d2e3b3d4e4d9b60374038493a9e8,0x1a36748c0009108d8d561832db4aaddac0c805380000254204ce3314ae547958cc52b7cee7580d034e7681646b18761969fe879359b190e6deded211a22ccc661f3e2da15f1618e8db12a5906511da837ff8e7ce0010d51d9a048d1b9400012ac04c278ecd024d02a1b1aac2f658c0e9bb485a1e573ac00f2df2d28a5b181ddfcdae4011611d08a30a01053963400004b85cf300025c2000048204000012f812c),
  (0x53af2b59293243605d30226031384d528,0x694a00004b415141ca994d000004d85cf180013610000256080000998204fe535ad4b3fd172740000125810265eb08f4b265c7935ea99b093d611e667400002420816be3a686e7000048780413bb2f1496e70000486804d3ca95e21671bbf547229a7402d6ff4d1b9c000120e01046765c992c0d4952bbdececd837ea4c62b4e9cf300025434a04aea346748c000930876cd234),
  (0x44553a325f7ed762453f3a482f3b39278,0x6c049187e89892e08e812400025a0e82ea5a5934011b9ce291252ca6739c5224a7408a12400024e0afe39c11268000013e16509200012505f1e32e165421d73c180015c7518952c83288ed41bffc742b00083bb5b9fb1a674c0000567400e3343642fb9c3661664d4941f588ecd80e334360e6b9d0046e738a4474b6c36d2f9854d4b1be740f05eecf326981df9ce432cd2d828ee7390cb34e878b30a98),
  (0x403baea73333313a22555d6a7972262e8,0x25f02d9a550d535765d02d9b6da8b24ec00002889b0000132812164803b978005a58b6a2913b00000a4b600002630242c900772d000849507ac674362a134607d525b01d8bacc9d0d814462a4961b3099ec2f5e33a14af4aa68000049a05b0d51a305ea4b02d86800005116b175b933a10085848040688004ec5d244eb00001344d8000098826162236584b000013936000027c26c50446cb09d360757bd34d827468a12),
  (0x3e536868683b4754366a303c383f56938,0x6c0416faa9994a232400024e80d95ec38cfa746e500004bc804f535204acccb73800025dc027a46bacd9236a7600001496d8d8418b47c5eb6e75b60369b9aea6966d9b12c99d6afc6b9d000025bc02d825e82724d0022d169c18cb1b9c00012d601311aeb22eb729d1b015e80f24d0d8c4d45a6fa32d8dbafd32fac29c1856cb65a7a0a73a14538512400024180a3e6800001330400004ca046549000090202f7aa),
  (0x45271e53613d49534c4d2d61a3833c3a8,0x34049000097e03a915a008f52f37dcdd109d0940001217004651e8952dc05b000013e16954354bad96a02d9b6d83c84ec00004d874b6c1dd2760000149002091d8516ce8000120d004013392d6c00004d1684b3f11527005e90ae333a0000481c016d229e2a4a154da50000240a00b6000013704000013d044fd53b25a4a00000a30a480004a501433d71b4e66843a6962bb1b2a7636cc0944564f9),
  (0x3a3e454e745f5e934c8c2a62484f4e2d8,0x1a508fb6ee14018e98db22bd03de8c9a636dae5e68a6cd72d8c3325a19f68cffb8474b814aa0574580011e9004d4054634000095300b4284c17f05266812a8ab1524000244c0287d4c400002860800002920ea48000488805f4176000026702d08d52e768a08000122b004d80000996020456c1432740c5d4f4aa90900b6000026102350d52f776000027e08b6c3c627436000027a0813357bd6c00004ec10d6b0f1393b0118d29fd9),
  (0x7eb68af8b42df970a29465cb64ae7,0x666db1b2cd87d609d0a8ceb6a1d7408000a49bfc63a0496740ce2f17109666db1b2c44e0edf674e78c0009c832287a45375022ba6300026e0847a455110000014e174c60004d4168f563365209b07721672741a9e2a76b9e0c000ace823dc9f589cdb6c6daccb01dc6674d818700592d827896994ce874c60004f11a07deb46335c8e0c9),
  (0xb1a044c3a2f158ae4848978bc813794058449,0xd8d8952c83288ed41bffc74f700098d52083288e959bffc71454000a164803be980040001030e00179b516793cf060005677542c012015504a28d440dd056a1ee27606cf722114159e7830002b3a2a4a8969d352750b004805675922839159e7830002b3a2b244d47933b6c025105c838082d3a55cf060005516e98c0009b0994b22338759d73c1800159665bb435534a79e300027898cceec8b77be9e7830002b3a2164803bde80042d24944ec6042c240205bc002f1219b1dd9d08a216024026209e9d4d019eafd4ead0cc0000288b5322d),
  (0x1a8e472c4f1978d6cd379b9266a3596e04ee9,0xd0d8d43a931c96c66cbb779eb7676052c27d5c3bd3a00002518080000efda0012963120c6a638a5e000532399f549a54b68c48377a642cb001a492a5b46241bbd321658008000128406904a96d18906ef4c8596002000077eb00094b189063531c52d000219d073f37a743e0a42c090093e02f6b4e8d39e300026f02f0bf0a08f6b4e9a73c60004da0400004da0400004fa0442c04804fa0478899f92e7830002b3aaf28c520a4a8b95b3b4a42c012015a1114576b0321b4f3c1800159d6521600900ab0f28aed6064029d3542c012015c5098cc52ab64e74aa1600900aa27663494955e88edb6cc32cc65d98643e5631db42c090091a021a164803beb80050b004805640001031600171b31a4a36cd8479e0c000ace800077d5000b1aa4106511d2b37ff8e28b80010eed6063a69),
  (0x3b1b8d85b4ba50fe965a41c80d0250c4708d9,0x292216012014900000531a3c46c1c9d2160480483804d8c2ce4211e8ca160480482804d8d8a0b2108f467442c0240288956c7c7d71942329a17e12014942329f8000525aca5b8d3a9d0000097e020c42c240206f4002878e8b883297a020cc85848040dd80068d8e8b8833a3622b12a5906511da837ff8ea52001124aca6ea36000027c2c4a964194476a0dffe3a93800413f44d73c1800159d312a5906511da837ff8e2a18001000005141000081b50008cff31c9db31b6e6f57bcc19d156c0003bfe8004c4a964194476a0dffe38a7e00049a7648d92d800002922bfdd72967400690245e659b60c91bfe4253a36c4a964194476a0dffe3a8c800423bcf4),
  (0xedd44b4947374f29572b2e36343b1a338,0x1cf0600056758d52c83288e941bffc715d4000a16480380cc0010db50089d8685809009b409b1aa5906511d2837ff8e2b98001643253f3859d2573c60004c84354a9a13100013c4268c1fa9880009a26eb944b938076bfe0cd8ba7400002285002cd0950a6b501e1926b400004502005992da3284e692504b299d02b601f504a92331149630d9d03376e8abfb2d8330d4f2c6abd3a0f4aa68a825478c17a),
  (0x65292e425f38333f5c3364de33ac75298,0x1b4800025fa008a9f0f5bbe219f55becec14ed4b6a282553ad5b6504bbe929495116c0000284268f24ea2459c011eec25489e9d361acd575b65b63627bb0ac42ba742500004bb4013d990022cb5117613d9c34ec00011ed801d031b4fc5793cd2062598d4c715fc000a16480380f4001000081f1000cc5d02af69d3b4aa294281df3400004d8400004cc173c60004cc100001318103deab9e0c000acea1600900aa2542a9abbb3a5b50e89),
  (0x595e72ab51cab870d2489952af231a24d8849,0x6d9d20f6254b20ca23b506fffe440f00119e5dcc2b233b29e0000531d40000967008000381c40016254b20ca23b506fff1d654002c4a964194476a0dffe38b6600047a2693a94f0000288800005110000259402d0000e06f00058952c83288ed41bffc7593000b12a5906511da837ff8e2d880010a8d6fa4edb6751ec4a964194476a0dfffc881200233cbf2ff6b675b630eeb16ad252be0168c4a964194476a0dffe38b560004294b5212cec6357d0155254f60a000012b6010000381940012963120c6a638b4e000502399f5a2c815d16000458200485812012b20144c28d085809009ba023857414930a6aa39e180014616500001328131420a1c7104a9239e1800142100000a108000098c0800005041216012014104a1438e209d0e5216012014e10b10e78465cf0600056765000048060041a59b251a69a40001200801663fcc37c314d79d0000027609290b00900a1085887099b2),
  (0x12c8d10c301e8b70d83b0d6163bd7d400915e838a,0x6b6c95500b0645cb032db42c0240298a160120149008320e1230d4eb6c0104a3c88d352d808fd49f759d5400950b0900823f000c894f2422ca9329e0000524000000298a161201047a001a114f2422ce800de7ef65fa5b1b142591c1d3e74001055c0e5a53a414818966735325e0ca9052062599cd4c978210b00900a4d2034284b366a6411a8006905206259b35321b0800a90312cc6a638b8600050b090082350009772322ece873c300029c3ca6254b20ca23b506fff1c5c10002b14000208cc0022aca94d8000159d000025cc02aea0001c0fa000b12a5906511da837ff8eb420016254b20ca23b506fff1c5bf000238a642ecb8804ab9e0c000aa2000381ec001312a5906511da837ff8e2de80010a74bc04cb78075cf06000564000381e400105392ed2653600005674000096d00aa0001c0ee000b12a5906511da837ff8eb360016254b20ca23b506fff1c5b9000214e2ee09ccc09cefbca1d9),
  (0x3c994d6a31d1296d370b765e66457,0x16c74284e86b18c9132cf30c04e9d0e78600051859451641ab5d40c000a109546a5fdbd40c000a62b637b327758c63c91667b74574eb6c0d4408d4b5b6000000511d502352d85802402be0b6c021931138ceb6c05b30e8192db01448661e67439e180014c7542c024029c3cb1f15a1d40c000a2276a5efbd40c000a4b58eb589),
  (0x149e1ba3a1e4cedf269a4baf57f2bb00ac2a9,0x1480bcca453ad8550b2401c1a200092846fcc7465b00001c19e000a16012014c4000029242c24020a0c0026405e926a9d6cc1139b36674b6c01654c44487e742a4a858048050b010000e0c900058d52c83288e941bffc7182c00090b0900827d000b903dad5240000298b9e180014c50b00900a12020001c18e000b1aa5906511d2837ff8e3048001216120104f6001a103dadd0ab9e180014440001c18a000b1aa5906511d2837ff8e303800142c240209e40028b34364b1aa5906511d2837ff8e3028001a418d1ac8a288e941bfff209dc00285802402a1808bf4a8296742a8580480503010000e0c100058d52c83288e941bffc7180c00090b09008275000a1f0f712ea3d8d52c83288e941bfff9116c0058d52c83288e941bffc71804000d1ec68d64514474a0dfff904e60010bf2effc66907b1aa5906511d2837fff222c800831aa5906511d2837ff8e2ff800183d8d1ac8a288e941bfff209c400212daa83996873c3000288aa728c2a26e78600052400002920000052850b00900a50800005020693d032a1601201461f16432b40abf5301d),
  (0x430dd245f489890a6a2c93c482b341059f039,0x25000049a401490b824024d200ad01d249d0af29629119154900000a5080000149050b00900a482a2322e8651c542c024028e0c4773adbd42c024028a0aa0000028303a966b756e4ed8085802402a890a2443d133b000002820842c024029e0885121ecdd9db9e0c000a8e020348c487af46746aa542c0240294266f475a1410000a230d5b2cf274575af16740198e8d096db216012014441a598bc349aced80691b045efc6a75b42c0900926802d442c900706b8003ca0000828b000ac9a72d6d0b0240249600800002889a859200e0d5000400002942000082890008ce2f189),
  (0x3c383fdd7c79782a6f5aa1fbf5f33b348,0x66c06874c94977ceb60ae7903d8e96d82ee24d5e6e2f9d0e7860005341d150b00900a0a021415305634853a4656112a4004b73c1800159d55d40c000a5834a4463aeba81800149050b0048056595146a779e0c000aceba81800147049513d2f74a9d6559c9d9842c900708180021e620d44733b300000a0300818835116cf3c1800159d42c01201521750300029c24af36df756d0b024024e600eaa00000a7e0242c900707e800200004158800562b27a64c2c01201545b6216012014f404000383ec00110b090082af000a0c410a23661600900acb6c42c024029d808000707c80022161201055a001418821428ceb6d502ed029d09db60af6c05159),
  (0xf9fe7adaeca7a9453123ccadebb47,0x1b29e0000531d40000937400852890152a6000051114800024db003a11134d76900004a94011e94ad24e8d811d998ea5000049aa004d1ae2b724e360652b0e633a021601201461328942b415779a3bbbebc8364f3c1800159d1e80d984a8821396ceaa6e9582e83dad524dca78000146160bd6924a274daac2c3a6c096e53c0000a4b0b253b6719d36038e634eb2),
  (0xa79683a55e49656f474381ee79514ee28,0x73c1800159d42c012015e172d0400028a0c54feac996f00800002860b485802402b3abec4242aa67853c0016a161201060600155665dfbf4ec06354b20ca23a506fff1c68f0002164a4d9116e750b004805512b6accbbf629dbd03162c949baee7cc2c90070a38002164a4d8fd0e658c02e7830002b3a05d8578fe8ccb0804d169adaacc69db0c5caca0a5b8af3b29e000051154000093a4008a548a41694f00002920000149000024e70020000028c242c024028c200001470542f40000939400825216012014210a895cf060005674a843cd97dd21600900ac8f400a1261604804aac01360000146e01368580480524000105d200190cff9f09),
  (0x158bc56a25b2e69d036ea9da8cf6423cbcc29,0x1a336c458153466db2c52bd6f425a01489db63342c90070b6800200008321000a447ea097674e7b00023c9003c900a0001da3c00241c0152f1455190d07014810177c0574580011e380189805223991bb517e4680001205004000024fe00800012dd005d16000478a0040000944400a1604804b740146d93d2cfe3e189a000049f40138510b00900a67009905ce054b4880201140029358720b9a3a028b9e0c000aced2000093d802a845a0800050a0512be9b720e9ab986e3a42c0120159e5a08000506065c679fa62c6751be479e0c000aced2000093b802a5a08000502065ad04ad5d3167526461604804b4c01d5750859200e15d000448b976a14b88ef110158c2c0900968803aa842c90070ad80020b550c441f952cd260e8edb00000286808c426aa18883f2a23d31ad1d9a0daa86220fca88bc70f470ea31aa5906511d2835fff23b3002172ed429711dcf52fb1),
  (0x2b1ec5c1e37a4a1a39292290a342726c76439,0xd6512d02200a382e2a5dab5500000284296808802b89a9168ceed3105b7006936b187a4ec00004e4100000538580d62ab49d6ab0000137054a253000040348005a624b6b4b40880292d2d044013504968110051849681100531325a440100ce0014ba010c93ad80c4384a0212d8000014c598c28a0fe6759a5a088027c24b408802888c4a849d112cd2d044013a125a04401491b28a127444eb6d4326c453d6c000014446b5b69619398c859200e17900040000832d000ac494947e675b6062dc24f1896db666ccf0a283019),
  (0x504c59262a2ec22d29347883cc1c1c628,0xd042c04804d4128a1914d8c9800029434a08c8a8c8c000159d0ab510e96fed43b0a1113b00ebf8b64ed6a5afe2c93b6db0859200e1a7000400002642000106b6001588cd1334ce81993969c6b6b6b87e013801b654aab433ac02963120c6a638dc20005149bb69ad8052c62418d4c71b7c00095609310ca963120c6a638dba000549a963120d9a9900f600109dae4016a7419d143400e8a3425a0880263021855c086224),
  (0x5929304d73311e502b24393084a931318,0xd000009840aa017b3a2fcce96d4ba5ba73796d4ba31a7412d02200a108952e552d011005650b004805516aad4cd366e081b15ee122c57b64e842c02402989ab42fdd68135c96149d2c06dd59d6cc03540592096c007fe48acce9500a58c4831a98e37e800145404c9495263260000a48052c62418d4c71bec000a850132527400ade694f658c277717f769),
  (0x592a292a223a36342d332f81717ec4938,0x342525a220088900b3140a9a007c3f6fd6811721f724712abaf4d9d0160a4d346ac67e83ef092d602bcab103d6719ec129ceb6a741b00365564ff9800716a8e740e0a23422868000044501216090088a026a2fc55b2344b411004d20490a5ec71c21fbc9b4a0858048053c178a138d42a21e91152000028c296808802a8e9542c01201594e1429587aeb5898d20000284296808802b2d44877f19bd80ba51),
  (0xb6eb5ad62a1a2a6cb18aec8b1d387,0x683142150b012013305a194d094ce95fe23aeb4000029899800005185ee4dfa4fac4ab33546719dfe13758d3a0f0a03f2528cc01681ee73a03c262389637c5fdfbfe053a094e53c1a9a0636c888e5ad6371726fa270180001075e00148cab312967406126352d359b604e73d7592cdb18a339ebac9),
  (0x393a2f4566dd903d31305cb63a3335d48,0xa4b0c78a6b872ce801c73821618a54873821618a7411800044f0189551a245000022680ac2e4290f2aa6800001370400008960200002690200002770285809009a409e2426b400008b8600285802402a60d298a162d3027556625a34346ab3996c9d0736e9d1ac9cfa006985802402b2d0dd8e7007e79db6db18d52c83288e941bffc71d7c0008e3763791f21e745410d1a1a2419c63593a441d53b01ac9cece1a9c000013504052c62418d4c71d5c000a161201079200199584f789),
  (0x323b5e3646338e3837535a2f342f2d318,0xd01aa0f0b4ba76c06c26560fb9ceb60000486040173073a8765b0054bef4acb4e811800046d0189851a4a0628869853400004f10000013104858090098826879ba9a3a04bd76b2c99c999e294c9d33a19485809009b09b764d344b408802888547828b6121cdd950c59d3a0d8aecb28f659896485f74a74c31f16a469a54068898f12),
  (0x4c2530512d3c749b514e292c24232a8b8,0x29000049205b36318f24635cd2833a0540928d4b54909681100524a0a352dd0009874b496db3424773e3d8cedb1a5a22008fd008d2320e2eff54e800004ac1328000221c028580480538794f02ad2900004a415422697e6e885802402b29b1d6d93a04d8dec49d871b718719d00246a1a7f9f06993a2502a0c0d6c12d11004758074000081350009559b709),
  (0x50854597a55bb2a6fd832a1f1f7c501f8,0xd1b66da2e1eb554ad622c6d6624853b465611c523339443106c98e89875c15e66d0a9476cd9a1648038a34001338bcdd47628cceb638ead029080a0001debc002968880224200a270054c37e1474148c00022ac0298c6800012e8100000936024b42200936028c00022a40319a000012d812a968110050204000114e01a508521f4b20400001494b4088029e080002294020000146100000a7828580480518547f44b4088029a08974542c024028426865682af8a603b163a14262c63244e8000049e04ca9681100514128a78355200009340e8aa2697f6c58decc9),
  (0x2f2e41987fc8a55738572a32344243428,0x680177aeb9b2c4f37934a96743296290c8843c49a000004c840000139050b012013904c4421e253c40001108142c0120159d2c468b39676c000013505800071548003a42c2402117400283abb157d3a76cd0b0120133058859200e2a7000470d5d8abd853a01150b0120131055483d34d4d995bca41ea88e9b000005085edee164e72551e53b3a1b5741c70094a32feb0c7b7ceb66cc6cb2d3f4f25b3663641bc1140e6746d9b1207d1d2664),
  (0x845f842436451f762322a7bb297d29288,0x1a194e7b00022480b9e300026502433ba9a000004c840000131812bbaa789cf60004450173c60004c2074b456774b561fa27606650c9d0759d039e3000276092ae6b33337ec00001347442c900716280022474567206a9f6e852ab8a9a0000136173c60004c4100001310753324a141c64b400004c85cf180013e1000013e100000a226627afcdecc8965cbb45a7473c60004d8400004d8598b00f40d642597283ca9d033282c74),
  (0x1d0f0946080af4c8ba892f17a94bc3cc8e9b9,0xd08f9864f36ace737bacf2f4f5004741d160004650144aa8d1a8000118c06c5f85216554d000002689cf60004610173c60004e4173c60004fa05cf42c64804e41234311d4e400008be02000026e0800009ec0a16024026e0a6b490f740a2e42a16024026a096b89d340e78c0009982e78c0009dc0b9e858c900998258018a92d2ae7a1632402620a1602402620ea2542c90071718003ca0001092e00148c524c30661600900acb685802402a8800071708003a893ae10e052a79e858c9009d0a16024027422a000042498004d707547153cf42c64804d850b01201361d128d707523753a546254b20ca23b506fff1c81d000242c900716d8002c6a964194474a0dffe3903a000750000848f0008d707522bd30b004805646254820ca23b566fff1c81b00020001c5b2000856b287c7ece766ccc76d642c6a07cf16a800252c62418d4c7205c000a0ab83a90e29),
  (0xec590e8301a479c6c1d0842b32cb00a4352002fa,0xd06354f90d182258dcf0c000a49cb0f752059d0633a615cbb8cb43ae4060b3a70000e30b0005899b5d7f9b69f3a0290312cc6a6390960004086093929d20a40c4b3735323e80ca905206259b9a991f406348290312cdcd4c8fa02fa414818966e6a647d017520a40c4b3735323e80d209521a312cdde9903ce001a406850966cd4c84bb000d20a40c4b366a640f3800548189663531c8490002292846463a73a03cc28d004f30a6802578bfda9ca9c0000ad0ca6c0000ad080000531085802402b2d0b6a3713a00000717e800252c62418d4c720fc000a6a4a8b5b32af0f636a29d540134459109524052728c3e00028cb6000e9575140ce80d91487cb2),
  (0x3b0b10aba5ccfa12342d2a490624f8ec64479,0x1a0000485013510b00900a6223600d6821ea580a4e00000a50b68580480524d890c27575e67473c3000298ea18d52c83288e941bffc7028800224133ae7830002b3a312a4106511dab37ff8e43680010a7bc384ec312a4106511dab37ff8e435800142c90071948002c6a964194474a0dffe381340011e5e657e5b3ad8312a4106511dab37ff8e434800131aa5906511d2837ff8e04b0004792b47792db600ee4f6b99d94f0000282088a2c50402a536000056742a0001c642000ea000014904929343b500000a382293e7b13c63a0008000028a08a4d0b24ca6c0000ace80000e31b0004000014304c9a0fc9d0a8135ba0ea9b38cb806b1c1f4c8e04d8061185da769),
  (0x507f62b9a47b4d743180772b2dc77dd18,0x636319e08ffc65b21c18eb9ec0008c700c7028000381d4001130d2c148414e8b0002314024c6340000912020000127c04e8b000230c02968440127c0519a00004870112d02200a282858048051205454857dcf0600056754800024280aa32a27397442c0120159259a68fb29b00002b3a10b0048056840a689be8c93d8df3499c000124c049a5b110049301458df9c994d8000159d085802402b8b50a679ba10f631a92719e351076b30b00900a382000038ce400152c62418d4c721ec0009254a6f7653c0000a22a800012240432821205529e0000524000029200004870100000142110b00900a10944815),
  (0x2a0d0a82622620446d5eaf0b61d1d94464359,0x1a1b0000e373000423b7358d8343a338813088c0002b48098003b635ad5b0140573c1800159d06637eed87522c6a904194474acdfffc8e0a002c4a964194476a0dffe38234001752246a90c194474acdfffc8ff8029177eab24ce80280035b2149ca3f0000abe020fea6a099d1b000071b18002c6a964194474a0dffe3914a0004812c56b60000e36100058d52c83288e941bffc7228c000867586ec00011f5004122fea6fc59d00554a686c355e892b712d9a0000051168d20b0ece00d94c28e2d3a1b0b9046e632),
  (0x379cc3c2c2094ce0281c8d06e67588d8a70c9,0x1aca1c54b4440111480138544285a900001421d39e0c000ae3a85c63ae88a821b8d82b453913480000a48c451a9dd55cf0c000a109280ed15b3a8180014c4e8200014997a197ba363afdcf5b6db61358a07c9d6c378a17eadacd866419d85513a37a800071be800265e5412bab5b00000a220001c6f6000800002842000014a129db7b9b1b1168f39c4e8d8000e377000421f47aa4e2c4a904194476acdfffc8eb00d2116254820ca23b566fffe475805b00d19f5c9),
  (0x922d2633762b3422452b322d3c39442e8,0x18e7860005240000298b1cf0c000a70b5b662eb1561af432a92c2d234dd62acc4ad5dd58e78600052599cf0c000a62d68aceeb331d468dadb1b11d6e9109d615231ab00000149635ca28bbac6670de86b19b0f56cb389d1b336fb48a68d99b7344a3d897accdac5372116736cdb1eae57466fa7721408e06b4),
  (0x305935565373312e2b455b696c8b1c358,0x1a1b0cc439625b5200004ec10af1908ebd9d1b0b4a4718da686a000020ab40024e31b5cf06000567416f3f649267502c0000897c00b61037aeaccace981dd8fc184b60a3b1f8309d0058fce049a1b0d5bba11468852de8000005116bb527589df3b000044a60040e9e013ce68d11d1800022510020396faba256e729d2324a1abf1580567011b06aba4d95e4f3a162919ac5495822b5ae),
  (0x421490e372fcb4fcbe31278628324958922f9,0x6c000028209b000071f98002104994b64d384e7830002b3ad4480bac4a964194476a0dffe3844c00102517f76c19a0474dee4c293947e00015ca0100081bda63aab1aa5906511d2837ff8e10d000400038fa40016354b20ca23a506fff1c92b000238962d11d73c1800159000071f38002142dfbb66000089ec00b1aa5906511d2837ff8e1090004208d1d6e800004da04d8954a22b5e915358137a00000a6200000a30800005385edc31e4eda049a215366548a90312cdcd4c88d00803091e53aace8000099409b19a5cea90000263020af26885459d0000098409b334b6d60af26885399),
  (0x344b843d8bb6937b50601e387d2f58278,0xd30120b0c1864d336cc26dffe0b17ce5c6496988802af4026008f287d09912463bf0ab829c828b8cd000013e810000135404000013dc052148d3a600002b3a0952d1100453e00645042800020ba40025cf301d55cf060005510000453a00694143b45c00004f1016c000114d80165037ee7b800009de02c4a037ec9b3b404e7830002b3ba9946aeba0caa1eedb01908885bc4d24139e0c000ace800071fd80020d6576604504a3c6ce980000ace8d85570777eec241b0b09),
  (0x48a68922faea61f05e1b0b864591d0ec6a3b9,0x350b01201361363642c2402179c00302efb69a8580900990956c6c85848042f28004bcc96896c000014923fe406867400aa212c9952706354b20ca23a506fffe46d8046c0001160801293831aa5906511d2837fff23e3800922bd0f01a91bb0c76324b711004f41a5714000115f80101d3620d36324b711004ec100001361000013505cf180013504000115e801011f97d04b4d800009908d56d09f63899db46a5bde97ca4d598a7a60f9d85a5bd43b8a74d800022b30020973e9249a1b2a6b33638d96c617ec91273569d0039420a9f296c6149c7d1f7b79),
  (0x2c0a0b09120239a54940bfcfe8e490d166369,0x332840002620a33797a6e674d84a283534d91925b88802788dfb8eb9e0c000ace800011fa01000009b0da9abb13b6c6188613631033a18d52c83288e941bffc7262c000b0c2dfa68d8d8d52c83288e941bffc72624000a1612010bf60012e790825ce906354b20ca23a506fffe47a80674831aa5906511d2837fff237600b600008b6c00824676024af69d39e300026424a858090098821142f8a6a3273d2ddc4013c6324b711004f18c9286af15804f851925b888027c227ed5ad73c18001596e98c0009a2ca5a9ab793c64e7a5bb8802726e78c0009cb3850ccd8ce919250d5e2b00990a324b711004c844f1769a198eafb3f625b000013e136e324b711004d13000013475ac4aa4652670c02fe1de4e29),
  (0x150c9342e1ca5218952b9d6146e320e8c8599,0x1b35650f0e4e0305bbd7eeb3a366d8d52c83288e941bffc70c98002401ee9a6b004e670d258198cd099d01d9d1cf180013e1e50000223200c8a38547e06b4d1cf180013a1000013a10000222e00800009b8242c04804dc1000013281784aab9298c0b9e0c000ace885802402b8b508d0eae0cc2c0120159686c9d326aa9da160240279026c31c6ec795ab89ce8000027c200003917c0012963120c6a63934200050b09008613000cd593a64b5d33a100001c8ba0008af284e4065ce83290b01201361917e22749268a998afd05df651925ac440149331cb2c596253a0000266086636cf619ed2),
  (0x3852678c7cdd4a2b5e5f2b4a26248b458,0x6c0739b66c2bbcf5030002923e060d2d053a00001306016d8c34e43afd6cb000009940b00002323002190492c9b011a7473c60004f879400011908015141133473c60004e8400004e84000118f80100001330442c04804cc112e150b00480565aa8a867eec6854dfd49d73c180015955994b537f12713a600002b2cc76850d1dcce6b09f8fdd9d1a885809009e24685346628459acc4ffebc9d06354b20ca23a506fff1c3360009292ca9a36000004f107e8fa),
  (0x313e3d3b387a90e38c578242848a703c8,0x14c5a2573b449d9eb02444e6c7d6766c305696c5f1d3adb18121855604b6c61940c2ab0277c5010542c04804c0804040a8e3074d39e1800144557293200013d0511914ca632e786000524000029200000a5090b00900a50a640002760d21914ca633a3290b00900a30a640002720c74a1d73ba53705a3355af98652d033e6770200002335002c6412e50d2294d311d19eb94348a532046730200001198801608724985514e17cc74e7860005185944c80004f863a508a09d2d0d5d40c000a10844661948342f9d22efcf20d45311),
  (0x5029461e3946c53e822f49274d3340368,0x2896a22009ac0b53538b7601b6f4193a028200014c62a70efb9bb493410000a4c54dfdd6355896954542d4ab1800005259cf0c000a62e7860005185cf0c000a18286a317bac6c25622ab7ebd63639e180014c5b9e180014e15abf0393ac66115bed6b0c000014614ae76c13a1511bec6b180000525844abefa13acd8d18556a4b66d8340c4e73d06758c958456fa7a),
  (0x6b6e651202bbb4b34f9d445d86625130e22e9,0x1a0000265808515d2600044d20050b00900a28328000468c018a654e91925be2200acea16012014306919250d5f158050c155cf06000548496748c92df11005684859200e4f100069445000086a5000ac6996820d2324b788802820a1600900acb60000e4ef00050b0048055848584804351800506fb87616012014e1a46494357c56014e173c180015455350b2401c9da000800021a840022d7ff760c000119b00599718e64ec000028c348c92de2200a309800072748002f4858480434e8005e6d78b760c000112e801645bfd313a000014c691925bc44014c5b000072728002c6a964194474a0dffe3944e0004858480434c800604d6af688d2324b788802889b0000e4e300058d52c83288e941bffc7289400090b0900869700093d283c9a4d2324b788802920000393840012963120c6a63944600050b09008695000c09acfee800009dc0b8a464943578ac0274c02e93000225500328000463c018a456855979462a82000145051348b4a282000143066ac66ea6a8200014106685deec64943578ac0272c02009542d8276030af02d99),
  (0x26b116b1f6d49df2f49c3a87184ae71293139,0x18630f47770a76acf631da4142160240260a00ba2c0008a1c008280b180004704018cd0000139c055345885749800114280194000237e00a234e50100000a48000014b04000028f02e930002283002858048051e06500008de80348d05d0000138c04342ba4c0008a0400a1601201468194000237600c54ab50b00900a2c0800009fd00aae7830002b8eb4a42c9007284800222a8a00010d7a00158d4ad12050b012013f601360000e50700050b004805784858480435d800506fb936870285809009f900885802402a420001ca0a0008858480435c800506dfd3700000a140a16024027dc02d0b004805710000e50300050b0048055874858480435b8005e6df5f7216024027d402f50b0048055121600900a9090b090086b500093088589d8db687e16cf19a78285809009f100eb9e0c000ac8000727e800285802402a8b12a5906511da837ff8e51f800121612010d6200181b7cada68285809009ef00b0000e4fb00050b004805658952c83288ed41bffc728f400090b090086af0009b0a5209a58285809009ed00b5cf060005658d52c83288e941bffc710e80020001c9f2000b1aa5906511d2837ff8e51d800121612010d5a0019937a0d85804805241000013d6016d8d52c83288e941bffc728e4000a16480393dc00100004355800458523c4d1c142c04804f48040000393d400152c62418d4c728dc000a1612010d52001493794d),
  (0x3e2d542f69302c31982622361b2026238,0x35b56ab2adb04dc9c6591d2384ce73c18001596591d1498ce7a72db04989d800004ec16db66cd291d0f34ceb1a16d823e4e3491d1490ce832ad9795ebb39e18001496e7860005085cf0c000a50b9b3174198eaccad6c9485371b6622d6cb449d0118d584ca28bba0c6755f56b32520dd),
  (0x53a08ff5562a3f4443303ab42648552b8,0x1a73c60004d8594078c6d351939e85ec900990c6485e09009908161f5d24cb4ab9e0c000aa274c60004f114d3c1b4a414ce919217e0900acce91939e85fb2402b28c9d442f64804d113f43bb322c1e7a63000272350e24635279d00b1f8bc937500edc4fb64ca9511341b305dfa455ce612ee495c2d73811d00d57a75532ccc46bf70bf66a7425a088026d02e8b00022b3002d0b1800047b4018a15340715142ad0aead4ac4542d4b9de7830002b26321adbfe64eb32db05189),
  (0x82462a3d461e8ba14c5b1e52603665718,0x39e1800144400002888d00000a0828d15ea06000524171566f7409695172aa62d32a63c6ad0ee6db36db6d2b92c2126e4a864e9800009ae02d99b60001088e0016a865fad2d0440135405b336d2d22008445000a52801644eb9e180014a1a507af56951d40c000a309abbd597df7374f273a8180014c5b7dcd3949dbd00000843b000a0dcb1609db0cccad166c675196000098e026c366d30caf51925b8880262809b0d9a5d002b89),
  (0x6129413d6d60423ed0bd88505932874e8,0x360e8400026b80c5e3307de53ef0f443429a509a049920ef36cd18401ba46c8aba6324b711004fb01002d2483bccb34c5cf06000567406483bcc33b1ac64b748d8e6b4ec634c4e9a8a4373a0000274319217824026380896822009e602000013cc050e2fb5b39217824026c2a92d0110056754c80004c501a459cf9499c90bc120132109900009860311f65d2d999000098202f1f4579d9d013200013f8178f8b238ce33e09ee4ec53a2324b711004e701465800027380942a334e786000531d418a446),
  (0x2b9991235189250a214c9e644b5753e526639,0x10b00480544108ad734e527519600009a1008daa0597dd5a8c92dc440133e011b0000029216e7f8da4e836605d26d24b6609eaecbe33a10b00900a2254f5ca8465342fc24029284653f0000a49e994ee81dda5ea789a0001cb46000aa42c24021d5c00293aad1bcb42000e90b090087550009dc0a849c4a904194476acdffe395c200040003967c0016354820ca23a566fff1cae10002570287274e161052324b711004c6805196000098d009138e77e49a000026502000026f8091925b8880262c028cb00004c5806454b1cefc94c60744b411004c4805d16000461e00400004c480630000892400c49077ab6674c000056744b4044015a112d2f29ed8e404e951420001364053125267659),
  (0x341dc9aaeaa352b22d408b13267db89c92259,0x1b195380004c87daace5f57b823b7a00001096200159b3c3846a6e0476da198d60f2a7c30063b36354820ca23a566fff1cb0f000265678708cd5d88e91925b888026ec0319600009bc0ba4c0008d0400c65800026ec0319217824026f032800044f60063354a6aa000004da05d16000467e00485809009b40c6000113c8018aa55248c92dc440136e018cb00004d605d26000467a00632c000136e018c90bc1201358194000227700314fcf742a72e8a88d4910b00900a480000528400002960d23d032c8b16ca8cb00004d78046f52d110044550013520aacf6ed2d1100445300135515c8cd89c000027e0a1600900ac82db1aa5906511d2837ff8e2df0004000396ec0016354b20ca23a506fff1cafd000242c24021dbc00332b78a893b0d72307274216012014c4d5ebd5a03bd597d),
  (0xaa36345576a5490ed1401b05cae1d8cd366c9,0xd00004546005cf600046d200400011b4801000044890010000e31700052d1100448900100002263c00298dd4e144b411004f080550574580011b3801c2058c00022a100288cd0000134632c0001328146496e22009df00c65800026980ba4c0008d9400c658000277c0319217824026980ca000114f80174de2a7200002630225a0880277402000026880ba2c0008d8c00800009dd00a16024026880c6000114e8019c682e842896822009db009e0ab60542c04804cf018c000229b003154a6c65800027e091925b8880276403196000099a028cb00004ec8063242f04804cd01940002299003115535cf060005674a8cb3200013d05116d3c426748cbc0001592748c90bf0480566748cbc00015213a64a741f33cf0600056746b320001390624a730cb3a13a465e0000aa25c5da751c853f2071a7581cf3c1800159d21600900a9084b3200013305e4a709db3a2a47bb4e9eb2a75f1ef056931cce919217e0900ac93a465e0000aca2eedd2c4a9d02b195380004d85deed347afe9),
  (0x39343e4655435e4167d2dccc8,0x1a87c85f1718000d43f2f8f8c000d44e89c85e298003517a27c5f89cb7000dc5f89d8b50005e178c00690bd13a27a17bc00d217e2f45fbb3000ac2f5803485f8bd17b0bd601a31f00157ec0052cf4002a2603400038c740010001cbf200090b2401cbf20008000e59d80014c0d4b48802135c00285848043d5800400072ce4000cd7002fab002860d5280573d80011b5801b580522c01400038c64001191002a530)]

private def bases : Array ℕ := #[
  0x10000400020010003000200102208850042ca22,
  0x200100040010001000200102208850042ca22,
  0x100010010001000200102008850042ca22,
  0x10002001000200106008850042ca22,
  0x8000800020002001000a00102008850042ca22,
  0x8000800020002001000200102009850042ca22,
  0x8000000008000020020002001002200102008850042ca22,
  0x20000010001000020020006001000200102008850042ca22,
  0x10001000020020002001000200102008850042ca22,
  0x40008008004000801880108050442ca22,
  0x10000080008008004000801800108050442ca22,
  0x20010000800840800108050442ca22,
  0x8000400040008004800800800108050442ca22,
  0x4004000800040000c0200880108050042ca22,
  0x4000800080040000c0200800108050042ca22,
  0x80018004080a00800109050042ca22,
  0x400080010004080200800109050042ca22,
  0x8000800004010004080a00800108050042ca22,
  0x800004011004080200800108050042ca22,
  0x8000000084010004080200800108050042ca22,
  0x200018000440060012000080200800108050042ca22,
  0x8000100008000400040012000080200800108050042ca22,
  0x2000000008000c4018000080200800108050042ca22,
  0x10000100004000800040018000080200800108050042ca22,
  0x40010000080200800108050042ca22,
  0x8000400040010000080200800108050042ca22,
  0x4000004004000800040002000c00c6018040042ca22,
  0x40004004000800040002000c00c2018040042ca22,
  0x800100000400800040002000c2042018040042ca22,
  0x2000100000400100040002000c0046018040042ca22,
  0x4000400100040002000c0042019040042ca22,
  0x400040010004000a000c0042018040042ca22,
  0x8000000000008004200080042018040042ca22,
  0x8000400040008004200080042018040042ca22,
  0x200010000000080018000202081042018040042ca22,
  0x100002000a0018000200080042018040042ca22,
  0x12000100080018000200080042018040042ca22,
  0xc0008001202080042018040042ca22,
  0x40000400020004000c000202080042018040042ca22,
  0x4000200040008000202080042018040042ca22,
  0x2000020001000c0009000200080042018040042ca22,
  0x2000100040008000200080042018040042ca22,
  0x10000200040004000802000802308840442ca22,
  0x40040004000802000802208840442ca22,
  0x4000800040802108840442ca22,
  0x10002000800042802008840442ca22,
  0x8000800000008005000803802008040442ca22,
  0x8000800080002004000803802008040442ca22,
  0x1000800000000004000803802008040442ca22,
  0x4000800000104001001801802008040442ca22,
  0x8000800020002001002801882008040442ca22,
  0x1000000002000a0010008018c2008040442ca22,
  0x20001000200020010008018c2008040442ca22,
  0x2000100020002001000801882008040442ca22,
  0x200010000800000302001000801802008040442ca22,
  0x8000800000202001000801802008040442ca22,
  0x8000800000202001000801802008040442ca22,
  0x100020001000c000800800802308040442ca22,
  0x2000100010004000800800802308040442ca22,
  0x2000000020014000800802802108040442ca22,
  0x10400080004000800842802108040442ca22,
  0x8000800080002040800800802108040442ca22,
  0x400010008000800080002040800800802108040442ca22,
  0x800400080002000800800802108040442ca22,
  0x1000010000800400080002000800800802108040442ca22,
  0x200010000000010004000801800802208040442ca22,
  0x10000840010004000800800802208040442ca22,
  0x80000042801802802008040442ca22,
  0x10000080080000040801802802008040442ca22,
  0x2000080008004000841800802008040442ca22,
  0x400002000080008004000841800802008040442ca22,
  0x400000010080008004000801800802008040442ca22,
  0x8000400010012000800802802008040442ca22,
  0x800040010002000800860802008040442ca22,
  0x800040010002004800840802008040442ca22,
  0x200800040010002000800800802008040442ca22,
  0x800100000008800040008c1a02802008040042ca22,
  0x80000800080040008c1a00802008040042ca22,
  0x88000c0008c0a00802008040042ca22,
  0x4000000004000800080008c0a00802108040042ca22,
  0x4000000084000800080008c0a00802008040042ca22,
  0x800050008c0220802008040042ca22,
  0x10000008800050008c0200802008040042ca22,
  0x200080008000800110008c0200802008040042ca22,
  0x80004000800010008c0220802008040042ca22,
  0x100004000010004000800010008c0240802008040042ca22,
  0x10004000800010008c2200802108040042ca22,
  0x200010004000800010008c0200802008040042ca22,
  0x80008000800180000c0200802008040042ca22,
  0x1000040080008000800180000c0200802008040042ca22,
  0x4000010004000800100000c0200802008840042ca22,
  0x200010004000800100000c0200802008840042ca22,
  0x4000000004000800100000c0a00802009040042ca22,
  0x40010004000800100000c0201802008040042ca22,
  0x200002004000800100000c0200802008040042ca22,
  0x11c004080200802009040042ca22,
  0x10000000080014004080200802009040042ca22,
  0x400000000000880014004080200802009040042ca22,
  0x200008000800080018004080200802009040042ca22,
  0x400080010004080a00802009040042ca22,
  0x8400080010004081200802009040042ca22,
  0x400001000400080010004080200802009040042ca22,
  0x400000000000080010004080200846208040042ca22,
  0x8000800008010004080200842208040042ca22,
  0x800010014004080200802208040042ca22,
  0x4000080010010004080200802208040042ca22,
  0x100080004000080010010004080a00802208040042ca22,
  0x800080004000080010010004080200802208040042ca22,
  0x20020310004080201802008040042ca22,
  0x200020020310004080200802008040042ca22,
  0x10000400010000800020210004080200802008040042ca22,
  0x100200010000800020210004080200802008040042ca22,
  0x200010000800004210004080200802008040042ca22,
  0x10000200008000800000210004080200802008040042ca22,
  0x1000100040010000080200802009840042ca22,
  0x1000100040010000080200802009840042ca22,
  0x200010000080040010000080200882109040042ca22,
  0x800080040010000080a00802109040042ca22,
  0x800080040011000080200802109040042ca22,
  0x10000000840018000080a00802009040042ca22,
  0x400001000000840010000080a00802009040042ca22,
  0x8c0011000082200802009040042ca22,
  0x4000000840011000080200802009040042ca22,
  0x10000400000200000840010000080200802009040042ca22,
  0x1000100040010000080200846208040042ca22,
  0x400000800040040010000080200842208040042ca22,
  0x400000000000040010000080200842208040042ca22,
  0x200010000080050010000080200802208040042ca22,
  0x100000800080040010040080200802208040042ca22,
  0x100000800080040012000080200802208040042ca22,
  0x2000100000800080040018000080200802208040042ca22,
  0x8000a0040010000080200802208040042ca22,
  0x20001000021840010000080200802008040042ca22,
  0x400004000401840010000080200802008040042ca22,
  0x10000400000000401840010000080200802008040042ca22,
  0x100000004000501040010000080200802008040042ca22,
  0x20000400010000101040010000080200802008040042ca22,
  0x10000400010000101040010000080200802008040042ca22,
  0x20000400014000401040010000080200802008040042ca22,
  0x10000400010000401040010000080200802008040042ca22,
  0x200010000001040010000080200802008040042ca22,
  0x200010000001040010000080200802008040042ca22,
  0x200000000000080018004000c00200098050440ca22,
  0x400000000400080010004000c00200098050440ca22,
  0x80008010004000820200098050440ca22,
  0x800010008004000802200198050440ca22,
  0x800008008004000800200198050440ca22,
  0x8000800008008004000800200098058440ca22,
  0x4000000010000000808008004000802200098050440ca22,
  0x10000400000808008004000800200098050440ca22,
  0x80014004800802200188050440ca22,
  0x400080004000800802200188050440ca22,
  0x8000400010002000800800240188050440ca22,
  0x80000800400010002000800800200188058440ca22,
  0x80000800400010002000800800200188050440ca22,
  0x100008000080008004000800800202088050440ca22,
  0x10000400010002800800802200088050440ca22,
  0x4000080008000400010002000800802200088050440ca22,
  0x800440010002000800800200088058440ca22,
  0x800040010002800800820200088050440ca22,
  0x20000002000800040010002000800820200088050440ca22,
  0x2000800040010102000800800200088050440ca22,
  0x200000000000000000000800800200088050440ca22,
  0x100040008000800040200188840440ca22,
  0x800040200088840440ca22,
  0x400080002000800042200088848440ca22,
  0x80008000800002002000800042a00088840440ca22,
  0x800002002800800042200088840440ca22,
  0x200008000010002002000800042200088840440ca22,
  0x200010000000088006000800040200088840440ca22,
  0x400008000400028006000800040200088840440ca22,
  0x1000000000800040000a006000800040200088840440ca22,
  0x100008000400008006000800040200088840440ca22,
  0x80008800a000800040200088840440ca22,
  0x1000010000400080000800a000800040200088840440ca22,
  0x8000400008002000800040200088840440ca22,
  0x2000000080002000800041a02088040440ca22,
  0x2000400080002000800041a02088040440ca22,
  0x100000400040080010800800041a00088040440ca22,
  0x2000800080002800800041a00088040440ca22,
  0x400400080000800800041a00088040440ca22,
  0x8000400400080000800800041a00088040440ca22,
  0x200010000000080002800c20041200088040440ca22,
  0x80002800c00041200088040440ca22,
  0x400008000040042002000c00041200088040440ca22,
  0x8000040002002000c00041200088040440ca22,
  0x8000400008000800800041202088040440ca22,
  0x80000000000008000800800041200088040440ca22,
  0x20000800004000a000800800041200088040440ca22,
  0x400010008000840800041200088040440ca22,
  0x200000400010008000800800041200088040440ca22,
  0x10040010000800860202188040440ca22,
  0x200010000040040010000800860200188040440ca22,
  0x10000000080014004800840200188040440ca22,
  0x400000000400080010004800840200188040440ca22,
  0x200008000800080008080800840200188040440ca22,
  0x40008000800080008080800840200188040440ca22,
  0x2002000400080008002800840200188040440ca22,
  0x80040002000400080008000800840200188040440ca22,
  0x400080008000800840200188040440ca22,
  0x80002000c20842200088040440ca22,
  0x20008000800040002000820842200088040440ca22,
  0x800040002004800842200088040440ca22,
  0x800040002004800842200088040440ca22,
  0x40002000800842200088040440ca22,
  0x10000400000100200040002000800842200088048440ca22,
  0x80004000200040002000800862200088040440ca22,
  0x80000008200040002000800842200088040440ca22,
  0xa0000008200040002000800842200088040440ca22,
  0x80008002000c20840200088040440ca22,
  0x200008002000820840200088040440ca22,
  0x400001000200008002000820840200088040440ca22,
  0x400002200000808002002800840200088040440ca22,
  0x20000400002000000808002002800840200088040440ca22,
  0x10000200000000200008002004800840200088040440ca22,
  0x4200010000200008002004800840200088040440ca22,
  0x10002000200008002000800840a00088048440ca22,
  0x2000200008002000800840200088048440ca22,
  0x80002000200008006000800860200088040440ca22,
  0x80002000200008002000800860200088040440ca22,
  0x10200020000800a080800840200088040440ca22,
  0x200000010200020000800a000800840200088040440ca22,
  0x800840200088040440ca22,
  0x8000800020011002800060200188040440ca22,
  0x40008000400020009000800040200188040440ca22,
  0x1000100008000400020009000800040200188040440ca22,
  0x100020001000800040200188040440ca22,
  0x200000000900028001000800040200188040440ca22,
  0x200000000100008001000800040a00088048440ca22,
  0x10000000011000000008001000800042a00088048440ca22,
  0x200010000010008001000800042200088048440ca22,
  0x10008001800802062200088040440ca22,
  0x10008001000802062200088040440ca22,
  0x10088001000820042200088040440ca22,
  0x20004000400008001000820042200088040440ca22,
  0x400010000080808001000800042200088040440ca22,
  0x400010000010808001000800042200088040440ca22,
  0x200010000000808001800800042200088040440ca22,
  0x80200010000000808001000800042200088040440ca22,
  0x4000400008001000821040200088040440ca22,
  0x4000000808011002801040200088040440ca22,
  0x80002000000808001002801040200088040440ca22,
  0x80002000000808001000801040200088040440ca22,
  0x8001000801040200088040440ca22,
  0x400000800040008001000800040a00088048440ca22,
  0x80084000a001000800040200088048440ca22,
  0x1000800004000a001000800040200088048440ca22,
  0x10000400000100040008001000800040200088048440ca22,
  0x800040008005000800460200088040440ca22,
  0x400008000040028001000800060200088040440ca22,
  0x10000400000000040008001000800060200088040440ca22,
  0x400004000040008009000820040200088040440ca22,
  0x80004000040028001000820040200088040440ca22,
  0x2008808040008001000800040200088040440ca22,
  0x20000400000808040008001000800040200088040440ca22,
  0x20000400008008040008001000800040200088040440ca22,
  0x10000400000008040048001002800040200088040440ca22,
  0x10000400000008040008001000800040200088040440ca22,
  0x100000000800010042000c1a02188040040ca22,
  0x800020010000a000c1a02188040040ca22,
  0x100001000800140002000c0a02188040040ca22,
  0x4000000004000800040002008c0a02188040040ca22,
  0x4000010004000800040002000c0a02188040040ca22,
  0x100080008000800028002000c0202188040040ca22,
  0x8000800028002008c0202188040040ca22,
  0x2000100001000800108002000c0202188040040ca22,
  0x400000000400080000800a008c0202188040040ca22,
  0x10000800400080000800a008c0202188040040ca22,
  0x4000000004000800008002008c0202188040040ca22,
  0x100004000010004000800008002000c0202188040040ca22,
  0x20080008000800060002000c0200188040040ca22,
  0x20080008000800060002000c0200188040040ca22,
  0x800080008000a0002000c0a00188040040ca22,
  0x400080002000a008c0200188040040ca22,
  0x200008000400080002000a008c0200188040040ca22,
  0x4000002004000800020002008c0200188040040ca22,
  0x100004000010004000800020002000c0200188040040ca22,
  0x800080000000200080200188040040ca22,
  0x2000100008000200000c0201080200188040040ca22,
  0x20000080201080200188040040ca22,
  0x80008000800010008004200082200188050040ca22,
  0x1000000001000a004200080200188050040ca22,
  0x8000800008008004200080200188050040ca22,
  0x80080000200c004200080202189040040ca22,
  0x200800080000800c004200080200189040040ca22,
  0x200008000800080018004a00080200189040040ca22,
  0x400000000400080008004200080a02189040040ca22,
  0x10000400000400400080008004200080200189040040ca22,
  0x400020040308004200081200188040040ca22,
  0x200020040308004200080200188040040ca22,
  0x400010000800040208004200080200188040040ca22,
  0x100200010000800040208004200080200188040040ca22,
  0x400010000840004208004200080200188040040ca22,
  0x200010000800004208004200080200188040040ca22,
  0x8000800000208004200081200188040040ca22,
  0x20000004008000800000208004200081200188040040ca22,
  0x20000004008000800000208004200080200188040040ca22,
  0x100004008000800000208004200080200188040040ca22,
  0x10000400010000280020008000200082200188050040ca22,
  0x200012000080020008000200082200188050040ca22,
  0x80008002000a000200080200188050040ca22,
  0x200010000040020008000200080240188050040ca22,
  0x200010000000020008000200080200188040040ca22,
  0x200010000040020018000a00080200189040040ca22,
  0x10800280020008000a00080200189040040ca22,
  0x10000010020008002200080240189040040ca22,
  0x10000080020008002200080200189040040ca22,
  0x200020018000200080200189040040ca22,
  0x2000200020008000200080200189840040ca22,
  0x2000200020009000200080200189040040ca22,
  0x2000001820008000200080a02188040040ca22,
  0x400000800001820008000200080a02188040040ca22,
  0x10000400000100001820008000200080202188040040ca22,
  0x10000400000400001820008000200080200188040040ca22,
  0x400000000001820008000200080200188040040ca22,
  0x4000200601020008000200080200188040040ca22,
  0x400010010201020008000200080200188040040ca22,
  0x20000400010000201020008000200080200188040040ca22,
  0x10000400010000201020008000200080200188040040ca22,
  0x20000400010000401020008000200080200188040040ca22,
  0x10000400010000401020008000200080200188040040ca22,
  0x10000400010000401020008000200080200188040040ca22,
  0x200012000001020008000200080200188040040ca22,
  0x200010000001020008000200080200188040040ca22,
  0x100020000c0201882200088040040ca22,
  0x800000200040201882200088040040ca22,
  0x40008000800000200040201882200088040040ca22,
  0x200010000200020000040a01082200089040040ca22,
  0x10000200020000040201082200089040040ca22,
  0x12000200020000040201082200089040040ca22,
  0x20000000240000c0201082200088040040ca22,
  0x100008000200000c0201082200088040040ca22,
  0x20080008000200000c0201082200088040040ca22,
  0x400010000081020000040201082200088040040ca22,
  0x100010000201020000040201082200088040040ca22,
  0x10000201020000040201082200088040040ca22,
  0x200010000001024000040201082200088040040ca22,
  0x4000200010000001020000040201082200088040040ca22,
  0x100008000200060002000c2a00088048040ca22,
  0x80008000200060002000c2a00088048040ca22,
  0x100000200800120002008c2200088048040ca22,
  0x2000100001000800120002000c2200088048040ca22,
  0x400000000400080002000a008c2200088048040ca22,
  0x100004000010004000800020002000c2200088048040ca22,
  0x800008000200a004200082200088048040ca22,
  0x200000000400020006004200082200088048040ca22,
  0x100000010400020003004200082200088048040ca22,
  0x100004000400020002004200082200089048040ca22,
  0x204000400020002004200082a00088048040ca22,
  0x204000400020002004200082200088048040ca22,
  0x8000800008006000a000200082200088048040ca22,
  0x10000800008002000a000200082200088048040ca22,
  0x400004000100020006000200082200088048040ca22,
  0x204000100020006000200082200088048040ca22,
  0x204000100020012000200082200088048040ca22,
  0x80004000100020002000200082200089048040ca22,
  0x8080004000100020002000200082a00088048040ca22,
  0x8080004000100020002000200082200088048040ca22,
  0x80008000800010002800200082200088850040ca22,
  0x200004000010010002000200082200088850040ca22,
  0x400002012000200082a00088840040ca22,
  0x100004000400042002000200082a00088840040ca22,
  0x100010000080002002800200082200088840040ca22,
  0x200010000080002002800200082200088840040ca22,
  0x2000010002002000200082280089840040ca22,
  0x4000010002002004a00082280088840040ca22,
  0x40000200010002002000200082280088840040ca22,
  0x800010002002000200082200088840040ca22,
  0x400000800010002002000200082200088840040ca22,
  0x1000100103020002000c2200088040040ca22,
  0x100008000003020002000c2200088040040ca22,
  0x4000100008008101020002000c2200088040040ca22,
  0x802000100008000101020002000c2200088040040ca22,
  0x4000100009000021020002000c2200088040040ca22,
  0x8000001020002000c2200088040040ca22,
  0x200000020080008000001020002000c2a00088040040ca22,
  0x20080008000001020002000c2200088040040ca22,
  0x80008000001020002000c2200088040040ca22,
  0x80000010a004200082200088040040ca22,
  0x400000000100000103004200082200088040040ca22,
  0x4000100000103004200082a00088040040ca22,
  0x10004000100000103004200082200088040040ca22,
  0x4000100000103004200082200088040040ca22,
  0x10000400004000100000106004200082200088040040ca22,
  0x4000100000102804200082200088040040ca22,
  0x80004000100000102004200082200088040040ca22,
  0x80004000100002102004200082a00088040040ca22,
  0x80080004000100000102004200082a00088040040ca22,
  0x80004000100010102004200082200088040040ca22,
  0x400080004000100000102004200082200088040040ca22,
  0x102010a000200082200088040040ca22,
  0x1000030000010a000200082200088040040ca22,
  0x1000010000010a000200082200088040040ca22,
  0x800100020102000200082200088050040ca22,
  0x200000010300020102000200082200088040040ca22,
  0x200010010900020102000200082200088040040ca22,
  0x8000200000010100020102000200082200088040040ca22,
  0x10001000100000103800200082200088040040ca22,
  0x1000100000107000200082200088040040ca22,
  0x80001000100000103000200082a00088040040ca22,
  0x80001000100010103000200082200088040040ca22,
  0x4000c0001000100000103000200082200088040040ca22,
  0x20000080001000100000106000200082200088040040ca22,
  0x400080001000100000102800200082200088040040ca22,
  0x2000080001000100000102000200082200088040040ca22,
  0x2000080001000100000102000200082a00088040040ca22,
  0x2000080001000100000102000200082200088040040ca22,
  0x2000080001000100010102000200082200088040040ca22,
  0x2000080001000100000102000200082200088040040ca22,
  0x10000000000000280008000840201080a00088040040ca22,
  0x800010008000040201080a00088040040ca22,
  0x400000800010008004040601080200088040040ca22,
  0x10000400000800010008004040601080200088040040ca22,
  0x800010008000040601081200088040040ca22,
  0x10000800010008000040601080200088040040ca22,
  0x10000000000008000040201080200088040040ca22,
  0x10000100080008000840a01880200088040040ca22,
  0x10000100080008000840201080200088040040ca22,
  0x1000010000100080008000840201080200088040040ca22,
  0x400002000800010008000040201080200088040040ca22,
  0x100008007000200080a00088048040ca22,
  0x10000600008006000200080a00088048040ca22,
  0x200010000400008006000200080a00089048040ca22,
  0x2000100004000080060002000c0a00088048040ca22,
  0x10000280008002000200080a00088048040ca22,
  0x6000100000800080020002000c0a00088048040ca22,
  0x200010000080008002000200080a00088048040ca22,
  0x20100008001c002000200080200088048040ca22,
  0x10000400008000080018002000200080200088048040ca22,
  0x8000800080020002000c0200088058040ca22,
  0x8000800080028002000c0200088048040ca22,
  0x4000000000800080008002804200080200088048040ca22,
  0x20000800080008002004200080200088048040ca22,
  0x800020000800080088002800200080200088048040ca22,
  0x20000020000800080008002800200080200088850040ca22,
  0x20000800080008002800200080200088850040ca22,
  0x800002000800080008002000200080200088850040ca22,
  0x2000800080008002000200080200088850040ca22,
  0x10000080008002800200080a00088840040ca22,
  0x20000100080018002800200080200088840040ca22,
  0x10000100080008202800200080200088840040ca22,
  0x10000100080048002800200080200088840040ca22,
  0x10000100080008002800200080200088840040ca22,
  0x10000200000800210008002000200080a00088840040ca22,
  0x400002000800010008012000200080200088840040ca22,
  0x800001808002000a008c0200088040040ca22,
  0x400002000001808002000a008c0200088040040ca22,
  0x100004000002000018080020002008c0200088040040ca22,
  0x100004000010000018080020002000c0200088040040ca22,
  0x4000000004808080020002000c0200088040040ca22,
  0x20001004808080020002000c0200088040040ca22,
  0x200004000100000808080020002000c0200088040040ca22,
  0x4000101000808080020002000c0200088040040ca22,
  0x4000100084008080020002000c0200088040040ca22,
  0x4000180004008080020002000c0200088040040ca22,
  0x100004000100004008080020002000c0200088040040ca22,
  0x2000108000008080020002000c0200088040040ca22,
  0x2000140000008080020002000c0200088040040ca22,
  0x1000000080820a004a00080200088040040ca22,
  0x400200000080820a004200080200088040040ca22,
  0x800000081800a004200080200088040040ca22,
  0x10000800000080800a004200080200088040040ca22,
  0x200010000800000080800a004200080200088040040ca22,
  0x1300000808002004200080200088040040ca22,
  0x404001200000808002004200080200088040040ca22,
  0x400001200000808002004200080200088040040ca22,
  0x200003800000808002004200080200088040040ca22,
  0x4003800000808002004200080200088040040ca22,
  0x11800000808002004200080200088040040ca22,
  0x400001800000808002004a00080200088040040ca22,
  0x1000400001800000808002004200080200088040040ca22,
  0x20000400003000000808002004200080200088040040ca22,
  0x400011000000808002004200080200088040040ca22,
  0x400011000000808002004a00080200088040040ca22,
  0x10000400001000000808002004200080200088040040ca22,
  0x10000400001000000808002004a00080200089040040ca22,
  0x10000400001000000808002004a00080200088040040ca22,
  0x10000400001000200808002004200080200088040040ca22,
  0x20800010081800a000200080200088040040ca22,
  0x810000800010080800a000200080200088040040ca22,
  0x40000300000080800a000200080200088040040ca22,
  0x40000100000080800a000200080200088040040ca22,
  0x1000040000100000080800a000200080200088040040ca22,
  0x4000400003000100888006000200080200088040040ca22,
  0x400001000100808002000200080200088040040ca22,
  0x10000400001000100808002000200080200088040040ca22,
  0x20000060001300000808002000200080200088040040ca22,
  0x20000220001300000808002000200080200088040040ca22,
  0x1000020000020001300000808002000200080200088040040ca22,
  0x460001200000808002000200080200088040040ca22,
  0x620001200000808002000200080200088040040ca22,
  0x10000030001200000808002000200080200088040040ca22,
  0x1000010000020001200000808002000200080200088040040ca22,
  0x10000222001800000808002000200080200088040040ca22,
  0x20000420001800000808002000200080200088040040ca22,
  0x20000420011000000808002000200080200088040040ca22,
  0x20001000000808002000200080200088040040ca22]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let block := rowBlocks[i/16]?.getD (0,0)
  let bits := finiteRowWord block (i%16)
  decodeSubsetRow 21 i (bases[k]?.getD 0) bits

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 5 k E (witness i j)

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

private abbrev Good (i : ℕ) := guardedRowValid db guard 21 i = true
private abbrev Segment (offset length : ℕ) := ∀ j : Fin length, Good (offset+j.val)
private theorem append {a l r : ℕ} (hl : Segment a l) (hr : Segment (a+l) r) : Segment a (l+r) :=
  join (P := Good) (offset := a) (left := l) (right := r) hl hr

private theorem eightBlocks {a : ℕ}
    (h0 : Segment a 16)
    (h1 : Segment (a+16) 16)
    (h2 : Segment (a+32) 16)
    (h3 : Segment (a+48) 16)
    (h4 : Segment (a+64) 16)
    (h5 : Segment (a+80) 16)
    (h6 : Segment (a+96) 16)
    (h7 : Segment (a+112) 16)
    : Segment a 128 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment 0 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 128 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 256 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 384 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 512 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 640 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 768 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page7 : Segment 896 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page8 : Segment 1024 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page9 : Segment 1152 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page10 : Segment 1280 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page11 : Segment 1408 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page12 : Segment 1536 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page13 : Segment 1664 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page14 : Segment 1792 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page15 : Segment 1920 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page16 : Segment 2048 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page17 : Segment 2176 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page18 : Segment 2304 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page19 : Segment 2432 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page20 : Segment 2560 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page21 : Segment 2688 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page22 : Segment 2816 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page23 : Segment 2944 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page24 : Segment 3072 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page25 : Segment 3200 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page26 : Segment 3328 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page27 : Segment 3456 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page28 : Segment 3584 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page29 : Segment 3712 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page30 : Segment 3840 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page31 : Segment 3968 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page32 : Segment 4096 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page33 : Segment 4224 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page34 : Segment 4352 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page35 : Segment 4480 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page36 : Segment 4608 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page37 : Segment 4736 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page38 : Segment 4864 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page39 : Segment 4992 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page40 : Segment 5120 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page41 : Segment 5248 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page42 : Segment 5376 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page43 : Segment 5504 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page44 : Segment 5632 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page45 : Segment 5760 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page46 : Segment 5888 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page47 : Segment 6016 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page48 : Segment 6144 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page49 : Segment 6272 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page50 : Segment 6400 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page51 : Segment 6528 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page52 : Segment 6656 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page53 : Segment 6784 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page54 : Segment 6912 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page55 : Segment 7040 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page56 : Segment 7168 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page57 : Segment 7296 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page58 : Segment 7424 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page59 : Segment 7552 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page60 : Segment 7680 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page61 : Segment 7808 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page62 : Segment 7936 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page63 : Segment 8064 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page64 : Segment 8192 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page65 : Segment 8320 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page66 : Segment 8448 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page67 : Segment 8576 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page68 : Segment 8704 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page69 : Segment 8832 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page70 : Segment 8960 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page71 : Segment 9088 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page72 : Segment 9216 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page73 : Segment 9344 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page74 : Segment 9472 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page75 : Segment 9600 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page76 : Segment 9728 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page77 : Segment 9856 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page78 : Segment 9984 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page79 : Segment 10112 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page80 : Segment 10240 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page81 : Segment 10368 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page82 : Segment 10496 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page83 : Segment 10624 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page84 : Segment 10752 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page85 : Segment 10880 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page86 : Segment 11008 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page87 : Segment 11136 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page88 : Segment 11264 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page89 : Segment 11392 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page90 : Segment 11520 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page91 : Segment 11648 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page92 : Segment 11776 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page93 : Segment 11904 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page94 : Segment 12032 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page95 : Segment 12160 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page96 : Segment 12288 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page97 : Segment 12416 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page98 : Segment 12544 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page99 : Segment 12672 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page100 : Segment 12800 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page101 : Segment 12928 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page102 : Segment 13056 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page103 : Segment 13184 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page104 : Segment 13312 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page105 : Segment 13440 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page106 : Segment 13568 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page107 : Segment 13696 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page108 : Segment 13824 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page109 : Segment 13952 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page110 : Segment 14080 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page111 : Segment 14208 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page112 : Segment 14336 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page113 : Segment 14464 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page114 : Segment 14592 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page115 : Segment 14720 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page116 : Segment 14848 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page117 : Segment 14976 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page118 : Segment 15104 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page119 : Segment 15232 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page120 : Segment 15360 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page121 : Segment 15488 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page122 : Segment 15616 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page123 : Segment 15744 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page124 : Segment 15872 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page125 : Segment 15888 12 := by
  decide +kernel

private theorem allRows (i : Fin 15900) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append (append (append (append page0 (append page1 page2)) (append (append page3 page4) (append page5 page6))) (append (append (append page7 page8) (append page9 page10)) (append (append page11 page12) (append page13 page14)))) (append (append (append (append page15 page16) (append page17 page18)) (append (append page19 page20) (append page21 page22))) (append (append (append page23 page24) (append page25 page26)) (append (append page27 page28) (append page29 page30))))) (append (append (append (append (append page31 page32) (append page33 page34)) (append (append page35 page36) (append page37 page38))) (append (append (append page39 page40) (append page41 page42)) (append (append page43 page44) (append page45 page46)))) (append (append (append (append page47 page48) (append page49 page50)) (append (append page51 page52) (append page53 page54))) (append (append (append page55 page56) (append page57 page58)) (append (append page59 page60) (append page61 page62)))))) (append (append (append (append (append page63 (append page64 page65)) (append (append page66 page67) (append page68 page69))) (append (append (append page70 page71) (append page72 page73)) (append (append page74 page75) (append page76 page77)))) (append (append (append (append page78 page79) (append page80 page81)) (append (append page82 page83) (append page84 page85))) (append (append (append page86 page87) (append page88 page89)) (append (append page90 page91) (append page92 page93))))) (append (append (append (append (append page94 page95) (append page96 page97)) (append (append page98 page99) (append page100 page101))) (append (append (append page102 page103) (append page104 page105)) (append (append page106 page107) (append page108 page109)))) (append (append (append (append page110 page111) (append page112 page113)) (append (append page114 page115) (append page116 page117))) (append (append (append page118 page119) (append page120 page121)) (append (append page122 page123) (append page124 page125))))))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 5) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 15900) (root := 15899) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3,4,5]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance5

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance5.complete G conn distance cap floor ordinary atA atB near
