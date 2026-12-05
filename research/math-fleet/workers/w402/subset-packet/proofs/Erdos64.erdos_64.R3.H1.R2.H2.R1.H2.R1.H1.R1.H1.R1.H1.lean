import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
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

namespace Erdos64BoundedCycles.LocalDistance2

open SimpleGraph

private def rowBlocks : Array (ℕ × ℕ) := #[
  (0x5c7d8b67982672995213e954a7507,0x9cad3e2a64a742daf40686322ff4d90340d55b3d60d20d2946da37098b90d0000116102a6391523c6188d016f16be10e9869144d04e2a0008e2758ccd2b3f8df938b42067ea74381f10be44a9eff010e5f2c97952f474055f5983d685110d013eb307ad0a223400a70d518fb1688c4d000e9264b185fda27a8b4007f6978ae0d69a7712c948bc900ff4edef6b1),
  (0x101a262835648d343a34405d353f34338,0xd0c0d03aa8340862bfd0d006715fe8d0a281e348b926ca78000144550ca1c361d2994a98000149117d340004c4102cae430221a7402e137fc734b41363283e29879acc3102856a11d02a10384afbcfd2e80a0005241c6c29085237ce81adea4760bc8a5e1f7cac447f18e802f0457c6b268079ccac2452),
  (0x393d56a035415c373f446b993546451e8,0x35b01030d7c5065b601c6a857d0a29d000075820003be041bd43431a959d1dc03a416352b3a3b80774084600c1234194bb4871ec9a02a22354c3319d2e89200052439583a1a5ebf9d00c93ed73dce454f093f188fddcc75b1a888f0c17ba2935b0e8a40009a21cb0b800829396d9a327418d4ace8ef70139091accbfd381dc4740ca51c08dbc9ac08337c32a1559116c030e1bd04343d0c742e6280),
  (0xe6214522a122a056c42c0a0682e1108c60309,0x2747418d4ace8cbdc0566748c9d06352b3a3ef7015913a3a0c6a567465ee02a433a3a0c6a567465ee02b8ce8e831a959d197b80ab0943537ba274e9a10002a8ba684000ae223213cc9432f70a098e99a842798e76442798e566a69638e8fe01d5020c7256747700e640442798e467750226e4da69d06352b3a0bdc04d18c9d06352b3a3bdc04d1014c03ac894e632c0001390262c3fa44e806074b9268044b7377e5940d92a50f5d3a00b1b946804e22f4d054086cdb92a481050ffe59),
  (0x282b3b3538283134333a85b2b1cc8de58,0x68016ed0da680588e2e12d9aa9a64a9024338206ed6b827a9d818aed6b826e9d6080a0de8d3040da5da9269b00b32153d96c13103ac7dd9d3417105351aa0358d4ace8ee01c5808000e2c0458960481a6352b3a3b8071202c6a56747700eb404c65e99b6e9068c7a56747700e1c05e800387016852b87758532f0443463d2b3a3b8070a02f4001c280800022b03e2b43bac29978223408a000383010001d380861be50e1dec989a0000027c2c6a56747700e04058d4ace8ee01d28083c93b2afdfd96a2),
  (0x351b1622455fac32242b292b343429238,0x1a0000074c08c0d0034c1a00986809154f1a072800009382e9d4d561130000a22004b3b0c8f529e000052653847c0002920129e000053196b68c993a0043404140959554558ce8058072792359282476ce9b068da2b4d1b0617c5a292d010909e60fd994b5d993f4e8295b0a8),
  (0x488ae76614cda762bd2ba66855c17,0x51a0c7ad9d01381cd34031b800c70551ca12ab24b1d800c505ae06000a48d70a2894d9d0057e837e32c760030410d52f6b8ed53a0afca3400f6fe5a681a9223b904b4728a6cdc6c945366bb67400739c5110d5286c0c97051bf3a503fa00d39c898b201a2a14cf5289a3c80),
  (0x8272d9de9952e7555a353939477eb14d8,0x358f770033604c80066c0a6c20c1aff20d18f7700332045d71e44aa0d3cc434a4c1ac3a3f8075098d770032e046370019702221c7912a834f311a320ee006540a9306b0e8fe01cc2321800ca8110d845546753acea246920000aa268c80064c08546ada457f348438b402521cc9d17474cb522a4c1ac3a3f80722635dc00c78118dc0063c0e86da06f0713502a9485a3366b347146e630fe28fd1d62f0018b02c80062c0a6034640031204581a317800c381160d0f800614086986882f0018302a291b8d250f8006040c9f052f8c0091824a953670000278c678000278882f0019e080001210490f7b58dc006683a3958b2289),
  (0x5662bf8b5940478f943e3c2e3b3b354b8,0x6818d8f0031b010dab98d1a06363c00c6405453638f81269f018000a63ab1d800c5c05c96b0e8ee01cd02786c811b2d1f418000a22329800c54044bd0fd4a5fd3f418000a483e6ceae36df9d6c02a784c328c52db60c368720312f473b29e0000511543dc600386043adf862289ca54c0000a4831f4e00616022ca1cc2540e604740abbbc3e69fc22e815dde1f34fe11d038237bb5934012d8a0c4eda9680365d0d032bb9b727f1c69c508eb1aee006740b4ba740),
  (0x27854301a108eca27a4d2f64ee99fcb476839,0xc218a56af04222e58e8eac00347e00343cc00dcc14b006b2001988097700d63700197808a0a561406b1d800cb405c400383018851bac281ae2001c080d2b20019580a9ee9800f781158506ad4f7660041858ec0065202e2001df020001ed02584674356a8bddd8010218100040856a7c5dd80102163b0019380ae05001021640032701388a9d246a9326b0e8fe01db0216a7bb3002188000218b1b800c94044373b59e99342d527bbb00208a9326b0e8fe01d9029100041164b0019180c9499b58747f8079c086f93ebc08a95264d61d1fc03ae042d4f766004240001096370019080b549a498747f807940933ba0c434aa758ec0063e02170686370018e80b1c969d1ce01e10248650),
  (0x32c0ab73c6d74f4eb8bac70ee0c07,0x69451834000081821c340cb1a250c0008708b342a176a3ca1a5ba150224443d7c4a00029203cd76d049d010781324535c5483434e8cca0d0157ebcc90d00acb66bfef48d003a4b66bfef49a0035ea8e6b095f2d002cbf966091b11),
  (0xc77a9a43e8532869714375ad14977,0x36cd2a293a147d1b1ed9ee448ed8076eae2da69588e8a3d63b09d5b2ac5d0f2a23aac7416f8cd0340f8cd06803e334340427c668d002f3e334d0650387ab1129d30000159d0a83253e5399aed7e63e29d0225daa389dd2632eac11c79d002f8e6927b237fbc86174e82ec0),
  (0x771e2e24327bd1471e302f2029393a398,0x2327c16a73109fbe01390246cfd604e80cf7e9a00ac0cfdc918fbf978ceb6d4942229a9ad9f150001345f1500013c41ea1c46b6dc64f82d4e6213f7c0268a327c16a73109fbe0139091b3f579338bf800112101ad5d34067bb4d6041819fb12d8063efe5db3a02ccca1a051d77248d0056133c22d526801c9a249958e5a2865af68bac11),
  (0x5a5a31955eb07d899c282440282427508,0x1a6c0fa1dc9565455c1c5916c0f7173f60602dd7a12363a182b60a38c0d2d4e62137c01e080ad4e62137c01ec808bb069e140003fe040003d701061a2d4e62137c01fd0200008b40ad4e62137c01ea80871ab539884df007ec080007ec088ba28cd05aa6c426f803f20662001f9024a34b855aa6c426f803ee0662001f702000014c752ad06e912e49fa4c95d24a8ce84e009b4064276d69b2e49fc4c95bf578ce86a111514d07c540004d107a8713a),
  (0x203cae78c636943033393f3433573c368,0x1a0070ea1ada95451c2cc4d1a6cb5398848be012615a9cc4245f0091822d598141269b2a00004884000090820b6ffe2996cb5398848be012c40000292b5398848be012e10ceecfb0c53ad819ec5528696d6aa310917c0253402002521f2ad15e367fceb0418b8d92469b01e5a8c464d36017ef4344a96d821d80eacfa3b9d6c0b51718048d0d43cb5156c9a6c000013441bf7a19f34b60c9603ab3e75e75b03dffe8e6a4),
  (0x572e6790935b8d49482d2f35454b481b8,0xdb66c66b8cc2482224e863a22870d65d0696a731095f0087085b68e9890d6b539884af8042840000850820a7592b2c8d6d6a731095f0083080001061027fa7c06349a00002042a8192f21ea5fcad4e6212be010c40000149046714a6c3e623ad80f68855f144d622db0285442af8a26b11d06afade49069831f6aa190d18209c5074a46b63055a21d1adcf935b1b055d03188abb116d8021d619ffa32b18e800be0),
  (0x30392b813d513c383b447d3b441f30338,0xd0c16e7952b2d80f74b9abb074e80e2a23f28d0000009282b5398848be0125067137a68331a9ae1b38e4bd3000001444e29917133b6c3657217f4dd3a1aacf0d83be65b6c6dae42fe95a7436ab24e12a2c8b4b0d6a7310905f00a4b641a1bd3f0dcf3a1b1ade59f295cb636c69437a7e1a2e744a51b46983a637cf1269b098f177eb2),
  (0x1a2039e07148493445272d2a372a2f478,0x6801a61a0030b31a09795c51c2a54d05a9cc4242f804f15a9cc4242f804e856a731090be0135045a8201a9a3a000026c20000266082b0e384e0000864088789e7ace87a80002170277e8d341b165f9b604b0000139021e6857b3a01e77cdd3430300f5925a087a24b0cec302a795c2169d0c16b7b4d340a8403d009600000a482ffc75399),
  (0xeed50ae68d171a389d7f06a9e3587,0x6c3e6d6213f803ac1d292eca6b13e9c131894c7733ce80d7fba34029b987124d0139761fafb2d006eca6b0be9790795465ee742eea0d027750d0116cb4d1a00eae64a0935b0f8b5884fe00e4441df8b43ccb602463f295b33a3d9cf92034004814577c689a40d0a0a21051807335cba220),
  (0x6f11d279ecb4677482cd2dddfeee7,0x1a01c2496596793402c96758eff9888a8d2ceb1dff3111d127f06241a2dd4003a60427f06243406a3ed094c8d017177000e78115c1a11100a4d017177000e6813d6dbb1234e4e75a37d7e90388ee8a0db06800042c16be800216082c346be80021209ca3ccb28d000020e08d7940012a11ab615d3455afa0008282000012610c14074940c100000a48d7940012210c285d17675b127b1097c01da0877761fbfb2),
  (0xca352e4a262b732929636c3d6455d1398,0xd06c8a0009633950002260ae4ee001cd80c97804b180323056a48b478b6a3d1329092a3c9cce82daee001ca8085951a00c6bb1a6800827f012d049ec425f0071e02aa6a294c7db2af240172e955c4380854e81e084a9cbfe01c480966650d03a6307297fc03870151daea48d019478feabb5b2680d78a0009908d394a5c44e968000013c416b0201a67e6746bf1400159d3dac922303a54e5fff809a202450b228bd8c2233ea7af6446f431),
  (0x3c1f91e886f464743792d248880110f152a19,0x6bd4bb001dd80a966003bb01081dd069d0003b9015b920020e09ae4c6c6b21a414bb001db80aa0b4c0082828b64c6c6b2349474000ed4056e480081823052cd90e93670000278c6780002789052ec0076602a82d300202096198d7bfff2a59800ec40400076203ae7ad4d6213fe010e173d6a6b109ff0081202f14e1f71c9d388881ef1b0468d463a05c82cc34fb9340a59800eac0400075602ab9eb535884ff804085cf5a9ac427fc020180bc5436b6fd39045ea5d800ea405f0003a9016bc2800292e6ad4f6213fe010c5cd5a9ec427fc020080b4b9e3065e677131d003b4373c3d76262e6ad4f6213fe01093839e2621e1ff931d0f0a5d83448a000106812c35af280024c200008b82cab75000e7c040002170231a0d9140012215c9dc0039d0192f0096500552914),
  (0x461ed28e55323cf27d8dc94ee8135cb0f43a9,0x3400038d80473d6a6b109ff0086602e7a2834e8001c640216e480086202d515f6868b75000e2e010000868200010a81088c4224687c000e2a017356a7b109ff008582e6ad4f6213fe010981270f52ed9342a00038980473d6a6b109ff00856023540fbafd2a4ba0007110085b9200214808ab5bfdefef3a107b1097c01c3c0226648309ec8f2f9b5884fe00e1a011074e4e14ec9c88e8000385805cf5a9ac427fc02020b9eb535884ff8041205cf5a9ac427fc021180bdcca0d1f000384805cd5a9ec427fc021c2e6ad4f6213fe0103817356a7b109ff0084202d715868682dd40038380400020502116fb648d074000e0a015b9200203022e2002a326817277000e06010f33d8a9cb52d000070100b9eb535884ff8043173d6a6b109ff008782e7ad4d6213fe01064046304937efb983d884be00efc074a0b2b4853f2a844462d851323fc31),
  (0x158dc7a44380e8aa3e240e8f3bda2ed637429,0x68014ce6c90d001abd7c51991a0017436c03f2a4d001976ef0ac7d7729d30000159d002b6cc85ae379e11b199d247e8440c74db30a58cc231e732786370eba28ff8d07a8e8006d6af9449aa6115923fa7717c0863b4ba2add400393805a14505fc15a60d73d6a6b109ff008582d5bddd0010616be80020c2000392805cf5a9ac427fc020b02e7ad4d6213fe0100c05cf5a9ac427fc021e80c0c1a86adc90010216adeee800810ba00072300800042415b920020902b72400401015b920021d80c5572ba34b7240043173d6a6b109ff00838200010c5f000390805cd5a9ec427fc020702e6ad4f6213fe010f817356a7b109ff00872030779b1049a000041100008282d7d0004115ba80071f00800040a0400021d0200010dc045d8e8eccadc9001096adeee80084ba00071d00800040c15b920020302b72400436056e480086a0322ffd4ead9),
  (0x5ebd61f9d3ff1d48add3475c97b87,0x1b0043dbbef675b181944e6d6c60e8a2736eb60a5d4d7380002588c19612deb9c0001245a616e49c64ed8e746b109fc01d3c021edfc915e1d3a024aa8d60112554d61a8917ef5b6f5b10eda8d64edb6392a2a94ceb6ca8d7118bb25b6cf636719758005248c8a6c3acceb678e2ab932cc16eb94741269),
  (0x1e0e071516b9143e251f168f8712413ca8379,0xdb31e5db7601179d000ba0caf5e64d001b9ceac0cd2e6ad4f62120ff00acadc04800acb9eb53588483fc02b2d8a800238eadf1535884bfc02389719a21c883cce980000ace82dd4003b98054f8adac425fe011446cc86b4c1f711c0d2332772f1c9918e82a1570d042807dc6b8a000025e080b9a0956e04800a08208a0bc56828100014c4ba024005384565a54fed0200028897404800a508d72d2726e809001461d325e32745b81200288aa0c518d60ba02400524256a763a4eb6c07985c7812),
  (0xcb54b20a38529100bd3a17c5e641d1e8e2329,0x4e5af140013615bdca6b1091fe01361000013616c54001168173d6a6b1091fe013615be2a6b1097f8045a040000098c0a6ba0bad78a000990adee5358848ff0099092b62a0008ac0b9eb5358848ff00990adf1535884bfc022b020b54a6c64d7ea0009e3192dee535884eff009e319600009e2d92800229031939eb535884eff009e2b7c94d6212ff008a4082c554d6db662800268b5be6a6b1091fe01347422db4f109a3e336b1097f8044a04f8cec00709803199800e130056f9a9ac4247f804e4f157b7445362a00088c096f8a9ac425fe01118124559553400004f855256c940011081017629fea742000014900000a62d9280023e0adc090014c40a58a7fba000026c26c940011d040b0d88d25ce00004c8586c36c94dc7967460ec35f9897380001345eb3367d929b7a4ce336e5da72bc2d3adb0001c0200b22d580044c117165a6b339bd884be00efe010f5f9cf44bd0092a983599),
  (0x3c994e67a3d9cc30130c090d42553c5e2de09,0x6c0a31271a543da77bc80711a9e9587406060f82069ae77b3239ce11a014a55c61278b36833ecd121d613404dc8d196453a3270e554d5141b42d001c8846b3f5ccf1b800e175931bc29f1c6d37e0936def403fe6765388743f0034b0068b98069480a2c06ba000713802b75000e27004781a00fc1460d6bd40011a815bdca6b1097f8046a06a1429052ee1ad7a80023302b7b94d6212ff008cc080002330273d6a6b1097f8046604000023380ae3756bc50004f856f729ac4247f804f8795b15000462056f8a9ac425fe011881070a5dcd00001346326bf50004e86325bdca6b109dfe013a18cb00004e85b2500045e063273d6a6b109dfe013a15be4a6b1097f8045e044658000265025d78a),
  (0x1229517e7221386a2f2b3e315c8825358,0x340b0d0085065946be520002789a8628965343e720002689ac9960012d042c8347af9c80009ca9328002560897242b2740160e69ad9a8450462425b2536bf2800288e8a39289420ce0eecb25dce9d0aeb6fea65b0133187c01db5ceb6d4122beed35b3e5200026881ee08bec4b6d9193e0d72d8957fe009c844c9449e267411089a49ac08574959db2),
  (0xb9569d79956a49af7af582a40c167,0x6c035be397e81e3a317f258eb01143ea49e48d9ca37135b0688c797d2f36936916c01757c91a9f3d8659bb1d008fa92557d175adc4d6022a5f8659821a1a2716046bd476cd6fa1e65748e807d48af88725dee23402d20e1ab51f5b90b7626809b87d41d6dddb9343af45a013975efea2c8afe7a21f8ac3c64df5617c071dc6410e8bc03460340a70340b60),
  (0x3443392532343e3f19262c39438ad1bb8,0x1a0c0b123350f3a048ad1b76bc1ac448758e60a08b663a18e6c490d00a9dafb232340106f4206a93400a6811c1fde7274873fe49c437663a64280d02d467d0342fa6e30c834025a31c0ef521a0e283a33c1d4b7235b41cf67805a60212f2a0641b7d4bfd844d6cf7419e0168808f8180009e2f8180009d09e9c4de821b965316f537b99e01678080000268800009b08d96bb18b8784751),
  (0x817db3f30954b476e5d204f1d9db7,0xd05412354c2ef9528494000292082bb062410ef3a0324fad0a6b9154102d9b3684731d0d0a0d0151596868045bee92340287c526ed934006fb6404d369680797f410c45e4c90a631d477731d036aea0d7284759a1a000023420c310f1234064f879fe32689c700011210b8403f4252),
  (0x9d8293b66d392d3536392d4f6cae5b9f8,0x69af5b12abe008240b5eb62557c010b810da15435af5b12abe0081c0800040e06c50c2a8d1b25b12abe008140c88002050262879b5569a364b62557c010181910004060400004c412524472009680004020400020f020495206c6740265dad78715264302350b39d1500c764e1d952405306ff32d3a006b9bbfa2352b30a51da7dce8e960059700cbd4c824d00001010400021e0818eca13b2d7ad8955f004384d7ad8955f00434111157475f696e740000850800042c108ab3468d7ad8955f004184d7ad8955f0042410b8f2024),
  (0xd529ffdff476488ed6cecdb0c82d7,0x341af770007e8226d33b9f33844d0028d93ab3f7aa898a80d93ab3f7aa898e821514bd6dfe00f7045cc89104bff23410a8a5eb6ff007a82551aa4c582e22680a880f76b5f3b7ea18ba028001490e3484cfc3265141474013564081a2173a88a320b9397b7052cb8e8590acd8dee4346bf0003c84642b3637b91a06be5c001f88dc75c14e71f089a06be5c001e89c053931e6286623ac394aa0559766a3a181ab0b90a1e60),
  (0xd9e45f7170887fd233c62e2a499ab7d38,0xd00000fe817c1ae5b12aff004717c1ae5b12aff0045c120601d01268420003f605ee6c16c4abfc01145ee6c16c4abfc01150471b734c0996be3c001f90210ac9525bd29d82dba001f702b6a8007dc082ba868f8000fa816bd40011e115ada746915b74003e605716aa00234249e01c0926aa3e0003e205af5000458438690da32a4000052654c0000a4915b74003de05716aa0022424d44e4c9c67405c5f0d3de95b54003d6040003d6075f06b96c4abfc0114480c0b900e8a72302c48ae0dce8d146caaa1a72800011b04564968d740a0004f100002543ab5f8001e3023012a89341d328001345af9f0007840adb3e00ba2015cb34f911974ca0004e693a0002442d7cf8003fc1a4dbc0173c032fe3abc029),
  (0x2d1e9726989bb6317521360ac9b299b4a06e9,0xd62055b12af0036c805ae035b0572d8957c00e5e0100036b804c0d7c0007b202d7e0007b2020003968056c4abc00daa01306b2b8ad7e0007ae0210b10a38c35af50004485cd83fc001121000045417c0007aa02d7a80023e0b5ea0008bc08aa5546800023880002260ba140008e2d7e0007a60200008e8200008b4083761d35af50004517360ff000451000044417c0007a202d7a8002360b5ea0008ac085f9a524be0d72d8957f8023c2e6c1fe0008cba140008c800079e02f835cb6255fe008c82f835cb6255fe008a408a2290b2233a0000f34041ec2a86a10001e580bdcd82d8957f8022a0bdcd82d8957f80225023b0b34687c000792020e58762049a1afc000f1c04000111040001108105d9c3fccb40003c501014bba99b94c22c4a9f003c301091a5d99e11a746bf0003c101b141d94347c0007fc0b5ea0008c8235c468),
  (0xb39e3f383a362f3c3a1a252f2f2924418,0xd6c35c1800278b5cce0066826b830004e85a6cd75d565b340000268b9ace00658200001361153abdb5b4ec041d8245e60b79d60225fd4cf964d6c01cfd540774b60582f6346df9d003fa99e8c9ac0446529669ca5b0140ca52cd394e829851a016dd934d01370d89025a01494dc7c655e5e0712d3ab0342401b6c0a64b098ba900),
  (0x4d48729e3c4b4a2d3042484416222d6c8,0x3660489214c2705aa063ad8d440d17cdb329c9ad87c0c0004d10f343ee52ac3c116db83e515a92e6b3ff004e4092820626e1985e63a04b5ed38f09889ac088e2a1be9d3c118b60519c5437d3a78231d039feb18c86824130f2aa469b032ca2010d67c9a6d815732e9297ec45b018757f916c32c63a07b06805f06a1a1c5076abe8d6c12b9ace006782e570c3c3b24),
  (0x37373f638c482e593c2e2a6b2e3a5e348,0xa480550b031953a181e12fbee34b60172d771d118bce806b99c00c5c04d386c71bb2a2d497359fc010881000023422a858183e9d06c4c00116194f368d01131c0f893409c6470008e331e2f9d65a00525dadce36d3319c2386a9ced8a07ab0a1a00008c82f86000232080d7ffa34328bcdf224d1503e59a0f18ca92f80c000524148b341e319d013735e88f52),
  (0x221a8804d191108c4b1f920d0534baca0a919,0x68a81eb0beea06ff9525f018000a481566635e832423a014dffd624e2445b30244387303f4f2431d0116de9b0d2359b04da2acfb983934cc06ba0ab01b5022cc05c823854ec5b3663a297800cb404a70341c154bc00656023835ae300044204214000202808c341b1300047c1515324946836260008e8328c4004010100002460ce2bf4d0f80c0005115400008d82e6b38019180a95c21b3b64be0d70f000525ae06000a49ae300046416b99c00c8404d7030005185a614736ab3a1535c60008b82d7338018f8090386c72d32),
  (0x402051cb95f30e2ca2241209e905392c6a769,0x1a42d560175a00a97800c3a0135793e81a3d6957805d5802a5e0030d8045e4fa0d6b8c0011705c57ad2af00ba90045a56824341b130004541445560174e00c55804f74009646b37f191a0d898002260ca2957805d2803156013db00321c8705452687c06000288aa000044417359c00c2601a5386b7d570ee72f835c3c001496b818002926b8c0011e16b99c00c22016b8180028c2699722e4370584742a6b8c0011a16b99c00c1e01206bb7b92afca22a4803c3f0531c4ac31d0c0bddd7f13f38662d805cab82d17a9160ca3a08639be0172e0080001144576f71bc24c450c737c02e54011ae670030280490e7bfa5258c80c74355804f240090bb686d281e42ff412340000930be0c000498401e54fd364),
  (0x72f999e52f7bc69b221b2830a6cc7,0x1a00a3c26033aa4d003d9f94275b9ca6312b331ec5ce8a30681a3c852fb20d528528beaa4b4868f835ca5fb0022c216f179ab3b1c8d0036a3eca423ac113400737ba20d959da4c5a02c36c8140203b2a21e62af5eed89d4dc746dae8533390d0172614cd464444680eccc783c935189a00a4d5eaac41ba5ca2747ae3decad0eb4e591),
  (0x392e25438370a8546a65787b463d49318,0x1a005f2949a4e5290bf8b5b54a7461420a81af8000f0810ea0a834a280007f82d7338019540235c7eca486800011305f0001fa0853b65186468000088824a0001f60b5cce006510085fea3df852680000278830c690f6b394a140008d0e8484b69b146fcc2328500022c2039ca64c5810931d08a92e6b3f003cc10aec8a6d0fae4d08a92e6b3f003c410d750d2bc10845a1221d63a18d5ee98976438491889454740000f610e7bdf8b21a048252b1f48),
  (0x9e204d7cb8343a323a524a6196d82e648,0x2480004a67152e496b99ff004a4425ac0211b639d01538e8d202001e10215cb72926955a9326b3f003fc11287bbf15f6d9525f128000a4ad499359f801fa0800002988a35f8afb6ce807b6ab654691ed9758c7054223a07b5ed1d2e917597496e114623a35cf5ec0079821d3328688080078821aeca3d1a129ae7af6003f842c3b8724d08c9f06b94bfd8013c602001f4215d9c4eaca33500005676327c1ae52ff6004d12d497359f801ec20b264a667a45d839dc5a39d16a4b9acfc00fc41fd1af464),
  (0x2ca1502d6956455097520e8de404325e72c39,0x1a282a97800c1d004736140d0000f0c040003ff010000f5e011a66d06bc2800078202a5e00306401058fe6243545d156a4b9acfc00ff81000045a05ae6700305c011e644f254c8d00002460800012b05f1a0002460ad497359f801fd0200008ac0b5cce0060a8021489e4a99367192d497359ff004a41659be4b525cd67fc0129056a4b9acfc00fd815a92e6b3f003f7015a92e6b3f003d3804670fcc6ca5a0000127040000284301000fc815491ab406c9857325053a4a0a4b9acff802543a19710dc3f9204756a4d1acfc00fa8150400028887d96cb8f2d41c4544aa5f2370a231d04b550f006048021c1267dd53e5a1e5383c60f1f6236e6aa0c4a29ff008d8320dd286c094318e92ad497359f801eb0200008c820c8cb259148d49f15a92e6b3fe00962b525cd67e007a40ad497359f801f280ad497359f801e54021232c964526893e2b525cd67fc01246116bd4beb0024884c5d9849d6e72),
  (0xf858b44a0c06f8cc711d4261669419bc7c3a9,0x26b525cd65f8023325a92e6b2fc01198ad4973597e008cad4973587e008cb5ca5ec007840b5d8001e102b525ae67e007a100ad496b99f801f4402aef548935f052f180111044552c6003fc10000ff05cd670030ec015a92e6b3f003cf8056a4b9acfc00f9e01716c07490d7c1ae52fd8011e16b8c0011e16b94bd800fd05aec000fd05ae670030e4015a92d733f003ce8056a4b5ccfc00f9a0169994baf32346b8c0011a100004685afc000fb043a4ca5d79934f82978c008b0800022c2aa963001f2080007c82e6b380186a00ad497359f801e6402b525cd67e007c9008d3e174054be0d7297ec00890b5c600089080000525ae52f6003dc16bb0003dc16b99c00c330056a4b5ccfc00f2e015a92d733f003e380455abba02839d02a23001ea08758f513d243cb60a5ec007983a4cd66f8fd51e82261c7ebe2f05118e9ae52f6003f85aec000fe12d496b99f801e3c02b525ae67e007bf00b5b6f4a064346b94bd800fa16bb0003e84b525ae67e0078d00ad496b99f801ef40263fa0e3ea4686c14bd800f610d48fe838fa934a80003c858f6f00079083391d517839525b052f6003f1065c005b401a11d00a691197e1e08a8d4d2232fc3c11),
  (0x3f8ce475c69621052166590ca320350f4350d47ba,0x35ae52f6003c10152c6003c10152f0018ba00a963001f0402a58c007f100a8e0d6bb0003fe040003fe042140018b60080007bf0080007ef008c35ae52f6003fa054b1800fe81000047c152f0018b200a963001ef402a58c007ed0089251b183e4a5f8c009e2f8a80009e3193e0a5f8c009e3aa963001fb020001fb02e6b38018ae00ad497359f801eec02b525cd67e007eb00b86991a6c60f935ca5fec009a2f8b5cb800268c64f835ca5fec009a2d7060009a3183e7e0002720b5ca5ec007e40b5d8001f902d7338018aa00ad496b99f801ee402b525ae67e007e9009cbf2a409460f9297e300272f8a80009cc64f8297e3002720000273183e7e00026e0a963001f7020001f702e6b38018a600ad497359f801edc02b525cd67e007e70088799b1ece8a2b5ca5ec007d40b5d8001f502d7338018a200ad496b99f801ed402b525ae67e007e500c4d969992695000009982d7297b001f302d760007cc0b5cce00627802b525ae67e007b300ad496b99f801f8c026dbfc95650a4a6b525cd67bf005265484d6a4b9acf7e00a4800009882a58c007c4080007c40b1ede000f881054f23a36d3a000009f0a963001ef020001ef02c7b78003de0419ec4bc3a96aba92c1ed8cddf80027426b953d800f68165212ad15deb59ccbb1a6eca71047524ba3c816a0822e5cafb12a7c1132dedaa1f2308c171525cd637e009c8a5b635797ea11),
  (0x7452525742bdb335464d4f5950756a908,0xd6c00001444005f1449f4ec624571d801a169064cd2e3482475b004dae7271731fe8e2c3054d091d7ded57e43b23a059f6df24a2b862689ade956380228cd6d73d2af70045105ae30bf23c1f218a6b7a558e008ccd6d73d2af700464294e30bf23c1f218e87acdad08de434308e679610902888d30109b39f92ca5bc626b600d127ab4e1c2bea2d8043b7420455e1a90cc48ea97800c6500594053006a99800c6300528670059cc009ac0354cc00630802d660059c400d80d6bb0003c3010c140018be00c302f302acc0),
  (0x35c520291e192b68318c5a242424213c8,0x1a1b05481ad912852535bd2af8e00a230a4d6f4ab63802889b3172f8d8c549ce81302da6800b61d26adc98b09d03c5068614373c50d000022102d718002210219e28d14a48ad478a68000013616b830004d840000137054371d4480011b074aea92aed3792a2946a532a2945cbb2a29458433a026ea74d6da809881ad892),
  (0x394f503d4c59564b19211c2f86532c218,0x3400e462a7cf7c9adb6c24968286d3a988b6d809703b0a8af1d18c75b6c1c53b558191adb6d833e3ecda335c9adb6db0db2d58c49e42c22db7a6c93247e826455d0c76d8730d9bfcd17b328e81ea83402e7aa1a033d51a095ca6a3d534000009e2d7060009e2000013a1286e5adcc20004d168a4aed3813b1229518133a026eab4),
  (0x302f2e333a3336198a8d2b4a573730588,0x34db0a2267a4b6c26ac2c264e9b610953669a55b0a220844a92db071a3c16d9d6d8b1df8af65b0656ddb39754e83328358b7a551c0100815bd2a8e0086c0ba6650d6a28b7a551c010f056f4aa38021902999468a50201994d35000009b08021156b6db00000a23a1c6a705e4ca858109f0da19d6cc07dc3c12c74040013960b90f2eddd9),
  (0x1dbd5534bae68d38b4188b83e36539b05e2a9,0x6bc29105ac15a60d5bd2a8e008340adae7a55dc0106812de95470040f015bd2a8e0085203078688a000105816b980020b02000081a02000109c04636500004b8612c00025c2b7a551c0104815b5cf4abb80209025bd2a8e0081602b7a551c01094056ee1a6ca309ade957c7005118494000288ca708ade957c700511556d73d2aee0081c0b5cc0010381025384145e094a309adae7a55fdc0149849ae56000a4ca708adae7a55fdc01496b81800292b7a551c01028100008140835c0c0014c4d30a179c99d16d73d2aee0080c0b6b980020302017659e0b2db709600012c60800100816ba0d00100810697747a7e9d000bb2ce41916d2ee8f3753ad8526a3495b7ca24a4d4d424b7a556380278b6e125bd2ab1c013a1109120b5a0000268b6c00004d842b697913b614949930674d837b59f4),
  (0x31467f36402a25cf9a8e5d62594442208,0xd6c0f3ea86b26b6daa135fbf395ba5b6dca6d72978d801490978b932c583e75b6c556daceb2db6d87eebac89b69d00159f41a340067d069ab5261179c7005315a93183ce3802988a580600531d49fce584b45a930a3ce3802888550030028892d09fd0999b5261479c70052455003002926c0e964e2a7653c0000a63a802d29a4665a254c0000a2212b33eb1a7d4ca980001490b9aba68636e75b6c328cf3f2d9d4b6d86e819e7e5b3a9d03e0740),
  (0x4b559e2c313f665a25545b922e4f32248,0x6c00004d8410b29fad9d6db00003fa0552c4301d6d8dc22f1c00fd8152d308bce38029283a26bc93a300ffa0925b600fabf67d9d6d800012c4132a9adb72729636004916c2a4229d6db731000252d85db684c93a39413428d0d749636004a84151a14d1ab5d258d80126109173b5b00000a22d8000122100007a40e962da87c4ec064a7f70b3adb0000248b02233a24b6d80fb0759d9d6c0aa8e8),
  (0xaa33e1b05cf2615e331b9485a5651ae8ce809,0x16a4b5d183fee009282b525ae845ff700494100001296b860009282d7296360049410d70c00122c053596bab526307f1c0123056a4c22fe38024608c552c0c00918204d0a356a4b5d183fee009082b525ae845ff700484135c300048416b94b1b002420813429ab5263079c7005115a9308bce380288ad49941fc7004b8559010012e105485c9a94d6a4b5d183ffb8029329ad496ba117ff7005256a4b5d383fee00950ca6d763000526536b94bc6c00a4b5d31a00254214b0b9374db5ca58d80126152c0c009309bd4a2018544b6d7296360048854b030024426c0000288e87d61f80cec0e67fb6b729d6d862dbe7e565b480800948733fdb5bb4e8d140a6b2a34000012b054503bd7cb24d844c00028c2ca00002520800004a604adca72d65b8446000159d850c00028434100024e0aa0ad4b9a24174ee1430000a62d635e6fe4d8db9d800009d0b40003c10118567b6191679),
  (0x29164bea42e1b8c4270d8589875352d2a5259,0xd01617c7560111814d6234046985f1d580446053589aa8072066163bbf52a71ae8a900001498d280002920271c8264aa8b899a1e1347404f10a124e63853823178b6634c1743fdbde06382b002c821c0461e946a8fe443343ab7187402c053006805f00d01e0342963001f580d60a303429e3001f480a50fe00bbb80134c1a14f1800f9c060fc00bba801986ad498c1fc7004ac15a9308bf8e00958225b14220a52c6ad496ba307fdc0129056a4b5d08bfee0094820000258b5c30004a416b94b1b00252086b8600091e02579ab526307f1c0127056a4c22fe38024e080000922000049c152c0c0093820000091a02572a),
  (0x2f2d336d2e39253556bc363831a8a8238,0x1b6c689744bf76d83abda193a6d9512ca696b36d29adc956270052454b51a113adb1ad31b096db025c8f5058675b0333d51ad8653bd66624d21130000a22a817accc4b6e1430000a48451760179b00345e012e8800c33fae474675b604f40a67b2db006c57f63069d6c0f402de326b6c42a4ef00bc980193b009724005f31463caf1b96db1135d805e4400cd7804b8e002fb657c93e9db08e80346e50),
  (0x100d1de9fa187c662e1888c4e201606c4a259,0x1a03e1661a22922ac2a031ab725427004b86115b92ad38025c22dc9509c0127056e4a84e009240a4f3550000254308e00012a1000009282000048e0435200002932a600005256e4a84e00930c22b7255a70049845b92a13802460adc9509c0122814d4f3ddd6c0ad95adb15149466376042d630e09db025ab0e2a4e962849a8d61b4549a9a18064d5b66042a155ba009aa34d830a6a9a6cd429aa),
  (0x24374c943a383330603a95984d1f343e8,0x1ad81f4151ad8628f1eb3c935518954a35e1b3204ca9234a7800014c529e000051846cbb4b05d2a746c0fa4f20ded2d81e3384737979d6c5470d98a2581ae4a6ebb33a6c8cb00004d11f09b38b7a581af1941d89bfceb64c9713c01d8ae32e00bec8013b82e90a1935b64c9713c01c8ce51e00beb8013e73899c74b6360195990cf5be7023a16afa03403502f3d590340166cc20eff720),
  (0x466030694c2796615a46507b3c24332e8,0x1a02154b3001db021c6be0600027c3ca000025e086685402578b55525f018000a480000014c682d575b000002642226013ea922bae4a4e87a1d06fc03018060873dbf00c060100ffdb5e8751bf00c0201016d4d7ec9d6d947c1c700396046a73534000013212a188c5add080004f102ad76d809d6c00004d137c1c70038a0430783225b6c00c2342c25b3ad831e469a1b06e1020a4b6351c204149),
  (0x2b1e587238b61e2e2e4c6960ae72434a8,0x1b6614b011775b01054d63e4c0004b84d46b7fc7ac7c98000950e80000144476ce53271b02badcdd5da6d49a465ce008a82b526719738022a0be4c0004884b42ad360335359b0757fabacdb0b7225d275b6c00071202cb12ea34db6f838e0070e02cf98f50449a6db5400070a02c2fd3b786529a9697c1db9c01496db7c1c700383016734405ce14eb316a4ba2fe7004510edaa3ebba5b18c556b8a0e80fe742966003ba04514c50),
  (0x5aab9c30b47aced1554a1e2f2f353f2f8,0xa297060048846b36392f7a740000258842d5601625800a966003b90134c32d2894913545a55e01624800a966003b70117ffb2b0cec13c0e1c934ebe0c000496056156a4be2ee70046e04a88300237025c698ad800023503228000ec404614d19a00002620b6ca00008cc0800009b820003af010000130810b556be018000aa2aeaa5830023102000026a0a62b070046204139c7763e4c000486043a255f13b000024102068951c48a253993a36c195ffd6bd6c02e45044edb61ca99bac675b0000e7c04146a69b6065808ba),
  (0x6d48ad113db425128b98340745c1c8d4b2659,0xd5a92f83b9c0117c056a4c1eee70045f012960c008be02f828a194356a4c1ee738024702b525f0739c0123815a92f8bb9c011740470aa8830022e808ab58268d5a9307b9ce009140ad497c1ce70048a056a4be2ee70045b0100001228152c0c009140aa20c008b6025c715c24d94f0000288aaa58180121817c0600028424ae2800022c808000e2a01d14b0c715c2529a97818014952c0300292000048205f052c6300298a96018014c54b00c00a282a5830022b80a966003898054b00c00a582517cee9e4ce800012f05f052c6300288a96018014454b00c00a182a5830022a8084cc16e75eca9606004b410925407004b4104e84b51ed3a29606004ac1000022880eaa284116020cb45a92f839ce009482b5260f70e7005112d4983ddce0089e02b5260f70e70050c12992ba308a68a5c180127052f550f0070900b9eaa78058b6002b6e4224c5ce742a021d07db4d2a08000524342d02acf1b779d005d15a7ff5b91a0418efc8a847452c0c0095080208aff565a514b830024c21fa64ae8bb69),
  (0x5a759d524e3b474c4e585b541550776d8,0xd035073c740b4114d9b6a8a8880001021d04f010faf1b79caae329c22a4adaf77f7005240286ec805c55b247f91d003676b669998733a38b9e791cc027a53118091d094679a4894441a00e5fd09c76154c43401ba36fdbc778d6a234013a0321b35500edc4d00d53c89f3ef56256d562d0748f9c7b0ed275bdb0f623ae8ee3d93845d53103a3a0300d14b3001c8402840a180d29c60038f80528770058e20025981a538c0071d00bdd801637800a60),
  (0x3844345d33542122708e2e2e2f70424a8,0xd0000212084150d000011210fd25248d00d9b861d164d09c7000206085c11fb16691d6057af51db9d0c5a55e0165180093350d005ccd46807c2869a0aa7192bc02c9d0011370d97c2529e000052528cd5e0164d800894929bad0ce80f0d9998645776960cd14e8c508a601a0d292b6bdddc01010410f25debd90d00699cb7b64cd723400dd68fdf364db844),
  (0x4f2b5cab88bca34b2f23206936552e2d8,0xc6007d66ef24652f5a63a3c548521c34000023a088a000089c08e35f03000132125000084c0800012e10026fd001146a683e66000278aa944f802cc5001263eded7ccc0004d100000a4d270200498693c00b30c0052e42cc4d2780010681213c0008340be66000272b67e2a632d0e7e000416041a0269a005209c184a8209c184e80c8d54684a2a425ab67f8040604b852d342a04086cbf12f80c0005240798a64532ce8030d7fb76452b90bea3a9),
  (0x1b212f513b5add8a3e463e40b75169438,0x34965406822595034a8289bc6d0680000634803a296f1b434062835716242468000009082196c0f1dfcc9a3e03000144550000db40421a95b3e00db40400008b82384b8cc352dbe83000149052000dac04acfe431a126e743016b7c28b08f2c3631a1cc15c2194475803ec374e0d9a4d6c02eef0f364af2d80006c20210d4ad9f006c202000045845990b6e290a23a0000002242247fed0c8d052171d806298031613cde85268d818eac20ce8272),
  (0x63646fa1e64453532f373f41495a4b518,0xd1d0c000808216de0902c1721a3a180010e114d01f946fa111adb5000021423ccfcaaf6bdff3135b39e30002688e7e00041847185c5046eaaae945b6d28c1095b3ec020423dcd946084ad9fec0272493462dcdaeb4b5438e81d0ca708d8936a26b022499a6891e47c86e2d8146499a6891e47c86e3a154fb5f9483408154fb5f9486b01ef042bbf5fc8d60147c5d95306226b600e30ae8c997918b6f45426596ce8daff1d451d80dc3ad729dc53dae3b6c3cd96cdcb1fc73951),
  (0x60d9eb384a16328dab04d6d2a3d07,0x3401544554123400b1f11c8664d00667c2029c3a9695d9ab32ce79cc6135735ffee04e740145192835803b7607435b0071bdd248d6d804a937f5237d935b604658000278a3384669b3d2d6d8000002689e328017e3f9db66087660c13025788e803839e170b49a600eb5d8483a19e116c02c9125ef7c4fc31d73f000206098a09ada0),
  (0xb0b14c6757c5bebc425a495e9979695b8,0x6895b60edc00fc60d8bae007420203536de5f4ed24626895b60edc00f460d8bae0073e0205250beebdb29fa8b011565f96859f869d47400073602e6b3802d4700126068c5a55e016a28008c29e0d73d8001150545525ac3a378072e0285256cf8036780541286874580011306284ad9d80395014a23c016a08008768bad1a1d1600044418a12b67600e4c0651c00b4fc004b8de2449a06aca1cc363515951100000a10b65942a89bd3b6db02add9b0ee1e79d05610006c300ce12f28a54a9052fc00712030a3005a6a0021ebb361dc3ef3a02d498a0f0fe01c3809384bca28d2a2150ac035e804baecd8770f9ce8e4256cec01c1808a124d0),
  (0x180706e75428b86044210ed44a06ec1a065a9,0x36c0c68fa5767406dca344a038e230f126800004f174520004f100d4083aecb6cd74520004d10000418444cce19a67d2671a6735e3ce8030035eab26b6c30c3750f51aa96d8cc50aea1ea3553a0003af010f1a8352b6c1db801e609c84bd6cfc01d6808f3f90c190d00003c415212f5b3f007560225416ee220345c8d0f8001d480bc2003f8508a9ae425eb67fe012c51792aa8f0760e62684adb076e007d0c1b175c00e9c047aa2b4a1d06b3ff00922548c4e313328115452b6c5db801ec2450e8359f803a50129f04adb177dc01293d5b87418d4cc75d9c740000790863e0e85173888),
  (0x84562d37214a312e4f365e393139202d8,0x6ba224000ae3a9f0c00b63400468944e4ce980000ace809f507ecb25e690efa6a9834081f4fd9a33a0d4a494d00000104810aa01a6a07026a28069badb9410a64a6b256000013a1058b31ad98c0d16d4082688ba224000ace85253ba619db60176aa59334eb360623af84b6cc06df6108933a0ba3469ad8388d1f12),
  (0x479250c2a122813a8845914e65c57431664d9,0x2928ce800029200008a8200000298a8826b6e8000113040a03dbc4b6e11600081e031400044410851499fe59d0086ce9a48445b068674000116182000409018212f5b3f00737008b2aa341ae8c1097ad9ff008908000407010a7889f049a212600080a032400047103f6e7bddeca508b000403014500020180b4b8c7ef6a14e70038d97a00269ba23a0001cb4027359c016cc8008e1d4347c000e5601342a4768092342280003cf015212f5b3f00729009c53940738750a4d000009f0ba2900027c20000f3405484bd6cfc01c9c02000013504aa8df562abc22de80000d1d00421e95b3e00d1d004a866e257869d4e63b36144b16d8a818bd51),
  (0x692d5626d260d03ce5fbaf17cd67c94448539,0xcdbe00076100bc2003c380653735518212f5b1ffe01544e739f771aa8c1097ad9ff008cc09484bd6cfc01d7c03ba99207b481d0957e01aaa009d222000565a0000f060154c893dd746084bd6cff8045e0464279a4e8000116810aa2a4496c56040a4868e4a90bf593a54d546084bd6cff8044e040003f9015212f5b3f00753009288ae01aa94dcd546084bd6cfff00a4a51735538212f5b3ffc029200008940be00075100bc2003f70194dcd546084bd6cfff00a6329b9aa8c1097ad9ffe014e1729b93ba35518212f5b3fe01118129097ad9f803a78055a50ce8352546084bd6cff8044205b28c1097ad9ff0088408e87c304eaa1f0003a5805e1001f880a53735518212f5b3ffc0284314142354946740001491f0003a4805e1001f780a53735518212f5b3ffc0298d10508dd0f8001d1c021407c40948a4d056ceaa000045c104a8a09ada),
  (0x528e9062f1a108785735169b6df87d2d69119,0x5261130000a4800012c54b600378414273765197a74016ec55932b729008012974e4e006b09ac4336fb753c23a02a1e35bb23404dbf174be93401ce583a7361672e56c9aee7141c11d64012054002d602d9aa01bc40ab637802ddd001157e674068000ede012a052584d8481bf82a9097ad9f803b680400901e00143d2b67c01aca00ae00842c837e16080010f406084bd6cfc01dac029443802dd70011da069f543486cc2c100021d808000ed2016aa30425eb67fc023d02e6b3802dd50011f58367d4bc8d9400012881000047605d290002510304000872030425eb67e00ece018c3002dd30012c869cc1a02889a00000d5d00421e95b3e00d5d004628762ec0c24070c5a54d546084bd6cff8046e040003c4805484bd6cfc01d8c03ab2b8b2025184c454451),
  (0xf0942464921920908d3a34d52893b96d38849,0x94df06b94bdec00a4be0d72963d80149420003d417c1ae52c7b0028c2f835ca58f6005317c1ae52fd8011305f06b94b1ec00a709eeae0b29733857a8e8294a6b4839068c9c51420003c417c1ae52c7b00298be0d72963d801493e0d72963d8014612a6919eddd22788a71d0026ae09b173a3a510522df263c7bd5a71d00cd5c13626eb82a22c6919863f2f61af71d01ee525106b3ee0114426ae09b055b1251514be0037c116a916f931daef1938c3e2e67c01ba0a1f0733e00dd040003e50f733600dd04b11aec90d6b3002df90016a56e006d8221cb6b3e00d85005606a1ed733e00d9050f5b59f006c820778a835d07b801ae0b60f70035c10b1e36868e83dc00d506949171e248d06ba4b1b0024c28935ccf8034c10b9e5a8dc64d1500002442a5b001a20820b9bb28cbd2),
  (0x7b326847a7f164822d2e90c727579a54ceca9,0x69f1c00046605115b59f0069e0314a20d677007d40a511e00b8b4004879051a7c7000118810000f981715c80069a02f733802e2b00112414d3dd25262882dacffe013504f8e00022f02d945c00d2c0629441acee00f881947002e290011a1866b6cc010882dacf8036cc016859f8cc99528000154755d400004c4152d800d1c069549441acee00f681e53c47dc89666a000027c25285b57b83a533a11942daadae0e9d36d5007d74fcd100015968180c9cd8d2e76cc35988909d9788cd1d0b6a7eb4aa77205ab4abc02e170010db53f412d3a3e380008d82f8b5ca5fb002360c5288359dc01fa0ca380170a8009a89dd3400001b3e0084416d67c01b3e009510c9c925b361948003674012bb67c3d967653c0000a22a9ee52f6003dc125a500004541115058450d532),
  (0x6a281289f52158ae4f4dcc62cf97b1f0f5529,0xd5a68adc00fb068b5250f7359ff0088822a5757ae603ba17827b1d0d7434003e413e0d7780023c36965d86f02e988d02648835ccfe00f704473fe87d2776529dc4d35098a1ee6b3f803d41095b9cfb87c92f9ca645a00000a221f488e0079820b08f48971fab29b7163b032c0e3d3389f1d2f4c8e802561b1355b9770e5d628dab4e0d213b68a34fa3a3c4003d85c7635ff00c5f801580cdac03004434c6c5fe0171d80084c50f7359fc01e4317e0121c4003171d8d7fe01b8e009752cb7f1469a311a945aff00b8e40043e511c00fc62fc0243780062e3b1affc0371401ca596fe28d34626a7193fc02e370014e51641cd7ff807a20f9c643c01e893d31443f8548af28a519bfc02e350014a71641cd7ff807c83e5198f007c9277982ef75bcac4671dd8572001aa80b58ee00b8cc00456c0d0000fc816a001a980b6000d4c04b835105b59f006a20350ad66005c5e002d4adc00d440549441acee00fb810024328005105b59f006dd802b0),
  (0x3d61d88dc81b895224d03ad399d4880a9274308ea,0x1a0001e42d760007ec0b5ca5ec007ec0b9000d1e018399c017368008b5bd68d44a0e67c01a340288bdacf80346805109399f0068d00a1f16b3e00d1a016b3002e6b0015a5117b59fc01f8a9288bdacfe00fc4009142001445ed67c01bee0095e6b6926a668941ccfe00fb814cd117b59fc01f70299a212733f803ee053343e2d67f007dc0a270733e00d160144ded67c01a2c0334a22f6b3f803d14a27c01734800871416ddcb2d74a93dc00fa818d263801f502d74293dc00fa817d263801f502ea4dc00d12016d26e0068900cd288bdacfe00f9a4f002e6700122fd1131d69d98552c6003e605a8006870097035aec000f8816b94bd800f88172001a14025c1a3c4003de052f4360e67f007bc09428b70d1ae868007b40a60873dacfe00f6817c1aef0004460545474ba8d251e2001eb0297a1b0733f803d6040001108193e0d77c0012304bc05e9b3800013c633c00013c46ba1a001e9029821cf6b3f803d205f06bbc0011f0400009082582909929a220d733f803ce053343dcd67f0079c0a648835ccfe00f3814c50f7359fc01e7029821cf6b3f803ce052f4360e67f0079c0b5980172c800a9600c00ace801223c00287b9acf8037940128d06458ceb94bd800f28152c6003ca04564c94c6d4e80b88c8e49a6ba0f96e00784086b3002e5300152c0300288aa004889000a1ee6b3e00ddf0055fa0e7aca68873dacfe00ff05344360e67f007f82aa0060052528a7005ca20021f92a4df63a740d7297b001fa0a963001fa08b6cf9c0952),
  (0x5e667b9d756d1b311b2b4d9adf91f3dc8,0x358139c7801e6fc9bca90108d6c0735831961b9f03212786135b6a8121b2f16506430738ec13e0a16dc24a0001490209b438cd55e9d89f94407dc3875b01f3fbfc0309c48334b913f2385b05172381d87dff16cf9b8cc921d16c001a2d400a3f000d0f3001b3d802930034002e790017d8052c01a640a9433802e77001640122b40020300aab8068001a5c02a5b001a5c02d66005cea002c8024558004000d00801b80de50415a80069500b98de00b9cc00455d0a0680007d0b5d8001ff02d7297b001ff02e400349805ac77005ce20021ed0a0d0000f610000fe8152c6003fa05a80069100bdace00b9bc00456850),
  (0x35344227683b3f4e59bc6a48491d2f3a8,0xd0092a2ca14326803bf547ac296d8195c0abc8366f3a5149495034b539a84ef007982217ed4a483580aaae43f93486b6035aae43f9348d6d805ca6de21049c1135bd4c09d7badd3892164c5ba464f82d4e6a13fde014440000f21d0c36cdf6fbc592a380000525803cc583c7a3f6a838eb6c055d734397d5116cc09da5c11a050d44745dbe81a0ae18f78c83420f505293a790),
  (0x468d14150892205e8d02e63361437,0x340040a4d21d61b009d00b480a3400003c20494a029a006b05375a2e47aa4b953f6ecce8013eba6802c78f2c92a478f2c93a070eaa1a02d8bf8b24684a022fe2c934000004f102ab900665b6c688153680fbd4e61e66f12d1378211),
  (0x2958531d50324359c8ec8d548cc34b4c8,0x3400c7a40e9a0496ce001c89390d5ad258125b3800749490d5ad277fe3d01af8518f80894047f1e81a067e28879906890a1f4a982c1790d1cae28e1677d07b29a4c4682d4e6a1237804a856a735091bc024a08b5634c068674b2a268000088c0ad4e6a1237804984000093080007d40ea64967513eeb4017168000122100002420818a7fab3cee5e10644ad66676e0c38ed217d74740000049100002542122e74468e1c3c448ad4e6a1237804a4b539a848de012614c2de1e836af1b5b048e8056d39c061ead8a88d00339d41867625d5c4),
  (0x222d4486325f39583a42283329181f3e8,0xd00669aa3418a07c3569adb0544af10d99625b60e786000524e7860005317187bb92aceb6030d77cb65b039e180014988aa15efa3a75b15030d76a865b600000a4820550af74053adb01c2510c6a96db01bb5dc5763773a058e24649a00b5fa6432ca8d7e990cb3a32d41a07d2d4342d8c00388425a8),
  (0x8c82a1602e4c302e4349262b7a3330208,0x1ae7980012304c55b180070e0200008f8231a0e9180012107964b67000e14047948a683a460004b8400004e864b67000e0c049523056a54273c18001545af16d47a274e325479619e798001221325479a59d004c88d561296bfde6543a67288004784269b3a68396ce001d5020cca34014da2f4d0010509325ad8939ed427f0073c0aa9a8a5335ccec0af24019fa9d8ab887d4be9d01a4d50),
  (0xa650ca6f9990545c41332e523a3e223e8,0xd18b545cd425fe01121221000890ca41eb31ce0113405488f745aba304e98a53847c00029329c22c5a9ee6a13ffe0149529ee8b574609d318c2928e0046449aa17302a7dd545a0000e7c04a83070020a0ad8300105045f7fd0d0c5a9d06a13fe01030570180081826fbfe8d0460007360233c2e6324d04600073202ca786a64b32d156ab36db9e1434d4e058b43a17938162d060be700000218a62d724d93a9d0028e11669d34b6021d0de7801779d1f0a5b834042800043a0470),
  (0x170e46e24128b4928b9bd7f4529bbd4cd72e9,0xd007ea70219340496274d0d1a580a46274d0d1a74f558d0036a8182401ad06daba900dec157f6a6f6aec44068000ee4056c6001dc80baa5a454befd440d62d4e7b509ff008340b16a7b9a84ff8041a056c18008340b4298f808ba011068a7ff944fee441ac5a9ee6a12ff008b82c5a9cf6a12ff008b82c5a9d06a13fe01058171570180082c097141f77d5a65c8b2c4358b53dcd425fe0115058b539ed425fe0115058b53a0d427fc02090200008a82b6060022a0ae0300104814a2a2c4be7d8b12c3788d18b545cd425fe011304884002260b16a7b9a848ff0099092b2a51d4637650f34fcf8cb04268c5aa4e6a12ff00888248200111063262d4f73509dfe013c632c00013c632c000132146e8154f01fca97da08fd8c2d18b545cd425fe011e12210008f0b16a7b9a848ff009a20000268800009e298aaffa9b627bb1a61cdd9426b46b12c7c8b9de53bfc04b148716a9c2284ff8043c162d5284509ff008782c5aa2e6a12ff008b0923315610c34f615f65e184),
  (0x618d2b3a391e282d373f5f3a483f373e8,0x35b07c0c0004d11e6ec367965b6d07ca2d7212b67fb009c824ac98fe9ae9d03af3016c9ac089aa56eabe96c0a36a95baafa741ec8a0d00b63b9d0d6c0738ee746b02281c329d24d6d9580acd6c376519a80002b2d150b2453029a7600dd6d537ddb9db6d04cdd6d4b672b9db0d37b831e38023ad81ca4d8a694b60355ac075ba239),
  (0x2733211f272924432023362f2e4991398,0x34143555096185725365019d0ca165468059654d0137140f5a015b4dcc9526a10599d0c68c00234205451a00b2a29a00a27f6b42a049da00949c00e588940b32b6dc099994e85b1bc016d02b12143445ae4256cfb00870c5ace00b58121a4e091ad86a408693824),
  (0x89717311151142431c2a6c60762c5e2a8,0x1800005258182c6f248d042bfa637588ce1d6d80a0ec7e7cb02f86070a5a4a16d809da42f37af6d339b8627fd4a1d70068dc034301a250ee00b6c0536069d0af76005b20360d0b0a30d0629a2a2634363100048411b1880025609af355000004b840000252085e2a92d8c40012a11b1880024e0950d3dd1a8268a7fa94db1e2000a23a1476d3af2707253926d9),
  (0x29203442665b4a36403e48313f4754ba8,0x424676c1067408155435b01bc4a759235b094206090dc564d6c7c0c0004f107ad58e60d34b7a000009a206ec1e6a929ced8c21d394e72964223ac061d9c89a526b022726dc298cb96c0a464db8531973a3d8be0061823d2541ac053901c890d6c06391d9054691adb00d9c1e8e6857935ead809daec123dcae88b748c9cd83d4962fff802888d800610e84653b52334cb31),
  (0x80386a332b3721252f2f2943262b40388,0xa48f8300012a13e0c00049c10d76e549d6cd42284a4812d929be1b0001447451c94987c676c7767979654e857e664332cc13dd9d1cab53a194ba28d00aee81a6809b84a3e92d0064a4c34b2af297859a9d0c7c80043c117051a00aee79a680184a3c92d6ca81271a1d2499db00f04a7953a9),
  (0x43414d8739618d2c3a39253765579e8e8,0x35b6c633aa3499ea96db1b516a8d267aa7506bb8019180844aaa1a835dc00c84044aa306bbf003f855a53a35b1a8798781a49ad863c48004d10c35f107632db7b1724aa306bbff004e581255be737874e80fe9ccdb26b02262776e64a5b028d89ddb9929d072665a069f0a3a8887b20d0d80061e02b0a37d785e61c868315a29061837ae414088d0f8300012104f8300012b047ac58f3b0b7453134a800004b8400004a410c9973bc634be4a2),
  (0x303439644c515465b2353d403f282a338,0x6981961d3b1269982c3562a596da3ab6dcfcb4a7a12b00047c13ad1c12503bc4758f480044c1314a15435b22900088820cad59d1adb2290008f0858e76249adb0000468454257986c8f232db63d200116118f09000a48c78480053161a1fa9680a75b07098e75fa5b022534aa6a5879d6d809784c73add2db0650b84c73add3a309c59da1ac08b7f92468d81cf03d664),
  (0x46443961b76aa55d4a37714c403f461d8,0x4606001ea80a46a1a1a35d80160a00d8d41a50a020a6023d0d1140001118148a3285e95246800012e10000442058f240025c2000024e089fcc88b64d158c00023e089462db37243b4a9318000474163c240029200000a625136cdc90ed3a4600011b04168121671272db0c28ad010de37dc4740b408c6a1b396cd8d2c0184c0244ad01099a0fc4740001130429992e3b2358cc4d06d339f6934c6075b73b3ec796602e50e5d41840a23a55bae8),
  (0x8dc77171423ae04e4c585837453535388,0x349880012e1136bac0191c023ae5296836a5310002542426936bbd803f30126d7580322804b976da612ee74000024c2000021e094bfa9d04c9a00001221000010d0473f550e252d0a94960bd8d340e7527073dceabe11a4f000094ca780004a6680004a613c0002529a00041c119a1a9f4de9d6684580020a087930a3504000818209478b5d34664d00020208d5f9cfa4b3422c0010e169caa60d96614237f1e3c234e80000418471ce049340252dd42e365a012fe7ace7e9d8166187b925b9),
  (0x18914b05a4c2d1cecca0a9128502e17d28659,0xd00066700b8069b000cca011fb0a034000cc60122051b6da89037a140003c7804380e8fb20d4100021b02c854a21c0167e00ba40d44e7e90d142c100021902000046e0630c00b3d00675836af47c8d9080012181946400090c0c1000217023600196c03228d2067910bb889a000012081558f09000a22a50000854098a996828d228c488c53100025e0ba708001497326f8d000a49d384000a30cd00021302e9c200050413ad1c50b96c559e51d0a9d384000a10cd0002110232bfb5af952858aa2a4800004ac10000014a117f1a8ff9f6f81d71d0c0cbc4f91aa978dae2d9b03c742290c305afb8b91d0000092820cb3ae092d7045a9a00040e05d384000a2264781c65d5704663d384000a4a51f30ea90f94751),
  (0x9683d0514e53534b7164475050585e278,0x343e38000898326478019e08f6134d02ccd4c4d0a92a9400011104719ab826967f7e545497c060002989f018000a30be180008f08e4d2330c7cebd3cee3a180d68e329e2a8f26e2c05d1e36a3c86e1ac647401cab471535d6a5d67147117ae3c4a7cf8d0e291d01ad1c54d26853e5c5f0c000464717478da4d7a0541791d1ac7f0032845dc39f275f110d02052a48256d39311acc12e84165848a12a89a300a39032cb337f19c5b3340dc6fc7a6d32aee523b6c0b37657612abcad72ad8ee90291600),
  (0x4f545e88353d212f3345431e32619e748,0x1acf8e00023421f5815a35b3e380008b08b1c988935b600008908a88186c84ab2db7c300011c47c060002921e6b90c2db29d6c1c26219ca96c0896bb8f2fc6e75837a1a1ac094587d92358c0fe8d78b26b6c6d94db37c9074b6c6dba0db37c9074e9f8dd01a086461fab2068f637801850239bad16adc835f0c00045c1715ec6f00306041e193bf55a6310d0f8e00022a08cdacae8094e6b288),
  (0x5b1035304773b45e7c2f363d333734478,0x6c0a328020ec6f801d442b1d580d0000c6c04ae06800063202706b8a962f8018b80830d528000115058d7380315013c9051a000024c2f83000126100002260b1ae700626021b5ae9a6d592000122104dc0390496e53c0000a4cd0000962094928245ace8076e53b232c07bbb1a1434a740000448428bed1a6c0def2ac4934db03c7628419660376b5edc14ebe180008f0f286350),
  (0x3639222875a78a46427a4934474431418,0x6b00708ca4f8a5b0132c5d3798a9d00165343403baa21237941454a23c0177e00b5b6fdbd8c9a0000274209400002660ce380177a00be08ef0e94a74c00005674000014c5503c6057ad82479a2200ad24bcb226c469202b464d3575911d6d96d9c6e0070a02089ac60de863cb6603ddc8c826509223a03885c013149ac6c0e1ae0900399cb1b0097230b7f01847436d9b38d149a603deb173cece72),
  (0x38d2422f303a484d505c8631371f2e378,0xd819297f7e51e9a31bc00c3a019b1bc00c3a01931bc00c3a018b1bc00c3a010ab2b488800224276b368d002f8e77c49a00b1e331d658c099652bee1f4ebe180008f0f282c2868f8e00023420b56d5a347c700011610b1c708935b00002242a82061b1feacb67c300011c5f018000a481e6b90c2b329d01c26170ea960242b8fbc78a9d0369fa1a0228b07a246b0105fd1a7064),
  (0x5a3a2c323e1b30343b432880c3619b518,0x1ad8743002c0e004bf2f1c96d9812633d5f033a6c097aea69a6c61c35c0096db660ca3f4fe2b3a016143581fbf4a01235b038218869935b303c25fb28a96db02a5aee3a57db9d24519d0d0de52220008b8298ab8018a4027ece868d00002542f8300012a12220008a8298ab80189c0278c05049a1500002260928f186bf2db2a4be03000149000022208000053128186bf2db3a000011e10384afb3e52),
  (0x2196cc6481e8d9cd620d164ce866a14d2ea39,0x1a000011a81033e7a34dbe380008f081dd42419269b7c700011a1194785d15b32d3657526edb6d1b069d8a8f2209da5d3cec2c0b07bd4ff3464b80194c03364b80194c03164b80194c023592e0065300d3a1c072cd18d9c54bfe004664c6ce2a5ff00232c6ce2a5bf00232f6367152ff80119731b38a97fc008c95642e33a5e845b628386b00007620200008c821ce3580003af01000045c108a34ca6ca7800014c7565258be00649008109ab5a6a08000508654c0000a22a010023a0a514e00b07801959d9df139ca980001492cae461a6756d9cae0071b00984d8d9780321805bf2fa095b672b801c6402db4db495c00e9404ca724f3f519),
  (0x3558363b52aa2e76312f454a447924f28,0xd86698da30a6cee32300005674084f82f2ced8052dd2c2d53a000012b041855355250000089a0208493ad8a400005254020044b014a29c0163d002ab3b39d274d817ea4412d8551d05b533fb8024609c67b4a1674c088fb89225b0045201ad666c6f0033580402b29a258be006690080aaa6ea0000048843e90d6800000a2329b00002a6091953495264293160668d9f003308064d9f003308062d9f0033080429b3e0066100b5f35171fc72),
  (0x536465753e8f9a96b2f67bf1ecc34ba38,0x68498e689b4705eb39e88d00bbc9ffc3657d6a6e60b084d00f8cd740721b64a338000616c61ae0be79955a8118b08c760538754cc0060b802f00d7205da054b17c00c150054bc0060a802b01ae8001cdc02e1001dac02962dde00c13004be06ba00073500b840076900a58b77803044013c1af8600022080820a0003b3806505000607802540ad386be180008fc0800023f02f0a0003b2804000118c0400181a008000224c0271a18a000397804000093408428c29e734000013105f030001310400072d00800012581000013f0400004c2046e153a600002b3af8060002b8ea000027a0a58be0060380200008ba020a19fb6da4ee0075d00b65080004e87536369e00c050049b5387c266400026c24859ec52ceb61f0c00046604a425ee871c023302accd4e0e89),
  (0xd95d607b27914606e0d09c625f5dc7e1e7a9,0x681c558d14ae54a23c01685002d79a000004d85ae0c001361000009d0ce3801683002ef15ad7018002b2546b80c0015c5255017706b80c001544ad00ae4eb80c001595680542703647e890e67a7170036c103a3801679002e594d0391534016453bd6c011b727c32744a655be1c01671002d9bd4680000962d70c0012c400004886507f0059bc00ac461f24d108a12b7f160124611435c95bfeb00922845095bf8b009629447802cda004eafd07156508a12b7f1601298450d7256ffac0252845095bf8b0092348e0059ac00ab6ccab20a7a507bc01ac21d07f0059a400d19f68),
  (0x4e77aa3d4069673e4b516d4f511216118,0xc60b139d3b547f8ef147538447003e410111ee435e929c7314e111c00f70409552708f1c01294cc0abdec07f4aa3a015772c2906dc8d02953b9614836e4d0202001e20b55411bcd1ade116a001bd02d38410040eb3ad1311659e278d77c5d4740109c0b6da27799316c010b758df0d5d59b9474127ac7003f11626f9ba3000089ac00a6ff4826ce18298b6007dbb42ab51d43b4a3a0e0681bc1a030),
  (0x45735ab4244d4d504e3b5d54296787398,0x34450000091c085229b3400013e10404003f2044adf6feb406a001b2809538589e2c9da4dc00d8c04d8cdc00d8c041b3c00b60801cb3f180591199b0f59d0000004f14dba3130968000002689c7c5511666800027204b6df4e8aa74108e005adc00cd31b4d25004570d5f225b480000a620a8fb1a2d82d9a40000511016f2988b6e9b66c73af54e98d9a80069e0254e188d81b32c6ce40034d0135c0c0014934d3010d8a53a63038c5bbb7d2),
  (0x61d093614c4d48565a5f576445333c5c8,0xd251ca249b6587c80c36a0e26a125bd2ab1c013c4424b7a5563802742212929011d26be7e3916800009a2000004d8428c1476eb9501f6afb1c03639649b7d2ef721ea0c78e802fb848d7097fa0a268056c6b58271627138a69b31fc76facf405c7402131313b0b02ea0ba44d2a055744b19cc8d62b0d8a9201ba43aee95bd7c461fe8e8149220fe9b2ade224ba2c0d75997e045874c794a71421d0000dc4043052160680000f0404e0d0808007fc08b70d00006d6020001fd0290a38),
  (0x43924744a26aad58c15d44952e75127086379,0x1bd0f80035480400002689a7285d13b20476d808206248f755c63a607454fcaf0f26b6034d0fb42da224459b021c1031229887c31d7254e0069f00b52a70034f8054b60034f804794e81a00034e805697abc00d3a0152c6003da05a3d3a2241a3d2a70034d805ea5f001a6c0297a87003d6060eda6f0990de50000d32015a5eaf0034c8054b1800f48112976d89d236500004a8612c00025423d2a70034b805ea5f001a5c0297a87003ce055e18eebe3e4d01a953801a5402d40034a8055d4e14343fabe8b117254e0069300b9000d26016b81800292d70300051134b9d56f7d311831a31bc00ca70041cc6f00329c010e213d8b4cc118b406a97c0068f00b5000d1e010e213d8b4c969890272fb6a3b258e28e8172ff22c83c8),
  (0x20ab598fc33194f27f3d2ad674da3154d2b89,0x3416254b302167989a2a5446003d205288f005c9400b54995701c262f8a2a4b5c0c001492a23001e70348e005c8c00a73b2e621de6d8f71ea45c00d860174e2e006c300ba51700361804747002e4200609f967ba8fb862d00036080452f0019ae009cb0354b60035f8040001e1023d141a1a8006bd00b54be0035e804a135d0d528001aec02297800cd1004617e9c91a000004985c8006b900882e1d41032680000122172001adc03363b80199a00873d87db1529d30000159d566c7700332c0100007b820b05cf966f73d29b801acc02e8cdc00d66017426e006b300b9f3700359805cc9f0033240172e6e006b300910f464199da45c00d62016ce2e006b100b651700358805b08b801ac402d7c5c00d62013571700358804c866ea27439000d5e010cc9dcd591ac3e000d5a0112c0bdee9e22a4d6c414be00355805193e0d7297fb00278bd64ad5d99072),
  (0x49e00a270b2f13021b1419d0ca3354a8924c9,0x372a60000524460f7369f8002742592f71e4cd2121c00fdc067090e007ee0318487003f7017c243801fb80ca78000142194daec6000a109521800f2405d51535c2cf968d7060009909281eb4d34158c1ee6cff0004f11b1cec9a4a9098e007e20347cc7003f10100000a4b5c0c001498c1ee6cff0004d154c6003c301a4f002e7e0075f9eb7f553d49b801b7c02e94dc00dbe017466e006df00ba1370036f805cf9b801b7c03183dcd9fe0009cb5ca9ec007f82e9e005cf400c4ede1aaa1284536378019e600c98de0067980316378019e600c18de00679802f6378019e600b98de00679802d40036e8057085c3336e4d00dea1a0a2f74891a084001b5c03ca5509cbe19a9341080036a80400004e849568177180472d2a5446003ea05288f005cc400b553a1d6d976023b2a23001f302a08822b480bc98f522e006cf00ba71700367805d28b801b3c02e845c00d9e010e8e005cb400b147f9276ef623a3624aa1ba68e9bc22c6c45c3a00e1b307931),
  (0x734897e600d9de3ce77f34de01b211d5de949,0xd9c0000990c678000264221000684802f82978c008bc0800012705dd2a728d1f052ff1801598cd40001599d2327c14bfc6005675ae0c001358100001358105335dce33935dcc001438161a800682802000026903a70b1638939852c6003c3011592ff461d3a03a8534a9ae0c001318100001318104497d52000029e0d1ae86000a783183dcda7e0009840aa83001ef80a514e00bad801959daf593ae536bb180029a0b04cd6a6ba0f96f7005341000013f055395f9973ecb94f00002960b04cd6a83e5b1c014b05ae0c0013d05ae06000a49ae97b4d9f69d129bdd06377c0029209337296c6c1f2dfe00a4822d00b56426e5ca78000147041335aa0f96c70051c17328d87000a3828a73c57bf4328463a08faa34000008b834adf54d129ae0c001330400004cc1043b2d6ab2a6000053152000029c346ba180029c3183dcda7e000988246ced418995300002889b8c1ee6d3f0004f84b2b91d899),
  (0x17258e0ac6e4fe3b5f61c6272ec699c13ecc9,0x1b8700b6ca006a97800c1e8011e80518f8081ac004b2b62401a4a02a99800c1d8012b8a7323201a000691802a5b001a4600a99800c1c8013453991901ad760007c203082a96c006908020c0a000c1b801620559229cc8c81ad7297b001ef80a963001ef808001a3e00a963001e0402a5e00306a0054b1800f5e0152229cc8c835aec000f74040003dd0152d800d1d007940003ff0100060cc0080007ad0098e72e62521ad7297b001ed80a963001ed808001a360080002342a58c007fa02a5e0030620054b1800f56013722ef9b47235ae0c0013e81e8552c6003fb010000fec04108b7637010226b5c0c0014c81052c6003d7010000f5c05a80068b802000027b02a9c14cd9f5e21e23152e041ae52f6003d5016bb0003d50172001a2a00b5c180027902d703000524d337a07e2f74f45475ae06000a54082963001e98080007a602d400344c010c5cb5aabc8f9a8a93020518d53be003d1017328d87000a4c0942f3720bd98d3bb38e87a97c0068780350a57678654c86884001a1a00be0a5e3002330362c64a5804f748d650f52f800d0b0040001188193e0a5f18012905f08595b3fe4),
  (0x5d418dc6f3e1f87a4c27948b4793318832189,0x1a00001245ae1800248b60c0010a10abb71bd5d16d4c291422b7a13c5804a6115b5cf427eb0094adb17a13d601061134f22ec359c1ecf3523a0000408407123d242f4a5d69c468c000218802af8c7f190ddf2a44d1b5cc00104403dd5b18df96d1b1d62db360c00109019752c972c825b4d3b474a0711b599d8c41a00d79ddc43651cca21a04688945ed31bf98e23580b45281711a9a17244d0a812e1a693b675106458b60000052400bfc90439f634887f1a3adb00c1fc192529c8a30f71d16d80a03f8324a5391461ee3a3a2f000d35800),
  (0x3039205168512b32224b2f35509962f28,0x34000042413c342100010705af1a52854a9a1304001361356d8201ad982000990800001446dc8e209c668400043864ae4a044eb057a89a92d829ca9e39167400df374d60840004312fcd9525a00467adae676c059229c3853ad7300041415146f7f41ab6b9e84f58040c15bd098b008182ae0e4fd90d12b60c0010104365c1c9fb2348456f4278b0096308adae7a13f5804b15b62f427ac021c215c139e1f5a4),
  (0x4e574a544f264b855297505a3927512e8,0x35b004d5ecd3335262a2c36630be9b425ee77d68e3ac037b35534ec4bc62686c14a893b0781f0df516d8512893b0781f0df51d78503ba834a280001068135bba86800011305ae300044c1000020b026eea3432a1000104816bdd0f4d000002642d706000990a10001038170948025ae0300056742343a4cb3a2d8de024701164e8f18d4ec01763b7c27be7405fdaf12682100010d0555d97b2c8b2c89a3f2e9),
  (0x223a3e47372c3c3a191a2e3743853c4d8,0x6801543d1ad894115db9b126b6c60ef1d769565b634db88bfdee751a760330a4838c3ce84f40449326b6035cde2c53696c1a939bc58a6d3a3eea0d01dd43403f17cd448d0729c126e88c9a152501e13183994b6a080005268040014c4084b0a4379a473ad81d6fd55e45e5b6036411ce8fd280d31),
  (0x3c2f2d323f36c820a79d2246564f3e368,0xa62d0d70f87e719d1d51481e95258613b81b39d6c1e439b64cb6d985f7fc67cdd4e8609f1d94ab65eaa466992fe380288bd549a64be8e00a226625c9b440f6e223a099c8e9a26992e3802010336b9325f7004020426e391c46ca6992e38021e0cdae4c97dc010f042958e4711b3a29415d468000024c2059aeb69ac484000910825c035889600000963a0125045399db6863bb19bd1ca761e3083cc33f9),
  (0x3d2b303a4432706071ca6f6169a45e748,0x36600c66642c2af3ac046d751235807697985935b6033e3d8d1d2db601b5d77cf573b9d1c14379cb683400020280b5cc0010140434e5b4346b8600091c09c2845460923452b64300048a07c53635d0912c9a000004d85ae0c0013616c8600090c0800009e829ccfcb51296856610002642d4366332cae5b39dcc20004f10977e6df76c208e281000268986db32a7782ddc467000027336ba30004e6610002724b3272baeb9447436430004a4123e6aab76a4d2514a6b8600093820eec8a1b9972),
  (0xbcd13f2e3d2e2a3a6039442026b1ae388,0x684c10004e85289a8c787c082c0cc08020b03ab6bd2f0496cc10004d85289a8c787c08240cc0802090200001446ca9de1d676cc07b7f23ec2f4e816b0a8e865983576fdc866929b9995fb570e7400c013924d6ab0059a75a6cb6d9420000a4864a9d5b2aba75b60e51d3e2ba5b6d81fc0560932473a06ee4a1a650b51b4689040012214a24a31e1f02020c80802020a32cc2a893589040012c528928c787c0870c808021c298e7804b2d8d06ed6973669),
  (0x204d0b6e034a8dc6d80f8d5447150949a89b9,0x6c19caec12adab9cd1ae4c17dc0107066d7260bee00838326b9305f70041c18b5c982fb8020e088400042622d31496a8ad73000414127028e4a0d250f518f0f8103052d721ea31f9f020609287a8c787c082500b7250d254c50f518f8f8101041b1c946800012c5ae1800258a6287a8c7c7c087084e23f4d108a50f518fc3e04918452d721ea31fe7c0923040008508570d9bb2508a50f518fc3e04a6114b5c87a8c7f9f0253040008308a386cdd93a05833a34c6ce965efa49ac96b90f518fcf810458d73000411080c73bb7196da6287a8c7c7c08483a60d59baa74250f518f0f8109814a1ea31e1f0204c02999141ad14000108810c7e0e4868250f518f0f810781000046c14a1ea31e1f0203c02e58c0f04a46a50f518f0f810681e5000041a046ca2050f0e4),
  (0x25501874359afd644a2f4a51e948818472329,0xd285c85560b2c0ad1834943d463c3e042e052d721ea31f9f021702943d463c3e042901000080c0a50f518f0f810920164c340001008100008540b5cc0010a810000427010000847008c68943d463c3e0426052d721ea31f9f0213024a1ea31e1f021280800043c14a1ea31e1f0211402e894d4a1ea31e1f021180b5c0c0014212500004230110f5f5ada030005314a28a31e1f021080d008021080aadd49c0b27680c00144528a28c787c08340d008020d02d1067c299da03000527401e3466743516c6f0121a008826a9128cd400015984e514a1ea31df0f8159d4a1ea31e1f0207020000144400010381080850b498ced287a8c787c081408000052402976f6ab29d6caa08001018184000438496952375ac89b2946134a1ea31fe1f0293092800052653845287a8c7f87c0a48000052402c98c74169d6c9200043c1085a9a83d16966018c3dd9b6de7407534a498d2),
  (0x1e4f3147222a2720192d98271e2a37218,0x2cada44eea650f90c007e82954aa220d1d2a616cd00004d8425b38209d0123086b1815ca2609d0056e31358a37189ba0e594d2a0949b9654a6f8a13d060149129be284f4180531252a576e80546d77a771943274189465cdac61b68db8ab713a09f2f40),
  (0x2d9cc9ac0454391ea43097c5c342699ce47d9,0x6d98147af7b0ffe43b97091d82122c01fd021090600fe810eea1a314788007ec0b5bba8d3e284d06012105f16b909b8c02420914245803f20655dd4d5400004b85ae180025c23c4003ee05bbaa9000014995300002927c509a0c02542f8b5c84dc6012a122848b007d40ce57707c9d3e284d06012617c5ae426e300930890eb35ad7018002b24241803e2040003e204c580b3f6993adae010800a882d71f7fa819d0b63b8094b004db5afe86d2701e322b9dce8788007a40bc6a45114245803ce06533494000026e088a122c01e50336c3484830078c0800078c0ab019ebb041091600f0812e010800acadd3a2d),
  (0x110a4f283230e4909378c2de052208cc74429,0x680264ba9a0d448bfbad800005117ad2f1400f6c042da8da4ed8c37c1285a8c7c7e047418125459c59d600008a2c6232bc4b66309e29b13cb3ab8420023434a0eea1ab4b5d07fa8022c296b9ee2008b08c496192344b5cf71004484000022420001e780be0942d463e3f02260c088ce6e9b49a2d2d741fea008e217084004718080079a02f5a510518f8fc08882b3629728c95cb52d73dc4011440000228800079602f8250b518f8fc08f08a6c820787c84766c6d940d66c1ffe2a31d00003c7010dd6e8680f67a56d2c8d661d95b75667934c02898fb3508222),
  (0xa3c2fcb58f677b2b3f4f5671393b393e8,0x340000908200004bc15c1080090828a00022d02266800004b4154000115813c4003fd01254bd0401104056af152b04000029200008a4097010800a4bc4003fb0100000a6297a08023f034578ba000012904000113813c4003f90125e82008f40a8a63a808007ee02f5a510518f8fc08ec0aaee1793a000012504788007ea02628e6a9000048c11f41800fcc07592bb8344e391547e619d2280008e8249851a064bd040118814a985340daa5e82008bc0a879bad00000a22d2f1400fa4042bb5964ed980c45290786758db6cbc11d389636db7470474e2744500011e124ba8),
  (0x831b4e8c23572e3f2b1856942b34296f8,0x6db0dbd69441463e3f023180ad523b409d025429a2aca00008c82059a855240000284200008b82b808400524068c56e8016ea5ad0c97a08022c809abeb71383287aa8b2ce800008f0816e87ac01aabeaf93a24fa9ac6552f410044f019a9f56f426719741805258d19c9060113405f2926ee98c7c6307ac1b64adc502c9d442813428698a10a8a00022f021727b1aaac8),
  (0x604e3e3c112b5d944f406059872b32808,0x1992f41004418055d68ab8e53ac00007bd00845f19926b3039743c3769a59b0513a1e1bb4d3a098d48a1214e99a000013705940000099c0a69d30000159d00000a10aba800022f02059d05a62c00008b40b01a9a3bb00000a2201a93dbb00000a480001148101a91fba336aa5e82008da02e54eac00002989b00000a4a5e82008d603454eba6ab69b4beb18d965736549d6db0dbe0942d463e3f023280c06d39a),
  (0x583236a0a7716b51614e839c3b5b85338,0xccb80840052432fec1f6d9d660bdc835ccb6362c59816829d6d800003ec805f04a16a31f1f8113a018037bfadb0404003eb805eb4a20a31f1f81136015aa3a0993ad80000990aa788007d5008e480ad80000292202001f4c0273a3ddbadb1e2001f44022472badb30fa0c007cf009b6b75264eae04200262084504ba9a4e000092825cc84004f8752561c1624b49c00012304b9908009d0800005112cab730d671809b7fc821994eaa17321001321b87f96cb2e8800014904e83001f0c025b7fa2c72b4e813a504dca52),
  (0x9893514e6ba0ef6e377ccf771e829b378,0x1f06c5285a8c7f7e045104e907c4f41a3ff3123f06c5285a8c7f7e04649d20f89df1379446475c828258de0243200561a8900023b80818287dc69616240008ea0200001204045cd000025f02b808400502049410a978a007f5008694d8000159d520000974097410800a783408000a629a3c7003f9804ed8eba5d0420029a0d020002889aa6feecc6dad5b80649d94f000028424a514f1000fda014e4a94d8000159d9530000298a80800143047d06003f5805575a441b2a600005113a0200050410b6e09026d7854c9d66a837c1285a8c7c7e0454805c1b9f6b30000014937ad28828c7c7e0453805ca91ee44eb32a185fce692),
  (0xa948aafce6fab98d3f77b1e5b334f2ca74cc9,0x6a5e8200890a5ae7b8802250297a08022502b4c1f8a00890bc4003c7c01000045414bd04011c601649151a00008e200008982d7180022302000088c097084004714bc5003c740100004708046ebba6a5e82008a296b9ee2008840a5e8200884096983f1401145e2001e360080002220a5e82008df00b7669892f8250b518f8fc08f0ad307e280232f835c942d463fbf023e0be0942d463e3f023e0ae108008c800078c802f8250b518f8fc08dd00b0451164c674f835c942d463fbf023a0be0942d463e3f023a080003c5c013cc0a8692d73dc4011b052f410046c13c4003c5401172a6cd1a35c60008c8200008c824bc5003c4c01000046b804601421268f5b5c9441463fbf022e0bd69441463e3f022e0901000f11005eb4a20a31f1f811aa01948b434b2d7c1ae4a16a31fdf811505f04a16a31f1f8115040001e1e0085904962dd3b7c1b14a16a31fdf8113048c146387c0786802a35aae9f4ba74f835c942d463fbf02220be0942d463e3f0222080001e1600be0942d463e3f0233c0302e4a1a7adae4a20a31fdf811e17ad28828c7c7e0478480800784802f5a510518f8fc08cd00aed4bba3435c60008d08000234225e2801e0e008c394124d096b9ee2008b0a5e82008b08f1000f05005d233e4ccb4f835c942d463fbf02242f8250b518f8fc089080001e0600be0942d463e3f0231c022b71c67f69d7c1b14a16a31fdf811c48c146387c0780802ab55a96c486e39),
  (0x84aaa1907481831a3518691c43246c9d8,0x6b64a04a8933d251fb2f823fd1ed0fb426b719600009e2045d7241c99b1c3a5fcfbb08e0b785ad800009a2027394ce2d3be0c61ba61c400d2e21db6db62b7395f15b200a9f63edbe95531221d0273645106c931f20ad3412f2784d603a9d1a09dce0919b50de9b974aa216c0a309d1a09dce0919b50de9b974aa21d16c0034009268017001a4f801a000492400a8c7e02492004600d00b300d01acc0456a003301a09405181af1000f2300425e2801e46009c1acae2b5c600089c09c292f1400f210072815630),
  (0x860bf6ba6b77fdb8acbaf8296,0xd6c0a6146b60530a6b6d8368a85adeb61476d3b2276c72539dd19d6c0770ea358058fca649adb015fa7e92cb6d80c76d99c6a94e8141a8d603a83535b026e296eb5b015b4e749d80a4d422033a02cb4a1a051d88048),
  (0x464b493e424d55414a0f181e32d1b4be8,0x1b6c1f4684f2f06598eb6c07a823f7e768422db0ca4a08fdf9da108eb7a977a9eabedc9adb1411fbb289e116db03cf0899c8e5594c743c2003f1177a78fabfc9ad82823f50a00e22d984cf0899c42f338c7460680d306870a061a4a62d8a03ac6800012c611c0002420c22e7a547478f01210611c000252080af34000092200004b85cf4a8e831e025c2000049c1015e2a5308e00012a1845cf4a8e8f1e0254308e0001250409ace5),
  (0x31202148ae2c36373199212a49814d3f8,0xdb028a01d9c4e8051a146803734d35b0a92d293a0a2784b6253c0000a4ca7800014c653c0000a3092725154a19d05765980b2c042bb2a1fd1a74c043bb2c97d96c2bfae231ba7526c91d0f7256de7de056c50016d8aecb11e65a0165a50d01476201235b728a29cbfaac6cc9ad89400004e84000013304755dbc6d52db1aab28ed6b64445dcec0e8675cfc61d11),
  (0x966504493a3d7366e9eb370f91337,0x36c269dc58d88e92898e806983488500c3545d14000117810634000012304a538d329a35000024208000026c230f6f5b6c88000970c82003c70112ebb5b24d25100089c0ce5100089c0823623dd3603f04ffe25b6cc31fae4cc64e80000258875f0d34d826413fe096c607d955c4a8ce8784007e4097651ad86e85a6b60428076712),
  (0x34422a381733a76a3429334e3834262a8,0x1b189a1f0f22b3adca0000963e48da6b611181c25b0d88e1f0d8db3a71ea35b2518a911ea6b6dc9931b1ce4013c4e4c98d8e72009882738617af5b00001344000027c216d17b270613494122c675b077408e9adaa0e21bce4b600001496c1254474d9d630458ec4b1b2c60aff7be87e9d60fe80bd34d8886f092),
  (0x71c2da45ae1b31d6f123262b132b7,0x36cc19494dba5674000013a17c0600028424a22866b7aabe8300014c4b2b16504c883dd86cec2441a03f675b30c86179f64b661b50c2f3ec9d394514772ca684a0000274200000998238bf9ad6d8a851db51b097254bc099db61c952946674605d11c9125b05288e4893a1a9eae1a6b6088da312),
  (0x120c45c221a1617d4141239046b411a4bc3a9,0xd360dd0b4d301c403b389660a08076713a00a6fe868020a3b537f46850a000012f811e2d9b926ca780001445500001318125a5000082e02e29e30d796a6529e00005240000292000026102000014c5f018000a6200001461000082a0200001450540c35e5a99d000013f05b250000826020e13774694b232c00013d0539440009e821585227aec39d6c00004ec1000040f01e50e12c27ab4b6107e00040d011a2c29088aa3ceca7800014c7500002058087092df99a5b95300002888d1a585204445799d2100203808b635995eb3e75816b837f00172),
  (0x44799a57242433314f583355283a39498,0x1af8300012f07c5031a48200112817c980009683ca232994d2524100088c0be4c0004ac1000013a1123066b6000014c4d151ceda8f84b92a3fa8c892a3fa0ceb006c88f4c92c30495761eace928f9300012e14d8874d64d00004f12a3488dfb92c325655d729b3494d84009108990268cb2d03c7c7924d6d819e1b3558cb6d828d86cd5633ac83f000212808bb28),
  (0x725c6f62ba7b522935285150302d3c3a8,0xde8000090408000411804162b9e27641f8001042010467daea67632c00013e1e50000207c020d0a6aa46780002742d495190b935498c98000292467800026c200000a22000014c52e4ad84c6460000af0919e0000990848945d12a4e100205c021202c5e4b409014cc2581f6fe80dd669d2502b03f4d27000027881dc334ec96ce00004d103956bf2ece05c956ecd8ceb60b1c99c935b6c1363c638ccb6db0a4c78c7199),
  (0x43475a1027462743c3c8eb6d76366b568,0x68c0111b6e06d9c44d66066aa5540ac48c5b6db6096ca0be2f374fa28e8c068580a38c0d72050000f0900418346c140e186930a00008b202018d7c0c0004e8695450000457010000f0300495b7809c680119aa930800455017ccc0004d86610002660cc2003c0401236e15498c980002924c200114c05f330001321984000988330800ffe01296e1747ccc0004f19840009f08b187b5b600002742000049205ea42e514c4ec01b655dd2c33ad80000914080004138048076534d8820004128047285e5a),
  (0xb97898b2aa7448633869b1615763292a8,0xd0000113040000930b1a180049860951d13c038e0472ca68562e8801c50318000444131c485d5258d03000a4c5d10038606300008f0a8e242eeb6c686001244c6bb200704098dc001c1020d10897925b63430009498d76400ef0598dc001de080827df76ce80000890c12a3a278076823b0b346991800047131d859a6b634a8e81e01d2081866ac12db00bb0a369499d6346001161657c000e50543286be09635df200890be09770802243074400e3055987a346f8259277c80238867661e9a3644600114418a225324b6f8259277c8023226eccfd44e80318d13435810c36c48),
  (0x628839475330434c844a2d348d426a7f8,0x6b6e6040026881de47680f3a5b6000013931b80038501078cbb13bcf5f3ad802631d35aa4d6d983eb545b46a5e5b66db633b89559deaf4474c1a61aa23235980f38fb218bf726b6607521d333270b116db64c8e81e01d70216e1b8820cf15318e9d0003aa04b19d8921a0a76b2c8c8d007d3b596464d666951d03c039e0400073c083cb30087e96c605cab9e4e45ef3ae2b820072c0b1aec801cb02586800008a834b04a8e89e01c90231cb28),
  (0x7e83697c50564d2f3231722d3c2f34248,0x1a00008cc0ac287412a3a28f011e814c680000492074574000e940400011d812cd000045e0400004ec12572ab9568552a3a0780742020003a10106933ed00400288b6cb2bb4644e2802001496db64aecea13a063700073602085e3ad6c00a74d493b6c2827000eceaa094061756b290000149a0080053104654e3bc9d6c1c066f896d80c97f43db3d4eb6007f7a892c304d04d564d9d6da85dd4),
  (0x452225e5b3f171c68e749a14466312a5fc629,0x4480011f062c69c0023e09538491602b423ba2b1a30008e82e8001c1402d829466fa1a7412a3a28f011b05d06352a3a2ef011b060951d13c0381805d04a8e8a3c0459013a7588eb234e220008c820c6a7588eb268dd092547459e022e08326fde3ba5a5b8880022a084ddcc60ef6d3a7412a3a28f011305d06352a3a2ef0113060951d13c03bb01176f5743400008882c68c002220ba000772024deae8d1d04a8e8a3c04785d06352a3a2ef011e18254744f00edc0450013df326856420008d0928c7b67bc54295258d03000a4c8400116100000a6251b6cf78a853adb908002242a8f40b95623396d800011c580d9754fc00f823a264740f00eb4058d4c8e8de01d6809e81722b5472f751323a38f01197ba8c6a64747de023344c8e89e01d58085b191c3a365ae4c76a143a0951d147808fc09d30),
  (0x1c1c46040d227919a58ceadf4ed2a224f6649,0x6b15613424f9c96c94dd06375c00292c25c9497d3675815f93090cb6c0f98c6fa9ffce64b670121a800c56ce0243500182d9c0486a002f5b38090d4005cb670121a80098d4a8e8de01c7c02c6e000e3e012739f5ca5de22352a3a078071d00b1a951d1bc038e8041e017920d714216615d00038d8071053146ede53e90d3a0951d147808f8200008a82e82547451e023102e831a951d177808c40c12a3a278071900ba0951d147808de02591d7a65868c44680001130400011d04000117816346001178174000e2e01000046d012cf70796d8a831347412a3a28f011b0400011105d04a8e8a3c045a05d06352a3a2ef0116818254744f00e2a017412a3a28f011ac04e170e6e5ac563517412a3a28f011904000119058d018005675f00038980754dc05b7bd828528e3ac6a54746f00e2201637000711009eb670121380087a7c1f7517b866391db6006e02dbdec1941771d158880022502d4313d3e0fba8b7ec2148ee2200088c0827ce1ce3ba46280edb18840b017c59997bf3db1e20b1),
  (0x7ed9b14b52253c5143303143312b4f4a8,0x6b2b8a9200012d0520801d1c023e5329a00002642000026a0be2a00026429200012b0520801d140248c19a9982d80001290610003a1806100010381d55cada8f84ec0000938252547f019d884000406054951fbe6746c9c61e9a19b56e511e9925e980000288b51a3fac99c6db6cbd94affd753a18b1e3bb565b62ca57fe9e9d12400025889c0d69a007488ef812c0a488ef813ad98d76400e560110aa35b40200729009daab4),
  (0x7b322f817d4f4a3453572c38269934278,0x6f55000025e080007670083c5b51709d860495155a6760092a1a2ccedb4200076100c2000202808d56d44d275b74000ebe0131aec801d7c023183f58a400009cb09b58c2b2743a12c40087c0929d4d6a1946c8c1baa22d0000028424b944a93b6c0003aa80404abba9d674312254d84b3061e4abbcc867448920312e61003a68075800012440003a68041e2e51404ed8c09576ca0cebc5002d28),
  (0x1e8e9595b0655c560e26360bf1a4ad260ba378e3a,0x6d60a000381c0163700070380219d41b0800085202e86000429014a8e81e01c0a00b1a951d1bc038140106750d83dd14a8e8f1e024a0ba0a0004941845cf4a8e8f1e024a0a8ac6a54746f00e030058dc001c060089415a19d46c1ee8b1a951d1fbc048c17418d5c002460c22e7b1a951d1fbc048c163430009182951d03c03804010001c02008634300094602c2cea6c1ee8a547478f012105d050002420c22e7a547478f01210400009082ab1a951d1bc03bf8058dc001dfc0200000942022115ea0f7458d4a8e8fde025c2e831ab8004b861173d8d4a8e8fde025c2c6860012e100000a4a54740f00efa010001df40218d0c0024f808a747193af8940005117460f4a8e83c780a22ac1ee92547478f012a17494000950b1a991d1bc03bd8058d96400ef6011d1f554e4a537c58deb000a4ca6e8c1ec6a54747fbc0526536370c0029329c22e7b1a951d1fef014983dd36352a3a3f780930ba6c6ae0012614cce81e01de40330801de40252beaa9c9d20f7492a3a3c780910ba4a00048863251d08f0106c049669348b2daac1ee9b1a951d1fbc04b174d8d5c0025883a5d8549b0d38dd363570009222631f7df12f983dd36352a3a3f78094ba6c6ae001290f189fdaabbce870ac6a54746f00ede0163700076f0088828c6862c82000914098d4c8e8de01db402c6cb20076d0090b9aa50000098832080024302635323a378076b00b1b2c801dac025bd54f85f1140005487495d0003b4805d0c00081a02c6bb200769008d4d5d),
  (0x72345fa4b3f91c7e491c0dc804dcf26878b09,0x6c22a4b1af77ec0121054f2100242081ca4bce8c7808582a2dc816a326c229635db9004b840000970aa073d2a3a31e021208d4ee4af14a115258d7bbf600950a9e42004a84000002927292f3a31e020e089cd337efa73adb0f52d91d6080d9cb6c394d4fc8400a23b47659b24742e08ed81c63c9dadcc5c31d6750c6ccfcc5845b60ec6394e0f6e8431d606a67577b6c8d3007fa7a56749ac198ab4e2791be5b6c18ae8475b46b6f1182dbc0494a002f5b7809294005cb6f01252800b16de024a500152dbc0494a00295b78092940056d6024a50013aca3de9859f28820e48e00e97b923803a43921803a4c42eabdd20d0b014c3abc4480d4a8e81e01c1200b1a951d1bc038240138cb5c03aa40),
  (0x343e8cd08444455a4a424f423f191fb38,0xd630991c97848d6331448257659935b65452b9e951d18f010b8179e131d03d4b6ca78420052429e108014617292f3a31e021502a73a088c09ae75b607292f3a31e021302a5adfb8ad0bcb6cd0a1cc2b92364476d07d46523df30063b6db365aae0babcf3a6f28eb6cc352d6fdc5656e5b661439857245508eb0000862cc3c3f24aa4d18c4786b27680dcb1b28d86b27680dce83428343054686c229635db90048c13140e7a547463c04341791145848),
  (0x421a318b612c46215c753f5d30243c3a8,0x52780004820412e15a04b656cc0ab7231427556c000026420e7a547463c04150178b05614f08400a480000149939b375b00a60296b6600002720575d409d14a0caa6b6d44c40004d84bc05e4c96c000014444c40004c875caaa9ef676c33617f42a2db4eb60e872a63e038701e003eb6c0497228f275b01a00d35b618f5e130f4cb6c36a4bc261e99),
  (0xf8955348c84a487c3e3b37665cc74d4d8,0x1a000012040400004d8400020d8094f108013610000137052e420087602991519180002b3aa7821002b8800009a83a85146dd2420004ba048bab7a4132100025b024abdff93b6c00002724a9cf3a063c04e4e525e7463c04330151aacd413a000012b8129537a3a6b6000026c3a81bd1d6deba00200511a040009909f67b2a84edb06de20b9fcb33adb6c0f08824e4b6d83493da706ce80000496054f1080139064539a15256554c42004dc1e554d4900000a620000142153c2100292a9884009a82000014a1a4f40a9884009982cb2e95b660000262082455a2d),
  (0x6d448591362c3e3c22605740304f64bd8,0xd008ae525e7463c040d80628d94692800012e106e05a69b260d739004141000013c41c9e17884bd0000012617292f3a31e020540263375eeb3b301642f886d4eb00dfc87926b66612aec9ffd65b336289764ffeb3ac167474699306b9c8021881cdf8f49268c890004110957e596fb2db630eedb315baa9d460a0aa8da0d104000842023a2a8da1a14148200041f012539367191a0000120c069400020e80a454b908021e80a941cff652a4),
  (0x30ba69127b49c99a73188cc5ccf119b4e63d9,0x1a000086408634c0020e402b0d8452c6bb72009382e2c229635db9004bc11e2b9e951d18f010720179c6c22a4b1af77ec0125054f210024a0c22a4b1af77ec012d0429e42004b417292f3a31e020dc02a746a6c229635db90048c100002460ab08a58d76e4012b04000012b05cf4a8e8c78083500987b1a84549635eefd802420a9e4200484184549635eefd802520800000a4a9e42004a417292f3a31e020cc02a89ca04e855306b9c8020f026511504e0e2508a58d71b90050862400106814229635c6e401491071a0b89d9d108a58d71b900531020aeb9a0165a06daecf8329c02563f0813b3a01bae5dc99422a4b1af77ec0129448002030308a58d76e401290971a0b8d59d02518251ae115258d7bbf600962052d0574d708a92c6bddfb004910c504e1d25b1b30e714a5ce19),
  (0xbcb5e3376b1ab47ece2363489a3b7,0x1b6d0a180005116956b13f24ec2c40b830675b6d812a0a2b44b7ac08fc343ecedb60a0bb2895d9d6cc17dd0f4d6d9a844746496cc6a7d8415ecedb006a6902ed669d6c0b1db31a65bd60ce95dad8ff553b0b19be19f19ce807251ad8e80ba69b039c1383496d8c0ab25147e59),
  (0xe5d6221ad9ff606d818c4809646d7,0xd6c373d2a3a0c780962dcaf1498935b31b9e951d063c04916aec6c1465b6db025d710f375d3a00a0f68d84580004e86942ac3f8934da13600013616a3cb6e018196d09b000099080000288ea5fce788e53b121000254263cbd08f8ba73a6c9a22fffe696c48400091098f2f479f1e3ce9816afade9935b6199cda956a194b6c33a06d4ab50ca75b1e29cb1adf28000025a095429a422600014c75000013a1187bba),
  (0x2b2249e39250cc629fbd3cf2c4f391049a3b9,0x1a29e1080144456c05158961aa810801497527c04db400bacaaa6b26743000013440b7f83b996c0509a02d3e6a75b2a442004b14cd5b4d6c0d91192c25b3092aeae219d8470000908222922b42a5c840100d005e93a2d1a845cf4a8e8f1e025c2e7a547418f012e11cf4a8e831e024b02e7a547418f012705ca4bce8c780805802e6f41d93b26a11c000254200004a8550000092820000492052e4200804802b5532ee5d2845cf4a8e8f1e024c2e7a547418f0126100000a48e7a547418f01238173d2a3a0c7809182e525e7463c0401c01560e948f47e75b156c22b2590f241796c844c000292d841d394418c95a23a00a88083e9d3a22d8c12a081949eb74818eb12e8a4c1e6c48),
  (0x3624249b244e4d312b302e719ac657888,0x3660aed5f8a3a9d05b50ec912540f099d29e420049204e525e7463c040d40152b6a061264a82b2b3a52aa4420048a04b54a6b53000047501663086b1bd9dac616138ec3fda70674013a23d124b0051447a249d14f10801330400011ac04c5344a68aa4964dd72008d202a98840098824aab0c7b54952720008ce02a78420052553108013e100000a636e4b4c4e82a621002742ad82e9312c29e210026c21a26f10a0136132abbe099),
  (0x983333747a4a395236325f8be6c9a1318,0x8446000159d39e951d031e026e095325416899d80ddaa5ec7d3b00bb53739ba740000226c02000013104e38f03ecb0c9259475c80226402cb2a893bfde9d360000897008b743d35b0d53300ecf25ad80000051117d624cace6c04d01672fd3a6c0b730c7596c2a442004b604a67fed8569d515220008430082155221002590242b229a00002660c22c0002660a4400108201000009f82a9108012b812c5cad42230000ace92800009540a95cf4a8e8c780820802f16d43a269e08400ae26d394979d18f0103f0062a4a8573b3a06ed52eeba9),
  (0xae2f37324db9509f332b238777a634618,0x1a29e08400ae32200087900eaa9108012bc0528014c4e808f61bc319db32604cefe453b6026a7e8964e811200045c8044d865344a0000274200008b700a9e21002742000026d02514c35a8900022d4024ac5a613a36120008b300919258d8732009a40943dcd7967305542b9c7b4eb0086beb929b9fa1713ada8a91000431804a910801264044e7753400002660853c840092e02d5c5ddd6c00004c4148800217c02d548840092a025aee6d93b01b229b12cb3ad92200085b008945880db12),
  (0x53b1ab0fa6ee395c8a672598cad189e140219,0x6a9e42004878040002032008f028c6980042640158db1611600013381385a85000046f804a82a5c84010990054b3400004e4184580004ca0400004ca0400004e60400011ba0129e210027302000026980a5c84010970055cab553584d80004c6067000026e0c92c9bae4011b6019880009c40b2d2ab519bdd154e00004d41a4e40011b20153c108015466200026f02cbae68464ce980000acc28c00027e0d200004cc19259475c80235c033a29f88400acd040004da0674c00005719d3000015219fac61d93a213600013d06700002620a6200026b02aebab14144edb53c42004d2040000480804d41b9a12133080013a12610002670309b00009c8254de310026703ab12944e853c108015449259375c80233c02aeac4a413e7a3a63e03a240107a3a61e03a2401a0800098c0e9603748cc1cd453a78f81085007485180004cc10abf43d1add67375e3d43d6d34080013910a300009f0b555c9f45d3b08b00009d0d28000118a0125c840107f00553a9a008647a),
  (0x574e7a634ba43d46e39d3f7e5a543c708,0x69505379a812cc5a6f4171d0e2373a50b0a7caae476a7821002b3a288dce821c0aa09e91db6c09318cce4578610fcc163a056c3b9210effb738b6d9839e951d18f010b1005e1ec1f29e2500a9ea47424a8019ed8e889ad8a03011993e22316deb00002488925ca10049173d2a3a31e0215600bc59a9d422ffd0451db607292f3a31e0215200a8b7399542c9607538e980f46cca3f0888d3729303a31e02189bf8437a953115134d86d251a61c3eda3d64e2c32a745199dc2735dd091d0e80a13a02b9e0d63028000406c010000084d802f0),
  (0xe461e00372110d65327641262e09aa08bc7f9,0xa4000052654c0000a4c22c6e60012a18452c6bb7200958308a98d7f68012a18458dcc002560b94c6a62747bc043a052c6c5c8021d024e5324dd8458dcc0024c308a58d76e401290611531afed0024c308b1b98004a417298d4c4e8f78086c0a58d8b9004360490e5c425eb8458dcc0024e08000127054f04200551634c002190200010c812a23f5744b3b619b6e15f12a76dbd6c6db855c969db6db0c0b982f1173a97084012e1e5729303a31e0211029821004220521d469ca4bce831e02542dcf6352a3a3de020f02e7a547463c041e04dcf4a8e8c78086680323bfde9ad6114b1aedc8024c28458dcc0024c2e531a989d1ef010681128f0cbd25a00001446114b1aedc8024428458dcc002442e531a989d1ef010581123e6ac133ca4bce831e0258b73d8d4a8e8f7808240b9e951d18f010481373d2a3a31e0218e00ccd9cf2c9d4229635db9004918458dcc00248b94c6a62747bc040e047501bb0b2e525e7418f01296e7b1a951d1ef01028173d2a3a31e0205026e7a547463c0430c01998f408dace94f21002560a58d73900406056298151a6114d5221002520966d4da69800004f84d52210024e0b2c88e3e12),
  (0xa0661883b884394eb53e58f8a38263130d219,0xd94613637cc00298c24a00014c6538458df3000a63a98a9635ce401074052e420083a023664087b294613635e600159848a00015994e11635e600159d94614637cc00288c28a00014452ca39c8020d80d0200028209faa753e39e9db0000052594828800524e52607463c04190115e8004744b9d04a064f870f4a5a54000028c2e531a979d1ef010540400000a62e525e7463c043cc01889ca7424b873800005085ca6352f3a3de02098080000288b90c6a6677fbc0413011103fc40d1d08ec0000298b94c6a5e747bc041101021f8b6a8a2711d6d92c839c8020780b94981d18f0103c046f223f0cc396d9899210040d011320758798fc1e18eca309b1be60014461250000a2329c22c6f980051155cf6352a3a3de020580b9e951d18f0102c04327b517dd2946135258d7bbfd8029309292f72e3005265384549635eeff600a4a92f706300525ca6352f3a3de020480b94979d18f01024042729ccf6efce802f21e63f0f96db00b542c4a5c10b88e98a97084012081085729303a31e020180a60840100c0454c6c22c6e60012106114b1aedc8025e0c22a635fda0048418458dcc0025e0b94c6a62747bc0401014b1b17200802024ad4a9aa800012e14b842009682a7908012e1000025a0b94981d18f010f814c108021f0248aa7a),
  (0x1b47c45554519827de5e5f993580f23ec4b24c95a,0xd0d2c939c8021e80864bf2305996dcf6412a3a3de021d8089a91f9e18ceb94979d18f010e4052e420087202e7a547463c043901e41431a600100a8016acc6e835ca6352f3a3de021b80a58d739004370173d8d4a8e8f78086e02c69800437010000100980163bded6e6435ca4bce8c78086a029721004350198573d2a3a31e021a808000435010c6980040220057348448fdc8d7298d4bce8f780866029635ce4010cc0400009440b9ec6a54747bc043301634c002198080000803c00a8acdf5f9ee11365184d8df3000a23092800051194e11637cc00288aa9702100514173d8d4a8e8f78086202e7a547463c04310128ae7a547463c0401e005e59f0f58e0999314a309a98d7fda005261253d610029329c22a635ff68014953c2100292a4bdc18c014305ca6352f3a3de021780b94979d18f010bc04a78420050c17292f3a31e0200d002a388e01447af4b2a3a292f70630050417298d4bce8f78085a02e525e7463c042d016aa78420050417292f3a31e0200b003272bfb6c806b1169497b8318029c2e531a979d1ef010ac05ca4bce8c7808560200000a22a7842005385ca4bce8c7808024009be715fb8ae0a31a4a5c084014a173d8d4a8e8f78085202e7a547463c04290100000a50b90981d58f010a404d572dc999406951d6a525ee0c600a30b94c6a5e747bc04270129e108014614cf87ac62c4918b510000288b94ca25e747bc04250169551e74063c0508765aab8c60eb74eaa8e1e6a17c6f43b3c1871d0e5324979d1ef010840447f547e76c545145b9ec8254747bc041f0162791db8f08d2ffc71),
  (0x3149031074210b6254e14026b5356b3c4d928c7ba,0xd2a9651ce40103a0185140002842a39080205026687799f8ceb1a03000aca5947390040d804b7016e20f4ef5a5947390040c8061450000a22a3908020102d565e9d9f4ed92e420081700b02230a1a66dd9ce86e7b24951d1ef0102a01064a41878d96d2c8b9c80204c0309b9e989d1e3c04a47cc59f5646c73a2280002120b1a600102201000081100832a8d422a4bdde3004b852c6b9c80203c029721004078040001070566ada6aa845497bbc60095092b9ec8254747bc0406804e82547463c0414131402b889708ca69531ae79d1fef014c6309c9cf6352a3a3fde0298ca708a92c6bddfec014c58d03000a62e525e7463c04058052e420080b00b9e951d18f0101601000080b008634c002027002d119fabed9d6db7292f3a31e0202402972100404805cf4a8e8c780809008000404805b31a600101280168b74467196db7298d4bce8f78080700a58d73900403805cf6352a3a3de0201c02c69800403805b0000404600586872858e29d6845497bbc600922e7b20951d1ef0100a013a0951d18f010a12b6e3bc5960dcf6352a3a3de0200c02c698004018040000807c009b25352e3a749635ce401002014b90802004020000810aa4b7468dcf6412a3a3de021f80862bcb2024),
  (0xc6e3b113376d1e4175a133e7ee07a4450b029,0x689721004317298d4bce8f78083d00b94979d18f0107a0139e951d18f0101404000218b94979d18f0102d8019bcf3784d14b44b9080208b94c6a5e747bc041d805ca4bce8c78083b009cf4a8e8c780806020001045ca4bce8c7808164009daca49aef39e7a547463c040101525eec60084b9ec6a54747bc041c805cf4a8e8c7808390094f840084c52872b1c0212286802ac9ba11d73d2a3a31e021f02e7b1a951d1ef0106e0173d2a3a31e020dc0273d2a3a31e02055002e3c941ae531a979d1ef0106a017292f3a31e020d40273d2a3a31e021d036133d0d73d2a3a31e021b0230ae7b1a951d1ef010660173d2a3a31e020cc0273d2a3a31e0205100262d97891aca22a58d739004188052e4200831008000090408000432052e4200813c00c1b725e0cc9a00002642000027c30950000990a58d739004178052e420082f0080000978200010b814b9080204d002f3d3412452a4a69539e747c7809d0ed2134a9cf3a3e3c04e8400021502c6980041680400020b402160b94b3c4e71a03000aceb2260010560141de988f80e2580173822d8b0af08f298d4bce8f78082900a58d73900414805cf6352a3a3de020a402c6980041480418a7045b1e58111dd52c6b9c80209c02972100413804000049c1000083c09be7555f3a4d4e124a9cf3a3e3c04d100008340b1a600104a010000825008618228bd7f2db9ec8254747bc0411806709254e79d1f1e02728c92a7c3c3004e54506ab41c03008e8c698004108040002084020dbfac19a9361250000a30b2a58d7390040f8052e420081f008972100407a005529a7aa0f72),
  (0x1e07a210451d08c1247212c671fd364053a82a6da,0x6b60111cc6b86da1a8eee2e7f742426b6c032526c0a450377db8d3b5fa585b6cc1d2b86e7db18736bb31f6ba5a9343a64802e2e00a87000d3a300931c004e8c027150013d800d0e8c027130010027130010043830008c00d03af009c44004b300681d7804e1e002c5e021bf8006601a0da0140092fc00460340000e358013a30092f400460698a882b1a600109201920519c02a860d4b90802020a58d739004238052e420084700a92f763004041000081e0297210040ca005720543400021c20001034058d3000845008000422804a7c200438400020630022c28d1a97210042852c6b9c80210c02972100421804a4bdd8c010a100008160297210040c2005d6484126c6740001446139452ef4200a22ab9e951d18f0102405497bb18020c2e7b1a951d1ef010820173d2a3a31e021040253e10020c2e7a547463c040be00602db986a6519a9f508014984e51525eefc600a4a9e108014994e11525eefc600a4a5c84010217298d4bce8f78083f00b94979d18f0107e0173d2a3a31e02038080004085ca4bce8c780817400ace67fa2d8a9),
  (0x4c85d88c363c432e362e1b2dc174c3288,0xd0191180045414e2c34d0f80c000511540000898252b443677097c18d1b000a4b1a060014931a3000888231a0600146161828803cce82ac68c0023c231a0600142181c363bad9524052fefce4d3ad980f0980847a5b300d36bb8eb19be740186c75f32d078a1fa935aa4534aa347ff9d009aa1a4a079565e8d6c4e64298b8f70258b5f089cc85317dee04b1049dcb9f926b0000248be0c00049100c32d5c996db13990a62e3dc094b5f089cc85317dee04a413508e90e59d0106d1648),
  (0x3d4447575f775c5c805f65161b17444b8,0xd00536266e987906809118dbbbbf8988680a92de374ae03a88d6c04560f6acad97ad9b89ac1a8e371b1cc1f10a41ac8b1a000005110b15cb9de1ebe5342d8ec04e3040fabfb93eb1fd58eb0a86acfb6a2de97a3d0b16d8000014904cad1bf3d9391fb345868eb60248cd84882e6234b29a2db6c0b9897dc1718914e47678e80301a005f03400f068634600119064518680c88c0022e09649a8),
  (0x248231362131361d211c2d552a5c57388,0x249a8444669193e1f0001498c9f078000a482b2d7dd00224327ac9606c073b69d513a04a53f4d00264329ec96c00564a6733b3a047350d0051cd46808e6a6aa02522316a9329e000052404b3fc493a0243963896634e2001da08638fd5ca6ce60e2001d608edb84e5fa9d0000748236540),
  (0x7b13191520447c49665e874943294a688,0x631b16a9ec322833a1a3ef2a3dcfd21d7801a05600d058069e0a1c06aa1400038d0130e0680003e6058d6000f9810000e2c0470680857a0007c40884c343e180008f8304000f7810fb8d25000008e82f4000f681133400004f10f860002360c10003d6044ba569c400381010c74cd77880077c08ec58924e8e504487534000009d092848a63ad1193e1e00026c2a84e5a01609),
  (0x7e896c1f516f508131f3683331c97,0x1b6c05cae0e57b1a740576da0d057b00acc868450e90d76fb3523400004b85cf300025c2221aedf66a4d00d627388a85c23968000001444c67a9d9079823b1b0466afad5920a0263a00533796bc59445a00956afaba8b7dec6373b778b5e6a6a28e84c9a2c4fcf91ac62e3268b13f3e4d1500a6b3425e667622d8c000014946b144034019863a00cbd0ba91c426862),
  (0x656948422b29403a1b2db96fbd2837378,0x1ad9cf0c000a22a8f84e1d3952db6ea060005241d6ecd90bd3bceb6600ab5c22fa4bf96cc0d0e62bbb70623a61c5eab92340717aae49adb600a709db8a65b30355424a6c54e801a50d2503aa81746c22b621463e3b812c61173d6c428c7f770258824ea05d3580001245cf300024881432cc496e115b10a31f1dc094c22e7ad88518feee04a4135612b12741406bc1235b0c22406bc126b6c036c6e6d32),
  (0x3b41283362b8793c52574a2d3d473b7f8,0xd075cb913c727f3b616edac7972c311d034294d50d714060efa891a254900009283ca3ac1df5126800004f173c60004f14900009182000027425c67ed25973c1800159d0000089408bb576819a760018cc306254e749200012a115f0cdc864d06000011f0473817683a5980702e503811af588e856e2d2499346c22f3495d4da5b6d812d984fa5645e754a0e92c3ce464680000930b9e60004984275c444d7ee4),
  (0x293e22324938f650322e1b2a3b393a338,0x5644692e54e800004460429351aca0326a686cd45af8735b00000288b6db32309d8c0e52493c099a4a2001190672880046418ca20011906410008c821928800464143474e78cb46c646200117052a6ad346074865cb12d82494cf8267400f14680166aa049a03516d5c0b96ca88b6dfb7bb43d3b012d7ee42d734e81703b4aabd2),
  (0x314d63c7212a242a92d98e2d323a212c8,0xdb7a00a6939eec000004a60415e2df2746d2800025e0aa90a259d7f56d3800025a0ca7800014994f00002870294f0000298cb5497dd02b412d6075b614113a008c3cb581d2d7ec44e8ab9e1800144464a2b838c005341a522869508980005261173cf000292324b8b0c0052c1844c00028c241d295dd151925c586002920c22600014211cd1b7ea9202b2f4b13adb00a3935c96db01722596f933a023fb5ad0395822189),
  (0x8e7069737314171c174b6852a74b746e8,0xd60317100c616aa7ebbb15e7b9a2640e010b6d9a2282a360a9295af64b94c187602da8361860b91c144f581943adb0103b0722f229d56a42174a30b6d80a11b0722f229d56a42174a30e8f00680300d005980d00981a190016c402440ab7834220ac800b5e01000080f00bc35a140000227809f0b058d000024b0308e000125810000089a02000012e8159b08980005185941c53a111800056755428600014211df1575cf060005650a180005313d340d),
  (0x38dba555c86e64777cdc760a9acc7,0x1a046251a4a04662309126800009e319600009e204bf41c2195b00300159d1b274cafaa4dd8f2d0a639d026e5da6b316c01800a22a8c251ac966db17401800a486e717ad36ceb36c037e55edb2db60604032413ccefd5134d3a4b4a03418b880628212b4a0680290b43090680e1686121a01cb427f5548d6d81169bb94091f444),
  (0x80e9ed140a57b960853ad5d7cda17,0x511d0077977e81b4ec0d85b6e40bed3accdb6186c0ebb2db6d9b611a1c804c1f7ce8480df468c176037d346c2c4183496c1a0a49509f96764bb56bc16a7411f3ad1a0235f3ad3580b1051025a1492a11f8cec4420191023ee3312411039d098941a0146250),
  (0x292e4d5324366ca7e6356869b8959d5f8,0x84ffd79ed9d00060a0d24b020193808e5ffaf3bb3a00000e3c040aa0a0cc48c13b6a86743c54850a3ba8d0000025a080001238172cdfaf4d5421173fc000958308b9fe00048a04cb2909528254994f0000292108b9fe0004a41845cff0002430200000a10c8fcbbdace80d662366b6cb36db5b00300159d1b6e15766a76d80c08062a0282c0b982f14734845cff8001399c22e7fc0009cc22e7bc0009c80895935a108b9fe0004b861173fc000948293c2c3024d250845cff000254308b9fe00049c13c35298d968000053154026edb73b9ba9),
  (0x525e80565c5914255d4c6a648e91d62c8,0xd011cdb2a74892ff3671340542ddc9eed3e202a37122a4ad803001491432e4f769f10151b891d0075744a06c973997558b460d9a5238446db1de2ab4708af23c409b4fe194b25e3a1601b3828b980d0001d280ad8c003a50126068e4001d1808b051f3068f4001d0809cfc000812023ae1aa28e4001cf80800020380931a000048c11e80039d0139f80010140494ea680b63000e6c055317100cc40496958a1ee6b99015b00600292604032f015b00600298ad80300146159d270409d0028283692),
  (0x8e4b3b381e1d2a6d715952223b38222a8,0x6db5b006002889aa8c01c00a220a20f70eb37401800a4b43fd8c6675b1b315c1e44096c6cda8e0f2204e8090ea1a0243a8d03285b87534000002642b601800990870c0f56c00c0056740022ae800456247c9d6c00001344099879fc32cec000013900d58dec9a53a01c779a6b1b362b7fda412c6cdb523fed209d0055c1434091dc2a48),
  (0x5e6c6c6e12523e2e635b98736d1d55598,0x1ad80c06abe25d48aa7e85e26b60483799d10323c8e116748216b600654f51105544eb8d0ebc30ec30517dff8ea9715a1ad29f3943a1c068390d31f701904022781a0f6e0031f804f06d8a07853a61a00008c8207c3000116813ae340001170494000008ac0a66800022a0c64f8780009e207c3000114814ba5464f8780009a20000268b42dd335d8c9f0f00013900001390ec58904e8047753416c01800a109287119b5aba00c00531152f562a089),
  (0x2121286b2a3d2e3228302f69749844518,0x1a01c2028d012880a6aa0044ead5200002932a6000052404dcf8ddd00e1c4f24b585428e3f559f33096de48bc74e02363ea8a9b3a0146db341a0067ce38321a0367ce383234d7060009b0b280dbd106bebc9aa81b30c00132142c86495cae084549844c00029206cc30004f152a4324ae570423a057d98a461bcfcc5b6046660d7e28f851d51),
  (0x598e711e2529212a2c2d232a683d6d1d8,0xd0000115054a00008f820668b606002260800004d856c0c00474102d95ab606002220800022208ac0d003d14e7772741a73b812286585aaa9d01069aa6b013913df5ac03b69b39380726a10299d0052cca1a0083e452468092d93001090635d73ef2bd26b001bab22d427cb6024b64c0041419ca4e7c502cf3a004050),
  (0x962e38234e6262321d273030291b38858,0x94d6cc1800a4ca708ad9e300149014af893e274095f2fdd32c0232ebef322a9d00715951a2d830010240406a67a6804d6c980080e032cf499725a0135b260020280e953b7e6cec0dff13cd953a002028d0071a3b69a013af893125a00249c68eb32f141710e9d09d941a48a1850c0eca1a2d818008b825b0300110810b317f1848),
  (0x65167f47f4813126c30a16d588264af1b0359,0x14c75e64298bee036680553020189600b4ba18f02882dcbdac8d1105d58507f400a6463ac71545dc05ff802c54d77017fe00b1525dc05ff802c54577017fe008c853d7b80c470058a72ee02ffc01629abb80bff0058a5d405ff802203a7b817d8f838791d0062e20188a0089b5dfab83b8959a45b190aa2f7018860093eb800333a8c51f2d23a04744c1b5346f7fb89a01e64298bee0360804136bbf570afa297c8bcc85317dc06bf00b1545dc05fa8024c2e000ccea69d7afc8e80606b5cc00104814857c142e60d6b98002070200010381000083a02b60c0041d01130d16c180083602d70c001210445b1430634000083202d72d83c004b856c060025c2b60300129042cd229a2d8300105c05ae1800254200004a855000024e08106c7505405ae5b07800930ad80c0049840000292b60300125040a4cf293aa80847c49f12),
  (0x6408c482a352e8c440200fc7c261c0e5f11a9,0x1484100e52019c208072900ca1040394806308201ca40215f95a00e20d434005603a3403b629b24d464c00014455128355f84722ca3260000a480000524000014c5ae06000a62144bf08e459d156b8180028882dadbab374b1b0695ae2efbf9a75b006ddada963b4b36d072fe3c882bcec0dc7f7ac916c23a000723d068005b30d2b4c86800b3271bf1523435c180027c3ca6429ebdc0627802f800b0380178201b4402c9c25ee429b93435c18002742000027424a6429ebdc0626802f800b0280178201b3c03288d7cec69c22),
  (0xb540551f474866be5d9d5e353e3a63438,0x5256c01800a4be002c86005e08068680348dde6c6f45e7404b57882ca7a88b6199b487d60aaa3852863ba2800c3404600011b04d64d46804600011906f161a68559400008b8228ad90d9dc254900000a10b5c0c001421000022a08000014306921b3b84e8d5ae06000a62261b1dfacb6683228f86e031e401a02000511375942a977d3b18a02000525af40845601ce8d4261b1df8cb6d01a2ca154bba9db07766c434dae75b60f800b138017c260451a96d80345aee3aea6b9),
  (0x535a326c35344e4e587e55915d3329868,0x6aa0139500009f0e8aa3aa4802640002742dd6d3c127454068959392db129d1d8c001491beff901f069d36c2c8a8bd996d854c261ba94d2320e0046c100d15335a35c180027c3ca0b30a68a81b30c0013a1374487d525ae06000a481b30c0013616b938793a01b30c00132168502892d3156df00164d002f040345c016c956655ace3678201a2a00cc1145a28a73677f846d134e801d6d59d34055f001645002f040343c015c8899792),
  (0x657b7b8c152e4a4e6a666e92474b86cc8,0x34274f28ec2c4e07d83f20d211ac18c53c9d968dfc449087cd8ed5a13583111765c417fa553142eea925de16db6ccaa8a4d870f49db791227295f24f10ea60034f20143cc00d000b3b801bf0149803400065e8027e028ab00d0001976008001a7a00f90296034002ce2004000d3b005f82ac0d5b060021180c60a0000eea01383416c0c00462062140001fd8080119dc00230d02e218008bc0821b1aa281710c0045a041b3455ae06000a220451395000099833d78a94f000029329b5d8c00149129e000053844c80004c4193d4d4d),
  (0x2b3caf71343235364c3b36492f6c474a8,0x35c8ac0e6146b6c9472bc7019a69b6d7a18638b1c09e21af430c7163813a16a7e6ea12dbd00001344000009b088a42ddeced815c05e13f4eb60838784049a6d8176718732db04c424491a675b00002442070f030935b6069b742db996da057094322d3b6315685f46da1aa11d325062d5ad1acd7a1863963812c583b7339c49ad9b6cda1dd88178cb6cdb36d92eca6b6329),
  (0x60375f3688c03c6a374645313e3c441c8,0x6a12a00013c4610ae1965fb26b00f9a9eabd52e12a000139184bb4bffcd2f3aca04e1961cb26800004c855425400027c20d7b587d72e94f100000a4b5e8618e1638149425400027420f18dab03e7ce8c0f4035deacf96db9c00009c839d9750e0454623a6c7091353be935b6c11eee773055f2db6628dbb9dcc157ce80370ca6a9934d81d36b0f99e52f582631b55fd939c01cecba693302911d6c0ef0),
  (0x14cbb168870ee340903114c5d3e9131186f14855a,0xd9806eb6e2b569e1fa2a3a0296180106100008308c7c046eb00080237580044205a3401520c0081082d96aaf24d0054830021889cb011b9c00371b2a0e65b0d73bb5896dea6a907014f80aa707014f809518380a7c054f8380a7c054e8380a7c054d8380a7c054c8380a7c054b8380a7c04a441c053e02a8280a7c05468380a7c06c06958ac5d9c5eabca3c7401457a8342214042e5a1a000008bc0809265b33237572a8a28506b711bb50d49a0000268800004e8400004cc16bd0c31c58e04e840000263020f3e42448a394e612a000136184a80004c41849af430c7b63813614254000261020b29d04d1add011d3e5607c6eeccd2b934e12a00013a160950d5e41af0117ad988c8c8e117f2cbc63b6cc3a61aaeef8b3abd51),
  (0x22970b8654598026714ca4d6f6d5ba287a359,0xd07f6d2a857cdbea26b6d867adacafed89ebf1716db0dd116d657f6c4f5f8b8eb6c0003f11f9d381a7576f51358ce13618ec701e89524dea29252d117716db0dc947e232370c56827c8e83c0d028c77015d80a90057602f15670681663b80ae4056802b90129618010d054a0943404528c77015b80a90056e0200008582609468000012e12cc77015a80ad0056a0252c30021209d0574d9461352fc300288c24a0001446538454bf0c00a22a82961801070400020e08c7c046f700080237b80043d21e494a30a297e1801498514000292aa0600414105ed5229259d00a8060040c10a86023798005d5b830ecb606bb5912c2bcd3a35df75fe50b9),
  (0xcca218a5b63a913b0b4b04864692b93c5c559,0x94dafca000a4b5e14001496c1ee430c77c702460b5e140014c5cd83c7800298800005185f0001ed0235e140014e14a851cdb2ceb60f721863be3812105b6c39ac366a8197c1ae430c77c7025c2db6bf0003d20400000a308ae431577a75b600001e70279c3642dd96dd0500024c2108000f2817b9b0430c71f1c0a62ea858223e9d6df06b90c31df1c09108d7e00078c08186c85432db60f721863be3812c47c0007840834bfbf70d4ea213735863be38124510939ac31df1c0922821b8401fe0a1a8401fe08186c84332db07b90c31df1c0948f8000fd0448c28da21674098d528c5084aa5375000009b0800004c410918435b00000a22d87ae76d48027600001496c392a44bcceb63311e9c25d200004e418c90f8866d9),
  (0x33703b3037635c3e373636a9359efee78,0x3494023d20e09531d5519d000050c106d8fa21facd11016db3eb4e69c16dafe4cc69d1281710666b65eab410000a6206dbfd1d727a72820001444cb9c4392355e76d8ee6ffdb68eb9d360f18f93b6a5b0ac2afb8a65ce8025f906f83a5d00a000565b07b90c31c3e38159d036e014d15e839b59a9aa788908eba0a0004a416c1ee430c77c702520c8a06c9651ae8280012705b07b90c31df1c09382000049c17c1ae430c77c7024e0827167a6ca78000144557c1ae430c77c7024a092d2b5f8001ef020457086cef92),
  (0x491fd48a3645b90ec73220c56392aaf5eb5b9,0x1af8000fb405afc000fb404618ee02b4804f0680a31dc056700a900567008c5598450d01663b80aca015a00aca012960c008882a54eee8d0129463b80ac6015200ac601000023c2365a8249a0000013c4b31dc056100ad005610094b0600468469f28fa6539468a5f83002b319a80002b33a464a5f83002b3a052c18011610000458463e023b18004011d8c00213b3a3f114d4418011210a8e023b080065090658a8f9d00a5830023880002388c7c0475f0008023af80043865660c9a0054c1801144174a5fb38fa5530600464527808eb6001d95c10ac87e7400a30fae8680a140405ff123400000486040371094cc95d3a0280014c5b07b90c31c7c70298eab141b2fc7f47a52d3a028001445b07b90c31c7c70288aaf835c8618e3e3814441362ea7a8a39466e85a000526336c1ee430c7bf1c0a4c6740001498cdf06b90c31efc702928ce800028e08476014cf44479),
  (0x2e9208c4d2da253c5b2d1a157054f0dc8c3f9,0x1b00a414a5547b95e4fdf5b1d0052536d58b504620d0056a81341d24944340033a7f9942a8b0711ad807c950d546f258b2091343507358380ce178a02fb710182c407ec5a000014441cd60e03284300486136256299a7e8e0051739ab73e22a8c72af1d0010eda480f1a11693368b66c0d545ce6ac6708803e45bc6dac7015d4025a18e02ba804ec180623ba7df0674806b3011ddc002b66023bb80054cc0477700090cc047770009d8300c9af4cab0a4035663b80ae201518ee02b880463e023ba8004e00d00056f0088e01a30c77015b4026cc06de0a000ad6011c0),
  (0x8864611c5b9cd46465cf3a445451654a8,0x2921aec000fc4f6378003f116037e13a6e7430d73f0803d1360e576cfbcb210001f21b8d098ffb51a223a071a81a72a96c006b40ac51671a83452c30021420006ac094b0c00848229595a324342961801070400020e098ed66301a9023b111806ac08913f73b23401520c0082826ec822401e93401520c0081827dccb21bc3e5aa586004110000822d40034604e6b07018702f2b31d12b0ecc45465ee958143531d0000df040aa697a0d296c006e8206e043ad90d0000db0405f775e23a46801d888c036c1176f5dbbcf934c0211dbeb7f59c622),
  (0x5722abdabe6f35575f69432349d7f3a98,0x14b60035501009e0b831aa740d6b1e8d06b830004d85954b60035101000022208b18e77649a0d72961b002642a580c009908001a78094b0600478451a81bdd196b830004f1000013c54b60034d01d0000234204ecf330153ac09a97c00696032b4245f9635e64682114de4e23a000068e02071825890d93414b60034501017f831a469600a297c00686032899ceacdca740000d0404149a28680150fe8d000037a04057cf812687c06000288aa35000dd816bb0003e84e6b07019f02e156e535b2f835c3c001496b8180029239000dc810000f6135cc1c06740b4d2cf1aa4d3a151c8006dc080007909ae60e03360606fc7f11552),
  (0x3d282e5b7b343e3a3b7dd77ebed0f57d8,0x336c3153075245d3a01b134bd1a6a0e2cd1926b609880009a2fb6e9482b2c527141cce6b378e04e424e553e99b3a6c04097380c9a3188994c34da2963352329869b453b70a0691de4490340003ea05aec000fa81018bd0789a41a2960c00884084298ed66301b0808ec44601b18086d1fcb4da44436940a8830023e09f9b856405a786288d000024c2f83000126102a20c008e82cf490c4eebeb1971340d703000511554b60035b01000023608b15e1cf2128ac1a6c8b5ca5836005254b00c00a48001ac8094b06004641142aefe39da309787fb63a000035701038d0aa020cd91895df62),
  (0x595c583424312f3b1b264d58862e65688,0x6835c0c001445502120284b61b406000a484f3eb93aa674d8000023423cdf69e66cb600aa03c70ba740132d1d3400fd0900e25a034ab226a67600ad7f84fd174e806350d02280c6a3592080025c211b9fb69a4ac9040012a10b119cc25a54000049847358380c02017892a3b70ce0ddad13bad3b36042000de4052aed68453e9d61839ac1c067602e18f1cd6b2),
  (0x2f709a2d377a9d394240317367825c678,0x509b9de1639d00c83b599c06b30082fea566052a5b001ac402329676b3b80d6201126cc10031e7400a38c9491a007e710ae799341519076b3380d56011a39aa6a2cd2a4b5c0c0014919076b3380d5201280e6a9a8b34e801ba6bce56fcb600a2b74d79cadf9d00006a3008272a0d68a0d10be686800011b05ae300046c100f225848d008a2100069d00be34604c8c9a6a000004f8442000d36019b5072fda96b80c00159d02ec6dbe043cec0000044c11e69cffc6e32c11),
  (0x5c695494834e53606091e0aeb6a6ad8f8,0xd6c60421f79af8232a92f62db6cc20a28258ac927fb0513e8eb6c16f60fdf72bc0e32269b7271d030c04916c89ef6a6263208f635b16dcc400094b63b838270396e2df5f25d1d6c09205d1405c572e234d80f59f413b7b73932269b60ca0d2dac268fc1f7db16d819c1d019c198ce94436e8e863b598c06c3008ea5b11d806c300be0a70348399ae671c07ba028399cd671c07ba020006c300f8a00007ba02183420e66c19c701ed80a010010d0442000d82015e7a50d08399b0671c07b203ca8040042c11080035f8075a9da34000025420000d760118ed64701aec0242c3c3224d00000930800035c805a98ed64701ae4022abc32b59680000511320ed66701adc0234276b40cee9),
  (0xfa35352e141da9c3332f2f247291848d8,0x9200012211073296d933ee03e6060f9cb6000292296790d807cc0ac5363aa674026f1ce47865a00eca52a1aa9976ab8b2f5e7401e3401d429ad8d5073296d733ee03ce046b98380cda0142892fad800000a2283994b6b99f701e5026b5cc1c066b00aac55993b36043d976b675b004251c496c00f11a4c19d00e184d0d6c6286b98380cc20142a2b8b5b235b00001210432b5cc1c065f00a7c0330b149b08980005115400004b841c2fd15a14e5b850c0002934100025420f65b4bb7544e11),
  (0xb61f8744227ae4ee7286c08c49449a318ccf9,0x9a283994b6b99f701e980a0e66b99c701e980b9000d150075ae60e030640141ccd7338e03d8804a5b45ecadb711db7371d0186027208ae725b6679e38c7400dd17b660ee4d0017baec7a99508b6d8195dec527bdff898e88399ae671c07a7008a58c007b080007b08151b4872a43407a97c0068480276ea21ccb0d04468084001a0e00ca6283a970da8989a020e66c59c701e84022a23001e88f10300f42018c001a0e009ec9962bf5e13fca28399b1671c079f008a88c007c878818079f00c6000d050068a932c57ebc27f9475073296d733ee03fe04052c0d1073296d7b3ee03fa0452cef1b00fe8126e0d0a5b001bf403e28652ced67701bf402306a1bca83994b6b99f701f902000023a0818351a9200012a11073296d933ee03ee0452cf21b00fb81276973a6c90000930841cca5b5ecfb80fa815452cef1b00fa81388d4792),
  (0x2d14d68c4669e86ebf55101c700874aeea699,0x340d73d18601ea09d5322d0d0200401e609ba2a13491ad8296c00698802194b3b59dc06988022558bfa2486c9ad80001a5e00863b591c069780252c06004f1515d407ad8a5b052d800d2d0074329676b3b80d2d00400002688d0914d19339a580c009c800009c808c6a64ae064475b0028e1dc2126b6d883994b6cd9f701f2808a59e63601f2809315785ffb2d8296c00692803a194b3b59dc06928020bf707cbba76d80a65fd476a3a7507335cce380f7c04a5b001a42008652ced67701a42008215688b9a06a0e652dae67dc07ba02000347c010c76b2380d1f004a58c007f82a7b450c1906a0e66b99c701ed8094b600347401314329676b3b80d1d0040001fa0ac20b4377f21a83994b6b99f701ec808000d1b0040001110431dac8e0346c012963001f60a73ee9c977e2234095073296d733ee03d70141ccd7338e03d70172001a3200b5cc1c060e8028399ae671c07b500a1d135e8d1f41989a00000278814287c47bc567ca2),
  (0xa83a9e6a74db3e22da148d47acd4b0e55caa9,0x83994b6b99f701e4c0200035540100000a4a96740d80793008c76b2380d55004a5818012c466742eeae9d020e66b99c701fbc02296060049100002489d00601fbc020bf1ea9eb4a0e66d19c701fb4022a806004a47a01807ed00d2000d53004fdeb061fdabce841cca5b5ccfb80f1a0114b3a06c03c680428c828d0296c006a6802ca194b3b59dc06a68021a6369a1073296d733ee03c48040000132152ce81b00f120101e13104b5541cce6b38e03d205073296d733ee03c3804000045416b98380c4d005e5ff0bcb33a8399cd671c079c0a0e652dae67dc07850080000898233b3a43c5489d9d1e69a75b010b657ba49ac9580b8e759e32db5541cce6b38e03fc1000008b0b5cc1c0621802f376b4b0194eda8399cd671c07e82000011211c666407acf3b0063331c40739d1b41cce6b38e03e410dae60e030f40179e7207d1d4b6d07339ace380f70436b98380c3b00685ce40fa3a9),
  (0x2d30d822d499d184402e0fe6c89b1cd2b7569,0x3000012c5b624ab90c59be9d61073296e6b3ee03d88043a00c03cc10000f305250d9c025b083994b7359f701ebc021d00601e2080007882a14367009d6d88ab45746b6ac1d00601f42dcd60e031c40170c052d24d36b830004d1000013447669f63b2cd7060009cb0d71d18601e42dae60e031b40169b24502b9a759836317c5d745935983a00c03d10cfbd92274b306d3149c3c15f4ea96740d8079f009d00601e7c02641dacce03584010414e81806328027401807fd00b930c5c481a18ed66301abe0080007fc08c5f0b13520d48552ce81b00f36013a00c03cd804c83b599c06ae8020001fd02740c03184013a00c03fc804ae7e13740e221a107335cce380f3201296c006ad802740180799008ca59dacee0356c0152acc2173ba3d727511a1073296d733ee03cb8040006ac802a59d03601e5c0231dac8e03564012960600498544a09fcec53d6bb713420e66b99c701e540252d800d5700553a00c03ca804652ced67701aae00800009108bc952635ff8058722),
  (0xe556a06f758a2da726b13659e2c3a2f6a6b49,0x1073296d733ee03e980507335cce380fa60172001b2a00b5c7461807d40b5d8001f502d73070193200a0e66b99c701e6200b51a9de55369f498e820e66b99c701e5e00a0e67359c701e5e008001b2a00a960c008e200008e218ed64701b2a008711b82c749a020e66cd9c701e5a008a983002288f30300f2d00670006c98027d05359578fca0e66cd9c701e56008a983002321e60601e5600ce000d910069905359578fce883994b6b99f701f2c0283994b7359f701f2c02051c3414b600362c01a50ca59dacee0362c010c6883994b6b99f701f1c0283994b7359f701f1c02000024c2028d4d0f81d030301445541cca5b9acfb80f8a010e80300f3810000f3817358380c8b005c207d6be0d71d03c301496b8180029283994b6b99f701f0c0235c7461807940b5d8001e502d73070191200b4d4dbfc9d041cca5b5ccfb80f82011ae3a30c03c605aec000f18134bd21b4941cca5b5ccfb80f7e011ae3a30c03c205aec000f08150bd21b49d11403e20a8d000025c2f81d0c0c04b8404e17b4d94f0000288aaf81d0c0c04a8495afc000fb043543662894a6f81d1b0301497c0e818180a4800012617c0e818180a62f835c740f0c05316c0e8c300f90451c366289d7c0e860602442ab5c0c001445afc000f704586cdcc32),
  (0x96aa2f4a577b2e40b085b619d1fa250ed1d69,0x6820e652dae67dc07f300a0e652dcd67dc07f30094b3a06c03f98054b1800fe601146a49a0934052d800db300550ca59dacee036cc01055ac5c6ca1250000a62f9460743c0c053100000a63193e0743c0c05311073296d9b3ee03f780452cf31b00fde0125e6741576e9d8494000288be5181d0f0301445500fd7de897729424a0001497ca303a1e06029200001498c9f03a1e06029202997de897729d2ac9583a00c03cb010000f2c05cd60e032bc01716e4c2c75a5ae06000a4b6b81800298b0d71d18601e480b5d8001e480b5cc1c0656802d3ab7a4f989f3a6d86b8e8c300f1c05b5cc1c0655802d3d202eb1cfe5ba4907339acf8e0471074018078a020001e280b24d3a38c03c50129c4f449ca9c474db0d71d18601e180b5d8001e180b5cc1c0653802d7a3feaef51cb74820e67359f1c08c8740180782020001e0808a713cd9388011d107335cce380fba0141cce6b38e03ee8054b600367c010ca59dacee0367c0118ab246a1a20e652dae67dc07db00a0e652dcd67dc07db008001b3a00863b591c06ce80252c180111054a97cd1a20e66b99c701f64028399cd671c07d900a96c006cd8024a194b3b59dc06cd802000047846cb38093441cca5b5ccfb80fae0141cca5b9acfb80fae01000366401000013c431dac8e03664012960c008d08d3e5132cbe074060602b3a83994b7359f701f54028399cd671c07d500b5000d97004e80300fb810000fb817358380c9b00507339ace380f33005c6ff85e619),
  (0xd8c05a2e3214cd0b47ede6779bba6c31ba59,0x68bc000d14b0015e000d1c300538006b0c028f3001a002982004e86014c10029801a1d0300ccf0073c053803724051d8300ccd0072c0555c034000dc70054b600371c011d8300ccb004000dc9006e035aec000f940650552c6003c0c0103014c76b3180dc500400199200b080a8381ad71d18601f1809d00601f180a96740d80780802740180780802641dacce0370c013a060198e009d00601ebe009d60d6bb0003e1010000f84054b1800ffe010000ffe0131dacc603704011850006628020001eba008e1ad71d18601ef809d00601ef80a96740d807fd009d00601ff402641dacce036fc01000044204e81806618027401807ad80231ea34107335cce380ff60141cce6b38e03fd8054b60036f4013a00c03fd8040003fd804ca59dacee036f40112ac72dfd341073296d733ee03fc805073296e6b3ee03fc804000dbb0054b3a06c03fc8054b1800ff20131dac8e036ec012960300278a89e0f424a0e66b99c701fdc028399cd671c07f700a96c006dc803a7401807f70080007f700994b3b59dc06dc802000013445ff0ad7b307335cce380f5300507339ace380f53004000db90054b018013900001393a00c03d4c010000f53004c76b2380db90042767213069),
  (0x4ab59d589aa44c6eea04e931dfa97,0x6853454d0340d426f8241a528c816276434000022c20e5bd5a04b91a031c85f392eb9089a09c540011c4ded55533a12f3168b9e76b472876f7389140cfd4ba511d39448e808d178423a90d005ca2f0847523400d7bde2da54b934540272bae45f113422a4802329d285820418e800bdd6e79c723c629c80cc04562aa863a3a3448000),
  (0x3235406e994046434c6a414845443f1a8,0xd01dc1ef8b6434015b07be2d91a0a2838670046f49b29e00005115432875bd480daf94a9800014908be9a0002620824a1cc08fd6fc47402aeeed7139288b41346541089a293316f32b589488fecce3a0a820576c7a1897045d014000a481c5e1f7ca8679198e80f76be7dfb3598885905ca25b5b425dc740125515141d72089a028114ee3677a4c53af7be39d1a20cc745aa80),
  (0x3a331a2845699e9c344549524d1e26318,0x1a0113aaf9cee6939583ab294d79d01da83405b73d2435b094409ba1b41a91ad8e8280012c43968ec08805e4d6db845cf525ac3a3f780922089a82474b7d588b6dc1ee8a92d61d1fbc04a40f6fa56b4d67528c741df5a63c9723581ecb898f9a3d889ad80bb23df6f212462d6c13565ffc81393dd147604f970cc2e00d4b8e3a130540685b6a6481a056d09bed20),
  (0x4b875f3a2a24a737522d337a3474c42f8,0x34a82565a5222c56264e9d222000571748880015211171b5a27198d2400015968128233d654b3074dec70e83988d4233d4edb2233d4ec3369549c747f00e7810a4b98746f00e4c04467a9d6674054483f2764974910002921ce1e666c33a016614493223b0467e758f3a293061d1bc038a06020038a0496146ea04560ef5926800009a319600009a202bb31365973d496b0e81ef01398c9cf525ac3a37bc04e40435c447f614e80a00511564),
  (0x4240444443456148503aa291967dd3a98,0x6c07337a033f56c63a608186c528fd5c9a3604a86086c30845b04c42ff1f7b86423a6c0a50d8a51f7b9340544a86086c2d845b000001490b346d439e9ff31d3603380805aa75262db04a478eca8f4fdb251d2416d053418a034a4b58746f00e1c05496b0e8de01d580954f1b40d525ac3a378070a02000385017853099a89068a4c18746f00e0c060200383011a5b7745321a68a000381010001d28084cd97a2548d0a4b58746f00ef8100002560a92d61d1bc03a3010b5a286ed5c9a0a4c18746f00ee8180800ee81114a571e19408422),
  (0x596d6d566f4d4c1321242a2d334dbc808,0xd14b60037842fcac409bc8681152f800da12473e31bca3a223408a97c006b0a6c4fdb112fb189a00a9c26ae5c27b70ba516b81800292695f4d908855863d71d002b477b073e181671103447f8062983d1fc8e9300d00c29c068024c0a06800aef3741a00b8e8c090d00050f259d91a6c25e5342ae67621a4d1b1496b0e806f013c5496b0e806f013a12954ffa8e44f2d9a0000268800009b08259bbdb16c311),
  (0x5952abd9f66b32d8fbed7a3e453a20228,0x68f4a9c00d78141db01124359400035a042867e90c8d94000122184b00009108f4a9c00d581271589cd149a0352a70035205a8006a40aab525cd61d1fe01ee0b864834b1b372e4a9c00d38172001a702d7030005256a4b5cc3a3fc03d416996eb13d768046919700005384014343fabd8911682966b629a91a06a54e006840b5000d081255a92e6b0e8ff00fe170d945e3525c9a07254e006f82e40037c16b830004f15a92d730e8ff00fa169965613c1b508b4d4a9c00dd05a8006e820000268ad497358747f807b08781be71fe0626336b98747e01b608d1e06f740178898e804eaa1dce93889a0162594e2f76a022a54b29c5eed4047410b150340747fa0),
  (0x6753985b7d783f8d3e3e5f72663f71418,0x354b60034f0100007e821a66d06872001a6808b563f9890d0d40034b015a92e6b0e8ff00f9046756b32c8d394000d24040784ab21f49a000002742e4003470105863bb40672d08297c0068a02a9e66f295b28e411d1786c1c1178f263a0935cc3a3f00d0405545bbf77bc849003178e1cc098f8dc144d1a142079500351d07c001bb0240ca1c3aca5c9a08297c006e408f343b34da8fa11687c001b70208205b0d791da634271382cbfa410c75c953801b302d4a9c00d9811aa81a00036204d33a1a0),
  (0x44bb2433c71c7706687a3dcdeab1f10c903f9,0x35aec000ff07c552d800dbc07a15d055981ad7297b001fa0a963001fa08001b680a963001fb02a58c007b602a3cd41a2963001f6080007d82d40036b015a92e6b0e8ff00fc815a92e6b0e8ff00f6405ca1b6d0d1ae52f6003e416bb0003e4172001b480ad496b98747f807dc0ad496b98747f807ae02d70c05048d1aec000f7040003dc152d800d9c0750000fa810000f54043caa026c9a35ca5ec007a82a58c007a820006ca020000268a963001f302a58c007a6022e945c545283e515a92e6b0e8fff013952c6003cc10000f305a8006c602b525cd61d1fe01f102b525cd61d1fe01e8808a121dc20e73a07a97c006c202327bdd7c9749a151a8006be02b525cd61d1fe01ed02b525cd61d1fe01e6808c95abd349e5491c8006ba02b525ae61d1fe01eb02b525ae61d1fe01e580896ec647360c4741080035b01d53343ed10c1ca11681ea5f001ac80d1f052e630028884103122ee1bd3116e3da07ceb92d47405c541305513b3112b70e1b2261017e38e8001a8808736140),
  (0xd884e9c63a542a64cdcebd50e1be7,0x1b12988b7d47be96d62cadfa5143a1662800d198a00690c500687028a8314034000d0a0152d800d0a0120c501a028a46281a004b777d068005b1aed121a006a62d1e3234000839c05e549a8c98000288aa009065d9daadca3460000a48009e81f3bedfaa11d0023120a6b110445a4b0c4ece05ff70c6dcd7308d4571851),
  (0x5288861e2f383838202834397d3850438,0x35b36310004b106bd6f34d6db0845ac7b8e852ffd809228186b7412db60f8b59071d0a5ffb01293d453200367407c4e8d607d6f7fa49ad826f0c9a3065ad815da5038053b02c8827e531f3a02298a1a021a4f091a046387636ac9aa8039aa2d3852a4000052634a0000a48137496839274e80f7fe655c6796855b145665398ff8488e11c6676aa3687b31),
  (0x764238242e1b2d6886292e3f26363b2d8,0x34365100049867218004620448c15ad9b1aaeb036d47a27660354951e6a64c951e6865caed692db69d005951a29422d7634d11931b8c0026c3a89b86b8212d00000264348c98de3000a221494daf0655e5e064cd3ac3c32f54196db3112ed28a8829d0ae5654935804d8659e432d8625dda5104c53ad894221ea8),
  (0x2e3478334b44401e23312b3b415689b18,0x1a049e1ca1126aa02c355dd595200002932a6000052409a8c832b6ce80b8c6426052d55b18a2c0b98366ef3b011d6a1c55a09e23b188cc09a18f0df3bb97a0069ab97a00d0aab6796c80682b6796c80d013b2b724d5c81a07839a5f44e0620d170a0e05d5bf9eda81c435b1880025c23946142ee48d8d0e3178911a1b288002542c5c870011981091dc8929cd06be232c4),
  (0x34412b3c39335a8d8b26353d3d3f1a258,0x1ac1f08e5a1ea5b603e632807991b9d13fa4fb8c9a3611f08cb264a5b328dc232c9929d6c128e2c78d1ad86b8600096234dcc76126b6d9cd6460f4a16affc02488455b8d09ccb6d9cd6422f4a16affc025210764a858814e822900c91ac101da277a64d6c1379f1deaf296b6018c13b06e4e76056a59a72a1408e80e6a1a02552f68),
  (0x202c333b69928d593a423a334882a0498,0x68789b406821607c920680af80157320d170a1b80157321b08e00012e1e5030a0e0055cc8d84b000095087ae588008cc0848df64473a93612c00024c2272c000462044dd2829d8ae5b36355d5c2cc7a1b457a111197e7f38a3d8c766040e3330dc0a791197e7f3831a4c740922d110ea46b65287b7aad34e9726b6464f8780009b0ea4dd75bffa246845ad80000264348c9f0f8000a2228ca745b4091063b01640282780df2551),
  (0x313a3d464d2d283b6092902b3a4244448,0xd0aacdc29b486b02e559b853691ac616f8943a11e4d18c1a8595e90db88b660547863f44b1cfc63a07a1352120d0509a9090d6c128e109a9091ad85b848009622cb7ede3ac9adb72d514260f637ff00922c1159eb3097e96db96a821317b1bff804a5820eebbb1cd15ce80ef5926c8d6080df82eece935b04de14d83eb7f2d6c02cad149255f11d814766796fb9b531),
  (0x453c5a2a2e4231407c4c8aa0434356538,0x6800001ec26e86509341504e599b65cca53c0000a48256ec291ffa9d011f971a48f6ec2877ee9d18dc015640355503478ac2b41241a6282eab361cbd21a000088825b8900111042559b0e5e91a1282d4fe2b935b7889a000009e25b824004f109d9aa20ac786316d6e090013456e24004584d1c2cc03e950c3342886e38cd4dfc39be71d0164f7a6795ae189a6d81024cffdf501a09516d865024cffdf501a0951),
  (0x76407e562436331a55b6295c50907c3d8,0x34129b2840013e1920007ac0975a14d000013c4018b9da9a3a6ca10004d8648001e702953bd32714800013960eb0a49db99d0c1d79f4d6cc15201ae64b66c29201ae64e80aba9a151b2840013215c8437a94d8dc3000a4ca6b635d8f001491936c30009e34b086f7408fcc442580c9b618004e5d249e81833a0498db00b2e0136aa29a0744e4c6fb00e1c04931b60165402b16eb5d13931bec038501000007f09b6a1513a000007d098a328),
  (0x1d8f06849309c0eaad6a2d55b6992a81e6959,0x6800df6c809a652e1ae40163ffab11d96053cebf400d000b92016bec7d90069900171c024e3d3f8c444403400171403b829baeebca07fce2037e1400076a022b18ed7e4f6955881a3d0003fa0483bf8050a80289165bcff8a326909e20d1e8001fb0283cc007620307e00a130066ce1dd69413f02f50210d1e8001f90232002de805a14d4c84d19dbba679a711846ea2956280007dc0942acb3da30301b7297cc0abca134365080026c20000268b5727468009b09b284001390648001f502d94200098c0a2b3f8ed0389a31b378141b38539000002642b704800990800004dc10000f9810000130819980ec35916bfff39777f73ce1d1aadc12002789e2981750b093b3a7786e079384d0d9420009a2d5c9d1a002688d9420009e831c71640058c92f08983551485cc20004e4172ff5d34b65fefe5a8357a28561),
  (0x7c5ccba4b3d9338179b3f2e954b47,0xf30d9a1bcd81728e832c0d28a306800010304308a1a05d615e8d1286000438458761e49a150bf3f01591f55ba66160f9d0541136cddf9352f8940005240f36b892687ae7406811bebf8f2217d2c4b43a39a63a33a834044563a1a0116fb848d0041f149ba64),
  (0x5d812c382e1e27323c464f76425046538,0x1a0f8a80009a20f57639d9b28c9f06394b427ef804e41236d782f7d4e80f28ee73268023aa8d01ca91c08239447f3a09b4a0682243b920d014a2f19ea43404bb466ee59f23400ce8f26929a1c44d0ca0380fb6c282630c53a600002b3a15070e5d30d2d1fe28cf3734bf593580ee3a088f351fa6d97ac2ce2446f02e9547dc8148e8012db3dd82efeeddae2),
  (0x2e314d332e35343a4966a8332e5797358,0x49570f3a67d3a1280c71f824d0000013c40af95b5d9690aa71b3abe9560673a79fe74009411bd9cc9a0173998789a4436642f6318e88e8d8e00a730065743a3400007c820001f1020c71f924d0c729684df007b826394b426f803de0415f2b6c32d3554e3675852ac0ce68741ce80001e2080007a4085450d18e52d09be00fe131ca5a137c01e7022ad2d1a1a844bccc524),
  (0x3d2557572e1e4ab79daecc8fdf5ce9558,0xd18ec001cc231a8680d55c3a34063a3c003b111e1ce292680c747800722786abfc3273b6dcfc03a7479e680df855c14710dc8759034c729684df007f40b1ca5a137c01ea808cb10f86e57906b1ca5a137c01fb020001fb02b0a2c43e1b95e4346454b426f803f20624001f903e28d21063bda46888d19152d09be00fb81890007dc0800012d07953648592fd598c4d0a80007d40800079a0209abb7759500a9458e52d09be00f98100000a4b1ca5a137c01e580816ae8eeee33784dc75501255e25369bfc2b7948be0c7296848ef80526537c18e52d09ddf00a48046eb6028feb1baa6af63a0153ca50d8df5553db62),
  (0xcad5aaec589bdfa5e1a345ce17197,0x340f92d097c01cb023f730ea49a01318eabea32d0015ca5a5574ab5fb9c8b973a074c10e533f8070c09533a8681d304394cfe01c102ad3bd1a0528f30f07c93406bc50004d8469b35d6e59680000132105701784853a0f9ad097c01d20aa46b581004dc7350f8149bce82350b4aa1c29823a00fea01d326802194a5678a951b294acf153a2c6a0),
  (0xd9c83533d4fa3f7a2b4c9eb9e0453f5b8,0x1b3800013c633c00013c48299a0038b015418a8010104b3f5246652a62800e240400071203ae7b1aa5a13fe010e13c5d7859b3df914e1faa791c08e8142672435a4d0298a00383010001c180aae7b1aa5a13fe010213c681712debf2f53340070202f8001c080b5e14001497358f52d09ff00862699707b2158444740150db4d5375117358f52d09ff0084904b834b089ce23a1e14ca428347140001068128c5f435af280024c200008a82cac76000eb8111193648d06c8a000910b1d2e001d502a64b80566802a8e76c3c326836450004b19ca800111058e97000e9819c99c02b2c019cd7e04ce949168f18ccd30d5be6521663e50ddb888e831cde001cd022766268c8),
  (0x5a61777bcfd9757f69e0793a72728a838,0x342a0003ab010312fee4f52a49d0003a90102ac6bb4679ce83e0b425f0074e02225b6148ed1f2f6c5684fe00e940440d36efe3729623a0000e8c05cf6354b427fc02020b9ec6a9684ff8041204f73a8347c000e8405cd63d4b427fc021c2e6b1ea5a13fe01038135c563a1a0c76000e7c0400020502116fb848d074000e74058e500080c08b9e0772c9a063a5c0039b010f33de2b7dd2d000073202e7b1aa5a13fe010c5cf6354b427fc021e086304bf8c8f9f82d097c01cb80e9416569e822920888c5b78f8663a63af53340072602a62800e4c044a5068e8001c880b1ca00107048c421a1a414cd001c780aa0c540082828b88b94246928e8001c680b1ca00103045fcf58a64),
  (0x208789e522f2c5152c864b733822dbc4dcb09,0x6fb0472a0ba763cc7570b400d4ab002c04013170b401a85a7802ff8058ae168068302a558017f40261e50901ae8001c0402c76000e020142d3c017ec025779a7ea40da5d158ec001df80b428a0a68aef34fd48358e5000830b58f7780041840002160ba00077a02c72800416058e500080602458bb6d6bee434000204200010905afa000810b1d8003bb010000824080004010108c0c0a50dc22358e5000862d63dde0010c400020e0ba00077202c7280040e058e500087c08d5a21926fe9189a0e7b1aa5a13fe010505ac7bbc00208b5f400104400076e02e7b1aa5a13fe01028173d8d52d09ff008740904299753d1991aa2c72800425cf6354b427fc020608000425f0003b5017358f52d09ff0080c0b9ac7a9684ff8043604857bddd9bf0b8841c740003b3010e6ff8baa1b9069f0003b1017358f52d09ff008782e6b1ea5a13fe010b81376da518d1844343a00075e021aa951d8d5490188d0c76000eb40400021608000426043420af7f9403144),
  (0x9c443f276030373c82373f1c2b323b398,0x2538bbc02c604253c0000a4929194fd49b3770c7406f788f6d8718988f232a02705a1298e84514b4a0d1cf5b12ade00870896329d0d0065170a848d002dbfa4494c9a1501708cacd2a529c22e7ad8957ef005240aecd71a1fbce806b6efab6af224787d94f7b51e63a551b41a04610da2434046874022c8d002e838a918f49a00eb6efa4fdf2),
  (0x52834b6a4b96b85d6273a92851667,0x144bb18fad9d0113428d04c9115398dff0080c09710ba680a8810d9b125f018000a48798a64598ce8030d7e1c6442b90be3ce9d0000212086550d013c4a7d9234251880082823824375593400001144384c4c2ed23e9c632c532a8474218a77805ac0ac2a1a009b0a8d00f87ed349ca2ef00b2810549b86cd512),
  (0x58504a565010161c2b5cb480a84c4b358,0x1cc3a0bac1c80b605fb1d22a6b8d4c28aac63dd5363a0157f3eb5ecf17ae26804e80ee587a693bc1e4527170b40775875fba763a701a1a606b2143068f15214d70d045000023a080002270238d7c0c0004c849400009708000426058dc0146f00229d4d055f3300013c5936f0059a024c84d7aa4be66000268d271001078164dbc016580a5c93cc9a4e4000910847ebbe12d05be20020b021b4de9a00457631f5b2),
  (0xd59975a0a6606f5bc738c1a1a45f74808,0x6839eb6255bc0107056c4a878020e0ad8953c00e581185d8eb48cb9f8001050400020a08000e481d50cef5361953cfc000818200010304d0c6da59179d1c80038a05cc4a9e007140bdcde00b7f006eea0d1e80038605ec4a9e0070c0b9ede00b7d0068d1b43416c4a9e0070408c45c38923408845cf6fe00ef0464e20075326800007682aa476b1653e5288c1ee6fe00eb065362d494460f737ffc02929ba67b9c63f73a01cf927ed42e5d4c00084914533c02ef015329c0291e0049647b2fd257a11d3d0007282f6254f00394139ede00b6f0057e75068f4001c60bd8953c00e304e7b7802db40171de68685b12a7801c208e1171ce48d095c8003b85d0003b849c4016064d0000013c56c4a9e00750833d8aa5152),
  (0x63311b0a93b10c9e4f2d13cf8b76dd5a855d9,0x3473d6c4ab780204273d6c4a8de0096240b34477a88f232dc4d0f746085258b6ffe01245040008623d4d77f0ac2345df722f742284a96c6ffe01297456c4ab7802088737c7bd02725056a7eb1939400770c5ca003b860e5001dc242d393230600c4690a4b16dfc01d422d39515219cc41a05f1fd1c9149d44340210fdf023bff035c468030fb2a5cc10a7b644d00211ab80b1d246be14d883a072242dc335a183e8edc2a5b80163c0283b78052bc00aec068000ea815b12a7801d50296e0058d00b9b80295a006c0de5f15c8003a605cc4a9e0074c0bdcde00b16017b9bc0171a00aec1a00010a173f00021a0b9eb6255bc010d05e8003a205ec4a9e007440b9ede00b120173dbc017160099c3286800041840002160ad8950f0042c172000e7817312a7801cf02f737802c3805ee6f005c4802acc3d1a000102173f0002120b9eb6255bc010905e80039a05ec4a9e007340b9ede00b0a0173dbc0170e00abceb624),
  (0xba5358698138343a27316d2eed5b9b568,0x1a2dee6254de008c824c96872a0c6ffc0232099561caa926800008483a816e845bb29100012a1d1ee776bfd169a3e0c92b78020a088cfd8a4734d12b42a4c837bf009108012cfd394bb4b5808a7f1dcb593581d57533a34b6026683a5ef269d060379091a001ce59c164d16f7312a6f00451017e96f83e90b01c9f7c5f3115418dfc01da0a1ca831bf803b4142d50637f007682b82400425222ad0d72a14962dbf803ac116541ae7ad8956f00428485258b6fe00e9045fae62434000083092912559c66c8),
  (0x5c3a7780a17c1f7c74992e393a3440728,0x1a08629fe0178c0258785a49a02a34bb38c6d95268d4314f9ff00e44052feb94f5e9d05416f4b5079fbe0233033599a986d2a31b37fc00231021f49f005db009b32f9c8980bce98ab7120022609906f005d900a43a86836ade8dd4545287ca0c6ffc022b022b64f524d000009a24480011a10d57605f1b29c9147c60dfc01c180a240008b0856d775fdd4e8139e7412c9a012f82f6248d2d0079820fbd89e6b943052119447400008782182194346280002360ae090010d049538e8),
  (0x12150a6c93fa96312b717996e8c4e2f0966c9,0xa296de4b3a02a2f9400862708ee525947d80041112c52d8006624c8c1bf803af0143d91837f0075e022df16255bc010949851ab72400413014c158dc0151b002ad2834216614f055c120020880b20de00bf2012e4441a1a00008f8200008c40800022680adc48008c40ae0900103c05906f005f700a53a13d191a00008960262a5d242a2c837fe011d052b92151641bff008e830637802fdc013d95fcbc939355000046c10000098827cd28545906ffc02248092a2a44329c496222f72d3392151641bffe01499c00022380bd6e4ce48545906fff805266200027c299c90a8b20dff8046417b9699c90a8b20dfff00a624af99df6694940c74000117043e7242a2c837fe0114815498f9dae23146314a000115052400045410eab10d3966144a8e8ace0001104066200026421758f9c1e31afa31526700008fc0adc09001499880009e2294c7ce0f18d7d18e800c4622514e0f6aa29c00023e08463cf7047e0cf2771),
  (0x80af92c32182b586c39d8a84829948c5942a9,0x3653600005515400004e87563e400209024af552689422dfbc024702ca5ba66fb29b00002b3a000026c23d549a2508b7ef0091408ec762c4cc40004c852a226c8c1bfe010281365b16ff133c454ec5b9a4cd134ac5b964c314ff00b1900400010f044314ff00b0d801362dc52740000958232120010d056f8312ade00868302000868292ea6aa4b4b28b1fc8004a41115344991835fc02160a8a5c890daa48000053100000a30ca2c7f20012704000029c2b702400518548ca50021208000050c14b697b13a0244a9709492a5c90ce80e129404a538458ff9000a6329c22c7fc80052494e1162deefd800a4929c22c7fc80051848e4a4c4633a0254849fc9294e1163fe4002929c0001261129c22c7fc8005313249497e5674028495712),
  (0x1147e1d0802ad0b5718a881f78157d7d126519aba,0x6a180a4500aa4c500352ac00b410052ac00b218014cfd9a00d4ab002cfc01000b3f00446a20900d5e05000b3d004002c7e0043fffb2c80d0001cb4029560059d8029560058f40089399773481ac7c80043e056f7312ade0087c0fc2a5b80167200a0ede01559002b558a5cc3bc8358f90008740adee6255bc010e8100008740b9eb6255bc010e814b7002cdc0183700555c00a768c117b744434958f24002542b7b98951bc012a1a564240021b02b7c18956f0043606306f0059a8031837802c6e00572cf4ca7d71ffa88d0000258c22c7f20012618456f7312af78024c308e0001261845cf5b12af78024c2c8c800432056f8b12ade008640c22de00b33006116f0058d4009aba23e84fb19f3dc4d0000248b1e480048856f7312a3780244200004885cf5b12a37802442c8480042e056f8312ade0085c0c60de00b31006306f0058cc00caede747a858000e45298458fe400258c22b7b98957bc012c611c000258c22e7ad8957bc012c59190008540adf16255bc010a81845bc0165e00c22de00b188019c7917e2f5b0e92db91d63c9000922b7b98951bc01245573d6c4a8de00922c84800426056f8312ade0084c0c60de00b178019291940ae83cc444e51837f0071d00c22c7f2001298456f7312af78025308e000129845cf5b12af780252c8c800422056f8b12ade008440c22de00b168019cf2ad9e3a498a26b428c8c80041e056f8b12ade0083c0c22de00b29006116f0058ac00bed0c2b8a95700f711a0000496044519190008340adf16255bc010681845bc0164e00c22de00b14801bc0813daeb0f8df2268000124815a54e9a2508b7f7804f85ea4b2685ca116fff009f0b21200105815be0c4ab78020b030200082c0a50ae421cdc7c02dd62),
  (0x55655f4e91c34e4f5f68474f5a655c6b8,0x6b6c2ce59b6bb0915059135b606388d85b9c3b2499d06c5b6185275ef0ef299ce1c674740b396615e030f1da44d01373d8df8004685b23616e3fa9958eb2b1526e7b1bf8004a426e7b1bf0008b0c8c613b28a1d02066ed1d01b2c6cbc8dac20ae23407b92fb26260dacb22686c1150a6f091902be4c962d86d86d6d2ecf52e890ebcddd1d0eb2751ae58652e21a02f2b2751ae58652e2343608b7236b768d73e2644d61b61b636fa2680bbf21c5b16341c6310f3593f95ccc0e8ec30998ea3418e68467557bb421),
  (0x3d2b6640432231343f1f3258499e77478,0x1b6d98d919baf499d64ac297351adc22e7b1bf8004b16156fcfa6b6d9b639c3644c96db66d8f925373fd9d60c473a35b0258623a49ad83b1df07c65b6c61dbb5b5d4ca745419d06802159a833a1a714000011f05d3b369991a09472a541d0765ca4d00000278a5401802788000013a159331b16b5cb6d92a00c0134434a1432d2fbed708ec003e89d0db536031),
  (0x790c84da4cf55770beca06af61ba7,0x1ad82c64fa1a1ef3b61fb305895bd9c4745835839ec6f80041a05561aec5073d8df00082c0ac6814a62a02a14d350000013610000131041fcb6b6dbd00000a221467fa324c8c1607ac266eceb6307669092db65001004e4747d3a16ece806e05a6b6c0cdd99ac4b6db614254af9933adb0000258876f7d35b6d849785dc92),
  (0xa665126a48021c40445a1dc7a381d0e4aa409,0x365184dcf637fc00288c24a000144653845cf637fc00288aae7b1a957b0040a052a06008140825285d2a5184dcf6352aff600a4c24952830052653845cf6352aff600a4a5400c014973d8df00080c080004060425400c014c49336bf7473d8d4abd8020102950300402046a843b6d6db84b000096304a918021e0c010021e086802724eb9ec6cd09f700868324241c021a0b9ec6c509f700868304241c021a0804360d6db9ec6f80042c100008582100f5e0c559d6c14b28d25e56d892c0ed324d424e7b1b7c00278c24e7b1b7c002742db1097e67e4b2d0000134400004d85b615d9d1e4cd3b61de31c4b3a0f9d1b09df4613b64d36c2e70a13ed4b6c4d58b61296d3a6e208010210df45ffc64d1b620f841f54252),
  (0x1f258ec5b3d93cac4523148861317b0111069,0x1a809f87e2effd28c2230000acec286000144469e402f5c8b4daa3f481c000525b1386ee775a56bcf38eb6c61528355c08819b8662db184a801802924982f44362cdbd6a3ad801061da696c13728b6c0704dd258ff08656671d006843e3d9dcb62268047ef40d494580c5a6c2930e1c44f6f5e828cae17298219014e51d0581ad0a1b054d835cf637c0020b02e7b1a957b004160439ec6f8004190183c344500008240a540c0104810000105c05636500004b8612c00025c2e7b1be001038173d8d4abd80207021cf637c0020a80ac),
  (0x4f670704931c205be3cd2a9ef45f7,0x35be509a146b6dae928660095084c68535b7ab5d250cc01261122e76b6000014440000122134a16d43e24494fed9675800002489822325e4b0d82a3d85f4267402aa1a3403cf4436c9adb7183f8003ca05b0e25d2b0ab0a5b6e117f00078c0b61c0dd4d5cbb6f9d1aec000f0810359e8da34715aec000ff040cf46d361130000a50d2800009a8213f9b4896c286000146154358684fe798cc286000142102badfde5f5e9),
  (0x79cb1e044289b0d8c34fa10c4631e8f146a59,0xd735908bff000910b9ac8c1ff8004884d70c00122100002442103cf37d4c9ae6b2117c909fdc0258b9ac8c1f2427f7009626ba4848ce012c648480e012c44edd2b047fa5ae6b2117fe001245cd6460ffc002489ae1800248800012440c5b4f4853f3b3625a4696709d623adc8ad7600079e020978d6c00009382d7600079a022283cd844c00028424a000049410572ad6d800005318c1fc001e480aa0e6b2307fe00124818aa1a1bb708980005116c1cd6422ffc0024702e76397c276e6b2307fe0012e1600001490353903275b708bf8003c30160838603adeb845fc001e080b03b3f1413b618c711f736a99d6c000096209914d6db8c1fc001fb02d87359183ff00095831508a35b6e117f0007e40b61cd6422ffc002520c1d8ab509),
  (0x2cac8fccf63990dd1b8bcfa6eba84412021d9,0xde56bb0003f7016c22e1546800012a10000247029500c01238100000495015b5569ba800012616bb0003f3016c13f31c897adb9ac8c1e957ec01218134a8060090c0800004a412855f3189db7359183ff0009040980001208112a018024e09261de7beb3adb66c000024a0942cd07b965b6cd89500c012304932c51693d4eb9ac845e957ec012b05cd6460f4abf60095826b92a19802560a5403004ac1045283428d735908bff0009482e6b2307fe0012904d70c00129040000948225403004b84939ace9ae6b2117a55fb0049c17359183d2afd8024e09ae4a8660093829500c01270454000095083c206c9735908bff0009282e6b2307fe0012504d70c001250400009282000005252a018024c20f5938b99d55cd6424f4abf6009182db64950cc0123044253d5b76ca534ab018029329c229578300525cd6426ffc002420b6d98c001210452a9eadbb674db7359183ff000970b9ac8c1e957ec012e10e6b2307fe0012e816aba9d26e34b6db9ac8c1ff8004a85cd6460f4abf60095087359183ff00096c0d12ea749b8d3a0015a8),
  (0x1e9209489aa054341a0a9488c4045d5235529,0x1a0124dbfc501c80d004b02f2320578c40d0173f9fa0fcbe23883dca8f1002321a267516129ae494679de2115317e017305317e0172f5317e0172e5317e017262cc02e50c5b805c9d8b700b926b65896da1ba4cfde21a0c00d025803404f00d03c06b5d8001e1402140a0581ad7e00078300809306b5f8001e04020986c238000488495c50000ffc062143e0a958d845aed800258b5c30004b1000024a0b5d8001fe80b5c300049e05ae4a8660093c08d70c00127404ce994d847000092200004910000246080007f602000049a052a018024d020000093602a1916a116bb600094b5c30004a400009082d760007f202d70c00125816b92a198024b021ae180024c80cd50bdd),
  (0x2f37816861433f34667061424e3a23238,0x1a03f5d34a243694094bf7ac646ca0000930be5400049840af8207a6693404a80180288aa19fd06ac77ca6800c014913b92562d585623a000a82439b64f088996cf96471e6b18e8166f0c785a46812a00c013c750e143c4093c9a004cc03004d113374c7a91564453300c0139298dd31ea455911d000a420bcc2e71135803ea80a9501dda2621228ff7f0902cc744761d00680761d00),
  (0x606464538d4a4ead7d3540454d5523218,0x35cf600044c13141ac14c76434dd1600044410eafb5b0ffd234dba2c0008f08bd0c698de79342a04ae95dbdbe82c111525cf0c000a4800000531a4576f6fa0b044740563ddd8556976a62d809d6656fcd082a5d474539f04278e01145504260e0114447bbaf93fe10cc5a9d48213c7008c83bc11ce2dd61db31d30a1becc1148698153650a511de469984aaa90e73b51135b3017bbcff3eddc8c5b66036cb24c27822f0c51d0096ca81a1378da0),
  (0x859143c201e2a46a311c0e48022100d47e449,0xd9c00009e319e00009e2a821307008b82a73e084f1c022e082a084c1c0221032d55cf06000567405330d3628ae275b04a353556d84a2722496a3354109b0700a4b6c8cd50426c1c029888eb3fdc93a6c07584afe92db0495650b2ce9b604742458096b605bfbe74b9a76c10b9833d877de743297350d0c0b9a8d36046e2218926b66c0538f01c832db6c6252a899eda29),
  (0xa4954a44c241c4c657289009e430a0b17a839,0x3d4944dae9461fce01497a9289b5d1943f9c02927cdae8e000a4be6d72551cc014905326a57dd94ee23a6c1b14b5b46621339262d837a305f392798e7c54760537570d05d10e01c743280f6eed4ab9d793439e3000264203a4d4afbafd8445a0000278806f9ea40ebb400c766c3576ac00ffadc48c28ecd95a327a6672ac789c74034e297f048a113400ae0fa58f717ccd515320fa58f717ccd51d00e0dd140e15c70d54109838046c1539f04278e011b041504260e0112818dc69280002320b9ec0008c820000088c09c),
  (0x29292a3f4a28354677aeac90bcb05de68,0xb6dbf18394db6ded380a7404afb5a24d6c199d70c198d65b66c6d93303f2aca9ce81236c680680bb45fd532036f0502df52c89fe40d04a81802090290a6cc8329dbd4c41a04c01802070283c380522200226bb7e8c551a7a3886813006008140c6180290f0016bdf8db1207e2922c46873c60004f1d40c5704a1b95baf64b461a26874c60004d16b27c001f280804f22649d69024d8f992f174c60004e693c000f8c0407c6ba20cc6fc67ec327410e801dab0a9723f1611765f1354944a3070700a22a4a2328383805112a04b78936c801d10b75a26842),
  (0x628644395b374f2a36291b2f746f37508,0x4e980000ace82a18e1e88c43309140002b30931a53000ac87543349294ed80202c1798f129ce82a32db9753cca92c681800524b7f3c56b54eb31745d3c0c52cdb182e5c6afe6159e23a015f4dd126800d6dcb91c656fe78a7629d007751a1ca19340ad34000004e858d060013a1121aa6c4b59526080026c2d44a958fd3bf6cec01705003ade99820009e212db8337529),
  (0x28795db05b6963295c3f35293e4731548,0x1aa85049151b210002530328280012981058a2454d74e100028885694324033d74e100029200000292000014616340c0028c2292019ee8256340c00284247807d12d6c6818005316015688f9937ece6018d0180056586da422792916cd864ad4eba70800142104a23c019497a602b011f324a99cc016cde060348b66c0744a75b600414e487032d9b6d82f50c4cabe53a00c542a3e74d004a00002620a8004292),
  (0x724879a7d0537a5a5f5f63f71a1418148,0x681f0c00045c13344639050120621a02d7684c7aaa80511a6507c30001130555da131eaaa0144d0f860002220812a00600a22a8a1abc8d0f9d885c5f4c00047844d0018029283d38052f6002be9641b4b566df16323a00144df85b473e72948b0000027230215236b32d6c3ea4bab1d0db12a4e1cbed0af36871341b623ab1d2a3c3348b9c91686d858c33b97d85ca9a68b1db66db0830ea83f0313db6fa3173c70074c1cf1c01d21cf0c01d2973c70074a1cf1c01d27844365cfda4c43404580d00c0d03ae0d0030),
  (0x225e5d283468b14a4b5195554e2533298,0x1a065b24a6b01193e1e0002642ab14f358d08c9f0f00013c6db4eb09d125364f59d802ed2611629d1193e0957860098820953a314d1193e095786009f0c64f8780009f08000013c745f2d4a800c0159d5b6a3113138101018cc18bd63e74254018026424ab83169a2327c12af0c013c6327c3c0004f15868c71299806009a2d7d929aaf4cccc03004e6dda6107e53a030c19f4d0068ce4a7725bd2a3734d9),
  (0x484c454043ceabcda024151428c387278,0xd000061e802ac0b300d12a1801cb80ae0a180d025c3003950112e06812e1801c9809706d2e4281e0a658750d00004585f0c00046e05f063760011b8107c30001134044d0ea340001121000046a058d180046a040000112c04b0ea68000238be180008cc0be0c6ec00233020f8600022480961de6be1800088e02000088e02095001802b3a162c68244681da167402e1a0171a09418a9b9a2327c3c0004f18c9f04abc3004f11193e1e0002620cf5e2b4000009a295006009a2000004f856a6a6ec2db89d49),
  (0xbce9d3275027498efd2aa5f0ab517,0x34138a8002389eb40ff21872d0ad1a852900c44ceb46a14a3fd11d011c816b064340194a80ac0348d0035f086daec5e4d15009caec188e70688a92008ca76bda92f663a002f75c2583f4898a720330986ad6398ed448900034528912000d0ddd1d32001ae48028cba3a6400684f014ca01461f7914801a07e02923f55d2f82200),
  (0x93425d5e72684d992089f4aba6397,0x34029ad2460ca741145a04cf317601dc96fd8e2e313fbda6b465b0f6c74150409abd506753c2545d014000a481c5905d51835c59edc740ad22d6b99befddc442ddeb098d35af10e963a0093d39d2b1b297d44d015b4c5bc8499ee2e29d67a38ceee2b64d71d1c068539d40d035b5ed0694a30b79121a00001161046cfe1991a02dbc05e2fca4),
  (0x6092902b3a3d49441e26313b454f7ea78,0x35b1d050002588727953d91935b6e1173d496ace8fbe024882276c20c7b52db707ba2a4b56747df012903ddae1eb092b9d04c9c17591ac0f5ef74ba5526b6039fcd39dd9cb5b04d53a1464d52823b028f267a1bcc0463a133140685b6bc481a056d09c4520d01dd1c49324721a00ae4b9013186888d05141eccbdeb51f3189b29e00005115432866af542efeeaa514a9800014908be9a000262082469199ae70bda9871),
  (0x2eb13e33383a883f7ed038463f1a213b8,0x5d6c4668379c5264e3a3f8073c08525cb3a2f80726022eb6233417ce80ab164e575fca50b80a895e19e740578b534c3dc912b2c79e65f111d14982ce8be01c50301001c50251c70c48dd408a839b274749a0000268c65800026880b2662aa287973d496ace81df01398c9cf525ab3a377c04e4043432d2e4d7a88e80b91892d44f268044d1215f8b4c444e4f097339a67e0c7408ca0d01083e86b6128810bef248),
  (0x844a4855319c899178cfa2629d7543408,0x3d308c9f078000a2349728af1b3f53b94703728d02c8b3b02171d01a4d0ef47f2f18a2d9811b946610d9e69cfb8e920b6829a6034a4b56745f00e1c05496ace8be01d58095655035496ace8be01c2808000e1405e14ed7341a293059d17c03830180800e0c046974b8090d3450001c0808000e9404297ee84c8d0a4b56745f00ef8100002560a92d59d17c03a30106e091b7549a0a4c16745f00ee8180800ee81114af16a0d73b969504acb4a44537a2e1a2ec23a748880015c5d222000548445c22f07aa1699318d24000159681282075d2f998c218c1d946c5740543e51a840eab430573431),
  (0xe3c6d73a340e2856b5bbc7b225d57,0xd01516f001b4248fca4880e138c4680a8b7800d614f393430cc790513401538568efc2aa303bce2c702800524c2c615f6bea388c3d23a005787edac239d383222062924f9160784811b1d185500d058a42a80d003488c681a0121f59920d00426416f1321a007d9501b4ce91a0007086dc5f7e4d2a00d8901c33bb622a48037c13ca5b96f463a661ab19ffee235ec3262),
  (0x57abcff66b32cefbe3753e453a20224b8,0x6b28d80035a0468704a2c8d94000122184b00009108f4aac00d5812785c4b8f49a02546006a408001a902ab5ca4b16747f807b82e1927d6758bcb92ab0034e05d00069c0b1c0a001496b14972ce8ff00f50586474dc072fd11a465c00014e10050ed24db96445a0a5ab19aca46812a30034204000d081256b94962ce8ff00fe170d947eb731c9a072556006f82e80037c163828004f16b14972ce8ff00fa16190bf07289288b4951801ba08001ba0800009a2d7292c59d1fe01ec21e0162bb5ef618cdcb3a1f00db0468f00b0a8f16d4c7402755a228f3c44d00d1217b3b4ead1152a42f6769d5a23a0898a81a05b28d068536800de117d1c890),
  (0x3fccd7535368e9ee81d16843436c46598,0x280e2edee44dd498e800069602d7292c59d1fe01f20b5ca4b16747f807e40b9b0a068e800349016b14972ce8ff00f705ac525cb3a3fc03ee058f5b5a0d0536800d1c0430b37121a0d8003450118d9f8132340a8b7800d0c0468f01789e29342a0001a080b5ca4b16747f807f0b5ca4b16747f807bc08d681fe3ace5493a000df816b14972ce8ff00fa16b14972ce8ff00f68112410fa8df208e81ee59d0f806f40ea98ae638c701b88b40d96001bb03483e32539a962ce8fff80a229b7d4456ca1bac63479801b9020c763b6401508ca3a00f6a529458d2188d2adfe38b9a173a8eb92ab00366052a300366046aa069b0006c4098e74341a3d2ab0035e05077cc6890),
  (0x8e5d47e4b38a68b67d3c8fd1e4a1f1d5066e9,0x68a6a4007a2c539bd001e8b6000db4040003c6054d4800fd815352003db01374a2e4ae96b94962ce8ff00f081629cde800f963a8003e4000dac05ae5258b3a3fc03f205ae5258b3a3fc03d90180a590340fa740006d20235caa069b0006ce0218b5cfa0d14da00365010000f9810be862486874001b180b58a4b96747f807c40946c731591a394000d84040f75d0eca934000009d0b6000d7c040b6c00b6fde5a0545bc006ba02aa0a5a87e6b13711d28953719ad9a463a1af5258b3a3fc03f84120e6cd9b99f22cc74004e6930ef0455c51738a804401a1994741ee59d0f806a60248d0eb314a5c9a07498b3a3f00d44047ba1f4e2ae7d08b426f30034f010463a1ca0d86831),
  (0x161b8502b168e07a3f21920886db7456d6f59,0x1a340a20aa01ad8003458054da00345804615406806290aa06800d6d2fa0d005c69f44868011b43c4316468010d0715b39e93400035b77db86f9680119b3c5deb5b11d242fd92d9b2403d51843da79c8f2cead71de5685536800ddc0450594158606b5ca4b16747f807ac0b14e6f4007d0b1d4001f420006ea02d7292c59d1fe01e180b5ca4b16747f807c602f3cd41aa6a4007b0b14e6f4007b0b6000dcc040003d2054d4800f04054d4800f84060a239d0d29a9001e42d7292c59d1fe01e7020001e42e800371016b14972ce8ff00ff816b14972ce8ff00f7c05ee182ac91a00007e20001e502c750007e2a6d001b78080007f4080007ba021e5509664),
  (0x5ee1c3840a1a39fae28436cad5b87,0xd60817698249ad826eec5baf65ad805d94e43fd3b02c83cab15773a02698a1a023b0c891a0463886956c9aa80b9aa6eb352a4000052634a0000a481376277f13b4e80f8203227e796855b1456657d298f488e11c66773169b5b31d894bb395e4aa742e8ce2400694a0a76400d152a9dcf0f200),
  (0x2e1b2d6886292e3f26363b2d5288861e8,0x69bb5a44dea740a0d468a508b7f7d34464c8710009b0ea26e1b2464b400000990d232643c40028885253743d9579781d714eb0f0d5fea65b6d844bb4accbaa742c382f24d601361aacc4cb61897769586654eb604a787aa35b073cc00096271d98b4d6db3dd1831a74297fec049108a8283512db67ba11634e852ffd8094841c683083674096768),
  (0x4b44401e232a393f4d5d90b8b680735f8,0xd55b18a2c0b98366ef3b011d6a1c55a09e23b188cc09a18f0df3bb97a0069ab97a00d15b3cb64034229c9a3c7b901a140bcd32dfc310340537f49068bedb9c41a2e141b0f58057f51b1eb10d8470000970f281850aeee738d16414b7688d109600012a162e518008cc0848ea70ead06be26d07bc4d109600012619ca200118811298bfdac0d3dfcaf16c10b66c6ababc4609f7ee5ee3f7219c3b18766040e2cf1443290c64bfacff6508c59e28865218a91d737eca1),
  (0x39335a8d8b26353d3d3f1a252e3478338,0x36651b846593253ad8251c58f1a35b0d70c0012c469b98ec24d6db39ac8c1e942d5ff8049108ab71a13996db39ac845e942d5ff804a420ec950b1029d04520192358203b44ef4c9ad826f3e3bd5e52d6c03182760dc9cec0ad4b34e542811d01cd43404aa5ed1a049e1ca1126aa02c355dd595200002932a6000052409a8c832b6ce80b8c6426052),
  (0x4c7976422438241b316c8a342f3c25378,0x3611c00025c3ca061463612c00025421eb9620023302125229b09600012611396000231022460ad6cd8d57570b6a3d1224a8f27b3b302064a8f26b224a8f2633a0506a35b2943dbfbe9ad9193e1e00026c3a9370d92325ad80000264348c9f0f8000a222929ba1ecec0579781d714eb0786afa532db01f2ed2b306a9d161bcf9268d84786aae932),
  (0x5e403d5074a7a53f4d5656551216181f8,0x6cc0a8ddeaa1c55bdabe1f63a07b3f3491f1c441a08cfcd247c7110d6c128e067e6923e3888d6c2dc24004b11667e70a78ea2cc4d6db96a8a1307b1bff80491608a85044a5889d1945b6e5aa084c5ec6ffe012960836dffde99c8a47771d00b587676328311ac102b2f65a2f4c6144d6c137248c6539ba66038b5b00884d8c9ffbd311091d814830894b76cce99c58e8701a0860680af068b850f0),
  (0x334231407c45859c3e3f524f354147498,0x3dc5f3e35ff73a31b802ac806aaa068f15856824834c505d566c397a43400011104b71200222084ab361cbd2342505ad73f60b07c9a000009e25b824004f10aa0e847da5222dadc1200268adc48008b09a38410f99420d1c3116600e705eb0d147405372145dd6e2269b60407659b4ed2b38c5b619407659b4ed2b38c742e9555f5bf21a6c17ba5557d6fc8d36c1d48b5770a7889ac60bddb5ae04a1862),
  (0x2c3b39205dbe2e615698823d3d37552f8,0x6860dd0db126b660a96e388c32d9b0a45b8e230ce80ea63a68546ca10004c8571f95f24a536370c0029329ad8d763c0052464db0c00278d2bf2be49d0259a217ccb01936c30009cba5d853ec753a0498db00b2e0136ea5da681d13931bec03870124c6d8059500ac46c109744e4c6fb00e140400001fc264a8f7833a000007d098a328d000003d84eb8ba682a09c7e5c69294f00002920959279ef2ce809666d9732),
  (0x22134a486562310d427e1e99a6f4f19d46799,0xd32002e38049cb500d0005c500ee0a7fc3406fc28000ed404535d4481a3d0003fa0483bf8050a80289857fb99068f4000fd8141e6003b10183f005098032a1733c74868f4000fc81190016f402d0a78c799e96e46ea2956280007dc0942acc56016ba03089a1b28400136100001345ab93a34004d84d9420009c8324000fa816ca10004c605159f0e7c583b1314e400000990adc120026420000137040003e60400004c206662c0798477ba18e8d56e090013c4f14dc01880806d189a1b284001345ab93a34004d11b2840013d063f862e059bbd4a2e610002720b8f23930cdbdf1a4e3a094d9420009f0c90003d604bb56fa73ca1b0626800009e200d0cb062f1beb2a29a3a6ca10004d8648001e7028bed205eea5e9b8e38a400009cb07568b28f7888b562791),
  (0x557d5f616e8c62684753555f696627318,0x68174e27cbc511c137562344a180010e1140e51bcfdc106cd1689a150c53843576e1ccba43788f977edfe52d4ef5cbd4a30c3a0a8224707d0123c43f2c1d8c217c4a0002920796e38ae4929d07081b95e30e80bebe7722cfd355fe75618442c7b2236edc2ca85a802b09c3a1eb3d0d76fc924883404460f27e479fb7a58868038ae8158651e1d0da234010a639c13a27edc83ede26800de375847e6445443014410b86d64073ccd83bae36c25a8a1d96053d801a00172402e00),
  (0x5c793b2791a7f685423538e818517,0x1c08239447f3a09b4a0682243b920d014a2f19ea43404bb466ee59f23400ce8f26929a1c44d0ca0380fb6c282630c53a600002b3a15070e5d30d2d1fe28cf3734bf593580ee3a088f351fa6d97ac2ce2446f02e9547dc8148e8012db3dd82efeeddae2720a0d20cd6eec4b23a0ca5281a51444867241a000040c10d28bc63a90),
  (0x2e34343a4966a8332e5797355d812c388,0xac0ce74f3fce8045046f67326805ce661e26910d990bd8c63a23a3638029cc0195d0e8d00001f2080007c40831c7e493431ca5a137c01ee098e52d09be00f781057cadb0cb4d5538d9d614ab0339a1d073a000078820001e9021514346394b426f803f84c729684df0079c08ab4b4686a112f33149341f1500013441eaec73b365193e0c729684fdf009c8246daf05efa9d01e51dce64d0047551a03952),
  (0x2e1e4ab79daecc8fdf5ce9554c4f6b518,0x3ad942a9af53a3cf3406fc2ae0a3886e43ac81a6394b426f803fa058e52d09be00f540465887c372bc8358e52d09be00fd810000fd815851621f0dcaf21a322a5a137c01f90312000fc81f14690831ded2344468c8a9684df007dc0c48003ee0400009683ca9b242c97eacc6268540003ea040003cd0104d5dbbaca8054a2c729684df007cc0800005258e52d09be00f2c040b574777719bc26e3aa8092af129b4dfe15bca45f06394b42477c029329be0c729684eef8052402375b0147f58dd5357b1d00a9e5286c6faaa9edb1493a13e84fab1e41948e84a03d159fbeb13c544d0000013c4084403a145e7a5dc5a426dbaa3f08e4164391),
  (0xc589bdfa5e1a345ce17197b3e8b47,0x340e9821ca67f00e1812a6750d03a6087299fc0382055a77a340a51e61e0f92680d78a0009b08d366badcb2d0000026420ae02f090a741f35a12f803a41548d6b02009b8e6a1f029379d046a169543853047401fd403a64d0043294acf152a3652959e2a7458d41a31d80039846350d063a3c003884aeae1d1a063a3c003b13c713924d006586c7b632),
  (0xcff338732b4c96b3db4038566b3a3a358,0x340a62800e0c0400070602ab9ec6a9684ff804084f1b67bde2e97a99a00381017c000e0405af0a000a4b9ac7a9684ff8043134d5ba72f8a79d006816fcb5772e6b1ea5a13fe010920ab73fa34373a1e14ca428347140001068128c5f435af280024c200008a82cac76000eb81118be8d06c8a000910b1d2e001d502a64b80566802a96b56249a0d9140012c672a000444163a5c003a606726700acb00663a3420ca48b478bb5a86e0a65218ccd08b39e7418e6f000e6810c170248d03e4b425f0072c08fbaf1df0c9a0131cda0dece96800b5f2f7083f2a87c6112fac11),
  (0xcfd97a846ee77e3e7272827dd4c32e2e8,0x1a0000e8c05cf6354b427fc02020b9ec6a9684ff8041204f73a8347c000e8405cd63d4b427fc021c2e6b1ea5a13fe01038135c563a1a0c76000e7c04000205021461b6c64683a00073a02c72800406045d353982d26818e97000e6c043cc2c3a34c1e5a0000e6405cf6354b427fc0218b9ec6a9684ff8043c10b2b4f4b72c447e0b425f0072e03a50462dbcf405f631185e497d5138d9475ea66800e4c054c5001c980894a0d1d0003910163940020e09188434348299a0038f015418a80105051710868d251d00038d0163940020608e187a126ce00004f18cf00004f120a66800e2c055062a0040412b74015995314007120200038901d73d8d52d09ff008709e2c95311229175e13a7cee740a002df964),
  (0x24a6ce7177bc67096d23370b49d2f9a0fc809,0x1a0c0a956005fd00980d74000e020163b00070100a169e00bf60132a81b4ba2b1d8003bf016851414d32a8358e5000830b58f7780041840002160ba00077a02c72800416058e50008060245115e86800040840002120b5f400102163b000776020001048100008020211175e48d639400218b58f7780043100008382e8001dc80b1ca001038163940021f022e76bc6326839ec6a9684ff8041416b1eef000822d7d0004110001db80b9ec6a9684ff8040a05cf6354b427fc021d02419ef0ab3a9639400212e7b1aa5a13fe010304000212f8001da80b9ac7a9684ff8040605cd63d4b427fc021b0243568b9f16ce740003b3010e75cfa0d3e00076202e6b1ea5a13fe010f05cd63d4b427fc02170277d0c490d0e8001d78086aa1c1b4323431d8003ad01000085820001098107bff54ab49a150001d580816d8523b41ca9274000ea404096a203c5f684741f05a12f803a7011124281c2e66a22f6c5684fe00e940440c0e065ff932831),
  (0x75454b51974b503140464e4d521141448,0x3473d6c4ab78021c225d89bc934721a00ca4bfd86796888d002de7c94572319189a15014d4a9df8f21eca294e1173d6c4abf78029204dcac44c05c1c4ee3a0159e043cdd157638891bbd2880e28afc156c745fd1b293e41a043dde647c26221a0234adcee20fb4c468017740e3dd3ce15289a00d6780e9bd8acf0e2df5f32e0ab4cb005f1ec75801a956005808026600d42d3c017fc02c700),
  (0x522e2d382e584e3a49202266862e33278,0x3e030001490f314c8b319d0061afc38c8857217c79d3a000042410caa1a027894fb24684a31001050470486eab268000022887098985da47d38c658a65508e84314ef00b581585434046c2a3403e1fb4d2728bbc02ca041526e1b3544a538bbc02c604253c0000a492925376599d01e1b2e78c8f31941c1949ce84514b2a0),
  (0x4b10161c2b5cb480a84c4b35292069368,0xf8f8dfdfee7b0ee363a701a1a606b2143068f15214d70d045000023a080002270238d7c0c0004c849400009708000426058dc0146f00229d4d055f3300013c5936f0059a024c84d7aa4be66000268d271001078164dbc016580a5c93cc9a4e4000910847ebbe12d05be20020b021b4de9a00457631f5b2a25d8c7d6ce8089a146826488a9cc6ff8040604b885d340544086cd892),
  (0x693333e85b9b56aeacc2ad572c3838458,0xd16f7312a6f0047102e72ce0b268073ddd681d222b59592b2bf30a8b20dfc01da0a14e641bf803b41429906ee00ed0570480084a4455a1ae54292c5b7f0075822ca835cf5b12ade0085090a4b16dfc01d208bf5cc4868000106125224ab38cd91a39eb6255bc0102139eb62546f004b1205ef37a9052687ba304292c5b7ff00922820004311eb25690287b97ba114254b637ff0094ba2b6255bc0104439d3942d94b8c23724b9e00770ae2973c00ee15c12e7801dc24bd92c48d214962dbf803a8451e341a061f0f0b21a010901bedfe91a00d91367ad7c9a004288560e202622),
  (0x60332e393a344072ba5d876938343a278,0x268b51200046842b6bbafeea4cf02062873fce8139e7412c9a012f82f6248d2d0079820fbd89e6b943052119447400008682182194342280002320ae090010b049538e8d16f7312a6f0045c1264b43950637fe0117044ab0e5549342440004a8551f2dd08b7650506895a152641bdf804984444941372668f8324ade008182267ec5239a5ac0453f8ee5ac9ac0eaba99d1a5b013341d2f7934e8301bc848),
  (0x9c7281a231545435342e7b9c7c19766f8,0x34000119043e7242a2c837fe011681549f19ae4a500008b829200022e08714757c99d159c00022180cc40004c842ebe327895267000088202b702400526620002788a57c64f13a003702e00329c0002230212a7a34f629d04314ff00b5e012dfa74d0351a4147c49511d4955c89aca65fd81665d3a0a82de96a0f3f7c0466065ddf1ceca8c6cdff0008c4087d27c01694026cbfb069a3a75455b890011504c837802d180521d43418751a4a2a2943e50637fe01158116ac3a6800004f12240008f086a827b492),
  (0x422614a642e954c25d1f970ec957ec3989ca9,0xd0b6254f0038411c2107257929a184488d095c8003b85d0003b849e15399265802872c4d0000013c56c4a9e0075081b5f193c3db4fa250d1730e8233a4f622369b0669878a9b6e04db0ea83ee0aae0087402bfbf9289d63335de89a013a3f7e1d8670fda0c3be293b89b43c34ffefe404da10ee60a00172c02180d0001d880a55801796008c0d5b920020a80aa0ac6e00a738015834616e151055c120020980b20de00b8a012e61a00008840800023502000089e02b7120023502b8240041101641bc0170c0298d000044d013152e92151641bff008f8295c90a8b20dff8047c1831bc01786009a95355000047410000098827cd28545906ffc02258092a2a0db6bdcb4ce48545906fff805267000089202f5b93392151641bffe01499880009f0a67242a2c837fe011b05ee5a67242a2c837ffc029892d762d09),
  (0xae50abad54c9d54cad30180b6b81c30d309e9,0x1a00010a173f00021a0b9eb6255bc010d05e8003a205ec4a9e007440b9ede00bf60173dbc017fa0099c66da1a000106100008582b62543c010b05c80039e05cc4a9e0073c0bdcde00bf2017b9bc017f600a8cdb4680004085cfc0008482e7ad8956f0042417a000e6817b12a7801cd02e7b7802fb805cf6f005fc802af14a49341cf5b12ade008382b62543c0107056c4a9e0072c08c2ec6c1765cfc0008282000105040007240ea8677a98a969e7e00040c100008182686367dcc9ce8e4001c502e6254f0038a05ee6f005f88036f5341a3d00070c0bd8953c00e18173dbc017de00d85da090d05b12a7801c10230c2ed048d039507001de08c9c15fe164d00000ed05548ed602973a5ea8b800eb065362d494460f737ffc02929ba67b875baf3a01cf8ac7859e5d4c00084914533c02f08054ca700a808017591eca06c244474f4001ca0bd8953c00e504e7b7802f84015f8347a000e305ec4a9e00718273dbc017be00b8750),
  (0x65b39874d1c8d4713a203947235419922ee49,0x218a8f8058d8020001c8808862a3e0161d0025e12b9fe955118e80000958272000e3c05cc4a9e0071e02e8001c78093e0e608c9aa92d2b9927c7d0009482229f25001c680a8a5ccfbb8c8d4a92000014c4000028c2e649f1f40024e08000053857010800a309f25001c5808000050c15233eee32353a0270143a90172966550ffcf908e80f0d8d91db394a6c73e3da0014c653639f1ed000a4929b16e7c61fb00149253639f1ed000a3091d95bb9ddeb823a0254c3441dd76e529b1cf8f680052507cf8000930894d8e7c7b400298992cadbda856611d00b0c8dc165f92accd0af15a847405a62a449cf6fde01244f0c7dfa90f95238003ae044b5999f6550b08d251263dcdff0084a9288b1ee6ff80425494418f737fc02127b12a7801d50291619c48de5f15c8003a605cc4a9e0074c0bdcde00bfa017b9bc017fe00aecea0),
  (0x69b92bdf4e5fa6b5da77446ed0f67220843f9,0xd7b12a7801d880b98953c00ec407e14002cec01000b1e80119d41af4001d780b900075e0200010e814ab002ce4014ab002c76004414fa1ac8c20012a15c60c4ab1e0095092d2b900075a02e6254f003ad017b9bc0166e00bdcde00b1c8015a7e157246b1cf8da0012615c5cf8312af78024c200004b173cc000930c22e7ad8957bc012617a000eac05ec4a9e0075602e7b7802cd40173dbc0163700266f268a1326b2308004885718312ac780244200004910000244308ad89563c0122172000ea405cc4a9e0075202f737802ccc017b9bc01635002b55179f352c73e368004b15c5cf8312af780258800012973cc00096308b9eb6255ef004b17a000e9c05ec4a9e0074e02e7b7802cc40173dbc016330033551da92354eb2308004915c60c4ab1e00922ac22b62558f0049172000e9405cc4a9e0074a02f737802c6200546a66a1914944e4f737fc021102c73e368004a57173e0c4abde0094b9e60004a61173d6c4abde0094bd00074602f6254f003a30173dbc0162f0029eeb604ad269a14f4001d080bd8953c00e8405cf6f00595802e7b7802c5a0062e9dad1a228000092c09e80039f017b12a7801cf80b9ede00b29005cf6f0058ac00bc01f224d5c2695224e7b7f7804f8400009240c5935250b939edffe013e172000e7405cc4a9e0073a02e8001ce8095d951c0cb65360000551575000013a18a000e6c0495698a91273dbf78048e0594b753ea41714ca6c0000ace800004d84b4c548939edfbc0245023c27cc846af33400013213e6a0039701365b075c6776733c454ec1d3ba281ccd169583a748f339),
  (0xd35c606f78515d6b756c793d705f81c78,0x149b9ec6fe0012909b9ec6fc0022c335806dd0b054d637fc79f287406e67772a774428e331e234070017a34f70b0de4de021343608b4208d69254bc7c6cf74616c36c36ccac9d62e770e7697ee7250e876d894e25af094df443405f33782c91a399251ff11a1b045001695acc8b6f11bfc213586d86daf184e4f0d41c5a87081858d07ac06341e3a582b976926943b0c26597f3913bc990f20fc92d0d21d450148e0154e006a5580168600a558016450029b006a55801682008005a0802300dd4152dc00b3f005076f00aaf8015cc068000ecc056c4a9e007660296e0059e802e6e00aae80199d40),
  (0x2231343f1f3258499e77473e504a377c8,0x6b06239d1ad812c311d24d6c1d8ef83e32db630eddadaea653a2a0ce834010acd419d0d38a000008f82e9d9b4cc8d04a3952a0e83b2e5268000013c52a00c013c4000009d0ac998d8b5ae5b6c95006009a21a50a19697df6b8476001f44e86da9b018eb6c2e14491e2bc9adb031c511b24186f445b61858b00135192a98e8170a23feaae4d01373d8df8004685b288d91fa2a422),
  (0x67aabb85f650357b0dd3d579a0437,0xd0294c5405429a6a0000026c20000262083f96d6db7a0000144428cff46499182c0f584cdd9d6c60ecd2125b6ca002009c8e8fa742dd9d00dc0b4d6d819bb335896db6c284a95f32675b600004b10edefa6b6db092f0bb925b6d98d919baf499d64ac297351adc22e7b1bf8004b16156fcfa6b6d9b639c3644c96db66d8f925373fd9),
  (0x8c203caf72383235344f3b373c19575c8,0x1b6e7b1be0010b0400021608404b240c6053ad829651a4bcadb125bb169a849cf636f8004f1849cf636f8004e85b62121293e4b400004d1000013616d85252622d9db0eeece9d0329d1b09f01608934db0b1dc4e165b626a31f2cdb3a6e208010210f0110c9346d883c3489d996b60aed2a3d1a9db0fe3280e13a79d165506b073d8df0008340aa6550d762839ec6f8004160532a8),
  (0x29968924a2b920262f602222153ce26d55089,0x1ad80125925bcfc5b23b8b6c07053aa13269d8208f91d0069749147ae11e626804a1d13a05ffc4145a6c291e69eaf7b2867e1c655e4d88b9ecde0c9c741606b4286c15360d73d8df00082c0b9ec6a55ec0105810e7b1be001064060f0d114000209029503004120400004170158d9400012e184b0000970b9ec6f80040e05cf6352af60081c0873d8df00082a02a9d4d9461373d8dff000a23092800051194e1173d8dff000a22ab9ec6a55ec0102814a818020502094a10f73528c26e7b1a957fb00526124a9418029329c22e7b1a957fb005252a00600a4b9ec6f800406040002030212a00600a6249a00af93a39ec6a55ec0100814a81802010235420a15c4b6dc2580004b182548c010f06008010f042f5e5b059d73d8d9a13ee010d064848380434173d8d8a13ee010d0608483804341008282c12),
  (0x4c38202d787952547b685f29816145668,0xd6000009226088c9792c360a8f617d099d00aa868d00f3d10db26b6dc60fe000f2816c38974ac2ac296db845fc001e302d8703753572edbe746bb0003c2040d67a368d1c56bb0003fc1033d1b4d844c00029434a000026a084fe6d225b0a18000518550d61a13f9e6330a1800050840aeb7f797d7a75381dbf953088c0002b3b0a180005111a99a52e829fa40e000292d8af392adf97ceb6c615285ad6fe4cb6c612a00600a492658c9935e9),
  (0x6c6cc39f8462633d3ca3a527596070248,0xd6c00009382d7600079a022283cd844c00028424a000049410572ad6d800005318c1fc001e480aa0e6b2307fe00124818aa1a1bb708980005116c1cd6422ffc0024702e76397c276e6b2307fe0012e1600001490353903275b708bf8003c30160838603adeb845fc001e080b03b3f1413b618c711f736a99d6c000096209914d6db8c1fc001fb02d87359183ff00095831508a35b6e117f0007e40b61cd6422ffc002520c1d8ab509d6f9426851adb6ba4a19802542131a14d6dead74943300498448b9dad80000511000004884d285b50f891253fb659),
  (0x321ba37179f4dd7508824043ae591398705b9,0x1adb66c000024a0942cd07b965b6cd89500c012304932c51693d4eb9ac845e957ec012b05cd6460f4abf60095826b92a19802560a5403004ac1045283428d735908bff0009482e6b2307fe0012904d70c00129040000948225403004b84939ace9ae6b2117a55fb0049c17359183d2afd8024e09ae4a8660093829500c01270454000095083c206c9735908bff0009282e6b2307fe0012504d70c001250400009282000005252a018024c20f5938b99d55cd6424f4abf6009182db64950cc0123044253d5b76ca534ab018029329c229578300525cd6426ffc002420b6d98c001210452a9eadbb674db7359183ff000970b9ac8c1e957ec012e10e6b2307fe0012e816aba9d26e34b6db9ac8c1ff8004a85cd6460f4abf60095087359183ff00096c0d12ea749b8d3a0015a8d735908bff000910b9ac8c1ff8004884d70c00122100002442106639a6b9ac845f2427f700962e6b2307c909fdc02589ae921233804b1921203804b113af07de25ae6b2117fe001245cd6460ffc002489ae18002488000124409261794cecd89784ef0894eb722b5d8001e780825ac28),
  (0xa86c341529118808baa46aa459591f99ec79,0x1a0c00d01ac01a02780681e035aec000f0a010a0502c0d6bf0003c1804049835afc000f020104c3611c00024424ae280007fe0310a1f054ac6c22d76c0012c5ae1800258800012505aec000ff405ae180024f02d7254330049e046b8600093a02674ca6c23800049100002488000123040003fb01000024d029500c0126810000049b0150c8b508b5db0004a5ae1800252000048416bb0003f9016b8600092c0b5c950cc0125810d70c001264066a85eeef2b5d8001fb80b61170aa3400009508000123814a8060091c08000024a80adaab4dd40000930b5d8001f980b609f98e44bd6dcd6460f4abf60090c09a5403004860400002520942af98c4edb9ac8c1ff80048204c0000904089500c012704930ef3df59),
  (0x311a868663898484471d08c46361b0d4eb479,0x26800c01490dda9c5a37d5b11a4f00002942000a82439b64e08b40b37863c2d234095006009e3a870a1e2049e4d00266018026886ccc73b0e291114cc03004e4a6331cec38a444740029082f30b9444d00233bc8e2002ac45a451fefe120498e88ec3a00d00ec3a01a00d2851df6406802550a3bec81a02d85925c520f72a3c4008c86898f92ad7862c988454c5f805cc14c5f805cbd4c5f805cb94c5f805c98b300b94316e0172762dc02e4818698f05e73d710),
  (0x32198a874850d47e41269484421178dd02689,0x34dd1600045840eac519efad234dba2c00089082f3c523f6fe4d36d50276bb6decbd6e22db94f000029204b4653e9d1da2531a464e0008cce327000465191800232e8c9c001196c64e0008c80e6ecb2b932b818b40186f7355521a00f9910120297234025533033175089ad980bdddf98f4d4e62db00db484d606a72c8d47403b6540d09bc6d0680fd74d2890d650252fdeb191b280002442f95000122102be081e99a4d012a00600a22a867f41ab1df2),
  (0x62a2e204d12098b455198d844261d910924b9,0x35504260e0115054e7c109e38045410a821307008f828d9251a4a00008982e7b000226080000474119253670000278c678000278aa084c1c02220a9cf8213c70088821504260e011b05201a6b9e0c000ace80b1470126336f4933ad82684ba6839e180014455010916225d40c000a4806cd9e2dc99d0006fbba7e65b008e87b285ace8ca2e6a1a181a733469b0235ffcb5c64d6cd80679c83a0bd2db6c6252c2efd4b27ce9cf600046869403150),
  (0x1baf684502711c886a2f14c9839230e8282c9,0x6801a662f6d7a4d525128c1c1c0288a9288ca0e0e01444a812f060cae24f97a9289b5d28c3f9c0292f525136ba3287f380524f9b5d1c001497cdae4aa39802920a660c195c49f3a6c1b0ccd4762e786845b06da58a859b2b75918ec0c17ccc8eb867f51d0ca03da662ebc1a4d0e78c00099080e9830655afbcb400004f100e85d9049fd111d9b1a5d7cf503b0538a63b365ab10a4c325416a3a01bacee7072e4d001b9a8ec540af08a99351d8a815e11d00e0d7140429c70),
  (0x375029292a3f4828354677adac90bbb08,0xd802e0a0075bd33040013c425b7066ea536db7e30729b6dbda7014e8095f6b449ad8333ae18331acb6cd8cc9981f95654e74091b5b403405da2fea1901b182816fa9644ef20682540c0104814853664194ede6620d02600c01038141e1c029050011ebb7e8c551a793886813006008140c618029030016bdf8db1207e291ac46873c60004f1d40c5704a1b95baf64b45da26874c60004d16b27c001ec80807e44c93ad2049b1f321e2e98c0009cd278001eb8080f8d744198df8cfd864e021),
  (0x3154628644395b374f2a36291b2f746f8,0x1a00c542dbf74d004a00002620a80744929d30000159d05431c3d118866122800056612634a6001590ea86692529db0040582f31e2539d05465b72ea7995258d03000a496fe78ad6a9d662e8ba7818a59b6305cb8d5fcc2b3c47402be9ba24d001adb97238cadfcf14ec53a00eea34394326815a68000009d0b1a0c00274224354d896b2a4c10004d85a8952b1fa77ed9),
  (0x181428795db05b6963295c3f35293e478,0xd03ae0d0030d5428248a8d9080012981941400094c082c5122a6ba7080014442b4a192019eba708001490000014900000a30b1a0600146114900cf7412b1a0600142123c03e896b6340c00298b00ab447cc9bf67300c680c002b2c36d2113c948b66c3256a75d384000a1082511e00ca4bd3015808f99254ce600b66f0301a45b3603a253adb0020a72438196cdb6c17a862655f29),
  (0x5864724879a7d0537a5a5f5f63f71a148,0x68002afe82e2e54e4ab9b16002b9ad5dd276e2e220905f8e81f0c00045c1334463904ffa2621a02d7684c7aa9c1511a6507c30001130555da131eaa70544d0f860002220812a00600a22a8a1abc8d0f9d589c5f4c00047844d0018029283d38052de002be9641b4b566defe523a00144df85b473d5e648b0000027230215236b32d6c3e8234b1d0db12a4e1cbed0af2a971341b623ab1d2a3c3348add91686d858c33b97d85ca99a9b1db66db0830ea83f0313d9f1a3173c70074c1cf1c01d21cf0c01d2973c70074a1cf1c01d2784434e08d10c43404580d00c0),
  (0x28c38727225e5d28344b5771315131288,0xd04a0c54dcd1193e1e000278c64f8255e18027888c9f0f000131067af15a000004d14a803004d10000027c2b53537616dc4ea4e8196c929ac0464f878000990aac53cd6342327c3c0004f1b6d3ac274494d93d67600bb498458a74254018027434ab18a68099806009b0b57e8a6dad02660180264200000a23ae4f7c4ec12cab774967404cc03004d1d0dd3125b04b2adbe359d0025a5534),
  (0x1b2c3c2d484c464043ceabcda02415148,0xd0de001adc8028f001a0f405298051801a05a0292600d00006158029c0b300d12a1801c980a60a180d025c300391010d70340970c00e3c04b83696a140b0532c3a86800022c2f8600023302f831bb0008cc083e1800089202268751a0000890800023102c68c00231020000088e0258753400011c5f0c00045e05f06376001178107c3000111404b0ef35f0c0004430100004430104a800c0159d0b1634122340ed0b3a0170d00b8),
  (0x926c649636e9cb5eb6d308256,0x68ab66acce800111fb5a004b4da9a09d2b7f3119d0004408d234da7c89d048751a6300821d4d31804a1f086b4a86899b1fd13b6189075dff22ce619c9d77658b3a600eae3d7e258c0a571ebf13b67e8001a299fa000),
  (0x4226533222fc00343a0a04860212e8cc9c2d9,0x1a35c300049859402c1ce40be7e75a7b11a083dcd97c00122104d73fcc4be82f38ebffc4d041ee6cbe000962353a1873208930a7fe5c217b9ac953f000922f735929fe0012441ae0300056741500f70223060f0ee34e29b3118e0c27169028ac4ae3b04471f62864d5003662d5003660d500365ed500365cd500365a2006c85679005aff20eee23408f00d08807c9c004e0340b034160d01500e90270d71406cc6800012504d794001250413342500e570bb553134000000a508984bba0374da8ec9),
  (0x526d755ab65a36bce9b3646c59b87,0x10e3f2ec7b3a0b0ca3460941dfeb4d0260200278b4b3a3e4c9681301001345b4a921ef67600000139338dff0dfd753ac0ce9863e449ad401c35409596a88000144404b4f05a359d3981b35f787f57ceb00f08f1af0a580ec28fa98d9ce8278fe80d0022feaf320680d62feaf320d02f49cd991790),
  (0x485c464e4fcff64b3915141f639b95328,0xf1e0db4f793a224923a1f000696025e94d37d8721a00153e7d693a08c46801b4723df7eca51289a00d69fc72c2dccda38a11180005674b7012002a88a88807dac004446c365d870bf0248fd21a0068202f9c3400d0405f286801a080be30d003410103086361b4db0222318652e79e4de02ac740000392044181a01e0d00f0d5281771a000024c2b70900126105a952ba8458dcc00244308ad8d76f00122104ac498d6a11637300096308ad8d76f0012c4161cb884bac16859fefc9),
  (0x1c26493c56a98185bbbfc45a484748558,0xd162800d0f4f5d00342a01cc8056d3d7401a9c143d8bc89201a00036501220a517912406ba000d8c04e156ec00363010a80726014f3b3699034f4000f2813e000d84043e962c90ea41af4000f1810000d7c04a29f24816dd790d3d0003c204f80035d0135907ec002260ac000369ac5111a1ac83f6001110400004441000070e0220c55ecf189e2313435907ec0023c2000023c20000e1404ca0bd32647c9c9328b4aeb4745cf422a5322b67174a7ccb1f1bf69fa91c9496b1144f6938922e94669ef2bddccfd23a0023b20b4c28398256e2),
  (0xf142e5ccdcb7c79f4f367e5ee1417,0x1b605ba357ecefda5f2e06f75070a43a0c714b46618e55ef441a01546292c64d96c7537e21a02bed03673059041a2c211ac0273893026d0d3dc26c48c2686c1a76878a1b0b96e8850dec285b0e8876878a1b0b96e8850dec2877d34362114391b62068638201e42772477a20d0c628a6dfeb1c6eb7e21a602a7432b9ca190dc516b0846980a2e9018aab35c2cdd85184d1b072ef9e0fa6d15139f33bd050b6cd81d31ec8578670678fd50bae070e90b81b518004c001a4403f2e0026b000),
  (0x3b802b36313f1f312c991a302e4465368,0xd6daa4a08113a35b6f80c000525f018000a62079aedf313ad82178c24b6c06114c15f19d6db042ede096d9818ab8ea1c069d1b047a9acdb02b81cdacdb051c0e6d9470002020c23800101062800101045861b82468096a1ac0fe0efa091ad81c1df4126b6cc2a9bc25686d96d9894f000029294bb46c6eba75b0f8147f6452),
  (0xe5e33b4d565655243d3b2540509f28298,0x35b6c459052ce8fb00fe17ba306354b3a3fd809228a8ca22355df8dd45b6c419152ce8fb00fa17ba116354b3a3fd8094a0db87957f6f7eda1c7408083e89c60446b040fb436a37388e5135b04dcdd453c34d3de2e2d6c0221cc59ce8b20d0647605218a2f268e85d9b763a020a6781b30a00007fc09e0d00008440861561adf8a0798d6c000096821c54cd0f80c0005115425378a998307d230001545f48400055100000a6209e81bac541147b4e2ec5af899),
  (0x1d0e1225f3e0d4662b260e85d021e0f8c4829,0x1a0000109043fa86a9428a74a9ab4680000930b9e6000498400001230531c3089344880009109509cc363bd594c800096294f000029212b7695f78b4e804e136626148931941d7ab1ce80517f2a48d0000012c4df1517364d0024e101b7f74a91c2036fee9944420213088840425f12100f905ee8d0807c8310080849e22101095920a47b2340000f70461f28340000f5042204d0d6c12bdd4001e609e41afc1235b0e7980012c5e4001e209c5e525e364),
  (0xbb769e3ab67278a9830192458eea7,0x35b6017c6624116d5d49cec5b60273ca6cffc3d351951d1d017c05ebf2b45c626ec5b01cd8ec602246ed63a928bc75820614228dc96f56dc89acc042351ee708d8a11f62db607165f7adc77a84c964fd1d1ab3a3601842616b98f419c3beb88d6602a8ac228a919fb644d6d81842046c54dbc59b4362db60a02102362a6de2cda1b1d0b30068e01a33c06cc28f035e4001f102f750007c40d8a060),
  (0x212e2a597d334e4e5025363748cd8fc28,0x3404529a1a01076a9b246800ed53649a2a228003984f56c1cfeb2a4be03000149114001c42a25b073face80b39d711fd2db6f4673580cdeca5ce76db188eb32e36682511d6ace8d8061c087a4a80d36e13120683bae1b6dda41a01ca9f4944e434e28269e18deae822364200049414a0a0004941356746c0334172871495225d064289ad57282800123049411316b583ae59eb038b00000a4b90800121061250000a6208b7a5cbe5bced686c91),
  (0x138b05c65800e0b84d481147a3b22064b6569,0x34107194e86b028b854246b605170a849a84940002889504a174afa1329461373d8d52ce8ffd80a4a53845cf6354b3a3ff602920000014c423bc2224e9d6607500e68552db6c00000a485d80b7c4d79d6daa09491a806f4de96dc24a0001491092800053120aec05bc2c5ceb6c06d8f9fe1595cb60596492f657423acc18f9fcd30bcb6d80d77602df0fee74ca501a18d52ce8f601ca088ca503431aa59d1ec038c1194a0),
  (0xb533287029347ad6d4471f2f333d381f8,0x19e89a000ed8194e1173d8d52ce8ffd80a22e924a4bc59cc25d9e5e65d3a08e89e825a326a59d1ec038b011d24946ea332ecf2deba9d6c4aca2011a8d6ce8280012c5d0500024421cb648d35b6d08b9ec6a96747fb012c61173d8d52ce8ff60248889849c292db683dd16354b3a3fd8092307ba2c6a96747fb01290f714b72819941dc0010a101442d1a027bba3581eddae8126b6037e3b6332d6c13564e875714ec0b217cf8dc1ce812b4a0),
  (0x17457324843907c268d5984563682e160340cc2fa,0xa7284cdbdaa1ec7f69c3c21d640030a805905bc14db01a6ace8d8061300b1aa59d1ec03ad016354b3a3d8072e0263c0d642b200184402000395010001d580960d000021702d59d1b00c1e016354b3a3d8075202c6a96747b00e4c04b0d18d52ce8f601c8808000e9c0410a18d18d52ce8f601d2808000e3c0400004bc10a053557c4a00028209288a6494b3a3d8071a0324001d180b8ae8fb6f54994e1173d8d52ce8ffd80a6329ba307b1aa59d1ffb014e194e0f7458d52ce8ffd80a6329c22e7b1aa59d1ffb014e1326a59d1ec03a1019a000e2c0653845cf6354b3a3ff6028a09edb352c9d2a740500028892249624a53845cf6354b3a3ff6029294e0f7458d52ce8ffd80a489254a2759d5411d1f5a4b31480000a4b26c92939967599a6409e18cb6057fc37f914eb6c47478292),
  (0x76fda4d4751b1b4ec1829351d9cb7,0x35b0c53b714cf196cd3292ec6700329c26308017bf79d035c300048c1085d946800da6f4d035c30004b8407e63192d802a43ccf62674015d468020d75b4d009c806b112d00125045399778f4fa634e805651a0380807109e35d5d346c38c0358496838080722114959f19),
  (0x383f4454581036325fc6b4e43c76345c8,0x340690647dafa43409374b44ec504468019faf79d6432626b601557b0c57d6615d516d801f3f4bf76a920b5ab8e8e0680001d70210c1a0000754081868e2bc548539b0403a604e18d1ae180024a09ae180025a0b5c300048e04e0201d10269a653400002460aa0000256080001228139b04039e0421916b5c3000484100000a49ae18002520b5c300048604e0201cd02153927274540960201ae64a93089800052400000298d04035cc9d01516e343db2c0da0c00122112b14935319),
  (0x353a20336a898450293633363843411a8,0x6b36063af958cb600f2b94bde0e9d03f2350d1140e3a4d091a69468000970825726fea9953269a440004a844658000278b8ce119bb654b4d28d000126100000268b78ca0069dae76cd9b23b3060983be847407877b649a6023c356839960748c3568399d3013a6c7f0b234c350f0e8a369359817326e02de2f9666148c9b80b78be74132a0),
  (0x6d4e12455e376c9774242a29442d30548,0x34133c61a201e89d75b8e49e5c45b01f2ec89502b585d28e8581a00003bd01642a060d00001dd80b45000085c08c3794000046c10c6b62420004a8644001ff026b42a6b6242000498644001fd0339402022e0d8c0fad5400009109c0403b3013cdb51dc9125471e99d0c951c76645dacd94853ad8e0201d58096351ad867cda234d0a8088e2f12c5020002920bb0a4a5619),
  (0x6f499ab4f32954688963b6f194347,0x3660381fc829d4eb616da001c84021be4e9a301d1f9b224b0291f9b224eb2b61c3a8d9400012211864dd4f4d600004b16c10e23a524b940001244d6247ee5ee67360b6ed70e3a746766268d1b0c731c24d60d88e756758658363bf36d814a7434f0c100f6107e50d071d31e48d012dfd538564),
  (0x564343124a646bd0b8802856612834398,0x6801595bb1cc4581b7bea360bd722803a44ddc6b9ebb66412b60738e81c1a204001e0c0330af986f8a204001e040200008c40cc6b625729c5736080737009c6a54d6cd7060009e26b830004e84d7060009a82e0201cd4026a84dbad800004d1d000009b0800004cc1736080733008d622249db9880009ccc8003e6041f6a7576d029d6d83dfab4d6cd7060009d0820a3e44b6d8da060009b0935d88063b3a04a3be5e9ad80f2fcd9325ad80fb0f342499),
  (0x3e31885a762f2e282b8a86ad391a5e528,0x680000ec601046a1b4a0a2be11a8d000024c2f830001261000002460ce1034d09200012210aa721b2d84a680004b1129e00005252b25375619d0130d965e64497696065d4e812cb3df46803c734f24d1b5f8001e980907c0404141355fa688acb6d7e0007a20241f0101030544bf4d115994680074d00c234003a6805f1a001d3402b1362d564680000438406543400ca8d012444c791c08308d3269d3404e320010214869ca92),
  (0x6c686124539284334b678b41663336418,0x68cd74f8003c280467db6cad9d96cd74f8003c18046b7f3938474e8000100c0400077f008189434c500c4a344a48200090823ee565a6800004f17c0c0004f12410004b84b1188825b34000012a1736080777009e24a8e3a33b03bb59b96ba74482000910ae20cb126b1839b0403b8804f18f007ab2cd62dd4003b7805c0403b7804d30735e9d3b6034d5d2359c439d361886a96efa00fb404a5cfa35b0325da6d126b6c131d743965b603e633394bf5f9),
  (0x4ab565229490e4a49a1b98568bb7e2b8de5a9,0x1ad7060009b82e280007eb0080001104042814d8c98000288aaca366180026a0cc8003f4806600808fc0bf3edbd464c00014900000a4800005085f018000a108d986000998332000fce019802023d034cfb6f740d0e00725a1b74a000027c273608070d80270956e4c6ce1879c0ea5dbda741b30c001361684e0c12c6aad4d7180022e0b9b040385401384ab2e746701437f8177014e0d07c040415012bfc0bb71a6e0dd000f22015bdba001e4402d71800222084a91bfc6742535d8001e3c0200004785886a96efa00f1e013ce40da680000278be060002789aec000f1a0100002342c4354b77d0078d008c0264896e64000268eb5d3e000f16012600808b0a961e8648b3320001394c01011215a9e88da4a7435d8001e1c0261a5c0524),
  (0x44494e549952685f5d2439468bbb85ed8,0x1a003c8cf7d46f8621a0180f233df51be188d009492f8b1ad43a85135500157371c1f8fefb38a900001499530000292013691149d927483a0e3a00ec71c40ea6069ea916b6c0ad1c22d110bfab6e83cd8ec0747c4884521fd38897ed1db046c192b1bef0e72ea858ee280ab006800330c011ec034001982009680a580d6bb0003d680568159000cbf00798147581ad760007ab0080007ab00b200197a0080007f100da0a5834485000085602000389c010a0ae82b461a000022702d718002270200010a404000712802000044301000045b0118),
  (0x3b351b8a9dafc14c484b6c6caa4763518,0x34003162a8326bccb44319621b8474175506814b3a36018d02740c031a0562a0457fa1a052f0018b02000c5811d001808c8272ed58c48d0296746c031204e8180624099400011704345b7fcc9a052f0018702000c381000009909d001808a822ac06e1352db7aa8404989b4be5f9db0225f8bef9dc0511db60393f17df3b61423ad82a2746c033c17b66f82cb949af560a960033419cd5f961790e5ae9191d1c030144582a2746c032c176603975fc008ed81c7aa946652d131d62a5800c705d754ad1de4045b6d8284653858ff2fe31),
  (0x368e88a3f4aa3940b05bb7eee68268b06c3b9,0x1aa5e003130152ce8d8062602b00d18200c44049603452dba00c3c04e781be28c10061a025836100010d05d0c0008682296dd0061602508a1a0296746c0309013a0601848084540ae5b4680a5e003070100060e023a001809709cd323b12680a59d1b00c1404e818060a025400009508a05cb09952f00181808003030100000524e8006024c223a22704e9d7c4a000288ba307b1aa59fe00511541523a36018080ba57e08d17a529be274740c0526537460f6354b3a3ff60293299d1803014994e1173d8d52ce8ffd80a482a7800cf81a557e08d17a740a91d1b00ce81940c78bdbfcb36d82dd915baa0d9e23a0021814491a00c0cccc54b2680276bf04686d2),
  (0x6cabc06521a356363e634567613b3b528,0x3425000009182e100666026aa0534000013c5af140013c400002420b840198809431cd6bc1400159d52f001978080032f0130c81c065e022b12704ce414b7e8032d0140c3d0c9167405913e9a1552f00194808003290130c81c0652022013664b61402000a493cf0f79c99d0036db6480acb3619eafe7253069d0a5e00321010006420206251a0384018f809cacb4d540a89d1b00c74050700a3e254902a5800c6c05391f74c0d9d6d822add486c65b6095b2550c5ea755053a06018a80a82a00),
  (0x2e9e958b272101a648829a4a44a2195ce8789,0xdb003e0d3bdb9eceb93a9e8e8297800c220100061100a49d58e241ae6b1ea59d1fb0107058e3a146020e08098a39f7521a0e6b22a59d1fb010505913a146020a0a1931473eea44a78000144741cd6214b344ffb81030588344ea381030439b61bab472680b58ee6c196c22682ae80064c098e3a146021c2c71a2751c08709eab75bac12cc22a4803c3cf53e762d31d0d5ebc0063c09cd63d4b3a3f6020c2e6b1ea59a27fdc08309a9eb7ab04d7163168000005110356f7ddd3da1654692016bcfa3d402e78071d00133009f83b6792882fa4560270c13ab8e8640030a058200ce40560d0a59d1b00cdc04e818066e021c30d145296746c0335013a06019a80818),
  (0x91481ba578c95082351716cb269518d11ca49,0x1ae6b1ea59d1fb010d81638e8518086c08a59d1b00c66013a06018cc023140002030224146b9ac7a97f8010c8163940021902297800c6201000631008000090827400c0402046481a682ae80063602c7280042e058e3a146021702e10062f009e9d13b24a92304018b402087719b0ce86af5e00317017358f52ff0021302e6b1ea59d1fb01098152dfa00c560135502df96cb40000028881adb6eaa2a692361b7a40487bf3a002befdc20521558dd7edee740a81d1b00c420164a16f4680a8e0030f806570dcfc935501503a36018740330d557265480000a4ca980001490151c0061b00ce464175867404e319057b4b6cd7400303011c200c2e013d605cc1ab6b9db35ebc0060202296fd00615009aab49ba978e711),
  (0x93e327770b264f39809cb1d42b837a7600f69,0xd6be80021a0800041100008682c80067e02000106c04e8018083602c1006530094ebf34991cf6354b0fc00a30b58f7780042c163940021608000425d000cf4058e500083202c71d0a30106405c200ca201374bea8d749ac728004241915abc0067602e7b1aa5fe004170173d8d52ce8fd8082e02a5b740193c027ba6fe835ac7bbc0020e0b5f40010705ebc0067202e6b1ea5fe00415017358f52ce8fd8082a02a5bf401934026dc341036436958e5000828200010505abc0066e02e7b1aa5fe004130173d8d52ce8fd8082602a5b740192c02729dc02a5235ac7bbc002060800012616be8002060bd7800cd405cd63d4bfc0082202e6b1ea59d1fb01044054b7e80324805329147beef26839ac7a96747ec040f01638e8518081e02e7b1aa59d1fb0103c04e8018081e02a59d1b00c8e013a060191c02550324fad024397358f52ff0020680b1ca00103405cf6354bfc0081a020001034054bc006450080032280474000c0524e2f5162c15d808e839ac7a96747ec040b01638e8518081602e7b1aa59d1fb0102c04e80180816020a1da4a62b208b9ac42966a1ff7020480b106a1d47020480a00f5162bac6408e8d7d00040840002042304018fc025c59c095c72346b1eef000862c728004311c200c7a0128abeebe82811341905000822089b16c87c60ab3164140021214b6d21b80c720156560fe44c7e35475cd63d4b3a3f6021f02c71d0a3010f8114b3a36018dc02740c031b80470a81835cd63d4bfc008740b1ca0010e8114bc006350080031a8047400c040a04e70),
  (0x3f1507a302010882402c158bcc75ab41ed8b9,0x6e84000149a400009e2032d512e82c53a0000134401f36aed74a5b6c1633379e6739d00de8890c64d6d807f9bc98e3d2db40759852a2abfe76c07bcc2951514f3a00fcf0024b1a001a2601f9a004d490f669001a2601f96006825e72f20068b02df028f54b92b374c401a000c120152f00197402a59d1b00cba0111c87a1e25e9dc403400181c02000cb6013a060196c024e28e47d207b3b101a000c0a0152f00196402a59d1b00cb20129c2fe7320717b7f881ad7d00040204942159000c06017c158200cae011d67335ebcbb0ad05186106b58f7780043c163940021e0800043174003008058e500083a02c71d0a30107405c200caa01246a27fd64bac85f742f8e10),
  (0xadd13d42332e7c7a6a5964381c2539558,0x3e908000acc66c0008c8319300023209a0061eee6bb3378c0009b0ce4f98001361000013610073c30002926a858120a9d00156ac36324d96c0077b5dc7050473a02e12ec58d48daee38306b9d8c980011a145ec0008d0801c732424dd517b00022c2000008b0959b597cca88c64c00089086a6eb80c9e56994d80011c40ed605b4305cec66c0008a26012994e25d9a960072edd320bdce81b8286800d95ba34ca01197324249a00002642a8038eac4032),
  (0x41527f343c323b272c3b391d355d66bb8,0x340000025c23918e9a1280000254203d1a549502000298a9248000a6200d4ebfd5a99d0063ad14d2e9cc00c7814cdd739d00155a5416cb61847536b43c74e80fb03f68d605c66d624d6c01e70d850965b18142c3614259d00a3506821405b62424351400047c107d9ae9768691a116280008e8217a534af8df26cc40004f8672900013e18a0002360806aabb8a1afcc622),
  (0x3638421e2b7a923f4d373b3039431b2c8,0x34003138617552d0053120613b39d800918a3de413c4740243a8d01ca3b5669ac1800009d0800020d03ac83d2c4097a0c00004d840001058100000a221d7fcf2b3b630438eb5cdf6a740000009e22ae95dc65a0018eb5bf2da76c063c14a1c77ceb0015e2c312698046d99fe40cb6cc67377f1cdfb94e868150d01143c40a8),
  (0x4e2755b1593a4b6a283529264a2e29318,0x1444000105c042936c44d24526b249d7ce20002888540142bad4a860004820651a5800120813e91000149004d538bf275b0073c60004d14ff2c125b6c03c8a477b8ce80000102c0595617d4d02a000081202000026421ef46a921363d227400da6bcd43654c9af350d9d04a118ad340000004f10715cd12d00bfd39a864ceb5877c53a00302242b24),
  (0x5775826e721419161c1b214c6872256d8,0x1a0089a087bde51faa6ba235b1b36637b21f0f8befe149392109adb6db6da17416b9a7c7591311a8b8616f403ad1048e0bad93fcc5ab9943b619c7744c0dd513d399a4cede70e9e00683f80340300d004980d004b81a08c14e0d01c160010108405fb0d78500000445018004041f01d8d9100012681946800093408018b33400946e55a000000a62000083202abc4f3dd),
  (0x212b421e303a95448e7d3a61879f41438,0x680db10d340c40d46096db181cc775f21153a00c45068013ba93a4869c500e57527491a000024a080e6429ee317024a08c25900caa4d001955e87e546f72d073214f718b81210457590a6f7315121847990a7b8c5c09708a881dd7736718262207612f5b6db98e00001261092a6f6eab54684740e6429ee317024422a812d00cd9bf8116000009620e6429ee0c5c0a4a8ad7be4e86c3031d01a0cc85fd752311a3bc857e92ebea51),
  (0x16c7d0c2550a5c382e278b472283592454369,0x343552b8ac19a073214f70c5c09a27331a853dc3d702688e6429ee18b813611cc853dc317026a099d92a72c6830009c800004c8400004cc198cd5d00450aaa68073214f70c5c09a23990a7b862e04f8589eef6b1cc853dc31702723990a7b862e04e8689eef6e80046a682a0c4f6b35496340c00292144f6b375804e352a259b00d1141f9159d0ca18c654d000002642c683000990870d3b58d0180056745769309d04526d80676002b85fdc2a9),
  (0x84710a25c90e285d11daa656b1677,0x6db6db6c8eb93c393a002351a01108d4d0122c4eb403c5b4fe49125430bd9d000ca8d36008c654d00d5b2261eb40000051196d33327300fd769425fb4e8090d436258079929b100ce8c6980041a05a14046d741a0c8180041604049910458c868320600104810277b404a81c8),
  (0x99a27d42cb6fb0d491ba2a0bd4337,0x340540f7875e5eb6d18a8040014907b2c9374df939d147436026b1b8816068a516d8122fa6e326f80e06b8e800e1a048a30ad18d0114000024e080001208119a2a0095eec95497c06000292000000298d1d92e801be21d6d9833059e5209d00df0aeb7a000001344f16793c276008f812b8ce9b0046aaa6b6d806589ffa),
  (0x4c514c3f9033432dc52b34295c5d53298,0x1a18d180045205214061a064460011381012c528d032230008940816294d0155298ac114d35496340c0029200000a30800005041a08a69ba01ca218cdc4b6c6d1582762ea86cea8f0eeb6ca768527289cc853ddfc5c0aea026e7e00040b0138f82bbc00f3a00218c784b404b3b1751167603972e6d3a031a060014212510c63225aca018005312accec5d41d9ca0180051135350eff2d3a5c3487b29),
  (0x815193704748c5b9374644524d1419218,0xd00002220b1a300088821382b219cae46804a24ded48c8e28b31340000013c5d380380e70524e4e3349d138516340600159d0b71d0dd1d82734b897ac04be721835f391d013effe73d2f78944d03cd4e871202289e6a635d0fa4045105a90f8984b889837179a9d0e240464f3531ae87d20232298a43e2612e2260dc7411b349468fc86801ec8a81de00c111a032a4540ef006089ad818d1e8d3edf23c9316d8c3663e9bdd78aad4741603404981a0e82a60),
  (0x616baa7240353a5254393c40494f293d8,0xd06343000918262808b8e2246b2832418004841021569a89064d0000132184580004c841920c0025c205e5f4a2974a74c00005674d82a34e331b775cf9d982cca4261105111663694506d88e860587bf767949adb6336da777a251be396db19b6c5244c2f3f9808eb0082a1e037b235b002f0b98f96935b0036d4afae61cb6c0124b50c7ba2d423a1ca31c5c070408e45034244647241a31419320d5d990),
  (0x343437445a35f12369a4425d393a21238,0x1476e757b85773a601e9dac8091a6c02763ba5d9346c6a34ca0a107f4b600000288ea602aa3c17393596644942b88d238001010671c000808328e00040418470002020c500020208323918a4cb403174686811428c78b80f5811abc94c123408a1463c5c07a40ca28518f8b8106158202dc993405420f84bcafd52f80c0005241f2d771c7e9dce807adf389449c84e87306e3c7811d00a625068123b7d0),
  (0x368830504e5d96ed6935355e413535478,0x6800ac318a3591079e728a14677e2e053410058704ea7349a17050f5a281a00003d501b852e73f41a00010a81070a2ce7e868c6860012906450bb0eb1234ca1920c0024e0c840075e02229f9a2d30e64d00000990be0600026421920c0024a0c840075a02000027c2dcccdef269693200013c41511d8cca707f1e75df9b66781223acc9a2bfb1e11d064830009508d0891ef12934008eddcce0780e52e4ddda3b9811d019a02edebd268005ed1ee7a33f422),
  (0xbf4945464a527d88989ec78c3a481c4b8,0x2337c14ebc400a4c66f829d788014c5b022f5a0271718288e8c066a890256a5808b605920bf57df01c63a6c0d50dd34c2fa116c08e8c8e20207cd063a628f740807d82bbccd06800040410f541c2e03878043d6f334340000386804e642a0ec5c087094587b9234090800e16019190a83b17021428769088bd934a8242003848064642a0ec5c08309f99a65755281087aa0e1701c1c0317ccf23215077e2e05244c66542b8973a00004310f541c2e03828044ddccf56a1e5a943ced0a47a88ec045f5810f8ab6318e82df50680000ef40459064490),
  (0x52353f45707f73cd862b249b292422428,0x680c0001e280b623160e9a6066d71e6892db0c308e3e02cb33a14e8800ff815c8a0d0780807f40b9f80010181156450d053a11201fb02a83b100201028e6451a2283c0403f205cfc00087825645367000027c319e00009f0829d08900fb81541d88010d04b0e6754e8800fa81d00007d40abab2b06c588a4d431a03731931a036699a744007bc0b1a03000ace80007bc0863406c8326c96bb386911a036399d017730d3556c4a09d84a3692),
  (0x5e353d5353566e2b9070db2f42393c228,0xd83a0800eb6011bbc4692a67402a2fcabbd658c3347b9bb8cf39d6db6db6db46d89af5ca5b6db6db6c34cf9a715ee741ee8100f6c041055eea0d0780807b202e7e00043e055dd434450195dd46c22e7f80012e1845cf637f000970812ceea6aa00004a858d0c00254202c521d5200002932a600005261173fc000930c22e7b1bf800498409ad2f2dd6c0b0e59225aab6c0a58fd5caecec066b6f248fca76c097b6e15617a740b160e8),
  (0x5c6c16703a848c4c47684356695a30478,0x36d8282003bd8046f37bb127421173fc0009220000491000ba84b81dd03c0403ff0173f00021280ab128d514023703a7c93400004cc18cb00004cc1005dd16fe3f4b1a03000ace80003f9016b4a3764b7a34ae760d013a74dbd8f26447600a08abbbe42b418e340600159d1534e9b7b1e3488ad598ac51239d5651db600d3662b14490c9694674c000056740053a6dec78ce239b6cc1a6cc57bb0e829da8e80b003c4ab26b0d8556959ce96df2),
  (0x5b3bd67333d90c70243331cdc231789048459,0x6800040b010000109c04e15ee8100f4a01000080b00971a00010240439f8001094061173fc0009140bc0403d1805cfc00080900973421173fc00090c0800012181540001e84034bcbe2b07422e7f8001208100002410200001496340c002920000f3e0100000a30800005284000029a0d07d0845cff00025e0800012f043285555a0001c2200832eff76d834df3342627bb39855668784e2f77e04051780400246ad0845cff00024a08000125058d03000a50d2800079300846558d018005674000381c015465c1eabccc2409d2a66993db13a159a58339f715a633a00000efa01114bba),
  (0x158cc9a90228f47644130f9188e2c9f961029,0x6b01170a848d6c03cb507ec9adb5412923551e571d2db849400029221250000a62415d833fbc3b9d6d80db256f3a35b96c0b2cf5564318475983256f3994796db01aeec19fde67cecd86c9001bb2028656fa32006970017ae008b807924004d29090c9311006970017aa008b80791c006543903cf7aa201a08c051d950e40f3dea880d000038840156053c70a4531e90991034f051582bdd0201ea4023c0a3d86eaeb6bea9c6ce883400020680873f00021480bc0403d3805cfc00080d008fb07aca3050b589a9f10),
  (0x51171b3a3a82dbd94f273538423f1f298,0x19985224dfa95747bca51d06381a91418340000838208450d6c4aca20572da35b3a0a0004b17414000910872bcd8924d6db422e7b1aa59d1fec04b1845cf6354b3a3fd80922226fc8e7f65b6d07ba2c6a96747fb012460f7458d52ce8ff602521eeb8c8255a9941dc0010a1021827891a04304e923581ebcaa110c9ad80ed841a1aa5ad826aec7607c8bcec0ad60b48e63511d03d6941ac0e6329d0),
  (0x1d8ba2a19130ccd4894214068401e0d870439,0xd004df080dc92a546e101b9254c9ea001fe0c5ea001fe0c1ea001fe0c5cfd000ff05e2001fe0adea001fe0b944714b23419941a08511668688a0516eae48d1ca380004b8412b937c524d59347240002542232c00013c5c67080d3bda5a39470000930800001345bc64fa2ff2f3b66cd91d9830340a0a23a037fbc208549a3023d6bf81176e583a46b5fc08bb73a302743cfc66468c6a1dcf139526b302e6821a8d0a72),
  (0x746e1217171d3b6837905f7b343330318,0x6b604dd347df784e1178c9c95a650ec071642aea08b4d6031ca2f99c3a700687700d0db01a6428c0d58a0000fb810c1b0400084826c180021208106a1b4a0a2b95603a3400009309d1900024c2000009182b00c6493425000048842a9cbb2a81d94e0000962253c0000a4a56eca85b5e9d0135588c31d224c62125245f3a04aa300b091a00df1520a64),
  (0x864e243e31232f5554753b3f352131348,0xd000009e27c540004f1000004a842133ea6800026886d2d4e1b09b09f83b99d0000012c43428d34007afc9f0254afc9f0275b3942056146b63a0a0004a841cf67dd35aac000024c206127744b600001491d0500024420a1ecb5cb3ad9829df90c20cb67a1497673e5c14e098c7b2168de74053aed1ac07abb5a124d6c057e3b4bb2),
  (0x49546485515755605e111918141319478,0x34c0cfc63285c6a2511a065066e5189afbd33389acdaa092897c876a0ab295a459b8c9800029208b83b8f7f4b33830e5b1d660a2c44b64fef282716606a811a54e1c879abf91d60896f16b85524792f226b6022634aa0165c1b8ed3b16d802e81afce1c7bf2ab63a3a300d011c06829606807068070d1140c6894000009709e28d4),
  (0x555e73c444524452414a48501920202d8,0x683d000748225996d39b234395e80039c10bfcbf14ba4d94f0000288aa4a080c97890649e529e00005240000292000014c61130000a620a064bc48324f3ad8051113bc57d045b6d8191e12c62bc15d98eb601442b7608a5116db6064784ae5bcead863ad8246c76c681de4d360739c1c043c8488b7a0718b9ab8fd1dcc76c05d85e9f5c7b702d474cc501a0a66281a06d0f41a07b6c61090),
  (0x48c22d35353c599c51464c50181992948,0xd8163d8af08d739e51941dc001098c1dc0010941cc001096c1dc0010915d5f5a32340f4228a241ac0e72046e590d602540510aa46b603468c3604f26b6d525048a1f7c21f5888b6e1250000a4c24a00014c4105040c52897a90c75b603671516a9f1af0c5b030c67f0a1b09628eb6d81c545aa2307b316cd818e0818a51f6c998eb3540684d50346354b3a3d80768252cedd8065202833d1a0d18d52ce8f601d6094b3b7601938097ccc890),
  (0x5b322029755c23464e93eeec34454e4d8,0x6b64500076408f519eacf19d82b288ad48a74088b4a358103b3fe9adb619052ce8f601d1027a8284392db64500073c08e71a0c2819d48a10541a000041c10bb10c486b6094c5408ce3d09e91ad87414000962e8280012104e5a2c443c9b935b6c422e7b1aa59d1fec04b861173d8d52ce8ff60248a26a08a73ed9822db620f7458d52ce8ff60254307ba2c6a96747fb01293dbe95a986246b31d06a54e2b33c8d607b2d4e230504226b609b76460ea77a64c5ad80e1a0d0a45790951),
  (0x3e24104ec6956054d51916dbc332e8dc82289,0x34c6a96747b00e640400077202d0a1834c6a96747b00edc0400072e02000105810c340850001ca808000ed4058100c820118d000004bc16354b3a3d8076602c6a96747b00e4c054b3b76018fc022954d7ce200029c2ab2f29c582000ec4059052ce8f601c8809ca134ebe7100014a100000a480000508400002942e92200052400001450608003af016414b3a3d8071e02562b15274027e6f092f4253845cf6354b3a3ff60282099152ce8f601d580b7a8cf5bf4ce015944580353af9c40005116ab09f96744b74e1193d8d52ce8ffd80a4b94e1173d8d52ce8ffd80a48519ead4d9d6ab04fcb2925b36e8400014906b19ead099d6cd8acc9e8f658336c8eda710a6a9d027e59192),
  (0x577937212a38341b2634523b312e64e38,0x35b312040025891c035cc96f4d70c001244000092240494115f6766c17633a7194e80aa8da35b0bb73924d0d8475ece0c32d8d46af670619d015451a030eba7a6ea03240357c95200002888d064a08a5b3b303cbb19bd7fa7430721ccbe65875454892d4eba0be82b020192402da17b40698d52ce8f601dd80b1aa59d1ec039b0152cedd8064700b1c5d119640),
  (0x3d47565c592f173b518d8fab7153244a8,0x34043e3d7bd60221a01a85ede8d7cc8a235b040b384314081c8a1c4d3603dcd79ee78e2db0b122db01c1ff6aa569121f73d8e80003a604c0d01bc1a107c100e7813c34528e6d000e681f15871a000009308e2001cb02d70c0012d058a994d00000488551cda001c90200004ac130c8b52c6536bb18002923880071c0b5c30004a413539272740000124435c300049c1300d6525b09080012931c3d10646743282d0a3435c300048841d79f4),
  (0x9420ca65c33214d0653919c946f1a90c904f9,0x49f04039d018be08073a0307c100e7405cf8201ce8094b7a360184a00b5f8001f265cfbf2468c539a7475807a409db04039b0176540d1c4003990129c2d0b241a58a0001cb809a516b19521a114000046411e705f1ba0ee468000097092800008b8218a39a58f7e1134000013c4104c6ad6b754ce18b400004d102aabfaf37275bea3b0e2001c6808b448db63631528b8ec90000962186aad069d6db4c4d1810a615435a41428b64900009482122412f715d1c1a8e80904e49035234cc0d381e4f565726998695d7e6e0a121166661a43acaf54c5ad31),
  (0x3a511a587b418238a08e366d393b43598,0xb1e4cfb8c4858c74296c46c0310c0133541a026a86835f8001fa0d8a8aa69b4688a0d7e0007d8200004a412c01be24d156506abb2a2b1952400002842d703000508428976545633a3616aaf9f90a5b6600007982531cd3a3ac03cc1d70bb06de1ddf343b4182029206bdc70004b842ec1b54e91ce8c16aae984ea5b6ce22001f502da15d836af1e79d1b074f8a857b268d8cb6c80d20d2d8d08bbb1de1f367307cb800094a5d8efabe279),
  (0xf0417a3961403e3b2454523b455357708,0x3e0c000484100000a487c1800094830100080c09f06000240809452dd7067415095aafcbcaf65496b818002920000053156d98c1754e80aadb1fd12b4b03e8c00048844adb64791353a6c629ed8e536da5b698f18e03bf2bcecacba864670f11d005644e8d0404002020892c04a124d04040021c215f98b2ecb600a764e913134e835f8001eb028e4a3407c1800091c0926e7da680f8300012281484a3d92d020e92dfe400486053b1a1d2519),
  (0xbd6d1b44999bad3e4d338a9e1b6dd0c08,0xde800004516bb0003e301531ae3a0eb011451364c78c4f4c8200119910002327760d29201e740b3a86b280003c280419d469921000f0601904002220c820009109f73fad34d921000f02019040023c320800258ac4674096de8000024d0307c80042e04000049501414951dbc6760624eed68a2929d073680072d008537746b608cb815124d6db6c000091408000048d0140e3a8160cb6db6f83000121811f06000245809eab94aee1e9d0098a1ae28f160f900082408705412628d7c1800092821f0600025a0c0400207027c1800090a027bdc634d00002460aa00000958307c80040a04000048301284a2a92),
  (0x5fa1dc2a683d61c4ca2793590a8252c994b79,0x1ad7600078300800078300c60a0001eac020003ae8047a283418500008420370ac080651802d30dbe86800008840b5c60008840800041f01000046a058100ca1004c1ad59235ae0c0013505450000466040003d28041ce818864d464c000144551ae300047410000fec0400004cc173680075500d2b85d11ea1da51935ccc001496b8180029200002360b5d8001fc80b5c18002620b880075300b5c0c00146169aaf07d85df3a15000046416bb0003f7016b830004f84d703000508646abda06bb79525ae300045c10000fd40400004e84000014c44dd9897b78a23acc6c7d85c2bc0b3c88b363659180bfd873ae63a91da6080888313b4c10111046bdc70004ad010aaf5d81f1e5a000023c241e75d1cdfa2025580c44b39686f856231a101ccf1e0bd49e98eb60000097c09afc000fa404000094e0282749db71b49ad87c1800097409b0c000f9c05f06000252809ef2482fc22f96f4000012d8135f8001f2808000128c04a9c9dd48c3311),
  (0x5860a7655c5b6e90667b7472254b68868,0x340462f0b7848269fc816234940080d15503d0c7ce28d13670000278c678000278806d4c79425ac981ad7cf168384f4de4fa98f28c62ebc0843b1eb714acde4b080576187403b9d5340f71d098731e2682a0e11c48ff89cc793802440854973c30002920177ef4c4cdbcf19257600c3a002fb6d3115b885daf885c617ad8159a8127e6acc6556925d2daca1cc073535dad95c96d905345653ce1cd8212047ee5fa5af840296f9128755a029c01a000655802f202acc0370814000ca9004000d770046035aec000f0a010a055a050001d7c0261c0),
  (0x1e0fcb4bb5341c666e2e0dca0311f0f03a229,0x6d810b4ae39bdb4edb01da95c7359a9d1141503a36019502e646a36113a30180970c22e79d1e0c04b84151c0064c0ca6f2fa6aa00004a85cf300025420a81d1b00c88170d8c325480000a4ca98000149844e8c06024c308b9e747830126105470018f033762043275b03c46cc1d97ac5452dba00c581385b70ab8953b296dd00624085b68193053b600b6cc8effa742a0746c030a05c6f1a3580f7864b849ad9b051c35423d96cdb03542b90cf4e800ca8340601950),
  (0x9690686a496d3a36808a98ac5b7d2b428,0x1aa81513a36018c80a0db4563747f0b31820d15240a9600317014e3574a41f27f5011c8bf8eb6c115537dbfa2ce5f83004f16d82567e64d930b0a29e58a2043a8829d0300c4405600d52f0018780a96746c030f0158068c10061a024b01a30401858096068296746c0309013a060184809a1503068297800c1c0400183808e8018082c09ce1a0a59d1b00c1404e818060a021140002090231a0a5e003030100060602000025c27400c040e045029a0a8a5b740180809c1f6dea92e78600052452dba00cf810a9a7013a001d137e4b6deaa14109a5ae59),
  (0x3a35668b9080bdd07634b267474f76588,0xd001abe70739dc84e2f837f54c23a19000c2816080335014fefd06852ce8d8066602740c0333010e171dcc90d145296746c0331013a0601988080b8ee648d09400002460b840197809a996ffcb64d000004f16bc50004f1000009082e10065a0259e114c3696bc1400159d52f001958080032b0130c81c0656022c16e50913cce414b7e803290140ce080a7971c23a0263455a1749a1552f00192808003250130c81c064a02308dc9bb1f96c280400149279fb3cc4840711d0036cd9caf94210459b0cf523ad34c9cf88c74297800c74040018e80817580e0c8d01c200c6c04b33209e8a4),
  (0x6473ad409a50516d9ba0d53036c23bf08,0x680a8e0030c806560c7988ed26aa02a0746c030b8066b6d49928f2a4000052654c0000a480a8e0030a80672e6f76aa91ce809637cae8807116d9ae8006020238401844027a87655b2a874463b6680bb3834ef804d0a3b60073e1345a0686d271d052f00182c02000c16011099506b9ac7a96747ec04141638e85180828201fd9d0d07359152ce8fd808182c89d0a30103050cfece894f0000288e839ac4296689ff702020b10689d470202086331892680b0581a1b2682a030ba89c6549740031e04c71d0a301061638d13a8e04184f343f15a714e82a0381822ef52a4bd7800c58139ac7a96747ec04317358f52cd13fee043138d5c4b831f39),
  (0x8d2c964b8154261b3595181ce4092904746d9,0x1a39ac7a96747ec040501638e8518080a02e7b1aa59d1fb0101404e8018080a020af034681cd6214b348ffb8100c0588348ea38100c05015e069a039ac9296747ec040101648e85180802029bba0d649680e6b10a59a47fdc087c0b10691d47021f0209250e8acb5dffe27453ae6b1ea59d1fb010d81638e8518086c08a59d1b00c5e013a06018bc0228540b4a0d7358f52ff0021902c728004320452f0018b402000c5a011d00301018139bae3e486b9ac7a96747ec042e058e3a146021702296746c0315804e818062b0084500008040885fc0db235cd63d4bfc008540b1ca0010a8114bc006290080031480400004b84e80180878210bf81b64d05460803138042ba9763fd2a4ba0018a80b1ca0010881638e851808440b84018940279a5cb1d740f3a0a809e372d463e5497af0018880b9ac7a97f80106817358f52ce8fd808340a96fd00621009c658ff58ce9d11d000f43757db4811077aafd80901e63a0540e8d8061b00b23ad23ff148),
  (0x56c4e914fd95f4e69c93472873a3734074439,0x6b5f40010581a55856400304806505608032c80475835afa00082408000418400020902c800607008000423013a006021180b040195c02586b58f7780040e058e500081c080004085d000c0a0163940021080b1c7428c042101708032a8048e5146b58f7780040a058e50008140800043174003018058e500083e02c71d0a30107c05c200ca6013bd43724d07358f52ce8fd8083a02c71d0a30107405cf6354b3a3f6020e809d00301074054b3a360194402740c0328805280002520a05b94732cb9ac7a97f80106c058e500083602e7b1aa5fe0041b01000083602a5e0032780400193c0291d100c049c138c771e67553ad7d00043c1f146080326804b3a835ac7bbc0021a0b1ca0010d047080325804d9d4347358f52ce8fd8082a0273d8d52ce8fd8082a0252ce8d80649009d0300c920108a8160768d1cd63d4bfc008260273d8d52ff002098094bc006470080032380474003012e139b03b4d1cd63d4b3a3f60208809cf6354b3a3f602088094b3a360191402740c0322804a800012a10e83a725cd63d4bfc0081e0273d8d52ff002078094bc006430080032180400001493a00180930875e64f8ceaa02a4746c0320806127f8c7865299d1803014994e11638e8f5180a480a9e0031f806953fc63c33a011b613fadaa966d84965a803918b9),
  (0x2931343e391c2a363b4d46504bb59cba8,0x1a02d3bcc48d303e34ef31269b04c61751596cd03c5daae50ad3b00632f9b4a379d01cea0d00dd72c2434004635ff80c8d001d47bb7c6bc9ad800d2590bac4e1a22d0010deedaf38aa0c766607750b07886c819474881708147a7fd090068003078054bc0065f00a96746c032f804472c15eea403400183402000cba013a0601974024960af75203400182c02a5e0032d8054b3a360196c0251045c2658440),
  (0x9699ab364818ca75799bf60cdf397,0x3403b881011612a03b46800140769a6c06c68c5e12de812488e5433b0174ddec6b4e8001a28680a298ca43a34000002460b2994874d15001edff95a4a92f80c0005240071f715c99d000ed9b5eb65b63070b6a959f6a74c1f1a7170934d84c616eed96cd03c5daae445d3b00632f9b440f9),
  (0x304042417d59644150d4a188b18b88828,0x1a01be8c24ac9adb011f38509e0a5bd010b30a6c05b1ced8107985360241e74005524009664380aa48012a0702401a2d00551c009cfea826900d1d0c02a8a00428a7f5413480d0736ce8dffaa2206ec28396e3232c80d5106c10002190307e00043205229d0c02a7e0041885aedb98486ec886ba320004a84a5000011704ac4fe435eed3ba9623401d2900024c2364f923771e280e4fcd13401d2900024433910202260b71f1c4e1604f9f6253c5d112000564d005cf5a9e66a483ecd4e408748a00041e041f1cc44ac202290591ecfc62800106810973d70ba39a6f2c9c58021),
  (0x78cd77cf5aece470712b9abfaa3d7,0x1b003f5942a89153a03e12f2293495d9b0ed5d39d8cb00011a18c300011a1002c73bc24dd630c0004584000008b09dba863cca88c6580008908353764aa0e214ca780008e20775e24883be7633c00045160094cff410c94b005979ab015ce74120143400ad54d1aca008cbcf4724d000013215402c763a9997420000a4d200004f16032d72984bed3a0000268801f37686cba5b6c16333a84bcf9),
  (0x47393a222949245624285362b4bfe24e8,0xd880402260cac5a313b0d84b0f738119d000030501040a340214814d6a02c4cad6ca0019f030b67ff126c7e9da46740da5000cd81558671012725348319d085002350d8c00023e08215e5df091a22c600011d041620c8db0526cc80004f8672a00013e18c0002360806af5c0cc7253942910000acc6780008c831960002320b400a8731050ee8119c0c0004d86728580009b0800009b0803e030001494fa8cd8908f38c740055cebba3afd4bc22),
  (0xb458e1b3f87e4dcdd917660da3277,0x6c0b078ff0403a7a1cfe9a3a00c0680126068012e0d0161461a0000c7c0400008a40d8b018d11400018e80800011381000025208cd01ac40201128185b356800000288c4020111815a7f9b3200013619ca80004d8400ecf3f44e80afb3753200013c672a00013c401aecf3e84e8028f89448cec015b274b21d3a02201008b82ab00a680028a55a),
  (0x231e24312976a5aa6b5a9b86a3734f5f8,0x3400d481468001029a008f6a75a004ad9e34093c9621658ce83a0180748233900e03a412985681a1d0300cf404000738274300ae2801047e6818b20d0e81806760200039413a180570c0083bb7b5cb1e43403b818071826e794a13c6a8c46b280837f07c2e249a51b89a0000264308b00009908073767afe99fcd69c8b41518200ccc046975629971f4249738b1c680c002b23440198808c4d9c2a19068f28626fa38200cbc045b385227fdbbf778a747407d02a4e57272bc922686032c6f653c2ba39d04162),
  (0x3d88cf82447c1cb439318f0563b0e8a0361d9,0x12a600005240228a601009c827f33af7402c54bd4e919780002b3a00000014442da7764c929c684cebe030001445512b1a0600142114a9c899ba94df0d8000a4ca780001494a7800014c6536370c00298894f000028c295b699e93acab1a06001444243606c966c342494dc07674d985c9ae02bc2004c35b3896db0664851c790ce804869cf92d9832dda4809253a006394d003d7d93aa67d93ba012050),
  (0x86cae3451180d8de715bae1087a180a46a899,0x1a1d00601e5808740c03248040007460274300a0440049400011e1000046411cb7f4d00003c901000191c02740300e840400501e00200002789d001808d09d001808b822e4cef253946874780602b319a80002b33a46474780602b3a01d001808a8200008a820784435ccf880602260c921b5f25a740056a4970934013d85d847b2e800c0468400011a105da48eafd3a1d00601fd021d0300c760111950d020d13c1c07ec0a0d13ce031c804e800c04485867c2d1a044e88300fc8189d1300c6e01344e01c08e32d524a449a1a2700e045100e800c0451030bb08565a8700e0464f400c046490fc091c8b4e801c29c8ba86801b509fa340345d8dd4e49b29e000051154019400011081386c66d32),
  (0x5c294c689329bd2e713d14d124a28a2da3069,0xd03990d7b870e04c84575986bcb8566a0eef71a14588a1e6435ee1c3813c4542432f878d476feb4fac19470844d04dc9b612e0de791bf4e1c000004e44d3536b11c7c13d418dc7da50e8018c96103c8bad349e04c613550052b599091b0c14b67f514a16ca4000052467463252862121b10d222f334e1d6c370db4bcb88d7a520e50248e16d831bb318e71f23752603a90579243aae055a00a07c004798034000caa013a060195402b40140e800a601a3a018075a03682bc0684c14ee0601d5808f703400007a2027401807a202770300ea405706874018079e021d0300c9a010001d3809d0c028150013174541c340000f340400064b009d00c03a5010014098009d00180888274006023609d47a8),
  (0x971c2e4e2d39802d4d2c3b1e3060388e8,0x3990d7b870e04e4c3990d7b870e04e8689ee3ee80046a68150a4f6b354952c0300292289ed66eb009c68824b360162283eae33a1663b80a114005463b80a1140040ca9a054527b45aa4a960180149289ed16eb0138d0dc96db00b1141f5499d0057a834009d9284243401518380a0dc005ac9421234a500e564a109340000136101cc86bdc387026c2354317fb2),
  (0x2695c963f2a220a45d25918822d8fa184aa19,0x68096ce50fc3ee0b338b403c446f1efa881d2db4888c67e9338decefd7b1d004e2ce54a01111a6c011f5adaf8fde25289a6c02a71701433800bacfd18c591da61c5a2dc0d102474768f6ac8e01e1effb389de8b8579b347429618010381385030680a8060040a041261a02a018010181098d0d54ae2a86681cc86bdc387026c27321af70e1c09a273214b6bdc3b7026887321af70e1c09a826764a9ca9603002720000132100001330663357401141f29a07321af70e1c09a20e6435ee1c3813e1527b8fa),
  (0x238620803d1cc441fc3611e4d0f06f0e4400a835a,0xd52c0180159a18ee02891001668f14b2e2a6863b80a23c00751589df95b9d0012f50d01c508558a62346852800004941000025e08a626824d15004af739ab5232a4be0300014900000014c68d39ab5233a00755e08dc296d983285fec702e379aa45c050fe002a9c5c050fe002a945c050fe002a845c050fe002a7c5c050fe002a745c050fe002a6c5c050fe002a445c050fe002a8a80a1fc005468b80a1fc00641ceb3d3e3e62197b169b0046cc804d3269b00a9c5c050f6002f814459152d00302b98e67fcec055a3388686088e801f143091a011198fd6464),
  (0x141921484f5047983848326730392e968,0x342603404981a0682a60d052c18011f07c5030d00a8830023a08258a51a0151060046c10bc53e9a02aa5315421b3a64a92a5806005240000146100000a083410d9d3274039461b136ccb6da615828f14b307a7547c5ef4abf9d9b9f80010d81328f8bde75b73a0030d899b65a025a3c52cbb29d9a0c5abe4e740598ee02893001518ee02893001186c4c8b2),
  (0x4f2138733d7e5b3535b1a42e36383e508,0x3439a63c380e0811cea0684c57e8343142a6144324340000444152c18011104461443246804a247ba98859340000013c5d380380e70536c6b7d9d2a5803002b3a1bb1dcc9ef7269d0ba4685b11d011fb10b1952681e6d743c101144f36b94b87b2022882d9ffba9ba9cbcdae8782023279b5ca5c3d9011914ccffdd4dd4e74131f97c990d003d63f2f932358c30cf7e27a934032504a3d3f972cc031a4347f500c5db31),
  (0x44272a616baa7242353a5052393c7b408,0x2565b17c158b0ee71d00a6f3f41a04c7464486814b0300246098a031d1912359405480c00908210ab394f032680000990c22c000264202a406004b842f2f7d29ba53a600002b3a6c15167198d6bd87cedb05993dd98c42222cc6cb30b8a11d030b0f74f232935b6c66cb3bbd0d9091cb6d8cd94a21a1595c9011d60104ce2b1e646b6005c1b9d1f5269b0128cf800028b80bed56a2f05372d8048e5b70a32af9),
  (0x2422362a26293a5029f11d69a44359438,0x24abb04767406cbbf4d000be38b636ca8ec716c6d9d300f46aa34d805a35e9a37a81a3d233c96c00002888d48fa2328c9b67d9f3aa691c000808338e00040419470002020c23800101062800101041932fe7765a011950d11434c7c380f5810357977224688a1a63e1c07a4089450d31f87020c2b040826326800556784bcd6a52a5806005254a7410ee6a1ce80010eb7cec09af2),
  (0x4c2a55469727413e4582db5924244b328,0x51d0caa833bdecb02474161235120d0000ef4040aae49b1d486800ab5b81f75ab111079e728a1a677f0e05341005d85c1f3b684313570501ee0680007aa022e14b834000215020e1470d14b03002520c8a1c699528001d7808a9018012704453f50a9a000013217c0c0004c8528001d6808a901801250400004f85a303eb49900009e20a88eb6a3b93a58b369b3a4a944f33a05480c009509b815d34008e88ef592),
  (0x1e1c3aa8332f303452829792aad398438,0xb15fc13a02d429aa92b604ec497d466f835d7c001498cdf06baf800298b6045ecff7c4e8c05684b0112d81655942f33a6c0d0949e25b023a4a4c4533a628f740807d82b4e4d06800070f0083990d83b8702020929c9a1a4600070d0088990d83b87021c286a289e5b2340000850bdb074380e160101e76575bdfbe4d2a460007090088990d83b87020c26a263f0c85188a042f6c1d0e03838044a6f3c4c86c1dfc38149121c9fc64261f18e800010c5ed83a1c070500811c6bc858e71e316a5599394a3786151),
  (0x473d402a5a403e3c667367c67e251ed18,0x35536c14b6dc2769f4ec0ad81a46281ce76c12f8172ff162e740ab642a48d000007860266c456c854935b03309cdd4ca2cb3032d6664665269d0d760007f40ae0d0780807ec0b9f8001008115c341ae860807e40b60ee00087828ec6f283c0403ee05cfc00086825cd9c00009d0c67800027420d7430403ea05b07700042c12dd2b5d8001f3020001f303a5752550d335da86c583e49b160213aec000f6810000f681598ee02953001518ee029530010d8afe89),
  (0x52451c305830384a4a5a7431a482ee3e8,0x9d30000159d00162cb22736d982cd93b723c53a02d4a9ac1b15512635b290003ac8046379daf613a0151094cf25862b4781ff7053adb6db6c58bf3469996db6db628cd0fe24f53a0f740807b203f0abbcfd0683c0403d70173f00021d02ade7e8688a02ab79fa361173fc000970c22e7a97e6004b840968017775935500002542a5818012a1017847f432d2a4000052654c0000a4c22e7f8001261845cf52fcc009308135b17821cfa75b02eccdc9451f2),
  (0x783a463a3a852e66226b6565367224248,0xe010054b006005674a8c7ae5e4cff96f7a8c28979f0474a959ea30a25acd11ce9f170933568c7361aaf8d285e31d0845cff0002488000124401aac9a476908f5cbc99ef3a0780807fa02e7e000423015c6a8a011b9a00002660c6580002660802ddabf70152c0180159d35a51a66dbb01a5a00a66c004491a10a999d803b26934d8a76d835463b80a65c004aad58b2d0931a10b45911a106a19),
  (0x2195480634aba9cf2575db562693319139329,0xdb3153a146843b223a299800cb1006c1420900d03a028f60a10480d0000386c014a05588f746c81a582ce0a1ee8100f460112051ee71de020720d000081202e7e000425010f0100f420173f000201c023e7d76712f00443400020380800042301030af7408079f008000402804b4af888a4668c4680004050173f000210808845cff00024102f0100f3a0173f000200c025d08465063886513421173fc000978200004bc10000f3601554bcb62a866bf6adc759ee971422e7f80012d04000096820001e6402000014952c030029200000a3080000528400002920d049afdab71d67ba5c7421173fc000958200004ac10ca19af35bc900d154a45c1600e8148c1274cd80f2d0ab1d6db009030c3092721af6387476d805232b77cb3301f40f07c68784e2f77e04051480400335e6b79201a10e48b421173fc0009082000048410000f1a01598ee029b3001518ee029b30010cd79ade4806842522),
  (0x567b60d031645d3e3d5731363b3b46498,0x1a004ad0803460561e1d1268035c1800278b8200d081566baea32d813001013475f6a757b6b29da4c380dd0435f30e037411b30a037419800809cbaf76595c879d004fea63a32685434c70e0364119faa7eda9628100014911b1e8cfc9d6e758c0619ce8e78f2d80fda677991888e80a31dc053be0022a41a0d0071a56be48680354c84a8191a0068f7b8e6369340133f9a5c4bf96cd00d3a146419ae23b6c36915d8ec0ee3f9),
  (0x233031334c3162461d2854886a8c75738,0x68059f774d02a0414fbbaa4810aa3bc44e802a13ae9392d703000524307da8859d001406bb2196d86b3c0803d140d405135053e2001f255016227b4e81bf503402149fa83404002021e092db741243404002021a0aa307014fd800da5edd1b2340941a1006ac09d7657c85d3e4d0000013c41c1006a409dbee3bc6c64d0629a21ad08034e04a90dc318c2b7228ce41c1006940d1277703c50f02451),
  (0x6f4d7b75984e5431c15e5e98393b52288,0x340e800c04741d154802a31001586801e201808d824d24a3400f100c0464154a2e02a2d001d24a6802a74000c051168401ae80b9492b5c0c001496b8e806180a4b8200d6c05a742a7740a868401ac80a535faa4870401ab809d547ed09d00d51f57c896800005113a0300d4c04e80300f081000046843c434d8f166923a00c03fc102a08b2fb69d0f80c00051154023005a6cbe0d71d03c301496b8e806180a4808d1f2c24a746c01f20ec7ba5b60122c0d3fece74028c770150a80083450d006b3eee8),
  (0x31587a799a4283333d2633363e2e3b7d8,0x3303ed3bd3753ad80d08034080445723e51ad80e08037f016b86000970b5eb7ba6b6540d08037d0100002542a01a924b600000a481c1006f602d70c00126150a0690d9d6d815125b8a200cb6c000001496d241c06ee02976337ba14e8133e479d952db00318278ffb5ce8004c96d1ac0206de428935b0036e243632d80d23a9e4c044a5d82edc726b9d0a851d8bfbc481a00001f3027401807cc09cfc9b45520),
  (0x475176b552246d32234e82c35a412a388,0x681507b80a9c400570d1ae1800242088a0851c69286c86000970a404004bc1435029a0000278c22c00027886c86000950a404004b4168c0da9a00009a20694d6d4762749527eb67436430004b14808009382dc5ee9a000b447a4c953447a4c9d6c070401a440226aaa344a05a00a9740054b1800f48181d9eb4d000009e308b00009e205a00a96c0054b1800f3812f4ade25b01c10068b00ea7fcb1d8cedb00339dac7a07a7401bcc3324d0cc01574e5732),
  (0x232453bee08d50bffdbc3e8d39391d308,0x680151950d00b62b68d6502900551a002362b69a0a8b31dc05516002b401545800a963001eb80b4bc04609525ae06000a48b31dc05512002b401544800a963001ea80d05e02304e80b31dc0550e002b4015438008d394a38cb8200d6e0129d9a9baaa74128b31dc05506002b401541800a963001e780b4c5b029268000013c5ae0c0013c4598ee02a810015a00aa040054b1800f3404d570d00cb635c18002688698e1c06b100b4200d6201d719da97d0ea70044d098b503ab9d02cc770153d800ad0054f60022a18c77b269b03be34fa7b4b0044d9100f12d3a048d40d0095eeaa120),
  (0x233b54408638433b3d38432d3b6e44ae8,0x3402719e869a8a106ff07848d32b00002460837f83c24d6c05449744f9532d8000001495d22e02aa90014b6b84335a75b04d3c4760f4b6d81db01f0c4649ceb060912315da64d60c69beca818a9680f02aad10ffcec366b46fb37f9711d05210a1b646b0608d210a1b64d60c5ce2e02a970013df6129474b6d8047815547cc0e75c638701b1402d31c380d8a01598ee02a93001132a0),
  (0x638036522e396a3b711c252d342a37408,0x6b0d98e080340c011388ee692c7a2900559e0020001e6c0230f883319c000aa2667b6a7414b7a06c03d70157450d6c0c5fc512358042b727064c9ad872040045416c8dc1230aea96d00e326f13b8b9d814b80d0079a0276605586d4988e812ca868c026b2a346c0a5b92e9a0a80100eb125824a3f62a4e9b6036e5efd32db6008ea794d74a9),
  (0x2c14195a8802b85e783c1185234320909a289,0x6808cb00004d10b4357cc95ce3820027251e1abe64eea9464000970c50055da0031400044606300008b834ada6269b352e28d008840cd4b8a34022a0bd1352e3a340268a26a5c68d00950cd4b8a34022d020000476054802aeb0010000f6e0130d5f0253909080012619c971468047206480008f832800044c18cb00004c854686af813a224a5c68d0091085200ab9c0040003d9804e3d8e12680b503b6ab2db1129a971b3402488216eb778e969b9c5c055c200208804040f016d30b4d01c1006888026cca34006bb45e9ac006d0d7b72580a35d2b04046c11a4a6dd1b3b4a0506a1a052e03401f080ac1a8d007edfdf4),
  (0x1e880c690179985679572c224cb954448a3f9,0x6d8068a4338615a7400941435b020a59e31b010a125ad8b46b60414b3c636020c2d944380d3d006d6c5a68a807a56c5aa4be0a59d031b01490144ad8b740121864496cc106b94b3d3b602127fa83b73b5a74e80c034cc011d0c02b010010000f1a01bc145c61a0d485a85041478296802aff00152c6003e5805c8e30d0d000044e0400011981f1400011f8100002268096802afd00152c6003e48053fc1c9234251900025a092c5000118818c00022503cb62a5a21ca9af5268484000958319600009e32400045e065000088c0c658000274319600009c828bc439535ea5a128c8001290400004d18a00022d03180004420400004d8400004dc136276b37e1b9db3041f123fd51f7ce81ab75c3c9ff6e4),
  (0x5a7d5e8323321e292a585861303e69348,0x34d9b0e080358c019b6c13af8296740c6c0524000029200aaf84a4e8620a59df1b0106818958f5b666b818002921c1006ae802d75bc6127400a545d6cc079a8da513a0235a868012d951a344a00b2a34d013200013c52d880fceb2d01320001345aff4641669c3660000272e4f30ca382a1ce9b0245b2b926b6c540e28b65725ae06000a48000052410830d459d6c00a18d9bb2),
  (0x331e4c6581d0c0fe863f0eed31477c7a399d9,0x1a0000045c15a00ad4400499946806b980020780b8200d81004f49cd3401ae9b04040d010bc030a096ba6c10102c0479553d08ce8000011e114151a01944da3be9a0000004c85739380ad14005a2349a4a11180005674d7018002a8aa0125478e59d8b000401012208008e27cbb5a4ca9a61f02176b478594ce500808cc6500808cc8010119241006b7803240159e800a97240d807c9009e500808cc802020ac029715e1c1935f052ce8c6c045c1715ae300045a05a154b1800f070040003c1c01001139c0020f94341b13000456045446003c14018a00022a0be2a59d18d808a822676d32246836260008a408a88c007818031400044c17c54b3a31b01130528e02271800740fcc18c9b29e000051154f8296740c6c0508495f052ce818d80a50d2868401ace00b970977094a529b5d8c001496b818002927c1ae52ce81ed80a62d7030005317c1ae52ce81ed80a30b5c0c0014610e08035940169d5c654dccb9),
  (0x8a9d8a8a922b00ec9e2a0c0e4772d8c066629,0x2620004820653c0000a4cc8000908309e00012219c00009d40ca7800014c528b67b593a042580004b10000139813bd24f094e00004e204279269a50cdd24e02b6b0015ce4e02b6b0010000009bc0a1a69eb49400001178128351a06c180021380bd5181d1c2c04bc184a3c00026b02ba5ce9a0244000491000013481134247d89488000948000099c0ae927015b18009a4a4af133a052de81b00fda0157451a4a010fba069a0000278c22c000278803c47458942230000ace800004420452548409984a3c00027a0a5dad92ff53a6d838fb3049ac03540f2a2cb073020024c2d91aeb7798869),
  (0x1b40972803c1f86c2c45d7160fd9bc4b41039,0x1b600f9df74f94e81c638701b8200b4c70e03704013c1e8303013104f052de831b01310752de375a0006df802460642e87e13813e13a00060288b4cd75dc9dbd0048c0c85d0fc27027422eb343159d000006dd802000ae240075396f17adb90040015c3800e8000051133a8df276012aeff98359d0016087592e80c036cc0123031d744709c09c89b9ad93738380adfc005728380adfc005718380adfc0056f8380adfc0045a20e02b7f00152e03401f29d933ee6f7c9a0001b5e00800adf400424055190e02b7d001242ae81ad7300043b01ec14e80c036b4013a18056f60020001e0e00e90296768c14b20d6b980021c808000439013a0300dab007e14e86015bc800800078280200010ce011c20b4574721b08e00012e1e5714e14f0a00008f40ad0056ee002a58c007a1802d54fac8fc0414c46c2380004a84000095080001250400009140b5c300048a04000049a0400011d815a00add40054b1800f410049c12f84a41974ae268242000486055910001230612c00024c20000277024a9bcdb557a52291603362),
  (0x5942da026123e8b81e0ec72bca65d8c8fc349,0x680000988319600009882052e03401f5020000273025dae030005674e80c037840152ce81b00f9813a00c03e604e86015d780092b2a0739777c0152c6003e2040003e20400575a003a74000602b89c54b43740d7db04911694b7d9e31c380dd9005a638701bb2009e0f4181809a409e0a5bd0636026903a34a53775c01000574a003a734a4b4d7aacc9d00b52a681ae06000a22a9d01806e8802a59d03601e30274018078c09d0c02b9f001115c541a956b8e806180a49d00030149000373c0152c6003c2040003c20400573a00274000c05384e800180a282729827ba00003734016c005736002a9d0003014a13937c9d740601b9600874300ae640040000292000014610cea4749d02a05839f24b62808001491541800f9051ceffc6e19d0000fb6e5e32),
  (0x54506579793735363b3a3982b562988d8,0x1a052de3401ea8090acca1a0400803d3011faca3d1a650296f1a00f44045c3b8724d000004c84100200f3c045bb389d5974000602b3a008aea0010b264a667a74e6ec1ceb44dc9a72951e253847401b5fd22dc64d003b708cad64a5a017194007319ce4b3055e90cf84747c29d00601ff02a4015dd8009bcd740d0a58c007f40a96740d807f40ad0057720027c4558d90681e0401fb0225c3017f81f21a0781007e40aa2f7015da800ac9547c3bc8111a62814b80d007dc0d42a3717d04dcab94c4),
  (0x4e8f887496908f7734cc5d415c59595f8,0xd0000044204e287926a34000011f04000049413a00180928226d71a680e800180a50d2b4200d0f8011c03910974000602b3a008b2e0010850367ccca6c0000aceaa0296030027580bdd2e6831ad3af88a0002b20296030027480bab475a7e5f329b00002b3a052c06004e7017568d0f535e71b3d63001e902d9152da80ea00088e8000b726e5596ca6c0000ac8000024894b1800f8c040003e301142fbaaf2ab4ca40001f08082f6111d7a1e740000116112a4ed1ad8200401ee8092b7988249a00001160c00217e469bb2d68401a070024fbead5ef4ec200401eb80a6df3772bf29),
  (0x6b4dc6838159ace858120c896671720d40a09,0xd460f9296f1801445f128000a23193e0a5bc6005115404519e44ca307c9ae52ce87ed80a4be2d71d05c301498c9f06b94b3a1fb60292d71d00c30149011c5ff0e74e80323f89e8a96602d27e9a1edce80128ed414d00000013c4e8003013c470b335d000180aceb4200d1b8012ac47413a638701a3500221e7466b3a0069a1e9a00a93fab3c95000202924f09fdf259d001a638701a2d0022d34255646d1db4d74d4e8a58c007f602a59d03601fd808e96140d00003f9013a00c03f9015200afd4004dfc03920d18514b1800fdc054b3a06c03f7011c9b9641e90),
  (0x53d5a0c7b56b153a5f354a99a9d5b8c76ab99,0xd0d54b1800fd810000fd8128ad08034c6005214e79a00000268b5ca5ec007e40b5d8001f9026b830004cc16b8e80c3013305c100698400b5c18002670244b854e54b1800fb810000fb8100000988274001809882d08034be00400004ca066798ba0394e8003013e168401a5d002368534035c18002742d71d018602742e08034b6004708b354b1800ff30040003fcc013a00030159d0045d300085621209848a0001597ca3052cf180159d0357e8795b94cfc45000159d02baa8238e669d8888007ce02d8f96127d4cc7e76930e034a2005b298701a51002d8cc380d288016c261c0694400b5f30e034a200443f45609d06b830004d415154b1800fe90040003fa40100117240020aca681552c6003ca040003ca04d080349a0049d3a6a92d7297b001e302d7600078c09c100692c009caa60f24e806a9a0be04a1228000565f28c14b3c6005676327c14b3c60056400002889d0180691c00a96740d80799009d00601e640274300a02a0012621d0477b3b052f6003f4182c6003d90152e03401e5c02ea4ce60f29),
  (0x1e930bccb2ba2132755dafd74fb79eaaedab9,0xd301775afcc33b96c01763301422191218e98f81b26c001292c942400127c0d932000a0f81b26400131f0364c800253e03cbd91c6400374a8015634005169ba0006803e93000803ac580037cc00ad94490006803ac4800242e06c930005618014daf91a40034218015300eb0e0009e16be469001a0028208004e8601410400298075850006482c71833100354bc00604200210802803e8b000a8e00a705fc63763710068a6600301f001378056403e890009eb48dfae153576201a299800c074004000d368013a0300d368016403e87000d779debf74c9eba2035aec000f0c043057e0af40aa40140e40020500a77572f25ce4cb56b38c206b5ca5ec0078202a58c00782020000ff4054b1800f760152ce81b00f76015a00a06e00152c6003c06004936f8ef0902e11c306b3841ad760007fc080007fc080003fb010000f72013a00c03dc805480281a80040003c02004cf5df9ec5b58ebef86469086b5ca5ec007f40a963001fd020000fe4054b1800f6e0152ce81b00f6e015a00a06600152c6003ffc01336d9f75a4836fc0c47486b08),
  (0x22857bbb371fbc92ca24250a17bb7,0x68583403708a1accc325ab1a35b14a2d639d8126b66a0000136115da353ccb6c00001321340ae229575a76d802d6b7c507fceb6c03ab1dfc8296d807e8ce39062a5c475b06095c7964d6db0103563bf8ed2db60ca06ac77f1da7402c7f66834162e4f2434052b019c6468042bc15a512a4),
  (0x89c3b7962e133582c1e9c56c2ec87,0x1b4a00010081029451ae4400049849080043c110bb09e9adc8800091092100086822c46fa496c000025880002220b552d4951fd56760ddad61c9531a115dad61c853ad82abd346b6c09300c30935b6cc1f71dc26b65a05fef9993d38d806614c98aef9d027550d600ceb87d1ac0c7874d649adb222001044ce77e7db0b2db6d98dbadb327db29),
  (0x523a754c80434c3e4156534843132f5d8,0x340000fb0418f26ef9990d14a516ff721d2340000f704000093082c2d521c67c9a00aa6cafe285dc2c4549440012c400000a4d8c4456f9e4f263a0acf9081168369897e20be39090aeb41647401268d6c7247c8d009551574b77622686c15417bbc85ee7de0c5b0c0ad1f86e290d26054740335776bdb207ea889e3f0dc521a1c328e84c0d2850e857ac1b22800040604000021b02b0),
  (0xbdefaa4faf715e5a642e424b7e3754608,0x1af8600022a0800022a0b1ac001fb034a000008840ad84f4d7c18dd80044c1634600113040003f20400004d8418d180047c14f8ace25ac68c002220800022209e8001f702aea5a84f2f90cfa0007d408a96b79cda9f831bb0008d0be180008d0a08001f3022d52d6f390538d1800458400011610a96b79c7a9d022c6f0007bc0892e5d309340940007b4093b865abfb2d022c6f0007ac092ed28893e999104fe5b2e740003ce040837550d6358003ca040ab87d1a07a00078c09ec6f00078c09db190926b004d760507b2da0001fe080afeb5eb2e9d8118000fd05a52fea9e36e9),
  (0x3e434e5675526162824c5715266080c98,0xd0487b11a74344434034b9c3338b9cc46802acb215d5dc189a89a02516d478954198825716340600159d022363b1ab27db1d647408c621b2c1249d2c9b1d9b00421e77fd2e2b18ca768e8ab608bb868bac4f6754a6450898000525b0423e78d9c66be2885658e80ed5cb01fdf27697160647cf1b38b7be78947b1d00c06860a0c981a0001e080b1ac001e08084c1af860002320c8ac6b0007fc08142b561af831bb0008b82c68c0022e080007f40831a300088c0b1ca28),
  (0x58d2be494ce0c18f65ac299791267,0x6831471d1686812808b8cd2469b0000012c5858611fa64d6d812080024889325915d152db660c5d8be25b7cae75b0343bb32646b6c046f0b97aa2935b6c0dd6d7ea64e5b6c193549e3f20aae760f74c007b0b06f1b44921ac60298b5d6c8d3606c2bcb78956935b630c4977ba314d3cb6d86db7b616489c33ee9d51d09482d034092905a0),
  (0xa763064d91e23c7d3545c7f033207,0x34c68c0022a0a8a90e0e86832230008982448e329246832230008882ca904ae01b26818d03000a22a81c2639a2e96c1b19403000a48961c80d4eb7ceb63030eb7edf6c6f2d83025c8bc1e7c711d183243c3c87fa4d1b09bbcdaa877cb630648cc24814846e63a06eca2921ac634c0020420acaab24991acc056f0554022934c301ad05ea279cb6c634c002121c8438c9fdfab9d01b9aa0),
  (0xc3ae702b363547553b5f414d434c4e388,0xd0000117058d060013c4c6980043e0431a0c0027c2c506db58d1800454100001345a00010e810000027426a6f764e3418004d8400004d84084f3306ce80362dfa74d6d8601f9b624b0d065c587f0b3b6cc1b2487cb76eaa74331a600108810c3bdde9adb6c0c9f9b064b0dac6980041a0418a42d3cced9b033ae02d341a74640c0020902ca90aa1a0000207020f30aa3418d300081408b55fd34c000080c0817e59392cc306304cc5a59),
  (0x683e3e4f766c5897a5585f974b7ece7f8,0x19403000a6279e7b06bf685eea3dfc75bb74baec28f6ef4ff8e7b3c0a3a01282f77ca106f4998b6d00000531543ccb24c7bd3562d51d80000144415aba47a1d8b3ac71d9807d5aba47a1ca30b071d94f0000288aa0001f780809abe70e8a4c8145b9530000292d948000fb40435565b1b3902870071d6cd80569b8c776487aee2cdb6068d120a97f3494c012328e00042611c00084c50002120fddd8b224f2358d300080e023828706b45840007c602c81800405013853261a000046c163460011b0610001f080b20600100c04000112814c68c68c002320928000200808115a6a54),
  (0x486c343623293a3c6a3f635e569ab28d8,0x1a0a82e6003cc148751ac00008e229eb9800f1047bfde9ad80b905203258d853928abdece80797750d0289479246b6016bb42fe0c9a6c00736ac0aba59b0a82e6003e59ea1cdb102f7ce82c0a116cf36240d00003c480450a5b41049ca41a000101810300791defe0886878a174efc9dc5129e511a000004b414a260038e8059ec1fc494b5d56e269289800e36010c6818005185940af14757eb3d1b7e45a328060014215756740bdadd13418dd2fb1),
  (0x3a3f467196809a362e2c38543c4e30568,0xd1b05e1385c374b630b71941f7487ce94296e9000f7811e1ab140001118129eb9800f6810c78d0000129040001108118aa7ae6003d6043a8535b000024e0ea2a0b9800f48122e1eeeb7a0000494100000a222a0b9800f3811d8b2249db02f4683185675b02828ac92d011a0c5c99c6d02c99196269db6db67ae6dd8363078f9d8c15d83740c379d334500011e1153741d34c0021b0da4b3338a00022c24dcb22889),
  (0x7caea88d96924924b21aa207a7361128a6729,0x35d052e98011705d052e980112817418d52ef80112812a0b9800f4c048d9651a4a00008a82000088c0b1a300088c096e9000f440472ca6ce00004f18cf00004f17414ba60044c17414ba60044205d06354bbe0044204a82e6003cf0124312d7414ba600444100004441d53d73001e680adf2001e6808c762bbe27a0a5d30023c200008f0a9eb9800f2c056f9000f2c04719f8f099d3a0a5d3002360ba0c6a977c008d82136bbd340aa9eb9800f1c056f9000f1c0463849fc12a4b1a060014953d73001e280adf2001e280947093f82740d8efc8f066598d52cc00765008000eca010571904eed3b600dae1eb9e4f9de563460011e12dd2001fd026eea1a7414ba6004685d06354bbe004684a82e6003f6047cb07b4682220008b092b60f69aa82220008909619a944a9236e8494bb6004710bb1fa583d9),
  (0x425271504c955844534c475755ac70578,0x680150442d7ca6045b1817e72df4f169823a8e802e0ea40045c10a0885af67588b600ef1ecdab6592fc1475b6b4a00eb928b2cf935b609840009a3304001361133675859470c45b66cc62f911d6114ea4263ad80266551bae2089adb00c2bc42d77d4a918b6c05384f2d13d6d05475b604999546e27e226b6cd822b365e47701d462db363294cd9791dc07518c606003be804e81800efa011704800849a4c986df486a9eb9800f5c042966003bd804706c8a70a5ba4003d50118f0),
  (0x40d39ac3c688c9b468199844e3a1c4a254d49,0x1a4bcad800021d020001e4c02a2a465d4d2dca8ca1d3002742b72a32874c009e2da3282600436063284c0079100adca8ca1d300266097a0b5ec4b400004d1000013616c00010c810000f1e0100001310432517b899d83602ecb573be9d5b951943a6004f1346504c00854096e54650e98013a132d9a1a69b07220637656e54650e980139368ca0980108812dca8ca1d30026429c7fea9ccce9b05b951943a6004f13ad947a68d8391030532da51826004160473c3ff9314e86c0b1e74d6c026ddfcf96cb60652aefe7cb675cb54650e98013e172d528c3a6004f862f84c007f202b7048009f0f2adf2001fc8095be2d34e5aa3283a6005085cb54a3074c00a10800023e0adc09001421544aa5c614c008f82037c5ae5aa3483a60053102e8090014c680400149a400023a093cab50c9),
  (0x809e971667632c234e1e5c884a4d24578,0x3519300005084946340c0029c3cb2281a3460000a626a80100147059403000a509567c358d180002888a0040051416500c0028c27a1b5be552ee8e5aa5183a6005041360bb1aae5aa5183a6005384de85a94bb8d80b619993a06a0a3ab61402000a226af4f94dd4f0e2275b6c60001e7c02a9a07f66b6c65b920020380add2001e74025468202751930000511540678adc68c000149009a88f6eb01abe3d68cb00004e5b015d99c289),
  (0xf0d0ce69392ead3c6be12990e55c1c4ad149,0x68396a01a1d4053ee8d01ab748007cf0093c0a1a678890356e480086e026e0a0ddfc6f641a2e090010d4059829fa045e5df486c5f09800f92011704800866020000471016eb024dbcf91ae5aa51874c009982e5aa32874c00998317c26003e3804c563418004cf013c156f9000f8e01176903380031c44d72d528c3a6004c4172d51943a6004c418be13001f140200002620b1a0c00266808000099a02b7048009882b7c8007c5008ae30c386451b18b96a8ca074c00ab0b96a946074c00ab0800023580adc04800ab0b1a03000aceb2a971853002358081566254d5c6de5474168e0454e7e606271db96a9c61d30026c2c73080013616aaa57431dd203684f3a91a3e73001ef402e5aa71874c0099093080013212bab69ca2f1abcd2e58edcb54e30e98013c58e61000278abab537d52de677eb58e800009a2022da3811539f9815dc6720374324364bc5d81891d8cb00004c6046162f84c007b500b1a0c0027d03d0ab7c8007b500973f0f5ad1414c4),
  (0x70748577616b94937974818a441a1a1a8,0x1a360ae0254ddca08d979bfec4509a36c1d5df0c0b85a636ffc2588385e9b6d9d1d1cab54cf385697bca7d32121db094a2b3e559dbdcbd565e9a5b243a04b0eee17812f11adbd8308d250ebc2f1669176d365cde0509a000013c4d84946cccffec4ac7b140aa97385a00002689b04df275f98df4d479c46f2274871b614074f19b8b6344a7663b920ac3a6d87773982fe06fb21dfee0ba709a66d991983b4d8005496d6a4f63d9a42c6db6db95d5346ee4c474484ec0a4a435874439b81c22004c00342d800d0b3003411e00),
  (0x5ed6c3468e1ee05ef11479531f257,0x14764f3282f4eb6c055822986b6c05b00600292b349d64275b0226188704b602a1f425b5a7400009308396535b6cdb2ac112175b6cdb2d8030014959a4e5c93ad802112424b6d9b243ff972f675941cc28d3690800122109cc29a000012c4d84145fed6d210002489aeb18344e66c2a551205f1d3ad856b568),
  (0x390b8763c48a7a2870379a4262d2f904602e9,0xe7a12c3008a82d82b321ad67790474078efdcf32c06a5d729bb3ad3b250f54dc5fd023b1800046862e7a13c3008d0827657f8f56e4d5449000116193d096180458474aef011d74f08a53847c00029329c22e7a13f860149119e000224319bd09e1804484a5577808eba78474233c0004710faf797eed5d8b98b4233c0004511730325ba8e87aa8e2480008c8dfe5aa896b40395c740786f8a26143a63400009682628000025102266800012b04941de2b6342ac14cdf76d8158b6f09),
  (0x17100802d40aaa8d0f663f13ca11d2f1828e9,0x680fb63c4649ad980e2f1cdd8265b301c2594a50ba53af0a0745250d000045a05cf42586011681048eccc246ea22f8a2280008ac0c5e84b0c022b023a3faad84c9a0000268c65800027c31939e84ec3009f0c65800027a08920002290327a12c3008a4084bc233852a94e400004e85cf42461804e8400004ec111400044e062f42586011381272e8eb0e4a9d6573d091860136111400044a062f4258601128124473696ea4d8cb00004c863273d09d8601321124000446064f4258601118126b846b55172d13100013c66f42461804f11574b3060984a484632a680009a22748cbc0001597d8cb29360324463232abb387a1498ea32c00013e112400046c193d09618046c12360e846d3d26ea8cb00004e8449000119064f42586011904bbb8f432c7ca88e800009b088a00022e092cc8412c15311),
  (0x364c544e7a3d30293540401d2da57d318,0x36062eecb0c379d016c060024a0acb328d0a516c060024609d5034d35000009b081f13f64b6111800056400000a22142ffa60259db00553b767f554e800af4dbb590a9c5aec5a74d80b36980c49adb00e2aebf2f465b601c1d931db7353a001ea8d0943868e7a68c92970700278b1cf929684cdf009e2275f125c4b400001345cf42461804d10249c68d33b12f14171029),
  (0x150d868323f34d7af05be3582604f2e8909d9,0x3400608ca24d6044551b28acb6052aa8d9456740020aa381d0d1cf424c3009583628785609a3d39323473d6c424db009482b60300129042d80c0049a0566f8d3a2f97268e7a12618049c1000024e0950000092c089052bb1dbf88b9eb62126d8049415b01800928200000a48b60300124810d54491842440c7454e9212618048c190800123049695d18d260d41bbc314a6b660c005265373d6c42736c029274d6c424db00908335b05800908329ad9830014c6535b3060028c34a634983506ef0c741d35b10936c025c2729ad9830014217d7940a94a2ceb545b6d86cccfe03ca44ecd20ae3a07490930c024c32100024c31e2cde45fbabb516ce9ad8849b6012219ad82c00488458f20669b623ab46e3a0478b36dfc793e1459b2d80c0049100002489a98790334aea3ffe071),
  (0x796e835729663f2f532b24345e5145298,0x1a000014441d3480013704d0f7a1b19e945e84b6180524d84aa2b1ca4a75d124000a63a874d20004cc12c28310975090002889b2b2accc819b807616e14eb74520004e846c1ef011dcc65b1b074b6d0c1d7a75503427d4c951000029225eff07eaf69d00712a7d25229b9cc33ad80cac1190e9ad80b601800990acbcde1496c34000013c44129dc76766cde9650caeef8d368675772a9),
  (0x4714c7e8f734ed8c701cbc8b47b74a48525c9,0x3e448000acba517a126c300acb4385268d49e8890002b2d01ff5f4ab3b6c0739dc33d0ca75f2900013e174a2f42761804f87940e8a4a6be520002742e945e84ec3009d0800009d0c64e7a13b0c027420911075f224000565d28bd093618056763273d0936180564943e7200026c2e94de84ec3009b094d62ced2749d3000015c43e920002642e951e84ec30099092f1a203759d03a547a13b0c02789b04a7c6669d80f39cadcd4bcfce56000272e94e2f427e1804e664000273194dcf427e1804e41a343fb633ae8a400098c08c282474fa6aa4bcb22874d20004c204768407212a48000053100000a50ba2480014c4000028e0874d20004fc129a101c84eaae8920005115143a6900027a09b22404364eff8ec3fe9d000004e41360f588cf8bb2),
  (0xd130b82068cbcb474180c4ae34148cc64249,0x3401260d04a0a2514048b80230d0000023180892024540118d00042acd45ee9212d8601445d124000a228c9cf425b0c0288aa1c560b8545ee92d884b6d80525d15b096002928c9cf5b1096db00a4ad803001490b600c00514158cf3cdd06a2d8030014306261156b40000051116c01800a08234e8e22692041326ee6742500faa3425420000a63aac7413107667186a277f100a75132d46053a660592c3f4cb30aa747674a9d0008403a),
  (0x62c1443b7711ab72f0ea544cb66f7,0x68023c4ef9b67352b1e3abd6744a084eaa34000012c421ed35a6b6920001244665d849eb92db2620004a46cdd2525f0d9d0ca344d1a18af14dc935830aefc862d65b03165d9cf97ed3a2a2800d23959a0068d2b3401a025aae434806809450123a00a4489f845a4440680920246c01418f918f6b6d5440),
  (0x80feae3931201c594e4ab6ca54ad7,0xd016bbb1462ab4221d8ca816fd219063a0000112101440b72dd48d304820011c475ae934f22dc9a6020ad236b1332422cc23c4a62c1065931d0c3a781eba00430d1c5058dd405286954d04e00004d104eecb2225380001390a3bb2c889d00d6d5fe49a0026c74a97995331d2a5e674011ba8369a00088d6e12),
  (0x53f1529aac92b8deca06d55c9edc7,0x1ac67d85c6740ca4a280977005e74703e1c00971534007e7d59ad01ae42684c6460000ace804aaeb106700efec254ae9d000b1c9a68a803ababae09525d05b4ca16c40a48052babae09d002dfedf5ccb0011d97fdd5547e7471509018045c16080af816eaa1a14a115d54680000126142403009308b8f74e49a15013b86cced3294f0000292025aed2c1aaa9),
  (0x4e3f2435282335a9333b29684b82222b8,0xd098400237024be1f26a660b5510ee4cd84b955d084ccf841caae84167402ba1f1e8bae4cd64e80a90a0ac5e4ba0b69942d881497416d3212a16f40a48ae1eac9733ad815dc8f68cb6308553ed7f194e81284477534000004f142401804f1122336a1200300ace8ec5a244ec8480300990800011981010a342c9333a01c16fa68037fc2192),
  (0x370930cc2e914201c8d03b4f6580db1f85515c59a,0xd41ee8ada651f6205117405000288c22e7ada651f6205115407e71a83dd45b4ca3ec40a4ba82800149096a72f813a301e9d55464b60513aaa8c991d1c0fc100313a381f82006074703f0400bce8e07e080171d1c0fc1002d3a381f82005874703f0400ace8e07e080151d1c0fc10023a181f8200528a026c40138fcba8dc98e993ec4689a3ad068b051082b04050900a1e1e330321a000044901000008be028480c022f80b04050700bd4f2778a391a3a0b69945b102650250a000088e0284803009cc0cc292b30b73844d0c4d1d35b4ca2d88131814c20004c60559840022280f2b8a8f17b7cf113b3928ba6b69945b10261029840009840800005250900300a4cc200110c04000029420000145068e8bdbe7889d9c947474d6d328b6204fc14c20004fc198400220809e78f6beeb5bc9f716800009e82d50871fdee207bdb77af23e83945cf32fe77ea81bb1de8728b9e65fcd670be163b038c6f3b673b5cf826ad1),
  (0x1c898ac5c2b8c0ac502c94c9a371e8afb21f9,0x3301cbd10529ff3a52800c6a6b56c0c1014c40300fd475445eb0304052f008a7304939a64000278836c121e3f674cc01d96224b36d800004e4a5048c54d9d6606080a4e0190828f4dd59818202928043dd57897c45000159d0104b6e819c00020e0814348b5174eb66095e9e8e32ccc0cb75f553d94e802a02ae74a4a284b8180537019ca284f03009f6028c9cf5b4c84a9bbd029b80c251425c0c029b80be4e8ada64254dde814dc05d28c10974300a6e020b98948968001294),
  (0x100b8f8659663ab1468c9a890604d1a0829d9,0x343ae650349050f6bba0d840004070174300020380896c67890d042403009060218285b19e246a0f7456d329f6204d85d028001361845cf5b4ca7d881361654c28251404f880290b7f57cb26a0f7456d3212a7de813217410928601321845cf5b4c84a9f7a04c85090060132121200c027102092027bc0140d7b6df5da507ba2b6994fb10278ba05000278c22e7ada653ec409e20000278800004de04d128a027b401097a25857a73f114000565d183d6d3287d88159d83dd35b4ca7d881344e9940009a24c08004da04ed058c0151be08c1ee8ada650fb102a4220f74d6d329f6204e4e9940009ca6040026b02751d50c035cc47401144a2809e70042bba8baea4d04a043cf8e21d8172d0000053101ee0f2d06f1a11cf442401804c604c1014f40322b9064f92c5c4760c1014ec0252422198519bcc74034ed89812fb845ad842401804f41304053700c0c8f03cd46f4c31),
  (0xcd8b56ab97316fe533060dfb89977,0x36c038c3b290d8600e09ceb821d6c612763fbbd3ac91160ad135b6308f519aaa8b9ed820225e2db18e69c50b3c69d52ea4e58bc7400219dce49206a98ce5b134002dc2494f8a44c928ce8b7a0056e6b420177b316ef9f1dbd06a2260a76c3919ca02162843b0611c611de0042b23ac0f33f250e8389015450e82a5c886b1844783f43c976acf35f4468301c50d9906610fac51fe26b318554fda25f4235899ed3f842cc665289fb44be846b133da7f0874380688780),
  (0x3b3d463b275ea3d85935435954956a6f8,0x1adb03678258bd935b6c173713eeaa5b36d083199c99625cecc163339acd739d0b0a50ea1a1af52d5801148138c0c4246b7cad7a96ac0089c080002270268a1c1f152a264d6c00004e85af52d58011281d400011281000004ec102c1c238352d000002720824ca4934efc87e47ceb3338475b3602817a2de3796db7ad93ec44fb0b55e58c76db6cf311c34f7f3cc1475af52d5801190494000119079407fbe10ad49ada61000278b6212817a2deab966cd80000268b526e106f4ebc211),
  (0x8a2d2829442a57542f3f3d2a52565a2e8,0x2116bd4beb0024420000488402a7d2cf5a9d000c13f9c9697af2bf4c89647d39aa74000110811ca6aca343501dc8b4d6c9840009a210aeccf625b6000001390a654afa933ad806faf10935b00fb9f61ad2296cc0a567d86b48a742500c8768d648400096210ead7b8935b242000491078e3aa6b2db6000004a428bb59e21da75b0074c8848),
  (0x168d87a4f2696852322198d7c55358f88f179,0x1a0778e71c90d60737ccbc35235b00e144de095c9adb305c7c4b1d6eb308b0d00cacbe3e4dc35aa3b6c030bf55a87f477446b8e8270de8903410b78297b20dc850449cb9d08521b1800046e0438a49cb9d085236500008d408000235022116bd4beb0024a09e4084b199e4d00d54a8543a2f0844111511d0000051853c24ea58f10831347a4b24150e35474005c4c442583c231466a0000acc2728b5ea5beb002b3b08b5ea5f5801261000024c204051e92c907a83e51),
  (0x434d505555121f2b2c51525a2a373a838,0x1ad83aed907383b88b00e8b32b563cd70f6a3adb366c30e8f684c9dc9adb366d81f1a79026d422db66cc8d792a827e76118e8581a04fb28340c571e5e86825018f2f468484000962092b02ac934242000491098e400532db6000004a429bb59ecdaa7402c737c48d6021bc65352c9acd81cdcf499296d928c28b6f940052a043e4a018097579),
  (0x411e2b518245405a403e1b21313e564a8,0x1b6cd88eed1a54f69d0c730a3431e2324126b7ab6d994385fa0e7ccb600001445bd6c00001421024a937d929db6db024f5171891ceb6ca81b67ce41296c600000292093d45c63af3ad8044ed9f38a0a5b60142db3e71414e836d50d01d1b546a94131f8e4935b06a8786ce3632d8680000288bb285605ea76d81b155d9b215a7b9),
  (0x6be155e392d1090c311d15878343b0fc543d9,0x6ce000090c08000121811193e0b6fa8009909f05b750011a81774a9ca347c16dfd4005663350000566748c9f05b7f500159d8c9f05b7d4004f1000013c56d5000f24040003c9012a1c299aec64f82dbea00268800009a2d6d5000f1c05a058b1c49db00898d04d14ceb1ca7c16dd40045a05b8a9adb54c959ce4460d6dca78000149394f0000298b395b696813ac2a48499692db33124949719675b425400026883847ff12db630552524fa99d6dab32280c74d6dc64f82dbea002689990e182ba4b6cd987c9298a92ceb050147449adb182d849436b2),
  (0x5cbb1fcaaea5abb2f5d2a8eb33f97,0x7207311721c9c6659309673ad8000012613599e70805954b5b000002442000005113617723446e76db604778a2407b164e63a00776bc33b779660433c4bc8005c7931d0061481c91a6c7a0007e2105e541f264d30109aa8d925a96c0523551b24b53a15052b2a0685b54003d3012b2a0d0d85435950d38507c16dd4004720512c96d1b280002450219400008dc0bc3b7a24),
  (0x15bce78433818c5835170d47e6917154ba619,0x1a006e5b0c93509280005117ca305b5ea00288aaf82dba8008a8200008a82078b7198959424a0001497ca305b5ea0029200001498c9f05b5ea00292f82dba8008982000089820a05b8cc4ace9b31a173e3707352db649aa001ef026c265e5df677b9d9b00002342080cbcbcd0c373a00372d7e49a0153487e523226a999747ca74005a978383a5b6c0a55a978383a740000f0812daa001e5c0247ea1a1c501ad4746890800125041f6b20c4934254840009182171c879065a00000121045666ed67d1829),
  (0x3d414629559193cb679c61f88d57f8618,0x35b00243fa9a2cc9a6c008ac2220bd52db6005f5fc3272f6e741dfed0901a3c148a0521567cdcea40d00003cd012daa001f0c0243cfcc27736110680003cb0116140003e08049d52a2da506310d00003c9013e0b6ea0022902b6a8007bf009406939605d70511a004568a84c0ce30829f71c71340000009f092800004ec15238b3db73a71d248a742342dd008cba171ad0bb63183e4b69ea002b2f88a0002b3193e0b69ea002b3a00cbec64a0d9ac91d19a3b6c8a0007fc087a56e573caebd510db60f1d001840b600aaa4e1cf2c5183e4b69ea002b2f88a0002b3193e0b69ea002b3a009363a5a9cc8e94e29a38c08d49b1aefe71836c0ced1),
  (0x3644383a472a32ef292e303f3d1b26298,0x6800e7d2fbeca5b6c0659823393c1f3ac0423cb51a2c9ad809cdd9463296cd80246333a776d39d01c5c6f92358086bce8f24a4e4eb101d20ce3275880e9067093ac40748337c9d6203a4101f1d7ca865a01123ccd0d0324729a1234037f53ca9935b005b9faa89b296c03a567eaa26ca741755068124371a1a091c64048),
  (0x1c0906c342591e0cc90d8e4a45a39950702e9,0xd9866ff61e8429d000512f4d3600b1cd7c84b606a4a8fe40676d80dd708b46f28608ec2380004915422fa8f94f800094be51e000252f943800094c2580004a6126bfa0009480d295167952924f83ac407640c5f075880ec817b60eb101d9020794fe8b0291a1d450352143a42ad1241ba2800040e044855a2486800008d8205156d0ab4491a0000232094a000009182d0ab44934000004d85a95a9f466cb40869dd2f0c1a7610ddb637b9),
  (0x2c3830362e1d5e9772352d2b5e2e45338,0x1ac0b11de02586d90e3f7352b3a336c87c59e9a336d9bf39ec9607213edbab3a01b328d422c00027c3ca0e28686653508b00009d0800009d084a000009a8203ea1d6f5500000a620001e102919d7fa9331040f0903419d80784819cce8007360712cdc26c0002720163d5b2216759b02d809b4d6db36db3b4417f0961a012ae61619),
  (0xaf8de05a7a59533834353d2934555a2f8,0x1a000049c1847000093820000092c08000024580ca75355844c00028424b2800024a081cadd0c8f54994e11f0000a6329e00005319c00012304094f00002942d7b68c993a4a00009082019744a3e494e00009708094f00002843a4a9672b3ae700004a85808f807d392940001261d01a555101b38cd9dfcf42e6d3a3012f00e4f25a300f2aa82ad9d80c6d7fc67cd54e80a8592ca369580e1b6bbd3400004d875603d11c9125eb360001f5025b92a40faceceed6be97a9),
  (0x5a5b63657fa17c764a5a605e4370663b8,0x1ac308ba43b42acfdd9c52268300d5ebddd1871c142b62cc30ac94a208868fade53dba3a5b54003cc10a1ba14d1b6110d095505ac0078822254e1278510fe511a000012c411535d62038e8053a0fc699da5339c4d61340002488474931b14198302ad22c2680004a429892636283306055a4740e5e192b56fbd8b88d60623d1c195247f80419134c0c4942451025db282a058b0339b8a53a86ee7158f0db1d6414000a4e801181a3d0003d70128cf620370c0145c1a3d0003d50120f600370401b86c8a1a141a0b098),
  (0x60952955502e3d3c235b455d483997218,0x686c14b960044e04141bc1096d98da2972c008940d0400112812743d7203674d40100b69ac4c40004d108c75af512d89880009c8523ad7a89d6c0553bfc935b6c0dee5f5ed65b6d81dfd3b354d3a1ca530a341b052d2c00950a6227d926b60d9abd5fa0be2cb668d8000014455502bee4d3b6c6048b08c67f61f3ad80b6cf6697d2db6368a5cb0022c34100045846eb08c67f55f3a0969568),
  (0x1f270dc572b90c9a8746404f6783c194f8509,0x1551bf9a4cf2bf51d542daa001eb808b694004084a92f9c048d0a62db0000029205b379309d87e1d1475b60d2205490d2e23955166db035c7987db27e41f51d53d6b001e78082c1ad855b54003cd0110b0d185360a5cb0023902a82d6003cb011171b2800024102000046e056d5000f24044a59b3800025e0800012f04d82972c008d40aa0b5800f1c0519360a5f2c009e2970ad82972c008cc08000233020d7aa667bb052e580118810000231022b156793a00004a41360a5cb0022f0252a2b29a1b052e580116810357a888bad82972c008ac0e80000014455629849db000013c4010f5effd9),
  (0x3614c7085420e4525e2d0cc8a430f41aa5259,0xd8a04000525400800a624fcd4bdd360b7a8007ee02665ff5b6027e285d19b3a22f82c007e6025bd4003f3010731d0fa8be0b001f880e96f5000fc4041d696149db003688d0a7ace9a80288ed35b1cc40004d10bd49f30632d8e62000272c53293e60c675b1b1bc497926b6cd855d679743f4b6cdb172f9db662fce8001629a6ad528c1cb002842d5aa3283960050862f82c007be02a92adea001ef8085b2c56ad528c1cb00298b56a8ca0e58014c62f82c007ba02000014900000a62b6814005315bd4003dd0114658ba6ad528c1cb00288b56a8ca0e58014462f82c007b602aada050014456f5000f6c0433733a),
  (0xa82ccce63548794ef52d91c9c2f89ca0fe2a9,0x6ad528c0e5801596ad51940e5801596ad538c396004f41366200026c2b680a002b33040013d044aa3e32e8d5aa91872c009d825040004c8680800276085c4ce7dd5aa91872c009c82347b97b793b6ca2960b0026e08caf37776756aa461cb0026a08a080009ca8080026a093899bfba000e2a6b56a9460e5801445ab5465072c00a2215294bee2ad5aa51839600525ab5465072c00a4800000a4ada05001490000028c2a3b8ae88be0b001e2402544846baa0040052437aec9993ad8000042e04bec11c96c036d1cacc9d8ce50425f803c0806538c1097e00f02011736a12ec01e040334249803c0804ef2675ab552538c109f7e01396ad548ce50427df804e4a4d091260139a2e6d4245d804e40b8f9093b1960000988222809450121e8008565342a2500aca),
  (0x4d0e8442f180d87048229acde93523463b8c9,0x6804240300932400800012648010a500b9271e44ed38b95dcc888e81a95e81a00f74f86483403cd92866434004a8ba3af48d00c5fcb5cbbe4d302126ba0cedb4e22d81489ae833b6d388e8c3a781e770011a80a2ffda480d2daa001e9402940a4acf9c0f481a5b4a0020a80aa0a000a9f80117fa63c1fc8345c0a00209808a341880d328017e51a1478e1c44362f82c0079f008b814004110123060034c6007568bb516626311ad5aa51872c009840b56a8ca1cb0026102e5042ba144a280917400563a1670d01f98d44d6ad528c396004fc16ad5194396004fc1000009d0800004fc15b414004fc1000009ec089450122d80083501944b9418e2e2),
  (0x24930ec3a308f89e512f9849848448bdd9139,0x69b060809d5e432b88b6c18987d407c3fc9c4740000218800073c0814ac3ed8e5a4d0014911ef93bca120001cb0209891c95962b73a0000fa109b5bd068f8000f6108985bbc90d00001c5020543a6266468124001c30247355660d6a4d604900070409b73fffb24b96db0069663bcc4a4108ea120c01fc3ca3d0a06ad4e6a13bc01f42b539bb001f423d3b6834083c2c14486b16a7376003c84848600e7040003c842514048fa002cd00a9343a541646b16a73509de00fc400039414241803f10920247b0014240300932c00a133baeeb9a4),
  (0x1088ca224c9898ba9f4639a22ff611dcb25d9,0x68036945340345fad6a1200300ac9076d46a2649514976602016074703d82002f3a381ec100171d1c0f60800b4e8e07b04005090c01c580ace8e07b040044a28092c4004795fd0c5bc86b4292a281a0000f58178a113eaab0320d00007a40800021a0a1206010d044ea109946f21a0424030093e400be40284f197b268a1311a0950903008482424300702026284a280929c00521f06b7a6874104e26842401804f1000083820001df02848030098821240494a00282cc60530d1f937e48a68a1206010504848600ee81000013e16894501251800828a2da640ecafeb258ec3e0003fc142401804e400004e522920fad71b69aa70e5a3a000020208041e1bc321932f8729134a825fb14e3107bf6662c5981085bd6f12408b1385db1),
  (0x3e6cb92a1c2a2a3223245a2a9d303c1c8,0x68000012f04045d9aa8d52e0e78f60051100967af1529e000052494daa5c1cfdec00a48129e000053193d4d4dd000de2a9ea8f154f7400978a91ad00d727d02711eff9008c69d001b4629a00d17cb5aaea4a0001ee090eda8c44ece4a8824b3aa5c1cf0f600564dae0e7ec0079825925440b19d8b925440759e5c04c3254406d9d034a28),
  (0x89e30b77295c376d20ea46ed30c77,0x6c00000a48a92e204ec2260001445500000132103a293c96db850c000292036bd5d062675b6c0a06660996d980a5720460a75b0393e69adb00a8fc84425b61a2493cc30676686ec26a2de9db6cd8b62f96a754f9d000fd46800651fa6b6c06c7643192db18523b218c9d042406011681685087e0a48680428134abf718148),
  (0x84575c5430362978994d47404a51744d8,0x52653c0000a48000012b040a159969d4ce8000012904072de7d6ed2a040012704334c094499d39d145424030092827150e8d06a3b8f1524d001b5b8bceecb5fcee799d3adeacc6c94501285800a43aee26ec9ada1200c0268b31b2480942400506c0f32cdd2db6db36d4ab03ccb374eb6c1b0cbbae0351a4d663052bff5384f2db06d9312489a56c2e7416284a28093fc005231a000002520b944a28093f400450a9a36a80000938217db9a),
  (0x210b8723f3030cd43a173da746b581c4c8639,0x9c83634bfbe70c5a741b5c3f5224d03625c35761596c3623aff3b39069d84700009783e2930a21af28d8470000968200004b41000009440a1201804a20477381849a6a42400c0286098a2b33569996804bcee5661a53f35ef78a59ceca7800014455844c00028424a212018049204094501293800a4650729e8a529a13806014942400c029308a12606014c50900300a62000012381024809494005064e3e6fab3ceb60000122810c4cde599a4c5f2844c000292000014910900c0243023020cf171b23c11d6c062480947c00626f2bf73b8b96db000012610506789e1bc988eaa000004b410247283935ed2),
  (0x5d91593538292f3c4c577e562f2957588,0x361130000a63a80cadd182b5089800051100000a22680000050875ca2489850c00029218469577534ce81b176254d24b03635c7ef32e6740d122a225a234abb4fe6760068c099d971a76116000136165079d535584d80004c84043c603d5261130000a4c26c000278807b944593b09b00009a206fc4ac7496c6f2aef5e59d2502f023a6cd00004f10369684aa712d6c0003c6804e72ac9ea99),
  (0xd58250504d50389d532b3031233123448,0x6800009b0c22c00026c224200048901000013f04000009c40bdeab61118000551566800026420356bd4d5d9a00009e200abdcdd749a200009a2008c5b52449a200009c804e2da90c4e89080012f810385f54a6eacae5034610d520000288d0400028421402000a50e88f68137268200014c586790398b0ce8068959512d86d2aef6199d0017447a2c953447a2c9d0017447a20953447a209d12100024b021a914),
  (0x59685d4e9398756b6a647c49747975608,0xd038e680b5c9a2d4839de268011ccc4b51de0f1e586d78215193312d47783c7961b5e08741211c88820f97ca488d0da1218038ac0102441c0c7f9637941a3e89a1b4243007148026a0353ca5f526feb18a6fc5b6c0daf2ace62f529156612b96c21d8064f703183ffa4042fea300c3a0032249e5f61b295d1cb8d42160a4124f2fb0d94ae8e5c6a10e87c0542430070f802c101430800dc06aa814000a17c0047034f4000fa6011467b101b85002ed8351814f4000fa20120f600370600761a1a0a21203008cd00800023340218da512100024580842898587c),
  (0x21264a3b7531315f3836a96c38515e5a8,0x3409aaea1a50a095d46ca000090c08e522ba9acca80950a2236b3000005240e78600053143ac53113acc0283c8092cc0287af800ce8039094c01c8a00a837b212c022aa80831769d04bca24e097d342326c14be58013c6326c14be58013a11190c1c325a000004d1000013610e4a62d7b3b021dda578f953b28e00012a10380aa024d4a380004984011e1251a6ca51c00024420146c24a34d9),
  (0x4254566b5a132097a09567ab37338d2e8,0x6813bd8eae8781311a603a7eb1113cf9ed3389a6c0ae71ae4d00d9028916db61b6bc8c6901be92a39ef4b1db00631a406fa4ac4370ac740b068514858686c14b960044c16c14b4265e0113051b6b4e894f0000288e80000444142406011104a0003d364d0d82972c008f0b60a5a132f008f0a61e2692680550900300a22257a8455312e786000525cf42430c029273c3000298b8e1ec6d2b3a0021df35ba8ca9255c5e51574e8072000e57005c84a600e570055f35ba0c88aa80896a29),
  (0x323649b91b2729595e9b5256316f494c8,0xd82ebd8077b6741b018338d4b2db6035ea4f846e17bcc9d38c3c4075e03374a30f101d780806fb4a9e2995b9547405650680de2a0d0da5008a8346a50000498405c82ce1699352800024422a0b9cdf08ad29400012c4461392da84f95805243bb4e402a073a94000124403c78e3f996cc00004a4395dadd2e753a1284f751048d08456d4272b00962288e46e5549a601cebbbfd0909222cc03a465412c3c3b731),
  (0x3afd3335aa11207d7dabf42a53317,0x35b01331a6c00020702a50335b350766acd836d79a7f9bb600d9e7089d00337d99ac146fb3375b022c535b601579861d112db00e786000525ca1ee350b3ad8038384bcb2d808ab099f07c0f3a1203cd0d607480f346b60901e69a02a1860b412),
  (0x1a8a4584c58c14ca53311a87050209049abd9,0x96aae99300108e81c14aca8342a15116543458a0000466065a5ba340000252092800040101424300765802e50e18782249a00001270400004f173c60004f1000087c0a121803b2401000009d08141a52eb2d81cf18001345af3245645074f3c60004e4c994c215739d19090c01d8600807f511bd93400f425300760802ac221c69d2d805a8ceb889f9d00000930801fd3ad664d06a0a96110bcea9511689969f52832e7660759188a16d447a6349e00012994f000094cd000094c2780004a4172d4885b52),
  (0x58c5ade6ca58d9ab7de3a56d9abf7,0xd002b96d624d002b7198e196c047452569d674039094c01dda00ab96bf24d00115b8cc42c95708f07c53a014af5520e8d0073cc000930b9de61a1268a80000048855d8e644ca92039e60004b1553e9d5f54eb0109aa8c616e96c04c620b5241f3a013fe1792340089e4ec1a64d005aa8c3afa96804e5ad666e04b9),
  (0x2f9cc3628358b85865a61849e902d25cf0489,0xd1090c01c130020308d6876580a21298038220052b27d780043e7411f1469940eaf8a6800004c85cf18001321058bc5ad2a896d4522762495130667630620346f001035dab0f575337ca16203b28062f942c4076500be503101d94025be50b101d9402a7ca16203b2804562c5b849869189a22156d28008190090df19a0d000020f02161ddd9321a000020d02e2ada500102a012d4ab3a8db91a0941ca85a80464ead366268000013c40e78c0009d0a1c2eaf13d686aca29a21a00001361268c5fd2e072f4471a224d2f9d6d40ccb71),
  (0x333b4365e3eba8ea8d371a8822064c0cc2749,0x4916cc0002130262663f5740b3b708adb94004a4000094ada500108810001c310020001088103cda00d09d048151a0452115b7280097832902a6928000013e12115b7280096832295eb5cf060005656d424ac020902848600e148014240c02090254485a01489db000013616000081c0818fd1544cdb5092b008140a12180384a004047e8a5d67436b6a1256010181604886ce512dada849580402059a03c4ae8967036326495aae8ed3a074a4e9a2ab6a1256010b05090c01c1b00284818042c1128708653a92a4b9e18001495b5092b008482848600e0c8014240c02120800002988a08653a93a1090c01c1700201846b6632c02884a600e0a8014ac9f5e002239),
  (0x6799d563719a445c563f8edae9d8ea8b4cdd9,0xd000010e15b4a0020980ada849580413015b4a0021ac025a65e9a01542400c0288895e9f95264b9e180014973d090c300a49cf0c000a62e38799b24ce8008766343a32a495700f1a5d3a01c8003892005c84a600e2480156634383222a9d4e048a740a0a848180405012b2a0d0b69400403015b5092b00806024b2a1a0c54c2a256d7a34422b6e50012106115b509cac02420a115b728009440cae1d27926aa00000970a1201804b84000049e0661ab104ca9000014995300002922115b72800950c22b6a1395804a8508adb940049a0672320d3433a2115b72800930c22b6a13958049849c632173694a908adb72800aa3aac22b6a13958048850900c02442e7830002b8eab6a1256010b8142430070dc00a1206010b81048c0b9836f5732a422b6a1372b00aca1200300ac8d800070d4008106b49c30d33411),
  (0xbc53ba4c7b4443476f6449575b3fc8ae8,0x1a1cf180013e1e5212030088a400800021608ca699d169c9a0a9289365de6fd57e08a326c14b72c00a4c64d8296e58014c446431aedc6669731d00462153bf71d2e462c3674c60004f1025c1a4acca907c4a3a0342a77658c0c8c44772b58cd2c3c1d4746a0321a7f64a4822684c40004d103e3639bb173b4e629880009c8265c8e9702b38551d6c0368429b1048a626b61b10c5fcb0a59cf06a2db0d884e72c404c54472ce3a28a6417881485834000040c15b4a0020b80ada849580417015b4a0021bc0223c3400008082000082a0284818041501000086d0094aa8),
  (0x5f8478d46063529a6e33362e426030298,0x34541760039d401f146b5a746c65800026e0b8a2db40039cc011dad3a6aa195090c01c8f00272838bf0cc49524000005085cf0c000a10a12180391a00400000a508505f86624e8d5cf0c000a6201b3efa7196c502000288b427e49de5b0a9a04000524f3c2676f3ee74d82df400399c013d094c01c850029651342b2d8539760039940101badffa15ca74001b2899019684f4938ff3353a784c3adc5ce86c0000406044c29a0da1218038f2004090ed8f5b30269d65b93a051d9f648),
  (0x2d2992e763be2963b046463754377a4b8,0x681467874b65591e9e48d3a1b052e58011b05b052d09978046c12ebada689473c3000282088a4240601131801000044c600400020a8088498992d3a8180014e1055ddb3c691b34f5d800e8b0056fa001d16008651e1a0014a175d3a0ff54f84fca6c3a740aa12006014449cbf173ed9466d829765801498cdb052d09b2f00a491b6d98020d4eb1b30246d79ee74a59b632364f4cc83cbce82a057e1f6a32a040005240daa812dab29d0016d748c0ea5b6c66c4a2809bf400522d70d66ac5ce8a82ec0073b80213b0),
  (0x239dca847418c04aa4411a1c2b8983599c9c9,0x9c00023c2a681ae993a0000234214b8c258011a16b5987d34013800045849e0671e4b99a004037f4bafbb4e80f4001ccb002f425300732c00d5f274d0047818e8924955885acc5f0b001d4e00be06003a9c012e0500109111d6e86a9ebb001d4a00a9cbb001d4a0086f541a2db4003a8c0168510edaa0921a2a0bb001d4200b60a5cb0022b02d829684cbc022b02474dd0d61548de516da001d3e008000229028480c0229021a6e86b0aa4d9c00009d0c67800027422a0bb001d3a00b60a5cb0022702d829684cbc0227022ddac6098f72a72ec0074d802b75000e9b00750900180564aeaf3a6f0552bb18469ebb001d3200adf4003a64011cf060005514240e8c5cad25b31e4001cb5002e42530072d4009c0e8c5cad0d531),
  (0x426dbf5895312932352e8dff522576558,0xc3608d2e9301e26e7415250001cf1002a50e2d3a57254973c3000292000014c400073bc008000028c2282d3a57274000039da0040c6d40d8cb60a5c612c0089c09e80039d6005cac926a8d3a0011a5804b2123b9105f4e800234a8fa65a1ba5641577e9d3c5802e5be74000046c12514b8c258011b0794a2a2af29a00002320800009e2297184b002320800009d0a1200c0274200001330561c9eb42700008b82a3d76a44978a5491cce800008982297184b00226088de5e9a013800044412681ae992),
  (0xd6e48e803e9982bea0d75566345932308,0xd8c8c000154558d1800028208a01000506059688003bd401263256323000056763460000a708a010005020452e6ca461fc0089a03156c775328424300743c00b4945013ba80085412dd8d1800028c228040014d0553da275c9db66a4ecb11c3366323000056763460000a62288003bac0179e95bb49000110c063260000a22d276d14e24ead51941cb0028a08b6aa3283960052519300005246a7d5bbad2b6a6ae30d60047e04c55b4a002008092a4d5444000028c2da9ab8c358011e8100000a083ab6940043e04542ab760945013b28008a902393bab6a6ae30d6004720414257d6cda286a70b84edb00000a4b322427ccd96741b30416c25ad9b40cfce549),
  (0x3f0c4344319a89e68b48b2db75ed8d84a88b9,0x1bcc80294f80e6a400200834a001780069398028d6003425c00d0002a6f0012fd401a1950058fd40356da001c0b0020b00a948056080a9ac00515fa80d5b68007024008000e048010000e93801424300749c00b04054d20035fa81a2da500108c0630500054ce003340a5fa835f052e050010840451a0c406b1a002ee7ea1a00008ba02e7b00022e80970280083e02460c006b16002e7ea3473c60004c1010414424060116a801000045aa004000211c0207ea69ab5465072c00a10b56a9460e580142139e1800144555b40a002842848600e8e801250945013c1800a40fd5ab54650425cbc0298b56a946084b978053139e84861805250900300a4ada84815805310001d1b00284801805310920278100140cc6edd356a8ca084b97805116ad528c10972f00a225b50902b00a220003a320050900300a220920277f001789332d424300745c008027a16a4ea3260000a18262850aa5c618c008a20216),
  (0x52b9a1f70ea41a4ac1dbf655eaf07,0x6d47e9e0667402b866aa92d80b52ad7ec59d0ad56d1ad8114196a28c9ad8c5ce75773e96db3664319a21d3efce85d541ac6127550d631d1dc3448d6d9b3211dc3449adb366c4fff8cccb682489f52329db6d8f5d23f20ca64b4a23b6db196af27503bcf8d31d29f01cd58004d38014dba292000),
  (0x708bcdc3da2d2b1b47524f247e3e46548,0x3400020f02419892144dc20f022c3694e2c040020d02819892144dc20d0246c6c238000498508e0001250622001058144cc490a26e1058120f3550000244200002460c040020902819892144dc209022bc552611c000258a11c0002420c440020702899892144dc207022a66fbadb0228a85adb18a38a85ba050ca3508e00012210250ca69f28700012c413714c35a8470000922056d3a02549a8443677960200107060662485137083834128d0000254203a825340000930ea028a59adca0000910b42d5a014c9),
  (0xa55954897020b06738fac6f04dbd7,0x34e4200049104386c9b92e119e80012931490d9372744501dc328d000025c24a03e28f4d000013c59850d9cf25b6cdb4821eee6733b66c132a857fd9e9d602ac728524d660b1e31e465b6c666c8719a1a7487ce87661e8d662c731b24d330badd427d65b6360ceec6abd369d0b4281b10a08beab9b320),
  (0x4c3c484d4e51151a5f9882504f523a468,0x1b6cc51ad49212cd4623ad84d411ffb5dc9ad950da91d3878a845b603e37c1b8fb587f31d6c05701a24938be398b6db078923e20032bc463a0ef0d7141e349795ca32000494130e752a6800009e319600009d0b9080012304c3a4553d4d100001361d728c80012104c3b69e193c8400097098a386c9b13a728c80012a130f8c6d34e420004984c386cf912d9b619c94ddde67611c00025883e02f4),
  (0x7eb6ba46cd17b0768595380e5c377,0x1b6d999047e9e0a6759850d9cf25d100004e4663a468b9e867598ad5ad35b302a8674312d9b051433a189d66c1195cc69ad9851116e25b6662ac68f187675b026751adbe530c8cea6b6c9400004e84c48b9badb6d9aab05b50f49a22d81929fcf8cd25b01929fcceceb6d82388d8b92),
  (0x70a1ebe5b32128ac7b2b1086a201b1bcb64e9,0xd84700009382000049c10000ff404000094c09066248504dc25302166ca780001445525000024a0d288a08572a94e11f0000a4c22600014900000a6308e000123061130000a30c22600014e14228331242989b8538423a669bae11c0002420b6626e192eb000025c2000014c40567e4c275b00002542cc28629adc238000498598562bc0275f38700012217ca1c000488414301d708e00012c59892b15d693a30000248814300d6db608562bac2759850ca3795456624e194d25000013a100001330598714c35b00000a62d5599076805727600001444071fa7ab59),
  (0x41283c3e491f242d3b3b4f40366374a98,0x618c978b173b045e74045b931235b3616690a179935b363b99a688cd2db6643663afe6e9e88e81e98a0d60200cd0d6d878fbc246b63649f0219a64d6c6d7380ca55a5bd6cdb3a58ccf4567de76dab32b3c1dfa84742814ad755240d3e0003c18042bd9ac0a4ae41a7c00078100a20a1c229c7bad6221b08e00012906450000ffc06a1410a96ccb511a2988),
  (0x442d303e48474648594b194b764d84538,0x36c1ab2825f4aeac47405b1c38121a0d531734991adb5660e702c4526b6c364edbfdde34f96d86cee27103aceb11d6db029c26c3bff7935b6c07c4ae26e8c88b7ad9b3485e4a249930e263b0d02bc94443c24e8c75c52c1ac6b9fe0010504a114358d73fc002060800040c132b660e8d0000004884857e491269b6db2c000fd06400804b14ba082b7996000000923a2eafddeba9),
  (0x7897476737346923264062313c1f23358,0xd14a6cb0003d9019002012b05328d4d0000026c26cb0003d701d6400804a41918275b000024c3a36d479276d8a61905501e980892a3b3eceb6c06088d0592db0c5044682c99cb00011705280008240a6d91a6b0202628d6c0329cd35b60d5739d146a4b6c1ca7800014972724a38859d6c2a06a8e596d832d757e2e134eb601aa8d361942e9a6d8167c3a012),
  (0x524f4c3f74834b494c615050c1223e468,0x6802509356f2e3baa5145b6012912c78c6fa2f1c740040ecf6c780ec098a80ecf6c780ec098eb61aec000fc4045d9ed8f01d7f316db63698001f780e9ac4aae859f8e3f51d80a7bb4970ec818ee3ad81d28ff15f398044d6d82407e1b7a62ca62f5b6ab1a930e5d4a2c65eaa8ed823cdcd316be69f038e0d9bcd970b9613597b8ca18001098c30002130400084ba18001090593442c1e34223761415e0d3850000864083c34000044a0422b4538),
  (0x2f2d563e8d5d7bb383614b9d596b9c668,0x3581dc32c1c96c1470cb07275aec000f2a01036551b40da85076b78907483400021302d760007910081c066d6c586221adbc28192a90748a9d81a88d6c61400009340822a90748a9d81a89af894000528400004c20694e2d8a543455686c835238b40000052412babc316e8715851e57248d1c12a1897ebe4d9616246ac4312fd7051c984b3458fc45000159680000143041897eb828e4c2594ec7600b3bbc2aee940deddfa3adb0e56aa144cef31ceeee9948b6c000002942d00000a22135a269dd93891deac76d982c4546aa9ad9462e48dd1),
  (0x486f95ab728d695b292e3a842666391a8,0x36d999884c43bff7c475e4001e302f331242937078c0d868c56ba1c001e1026ba0662485e6e0f0812363594000048416ba1c001fe09ae819892179b83fc1166b635c8331242f3707e8265482ed5b635d8001f6088331242809b852594cceadd6cd720cc490bcdc1f2084424d6d9b5d8001ee08104ed5e09d6db04730a6b6d98717fb5b66ccc82da8dc4eb5d0e000fe16ba0662485e6e0fe1a0946b6a1b4129ada327c1aefc00134439c52cd6db630f96d39c276a76f4),
  (0x888b5d4cb6423e45403a7c292e3a84358,0x6db6d7600078a020001e2808898d06394cedb6daec000f0c040003c3010851a0c6d59d6f835de0008f82db1f039a6b6db6ca92b042556496db6d9066248501370a4a0cc490a026e14c509e2350c33adb6d889bf41b6d96db6d850f505bbd3adb6db0857e836332f5b6d8687a82d8a9c0614cfb00155e75e4001f102799892149b83e204dd543419b807551a6d812658ba6b2a19b10d3f125b6cd7438003d2040000292189e2545833ac33185d47c32),
  (0x3d16c84321f11cc6562d1c56c91a541b47539,0x6b010662485026e13c594d82c3cc4a581800004d1d14ba3cfec6e7360a44bdcbcf3f11d00f7b39f22935b61501fb4b8e72d80105620bd6adde23adc60003f130f7a360de7df935b6cdb1b6ba104f327e22d9b36d91d24478a6ef274c75305ce0520cc490a4dc1e9808781ad760007a202d760007e5009ae419892179b83d1010f06f8ad0af2000f3c05e66248526e0f3c0443c35f06bbc0011d05f06bbc00115816ba1c001e680be0d720cc490bf3708e82d740cc490bcdc1e6809198d65000046c1000045205e4001e580a0cc490a13708d82f3312429370796023a953670000264319e0000990be0d778002320be0d7780022702d7438003c9017c1ae41989217e6e11905ae819892179b83c9011c3ded6db7c1ae41989217e6e11705066248509b845c16b90662485e6e0f1c05066248526e0f1c05aab058b2289),
  (0x522ae0246402e0f83f72aa2148f2117c942b9,0x1adc60003e605f150001310624001e14020fb65969adeb18000f8817c540004f8624001e0c021619bbc4a12280005640000288ebe0003de05e4001e0402799892149b83c0804e3f4b51b3b6db30896db2f6674eb546b90662485e6e0ff404cdc0451fd60000149424a00014935c8331242f3707f60266e8228feeb1ae419892179b83f90136c434fc496db6cc98f12a2c19d84a80004f41e5d15f0001e302f2000fd405e66248526e0fd4055961a6c24a00014455000013a1258c0007840821c11ae09424a00014900000a4800009b0800005318c0007f824198921404dc2988a38235c13a00002642a9066248501370a221dd32a0ccb6d9814edae4e4469d6dcd00004d11956e9670a65b6db6ccfd7f55af8d4e8189481cd4),
  (0x811ee54c8b4d0a91cc5f1f47a150340b0341083da,0x1b07ca3e000278c254000278c60f935df800261032760007a603183e4d77e0009c40b5d2e000f4a018c1f26b90662485fe6e130816ba4662485e6e0f4a0121aed5af8a80009a20000268c64f835df80027e0c1d8001e880c64f835df80026f02d7438003d1806327c1ae41989217f9b84fc16ba0662485e6e0f460112a69ec2540002720000272000027a0800009b40bc8003d08050662485026e13d05e66248526e0f42011db4c209d25718000f3405f15000135816d92b66269a0000278800009c82000026902f2000f3a014198921409b84e41799892149b83ce80470cdf025a0000268b8c00079202f8a800099c0b6c914c5c2d984e51f0001396db6dcad721861353acae4ec000f1405b6c85875355000013216f8a80009840b6c917b75480000a4d200004f16db6c9ad02284e800009a266db244ac1c96db6392a5de6ceb6db1f149a6b6db1c2578496b6db6dce4a4ce6b3b6db7092515a619),
  (0x6204814c4a10c4f0a4311ad0c3bd114be0674611a,0x7cd6d8a800a4c66f74a0b434cc490bff6e14994dee8c16869989217fedc2925b40a002922da050014c40b319932fe76988eb6c05387a3bde8c116d8604cbe7dde880c2b31d000599c3d1de78108b405ce552df20c798ed803eb9caa5bbcf9031d0092286806805363de320363056a054901410ea566b5ef20680007c202d760007b300b5d8001e8e009ae419892179b83d980424c9b2b898d110680007be020001ec4020001e8a009066248526e0f62010df1bf48301d310d0000f7405aec000f5e016bb0003d0c0135c8331242f3707af0087236e7a0f135d446c25400027c3af2a42be0003db01c85790007ad00bccc490a4dc1eb40221b356e1fd75e26dc4d83e51f00013a17c540004e8400004d17c540004ce0630001ec80be2a0002770312000f56017c50662485526e13381899892149b83d58044b35e20ffb29ef65c8a12a00013610000139000013610000132817c0007ae02000027502f2000f52014198921409b84ca05e66248526e0f5201266ff76d766dcc41b123af8a800099092c64f835df800263030760007aa03193e0d77e0009cc0b5d0e000f4e018c9f06b90662485fe6e131816ba0662485e6e0f4e01252df714375d7971644),
  (0x108a056311b114d6402806c4021170bc6b2c9,0x1a02b5940d00af5b1a0d0070b36121a00a55d372c8d002f79c429a93550085bcc8ab8bae549424a000149014abcc8ab8bae7405b7b9a46c9b08b618c55249136f3f250c7412940681794a0681ddbe83404974cec90d0252fde7591a0141cda053a4d7ce2000288c66f74a08331242fe9b851194dee8c10662485fd370a225425034619ceb107f2),
  (0x3a523ad49ee37c9fcec84e585e5e58278,0x1b068b6dd928214edb6db1b86c0c7d3891f3b62bc28b3def406906624854dc1d20ad0d331242f6e0e90400039a04aadb5bc8d20680007382000396056da001ce08372c229658441a20cc490a9b839415a1a662485edc1ca0800072408f71f268667d944340e4001c7024a82777e155208694e234104001c502e8280012c4e96db88267957acd2268108b9e8331242fa6e1244f0401c3028b96a37d8b7129d74ac507ba28331242fa6e1294410070409eada084b8913a868097a3a04bb6d72adf9a90e446805728efee746ed3b5f626809d7ea7b92bb88b7b74f45a01b9639721a840a30895f8cc2de061a616d348887810e839424480),
  (0x7305fda77115b77509e1a48959bf7,0x1af5311fd581164d66d869c2338a66966db295c2338a669d708e00012c4db7f554b59343183c2337ed696d9b0ca86f3f5653ce8031c53e48d1811b885630c9a3187cd534f4e96da052c66642ffdf39883c666419df73a26e506862a372868015a85a358022d9853126b660cf98e7802b2),
  (0x5f5a3625393b363d1e2630418b75483a8,0x359f28700012c4c4ec337bc96b42380004913124a68edb39989797807094e800d97fa3430223ff3432c9a18c4e72085a94b4163340f3bf39cc5664244098108e809d941acc2a3b286b914c4b52b46b2b08adb252d4ad3632c000132168cb00004f85b646c339d896800009e2c00002742db2494d2626759b6db74bb4afea5a7662632b430fb39),
  (0x404149394846329738796c84383423518,0x686a0a5b2ff541e951168581263bd24e70095873fde55792c63a016726fae5af2d66172b3e6d41c8811d808d9c4070c7634474a1405829260d000080c08000020480a0cc490a26e10240661b4ace2988c9751b08e000126168470000928262165d4d540000910b000012304c48a83aa4c2380004b16847000090826258b7b49d336c348674b92cdb652c33a5c9d012cc3d1ad08e0001221044b30f4),
  (0xd78f2febd96bd37df8cf88a46,0x34d40a9091f525444d12559228b386c624e5597deb3a026021f6ccb022e600ee36ff9d000040604126a86b00869aa3430326f83a687a824363b496d86871fa86c99c36d5b6e7897d3a181130d57e2658c5230d57e26740001030450543400920a8d002ded74),
  (0x52575b6b1552b433a0953234267771208,0x300937ef49126e63e3b71d666cc9708b16d210fea89accd9b559a807ff46e25b8b6d836d90c227003ee03b7721d8e809834000100c0421621410b0d000040101000047c1000045e04833124284dc23e0858d19422821d229a00000990800004f8483312428137099087124f5acacc08004f173331242813709e252d8b4fc9da62c68812f6766d92762d50275b03d2eb4d360d066248509b84441641091f725b06833124284dc23c2dd04247dc9d02d2e34),
  (0x3b2d38441a424499fd482d2b4f2b5a598,0x6db0086fd337519d6c0164469a6b6034c4569bd96d8611702e33d149ce8904a1a00008782016e0946800021a0b940704a6ca7800014455000009d0800041f0125020c12a53c0000a480000524000026c2000107404000029888331242809b853114304ba000013213182d2e35803a5233b09d60126843b5b60000415010365c352749400c26ba6b4e00004f10152efdc8765a70000268b412fec5350e9),
  (0x78fdea9c195f368872348a3a94ca7,0x336c44b5d0119fa75b36044801af6d96cd8c522006bdb6740988c3a49bab600008050080c4c461d25445b0000401807404fed50ad9db06559cfe4fe7a75b005578b4c32db6023d09baa23c39d058450d000042a04c05908a340001098130a5484535b3000086a02d410a115b300008660200000a22d0a7846ec0347a39275b3000085e021440fa),
  (0x1f3c68ce9cbcb24c7da24658be4961438,0x680ba140d9c14ac0a04d0a0d840004250178514141162b2d0d8400042301000045a04000110c04833124284dc22d022c565a3400008420204198921409b84fc1f15730c658934000083e02a504198921409b84f41000013d065d9b108ca74c0000567400000a3080004108055d410ab8894d6e9a109aa615ad98f38279d8000014c40002074020ad6b5e48e3cce980000ace800001444000206c021b5ad79232f38119f46ec264ebc98eaa256a56d929aae2016a9464c000149464c00014c5a3260000a30b6c8dc082e343bf3a19b622ecb6940c772c0000298b6c9661f3594bf08e9aa6264cb8cc5af2),
  (0x46914f4e542d448679974b53334348558,0xd9487b3e2fbb2d5cc74dadaa001fe080001121034457965bd53089a6c13abe3418bd71a18b4d82e144209b348a451db60079b3cdd7a4579d71d0389e94ec86d281f3bd9c97bbe46800012617c18000930825580d05d29889adc900009109504e3ddf30c3fc2062dcd000096294f0000292095c36d63dfb3100a3ad89359b611efc6428b603e3cc5cedc7809d838e82436ca76f48d6c064e8acaaa63c9ad9825abb08dd6b445b33602cc6611efef11b31),
  (0x298f0922e258e8a03f2715132689faf0c0449,0x884002260c9c91c601373a00000444129051a04420011e15dd5ab4d06a21ad2c4b6210008b0c7d7b458ce07f9d026e0ccf3a02210008e330c7e4665b0686cb6dc2251a6410008c996db6e1e5e9d0b68a002320c8a0fefd0d0b5358640f5022e0a9864055022e097d09f2469f0300013c75528b8e70e3e3269193e0a6191e550268c64a61918550268a32530c8c2a813618c96a6b0c8c7a813610b782ed38252f8180009c800009c800004c856d05001321272e82e25329d355b414004f123a69b76fa4d036166b341dc51f2),
  (0x9c6d703f344848343f3d264f915e80338,0x6800004c85f0300013210000013e1bccd0cda696dcc80004f134a94b8cca7bf91e76c274c00005649eb3286f48aa04760b664d16595f08e81611299b2526b6c61177733afc839633303726eed799c08e8159fe5e0dd268046ee75323ebf2c0295b9d4c8fafce878a0b4a1a14a000047412d5125a3400000930ada1400498400008d8256c05849a0551080046415daf5142d9524b681400526210008b834557a8a16ce80312473d552),
  (0x7d3e67aa1719b6569e03fa2891457,0x6c6052b5c1bf2bd3a3e06000262088a1585347c0600028424a02c2b5f00c000565f418000a622a4ecedcdc7d0600028882d8de209db6f9980009908525292ec9d6d80cf2699b5b63d1f2c06244e0919b3d059d6d80da7e9adb301e6d0694d65b7a601b2482d3fa76cc05e81dfd9203c3263a047f2686800fe4d1a650115f5d0c65164),
  (0xc15d305240362d3071556e37213730408,0x34000013c5f0300013c40003d0804000026208000098c081df00c0005674000027c20cb5db6c03cd08bdd00003cd804cba28185535b600001321042ab7adb2a4ecf09ddb612c6f6a4edb006949d04e8f8180009d0d28000791008059535b1f3300013616a0d1655b1f33000132100000511692aa0eed80fb2a22d699d023ffbd6d80fb2a60b919d6c024221924d6c01975c1bf2bd2),
  (0xc85333242c32535b50294e393622a2638,0x7c060002920000149000005284b681400528400002960d359ae8652da05001461687d1ad05486b93381365836a133a1a5723cc33985825a0c234e8f80c000518594684efafa0c00050874545eb927f93f418000a621657e56c33ad2b9189d9d80000136104af3777675b300b705c7f25b33028e0b8fe4e80cfbaf5444d417008fc09746a26a1f8047e04479524c8cce84a0001e8c02314a141e4fd4),
  (0xdf7047384d4b363d6f744d5025634a5e8,0x1a000013c5f0300013c420d2490a13708c83200804641bbaafec217cb67c03000159d06cb31f46023ec476312330022cf34b98e8178f019709f26b6c055b56260a74788b6c314ab56260a74788eb03e092680191ad8275cf7f313e4d1f018000a22a805775e70496c45b37d0600029207d6b1cad0dbfd863ad980bde3b084f36a62db6c055c19a48d0af851d11828b58680000461015b450011840458d02da0a002630230a3347c06000288aae568abd66a),
  (0x8593d7c3e3d1e5142632ad4423e1d18062a29,0x7c0600029200001490000050856d02800a10a0d3490a13708e40cc02011c81a6b55d1aada050014c4d0fab56d02800a22dbd6833124284dc22e0800008b821a2e4ce44edb6016655763d33a36b6a8007f900800004f10344279d6d6d5000fee01d000009a20149aad260d3490a13708b40cc020116818ffb8f459dd407d4153400004d17c0c0004d10275055c648331242e13709cc64f820cc490be4dc27204e5459dd02ef6ba69b3630b311d8b25b366628623b164e81066248509b844d8051fa86811441e3592344a1069248509b846c1900402360bebadd0caca4),
  (0x39ccc794c12f465e7240333c58de44ba8,0x1a24564140e91d0d020cc490a13708ae0200008b82833124284dc234c02b4748e8d01066248509b845501000045414198921426e11a2014748e9a1066248509b845301250000453010f634c25f00c000567441a8921426e114406801008a202befa99b899d3d78ff0dcd3b630d72dd3be0d89ce808840022c3a9b2b37f7165a44200112100000a2296d0646f94ec017700e993d73ce8130b9c3b252d817601c5dbe079d0b68a002230230af40a30d05a1a6624851db844205066248509b844205066248509b845d8056342da0a00266098a3347c06000288aa6541a6921426e11d819804023b02bd6aa),
  (0x24cd11655a3916130069154d323a0a1d44b17146a,0x6a080a0238ae0827c004ae60413e002bb7540d0000f3f004b6a80079f80204715c104e80095cc08274006dd5068d16a17505e205588cb343420cc490a13708d82b434cc490a3b708d82833124284dc23980800023302833124284dc23bc02e6f25b848d0000046410000462056d1400464100004710100004768041cddeb964d020cc490a13708b82b434cc490a3b708b82833124284dc23780800022f02833124284dc23ac02560534c7695b405001594198921426e11b407400011b40429744b2a3fcfc03000159d6a0912e83db2b0476de806a6e9e1dfb825663b6c0003cbc014198921426e11e1000011e11012a0c032dc366d47d6ab5221000894092b2bdb74f0efbdc9331dce91920cc490be1370acce9193e08331242fe4dc2b29d23241989217c26e15453a4648331242f84dc2b8a4010088c0c648331242984dc2a43492ca646f097655478cd400015963009506230d52034a398052a0c2ba64133946201008a28dd3c3cce9e14c6e8d44543f008cae6d44543f008cae4d44543f008c82da88a85e01192d2d44543f008cb8acaf202739),
  (0x6771567e91875f6c5757646a84158b288,0x683c44f5ce3c70b3b1ad7f90a1db614c8f632e69355ebfdd058870e80179d1a64c80384abd11a0310018a0ac5a66530bc8df4d1b7e26809190a80c3066d93264f73b8f205c81210b403100182088b0e565170ad007e0f1c30accdaaee1685ff5ac66414a1d10c500650876563e3e0fc1b220d6074affad0c689855b621ac13d7922f8d07ec97ba235b01a5a9c08f7b837eba8df135b1806634dad87cdac39add842db663500192794b5be874b638a80577f1d0f00680872f03e4d00094f80f9340029100a700d11c028180),
  (0xf074664e1e0ac763325a697cf872c44b8619,0x681b5351a3654d4d1ab3736ffd75a00000288b36ed9cca4ec6c63492a536ece9b37859d12db4d92e498793339b3bb1d476ca750c11008783e28f6506b9ea4359ea010d05cf53790021a0967e1bf321a0e7a9bc8010b0400010b050c50061c088ac3becc39dfe46839ea4359ea0109048608804241620030a050c044025c2836d55b33b646626839ea6f20041c154000107050c50060c0800012a10f1e83c7e4f0aa8b9ea4359ea010504860880414162003020400002928602201261093b64d2113387ae3adb61ae8393c97a7c81c5c5b6da3a38812c2fb72504c191),
  (0x8ad923dc19962362b152f72b9c517,0x6d833b8b4ffd57344750200083c0930d0368aa78d072b000012b05e6800004e8495800313011b8568000014c58800c4405519ce9be820a2668138144c86275b6302908435b630a08421baccdb36b0a6b336db8b7dad8685622da85c4ec024a7c8033a00c66280feef3b01c0e1c648b7fc39351),
  (0x6bc6a52550d132f5d65ed7d1e8bf7,0x1b01092a9a34d9d06358019c8090d6380339016a6a68339b58019b80bac217d6b39b58019a80db924f93b195557fecea0400101c0448550d00a90aa347284c7e5124d6c00004e8556c00195808e1b3908cb6c1d1a9214dc19480c2cd1847be53adb306ab0e13869d14b6cc1a1802201494193ec4442cf3ad8035c22998d396c0711fc89dc7b7411d00008540b650658ce326b6c06f29c65a252),
  (0x22084aaa74d4416cc00f19d14792e97d0c769,0x1300bbe56146ad3ce3b7828260d385f858100042d010898680002250200008f40c080021580a1811008f40898d0000111810000852034a315a800c2601b150f3400004420400021380800009b0800004c4143008804d85a800c2201000013905dc2a700008f83a5754c08004c85b35248577060f00d2d0cfda400023a0a74c000056674c00005515008004f14f54e4e49b5387f26700008c822604002736a70fa4e800008b820001074046a0030380795ad29a018800c0a0134cc54060500a843dac0328c00c06018e8265270ce80000888235001804029614d1380004784366a490aee0cfc057210e6a700008d0b46d26a80cf4065c92909),
  (0x481f30391f4e933c3e912a9244a93f4d8,0xdb6db367292ae4e059d0cd29a9a1b3709085f58d8cdb6dc927c9d12ccad1a0000424132821d995a68000107040000264243008804c8438236912d332ad714a3fb59d98c92ae225d73a724c00c5201224c70062900b50c8f6a774423a01c5e17126b37acde86b0ca490beee10a16112e9631c654458c68dfd569ec539b00000a4cde86b0ca490beee1021628da80b1c169d6db6deb78c3b1a5b6db6f51e5f4a6f2a79),
  (0x3b3ba8122e6a375b27313b252d2d2c3b8,0x6330e5f3bbaa6b9d6c6deb78c835a5b6db6e9373d0d61949217f770914097cbe94e096f3a04c68dcadd8af59a12b000009d0b600002720ab856d6c54dd250cfdcd93a600002b269da9d56139b95387d275b61b8708eb5b6d821caa433d675ab6d2c29acc3348439acc372e49484eb6c11369fa6b30db478809292),
  (0x6c5a49b13155ae3329504359552293ab8,0x1ad8000123810000846020714835b748000245020156bb83c4eb60000486040e28feb6e9000048205b47a1ac329242fbb841d01045aee0e93b60915cd3c99d000020c80b288a0872aa68000105c0400004c8400004f8486011009f0870f2b5a054d75dac8274e294d963328000257020e294a15b3a000081e020ab88d35ce00009082c0570459025ce0000970b1851c116409d00eb87d359bd66f4358652485f77080e02c2241163c966c0000288cde86b0ca490beee101405b492ab5fad9),
  (0x5022c5c44211607c40258445e6151434d85e9,0x366800026882535248577060d8031bbbdb5ad79cb9a00009c8292982281221b726ff3856a08e8237670a8c9adb6616704ac2dca5b6ccd48e09585b94eb08628030440105fa40246b607c882efc4949adb04ddec109e0e5b66068b321966c740474261b30a15053663400009440a8a000009260299b29e000051154000093c0800042b0125a5043bc54a7800014900000a4800012681000085202000014c4000028c2430044028c228ef174000092c0800042701330e2a96b7480002490266622d771409),
  (0x917279686a8e604e86a6612e2e3f3d5b8,0x35b000025c200002642a8d40061d802507e75b00000292620030e4011e6a6ffc4eb6d8366a490aee0c37005d5f4b444b6db06d26a80c35006caa37fe675b000025886a0030cc0126cb34d9b9ea6f90022902d800040c80409f61e84b360c40061780240c51fa0f6750c044025a0b450c2a8d4a000111817291204402560a3710bf09349528000442040000274244811009482b8f012db2d800005316854d976b6de574cc6681cd6b72b19a072b7bceb601579ceb248d2d861730a9cbb13ceea112044025435ff6d3d64),
  (0x76382c3e3d2d3e3d638680422f6068748,0x4e00004d16a6200026c21255af7933b615dfe92810d3a6c78e38449ad9b61bc78c48596cdb651b1e31216775051812a49adb6616ba59e0d96db33512e96783675b604314018960092b0369fa6b6c0c40062480286011009e282e72e825b63443140188e00800009a2208ec9533b6d86b742d069954eb600421b824d6c0c400620803013d980232db04cc854061f803489ecc0119d6c00009082ca3500187a00988d54),
  (0x8b797e49713a3d3a7de4f060795d2f768,0x1b18d60063d8024358e00c7b0054aaec59675953040013e1226044027d02d157f5e8000122c05800004e85bd5eae4fce4c8901d66554ab73bf677173d4df20046b01015fe8c79cd3b63056956e6faceb6336caa1ca2c4b6336dd14394589d8cb00004e86942146a0031ac014b0a6c64c00014c758cf00004d853100013f046cd49215dc18d200bec21cd464c00014440000288c6780002643a9880009e8236935406338036e49484c2680400004ec102955dd00cec678000268b4c40004e41161c6904b4658000272db0b255bad233a4bca0eb6ad367000027893100013a106c8664b12),
  (0x2226532642f1c146e311944da9c85455829b9,0x3494336f04405e779353800013c499b498021c2cdcaca68c2201d445a9c00009a24cda4c010a166ec8de7d7ca3d331c000027262662366de4f95851d00004085b190e88d0cfd11349934980218b66b638535803198b6dace7a1b1329242fbb841110b09a148834d69a8ed8e8a1ac329242fbb84259cf4362652485f77084a61342917f636551de60504c1a8400043880408141b70d6c150800086f00800023f8085c6800023e80d8a860110099202241400190a008e6c64c0001461659c00023d80a6080027209130220131c066d490a6e0c83005fad551930000508400002843b38000479014c10004dc1226044026280d26280c81007559ddda9373d4df90024980e800004d416a0031fc01550ae4ce44ed49b9ea6fc801244046a0031f401d52abb1819),
  (0x447f506b47735dec85539c0a2783617918879,0x1b00d8a419a921406ee15953c0b9994b47308b9e66d10a490bfbb84a4cd9a14921437709499b242924286ee129845cf6350652485fddc252c6a0ca490a1bb84a46990a80cb9004640a032e40111f91b8d9d2a04801068121b03292429bb841a0531a73d4de40082c0a9a480105816115b500196a00d8b279aca73d4de4008240a9a480104816000013e16d40065980200002720bb856eae7aa3c8010381430022015973d0d89949217ddc2070249d0cfdd000040a0400004d85d1435865248513bb856b40164c144c01028135385d276d8e7a1b1329242fbb840604a13eb74b3cf5479002010273d0d89949217ddc2010255385b27400010f05b260a2600878261356b6280800272685a267113a73d4de4008582cda800ca50052c29ac0db352485770651802e9087359a1b6935406508032e49484edeb39e86c4ca490beee10504429555808cedb39e86c4ca490beee10304afe8802f29),
  (0x1a48753c651b4e34a51375975871d36c8701a13fa,0x6b6e500010613109b2db0ba19cb339ea6f20040f01337aa7661f38827e08ee7a66de60081a02dcf4c5bcc0103405306930040d0118d60066b8024358e00cd7005e1c04a0fde62851d6728000822620f26892635f96ce6fc00084988cb2d06f5031c4754d240080e0286b0ca490a6ee101c0470531a83292429bb8407011306b9ea6f2004050173d0d61949217ddc20280b9f800101404e7b1a8329242fbb84050112094354d090024e0a1ac32924286ee12705c554090020180a1b03292429bb8403011120946c22e7a9bf2004941845cf4358652485fddc24a0c22e7f80012505cf54790020080c22e7b1a8329242feee12505cf4362652485f770802024ac129aaa9a120048c143586524850ddc246080001230550240087c0b1a832924286ee123050d81949214ddc21f0248a59aa4000052654c0000a4c22e7a9bf2004841845cf4358652485fddc2420c22e7f80012105cf54790021d0308b9ec6a0ca490bfbb8484173d0d89949217ddc21d024e52fddd845cf537e400970c22e7a1ac329242feee12e1845cff00025c2e7aa3c8010d81845cf6350652485fddc25c2e7a1b1329242fbb84360490e59d25eb845cf6350652485fddc2542c6a0ca490a1bb84a85cf6350652485f7708640b1a83292429bb8432055d486280330c0165508fd5cc4ce0cdaa86004402a43256dc2bc714edb6d8000cbf004c36dc281254fae1173fc00096200004b173f00021302000109810000cbd0058d4194921406ee1545a6db85021a9),
  (0x7a3b90b2947ab0e9143011cc06018c1992dc9,0x3633a0000a4824b22a1000105815409002188090d81949214ddc21880a412a335000056740000298ca940000ad0ab280008240aa448010bc0422d2fdda232a500002ac3a430022015916c42964c613921ac329242f9bb850c18490d619492154ddc28609280008140aa448010ac04b61e082744a29a48010a4059b50019e600d2a9b7f6d53114d240084e02dada800cf1004000028c2ea5bf64e86da29242bb833bc019584879eecc613a29be48014618514d52400a30d10000292a40004341550900211808f565994bb4e86d0929aa4801444b1139496c00001494f9d21ed9d264d260083a0219b617fc12da64d26008360209090f3c99d2539422d56d6000014c5b37e000404155cf54f90020b80b9e86ccca490beee105c0445b343e9380000511737e0004384dcf4366652485f77082a02b1f52b599d37e0004285cf54f900209809cf4366652485f7708260291f32b759),
  (0x26c1c05cfd5392151a59a21c55e0eb704432f4bda,0x6c06ca2a80c0d8014eee703e5476202a465b861d004580d00581a282a9a4801016014358652485377080b008b0298d41949214ddc202c021260d000080602e7a9bc8010120173d0d61949217ddc202402e7e000404804e7b1a8329242fbb840480425c3400020080a9a480100e0143586524853770807008000403804c6a0ca490a6ee100e01131a00010f8173d4de40080500b9e86b0ca490beee100a0173f00020140273d8d41949217ddc201402266c24a0001445594e1173d4dfe400a18329c22e7a1ac329242ffbb850c18bf00021d0329c22e7fe00050c173d51e40080300ca708b9ec6a0ca490bfeee14305cf4362652485f7708030093ba309cbc00029319d00005265184dcf537f9002820ca309b9e86b0ca490bfeee141066fc00086c0ca309b9ff80014105cf54f90020040328c26e7b1a8329242ffbb8504173d0d99949217ddc20040245f3d7558494d52400a70c2486b0ca490aa6ee14e194000432061250000a70aa448010fc0612635065248553770a70a1b23292429bb843f0127a615495340900294286b0ca490a06ee14a100000a50aa048010f4058d419492140ddc294286c0ca490a6ee10f4044a961bbab737e00042a05b9ea9f20043b016e7a1b3329242fbb843b01239c066b40000288c24a6a9200508612435865248553770a10c24a000142154890021c80c24c6a0ca490aa6ee142143646524853770872025b8d4a1349366db2cb158d8675b6e7aa3c8010d405b9e86c4ca490beee10d404911de225b6e7aa7c8010cc05b9e86ccca490beee10cc0491fb9a9d9),
  (0x72803c5e3d49212f34342e1b1d692f328,0x35504080020e0800012a1386c9a12a48224001050611c00024c271a2e5359d0540a586ad3fb2a494d02400a485130d5a7f675b6c1708ce0daa5b66cd915aee0e28bb9d03abf3468043c39e024d013986ac09b2d00eed2b138e97910508846e740da5068056943406c549215dc18210030eb6cd1a024b1c7109358057e995d32),
  (0x70924b4c4873713f67526b14215a4f738,0x1a0a80003dc10537bbe2f4c183cc54900007a82a68120052428cf77c5e9830798e801cd5f1c3cc37e8a2c61641758011fe36671d008f679d818debcc4d6c60000fa1052a24fb4f8318c145b180003d858512893ed3e0c63051d024ed27ca1e1111a180003f1053d9edc50e2ba31346c1a42f6c86299eeaa2c300007cb09bc1434c5d8fa54a3a0781a78a14e0d000021a0a9a48010d041c34102000858222a2e51468224001090611c00025c284e0234),
  (0x2659b69f68292b58373e2c37412e31528,0x34d1424c28d0ca6280007d40829f019a68000013210000131040003e6054d048013210700f982519180002b3a000049c1000013e15428c3d1297664a0b54d012005641a9e58386a554f2c1a653a00f0f080934d800012e1028dba1704cb40ab4394203d4ed8c50b45d647e53a0078783e49a0022dba1702cb699849dfcf3e1ed2f2f3374879ce98a0325ab1a34000090823284c73b024),
  (0x3842442c373e4e4a3554984c48424f188,0x1a0c17bff0d9149a6c306db0a3e84f96d8032d44077a2688e8038ae4a24680115e59e3564d004a5e6ec8de14b66cd0ab46333a74c639d98081b3200fe44e444599007f223e23acd8a82568dd909d22be59b14d02400a485340900298a944337b8cce623acc040da9093aee4c45b60073f8dba25c4063a0016a424ebb791166040c4d4357e2884151d01930),
  (0xcb73868171565038321d5372872e37318,0x1089800052400002920000247020000142153409002842286e574000012281d54d02400a620c300d6d8a6848012e153409002888d68a74dc1334a82600950c92a098025420053a5989d21130000a63a8000097820c2d6d6c2860001444086a74c7130a180005241a415929b3ad8c110ff9ac25b6017d5fa84ce806d0a3508b00009d0d280a2d0a6a1160001361000013611a8305d75b709b000099085270080144754b4e82d2760b04be0f59d6d810af69f325b6012a7f13d9),
  (0x9b5f6454827a485166642419214fa2798,0x13a600002ac33800013c434559541b92c383838b59b01c6ba435d999a730891636c61bb14829c0cc7ae8ac58e81289fd1344de8a45ee26836295226009e248a3f852eefe887e45a5b80900159080b9b17f9b4a5f61388c08d5dc93de4fb448e864e886f91033e7349135b3361ad0beced14e32d86762d99b358cb11abb31a85e3efd1d060501c0d01130680e0a4c34915a140003fd01053c68000049c1000024b020001fd80a9a120049c1079a422600014455000012481650a372a),
  (0x1d2c80a03d3a3338323f2f37341d2f3c8,0x34004c51a0c5059efe9ad92a9449a9214dc18f7002bafc9a725b00000a6200000a30b4a485018f5003649e6c9b3ad8c02ec2776b69cc038f73df393e75b05b35f175966d837615d25b4eb612cd0f6c65b1b025bb0a7c3ca746c0d6fb4926980fb5e622432d814aaf311219d001928680b50cffa48d250175d9eb7464),
  (0xc94d5d7333854f32433e236b613d46238,0x1480000a2200002642000013e169388a03236006632774092b9ccd80536607e923ca88eb000009b0989c162603bdcb464a6e24009909895a8683e0d888e823c392ffba4d618d929242bb83222006135a14cc4bf9663318a6cc0febd91f11d06f0a0c532934301675a108ca039630a16b421194073a023cd74358362a490aee0c82801743cd746b30d945501903003315634935b301c70d73c065b6db0c6d43f4f0b94e805b4c50),
  (0x9a8ed6847978a0677d443642274c7ce48,0x3429a24008fc0800023208a6890022d80adc928d000008b8200008f40b2800008b2023611d3429a24008ec0c64a6e2400990800022a08a6890022b80a7856992d554d12004720400011c810b309c5f359a6890023702000046e0434b1ff9d14d3448011a81000046a0434b1ff9974e85344801198100004684534480113c055cb071268d54d1200462041036667d432d00000a22a6890022f02034373a8894ecc18da98e2c83b1ce860e5057295a5b0321698e2c692fce868a05850d053448011b0454d8e8da518a22d490a6e0c8f8015cb962524dd63253712004d851929b8900262086c949215dc191d002bb865a2c32),
  (0x4445478c2b3ca67fa134433f6c3a133d8,0x1a36541bc59e1096e5b01fa467f7348ce11d36c04ae3650808845b6c24d490a6e0caa801736ab818fddb6663a004586512341285a6e4a5c993436495426009e26ae4e4aa37004f127b272a18d52d0000026896e090013442c5f2c67a173b24aa13004e4d5c9c9546e009c96d40d7bb1a811d0136fa6868a4a8d09dbc59e107ce5a04964065761f88a11180005674059b29b4dae1b044c621c0b03f0931d05c1a2c504147415630),
  (0x393527323e77374624377988373594308,0x1a301038ecb8932d80a163b2e24ceb600a96e8d18152c62449359501018e6bf832c0000149844c00029202818e6bf833ac00e6a834ab4b6d831ad35593715f9d0007a068d14a0b55be2249a000004d856e0900136105660c55b28446000159d5b8090015c750696f20e269d02ab2f00fd972a5ae18e23ec118040800009c85ba4003cc80448d5977045439d009b34f4064),
  (0x328e95e473ba667c29198a868243699d16359,0x149844c0002920285745e1aaa9d003562416f93cb3349a12004a46c949215dc1997002b922b57af80088e85b84800908211418d0b539a36004b84a6848012e1151a9b0898000511544a24d490a6e0cc88015d84cfa94e11537c90029329a9b84801494a6a6e12005314a6b539b8d8014c46cd49215dc198f0034d099f740afcddf259844c93d1cb674057e64812d80b324f41f19d1ca120a8d6c1b252485770660c00baeb81a6b6d43672540660400d88dcb128446000159d534240092820715dad53ec538163336dfc4f9),
  (0x1b10264b73a2d8e3217dc6d5a6e682b8aa629,0x1a18c1c72e3bd9619b6553c355efb4e45067c0856ee0f931a833e042b7707c8c520cf810addc1f2c4a0cf810addc1f28dd265fe3721ab748007ef009bc0a4314019b50025430202c80041e5037505043d8e00cd98015df9a6d8c8340002198096e48008660210f63803362006d18c78ca90d04b628a0a3a0ab13b46e1917444685342400962a68480120c056a7346c0096200004a4129a120049b0143f96057c49c1b513400001244000093820000481015b84800922000012640422ed7e294438b371534240094a9a12004be056a7346c0094800012504534240092e033250bc7220751f3b71d0a6848012e81314534240092a02b76776260d17cc46800002420807ec0138c47542389a14d090025903a800012e114d090024880a7371e760d8da12245088c0002b3a534240095c082cb3d49ffcb144c56c58e057c86674701fbc8f3b47454040b32990e61264c23362),
  (0x62638334392138715e553633537833288,0x1866da800ced8012a8254898ceaac6a90480122109c85ac51294f0000292c6a9848012c42564a5cbb33acc130d4175658c152ed2ab9169d05a6ff46d2862836d37fa6800009b0ea0000098821621f2a4b600001444337aa92544e059d8000052433976ae02a34e8630b1d5592659999e1b4c20a75b3000670c008e1c51926b0ce6d490a6e0ce080175a80d1719630e32a67c919d04af99024),
  (0x6f419326e19090481c25a38662e1889082339,0xd14d02400a6286b0ca490a06ee14c7531a832924281bb85310a2886a9a02400aca1ac32924280ddc2b3aaa01200511436865248503770a22235275109d8aa0120052486d0ca490a06ee1496806bb2cce8635065248503770a6820513af5a541ba93a3e4e8adcc74cd806bae2ce8164946800004ac152810a494d0000094820000136110c022013610a074eb4d41b29323a4e811ff2d3c3398676b42ffa96ff95a5d9d0000097081534da6b063279f0512),
  (0x3a9ae503529a1c924626924a6154a3b944ff9,0x6d8800c06c007558ab321a6d4d64476c400603200263309d672a4698e6d18a490a0ddc27266cd8a490a0ddc27206998a80c05c004660a03017001766434da9b008e80d1177d6ea9341b56d967377c1e05db9683000005116c0000284325cfaed7bb011c6665d00d2a1186b98e866ddac237f7ae84580dbab9fd3462514731d331856b08dfdeb5116ccd836b59b87caac4631d00b86a9a120049c143586524850ddc24e09c5045c6a9a1200494143586524850ddc24a080000928263506524850ddc24a08b9a15534090028c286b0ca490a06ee146165042bc55254d02400a10a1ac32924281bb8508400002842635065248503770a108a2bc5),
  (0x30134c8631d21cb28f17891b53b7f318a1279,0xd81a800c0ec0042675aaa569d018800c0e40049599a6b6064d80181b800ba3d7e1c96cd0c9b00303500192a7c78d9d8084bfa19fa5a740d331501818800998280c0c4005135da6810c500605e0021ebcd24b60cc140605a002000302d001d687866650c8c9b7896c7b9d00b0d4e8d4a0001118153412004cc1435865248506ee13304c5046800b64993528000442054d0480131050d619492141bb84c41000013104c6a0ca490a0ddc26208dce43593696b14833524280ddc2a4286004402a42c6a0ca490a03770a908942c6682313af3a55b354c12004e85a1b3329242837709d094b6642546bff88ecdb116333a40d20b898cd4d848013219a1ac329242c3770990ce00004c853635065248586ee13211accaa2fb48011),
  (0x281c9a706aba4c70340f19da89b3a15cb8619,0x18cc08791e1c06be58063b0000251020000272057f4252994e8c520cd490a0ddc27c286011009f0b1a8329242837709f0b942cd0a681200511435865248503770a22ab14834d242837709d0a2604402742235b2a9a0480149435865248503770a4800005258a41a692141bb84d858d419492140ddc29289811009b09aacf6e8314834d242837709909130220132168219aaeb0c4a5c8e509c63672a79bdd997237627404ac400609200222c8aa47ea68000004f153412004f162003047001000013e1000013705414cd5340480159000013a1d431401822800853a0109c10c0050a63803043001104b0b4d9d03100182080084547f269a6c0000c0fc00482f649f25b350c500607a0020fa9a0d59),
  (0x1a0d84c57389bd2e946a991b92f20b04ac8e9,0xd01b78e80e2b2d982bb5a6e95a741b44d768d086280307500116829049ac66226c70060e6002694127ca32c66344d8e00c1c4006914127ca33a18a419e9215bb83dd8048791007bb009bba83690501b8158d419492146ee116e015e8d1b434000119c040c140000116a0163506524851bb845a807516721991a00008ca0218a05838e8a7949a4e000118c054d02400a2286b0ca490a06ee14455047c339706f8e53800046101534090029286b0ca490a06ee14900000a498d419492140ddc29228ec339706f8e7403cf09dc7f2404519180002b3a00004b20400004d8552502148f101e61fee3195c0b58c2b8d40720340463230000567400002788165d0a3a3e673c51),
  (0x1db3e7f50ffa5a6c3228aa53632189087a339,0xcc64a60fa007873ac520cd490a1bb84a850c04402542c6a0ca490a1bb84a854a1636115b14e419a92177f70930c22b4399ac804986115b1ae419492177f70930a115bb48009308948a694d02400a2286b0ca490a06ee1445562906924850ddc2442c6a0ca490a06ee144512044024424e4320d4a708ad4e6fb60052653845686b98652485f7f70a4ca708adde9001498456c539069a485dfdc258ca708ad8d720ca490befee1498456874f59009624adb46409d6314834924286ee124489022012452018ca4b108ad8d720ca490bbfb84a5b63506524850ddc252c001847800b12834944286ee129325041459d06db8a847ea341b7ca000049415a8ce9a53409002842000027424a86280308900107c4ea12d8d2a8048014c554518e00c21c005d5e1af49b3b0b3d82aa434edd9345358ba75b0d8c435e9227b2d86c6a157a489ece80da3b426624),
  (0x1b8d47a2f1f0a1d1474f8a48442400d870659,0xa4b6c6118387b3acc66dc392ab2d9b18573ebbe4b4e819c57d0792c2cc004c2307096749140d30a34000049c15b92002008094d04801321435865248506ee13212504298534000049415b920021f0253412004f1435865248506ee13c400004f131a8329242837709e214278b095340480159435865248501bb8565a08affeb0e99b3bfc00274e8000097080568ae9a5494045c0009bd95240000298843004402988a560004dece81aee4d3396a58c4c63e05fdf73a18c400613a002cb7267f5e52),
  (0x37c7714c5216c5d49614775cf5d4ef0f06b0c436a,0x2942a6809002b286b0ca490a03770ace98d4194921406ee1590a9d7eea1801100a909280030d90010d38adf5800005084a81b252e133800024502058f9d8bcce606a0030d300151c1dab99cc3350018688009cec86f84eca2b7690012f0555340900294286b0ca490a06ee14a125a531a832924281bb852844f49aa700004b4194e115bbd200298ca708ad4e6fb600518653845686b98652485f7f70a30ca708adde90014994e115bbd20028c294e115b1ae41949217dfdc28c224f52af76700004ac194e115bbd200288ca708ad4e6fb600508653845686b98652485f7f70a10a538456ef4800a10a538456c6b90652485f7f70a1084cdae35380002520ca708adde90014994e115a9cdf6c00a6329c22b435cc329242fbfb85314a708adde90014c529c22b635c8329242fbfb853114cdae3744a708ad4e6fb60051194e115a1ae61949217dfdc288ca708adde900144529c22b635c8329242fbfb85110bcd32754d02400a4a1ac32924281bb85240000292635065248503770a48b717512740f56f9551a136b00000a23ad8000052852a54564e662423070e674355b357d0a92),
  (0x81c34a67f5251c5eec44a2d5e476cde22c479,0xd00002488000125045b848009282000008a2802c6a0ca490a37708a2802d154f52984700009182422b76900123042300008a1803163506524859bb8450c019b5324dd1145b848009082069851b08e00012e12115bb480097081b80cd34a681200511435865248503770a225411a1b2704a538454df2400a4ca708a1ac329242f9bb852529c23e0001494a708b1a8329242f9bb852451e1b2704e80d86b0a1328456ed200258adc24004b15b920021f80eaa21801100aa21caed2b384a98470000922000087a02c617719404fb49cc22b769001295b8480094981632809f6639db850230000898803163506524859bb844c4015f8651a00004aa0401b8a3d34000094c08a2846000112d0062c6a0ca490b3770896802d095e0252a500002b3a0000143056e480086603aa9a02400a90a1ac32924280ddc2a424a635065248501bb854844ca3f2f52b3a000014104a6809002b8a1ac32924280ddc2b8ea635065248501bb8571056d99c02b4ed8222b42252faf211),
  (0x341b8f07a249289c812ca911f5084565431f9,0x68039d7bd580f2b961b66cf1846b0132772e35b1b9777e0a772509ad80234e04570a14dcd444ad7c3385b60068c773efb6baf1f28bc4ad7e70e94cc0836e0013d80034872f039af80027000d11257041b3000a2600340872f039ad800253e039ad800225801a42c014533020d78004e00d62003109001218a00c4240044495c106b4002f00d00872f039aa800253e039aa8002ef00a701ac520cd490addc1ea200a184401ea200b1a8329242b7707a88024495c106a4002a20294cc08352001181a540a18a419e9215bb83d3c0121e4401e9e0091e57041a700095ec0834e0015ec1a00010260116e4800813009306aa4c0114b004683588524859bb8452c0123cae0834a0012bd810694003b0d259140000045240163506524851bb84524015ec6800012c611c00024e0908adda40049c1118000451c018b1a8329242cddc228e0099ea54),
  (0x8c8142eaf297bc74c57b97a696a97,0xd9b00d38cce9cd45e740b1bd4343965a87a34d40c3c2724d01308001344b6834a736530800139a550694e6ce809fd439a64d602333f54b6e52d80a467ea96dca74c18e3807491a00797402193404ad82cc46ca58c31e5a776f5939d1e5503409c479b241a0111e6c90),
  (0x5154541e3b3f234a5357504d2e21609a8,0x35b302e5581ae402c5189ad9b04a19424e8a502d45b66088c393cf8471026a3b50a0e0687c0007cc09a60d0f8000f88191661a72812ea3409080012a175cb9f4d1a8908001261b118bd2549c2000511d52c951ca9669384000a4dbb5db6afa74000001244b1d94396459544c18234e815941a340938c88a80ff0512f3a4c9340938c88a80fd0672538c8e2a045198ec6f932),
  (0x3e3e3f69a195c38a4442487b49422a328,0x69b04ef0893c03a5a6c13193f99057cec12d6bdc5cc1011d726087ab8e011704e281a37286b9306350f57dc022a098d18004541030c600b9235c9821eae38044c10000226092803b4871cc9ae4c18d43d5f70088826346001110400004f100c4a8f0af4b6d98d1800478400011e16a8558d48fbd79db6c45558d48af539d6d982cf0c1799a9341b2aa1ad094bf35cb6726087a871c02928338c297103908e86c29ae6699035288b62855ccd3206a511d60315f4b4346028bcaf6c8),
  (0x70b98333699b3f5d529df7ae90b77,0x36d82a1aac155a74013bb73924d0078ebb4c32d805dad71b453a04caa34024da2b4d6c01d6238c04b1b00d37fbdcc434e9b2948b6051a6c8470000930909bea69aa9b000009108e1b2004a926c847000096238d17232ce9b6c19e1ab496cb6d9948c35692d9d0380834698191f9b17b64),
  (0xd07c524156ae604592a0fc6e2b1e154fc3a9,0x340d540d02ed541a0182b3550d022861561588d5468000025c2c6860012e1000012081000024902b65ad3653c0000a22ac22600014212531a18004a840d100de62529b1b86001496340c0029308b1a660014c58d03000a62000024c2061826e850ceb60000244204cdb94cc8cb1a18004b100a5cd1142a75b36089b724d4196c6029733f8ba9d058a9521d1ad99412176e2849aa800001321035ecdf9b2da88000149a010009e2085a5ae06d1a75b0031315324d2),
  (0x672b765ad1634ba4b1b39879dfd07,0x35b074ed55d646b6c2506983a0fc2749adb18d060013c418adbfe7c57b96d9a00002688196a2f7fae60476db6325b9b3e9765f8531d6d80c785127baef26b6c04b3b07580d445b630989070fe8be54474250e7c7007882f079a0d0f3ffa4d90d306367ff49b234d8382a34e9349a02a57a0399bdd7ca9347c63003f175a01e0cf5f08e80ea177aff71222d8c335d7ca5d737db351),
  (0x588eca5d3f333f2b313e38296ca54d288,0x68c6830009f0f285e73e126950c9830009d092cc0803fe06169fca356549844c0002921930600136100000a6330200fe81a553f946ace83260c0026425e25ea97b4b36c0f305c09b6bce816eea4e7b52c335c3a17cdc0023a602076bcd34d802fcc8425b6d9a4384fb2fccedb674b7af3e74e80453a3923409250e5638042414c6e47fbd93409c92872b8e011464943958e0107067349c8aaa5b3601a6cc793a971311d60cdbb9d0),
  (0x8e9646486764416c6a3e3e514d2c484b8,0x129e0000524261000274212332d2297ca398e8e53c0000a629840009b084acb506f47e6c45a0124710e18a17c98ec0f311d064ccc3f28e8d9420009a212588ef402a8229840009c84646227a557cc231d2500327570615f269b9c00009e209937bf4a1d17116000009a3a08b91d9337c80ea62f2e4864529499a8e81ccd18c3c8a089adb01bc06968fbb83262db028d01a5a3eee0c98e8b853a4c5068c2800008540a262868000221022457644e8),
  (0x67765a8631394b3b364b1c283476b9658,0x34c68c0022a080003c080433a8683223000898310200ffc05369c0d1a0c68c002220830e380c126b064460011e125881007f6036cda9b265a02da7536f69d9a3015b0a05dcecd80aeb2d426682411d0c12e5347c61a5a0317d501113ce361932ca79cf380b11d004c50d00e156568d14500b973e24d5494e54e51000266083a599a1b0ca9329e0000531253c0000a50a61000262083add851ed453aa84e5100027c213a2ebcc9d2),
  (0xa45d5c5d1237672e7796a5972a352da68,0x5200002932a60000525984d2aa6e2e014f873c058eb30517c0dc147819d28768b581ad91cefcc3a60b1817c702b283be9719f61cd1f1043a1c0682e05fa0570c0d3c1400007950080007fb008c1a18a70a0d3868c68c002220b1a300089408314a28d35634600111810000446040001e3c023613d340c98c002210330800134660401e3402cef0ad52593180047c19840009ccc0803c58068ef0ad527402b975724d0026b719ae596ebf9dd775a69d49c54078300829d49c5407e9009765e7a7cfbb9),
  (0xde803a61603839262531623e1b2833398,0x1ae4c18d43d5f7008f090a02804784000004f14280a0119043a2ef096db21405008d080002342d607d31ea4ced9b229f4c79133ad8688a870070c0baaf83e24d6d8720801c10337860b38b2db582ed260d069d8a719376221bceb0342c6a1a0c14de68d606c54a26126b6d88728700728229e900565b66065534e0fbb4e802050d607142c68d661275f05249aab301860b2e32),
  (0x5d503742407942665b4835484368bca68,0xf400002688ccb026509d2bcedb66c575a003d77df88e8193dffa73ea4d618559fcf5bdc1cb0cd48cfe7adee0e743820077c0a1ca1c01df02a2b3d891a12b3114f2ce70b26908b00009e2cc41ed846673a5a00001345985813284e90e76cc33ad001ebbee8474027bff4e7349a1821d411cead4444598a55411cead444475c9831aff900454128a1e2a8c35c9831a87abee0113048501402260821405008e828320a35c9831aff900444100002220825000023608d08f4),
  (0xdd5ecb3a3e78c8368113248958567,0x253c0000a49301002560a5b523c9d0729e0000518592b0c835a0e53c0000a10b2dc96a09c021255dda933a6c2b201002460c863fad80000908212328054090826da31e4e89080012e1921422804b85218f6a602004a84b96d18e274099d468048cea680917375b03542da87a48929fccece80454caa35894668a65535a11600013c4668388a9a),
  (0x5a323b445073485912172037a366d84e8,0x3425ed772007882df9ad120d075721c7ea434610d5721c7ea468cc74dbc4202a222682a0adda1bab95d6831524a3e34801f89dd7ce106e3c3d51d01c9b4d64719262a2d8c2340bf19be8fcf78448e8581a02f83407053c3458a50aa8542c6800002520800012181428050090c08000094c0acd5409794c59008012081225caa920000014c4000029420000141050a00500a50c8040097829534774152402004b4148c3fa),
  (0x619c3a29202a498f7b4c29363237403f8,0xd124b1aef20080408266a75a689258d7790043c14e49635df2008e22446c4096c682924a8f7e332ed7ad8929d0137750d01c770e12349794cc49bfab024c9b19600009e319600009d09988ce119c5354b400004d100001361330f19400dd85ced99867660c1309f108e80f0f0bc934608786ad3132cc5230d5a6267580a0e8469c526b00cf5b7aa39b3963051b5b7aa39b39),
  (0x56243f3b4a84bf542f292e2d333ec81b8,0xcd8269c7f28b46ecd68dc77e140e9834a1400021d02098680002230224578d10a00a013e1e52a7534aa68001e38089489805009d0a160da6a93089800052534000f1404000014c489805009b0a960da6e808980500990ac38b80960072add4f19d02be51409135fc110fc53ad8081d9bf4d6d802f0b3125b6f584b7d41d8ecd2580008d0ce580008d0c6580008d0c900011a10a7d2cc65d4e813028),
  (0x36332322349aef376a4269636a3f643e8,0x1a001c262062e92c49f61353f39d00e294a1a00a68f468228054a19926c6740001445565044943803af805f29e8fec6519d00005240000292000014217c0600028420892870075d00d229e8fec675b097539d68a96d9b7a0000264228c5b6100e573b36164b06053dd88eb60892870075500cba84cd7d4b6cc0002142d8a316d6be5cdceb60892870075100c63468bd8c9a2ad80e667dd4f4b36d420000a489b617222023e759b16e72ee7cdf2),
  (0x447499985ea7882f67312e1c272a5a7c8,0x343050000f220107835450000f1e014280a0111811852c348a00078d00a2400089824440a011081259451a450003c580512000444122205008f82bc58e9a05400008e8232a8436774942801402924280a011b044280140284282f12ba719d010a0280464110a00500a628386c7b632d04d18413253b10e50e00ef20113a08802fae740030d8f2964e1256ace9f4e8133a86804960768d0131c9989340000022422aa186c84cb285014023888500280525064ad5a2fe9),
  (0x7aafd7bbb7a83d8499b3f8b290b77,0x1a0e0801da0bcea0d1140c66da1a11400047862100389401347e3e624684500011a1442007118032085cc064d0d400008b0885c25f9d22951100002243a2b5dc7484e73b6c06e7d46444c647c63a0316b7d5a9b372db01016bb8e88c4e7458565890d3034a1d266b235b01059dd7722d26b61915784bd2cb3cb6d820e9bce27320111d06db74069302839adb740),
  (0x7a626e6f7e8cb2337f585966674c3a4e8,0x1b600001c9200c02530d58653a60538eb9f80010f07c50000ed812c1a0e86000434140200764092c228683a180010b0500801d702b6ac68d39e300027434a0001c8200870f0f09355074c60004d8530801c7e00c75406feaca9319300005241d3180013214c20071e8034ca80dfd59d037430e0b0a5980004041000009a2daf5985e1d9a8e61c20000272596ef1af11e74070400e350053fa9b12c9a1ab9f80010610859faa832e951173f0002042d15acb85287f9db6020685f46f51c911d0058673ac369cb6c0233e7dde87eab831),
  (0xce3825797cabd088443f20323b788f3f8,0x18d3000848000425c10039a401439438039a40155a37e18eb388e83820073602f0688a0a194344500011e118d8e400e5c0492b98d1a2280008d08c6c720072a0298e3e049a000008b0b1f8003930155e200397c012161b2046ca242c7e000e440400002928500280525e2003974015130d90236740c7e000e3c05e200396c012e130ca2d4b6699456bb8f0e6ae76c343984a851e88e851a2e869991a2e1c091accc837f48999935b6c0850a00e4f005550e11959dd4b6d800007268028500280525064faf200bfceb6006b6efa7e672),
  (0x3a0d4c479350f8dea83ea5d0cde1d435a0809,0x36da61003a2401b84ec8f1a0dfa54740086ce5d7a91a00000e85005c2a0e886c77268091902a03a0c019d85581fa6db08b400000e810044600e31ac9243198be8bcbcc85bd475cfc0008382e2800076202167506b9ec6f8004141634c0020a098dc001d78085116e8687430002060900801d680924304f92343a2c6f800404118d8e400eac052afe654ab26aa1d0c000870900801d480a708c551da5480000a4ca980001490e8b1be0010a118d8e400e9c053962e91d0f4e804d99b5955be598c6980040840002042c76000e8c0750a00280565c20039bc01d5eab49baa552e11ccd6d8fc001d080bc400736802e7830002a8a1c3b2adba6eea31db01c650a80e6b004dd9c1ac9f363f51),
  (0x88c4e0de3f4456546829bbc3e0df706a8,0x6c13100013944d43803aa4018d7d321c6ce831a60010840400021080800075380285005009b0a0ebe1a686350a350083e0285028041f012a850a00ea500400004c843c2ac89634c0020e80800041d010000ea3004000029285005009e21e16fb8b3adb61a6d3f0234cb6c6c356bf60f1d6a743cc81501d3a0080d67f4d000003a6c01787469c12d01332054074c802fcfa6433991815603154e831a851a8040f014281402078090a1401d2a00f2a83b28d0634c0020680800040d010000e930050a014025428396369a0c6a146a0102c050a050081602550a1401d2200800012610f0788258d3000812020001024040003a3c0100000a4a14028048843c2dc47675b6c224a1c01d1a00a653d02eacb6d8d98400e8b00696eb6fb9169),
  (0x9e3ca204f50158acad3796564a365311dce39,0x39e85062805250a00500a4b1a60010060100008030080007648028500280538502bd61d6291504c7418d30008010080004008040003b1c01550a00500a50bcb3e15e2bbe6862c6a146a010fc050a050087e0200000a4a142803b140100000a308447005bc54ff451d05407ed8fa62f814545b61408000a4d02007608030ca37ceb6478c6e2e3adb6062aed94b0fc645716db00e7dead1dc2c0ac723a0f32054075d802e32054075d802033e15e2bbde262d00003ae401707d17092c78782a3d6e00849f2ba0119f19c71dc85634c0021780b1b8003948058d428d40217808f78340002170200010b40400072700a140a010b404586e8a00010a81634c0021580b1b8003928058d428d40215808b1a094c6a146a010a4050a05008520242850075780262a85329a10a00a013c4c6980042701000084e020001d5a00a1401402620a0bee1d4d131a851a804250142814021280b50a1401d5600800009f085125649),
  (0x2c8f072341dd90a4351aa41c2c2b44dee1389,0x6800009a2d8c3bb4ac6dba76c578ca0fcb62e75b0263faaf76c9ad9f38e0076a5b189db5ccfbc6a70ebe0767f0005475f03b3f800293af81d9fc00141d7c0ecfe0009d6c0ecfe000956c088f8018a5a4110d18803414f80ecfa000840b400d05e1c173e900683d8ee20be40358dc001d2c032c0bae029063b6e2827e620358dc001d24020003a480400076a802850a00ed500448edb8a09f9881ae7e00043c1f157051a050001d1c0221356f49fdfa76c9106b9ec6f8004341634c0021a0800041501634c00202c02c6e000e8a016350a350080b0088f48dfc0c198a1866886b9f80010b0400021608000413010000809008000e8601428140202402273f786c4c6a05242788d73d8df0008482c698004241000082202c698004038058dc001d0402c6a146a0100e0112842cf8a7a19919a14084d073c3000288aac6a146a0100a0142814020140242850076580222a848af12945d2ac7991528c2),
  (0xa739232c36373e1a282e3a3821253e638,0x6db419ae5320ffaa045106b8c001145ae1199bed99db60163f6135b4e85146350d1b34d44de8d6360cf0ddfc935b181c3556c996d8322d50ae6c553a01aa869836a1b7469b0586ea249ad8c6abf3e11d96c6ca25f9f08eceb0dc81435b0ecf4d1a4ad8c49e1dec126c658000278b6311986ad05b2),
  (0x1d8b8a8532f8f47622180e070381dca9652b9,0x6040e3329747fb9d6e9411640a35b84700009308213794d3556c000091081c363009525b8470000962071a2e3659d6db04bc35682d96db6148c35682d9d01c3cda3581af0c328935b04e61a9dfacb5b03bb4abbcda7607910507f30e754ae28215a36a869065320fcaa04585066b94c83fea811614194c83f2a8115044194c83f2a811f04ae2f74091a00002242d71800224200008982000047410fe93e332688329907e550238a0cd729907fd50238a0ca641f9540888220ca641f95408d82ac220e1552),
  (0x5cebaca4adaf5388b1c3636995387,0xd024a91ecc6760132ff86f22e9d120040248b5d21840248a3a2a2094c40009497249473a33a0b1431a8d664a0e2b2b3d359c22c0002788383847f812f4c00004d106a3f2c5ab39b6db11db657e6453a0355197249acc08afb4daf65983a45f69b5ece801aa8d00b3285d340488c2d92d81ae1254711d9),
  (0x1b0e488681f94042261813d7e9c83994f46c9,0x1a60d743cdce6469b070715da1293405447a04815c4dca927d221501f8bad010d5b7e44740750c2cc765b116c61baebe5930b2756a8e82b6cd03404d6d9a0d0120acb6cd0d0e29c2a215a22825c91a000009282d70c0012504000091408000093c08690473d9342ad70300051112c840009183ca9cafd60c674a53c0000a4ca6d76300052529e0000531988001210653c0000a50a57162bd24b7ce81cc40009708db408d3d021ca420004a84000028432e105761c2811d0d929e00005314acff8b6821f2),
  (0x32332022448b764538393b38353a4c288,0xd70bb5a285da4c71997aa043ce809b8a8680ed45d1ad8129cae38785249ad835c18002788d7060009d0b559aeb86cb66800002688000026c26a757b66e9db06ccec122f1f45ceb008afea237326b600cfd52f614b6013149db5e994eb0114fea234b26801cfd52f574b6027693b6bd1e9d0f61905501e208e8a0d078fa5c90),
  (0x494b5891cd5e39333a3b3d48bf296fa68,0x6800010e81142921d434000111811228b313468d7060009f0f2854baa12695132000f1c05b30c0013a12542d3d261aca9308980005244c8003c5016cc30004d840000298a954f4986b3a06cc30004c84bc4b8765696007982df168de740b76a45bb69175c39283dafc23ad8081690a841935b600e7917d52a5b6db433b05bfd767734960002343396000234319600023432400046858ab6a42274022e28091a09298644aa040204346e4c52193412530c8954087829c94c3232a811c539a4ed01d2),
  (0xd31776ca51a54e52d1ac6c701fa47,0x3610010087824550bdc91467223a256c0650eb6377e4d373400013c4c347bee7fa84988b7340001344da922b2ddcdcfc4c7607c7eb16542298f3571d303f90990e4e551134d81c05754e762b462d9b658729cc43d2f2947402e123121a01642f8d0991a024381f5eea4d00a939adf37ee45ca53c0000a492b660b9a4f8908e8095dd1d64d7c1112465404b1c8ea31d3e142260),
  (0x5035394a312e23223479cf693d67625e8,0x1ae06000a48d2fefc9553a00784becaa52d9a2c290c15a1cecd8124e31917a61623a00386c71bb241a5fdf915a740212c286806bffd1a03143730e649ad564a52a0f810083408836e33eab2df018000a4b00000a623e0300014614004020b02215708f15653adb1a00201048110b3f0bec9d2db006ebc1b437dceb6c20f81008140873e3b1f552db0800804060436b2be0d3ee740c7c8004020473e3ad51d2),
  (0x868b825d6e6d1915284472999a5e8a378,0x1a74520004f1350088dc1124a12ac453a2681d3480013440963d0ce04e93b780317e2e9a40009c829447a19c09d276f0062fc7400169a724501c120f36f89acc02d3b93c72c6d9a0c6ed54216d8042d5e95b63c6c90b87bde087408e01a0380d0e81442c0d00003cd804682960d6b8c0011906450000f32017429c34224001e5c02d8980022e0c402011d812d9251a112000f2a016c4c0011506201008e40af15fa6815000011305ca830d9db25491ae3000444135c0c0014a142851cdaace802a386c72632),
  (0x1d9a09b325f8d0e636178fcca392986c5c309,0x3410020085829d868894864414c5cfb84241026146829500200838372e8d3537a22521a505317e7dc26c29c911290cf8298bf3ee136154894864414c5cfb8414118481292a0200052402537a229290d48298bfdf70a4838d0f42eaf53a0006fb58c165a000013440000438478a5ebc39fa70055b9340f0f9d000552fca49aab603a597a2feca92dba70800149029165e8bfb3ad8138adae03d2cd80002120c0b7fa21273a05b2834005657d890d00264fa6ec8),
  (0x912a85fbcd6350a372fe42a70c9c7,0xd01f0bfb4a356cb310d601ac09c9370176a234c06b6c89de74b7b37135b601f29049d7ccda8446916db014852093af99b5088d23a1c940df99e40d0155fefe83ffb98834041cc25b66b115ddc434c03a3a56218142b5911ac032b0029b40c10617ed89ac30b21e04e1a4b1ea84668b66022a10f2e7b042d328aab4740601a013301a060c0d1a2960),
  (0x545c343f3d3356846250508758515d328,0x34000004d1011579571acb69900009c805db2346f7fa758026b6facd935b0099b532211696c30a46d4c8845a74042912633a0680003fc13140fc44fd641a420003f4140400202082de850cae2721a000008708a5345a235cf0446b6009d576a7511d406268150668171ac1d964516000000a4800040841522b28e3725c8471d6c012d61eab27564fece2da0445ab497618862348ecc012a22d5a4bb0c0dd664740d9a0094d20),
  (0xa5111b46ebd71c58d214d826d7b07,0x6804c02009224d00b142530080252a68058a13a005943a35b0192b2604935b184c7223819682ed67d6c2918ccb2b978e740dc94343011d833a35b00b30ebf4935b36c0fb86ac9832db6db6d90f76958c014e80f0400f3053aa8340baa86b6c0e14e768d6a01ac6ae24),
  (0x72796328edcda7614dd37b5fb2dc7,0x360d95b6e67e6d3a0125d46b60267169a6b630911e8a25adb6db35249522766763095929bb98ce80b7a8d0119a0169aa809119d825b00000a48041c951dc4674c30998f1cdcb2c362918f1cdcb3a04283c1003e60499bd0d06800010f04514782007c40a679e09b21a000022609283073700b4c9c8d000000962de8e65f941044),
  (0x86f20417e4e84fdd5122e76ad8b17,0x1ad8004adb2ee98b4b66036b88e1e19e75b0c0327e76c1d935b1811eab7fdaba5b183a36ab7fdaba740786b8a0042bc1003df013c6a500004941029596a14d4a00009183a80000026c363076b600004841d01096d47e2649521236740d988ea392db60151f6106eb3ac01b3769d3598090d89525b3491fa85699),
  (0x4a4d32591d296d801b29293a243439598,0x34000009482a808029a9e200001492027fb2e4e9b002eee3625b026008026c309144dd459d00298a6800960aceb1a00004a840000134478b91f093800011d0403c1003fd01455fbdefd5d3a0036534010afc935a02dc86b09d98030cab2ebd6743098c8a3433293115b4935b0a86fd066365b3000002921e6687fe56e9),
  (0x5e648763606d5221456124728e2e45338,0xd6c0939b9f1c976f557e7b13756c071001ad132f16303be8b6000014443421b5aa7ab0972bbdc0b778ec07590d2c51ad3a216f13021d600f55467ea5277fddc7fe2db304cb9b10c246eb5807d51e10e83e0514cc08de6001181aac14060dd85000010a40497868000239020e14000213809e34145d147346aca000048604000027608c16aaa2200001421000024103a000013904136ab700474ff5c09d0000025a0804023d4d843c4ff6989),
  (0xab3e8b93b4aab05a7124ee3270b67,0x35d40c000a220769ff8893d40c000a483456482c675b30000097080f755f25b01ee497cb6829d00896a6873c3000288aa0110eb583a818001490474ed6389d66018383d92c0087ae6f4ce80529468294694a6800001361540e110e7532100000a4b9e18001490504439dd000002788041dac0966d07ba0803c41503d7bcc36730025942d3a69),
  (0xa35e5dbb13ee5b28610bc453a5d17,0x1ad80350be2a2c4964ee2db600af875ebe63930cf23ad80ed80eed81b635135b618ada85f15161a971716d86518d42f8a8b0d4b8b8eb60c7b603bb5f801944d6d861a3b3a35414b1c94e2db0cd483b3a35414b1c94e3a02c1a026e1a0f14958d018a00004b412cd03525baa88e800009f0838d332da4800009d081b151593a1cf0c000a63a81831da),
  (0x70446150353948413fb62125457b633b8,0x1a00008a820f0200fb404e2354091ad88a0263e23e5cc9ad800009f08651384054db52f9c074ab0605892474f915a36f19bcb88e8ad1b78cde084561cf3fca6757625dc758085d6beff973e5b014ad6beff973e671c00046651c000466280008cbe380008c8153d800864d019c3a86b01dab7a35b0a518ac18787e49ad86a000026c20000131045069516cb6db1a00001444a3245645634ed804994c25b4f9),
  (0x5254747a838843a7464e57583943482c8,0xdb3614a7660936dc8b0c7458a7ba0803c580532283439f80010904f0200f120148ccf43473f00020e0800041c1e503170bc48d074b00020a0a408004a8416b5d284cc9a0e9600040c14810009308d6f33f3ce1a5b01ac78ccb2c909e7d4c742aa03ff017ba10501ff809232fa8b7ac8398eb31823dd04257f7e5b6011a09426cb12e218e800007f202082873cd8c8d00000fdc04033bae7e4a4d0027e7125ce396021e1dbc955d8711d0781007e20274eea0d7140e3ccd0),
  (0x242b97388052293029452d38443829418,0xbc42536674004141889466a0000acc2728b9efc000ace810cf1094859db00ede4f24b29d0845cff00024c200004985a88282692da0080051133bc4250c67d35a47f553a006ec538e646683d1a1a9d03c0803cd80518d46b6013372fd35b02512128d84bca8074544687485676d81b274703da4593a3809d3adb3608b7e5cd8b2),
  (0x6f47555f4654504855515f8d8cc5adde8,0x340000144441a4c105a4505ee5b8b4e82eebff673cf891d0d809a375acdf82b84716c60757ba2d0ead3ebb575b1d009ee97d66b96d513430ead1baceff823bdb8b629468dd677fc11dedc74009ee97d66b6c45134307568dd677fc11349c5b0a51a3759dff044d271d7850482bdd0401ee40244c1a000106810e7e00040701781007b7009170d000082c08000080a0362bdd0401ed40298d00008240873f00020180c22e7f80012905e0401ecc0294ea68422e7f80012704000093820001ec403aa95821ee6a1173fc0009282000049410000f5e01d00000a2200000a3084ed4c09),
  (0x595d5e31401d524b3934283d3a1b558c8,0x68e786000531d411d809e4b5d40c000a2201da33503433b0000052586c8567919ab94e8c051af158cb6c1872923550d2a74017251a2530800804128048e4a6800004f13185c88c3a9a26d312cff104e06758fca0bece8c625a8da6b36cd8b619ce44b36cdb52c339c89d013651a00001f4402a531620d94d6a00003e7804000026c20000262087ce3a),
  (0x2f4349515b142d80304e3325342850558,0x6813271da990d03620e64a4acb791a066a5bd38ad75e4c4d03661b4636763f977516d8364949abb97ef0f79f71d00f0d3c51e1471c6800004b4173cc00096820000126810e69a865045b45511000001421685a7fbb807447c8739674008fe1b58025e3e491133a06aafe075a280020144477b3d5413b80080419804920e7d119),
  (0x831dd289b461736cd60bd6e9d9247,0x34c07cb724dd69be580d25b286799fa2c46c619fc42272331db14048150d8a00023208085b5574688b1400045c1016d55d35b06aca438674092d8000002888000050874e0a1a61b3b18543ee09834eb601614004ecb6d862550fb8261d3ad8c0c185001332d8c0c958ec2653a0364b81535863620831dacd4ecb889),
  (0x577838202a2e4f3f215e7b683fc23f338,0x35ce0000962c037c00e94960000248eb0880802250259552c02ce30677f35a9254eb015c946b6cc22b929adb362c5d8d6d800011b0740db51209db3631424a819b33a035eee8d0000239022948982d065d935a800023702000004d8438a15d98296c00001e6e00b4829892c70c5cec02462c23094711d3688400231026880802342a64222a810ee0176e49bebefcb0c3593a215ae508e80c4246350a4),
  (0x80357e2a4382311f484f592f3e4253498,0x1a884002358088808022380f2ca731d13b11e85eca9329d1a210008ce0244040110c051d81384b011f225859d00000026422fceb5a884002308084404011e8155ee9cbe44ec01412280964e9cc644eb2440004a840fc96a6b6a910001261068b63ad800007ac803a1e2da8424ec03253d38d9d6d98d982239da4b6db6d86ef13c6b19d32b08808022b02667251a0000488404c79bb24),
  (0x42402a313c3b3536328452847591294c8,0x35803364df0ddf6f2cc053326f86efb79d00b7bd61234008cdef5849a03510b18b70b65445a2a205bba7a701a6a48b81573a003ca02b8aa964e4fee8505d3ae41454150010081f8030020084300b61a0000453014853a1461c68000114404000091c0ac5000012d810e69a800023980811400004e41215a2a88800023880800000a70800009b83a2a003bb00d397c09d000011b4043527f05a),
  (0x421b4c5023212d245fbe6586522e545d8,0x618c2eb5317fdc673a013653400000fa9005a901b2be9c0100000511d131974ba6ee164e8002e66b408e9bb9013a4bbd8633b4ae8b00022302028aed02a340000930b9e60004985d1600044204000002460ec7e4d24d54910001221013dc485baea94a780001492640004b10127c654a7d7173a48800092206c3fb2959135da6acbad3ae8b00022e0804bacbed1adcf600045410160cb47c64),
  (0x4b3148a1d02924823d412f29293655388,0x343a6300026883c380d6060c172608274000024d02a281645351930000508494000118a0114a00002660909915193000053100000a6200008c300800000a30800009883a29f63ba00d2e9609b0493a919d0e9300022280c8200117a0101f95716a2ec02062b5ca913a0000004f112745ac3d26a5d2d138d0582d159d00302743a682a0e93d11f65408000a4813ea67123de9d600ed9ca91c52),
  (0x192d8a466413722aaa71b0cc68543934fea19,0x680b005b05401ab700a000c02400411283154bf706012002eb00a60a8069b0006ad400845e33d01a6c001ab3002e7014b6ac5920681680b520294cc080d7000477ed76641ae7b00023480d20ac205100100853803002008158024e669721d521ae7b00023380800023380800011be01050540040214a00c0080205200b75172507dc8d0000090602e78c0009b82e2aa1461a4098ff2121134000024080b9e300026a0800009a834a000013981055ded95049083146460000ace8000236402094000028c241412d2f025e930518d70083449ad1aa105c3cbee3ae9300022e808075531f14be5dcea9a91d800022d80b0cd14a2bdaab799752d73634914d68d2e5db1dfc71d0aba63000264207768ad4d000eae5454973c3000292e98c0009e20a39a2b534003ab951),
  (0x2c9dcf6572da04be6024164fe5ecc964b6609,0xdb01ca14aca3ddcd200e58e81d148001345c8e4a7f3f3aeb2522d84c00804e4f907b4562d5555b84363ad8112c19be74f9160c7134d56026b0825ebef7c3c916da8400014960d5352812dc5bcf9a12c75b630233ec5cd41c0bd36b16db30b66ec2159815cc3d7e8e80335129182876d446b64a00cda21853a559f7135b39900009e20d196176bcc35dc199166c1b031e3a082293158f723947aa03085937aa03085927aa03085917aa03085907aa030858e7aa030858a7aa030858f440610b0cf5406109c0c07440e2211d6c0216ec43a4109aa43226b6004694edaea41c4ebb62db6606cde3f3bd1306f1d6d1),
  (0x2f557e31414620262839438ade76706a8,0xd1a808224849a1800001344514c066eb2d8326c001e433080013934a9a084b5a74300e98ccac9adb064f3310cd3d2db6066197813129fe742ff1d034085fe3a0d0108ff1d0d0f1434608ac64680628ee0c4ee0ee4d55b2514b38a01009882439c28b07f7d08b00000a4b8ce800029888ce800028c33002013e122c3878247ba9531d6d84e2804027426fbe7411215b98b6c26004026c29766a4f75c8631475b0d30020132142e19216ac072),
  (0x771c2c982e24776424612f8347282d2c8,0x6c1946000f681a001009ca6d124589d000d54d6c02c7ce1ada0c6c18803cc13e0c686c002a980c4dc83e09c00ca9219e674094120535b064d8003c206610002789abfc2d6b1ac001ec20001ec22e449448952f462ce8db1ac001f880007e213dad34d8039adcc96e5183d0c9b54fb500a8602970edb9c99d18642a03090125281a0c1124241a0750449090d3048224848),
  (0x527a3a2a3960492946467489bf5038348,0x68000002588a71cba8c65926000f2c0642000491db544a64c9496ce3ddaab96c23a0185276246b602479509859359b3d0003d1041e6ebd6394b6db0375b5f364a3873a161456940d0c6b0007a408ad28341e0401e702235a50d07810079409917aa032d01764be8d06358003c6040003c6054aa2b86025792686ac6b000784080007840800004d8400004cc1141897db2d000002642248abac869d804994920bcb9d002c1c175d52),
  (0x4b0aa2f7750afc8446150d45a371a994aa7d9,0x1936000fb40661000273300201310699e15aa4e80372eae49a8494000288be51831af600144557c18dd80045c1000045c1000009d092bc5b8cd72ca1250000a4be51831af60014900000a4c64f831af6001497c18dd800454100004541000009b080000531a05b8cd72ce81ed64360011304f931b0d88044c12cf8e15a54b607c18d96c402220a307c98d3d800547805eeebbe65dfbceb6d812e7c6fe87a5b6db01d17f3bae614e80172e4e49a005b4152b9b2db7e882c5f4ea865a943e9df91708c12800608e80003d416358003d301092943432b1ac001e88086b5cd1a06498003cf0190800122135afb2d24),
  (0x5551547c713e2b54502848838bc3a9ca8,0xd301e20038c1453f0bfc96c078800e10544fc2ff275b01c2003b8495e6d2ad35b01e2003a85cf180013c5ca0096c4b6d038400730800009a262926e8b3b606675c1e4ec94e8018d38e24d603c400723136cd17832d80f1001d26b83c771e9d0630d0480d6c2f20a1091868240d00007e40b1ac001fb80843a638579a41a0000fb810000fd40430a27a1d50e9e444340001f502c6b0007e6027c18dd80044204519c48f1596cc4686ac6b0007e2020001f8809452ef3daa33df44371340c9b0007de03308001346600402660b3399c6eb6a30e40f22),
  (0x322c4bca48e1347c130c130a87a4e9d4524f9,0x1ba818800cc2010cdde4ac95e5a0508000288a728c1f4fc00056b8065a4797b9e4cd11a10000524d27f1c8b820acc75b2a34c854065b00b500196c0270a6745adb2088b600000a4b9e180014910f635ca07a80568804cf635ca403d502b4402a0533a2d6d904474002974eefc086cd4c4a8fc121f21fd8a8e80e0d00930d019182a03278064c28d1cf18001361651142614d5426080027c2e98c000990a35f69ea9319300005242608002742e98c0009e2a57da7ba130400136174c60004d1589254922d9576e0aceb03500190c0288b4df4),
  (0x29294d3032194930311d4b2e2ba94b468,0x686d86198534a8c9097358000052419aa59f60c9d1b307e73e92d998c1334bf67438651a18f1001c38098a194d6660618777adb0092a73804e98708a35b06a00336804f108a6b6184909235b0c749092375e640a80ec8171902a03b205a642a03338042627a1a04020075c0a62627a340402007540c4c4f4),
  (0x37359585ce77ce4a213025341e2c30428,0x1ac02660dd200cb0625da22ae853a42940183a00800040b0142850075e0370a30d915942b42a002010240601003ad016cc6800012705800012181114000092c0a0020101c0601003ab0199a3000013e1d5946a00305c013cddab000013a1d00000a22000014210cf635ca403d502a1a008d0d2dc3c40074a02553a6a27403115f5b3062a9d2e13a3008893ad8199ad4e9389d3018553418e32124eb0186b6d0b9275880400e54064c28),
  (0x362ccca4642455971f1f8e53632520e84a6b9,0xd0a800004885a800c41004e108aa4b9e18001490000096267b1ae5201ea815370054108ba00000248b500187a0084479af1001c3402351841275ba55150010084e0300801c2c0318aca34dc22c6a159a8048c18458d42b350093098d444d4021280a22a1c01c24030b8831449a55b00002442000048414004021180c020070700ce3191a114a92dc22c6a159a804b86116350acd4025898d444d4021080a22a1c01c14032ecf716267ce80266ccdbe63b72c96620a83a3308eb8458d42b35009108c6a226a0106c04e915068d36382c1829934dc22c6a159a8049118d444d4020b809c160c14cb60132d76aa8569d363887346b3611150e00ed4058dfef6a264),
  (0xe1497628274c232f4247437e424c7b1b8,0x46460000ace8000050855d4000049204cf635ca403d502ab2009c73969880000123811a621b228133d8d72900f540aaa8026978ec8604296aeeaa011d0aaa4c64c00014900a6855d00d17af5b360b72873274100801c8c032614d06c000049c1186615bd000012504342bf7625188002460ba2c0008bc09548ccc9d04004021b80c865340378800e320131c32b360ccf635ca403d502a7a0098691a6e80e114),
  (0x5294d0a74588ea7ee43f412b0a176c9df3489,0x68c6980041c131a851a8041c16a00320401288834341004008282248609224682008010304c9415018fa00c7f32a219355031b134008082e594db3728354a9329e00005240c6c4d0021c200000a50d236cdca0d53a013666d6553b973c1800159d6350a3500830a140a0106133d8873540f540ab6802850a00e8e01d542b49baa552111d99ec539a807aa055ac010001d1403a85001402a8bcc3b2adba6d4d31db010e50e00e8601376706b275a11547cc81501d0402e32054074100a230518280525116360a33500a48ad1bf0c611c460f8b1a3b000ab2802d9c55018da00b651540636802d8455018da008d5455018da00b1b1340084a10c94e4b400063580200039e804c8158652a031ac0133141ae7b000226809a0a8528031a401000081700a1428039d8041815a210dd0d73d800112c04000112c05e150a500633802000102a014285007390080002204021e42f491b19600009a82a2b9e300027a0e8a30a80080409806010039b805b1a301f564d8cb00004cc1000013305cf180013b0400004ec1650000130814004020440300801cd40336a0e5c3d2),
  (0x5e9f82af4a546a6270656170694649768,0xd00000246099443766e8719340000090820000132142802804c847aa5f7302942800a0159d70800ede012b5ac7430a73a000004d1634c002110200010881099a195291b11c467260bf65baf13bda31d0000024421bc156a0fa4d6c11040082c0939927a4fe1bcb5c2003b2804ab395c73ee011db0e20801038128d43b10c988711d031b0340081409192ac7f5646811040080c090b06b1c2ae934a818d81a00402049adb8ce3bfca9208820043c1253af31e1b0e23a00e95d84b20e8911600fb194ede3627dcc7491485028042416200320c012b4a0),
  (0x7fcb9bb38773307e7a249111c5f2e20126929,0xd73f0002160800042c1000087c08000417012140a0105c058800cc1004ab96d1ae7b1be00109058d3000848200010e81634c0020a8098d428d4020a80b500197e0095b198126831a6001070400020e0954280140288b840070780222bd5993994cb9ec6f800414173f00020a09cf0c000a4b9e8506280525e20038340173c300029c2e3a9d514a2a741573d8df0008182e7e00040c13c400705802e78600052850f27d631152a4b1a6001010400020209c20038240100000a3095abfc5bddb9d00aabc8faba44e5b6c1cfa2831402924d42c4e6564c08eb6d8095fc4a301f08b0cabd61d4706e58c7403820077f00a1ca1c01dfc02b27d630ed2d78800efa0142b04747bccf3e2003bd8054dfcbbcf28a23a634c0021d026350a350087408f79d41a000086c090a050086c0b100194a00a8ac74354531a60010c8131a851a8043204506d4a48),
  (0x489408c562c15c92512e980b6591599d19299,0x34d800002488000234219225c217e39bee64448ea78c23500e6d83d63a04d4e9400c3de54469802b6c6b7d9e03514b89a009cae9f91e27a809764580290ae9f91e27a809764740df4ad9a12d1a2e21a005d020b0a6f3307c88d60106dea72812d70948f626b600e1d3ea19d7def52d7d16806b5230a8a5773e73cef1cc03dfd0656619ff1120e8e81b0148380d000038640142850070c802381ae7e00043c1f143056c14c40066280242c1ae7b1be0010d058d300086820001004058d3000832026350a350083202d400661802238450),
  (0x1690c665a1c4644635319890eb61f118da409,0x1a00588e9492d0a8096724a908ab3a04bcbc52bea674c0000567412ed6cbae69cd8e3384556839a4220a81099c220a810994220a810910880a042510882a0424d0882a0424c334943f14e80723ca0df1400b24e6486828a00008e8239cd8303ef48d0000048c1a501b2d570f8f9346a000012104000119045021d73605311511d0000132108e7a5ac5fb833ac01517c8f037f1be4626a98008c89bed28e8015761151ab794c59320002442c4abbe052c9d83e31d00675d6193b6044),
  (0x5ccd79244e222c292260542131231e298,0x1a000012d059422b8a2254a9a000012b0400004c84000027c2000026a0a14014027c2487bda9840009e3a2601002742aa9abb5b84e8a549b2cd002004c849e294ffa33a026fd7a6801c147cc912c3d54f267404df9f4d0085280301e00420828f79285280301a004504147bc9d01efcda6800960a3dc4a960a3dc4e8048751a0025dd4f4),
  (0x222f39912b8b582e4231393e23656b7b8,0x68071c0e9a6c021017c4b6c0155ebe368b3a07ba1003cc123a0f6b17ee0c1d801837350d00a24d4091a2503dd0801fc2d8b9501837002a24d409359800004f1025db2c564cb42c9449a929ccd8c575d567797e743127a134ac9acc0b4fd9624d2d8061760275074e7411d77a068428140213029850f23d90c83402200a0108811f72626a399c86f8a0110050083c096c72ca54c9d988),
  (0x1c69bf61335d79323b544d2a6d4fd4818,0x680700a6aa094450f742007dc0926237eb9e18001490000014c5cf0c000a708782007d4092ab15164e855cf0c000a50812a140724a92018a5d2a8ceaa0c7ba1003de0460fae84b9e1800149063c1003da0461ec039b3a181c02e2e596d98d0914903799d06bb0003ce04183eb192c782007940a66acc844e8ca0399629a00000990b9e30002642038837a8c8c000159d00b166393b67ae7b00022c21ee8400fd048e83dac5fb8308a005e23433253346b870004e66d70e0009c8031a146859),
  (0x5bc7e2137570b07890f1094d63e432a8b6589,0x34944a906291d08b58bffb844c104440a0113044e942f46800012c44a906291d08b58bffb8444109520c523e0e6b16ffb84b1222050088826942f4d09200012469424a418a47c1cd62dff709229520c523e0e6b163fee14a19e8631b929a00012994f000028c213520c523e0e6b16ffb84a6534a906291f07358bdff70a30c9e4a6511b3a25483148e845ac5ffdc22c2088814022c268e673246802c733992682a025be69da5952409520c523e0e6b163fee149a55f34ed2cca906292908c98bffb84652a418a49c23262ffee1194a906291f08c98bffb84652a418a47423262ffee1194a906291b08c98bffb8464085d3f27839e5aa8501cb0d000023302e7b00023302029251aca0042863d3e926aa132000132113004013f063a8388c965498c9800029213200013c44c01004f41a65071192ce809802009d83ba0a18c252d8000027225e61714a9f39),
  (0x29158caa22c2e0b2672e980d05e2695585079,0x1a010922eff15941489c46f2804245dfe2b28291389a1512830562f92f371d3aad22a480000298b1a060014c4280ac5f25e6e3a755a4740013d88dbb49d1e046d8b709a40002b42da72a00013c426d2872dc309361381974743009ec46b255017385ac5b6cc1a92872dc054379bb7bb47586c2c210451e178d499489ac36c05d327ff7aeba2962c5bd6c106922cdea934b1f5461a3165d812018646c2ebd56810e86a0031120044d3ca0347c14d400621c0094f281a418a47a9cd62ffb83dd01518a47a1cd62ffb83dd0121e50692a418a4741ed62ffee115052a418a47c1cd62ffee1150485014022a094501e50),
  (0x62d11b5bf9f0eeaf06638757629b7,0x1ad8017d06592d80c309eb7159d00257251a0022dc7d9624d06340c00298ea030d9bc965b0d6500c0028886692b573efa760ca018005246ac9d99d46f3ad8546a00316600505c26fd3b696c000002920d5c666ee2f9d6cc075c1f183f796db0c532e46312d9b88e860c9063bb332686c26dab40f8a58d01800567405d8f5d948f9d81834e8854b2d188e837150),
  (0x6e9dd071294a6925312f634c5151292b8,0x34000047e058d06001361651c50cd09a00023d02ab260c0026424c01004d4166b354d00011d8100000a4b1a060014964c18004f12600802660d359ae8193060013449802009883a13bea1e553370b3a000012b042950094a69a800012904000004d841f9c6b409fe5d93b000f57af599d0180eb65e25b6c1a800c66801304121ca067418d060013212502c534064c18004f110afc6b5a0c9830009a22dc86889259565d66ceb00892c0f4),
  (0x7ea58bd469df63b339a3d76b23677,0x1b3062492941679a740572ec849a003761f2932c02027350f6a8fceb0235a50d630ed2ed1ad928649e1e09126b719600009e2191986ad22b2d6c00004d10c776958e2b4edb6c22598304bedea23ac61bfaad94c9ad80cf84670a952d8652384670a953a0110aa2241a01829327ad244748681c2800022080a716892dadc8),
  (0x4d734755421d653d78893334345b2a688,0x355004654214da73cc45498ce800029200a454214da73cc4740120eb969bfff8316cdb0518759c74de69a14741a800c8c80131e0d3c50586800008e8235001915002528a3598e551485b09e9acc000009d08000099824a50501b25b00000a62214a00c87801d2b1114a64d99cc05710dc76534905710dc6bd3acc06ec3e51658a080009cb0359a0f3149a7401b976524d36214a00c81801111761f29b2),
  (0x52898a87c8d4b76cc58673abd5317,0x34d608c3b53a01efcfa6800960a3de4b6caae44b6766c282febed4a29d002d7d51a0086e26b4d01a88911e7025445a48a6cf16cec1ae539f45a7401e3c48e0cb42940192b002182d7d197c27ce8079283402cb2c6448680d658c891a00dee281064),
  (0xb9122c8976ecd5d3b656968915d57,0x36d99989f95cf5bdba7095475b00a594f57d317934d8050ed9071db445b6025ee06593058a63ad982b43fbeb16233135b6661162fe76c3f7b61516d99994a8bf9db0fded854756158d300086c0ec281c1a8400041204640c00219020b70d420002070232060010b81122dc681ca000102812254a9a0000009d08000406075487bda9b0868d76b709114a6b319d003051ed25410001344353cfad560d9),
  (0x1a8e08e6a52a95bb37781988a42299f098959,0x1a01b20c03b124d00db14188feb2db6c04c932921dd1f3a242a305620032f600486fcbd0680001038131a600108405a800cbc8012249113243400008140800020f8088ac40065dc009cc5e15191a000040604c6980041d018458dcc0025c2d40065d4009ba55cfeda4d94613637cc00288c24a0001446538458df3000a22a92b1a600106c0400020d8081bc8f97801e5408000a6328c28c6f98005261450000a4b2860010640417c19de6fc16423a0810004341072bf8844998116008fa6f50f4a72047400a57f0c2f8bc22db0087aae30d9498d9ea3a000041411a800cb380138a78385a91adeb4a01c9f170b3fc9ad931000136173200013440ba034352441e22),
  (0xd92555abf71b326112b4572f0fa27,0x1ba284004020ec030020081c0ae1ae280008d82012cc28d0528f8b5d37504c00804d847e7e73e92a22d09801009909a55306cb3440000a49b0135fd8f313d3a6c04c86377196025b7898f3d3ac0698e70449adb6351e70d91b5658680000144452cd27d354ed83083a5861d000475b307098d347a5b6c093ec2935c73a30e1d434075cce8),
  (0x6ae983164a1e3a42c5cc698d1b327,0x1bd1891fa86ed9d99b0b6dd0844a7601c7e8d9c675b18b0d99f258d84929bb16ce98c25a55a69b6c328c3395896db00b5ec0a34b3a04a23b4d6061c326e896c04db2806045a740d40066ac009aba8d6d11000448462155d4d6db0c678a03adb7a18f7278927618b2add3b19),
  (0x226d887eb27c24372d302536296097528,0xd010503c34000047e0550ad400677c0090f1a000023d02000025302e2b50019dd00279b29e0000531d7948880023b02045b854a78000144400002888000052848880023902685a803bb02002010e2018010041d014b3ebd93a00b09bb5aca813f67d952701a4d40c0b3b0164158f5b3a00484b9ad004bc7d8bc667e09f7e4153a22b444001138137144aab29aca000027c2d1100044a04c00004d41162806b400004e8750c25a009c9),
  (0xaa27565cb4636797676124282c86696b8,0x34c68c002210210a20020101b0060040100e0168750d314058751b280002420803b63ed5926ca0000970b2806c78f42994e980000ace800012a155911800464106acb76b753b54ed91180045c102e3384743079d9911800454106dc668858b773b08aa033e6005908aa033e6004b8cd10ac5ee746c88c00222080cbce74c16696d91180047840a5739d3059a7402d989a340096cc4d34016225344b6c00008e2695620033ce004872545a199db30db10019e5002776afca134ed98cd400678c00912ed5f93ea9),
  (0x56ab587159772c292331235b62666d298,0x680001108102709c4947a51400047c16d91180047e0425180802529ac4ec78f67432230008f40818afd02a359432230008ec0800001210740a9aaa7290001321009e8a57a94f00002929880009e20127b69cd93a00d0d921244d25374359d00b65f69a00258236312a58236313aa7c230a8102500434d07a3454a1185408118020269a0f4d15284615020420081a218b24a9f08c2a0407c010d1164a8822b32ed5884fa9),
  (0x6763292a3d608b2a557c4a8dff89b97a8,0x37ac68c002308080897846ecaced8d180045f0100648a977ce9d00941cfba6800e661625b61b45cf56b0a59db00004570101a26be27c869d06990a80c0d40058642a0303500102dbe9a00397540968000231020453d5a363662ce980000a88200008bc0808bddcf27594000116810230d54d000013218cb00004c840001158102436ad4658000278c500011481d634060015964460011240425180802542aca5769a09db24300088e0208c8c000159658a51cd4cc6580002726c22a80c094005908aa030250012452895a6751400044605b0946020096265dc074),
  (0x3c5f2963605998222452735e8e3bae4a8,0x2428080caa27106614a00c17c005a789544e08c8bf823560a75b63460011ec04021be544496d8d1800479010328df2a224e82542940182b80086073534000009e2c6830009e285280305500101f576b5cec00890f0919959d085280304f001019f1d340000128813000009e23c39c628949e074c000026881eadbceb3b6c00011a40418800c124004d12bad32534e832ac531580d94d00000132163418004c84000027208000098821f38eb1a03000ace84ebf149),
  (0x2088c72513a35e2a687cc41c0b74a29526899,0x680402003f1247153401c460d402003e537487f7463b00077980269ec681a1fc0b260294cc0855700044f6341bb8298d180044b804b81440040212200c008021f4024ec8844f643400011d404c68c002254020000895008c82a0020108f006004010f6016eedb8562f91a3450d0a3829697aa8beb6c189a2620002760b1a06001461654c00804c5019802009ac0a7b7046dca0e5aca29880009c82c681800508400002842d98010098603300401348177ed505eb9e282e71a6319180002b3a000088d008a8c40060da002428f5ba269f95c95c91d8d18004458040da800c1ac0052727784885d1da0ef9631120106c40060d20025277848853e80bd2563a0a59801009ec0cc01004c207c3a7b6e8da98f8e2a308000048901d5750831f276ff874a9769234210000090e0254193f8c423658dc08bb1),
  (0x284e8287816050c0248e69365e3968378,0x68022890ea680f8180009f0890ef358d018005674d4a86042bd80022c58d04ef5f03000136100001361055111a077019dbe060002642000026421a164c656bf4ef413004013c55658d03b44ccc01004d1db64d048534fd261501f208d7cd501849800b1f3540612600265dc600cce802478fa6831a060014616505430215b400110810425a1b6500c0028422b1cf11570d9db6ebc01c293a632300005674d9a4cce6d6a9db03071af06efceb6c0d400610a00262bdbe33196c306979d8eaa9),
  (0x403f322d5e273a3a4b3d7b8082c0a1748,0x1b06b6d550a742d13b036da0c12e66567603104b98bd9d3313e28a8965008004e5b6ce3213cb9233a336ab6cd358cd9c37c01392f466cdcaa1283676d86dbd517f8363b34edb0198009f5a0e740000f98100018568008459b31e0c8680001f10200030ab0010bbb732a2ce4684a090af0800f781266e7daf9daa6989a000009e20f81800099c0c02003da04958c9cc99206a2d453443400004ca05e1001eb0246e1e4096ae97bc719c8201001e902a21c6a6ba93ebb31),
  (0x1f8cd88212eae64c344b961028d2b88060519,0xa221a2dd9d55b8d24d8c71eda24e692c0002533960001299200012984b00009480cec85bdb01cb54501931a000048c16343000918204cd94f0000288aa0c6818005084950a50061ae002a550bc54a685602805250a00500a4831a8501a80531428014029880030d500121400a014614199d7ba0db3733152f58d03000a4800005250a50061a2002c144fc3275b0000619e0026da627a6b6d8d0c0025886620030cd0012a27b613a034c85406196002c32150186580088995ad830006192002609db0f13a6c49551a3959b494aa9a4a000004e859b28345a),
  (0xabcf7972397fcd603d4e393649327a468,0x68000013614282803c3805542940188080086088c5a990a141401e140200001496340c002928528030ff00114088c5ba000004f1214a00c3f4004083b9712f0201d0f3282a03c0804bc44bed676c00494e361453a2141401fe80b1a0c0026424a02033d340000fec06327c18d42bda804f18c9f042bc2804f102e77cc25a36c9830009a2235f4bdb13386626f02abb07a9d30000fd4040553d94934d8c02994b1e65b1812be9f0074e8201001f7809f5c943694091dc2e48d000024c20804007d602909cca2ae934d4026e81773026f2),
  (0x4d8d58031455f9c0df7e0d4ec652a914944c9,0xd1f0c0004720400011c8163418004e86940c3a9a54025647eeba8c9f078000a4c64f831af60014902327c1e000298d2bf75dd0036bb05b4960f9e000231026c9830009a20ba4962acb3f48854079d00be710a80f3a017ca21501e74026be2a80c45c0058f8aa031170017aa21501e7403102004441430d464968f821585008f0a1405008f0a141401e6c02214a00c4540044aa096a68f86000234200008d08000799008000c44c00485005009e2817d0daf821585008b0a1405008b0a141401e5c02214a00c4440074000026885123f89d802e7d2cc76ce8f821585008e28501402388057be9a0f51a68c2a04510287314812f9a1585008c851dcc5204e81e1001e34035cd434100800f160122b9a8d052c02003c48055cd4),
  (0x150ccb0371a8e8e7087643a5d0750c54be899,0x681899bfde9a1a99223ba24b6000014440d20c9521bd676c0376b6bd3d4e8331e3c0376cb606c69839b2669d1143c29a0af0800f7601229f97a1a00008f087c3000116817c3000112c05f042b0a011681804007b900934adb44191a00008d080000456040001124050a028045605e1001edc025835a2b8d49a00008b087c3000114817c3000111c05f042b0a011481804007b50097265a8ab1397c10ac28044e050a028044e050a0a00f66016340600159d429401896800b5505394a658cd823f0c00044a04000112810000f62010006256002d42800a01545a5040e321cc1f0c76dbe180008820200008820200b2d9c67ffc8fea30f845470a01410511510280504134c8540624e002c321501893800841038c8728a831d0e853c2003d580571717121a0f8600023b02804007a900ac3a87b6148),
  (0x41609ea7495b6c631a464da130372c218,0x606cf39801d6f30e7495f2600025c201f71cbac93400004f17c0c0004f17c9800095080b8f192532f8060002b3a0001f840200062b6002255dadcf8d53f7c023163343573679d7c980009626c2c1968a2c9ac3600062aa002d91739d5d0ca5b0000252c36c873a38d3588e7794098d9200012a1008da8537592000126100b183b53a600002b3a000048843700800fa201265b51f89db69254b9659d036c9911e9b2598a588f4d93a33243a8),
  (0x6824336060243330503258dd61698c618,0xa626c0006302003aaa15b50b091253e0fd9d8d8a4a7c1d33a364294018bd80081119bf25b00b160432b80031e2773f33a00bc39e9ac01f623c924b6014b11e49274c00062e20021e72a6d346c04783b412cd8000c5b40044cd9b7349d7c18000958362822205008bf00c404011b812c5810c92000e3ff346842802804d84ca382f01c1934a8226014026423f6537da18a5497c06000292089805009e26cbb74698873a044c02804d13692d988dd72),
  (0x32402f35725ebc24332425237b7559928,0xd002d9b1e7acb600ff8bea45b90e7405b3062d996c04fc8ee30867410a00a013505456a0031990013cd55944820009340f28235c2a920000142112080024b02000014a121400a014a10d53437401a30f6b6d027eda91c4f931e184ce80161376a7ada1bc4e8d800009a24294018c480087884cfadb0000139214a00c61c004502133eef289040012b04a28565653400004e8448200094824a00001330468b79a),
  (0x39323a97f19d3635638d80b848424a418,0x340d9868340a565b6a5506814ace84c140e300e891a00000922034a30ad40063760024373c305d9340000123c0400004d8400004c2050a00a013616a0031b90011e4fb25bfa53a600002b3aa89040012340750435597e3b177969746e2aaed446cb5dd9d82222320800243808696b959ccb244740000121405c56a0031af001374d447c949bad2890400120c0445046bc90dcbf8e5444000028c22410004810100000a70b43594e14ce7d023b009c5899e3dbb4623a00d6f6fcbec74116c6858ccb454ecfc463b0cacca73d593211),
  (0x1e48517f535f506430231d65837d422e8,0x1aa2805c6c900009182011d50a6d2c90000908201a3076a74c0000567400009708575116da8fc4e90a00280564b254b9659d0a50063ae0021824a9088330a00280567524a9087b3b06000c74c00430ddad9283d3a004d11e9b254d11e9b274058751a06d0a50063960022550dfef4d036000c72400485005009e284e8f9425b4294018e3800e800004d10fa64ca99c36db4c99a633b2a740d8c325924),
  (0x29bcef2d706e24365738422386a87e768,0x13468fdf466719015022a600c2320a80f85005f1905407c28021f067d34c6860012040410534522205008a880310100464804b160436d8003e5d46ea228059753670000268cc80004f84009e1e66a700002733200013a1003dc99509d006dd8f4d05411a23a724a92428014029229a23a724e81855c832e119619b620d94c47bb53a016cc4d3455920c0024d021200802442658450092a4b1a0600149648300092c08480200962b25237b59d1920c0024902120080248adf8b45cca47020db10018f180090eece71bfa9),
  (0xc2419c2db7a39d10862e4a514e02a934a2539,0x94df0d8000a4ca780001497cd80009140ca7800014c6536370c00298b2618004a50109802009a8329e000050c19454d4dd3e6c0004860653c0000a2329b1b86001445930c002518084c01004cc14222a96be4c000482040000292c681800524139402009882000014e17b93ed13a7c06000298eaf9b00012f05930c0024f808253c0000a50b222a86be0300014440000288be6c0004b41d64c300093a02094f000028c31727d826537c18ddb000a4ca6c6e1800524c90600126c040000014217956ea76ce80001264041b6c400642a00299c3941c969920c0024b8084e500802789e0a25a4b3f3600024a0803d0ff3a78d348c80a8116300508c82a03e54017c641501f2a009b192a0320f0016464a80c83c00478a8fad257c9800090823241800491010e57f9153400004f17c0c0004f17c980009708c90600123c04000004e85e2fbeb49900009a20147b6a33933200013900f254bbf59d7c9800091080d7f00ba69f0600025880688eed92),
  (0x180c07a582799cf0786648d46ea785ef6b789,0x69b005724b926800af325d996d804ca9c5414ea74533021c640012bace80034008ac2001597a2c80068533021c540014f45c5188800d0022ae8005208014cc0080aed4400d8cc0148f400a45700afdc0aa56200d0006462002429401918800800311d80057229d53a1007af100d637000769c00e9c02800311c800411283158bf7062390008ce00a50c1daba26f98482101a31d8003b4a006cc05119680fbd78703968e8a103463b000768c0080007d88028505007d880269a85b4f109cc6449b42420d04280a0117d007a815f405299810e0e00087ef44f6cf9b4ccdffed21a10d7c1800092c0ac298d0c0025580d60a111028045ec018808023cc0258b021c140014fb734fc25d8c37a24b5b6fc6211af830001248100002490263430009520200004a90124522205008bc80310100478804b16043818002f4486525a6c7f56d230a2b7b3984d7c06000288aaf9300012381256340c002842c90600129c04272804013705459bb75a34da345f97cd6045cd657bd42),
  (0x72cefa981665b27ed532eb5859b77,0x6db02bb5a9121a74362c78ec5596e90000272619f2ca57fc1e9d01e2221126b7a9813c780e8596c0000288986bbfdf745da718cc49727555730808e81f45e2697a5bd6083bfe2fddba6dca01bd477a23ad81619d46b619419fd69a422600014455003c22f096db850c00029201ac126efe675980a7bb6dd96d802a69d963e9),
  (0xf1a18a9e801349a5d210d478352f18d00469,0x68070ea1b08e00012705c54c28146cc4d1b08e000125040000928200002510229c22004a2041b645e24d21130000a22a8a70880127812552b857a927aca11538d100292a702200524000024d02a70220053129c088014615199e03c35a75b6d8db4e624939a8a5b6d8db4ae2eef317439d00000091c08938924e59e948a0450b1249cb3d3a0031249cac52d0404e48e44753910f95b33db708eb4529c22004b41062e41091b4a09080012b048c73c1385937500001361048400094824e6bf5b394a643a0163334ce7139),
  (0x4196c982b2a97cc6842090468412314fce189,0x525f018000a4800011c4502abd76e8979d000008a2042e0fca5cb8458c08477d996b607ea63a015ee28243400008382a50cab05d591a048040093089ae24f42569342a000012211e374cf571479525f018000a4800004b1281ba67ab8a3ce800b4c269984f88b00670c81d6d3d063a0086c8dd5691a603e5a859b1ade4d3604b4a78be91488b6601f30e4ad6b85848a8c56c704160305b1c10580bd6c7041602e5b1c10580a96c704160295b1c10580a16c7041602b61820b012ad8e082c048b63820b0181ec6fe2289f9b5b10d009e0),
  (0x138ac5e2997f10543c29abd747c3a9409c799,0x68035dfcb4d00b11dc825a2c49521b4645dadad175350af5b1c11f80b96c7047e02a5b1c11f8080007ca16c7047e02b61823f013b10049596ce2883d2c7043ca8002e4b1c10f2a000a5ac7047a0295b1c11e80a92c7043ca800284b1c10f2a000a586087950004ac6045df000bbadf3cb0f23103402dd31740d22140fc6c00320d1c5342852d5cbe0a0721a000022a0800011581538880115042a0fd9cbe974623453822004c8400020b0200008a409286ebf307595db944d00a9844009e2273e2b1519b94360e2d54c22004d1347b3e976e0a5074489349ec51148477efe758e8005b32e56e11fe9b89a2a000044843c392abef7f397b2f22),
  (0x7da0a184cd39d8bad97cd70fdebe7,0x176439a1fb3c69474b6940040e04e140003d204583403c3401a63409152a54d0a994588931aa4800002842b6814005084a08931ba1aada050014c41095242529b00002b3a011cfae62e99c6629c9852fc6742a042542496000002922d3eb989f67431515f9d39acb6c60bb5c64c9494eb6d81db2e571f4b6d8055ba53c8b79),
  (0x1913265ea7603061442b2f29272b5d408,0x3401ae1a0263405152a14d02a5b40a00288a95c224bea9c0880149296d703600524a70220051854e89e1e4e80a94e04400a10adc251849524087b2ec0ceb6c600010d810385f95a40cb6c6cc249dfaa3aea74004250ec968b4fae5f4595343f42494e8034dd2b4d0090d87625a5b405001592ae11fa84ed9db0c092db72e5c69),
  (0xa7b5427f6d6b353242423b2f807f3a6f8,0x35504200021e0c100020180800012704bc233836695241180008683140008020308e00012504b766b90504e74540cabb86ac0532a4ada05001490000005086dda5626d53a0129c23e00014c5bb847c5f2d2d0253847c000288ecc120426ef32e49252505111d05e11b8def4b40aaee328054c7f9db05b30e373fcec45e32ab9fd8da398e8169caf1cc8d02300010c628001058112c1d00044a4d02300010462800104815d6dea0178e46b5a37ef60a588e96d28008160258280003cd01160),
  (0x140ac743e19144865b189b87c8f65ced7ce49,0xd66d947550d66db29ced1adb18c8d7ccf926b6c6366fbba9565b4164e6fd0f4edb6cf5b917638341e4e76ccd46ec705e1c9ce814f80e1bb000232b13400d01f81246900680a7c070db80010fbe29b162201a043be248e28c40696d5000fdc07505dc1436a1950ef887a440d3852c156d28008620388280007e602294a7beb0386eed63441a00010281000081202b6940042f01000085e02a72200409010000fc4045d1fe8cc4217965680843410800080c0c100020380d8a8d7a19803a60f8e53c1a308d046000201031400080a0308e000129050d39ec1159bd0a2478af7284),
  (0x56605b2e854d5463343942283c3e471b8,0x6a11c00024420258774e49a7ca1c0004b1026f0d59da65a847000092202bb4ac6aaa564414228379de58080041c1831092985d820e0ab30346800012a100eb0ee909340000930ea0161ab3aecb7280002442d36456db9fbc54ecb02c66197fce802fe1196ba74b60d916608f6bb2f9d051dc5048d6d8c5a09670264d6d8dae7341f7b4b6d9b65319a1b37cbce82eaa0),
  (0x100bc6c3b0e0f91ab47e3ba0a4f2a118a63f9,0x1a0ecc3d1ac0af1cc6c935b6058f193d32db04dd488d4dc53a0b4281b50a055f55ea59068000426054c424a6176084c0827d57a964344558a80800422060c424a61760844088de06ded7f723611c00025c2847000094828880041e062c424a6176083c0883a421b2a4d21135500002542000024e0a020010681831092985d820d0213dd170e7d11e62a4c238000498508e000125051100082c0c588494c2ec105810accaaf48553b8a8eb66364abb058e1e0c22d98ded1c653b5a28a7431d0786e5323380bd9476637419c3ba30ddc2738e80a768dc744d088),
  (0x7355ca272f3a47312d292f376d3a344d8,0x3400004f18cb00004e85b03a4553d4d100001361d6c1375307611180005460674847600015181000025c20001e502d81380add3607c6369a6c0e1b3e44b6db08725377799d847000096207c05e9a605386c9b92d82921b26e4ef280770ca35b30427147a6bd5b0288f3c92d00002442000014440287c42f0ced9815515888353acc0b1e31e465b6c66d94e33434e93f9),
  (0x6ccd7b57c895b47ee1bb86c819ce7,0x1a6d81544774096db0514477409d36c0a7a5e69a6db0386af412db6cd9447e9ead675b0133a8d6d983233a9adb2530917375b6db6aac16d43d2688b60c94fe886692d81929fcf2ceb6d815c46c5c96db30a388d8b93a076e8a1ae281c770c92349795b039c26786baa4),
  (0x7d7762b457382d31213b725631325a2f8,0x69b4a7800014466080049604156190eb694f0000292e6080049204296190eeaadc2780004a84940ab0c835496e13c00024c2000014c54c424a601760a620a58641badc278000488412251ec4b6c0364abbb52674d890193d25b60925074a59d6c0a1946d2b315b6232194dd400004d85800009882db122f66b6000014475b041db51709db0292a2ab4ceb6d8511e7925d200004e4cd87c8d1fd24cebd5b63dfeb4),
  (0xf08c644321960905d1d9314d14ae7490f059,0x1a0f4d506b0210ed0d6d8a2b87ab235b33649fef43e6d26b66676ed4409c4f2deb6db374acc8220bb7911db674666713538b531dec142b58117200d6bab1206817ecd60525f20d120a0e114e3dd6c110d84700009683a280007ea0370a0524229c7bad8223611c0002560800012b040003f301000025502a62125302ec12a8102ba3ad345fa031361130000a22ac2580004a4125a55310929805d828432040025303262125302ec129811390add89fc262da8a53847c00029329e000052613c00024e0ca7800014c653c0000a30ca6a62125360bb053198200128819b109298176094408957936220aaa674371d709e00012505b608d934d8f173bc615c5c25800048c16000014c5c810009340c988494c0bb049a0448fc3b081506f0bd91),
  (0x997649997be24eb8a5bbb3ed9cc37,0x6b6d816da43e122dc316f5b6cc9110fa7c2424e7147619c0c3cf2618b6623b62960d635cff0008482508a1ac6b9fe001070400020e0f2b08a34000002542534bad340000024c3a8784be12db7b20100244244fa834499533844b154e8634f4f908ab2db6115fb048e8d3a0440fa35b361aaf1d824d6cd9ac72c4dd96d9b14e332e9f9e79),
  (0x449616460f8f236acd1ae731a1c17,0xd60809aa35b019f069adb0d56e73c228896d8729e0000525b93926191cceb62a7bf89d96d86c95d6e357bd3ad8105469b0cf534d36c0d3e223c96d86524e31ed9d0624e8a1a0ce8ee19246b6d597f5603d935b63364f13bc66c52db199bcba1442e873adb60c41d07c9ea4),
  (0x972a6dfa3391bf8b0f4e96b61db87,0xd80b01568ca4b6312e3ad80e947f8af9cc0226b6c0901f86de98b298bd6d5332930e5d4a2c65eaa8ed811e6e698b5f34f81c706379b3e6e130ab5771d6c282fc1a70a0000864083c34000044a0422e8a71ad800012e1251a4534d8000013c4000094825106c75b0000026880001270745130a49d83727d51972ceb62d8851d007aa026905a6b6db326784a212db636524c34c19),
  (0x47da52c2d9d3b4ccd552942524b07,0x6b630a04cd7c4a00029420000261034ae2d8a5b400000524157578ca5a382544fdfd13e3b7e228000acb400000a18227bfeec05302149d6d872eab0eaadb000000a50e80000511138c776d9834a129d93a00941ab4d6d814252c27400a1355409abad86bb0003f301298adb6cd22ced0d),
  (0x93835b626ab45b9d79486360481f621d8,0x6b66b94c424a6eec0f90409813096e66014e2db36bb0003dc1050acceb39da5afa9523adb60565187e4a3edf867135b6d81d95b8e274b67929962db366ca21177892115a28c8f3475ae870007f0b5d062125377607f0a98131e33b8418e235b1ea5098131e33b8418e26b6c531092980bb04d166335a59aad5fbfc1e58b6db6d9b68a97cef2fa5024d65c21e3a1ea6ef2c794338489adb0290521101734f5e62168b6c2808290880b9a7af310b475aec000f2e0101b30366140f06800042205aec000f260101e1ad80c98),
  (0x3d443d427d282f398534367aa0bc809a8,0xdb6db143d417074eb6db6c52bf41b6196db668a1ea0b74a76db6c533ebf63db9d3c8003e205ec424a62ec0f8811baa86836e01d5469b602cd0234d65436c4354d096db00000525ae870007a408313ebd8ca67586c6181e74cb1b62782817229d7900078c0bd88494c5d81e3029d1434629ae870007840b5d06212537760784088ce8a35940000484135d0e000ff05ae8310929bbb03fc10b7e8d35b1ae5310929bbb03f41354a212a4a4b6c6bb0003ec12988494c02ec149662fae62ed9),
  (0x2b9589a725ba4a9707d25490e8a2f12d6a419,0x1adb66d86dae8413ccd908b6da6c424911e29bbd1031db6d33027c3571b5fa8ea60ba40aa62125317607a6020781ad760007a202d760007e700b5ca62125377607a20207837c56857900079e02f621253176079e0214f0d7c1aef00047417c1aef00045605f06b94c424a6fbb047416ba1c001e680b5d0621253776079a022331aca00008d8200008a40a988494c17608d82f2000f2c05ec424a62ec0f2c043a953670000264319e0000990be0d778002320be0d7780022702f835ca6212537dd82320b5d0e000f2405ae8310929bbb03c9010e1ef6b6dbe0d72988494df7608b82a62125305d822e0b5ca621253776078e02a621253176078e03aab058b2289db6daec000f14040003c5012263418eb33b6db6bb0003c3010000f0c04528d0638eceb7c1aef00047c16d87c0e69adb6db54958212ab24b6db6d4c424a601760a4a988494c02ec14c549f5cc77b3adb6d9137e8373b2),
  (0x40c184e8904062482a674a2f1e322c368,0x6db6cc4c7d7b194cec25400027a0f2e8af2000fdc05ec424a62ec0fdc04acb1d361250000a22a800009d092814e08d724a1250000a48000052400004d840000298a988494c02ec14c4147046b927400004c8555310929805d828881dd32a0ecb6d805bb6b93912a75b734000134466bb74b385b2db6db31fafeab5f1e9d03252874535814c424a602ec13c598c016d6060000268e8a73671380d40eef022740693f4d600a1dde224b0140eef11275b607b8b8f424),
  (0x347e7b54352d35433e8087dd437fb77c8,0x3595b6d885875355000013216f8a80009840b6c48bdbaa4000052690000278b6db62eb408a13a00002689b6d8912b0725b6d87254bbcd9d6db61f149a6b6db0e12bc24b5b6db673929339acedb6da124a2b4c33adbe2a0002620a24001e1c020fb65969adeaf8a80009f0a24001e14021619bbc4a12280005640000288e9e4001e0c02f6212531760783008e3f4b51b3b6c1b28b6d97b33a75aa35ca62125377607fe026dc0451fd60000149424a00014935ca62125377607fa026dd0451fdd635ca62125377607f6026d886a9a12),
  (0x249f22d01923b3878de5fdfc57036ce910799,0xd0053e038f240008c06ca0adc0a9a02815ac088280153c4a0680007c602d760007b500b5d8001e9600b5ca62125377607b50082b981103002598941a0001f08080007b30080007a4802a62125317607b300815ac088080179065090d0000f7c05aec000f62016bb0003d1c016b94c424a6eec0f620102b9810ff002e6651aac8d84a80004f875e5485c85790007af00bd88494c5d81ebc0214d3328d564d83e51f00013a17c540004e8400004d17c540004ce05f1500013b817c54c424a652ec13381890007ad00c588494c5d81eb40212e9f14b79a509500009b0800009c800009b0800009940800009d40a988494c05d826502f2000f56017b109298bb03d58044ced40b33829d7c540004c8496327c1aefc00131818c9f06bbf0004e606327c1ae5310929bfbb04c605ae870007a900b5d062125377607a9008944b56d04d49b07ca3e000278c254000278c60f935df80026103183e4d77e0009c40c60f935ca6212537f7609840b5d2e000f4e016ba4c424a6eec0f4e0110d9cc4d3f91cb5f15000134400004d18c9f06bbf0004fc18c9f06bbf0004de06327c1ae5310929bfbb04fc16ba1c001e9402d74188494ddd81e940212cb8dbf47b81184a80004e400004e400004f41000013681531092980bb04f41790007a300bd88494c5d81e8c021c646f5dd23fe31d256f8a80009ac0b6c4ac30d1926800009e200002720800009a40a988494c05d82720bc8003cf805ec424a62ec0f3e010f097fd665a0000268b7c540004ce05b62571f7d56d309ca3e000272db6db4adaee3c39679),
  (0x7a5959514dca40454a56545a5c6c624d8,0x298c2230000ace854c65d56c6cd5a31db6c60cb0e2ff93c519ba8edb0201e684d1d01071b5c75b603780970919a794c5b6051a025c24669e5319cb0001198cb00011992000232f9600023205b16763277df31358328d494d2d8e4358363947cc97a8111a1a9aa053f9fce20a268d82783c2ea97b302d9c5b314641e1754bd9816ce3ad9b061a66acaeceddb8e26b66cc29210a445cd3b6f916f59b6da93e5110a304dc3b7958ecd9906f8f864bf2492211f63a014f80e3cb00028300),
  (0x45c85dd6d1e1208e3e2c194ba221a92484619,0x1ace0200107060c424a617608383ca2ceea359b9f1d0008282e7c588494daec105061173fc000950c22e7a988494debb04a8527bf5e9aab38080040c1831092985d8206080001261531092981760930943645c95200002932a600005259b9f1d0008082e7c588494daec101061173fc000910c22e7a988494debb0488535620972759b6d962366b6cb6db6cd28b6e15766a76db620702e60bc5bcea020010219f3ad1adb9f80010c463385c3c49ad8dcf8e8004110655f097eb2db73f00021233998f3edc6ce80779d41aa28079066490d000044c10264199246b7ca0323c66308c9ad800009d0928139b9ed1fd2),
  (0x1d06f0b8aa244ae49a1f208a02007d1f47a18c8ca,0xd21ab70459c00815ac08b38012d80d21ab7045940080ad60459400d81b22cc280ab06800041c173f0002110273d4c424a6d7608440811e1a0001050400020f02531092985d820f02058d00008182e7e00041a04e7a988494daec1068102a753633a0000a2309ca2e7fe00051155cf5310929b5d820b02a6212530bb04160425a58087b9a8cd4c424a6a1760a4c2728b9ea6212537ebb05254c424a601760a4ca708b9ea6212537ebb0525cfc0008240800041204a62125300bb05312988494c02ec146129a272a13adb61cf9b10929b5d82070216c142fc96dc5f80010611cf8b10929b5d8205023955c636ceb6dcfc00080c080004060440c141b896db73f00020102000100811430506e275b6e7e00043c1000087821030505f25b6dcfc000868200010d042860a0be4ed8a531092985d8216082eea0d73f00021209cf5310929b5d82120827750),
  (0xe4fdef4b4e4f881d2938424c5739504e8,0x364a62125322ec12c6515310929b17609622988494c2ec10e1147601d35b2515310929b17609229470000922a8a12530bb04286208010a1128f8abc25b24a62125322ec12949000094aa48494c2ec106190200418446c7d53816741104008108848b3346b044100218898d24849ad8000208b061b0eaecb6150424a6176084c010021229a307a4fa74056141a00ae2a2d0d661469d0aecc8d606a54e9cb743e935b1836ed9245fe41bcb6cdb636ff71c99e131288eb0586ac71cd3935b00cce24364f2e5d18b618531c486c9e5cba31),
  (0x4d4182514d50444c4d595157711fd9db8,0xdb01d1bda9214a25a18eb280f90e642ff293400004c85f030001321026ef214bdc72d9b6aac16642ed9fd408ecd8e31984778ec280c766d8a31984778ec244c7466105d954e8e03934a9982a263dfbb1408a92d827d145817478e63a66db6e3b8d78404eacc62d6db6b2eeebdbcc5a228e6db6e8335c9c5ebc52e71d5b5ce08c78010ae6040788003e069451860d2dae70462c00a988494c2ec10304000103040ad60462c00c1412869296d73823120054c424a61760808200008082056b023120054128),
  (0x188d87a411e934522d35ca46c431d0e07a2d9,0x34363705c0469a55b19c1484095246c6d46832296746cdb71eece0d765b6db6afeb9464e9d015ac08de80147ff686802e1ffda34145087ff69b29e0000511540969582162544a535310929b05d8292a62125300bb052414c424a601760a62a62125300bb0518545f5da6033a0d50c2ff809966db6d4268bbc3ea9d6cc3ce05f150cb66c50b02f8a8675b3614702f89965a287bff4d69),
  (0x8c151a1e462c292a245548296c3c395d8,0x36028434cb07b9f7070100db901754e01447401e1a0065c681140b9a000027c235652bc55087562804ed3114eb94274307889efad85044f7dd016c4283a01190444f6d6c000078a02289edc4eb2807c9453400004c85f0300013210122fd6b6366aab16d46a2766d8ddaba80a53b16c4283a011a1125451c99),
  (0x29978daae53c450ab8519548643239249c549,0x1a00a7c07264800125d4035b000cc920011f028704e80d6a0a0ae6040b28002d90cd29206bdae7040020020000fcc0415cc081630006219a5241a3dae7047fc00d8a182815ac08ff80153c608d464347b5ce08fe80100004641000044101531092982ec119040ad6047f400b8b70ecc691a00a621253017609d0d2c1e4fc9b2bae4d007c14c424a632ec13617c0c0004d85f287646b0ac422d014c424a602ec13210000132138205aea74aaa63a00ac6d96bb19c5393251add07776edf0c04e35b8877ed49cb4ddc7400f920dba454082268a86ec5a535430d98a9201d5ab316b5175e51d6c012c9732ef184598a2),
  (0x1a8641084d158581945b0e4471286220c531820aa,0x6db19a510884af30410a9d147a3b6c60e62a22e4374e28803fe3a2ed984105287a88680288ace393cb7eae234004f452b27a9bf921644d001d5ea3822aefe037162d81e9442212bcc1042ab55468ec0731511721ba724844df1d00a7ddb987bc86980ae2dc9e0ef6888d3303d95c3105ec63134ab36db4dcd5e314535314a294f0000292cdb6d28f316b101b788e4e3a66075a7a9ea5ef4d8b8b36d8b230fae7a551be2ce6c607c0c0b08000bcf818161000171f0302c20002c3e060584000567c0c0b08000a8f818161000149f0302c2000283e0605840004a7c0726580012c1fc95b8d546e20),
  (0x6a6960eab377733a434f343b432432368,0xd0000462040000894082c552ca34531092980bb04e854a05b5de9ad800009b098aeb31093f825b531092980bb04c84ca62125300bb0524a62125300bb0511997d72f1ccd14c424a681760a70a988494c02ec14e16c617e4768b2d6da988494c05d826881c6fc8ec265b6a621253017609c981a1e9935ea75b1b519bce1c24d6cdb0d32bdb2fb65b6db6cdb65bf7f23b7a75b19795e9f5934d9880af6cb1996db6c116678296fa9d00560368d180af0eba893466078efd24b2),
  (0xe15ab263bb3b3c544b55452a5557652f8,0x1be2a20a62a0b7a5bfc010f48010315023d2d3150bff7087a400b8750d8900022780a8a02a5989a362400089a02000048c12988494c0bb048c104c731c24d0000119055a5014f0d914f6517040000292000014612988494c02ec1461051b0d914f6746607c262f1a296800aecd89c127cedb6d9a51531027c4c608ed8d84230b1d5c55531d000011a1607c262f19a96cd80cb766c4e091e74091806048d0000238b00a7049c85326800011458c0f6d4014e52d9800023502016aec7a84d8fcecc28e1404b0),
  (0x504d4d3f3a61323229391c222b2b508e8,0x8446000159d543b4e61dd73c18001591ac6e1a4c2230000ace8d5e55f2766d80738db8af0ceaa6c25118d573549364a7800014c446db0f309d66c12236644b36092547c799d022dac34966075ba0e76b6a740128a3400d09f4d1b108d09f5ad896c297276db6db6379ba3cd18ba74000cd5a001010c542e5c19ab400230f5a0),
  (0xa63a29313821366f33292f393721674d8,0xd014c424a605d824c2531092981760958215f2b84b40a9090397e799741f0eda54e84a0a8115fa76054a44d777be7400852d1a2504056c11926800004f184580004f10056c1192d0212071f32b3283e156669d0037129dcc9ac60e8dc4a7732c6c290dc4a7733b6281038d00002520c2380004a4100d2a9a4226000146165014aa),
  (0x2ed220dc490cc411164a26cef1654733d42120c9a,0xd6c00004c861000ce160012dd070418e002a80a10cde025b000013c61000ce120012d548392dfe00808e00200001492988494c02ec14900762f96aceb600184e78a32db3181563e16cf7e7ceb19808bd4b24d6336c379c6c61d96db33630bf332243a60d73822f440017b5ce08bd100058d73822f440015b5ce08bd100054d73822f440014b5ce08bd100050d73822f440017400337e8005ae3045e8800257302086c001ab33c83bd2dcce20d3c14000cdf6001010c542e5c19bec002e0e941a000103405cfc00081a0200066f900080862a172e0cdf2001149e46aea434941c538580a448f0a6f91a53109298176096308a988494d8bb04b10a62125302ec12504a62125302ec1228129dce8ba44dbc3134000049184700009220000048c10000243021e634570710ae5153109298176094c22a62125362ec1290a62125302ec12104a62125302ec1208198875bc70a77cf8a3a0f143b045b876b111a02988494c0bb04a84a62125302ec12d04a3e532299efca544),
  (0x1744e1204c3ddac2a0a50e4390c839a841e0a02ba,0x36d9b3021bb23bbb3bb588a3b2285ba0e08394004786c5000117040212594698b1400045410092ca6ca7800014455420019c8c0024ab741c106f800d2b9707041be0020508a81a94f00002920000149420019c84002000014c56aa41c96ff00405f00100000a30b154825bec01017c0054c424a601760a30804daca89d420019c7c002a98a9412df60080ba00200869b912b54a144b7f80202d800b502000292c055763048eceb6661e619a864b6631e9f5e86cb3ad80043347096d98303b17bf1666d93a30ee0beb8017b64e8c3b82fae0058d93a30ee0beb8015b64e8c3b82fae005b27460dc17d700296c9d187705f5c00a1b27461dc17d700266c9d187705f5c0095b27461dc17d70023d906a60fb8dc6c877e89a01bba86801fb2d34681943b2d34),
  (0x96d56e57cc2c9b5b566bc7f35c397,0xd00001344c6311d0425b18050520d199d36c306a79a6b36e8b00023a0854ade13fc4b0cc670d1f34b0d9d6074fad6832dba460004a40648f98a08ceb60c18d6ca506867a6b67a800004d841e11ea4b4000028880209379bb3b618050c60126d3adb181c53dfb42cb66c6636eb53fa6c6273ad863256039a49ad863586100032),
  (0x5f304f999520323245525fb8302a63548,0x6aa527100014c404ada00689c00b2c449d99a4e2000292163f5714b3a1b39020012a193109298176095087c866d912c660a4c88e434c55c3fdc2050800a929a33cce824dafa69812b0c80325a605956b4beced980ad98649c4bde7473cc0009683a2803128d195d23000256088a03ab129a00000990b9e30002642e918001290400004f840b17235a5470b6a1c13a092a077ececdd1600044e040e7253f27d9d1d230002420ea05dcbb4),
  (0x1491888f0a67b964eb338e8704c1f3c958cb9,0x25fcf5c0ad3ac6db6050c873e599636db6011e51f1cf4eb9ec0008ba02e82ba180010120121000cf0a0012c1810546000dc803a486ae3070427e00308006783000b9e600048c13156162b838213f0010225062ae1ee0cf06001506401d246ad528452dfe00817e00308006781000b9e600048410000242080001248162a504b7d80205f800a988494c0bb049204089418ab87b833c0800432ef0eac9a2ae8b00022b8085310929805d828424ae955d5e2769525cf0c000a4ba2c0008aa0214c424a601760a62000014c69155d5e2769d1d1600045301049a4558fa0e44d58532527b988e81269022f853968025e19e2a4d240a18fd095c1c22bbe4a3a840033b88006452988494c0bb04a410225062ae1ee0cee20010cf9cd36468e8b000223808531092980bb04f8795f18dad6f9d26894e8b000222808531092980bb04e8400004e866aee7d793f2),
  (0xf7e0227c2d9c6f3f3b3932411a273b578,0x2c9810b3800be307042ce0028be0e0859c004ae6042ce002d81615447f5134f3c60004cb80419a97c61dc163680095af8c3382c6d0011141c4c664680514b71a0000009182a62125302ec12306d529a0032c8aa9ad1080067a1000c5f07042ba002575028562dc09d554c424a600bb05640220371eb3806c51aa15f7a3a766603d87bb90cce80d81621b3504bd600ec621f59d81b0b91e293f174e858e51a03138abd37530c2ac040dc960000144407b092aa8a4d9),
  (0x302e3531bb698289fb417e35475a5c3e8,0x1a0150f677e2584e7d4d628ce804256884a6cb02915a2129b3ae86000423805f0a21000cf860012c18105c2000e8e4f43645b14117c1c10be80096393d1b2800024e0c840009482004d0032d0b26ca000092832100024e08032ee7221cb94a74c000056740000918207c60e085dc0054c424a600bb0571d5d719a093509ce805b32cb488f54461000cf6e0011b60a020f8af0b3dde31b664259c61888e801a9e6ee8ec8b4f2d00000288c9c7e805490446589b6d9b9c9ad00904d3447412d593fce3a222),
  (0x5853609c53592e2930a1602920322e2c8,0xd0ea060005110475c8e449ea06000525b1a58b0eab3aa8000225021281170189525498c98000292000088c08000014c40a380c4a93a00008840801dc043eeca480008f82cc2570ace6753a03b80870d9134519b7c674025e5606253402988494c05d8278a988494c05d82742a300135a0000268800009b08a735e12e904937859d004b4b4d30221dcf284b60503b9e509d6c0514b0f4),
  (0x198e8cc21191814ccf8431492bc200ec7c879,0x1aa803e9eb366760c0266ecbcaa9db6000088a02607099b9b462a740096969a181abb9e5096db000047e058072952f3e0ce873c60004ca04a14225062c61ee0cffe001054169a1574c60004c604228525649a1a62c61fee104ec005d9c49244a92e786000525d3180013081000005384292b24d0d31630ff7082720034ce24922743a6300027e0a94292b24d0d31630ff70826e003aeecb8065a6c15d582fec0f0f29db66a621253005d82b2a621253005d82a8a8e6af0addc39db050e5f3642cab9d868cbe6c8530f3b0171d65debb308e873c3000298eae98c0009982d587a86b2),
  (0x33324464323a5455862b30365f2e292f8,0x34185b00635d96c05fc0c4c9d3a6d9b1ab26f928525b66c71930000526323eada533a1b0b0096f996d992ccf18c5b53a0000226c02045b14b129a0d400004e4165788173ad00000288800009b8200001421144b3127307d463eece86543c9d0496181b5f5156bb3a02d88501d009a821e4e4e4b09cfa8aaf59d604425bda6b600773d012),
  (0x27362d36575e9a583b356754795f39708,0x695054de1aa4980fb66217274c0ac6d48258c026920e268ce873c60004ca04a1401254d0aba63000263034a03ba4aa92e786000525d318001308100000a308147495d0e98c0009f824a0786fdaa621b552b930313b60e12aae06d9d8cb62140740279022555be7b3a000022c40235e53055b5cf060005675d31800135042d266289db000046f0130149ff937833a6ca8707b03912d80000292e786000524503d81c89),
  (0x5a2bcf2c88f503f6b55d0803cf14c31922ba9,0xd06a005a5e002b6a4a6ec0b4bc004ad60469f80028b80d035002d2d0015b52537605a5a00256b0234f4001b81ae7e00041ac016b014da0283601460d460574300020d200b08144200180ca000960c083830005db0d0000450805cf6000450805d0c000833802000046f8044200180c6000960c08381000763632838221d0019460e088740061000c0610005cf180013a1a5f163050225062c61ee0c061000543356a9c2496ff00419d0015aa708a5bfc0106740061000c05f0005cf1800136100001361000013d0400004e101531092980bb04f410225062c61ee0c05f000436b9e0c000acc500011360102988494c01760aa2ac971564800089900823253109298c2ec1598c8c000159734c01dd02cbf7db35e94274840030154001315705531092980bb04cc10225062c61ee0c05500043129a55140004488040a62125300bb0508495f58954949000111e010464a62125330bb05318c98000298bda9d5ee88a00022340205310929805d8288ab5c3fea4800088b0082325310929985d82931930000526d9ce989),
  (0xf2434229526258353c262b34414c22af8,0xe7ad4d67e0040415305002020800005259000cd054c0500258899dfd33da75b6c32588cc35ca96db0dd1b11986b953a010bfce48d0320018a0b86e3623d93409215a00c3066f11986ac52d019000c10462ee9a66039569b5ee3ba508e8a660032844150681a4205a1a3041a7b1235b3073a034d935b6c0864fa9a7ba5b6db3623bad935f5373a37a6d0068046014a66046a08002008d410006420144e42e1900),
  (0x473e47353a5069584658504288a5ddc88,0x36030e53b86578b5a8e80598fbf5c80e23b0380b31f91887604741b9a16306a91a36729b981d1f268d5b7371636efea33116800000a22db71831a72d9684c76366c49874b33bc39ea1474d9afaa7053483462db4d9a5e1450bec53e8a51cd9b794253959fabbd71d5305002160d8a3835cf5a9acfc008482e7adbd0010904a0d4341cf5b7a0020e0800041c153300183034ac2b95d1a0e7ad4d67e00414153050020a0b20018102a60280126151afb6624d073d6de8008182a800040c15330019e08000122115e7022b2),
  (0x7f2dd3982b666fe8d96bd72e1e437,0x3607127410b894dce800042a05b2c70c824d6d811d9b54c4cb6c31dfc78d8f53a8100041e0448450d06d156e1146872b000012b05ec07a6800004e849580030f0117e5e592d00000298aac80061a022ffb67659f4289dcac79ea704ee55f5753adb1831666410b2db18a05999042ceb336c9dc749926b336dbc7537c996c345622ed6aeb0a9),
  (0x638e7c3e765b572f44232b75714567388,0x34000044411b000cf4056f9ba689c00023c21ab9a4a6f606760248fcd95253800046843693d0067203b2552ff8b3b06c897f208f754e831b400cd4054c6f00335017be469a0dcdb400ccc05d5f9b204b5b9b68019880d954bfd8cec6fe8836ba9d20400101c0448550d005c8551a394138a2d35b000013a155b00064e0230d9ce25b60db4494cec0c94050afff9f719d6d986ab0c361cb996d986a600a005254668c1e89a9d6c0384af61552),
  (0x2b0ec962f159c98ac09a3f92ab1432b536ab9,0x33600001496146b9f8aa19d6db6cef0233965b6db6f5abbfb193f5a67332d06b11cede0a04eea0d385f858100042d01054d00811643400011281000047a054c0a0047a06040010ac042340204591a00002230200010a40694c56c00307806c553eca016483c9a000022102000109c0400004d8400004c415300a004d85b000c1a01000013905cb51be46c64453800047c1d274c0000571981000990b573494dec0c16015695cdfb93dc6d318d200011d04568040027893d395b6a7a5162d46900008d8235b574494dec0c0e019e9c7df128d51cca3480004641280400273a7d7e9b194ed028e800008b82000107404d80060300f2bae3ca55688113403200180402d433401804029a14643d6633314e000113043573494dec0cfc05ba4ad714befddcd51),
  (0x4135404d24374119498c353889233f3e8,0x6db61b36caa54ba675b6055160f649acccd91f1a6fda65b6db666e52ff6f825a9d0dab2474d0db708fc259258d99b6db2a952d59d123946800010904ca0538e53400008382000013215300a004c840e1e1eb4d956baed6093b3324a294d92b392a0062500a992e0062500b5ad50d02ff9d0073c869acdeac152083304a88b1b432ab4fd19),
  (0x233f405639a61d3770762e3c3a412b378,0xd0075c3e9acdeac15208b1e4a88b1bd0caad7eb673600001496146ba400b99d6c6cfbc09cc196db6db749b9ea6b168494dffb048a049dfd8cbf653a024ba8d1f2b762bd4ba9a12b000013a16c00004e415096f5a000014c54c00a00551540aa70c04ec0a13ed12b3b6198a613e7b933adb0da1bf09ec96db6053bf8b5aada75ab6d592da6b31b247e12f12),
  (0x871b4bc6d2d128ba322b2bc662a27910b2559,0x94f00002920000149000024d0200010a40400002988000051854c01400a30828ef174000092c08000427013607154b5ba400012481366156bb8a04eb6000048e040002118080e2906b6e9000048a0402ed770789d6c000090c080e28feb6e9000048205a055aee0e93b6048ae69e4ce80001064059445029caa9a00004170100001321000013e15300a004f840e1e56b4151aebb5904e8e294d963328000257021c5294c9674000103c040ab88d35ce00009082c05f0459025ce0000970b3051c116409),
  (0x35334d9336293f3d4a2b383322407ab78,0x35b00bb11e9725b182cabb0f367750a9028012a1ba6c69ae6800026884973494dec0c17004962355c4b0192d2aeb4299d0263d98126b6db06986ccb1b2db6cca461b32c6ceb0a660030340104151acc1a33d4d35b6c091f111e4b666262d84884e82459ba1b30a15051b22cdd1a00004a205450000049301263492926ca7800014455000024f0200010ac0496940a786c3ac32),
  (0x6971819d7c837277996943799a5e30318,0x6b60c80061e8030156ca50e4bcb6c268568030ec01a455b294392f3ad80001210594d80061c80262c316f24d6c000097080000990aa6c0030dc012b35ac2596c00000a499000c35004f34b7babcf4eb6d86ae6929bd81866009d7293366752db6c3693d00618802b976d765c6e75b00002588d8006178024fd2f3c326cdcf5b7d00114816c00020640202ca4cf0414b360c80061580281b580e90ba73aa6028012d07450e352800044604e55481400958246d229a4a9400022102000009d0aa40a004a412c60ad6c000080f00eaa053b6a3d13b00a4a8f3733b00725479b59),
  (0x5aaa54c5295cb74ce1b5cfbe5ea67,0xc56954c7a4ce92f281caa9b3800013c4036453fd4e00004d16812e4f8e4ba4ab75e1674d87c5969adb6c2388f4412db6d8a388f4413ba8159a5a6b6d815c11b6896db60a38236d13adb053300188e0092b03b29adb064003114015300a004f1518031adb1a53300188600800009a229cda04edb6191c125647675b006ca74),
  (0x9f8f84834d773d413f77bee25b4d2b218,0x1b526e7adbf40049501360018fa00eabfb13c0ca7631b400c7b0054c6f0031ec0157f62775d4eb293040013e154c0a004c101343877097a000048f01600002742deaf52add0e1991a03ad9557fa39d7d4ee2e7adbe8008de0201660baeb6f79db00bd7fa365e74eb636d99622f1d6cb636dba2622f1d6cec658000262088a50a360018d600acd8c98000298eb19e00009f086ae6929bd818d200b2bedc2a3260000a220000144633c00013a1d0da4f4018ce00800005086d5a0d85100800009f8202b933a93b19e0000990b058ac5ac075b93f513a0584e7a),
  (0x45098f47c25900aa8a4297c7e68604a66adc9,0x1b6ce7a9b15a12537fb040c1357f44017b4e9286daa29a9c00009e24cda54010e16dcac218d6a70000268933695004285b76e49404e00001393092aee9299d00004085b1d74f4d264d2a00862d9bd28dc96db59cf5362b424a6ff6082214a49a711b3b6673d4d8ad0929bfd82126aebaf52469dee05015cc08ed40066f4f41a0a05036db2142435f050000220c020b37c87e9d234000110201b154c0280133404d0500064280229be43f4e9363260000a30b2ce00011fc049820009c82a98140099602d9a4a67606418027eaf74b1ed0e51930000508400002843b3800047d0126080026e0aa6050026480d26a00c81005ae1f85752e811da9373d6dfa0024b80e800009a82d80063f802aa948fd342b14d631),
  (0xfe21166ed6c21462a73a144ee713e0f4508d9,0x845cf4368b524a6ffd825286cd6a494c1fb04a50d92d492983f6094c22e7b1aa5a12537fec1296354b424a60fd8252350ad0065e8028528032f40111f91ddd9d17028008440a9b05a12531fb04220498d39eb6f40041e056d280083c0b115b600197200f8b279aca73d6de8008340ada500106816000027c2db000cb700400004f41770add54c00a00565cf5c7a0020b02e7a9b15a12537fb04160449d0cfddeb373d4d8ad0929bfd8209026ea70ba4edb0c27db73679eb8f40040a05cf5362b424a6ff6081408aa70b84e800020302d9305950040604c26ad6c5010004e590b49a9e274e7adbd0010f05b6c0032a4014b2a6b351b573494dec0ca70049210eeb000002888db49e80329401d9724a527336616a5531fb33a09019a925b7ace7a9b15a12537fb041410a52aab0159),
  (0x1d53e0dc3a3b530469e56323478dc22007853c97a,0x6673d6de800826026deadc94dd246773d336f500411016e7a62dea00822029834a80208808c6d00336c01531bc00cdb005e328018e979d66c106c3c4b25b3608c920806eceada500102c054d62d09298fd820580960ac6a968494c7ec102c0413ba835cf5b7a0020480b9ea6b168494dfec102405cfc00081202e7b1aa5a12537fb0409010486eb4356d0a0024e0a9ac5a125307ec12705c55c0a0020380a9b05a12531fb0407010a90dd68d845cf5b7e800928308b9ea6b168494dffb04941845cff00024a0c22e7b1aa5a12537fec12505cf5c7a0020280b9ea6c568494dfec1014044ade1d6926aab68500123054d62d092983f609182000048c16354b424a60fd82460ae0500100c054d82d09298fd82018089c5efd48e95200002932a600005261173d6dfa002420c22e7a9ac5a12537fec121061173fc000908308b9ec6a968494dffb0484173d71e80080202e7a9b15a12537fb04010113964c85d1b4ec22e7adbf4004b861173d4d62d0929bff60970c22e7f80012e1845cf6354b424a6ffd825c2e7ae3d0010f8173d4d8ad0929bfd821f0226cd529ab0f2f5c22e7b1aa5a12537fec12a16354b424a60fd82542e7b1aa5a12537fb043a058d52d09298fd821d02aeaa6600331c016558ad27267d4d04706d56a6005002a43250ecb5d8fd23cc76db6c000cc3004c30ecb5a9b5c68c7d708b9fe0004b10000258b9f80010b81000085c08000cc10058d52d0929807ec1545a61d96b536b8718ec06c5a9a8494c03f60acaddd9c75e16256951),
  (0x3139e087d4e09844511c940a6326f2956c399,0x531d554c00a0055105b10b913184e4b6f940051418496d52800a282000014445c8a00218808b620c626309c94d62d0929bcfd82860c24a6b168494ca7ec143045c8a00217808b620c52744a2da50010b405b6c0033dc01a55bd4c45b4a0021580bd6d80067a80200001461796bad80e8386e4b6f7013a1b424b6a940051134cad80000292a7956e93269500421010db5456d326950041f0102506bdd2539411c066b00000a62d55cf5cfa0020d80b9ea6cd68494dfec106c042ad9cccc9c0000288b373d4d9ad0929bfd820c809d8faab18ce39eb9f4004170173d4d9ad0929bfd820b80923e8a9ab3adb608486c9c12),
  (0x124e96356d66a57a11bd654dc76459350d43d0c9a,0x3400a7c074848001181a382ada5001022015358b424a63f60811009102815cc0808a00154e0a0d000080a02e7adbd00101e0173d4d62d0929bfd8203c02e7e000407805cf6354b424a6ff6080f0082bd81010c0025b19fe868000403015b4a00203402a6b168494c7ec101a01000080d00b1aa5a12531fb04068040ae604041000ca76e66323400020080b9eb6f400405805cf5358b424a6ff6080b00b9f80010160173d8d52d0929bfd8202c02057b0201f80063e0b03b9a4d8494000288ab29c22e7adbfd001430653845cf5358b424a6fff60a18329c22e7fe00050c194e1173d8d52d0929bffd82860b9eb8f400404805cf5362b424a6ff608090089dc95c818b7e5184e5e0001498ce800029328c26e7adbfd00141065184dcf5358b424a6fff60a08328c26e7fe00050419461373d8d52d0929bffd82820b9eb9f400403805cf5366b424a6ff608070088bd672f79b11423aac24b6a94005386125358b424a653f60a70c24a00014e18498d52d092994fd829c2b914004028054d92d09298fd820140227b551e57cd2a4ada050014a15358b424a603f60a508000052858d52d092980fd82942b814004018054d82d09298fd8200c02131882eae43ceeadb6e7ae7d0010020173d4d9ad0929bfd820040223b26891982796800005118496d52800a10c24a6b168494ca7ec1421849400028430931aa5a125329fb0508572280087e02a6c968494c7ec10fc045b8e6cc2688446926db6c59500386262ae63adb6e7ae3d0010ec05cf5362b424a6ff608760225c1038a1a1445b6dcf5cfa0021c80b9ea6cd68494dfec10e4044877ee392844063b19d000052c165b145c0a0021b80a9b05a12531fb043701250fc4f5a2b44519a80002b3a000014215755c8a0021a8082ac103165b88a031),
  (0x645272567256554f6daca94b54565e4e8,0x1b6cdb646c450ca4f5d7e1e123ac30a352a0a07d7732a26b0d800002688831421596e54fdc58664c2836310c779f5cb8ea24a054025880374074a95c30289ad81a1d1e1a9b2066a4716c329074786a6c819a91c75864a0860d2884e30c46b0c00004b114a4af6ea6db00513598481000922a64b80182b0029706033ba61da5338b30720400252a64b801829003464180cee987694ce3ac303b3e91b1ad4aa234cc30b342442b20d9d7134cc6448933daefabb1b22d9b0619fff07eada8e0076c74014f80e90b00028180),
  (0x5939412268704c473c45411950438a638,0x6b6ca63780185d0028dced35b6cce8fa39625b6c636db2a8d7c99d03310aa34199964c085e10005b30fa8c93409599964c085df000663bfc04cb6d8d6d560bb5b6ad2a76d860c719a04738fced80319a047343ceb0cd993e7215dc94b0cd9d1b9c8577253a47e50d0530140093827143f28d25619cac187d3849aa6014009e2c314c028013a151a80e95594d161e8000026c228634fbc69),
  (0x26823c2e8033377081632f36332477668,0x1d95ad22aceb602a6050026c259b02181c001b09cb59b636d60b927d13b00954c642ceb602a60500268966c086010006c1bbd6d99a95c910c9d6db94a2a91829adb000009d092800004cc1507d35b6f454d5cd2537b030da005d254dfe49db64e980000ac8e7614133d33b62427e1e0674db02c7d27612db18a07d27613ad847be69adb0d5cd2537b030c200491f4a884b6c3693d00617c00b92a8de819),
  (0x208d8405a198f88a231b17cd6daa61c4b04b9,0xd0199b2c8fc87699666e5f80494b53ac0082a1a6299800c4b801080fc12468d85b8886964d31888c9c944234b6db023a637ab209f3a04db5e8340e0a1b1b6bd0da850000088a022538a75991a029805002720a451073f4a329363260000a22a8a531454c0a004dc12cd810c26000aac3dc5a2a7f28c98000292000014900000146100000a08253005002820953028013504b360430880036df7c97796711d0cca9814009982b5ef62f649711686665656489e851c3fa98ecc26851fe08d361051),
  (0x837b325437442833304b8e37373422308,0x68aa00a005112d1810c92000ab4914d09aa00a00524b46043238003a0ad5bb33a01504365e496cc00000292287d7ba1eceb660186b7eeb2db6c0d1287e9d1e69d0198e2d74d300b8d6381258c1248b3b6b3aca2a214008982b22a35c9000091088ae4929bd818a900225e2bb4d30311d11e8425a60634abb0e067605bfe409f5a74096b2e8d0198c3c4924),
  (0x302d45b9a8303d75257d434b528ab0708,0x1adb30b0d57b5b66650355edd0000816034a04c146b94000409012410004984d924a6760635c00a16ccb38935b940004070124100048853928031aa00556659c4b55048f36ba67660405d011e5cd3b6c000116100001290c6e808e39e9d6c23df346b6c3572494dec0c658012476c2cfd935b6c336d76c2cfd96db6db325afa71efee9d5302801168168509d9436300010a812455442801158110b17f1848d116300010981000009382a88500229022c3e90b93a4d00a600a005316a2e22d825a8622),
  (0x6e2742315c78284f212e2476a5827b218,0x42230000ace8d80063f400aa8e3ba056b113276d987ac12339fdd9c017312f3f54cf85b0c80063d4009a6a2cee80548140095825930219fc001d4ca680152ea6552692982a012707558edd033d7ed66d96b900313a56d58f33a0152050025c25930219cc001d4aa6a1130000a1092819000c7280144980a804a8552ab61430000a6206528018e3002ac34ff2d850c0002888329400c708016b458c93b53c1f89),
  (0x288ecee581a0d8706de01f06e5c652ae08a69,0xd6c98355003cc13a9c346b25184bb96e424d6e327c16df50013c461330cb51765b00001344d61dda510f3d398c64ee56bef3a0330ed218932698c532730152966cb360434d8002977f240a871e62e7b8209b80060e7b8209b8005ae7b8209b80058e7b8209b80056e7b8209b80054e7b8209b80056f5000f9535eb424a67ec0f95d000d1643405730209a8005d000c3790006e65035d8280dba74d06860a00008720205c2c104868740030dcc0012980a0049a052e5b820978005a1450e94fd91a022e8a2a40a0049604b26043478002acb11d069e934000004f8400004ec129805002760952050024902593021a34001db8de19ac7ca1880ea9801400ab0b280031fe0046cc6e89755311),
  (0x2c3d3c552868609e2e36342636396c4c8,0x1a36b667a449acd80d98e7998b2dad812dbb25cf29cc000094b0f031f35c81ce8198b4b746819b2c9810d7e000a64d2bc9269ab6d80064c400ac6d93619508000288e8daba24a6f6064bc0092d305e7db536c93f40265ce8317303cee9a5b4e5aa1651cd3a0c0b45746b60cd334ac249ad86635dc52032db6d6d5000f70598a686a23b729d6c97ad5003d4128550),
  (0x4e0e0842a6036602e8349a8e85a331288a4e9,0x39414d62d0929b7ec11c5800005240e4146e0e675b19863a31decb6d86c8e69002f9e9dc850161d4342154c050024f02f0a000caa8014bd6a801e5809477161237949040012f0552050024d02d924a6760654c00b8a8d848bbeb749a4a000027424820009682a90280125819c9401951002000026a0aeee77b58bf2d800023102b6a80078a02c00009582db000ca7801d562ecc8488130711d80001178136e3307abf708218e6d800652c00a8cc1eafdc20263ad89422a801ff0225ac32cc054445b6cdb6c6e1dd1eccde7618e87c94019450025e47154c83c9ad806b6aca48c6bd116b31247e92f3a86cc7066d661b408ff70f651),
  (0x1699060552a9bcc63624209cb4b6f0e504309,0x340e92bc48659b25eb5400fc404db313029d3ac0e92bb21659aa605002732d9897cb29d71800047c1619ae44f5a6b7282dba8008e826336d861d312d81a53300197100224a63c933b0037688df3f4e8b828007c602161146b08c9f052d8d424a6f7ec13611944229adb152327c14b64d0929bdfb04c8660100264259b021bd400156769fadb00000292464f8296c6a12533dfb0526327c14b64d0929bdfb04f19804009e259b021bcc001a6769fbadb08c9f052d93424a6f7ec134660100268966c086f100073f445c966cdb14aa6373675ca0a6b168494dbf608b0b0db6587db4d5402883e612),
  (0x5a6f58884c53817a6c529ad0929269e58,0x1a012d294cc00667400830568000093c08000005184ac8cdecd9340800000a10b4d12ed499a180a804960648602a01258100d051749d6d800078b00801e49adb000024702058a33ac13adb0000f0e01612f5aa0078700816a5adb0000252b6a8007850098634638627400011b811705000f06010b0aa3405300a004dc138a2154d01512aa6050026a0966c0871500055a1311a4a925300500292000014c553028013304b360438980034d0988d27402aa981400988259b021c44001d802880b2db0364003306005136015009f0abfc1c1bda7518000456055128252ff921a65a505b7500114818c9f05b5ea00298a327c16d7a800a48236db3cd8969),
  (0xa77865a982d975a1989477902724592b8,0xd6df0c000471000047114c5f00337a00499ba05ac9adb7b6695ea8022888ad1f206c1de5b6df3c00046452b47c81b0779d84145bd4003d68054d7ad09299fb03d68045605b86800022f80a42920ab828007ab0081571a00008ba02000048e04000090e02a60280121c05705000f520105cd000004528044aa600a00514128a36aaa0100053155005002860968c0873b00055f0568040014455401400a0825a3021ce4001f4363680400149550050029c25a3021cdc001f403b740a600a0050844ad80066a400b5156f55401400a62d5d12537b0334e0063a8346e83550d2c9720c30419d019a8568033420040f45d6d805066f49),
  (0xabe520366da3a8682e51421c47a3e96c6e4a9,0x1ab68a0022702a6b168494c3f6089c09c2b1aa5a12530fd822702b7a8007d300a9af5a12533f607d30085c35f05b7500112817c14d62d0929b7ec112817c3000112817c18d52d0929b7ec112815c14003e88054d82d09299fb03e88042e341d000c44700058b535092981fb04e854c028013a16354b424a607ec13a1a519a0f9e000232c02b6814005115358b424a603f60a22ab16a9a125303f609b0aa6050026c259b021d8c00156ae57cf0001192015b40a00292a6b168494c07ec14900000a4b1aa5a125301fb05258b54d092981fb04c8553028013212cd810ec2000d3572e83e780008e82316a9a125303f609e2a9814009e259b021d7c001d04175b00d2eb91c693b0695b5d4aceb6f8600022e0800022e080007c30099422b49829adbe0b6ea0022a0ada28008a82b6a8007c10096d050013212da0a0027c2b7021f58d52d09299fb03df8056d050013c7400004f15330019c90022a6d184edb0000f7a01d0000026c2213965833b6d86cd2533b0338a0048e9654091e9d6dadaa001ee40211442869a6d8225f3c304b600000139104c11699),
  (0x299d8ca6325406b735f8ee7e35c692c914de9,0x6389d583ad3a0a59db3d18c98000292def5e5e5fd59e7ec23474d9b024976eed6000810412c5b360e90976eed6000810412c7400a7c075708001380d5b54003f48054d62d09299fb03f480748140ae60421d000ba00188c2000aae06adaa001f9c02a6b168494cfd81f9c020001f9c02c6a968494cfd81f9c0205730210d8005d000c45f0006e0d3156d1400472054d62d092987ec11c81c855bd4003f28054d7ad09299fb03f28046302aac3a8680002220be0b6ea0023702f829ac5a12536fd823702f8600023702f831aa5a12536fd823702b828007e300a9b05a12533f607e3008f860002384024d0ea3400011e15b450011a815358b424a61fb046a0400011a816354b424a61fb046a056f5000fc201535eb424a67ec0fc201000008df00ac3a9a00008d0be0b6ea0023302f829ac5a12536fd823302f8600023302f831aa5a12536fd823302b828007df00a9b05a12533f607df0087c300011ba0158779af86000236c0200008db00ba00188aa000b16a6a125300fd82b2a6005002b2c6a968494c03f60ace858b1a09c6a968494cfd81f6c02b680a002b8eeaa660033ca0044681da6676dbe180008b40800022d020001f640235a2c97a52569db6f8600022b0200008ac08175fb54b84e76df05358b424a6dfb0452054d62d092987ec11481044dd80b7f2e79),
  (0x6141cb02d22101083529084aca14c894643d9,0x354af9300012304112538212380054c9700301d0017ee3034d000009b0be0600026c2f9300012104112538212280054c9700301b001d11e9625f00c00056740f64a914133b6ed6e9ac69d6601e63343ea96b9d80ecc86717c5b11d3e4c0004b104494e084760016c7e6f24d003dc78f73997c1800094825b76f0ecd3a01eb9a8d35043d4e084660013735349900009a226a839714337d00919a00204d0ea353200013913541cb8a19be8048cb00105343a8dd001c791a6802570810525a0540771f927299),
  (0x8c0ed169d7c0e9603f65328625d1910c26aa9,0xb6a5f099a448958857dfb85315b533348912b10ae3f70a620b681400524d0ee99659f9d001e095f746de5b00d5d12537b03039001259749515ba9c47551ab4c8d3244ac42b8fdc29c20437079e36ba5b1ab4be13348912b10afbf70a4b56999a4489588571fb852419cc1156e31f3ba80bd276a9be9504000288b7a9ca914315ee0c0c400421730c9d46cfced96eaa599b70311d6cdb297800c49b000408b3150ad70624d8002b1c186b7577cb66d9a97800c499000408b3150ad70624c80021eba4a2a5db11d001c08eb0597c03000159d0399e00314fa74d0d86229d79d81ec6852d4558a23a03c35f0600024a0a8a14cc00603e002a5e003123400138),
  (0x198ec5a2962144d8753bb64de4141b4605039,0x684a017d80b92d0150ee13de88b38e96f8147e974b725cef4eb6db652f0018986000b04598a856b83130c00180b1cb4cd96db6db663468ece5684a74010d12b10af7060a20027a98a3400868958857b8304f001b8f6fc49a1f018000a22a9941429ce1b3362cbe0b68d4005256d02800a480000142116d02800a0c09d4f05c81fd3a0d42da05001408182e136aaad4a888d1ab8cc8dfa738000014916d02800a68342d705a4931e7557c0600029434a356999a4489588571fb852c101ef09b4a94a54994df0d8000a30ca7800014611ab4c8d3244ac42b8fdc292080fb1941dad79ce86ad2f84cd2244ac42befdc2842d5a666912256215c7ee1421054f05a26b2872),
  (0x2d480908c188e914321a8e860b6481f852289,0x1a00b6828009909aa4234994e8b6e0a002b3aa90f538215280056d050013c40000278a97800c4e900041114b32e7614ed986cf6ac288aeffcecc5c94f4bbf802088c002002ac0d93737ce801336fb19935b0031fcec3752db661ab9a4a6f6060e2002471e4df028ee7402516383b24d0039aa422d996801ed2ccb9ca539cdba5364673a3e0600026424a10b538214880054c5f003067001282a683e6600027883669299d81832800934098d7ccc0004d10a4d401831800eeb9190124d2a789e99d0081693f4),
  (0x5abbf9586236575a2e312e45a5798b338,0x1a38a087a9c10b1c0026e6a6ab32000135044d5073568494db7b049610010658e8751aa4c64c000149990000998226a839ab424a6dbd824af80080000050869a1d46ecc80004c4100d744a5f89636000004de04f5a655dded33368119558c78cec64c00014c750682afa12d8d1800028882f4aae85064e703a74eaa9d004c45d09d912db708c1953a025042a45398f234d0000004f15b414004fc12da0a0026e09d3ce0b094d1000009e82d000013504c2745266672b6828009d825b414004cc1a1552116ece803296385724),
  (0x6c16d4cc6251d4b22923c1ddf2c569c8b24d9,0x23000c52b0004b5522f4bbf80209a4003acc012dc50f870000c5e470d81a49c3435566b2785d8ec60018a4e00086f5c5c10b8c002050e660c757f91b1800629280021b1528a5dec0104c60016015bccacb08466268035e3b505b4cd9d4529b00002b3a03682792e5891f5571c362939aaf604b6e5d2448e801e0553c340e828000088d00bc6be0600027c3ca5b414004c501000024d808a0aa660030ab00152f0018a320009cd157ccc0004e845cc14004c3016544d4e085a60015327c00c2a4005fed55497c06000292f9980009b08b982800982020000142144d4e085a20015327c00c29c0068f6aba3e6600026422e60a0027f0244d4e0859e00178949ab680a002b2d000013c40777272c2761f030001344125597d7b349c200123c040780aba),
  (0x278a0582d3cb252a8e4b4048c64431bd52aa9,0x259c6415008bc08079e568019b4f7a6801bec10c96c2427bd3d6691905402270338c82a01138100f3cbb62800030d30017ae2e085fa0016255142ca61fb044a054ba8d2480004a4103649299d818688009363d9292692400024e08272500619e0034bb1e3a84653a600002b3ba816f8b8217b8004976b74ea94c60018a72000eadf17042f5000b30a66042f500080217a8004d2b32b42ffb7c4730146667590c08d319d30000159d00263343f77979db2df17042ef000b66098b32bfb29900474a816f8b8217680049ce71559a9523072d9bc004987001a08000524013d6be92febae748c00314b40012df17042e9000b30346ef725d95f2),
  (0x169206a3b4cd71d28b3c2b508253024574aa9,0x1b6ed5faf329d000ad2e3312747d39b66590bada288bc66283b2f0c531c9aa28914c3f6088e021720a00252cc7f813326be0c00048204215b177000426500118b545092987ec111405510a00445018c00315840012c58110fe000fc69f03000136165000061e200325c5c10c6c002c4aa28594c3f6088602b343e66000264206cd2533b030ef00127b657ccc0004f10526a00c3b40075eacf6ebe4c0004a4102e517043150008000029c2fd7238e27e4c00049c102e517043130008f71eaa27402963a29a7c98000918206a4b0b0ea75af9300012104000000a22000014c6db48649d180062a7800218089418ab8fb83153c00150bb2a3ce5a728a8a24530fd823102c9aa28914c3f608c4080f3ea),
  (0x651eb99d877695240cdf800b82acaa0f83a2c510a,0x1ad83b8002147800b5eee000851e002c5a9a8494c3f608de02a6050023780b1aa5a12530fd823780de0ad73000433f00110ca1af8300012e1e56c5dc0010a340056d0a0024902a6b168494c1fb0492052158b545092987ec11b405510a0046d018c00316240012c581114e000abcbfba35f06000254200004a85b177000428b0015b4280091c0a9ac5a125307ec12381000024702c6a968494c1fb048e058b545092987ec11ac05510a0046b018c003161c0012c581114a000be362a926aaf80c0005117c9800093082e4140048a054d92d092983f609140ce51704341000b1aa5a125301fb05084966f86c5443294f000029329be1b0001497cd800091082e61400486054d9ad092983f6090c0ca7170433f000ca6c6a968494d87ec14c653c0000a6328bb4af758a74f9b00012c41730a0024102a6cd68494c1fb04820529b1aa5a125361fb051194f0000288be384e1c21d2f9300012441720a0025e0a9b25a125307ec12f06728b8219d80047cc126989df348c82a0118406719054023080814d92d092983f6096827e13401774b5b177000427f0015b428009582a6b168494c1fb04ac1b158d52d092983f609582c5aa28494c3f608be02a8850022f80c60018af6000962c088990007c5d941236518396cde0024e8800b28127c5c10cd40025824d009936718396cde0024e7800cc80004c84004fab1d5a9a94e3072d9bc0049cd0019900009e200d7cbe3c27cf73a7b71d3e3eff588d91f60a30b43c63a05c82800970a9b25a125307ec12e1529743ba74a3a4d02e414004a854d92d092983f60950800004d858d52d092981fb04d876ef32002ff2),
  (0x5027504833c1f10b24ae868626a4bbfd74b59,0x36000004c8405d08476b1907f2f69267fcd1d39876000009e202e8423b32f87664205bd64aeb1cc3adb18ad3d45a2c9c510eb788897115a16d8ce8c13d45a2c9c510eb788897115a1d660694692bd710c9e3a2c8c941584d660d5b587051a6e0f2d1b7ab0dcb42db63120c20d9d1f652ca75c7ccf23dcd0c552029182a40522f5480a45ca901488b5480a4542029132a40522641f5a307a2bd45ff8861f03115e0002b3e0622bc000547c0c4578000a4f8188af000141f03115e000253e03b064000b94b340fc803427800d25b002aa6006a4e00a5a12537605a59000bc01ac800624a002a660031250010005a57000bc0340002d2a800568494dd8169540025e0294cc0813280010040994000c14028c0681c801694c002b724a6ec0b4a60012b981026300028d81a039002d2880056e494dd8169440025730204c2000760),
  (0x264b59412737383e4a48192f735c82508,0x35b0949aa8d36c00002588839e469adb62404004914c7a41612db6cc6359269830ceb6c242ae8d6d98476177249adb30f1ccb1865b6d9a176b46fd14ed9bd63525dad1a90d3b66d82cc66d9072873a3e4a0d61a4542e4a1ad8ca5a125303d822e0a545f7b1234c372800022a097101dbd935b63252968494c0f6089826e83b80252db7adaa20d09068ede39),
  (0x36404b247250e28ffd36399f24a93e2c8,0x3401c33f6a4ea4d6c6d6b7acb5c172db0d96468c437b08c23a3c2844c1a000041a054b424a60f6083408986b6295c50000445015ac69b0a5a125301ec125054b424a603d824c2a5a125303d822180a9d1a9a6c2a0000488400009182000088202a07d6b600000292a5a125301ec121054b424a603d8258a968494c0f608fc0aa25b913adb0263d20e096db022c934c24675852d092980f6093094b424a607b04720608d9469b0e8d9a69b0a5a125301ec12c4a5a125303d8235025e125c4b6db1a58ff85cf19d27682f21e9),
  (0x2b3a38544a815d993d672e319b7327398,0x69b3c7b1c24d61b1661b329ecb0d9d230d994f675c511005008040c891f435140004541049123e8d450001130449704c4c1ec10d06448fa68000044412b4a10e186e64a3c200000a48000051850a00500a48a3861b993ad82567837b3532d5485014022e80d0571e38a0d22d748802afce16ba44014de75b73d8d42bd4021c2e7b1be0010e13c1bd9a596c1cf63514f500850a36b8f1c5029d0f2055121a009cdf33cd348),
  (0x22a6ce6dd3b31f9f24ea452d5a9e7,0xd098698a68a3e6359400009082000012b0499a000012e110a00500a22aabc55200009508da2800a0149659e81ba0000087408c42a52c96c42814021b0236de5e23f0533a0da975349c00012446d9640eed4e0000948db74903bb74db9351a0d8bc9a9a0db38bf3adb3410ada8d24edb1949514206746d4728),
  (0x42e5df989510b86a7dab674ddac07,0xd000fada6b6d8091db9304b6cc3338a24b66ce82140a0108404d4000115201412c535b6000009a29fe76b6d8e80100272cd498022740242669ad98658edd0e25b30dd23b74389d0da8751a0db8cc43a124d350163c0600cb41b6eb94df75e9c1ab5f4a074573a00b9c8216cd2c1b6e6ad73cf8a69),
  (0x609088f7be9f62716c8b3a3934a23f448,0x341054e0a440140201c027cc3621400011f81000023280910050080500a6343280004018047146150a028046580543342140140264285028040080442802804d4142802804c20400011920141b354f1000087e02000009983a000027e0a1405008c70089cdfbb8c8c000159d10a00a01310400004c411448e8276d3100013936df2668819e69d010a00a013a1000023040282e2a68000086e022a000026e084013d42802804c840000149000045e8044ec59c9d6c36db1ddb5e4b669b7254c005b3b0cdfc8cc02d3a10a050085a0221401402743a800022d402f27ea680000026887fc3aa004009caecec4d49),
  (0x2533361d6aa155302d362e35322e343b8,0xd631d395a6b61b08657b12d98d83c49fb5674627251adb65298a850140239c0310e4a6bd5b6000009b08000098828501402394021f56eb6d800000511d529d80093b061e129f2b3ad807402192ccc243e983d9675b6cd4657b4d360ccb9c3dc96c1ba17387b93ad8319b2aba6b60cdc2ea0496d998951fa0d199),
  (0x6ab54e665c4e74587b52337d52b72d348,0xd6dea65e52200a0108e0145dd2b7ac0000288800002842000014a12200a0108a013a66bbb3000023d02c6c58f24e800004820400011d81630ee75b1d080009782db56a009e13adaa00004b4118c3b7d6d8000014944014020ec026802744eaad8000099086dc843b6d52653c0000a4b6000027886dd043b6dd6c00004d11b620b1884b6c187885b06ce9958939ec6a968494dff608ac0a71534d8c00004c855438027ad8da68000278c613939ec6a968494dffec1494db3d9d13ad8377e2712d83611f3144d9),
  (0x1ca30c64d1b8bc6c32341cd1248cd8a460519,0xd6502282166e9a6800009908000013e1214014027c213374d4f1d372040045d01465729c89d00001345b489c3d04cec6ceb50724629d0cc58171849a60342b02e3096c06a5605c613adb0214050088f802a157d2c49adb0d4850140223a008d67fdf0d4b7a85028042980400000511093c16217bf3b6d8c3f7920363be23473d8d42d4929bfec1124066e7b1a85a92537fd822480c9cf6350b524a6ffb0449018b9ec6a16a494dff60892021bd3c177f34b40705682a1a62c28434151a60000124819143dc374),
  (0x43a7ec1d82ec2136f845368628f2a17cc21b9,0x1982485034023b0320200476063bf0ae667473d8d42bd40200a00b9ec6f80040140116951a6c26e7b1b3e0014218c98000288aa4ae7b1be0010030040002006008850140237034a850140229600a834a8d426e7b1a854fa805318c90a60500a4a1400a01494280140298b9ec6a15ea010010050a05008008020000235028500280518400011490050674bf84eb6000008cc0b6e456581c4b6e7b1be0010fa01000087d00885014023102c0000298c4a80290462043e62fa4675b216a494c0f60888210a00500a2244ac8e5896dcf637c0021e40200010f20121405008b408ab825060f608790087cc4e58ceaad8000022b024a000089f80302b1cb925496e1373d8d9f000a48000022902000014c4000113d00685639724eb6053e30e4cb6c339ec695734a8dfec10e2011248de1314e9b0000088c086fbe55d96c14040044205726387b13e9d052d092981ec1133005c1a8680c1a8),
  (0x2587528fa2c8b8ac94289e4663f13cf2e6859,0x36000008b6022b39184e8038753556c94000102300474a85014022d600a843aa1400a01496d0a00500a624281402042008d0a00500a30800022d200a14cb6dd6d83000022ce00a13ec2d66cc3a249d13ad810a00500a224523d5d6c00010190058ab825060f6080c802285c9a4e9b0000405c012a11c0eb6cc600001490000457401809ca6a93adb060c47e24b6db604b7c24f0eceb6328dcd4d9b9ec6a16a494dff6088c0aac214050088203373d8d42d4929bfec110e0121405008aa80310e6a9b9ec6a16a494dff608840800005263260000a4b085014023f03373d8d42d4929bfec110a0121405008a980340e6bad84280a011e816915005208f4086587a),
  (0x3418ca687788e150c13b4519c3635265384d9,0x1b6db7a66b93f02d12fe338bb63b6db6d50b6a41bc46edab0f4750a050082180286029306ae0a3505760552d092981ec11890050f0d000045501000008e60200008b900a1405008e602a5a125303d8230e00bc69229e1721421e68000026e0800004da0400004ee050a00a0136810f4e980000aceaa00002750200004598050a0028057879473577420001330414008013481435262d9d30000159d6c950a00a013381000081a80221405008d202ca85014022fa00a8522fddb000013281000008ce0285001402a43a00008bd803435d5ba275b06114304a59d9342842804c205b3af1ef67ba7621405008c2022ae094183d8205a008adbdf1319180002b3a85005009e82000102b004a8a3b5b84408011740556fd889),
  (0x935036393954823e79989a3235752c348,0x35eb040008140885c125307b040a053cd39096b00000a22028ce29face6d9d9440b84d3ad80d955d931b2d80d924a715134e81b341214810b04d4d9a692b0a008482ccd15852042414ec04025b6d8cd87fb9c9cceb6db2954b424a607b0467c014a2c535b6d8000026c3aa968494c0f608ce802a041ebd6e7b1be001010400020208000014445262dc9d80c3fe4b66674db6c0f1c7025b6db4d68494c03d8272e6fa880199d6db6021334d6db6074f1012),
  (0x408dd44459d73f0fd86e3d5f2522e27d78c79,0x1b6db654d0929807b04c8556760ff57a9d01b714f3f7c49adb52d0929807b04d1668a4290200809a6e6ddd96db6db4695f7485ca761273d8dbe001330494c573d8df0008740800043a0442802804d2052154942ca607b0471c0159cd849cf6352bbf40131052b014013c52b014013105cf6352bfa0086c0a5614010d811285a807804ce052b01401338152d092981ec11c50052ed150939ec6df0009f0800009a2000027c2e7b1be0010c81000086409a85005009940800009940a928594c0f608e180233ce361273d8d52d0929affb04e854b424a601ec13952d0929807b04e85cf6354b424a6ff6085c0a968494c1ec10b8112b0140131810000131811497622761273d8d4aefd004d852b0140136106d4b424a607b046fc014b91535cf637c002130200010981550a00a013f0400004fc1345214810981303a350939ec6a577e80278a5602802788300000a4b52d092981ec11bb0054ff9ac9d601800009d821e7ad84b00d0a00a0139043c3122b6742292b0a0082c08da968494c0f608da8029702a6800004f84958500412046ab52d092981ec11b3005c0d8d73d8df00081c0800040e0400001496cd04852040e04d264309),
  (0x27d3b552117852f5d5492ad7338cca34d0b22088a,0x36db9ec6a57f401094052b0a0084a02078fec82ceb9ec6a57f40108c05cf6350b524a6ff6084602e7b1be00108c05cf6354b424a6ff608460224b28d849cf636f8004e875a573d8d52d0929bfd821080a968494c1ec108404314a150a028047ac0148c0ed324d849cf6350abea0136142802804d142802804d85cf6350b524a6ff6083e0285a925307b041f0121401402620a50b500f00988200002630200008f4802c5ad04ff0e9424e7b1b7c002642000027200002642e7b1aa5a12537fb041d0152d092983d820e808000027c20000261029580a009f0a1405008f3803309a0fa8b9a761273d8d42afa804f142802804f1085005009d0a50b500f009d0f8a00008f2802c4fa3004326b9ec6a968494dfec1064054b424a60f6083202000026c2000027a0a56028026c255c528307b0419011969e9bb37ca1273d8d42afa804e50a00a0139042802804c85285a807804c8400004ec100004784019993bcf6b0ef3a216a494c1ec1054046e450000477c018a7d17fe1934e7b1aa5a12537fb04130152d092983d820980800004d10000137052b01401344ab825060f608260232d3d3762f961d46354b424a6ff60822026e8020027340080135061dfbce46f2cb11d74adb14b424a601ec133054942ca607b0476401517d17edd935a12a594c03d826c2db3500001310400011d70066b2c9bddd9796b000013216d8a5a125300f609f0800005115250b2981ec11d500462075420bad11db6c00000a4800009d08b42a94c6195f31d6db62968494c03d826c2a8f7e75dcfc22),
  (0x19db58c8e93289e298343409b178683a10231c8ba,0x36db6264140100a011767bc044eca309b9ec6ff8005118494000288ca708b9ec6ff80051155cf637c00200c0200010060110a00500a382e2a928594c0f60883400ac9aaa5184dcf6352bffa00a4c2495a850052653845cf6352bffa00a4a56014014973d8d4afe802004029585004008044a16a00f00a2829580500514152d092981ec110580149cd2add1cf637c0021f80800043f0112a1400a014304c5341214810fc04a075d6aa4ac28021e808c0000298b52d092981ec11038018a9eefc132b0a008760266e7b1a69afe9021d80a7acf5d8ccac28021c809800005259a4b0a40872029e934f633ad41b455d5525c66a0000acb4e7b1aa5a12537fb0435010c000028421fa35b1b3ca708b9ec6a968494dffec14930d89c0974dfa75b4100021880b64e052e732da495a50042f016cec4e1a7029d6db73d8d4afe8021680a5614010b404d54b424a607b047dc014a0b1dadb6e7b1a95fd0042b014ac2802158080000144754b424a607b047d401545dc2276db9ec6a16a494dfec10a4050b524a60f608520207df6cb8ceb6db9ec6f80042701000084e0200581712),
  (0xbc402cd64499c37aa8b59d495194e7ce8a99d23a,0x6b01577fc232db330aea6dddd729d4ac28020840285a925307b041080508142227a584641ae7b1a95fd0040f805cf6350b524a6ff6081f00b9ec6f80040f805cf6354b424a6ff6081f00885df3761d2f21bb0a95850040e8050b524a60f6081d00800040e8054b424a60f6081d008953e2cba89dcc46ca00009640c2580004b205cf6352bfa0081b00b9ec6a16a494dfec10360173d8df00081b00b9ec6a968494dfec1036011342a03849258d44d9461373d8dff000a23092800051194e1173d8dff000a22ab9ec6a968494dfec10320152d092983d820640252b8a85014022230029135fc742c0d7e338a5184dcf6350aff500a4c24852828052653845cf6350aff500a4a1400a014973d8d42d4929bfd8205c0285a925307b040b80485002805185285a803c028c200001450400011108016127a5b8faeea0df348e8e7b1aa5a12537fb040a8054b424a60f6081500894c54ac0280284255c128307b040a8044d7a047d5997a0122d5485a925307b04098044280140298a50b50078053100000a0820000887400c4a6a5665a8ae893a458c2d492983d82044024280140288a50b50078051139ec695734a8dfec10220128a7327d988c2db8c1a30b524a60f6080f0090a00500a4a50b5007805240000294255c92a307b0407804a2945d54546a6924468eca309b9ec6ff8005318494000298ca708b9ec6ff800531d5cf637c00203402000101a0114b424a600f60a30a928594c0f60885c00a8cd7a047bb1220db229461373d8d4254b29bffd8288c2484a9653287b051194e1173d8d4254b29bffd8288a12a594c01ec1445cf6350b524a6ff6080b00a16a494c1ec10160134000028420000885400d0948631117837f9b56c65184dcf635285abffc029309250b52878052653845cf635285abffc0292942d401e014973d8d4afe8020240295850040480452d0929803d8298a968494c0f60884c00a1290c6222f06fd64d58e8e7b1be00100e0100008070094b424a600f60a22cd048520403804c695e23673f31c4b62),
  (0x778ad1ca304f5871424a423745451f2d8,0x6da0f7458dfc002442d13514653b99d907ba4c6fe0012c400000a4be45191a2675b707ba6c6a968494dffb049174d4b424a653d82488eaf489625b6e0f74d8d52d0929bff6094ba6a5a125329ec129295e912c4eb628a1cd9546b74a0000123043df674d1f128000a62d4084a8b12f88a0002b200002643a07ff4648cedb6028cefd711d53a000013440bf3a93596db603cd502b112d3adb0c8f0c860935b6d8da131df17765b6d8da56ff7d88ce9d0e025d1a6c0c2f0924),
  (0x1c0c32f0210d43d1d03c0e0430fccb581049bc73a,0x1b6422e7b1bf8004b10db3f3fe853a6dc1ee9b1a942d5ff8049174d285a94f009223ad5b3fd8cb6dc1ee9b1a942d5ff804a5d34a16a53c025252aad9fec67401397d1a6c072b16fb24d364a02bef5fc596f4159216a03c024c2f764e737c74ec34eec7acfb25ced82ec722333dceb6d80cf6b0109b52db6051b6b0109b53b07ba2c6fe0012305d050002460c22e7b1bf80048c1314080a3507ba2c6a968494dffb048417414b424a653d82420c22e7b1aa5a12537fec121054b424a603d82420833d3d34f8940005117460f634fc00288ab07ba4c6fe0012e17494000970995d1e906e4a537c54b424a6e8f60a4ca6e8c1ec6a968494dffec14994d4b424a6c0f60a4ca708b9ec6a968494dffec14983dd36354b424a6ffd82542e9a968494ca7b04a8529a968494d81ec1421459269846ce9b6845cf637f00093083576e3332),
  (0x16034178430d05c0e82e0b83317ccb4bd2996c79a,0xdb000004ae046ed2c13029dd5b04ac99124d36d3800013441ae17cf88cb6db191d7f9ab1014e998105a135b26b6c000024d021753aac0296cdaa1230bb3a73a04851a4f34699816594049a331d3e50b2cb6d9930200252c96cdd98c94ec1ee8b1bf80048417414000908308b9ec6fe001210445020a8d83dd1635285abff00970ba0942d4a7804b861173d8d4a16affc025c2942d407804b84199969a7c4a000288ba307b1a7e001445583dd2637f000950ba4a0004a8496404004b41747a3cb1294df14a16ae8f00a4ca6e8c1ec6a50b57ff80526534a16ac0f00a4ca708b9ec6a50b57ff805260f74d8d4a16affc024c2e9a50b529e0126194d285ab03c0298cd0b501e012b051649a5c133a6d907ba2c6fe001221087576de2b2),
  (0x5526a46a8559446a3d19158ee921a8e0767f9,0x1b6df2a0002420ba327b1bf80048416aa9d7b5f0c4cedb7ca8000970ba327b1bf8004b86cb8f656fd3f19510012a17460f6365fc004a86404004a861173d8d97f0012a12404004a606bd68f4c67653c0000a63a821173d8d4a16affc024c21e91fc4b4254c0000a2308b9ec6a51457fe012217e7d49928cca980001496b7b9f09fa746d82ae07d6659b01c6a6d9feba9df1407050e8a3588ac00004b41095cd974d656000027c2c00004ac10b0d49125421d4a00009482564040048101758fd3aacce6d5b6dd0487a76da3b6db91e2a766d302bc7a6f9ce9b94000121049010012c81b86cbf832),
  (0x2391c5c3357bb08c9c2411dd77379c9140589,0xd66185b2e9c390cc459860be64dbe27e2cc74096a8fa0c8d037ae2dd7b49a3e250001444a84ac0a00950800012a119fbd94cbfcbe285142805248500280524250b501e01261428050093087f05cfaee7c4745402a06845a01222d9420000a484a28a03c0258c6336cf03b095231d6c03b222b685a1062d80ab571c3fd7c96a3af8d00012d05d183d8dfc0025a0e8a060b182a968494c0f608aec00b9635f1a0002560ba307b1bf8004ac100002560c22e7b1bf8004ac1000009020200004a10152d092981ec115c801548a6c1ee8b1a7e0014e1740500029c308b9ec69f800538794000024f80881f7af88a0002b2e8c1ec68fc002b3b07ba8c69f8005285d414000a50eb4020024e80bbcff9f89dbe34000494141ee8b1a7e001461d0f91591e659ea0a00050875ebc3028529),
  (0x72d3862351a250763b43a191a995c0e8a44f9,0x1b29ba095ea50051155f128000a1089425605004aa040000954087ee3a94dd04a16ad4f00a4a1400a01497c50a28500a62428014029884a16a03c0253028500a01298113b0c5275b300ec8a7259b664fa730f59d6d50075bc412db7420000a49b4a28a03c024b031cfa6ec799d6db6c68d484965b6db2adc2c320a74a28942d4078048a052b02802450290146892000123044264b2980f6090c0c32029ad492000121044264b2980f609040e8b4daf88a0002b2d095814012f04000097822da82c4c22e7b1aa5a12537fec12a10942d407804b41092a0574ceb30d4ed11d8a259e80000051169575fcccec00009620eff8cfd6e9),
  (0x3c0e9405c2d8b8d03f20ba6a45d29180de8b9,0x4a6c0000aceaa000027e08127fce44e06cdd9eb4941b329b00002b3af88a0002b8ea00002760839ff3013a9900009c82d8b5eb4938b3b5ca04004dc14963bc8a5a7404f59f9499d9a6e8040048a04b6581cd99a9d8dedb1cfab3f173b00a774121898011d94f0000288aa422e7b1a7e0014212512b0280241808000120c0440c9d4a685602805250a00500a4908b9ec6a147ea014c50a00500a62250b501e01204050a01402408089d90e93adb04c80a0097c0d7a39312cdb000005258c934b1267404a16a03c025b021e5be04b6d82514501e012c814d7d4630cce80000123050a01402570200004ae0460d4),
  (0x4e0f4ea37adf4333e7e1f39c2ff6aadd1c359,0xdb3d00000511549092980f60910916670896269db60a71a36cfa9ceb662a48494c07b04915ba1368a74b30316cfa80f7cec1ee8b1bf8004a85d05000254308b9ec6fe0012a1a510a014025680da0aa4a165303d82327002b24fef448d83dd16352bfe8024c2e8256a50049861173d8d4affa00930a56050049844a16a03c025580a5605004ab0152d092981ec119280149b9116a62a4d83dd1637f000910ba0a00048861173d8dfc00244200004884550a014025480800012a4054942ca607b046460046c258de57f941ee8b1a95ff4012c5d04ad4a0096308b9ec6a57fd004b14ac0a00962250b501e0129c040000292958140129c054b424a607b04642004a0c2fa1e21011d20f7458d52d0929bff60922e82968494ca7b0491845cf6354b424a6ffd8248a968494c07b049112b028025280800012940445750b0c7bc4507ba2c6a16a494dffb04a5d042d492994f6094c22e7b1a85a92537fec12942d492980f60948942d407804a30142805009460217a12859f6a398e8250b501e0128407a152b028025080a968494c0f608c6c00c18fada3490a1285a80f0093e0200004b6052b028024f80a968494c0f608c640098fada6be2500014b06c5000009640a14028049d01000024e8085e38744a5360000567757c4500015c59400004ca041447acc49aceaaf88a0002a8928000098c0824b054a0d53b15e30dae1179),
  (0x534d3832917028515155427c78597c828,0x6b66c00009240858b50c9f88a0002b2d16c5a784cc84c28d0e986ce9b6189f12635b4900009183a5490b2980f609040b5c9c809cd8a5a125301ec12f0432ac9ec19d256c12194d36e7000027881b4475d6dce00004d134d726fd265d09d42009c8655967bb3a00000125046ff5a69800000918200008ce400bcba3e4c9660000048410000466e00685d1f264e82968494c07b04b84306a3598000012a10000466600646cdb60937566000004984000119880134f9948b2),
  (0x1ad61729ab8a5b134d83661c7644a81d46b224f6a,0xc36e48329607a04a44aeef3efd3b07ba2c6fe0012705d0500024e0c22e7b1bf80049c171452d092980f6090e02a4a165303d8236d002a299968d83dd16350952ca6ffd824a0ba084a965329ec125061173d8d4254b29bff60928284a965301ec12504650000242808000236b003226eca2e9935583dd1637f0009182e82800123061173d8dfc00246080001230452d092980f609060200002642a4a165303d82369002373fa453e95200002932a600005260f7458d4254b29bff609082e8212a594ca7b04841845cf6350952ca6ffd82420a12a594c07b04841000004f100002408080002367003319516d59fa760f7458d4254b29bff60970ba084a965329ec12e1845cf6350952ca6ffd825c284a965301ec12e1000004d1000025f021acf87d1d2e5b6e0f7498dfc002542e9280012a14e501002728687a496998684760f7458d4a16affc024c2e8250b529e01261845cf635285abff00930a50b501e0126114b424a603d825b029bb06f64526aa83dd16354b424a6ffd82442e82968494ca7b048861173d8d52d0929bff60910a968494c07b048840000259022c1ecbb71794a6942d581e014983dd16350952ca6ffd8258ba084a965329ec12c61173d8d4254b29bff6096284a965301ec12c40000257021fa2105030511d41ee8b1a84a96537fec1245d04254b2994f6092308b9ec6a12a594dffb04914254b2980f60922000012a81119e0e774ac116dc1ee931bf8004a5d250002521d199b4e7fd6fa98e86142968494c07b04a2059456b1235b314000090408255c8e094f526b2b600002620800012f040b9f32e9481cbe228000ac80000508749200012d0555490b2980f6092c0a9a9d055fe5e811),
  (0x7e5a9e55ce2c16b9057d22eadc2adbed92fe9,0x129b00002b3a5452d092980f6095202942d40780486052b02802430209d8c393a1173d8d5250b299ffb04c4132140280482054b424a603d82538080001208152d092981ec11c680198785ba06cc2805009782a5a125301ec12940400009782a5a125303d8238b00342800dbaa908b9ec69f80050849452d092980f6094602942d407804b414ac0a009682a4a165303d8238900321004f52b00a00a4ca695e0500524845cf6352b3fa00a62958050053121402804ac152d092980f609420200004ac152d092981ec11c380160cff6589d010a01402520a968494c07b049f0100002520a968494c0f608e1400c8bc50849422e7b1a7e0014900000a48a5a125301ec127405285a80f0093829581401270668329207a049c107fc445ece808500a0125054b424a603d824d808000125054b424a607b0470200585ddbbc4a14028048c152d092980f6093202000048c152d092981ec11bf8012ff7efb19d0000024208000125c052b0280242084129b29ba0856a280511549414b424a603d824a80a50b501e012e14ac0a00970a928594c0f608dec00bc3ebdd4a6e8250b56a7805252b00a00a4a56014014c4f8a56514014c44280500950a968494c07b04930100002542a5a125303d82379002c19fe2013a95805005113e2959450051108500a0126152d092980f6092202000049854b424a607b046ee00665d16184a968494c07b048f014a16a03c024429581401221920ca481e8122107fb3234ceb60a5a125301ec123405285a80f0096295814012c41d01c64a537410a6a28056741a968494c07b048b016a5a125303d82371002f0f571bd99),
  (0x828a9190641d48e4e5d96a1d3389033c9816dd8ca,0x3d8d704707000b98d704707000ad8d704707000a98d704707000a58d704707000a18d704707000b1a608e0e0012b1ae08e0e001231ae08e0e0019969f6b3fc21440d0299811c14002008e0a00129f01df8e0004081680680563023818005b20339b64068056b02380800595019cdb206be80a0158c08dfe001951bdd13483400020f6008056b0237e800664334ab2790d83dd1637f000910ba0a00048861173d8dfc0024424a5c2fa0a85014023a3002910b641b0f04446c1ee8b1a857ea012c5d0429450096308b9ec6a15fa804b1428050096242805009540a50b501e012a81000025d80800023a1002c28cb9214cd2d31360f7458dfc00248ba0a000491845cf637f00092200004910000094c0800012e4052b028025302850140239f0020d9dfd5a6b495a8a0f7458d42bf50094ba08528a0129845cf6350afd402528500a012910a014025102942d407804a204000096e0200008e7400cc5ebc9963158fea8e8214028049e05285a80f0093c0ea0a00008e6c00c14a2fb3c11c2311ad14214028049a05285a80f009340800012cc0400011cc8012a73a3540d9365135f128000a70f280000496040000962029581401258103aada7ce1d0ef4e2d94d800015455d4ca2968494c07b04af014a16a03c024902958140124815250b2981ec11ca80178275a7325fb079cd48cac01401544f8a5628a00aa295802802a42428050091c0a968494c07b04ad01000024702a5a125303d82393002c154984286c2b7ca02b1d2b00500564f8a5628a00ac842805009140a968494c07b04ab01000024502a5a125303d82391003314ca75251ebc7a2fab1),
  (0x24970a92134900fada6bb30b6371f934ac529,0x68634d87866950873135b6336f13571a6c14da5a8b6cc0948b7d458cc79adc645821bb82b9a00625821bb82b9a0042cb043770573400a8b043770573400e6a39b563791a062a50ddc15cb002396628320da503a436a2ac290d00004585cf6000458413acc0ceb4e468b240c54a1b2b70890adcf240c54a1beb70890810d206cbcc44089a2c90315286cadc238adcf240c54a1beb708e202befcef1e60b18b6db9ec0008a25b9e4818a9437d6e114740f31dc301aadd87d476d8038aadf23fe51420d38e8274260745f90d004d167f5e8f111ac31d26f7ae7c1c2cc4d1b185742af24bccac628b63351a855e4979958c51),
  (0x118d06a377d1854c90a8d5acebe31b99c8c49,0x1a004369a346c0b6a31109358c0f1c4ba365b601ae51c67aa626825bb82bd600428d04b77057ac00a0d04b77057ac00a200a0109d657c890d0f14c54a1bb82bd200456506852d092983d821a08c54a1bb82bce00461d5bdb21a73cc00091092c8a401002160ae30eaded91a422e7a968494de7b04b18454b424a6c3d8258c22a5a125361ec12704a8a125307b042412ac1455431a4d16a73c91818a9437ef70922b51230315286e5ee1244000041c182891598a94372f70928311adabeaacbca96e79211299096fdee12952c90894c84b72f70948a5a125307b041412c90299096a56e1230603109818f4d688e88454b424a6c3d82420951424a60f6081825552a7d90691a04a8020040419ce163deef934c00004f10a5a125307b04384b240a6425a95b84a85e6a1e503bec222c00004d1d0a5a125307b04284b240a6425a95b84984b581716cacf231db6cc000106182891598a94372f70910c447cd0491647be51),
  (0x523fb307a200f8ec842d06c546a1b16460319,0x1baa9400020b020a441a2983656e11304e15948a49a0000268800004d85cf18001361000082408291068a60d95b844410a07624595a0a491a2983795b84c85682b9e491a29837f5b84c845a0a491a2983795b84e51040047848a944d04b4bdc20702892453616f4e9b05220d14c1b2b708d08360e77ac9a3602e57f76821a5b317affb36a07dceb01488345306cadc238835d8cd2c9ad831492345306cadc228bad7f5bacda5b000046431e7162d28debce818350d5280e106a3400004985cf300024c200cb4f4d1501d1d14d84a92e7860005240a47453613a01281a59c658c2d945269e9),
  (0x585b3e4628343623474862233158618a8,0xdba63000272cc914cb83d9d25000088e026f56e961d69acc36da6c4484096d9b636e5a55d23633a094681249acc0b1bf36865912c2e1d3ca1ce84a09994d000004f101150b8b5a0000134402aecf013b12800046a04db338a49a94ce8026f4f4d004640d76c94a000117813633955906ece8715a1510050083c0e8717434000115810291068a60d95b8454130e2e8),
  (0x524911a173b2688224b84c5d9e5834568,0x1b198b32f18cedc2ca5a8e8d854280a011d816c34071bcae78c0009a40a428312255ca096cbdc23180acd2aca000013a12204008d409d2d954973c300029200001421000009b09102004660529ffee8000013212204008c40a40eed73400013c4e98c0009840b7a75b3e0a9363e8d4c3345c60ddc1420800cd7183770508200208810022b036555a73c60004f8794249a9aa92ba6300027420758a7baa48000053173c3000298ba6300026c20b727c5275b74c60004c8416256264b303acabbd6f674e78c0009a2c038727a12),
  (0x58a6ce4c567853acd9852a2f343b84378,0x292440801174063fdcf6867404810011081648ce46825a5ee101201757601992c4e000110a01373010013929272345306cbdc23e0bb492c41f67473c60004f87942405342ae98c0009d0876812faa4b9e180014974c60004d84534097dd0e98c0009908d05a9f25b3400021e8085222468a60d97b84541554255767db3b10a050087602148a91a298365ee113050a0028056506fec4fd069a291a028610019a91a028610010004006e800e6a2fe9a150a05cce4a920143d31666740a834b93a3a19524a41492345306b93b8524a45c9d1d0ce86d35a3e541d2),
  (0x2f9f4c4d8399b9b0dc73b0703544a3bd24299,0x318db162ed4444bd0147a148e9380002489b6c9b4882a4f7212f1b8b6d81b8690077f8ee1c251b91926306ee0a2340042d3183770511a0022171494c1ec109d0be1248d00003ec8050a050082300a302cc1a32173053e054401402084028d868000046e0400011c404000113a014280a011c40510050081f00ec68000226c0224529152345306cbdc235025222468a60d97b846a04e563260000a4e8000233024a000009b8259265345306cbdc226402e568ad000046207573c300029882c9389a498365ee11ac053f81d5a90524e468a60df2f70a22b520ae79272345306ff7b85119c000225402d9808009982524e468a60d97b845e050f3ce36d4829272345306f97b85256a415cf24e468a60dfef70a4ce000119c0429272345306cbdc22d02f4988a2763260000a30b2800022b02000009f089fb16b5a80000284244100114818810023180925389a09697b8408805d292f2c4e844100113814cc99423c29026c31feee39b32763f3b9a9),
  (0x29cf28bc582a91f2f4323ed1c0c43e25c6e16053a,0x34000091c081300a008240a170494c1ec10481d26a6aae786000508496514af0a009140b95c5b1449c9318349dc207028d120b54994e1173d2bfca00a6329c2295f85005319c000121814a708a57e14014906538452bf0a00a28329c2295f8500528653845285abc3c028a091329ae11697b840a04af6d2f2275cf0c000a22a81a254b04a53845cf4aff28029329c2295f85005240d254b9119d2700004b414a708a57e14014305ca708a57e14014c5b226535c22d2f7087832f093f525e800001444000029420000141050a00500a508d2ac99459db1bfe3c410a74a929c2295f85005286538452bf0a00a10a53845285abc3c028423b4248189525cf0c000a4929c2295f85005186538452bf0a00a6294e114a16af0f00a62695648c4ce80ee021f8ecb636d96ecf9f25e9d373800025c2e538452bf0a00a2209f0916325b52d092983d821c20b0956477ece9cf0c000a63a81424304973c1800159d08ffe7b3d9),
  (0x6b8922b9584d8f01e83382ca41e85b0ec583342ca,0x139460ddc146980088452bc28025308a16a494d87b04a611c00025308a968494d87b04a5310a008120285c525307b040901d065a89b268a0a04c428020380a171494c1ec101c057f1a0000483011a289885004050142e292983d820280be6800012040420a622a72845bcb5c2760acc5226689422de5ee13b05300a008060285c125307b0403016bc56ca6c0000aa2a800009c82e7830002a424a958500401017298ab312939422dcb5c25f0283a66fb29b00002b3a000026e0b9e0c000ae3a8598949ca116e5ae12e813b1bf613a000026a0b9e0c000aa2a80ec5bf44e00ed1b1f66d9b520a625272845bf2d70ae2b520a625253845bf2d70ae252000095c0b555a905312939422df96b8558505312939422de5ae13104899d2508b4bdc2190288b16de134800025502da0a625272845bcb5c27c3e363eaeb3905312939422de5ae13a188d85f42ccd85cf0600056741d8b65c9db30132344ad2b33c5cf0600056742b16cb13a0105312939422de5ae1344899d2508b4bdc20d032d1a256919db04a819829),
  (0x269089c381e1208c6a40c6ae738e769b6b649,0xd000004b100e1a72b326b6d812623d831fa5b66c0fd4db93e24d608eb36612805c3246b36634fe37dcb26b6cccc55b66ce52e96d9999d136cd9ca5d3a0158c080390005b2781a7ba4069880a0158c0803700064de2fd46c110340000f2f0052b0a0082e0285a925307b0417015c14ad6046cb80028900fdb5e3b68a20d00003cb4014ac28020a80a16a494c1ec10540400020a80a968494c1ec105404ad6046ca800322421503b3c689221a4a12b0280254285a925301ec12a1a54c028020980a170494c1ec104c051a44af75ebcd033eb11a00004b12114af0a00930c2285a925361ec12618470000930c22a5a125361ec12614c428020880a171494c1ec1044058f033b516ef6bfa64da2680001244256050048850b524a603d82442000048854b424a603d8244298050040f0142e092983d820780b6a60cd0503163ef8bbc529108a5785004b18450b524a6c3d8258c2380004b18454b424a6c3d8258a621401034050b8a4a60f6081a033662990268c792d12d3ff1d095814012450b524a603d8248aaa5a125301ec1245300a008160285c125307b040b01d054a1c4f863d2a7688),
  (0xec20cca361f8fc8e1a108b0b4783095072479,0x1184a6b611cf2992a6fff38526309c96c239e53254dffe70a4c22c71a8005258e05000a480004384b23ca64a9b5ce10e118e05000a621860957b9b3ad80004284c31c0a00144444d5c0140cb6d9063b40020c2154db3c3c53a0540ab8019996db0116866c140a9d6db005f9b56c1a5b6d80b960389883de743eea0d0183ba868a280a98b4694a00002460810165b8c49a6a000026c200002420802bd12a565b6c00002889a1c686a85d069d800001490d3113928139d6c0188f6262296db0c19d818aeec139),
  (0x2e0d07e3b2393854392314836373832d99a49,0x5258e05000a48a555acf10ce80ba26aeb2a96c03265e92ecf0b9d6c03a3482422c9adb60345e66975994b6d8d9b4b661396cf139d0044ffc1235b03a387d0e2c9adb618bbcd5244b296db6db3396cc282c51273a035503645066f775c906800041c131ca001070437bbae4868b23ca64a9b5ce105056c239e53254dfe70828208282da1cc8d164794c9536b9c2060ad8473ca64a9bfce10304038aa7c2ea4d8c253591e53254dfae70a23184e4b23ca64a9bf5ce14461130000a22ab1ca0010104b611cf2992a6ff384041094385847e4595f2),
  (0xa72f717e90636c432e3446451d575a3a8,0x9a566d814a9800c92b36c0a54c00400004a43481e9ae50325279a3400004a858e14002542098704049a0c702800531d40001ef020bf3e45996380a00159d0f4acdb0294b00112549a2794edb00002588030c9ea1ce4f39d01e959b60528e00236cd72e452db3065a1a56d89e73a1807bb2b246b606d19631b26b6cc02ced41f5f5a58cd83a533d4adfdf9d02202868c70a0012304c50163ee8d063828004d85942a5c34934150cb56b3c432),
  (0x2713cb041150cc86494dbbcfa6f439bcef3b9,0x1a1800079083061dd2126860001f8b0148d0c4b2c7014002b3a0257b539ba9c36dce5ee9e9df1ce81a0aaba81a05df1eae6c83434287a28c8735c86828a46f1f405ca42234000024609280001148108ac389af8b63ade626800004841000013c58e0a0013c4000089c0800004f84b9aef6ee359a6a2d654410011281322adecc9668d059b8c41001118145d0ae7eea7d663e91d000009308000110810ed4dec242f3fa89a000003f6040f9a94d1a75460b8b510400474131a76965d3dd08a70c8d0d14b77052aa00333452ddc14aa800c8d14b77052aa0021668a5bb82955001384aaa9c4fc47d51),
  (0x616512122b6db0e68f733b33414364228,0x35b6ccdb4e9a90c0b174d4145b6cdb1b8f7f8725801388a871d03834130d07144c9751a0000049414ac0a0092824e02f4d095814012304c7028005110000fd0550455884aa41290826392b05a00a4a562801f60a56014014912b00a00a70a4bd7db5b67432562801f2095256014014a171bf3f18994ac0a00950800001490277ebcbc29d02a06d9bd3caa4eb434ae9f3ee75b600d023d195ae5b60091ef0494648468b49b6052ee002005f9f87ecb40966068),
  (0x3d343a4338381c30728a574337432d3f8,0x36c009869601a673a6c10d8e08449aa9b06c78be859524cc116ed6e71c69d36079cead31d2cc24c40c617eb9d013650d7280c947f68d000012a131c28004a84130df88934c7028005316a19eb1480fb8137e7c6c32c7014002b3a04efd77b353b630eb434ada1a7e74001b66b5c5296d803ac9ea1caa179d6047baed246b1b6dd1fc24e364),
  (0x6ed4d847474f4e633e1b464e96bc4e8b8,0xd862604004a4cb17dd99054dd0c75ad26244b07a9bd7384a8430912c1ea6ae707ce031727348705235ad26240b17a9bd738498430902c5ea6ae707ca0309c204fa6939340a815d82b808ec116c03a234609f8f1011d6db007ba1e35d4dd4c5b6c025922b044e587a8c96936c0a7140040282e5aac8d04bc5003d901d83458a58682202008c824e9251a0a58808022e0b715fa68000026c2540003d101000022a08c30d9db25321000005240003cf016381400292000044c105ec0ff733a000009e201c36392194ac5003cb01d0cf58a4079602659a4ecb69),
  (0x1d8f45033211150adeba5bd1a4f5736c8a759,0x69b0039bc536bd2db0029ab12d1b3ceb6002ebb468c074a763e24d6cdb022e386b3acb6d8634b5feed32cd3a18e140024420001fe8092830ab02e668d0c72562d004b14ac5003fb014ac0a0096225605004820526a8ab09345a4cc23a2583d4dff9c248ad26244b07a9bd7384bc15a4c48960f537ae709220244b07a9ab9c1fc80c655ae64ecad26611d02c5ea6ffce1295a4c48162f537ae709682b498902c5ea6f5ce129012058bd4d5ce0fdc060b644a6e334e84ac5003f5017292b02802560b8886c892340000095080de2b053268d52b1400fc40400004984958140127045a7a58baa59ead26244b07a9bd738494100912c1ea6ae707de02e54218d242ee736014628f86a31e23ac18c74962d004913a529fdcc2872),
  (0x4824623136aa4f2e73842e3241293b368,0x2404004a86bfe593966bfe56a7674000081a02000024421cd5f4d1b003d1eec9630199e18e3d3334acdb02a0900192566d815048008000101c04476a6863850009483228a028d14a197476d34000009b098e0a0013612c46930942230000ace98e0280055154092a3c70c91ddad27c9d3a0176b474c14ecd8018ccc23afce740b7acd249a362a063b2b90cb01964b15b7ba9),
  (0x5397f6e4873f7b4aa4d95d59257ad5588,0x341ca990140129049f46a68000004e852b014013a14c80a00938278c13a9580a009b0895850042d016380a001590000f8a01d000024a0895636d47926642000042b014ac5003e18052b02802460e92b00500571714951da06752b1400f82014ac0a009082376b40e2f4ecd80e332dd5d5b99580a009c895850042501064a8ebeb3a04c80a00930be9b3a684ac28021080aa0001ee4020000244230c46abc94ac28020f80800005240003db8058e05000a4800009620bd860c2674256140107404071cf6ba65b60000095c08259e28e7e9d028a4d9468000105c0594000048c108ac3993e9a0000415010000132131c1400264200004841000009f097a3c592d552020025c2caff956659),
  (0x68f14cee437d46716a514e574f62b3528,0xd32b1c280049840ba4572b47c8d149290d182dedeb9c2442524ac238d182dedff9c2442098fb85afbfd622680135ec2599923a831524a43460b7b7ae70922524ac238d182dedff9c248b44c367bc0697c30a21e61dac8dc23a0dc740121132ded5ce0fe14d7477deae791a6a03522bc73aa22268132000134592cb6f9be0c85b98b6000004e431e5850f138a69551d618083ae39605af18626b6037975e599669f945b60d8db746941b305ebdc744ac5003e88068816e069b82958152f1400f9e014ec1a00004350125614010d40400020a402978a007cd00ec3425605004ac1b14f0558),
  (0x5694484321e8b06c315099054573ab2715809,0xd000013616381400298ea3d6936c0a9cc0044254fc96380a00159d1bd7db52676d8018a59629f2e9d1b1df9ee80cb66c2adb664da5d3a6c786d0049a1864c3552cd96c5230d54b3664983dbb82a630018a60f6ee0a98c0041a0322091033d6ddc153080082bf772241a04f10f490683c2003c6065583194a90d1298a0001e1020c32b54a39bcc44680000962000048410000ff058e14002420819bbaa488f6f3134292521a305bdbd7384b84a4958471a305bdbff384b84a494868c16f6f5ce1244242265bdab9c1fa0963695f870256daa2a494868c16f6f5ce12a12925611c68c16f6ffce12a1292521a305bdbd7384a4242265bdab9c1f60c731aea647e678071),
  (0x3035648e4da85223313a235e2f3a304f8,0x1a00b253cc591ac0b9eda6caa4d3661800012448615deb44372d98600004a68a901546800887fba3ff3384754b1800082c08a29971a000024c3180008240b1c2800498400002460ad529a06381400288950c554d17513f309d6c00c3665496db00d60a1febb3a04ab2ca34cc7ad26d8153e8008e2cf4d00c0ece8725b3605b7d3a43ace9a8ac13239469800012305a944e00b4),
  (0x6e3437363a5b6c757acc612931415da28,0x3361eb49b6055660022dbb4e1069d054b8eca1832c57c0c8e095073a0c5cde0b90a96002a6ac4782273b4a0f5a4db02aa9001094a358000121404000024c21cf33bd35aa0000483010000091087090782580001f480800004a41e5708d0e122ce9b0c000049c1510ac4266e3416f6ffee1292200148bee03bd96c33000024a0b2d02fb80ef674ca0e08ad1ac074c2f6e24d3363385c77bb359630000012a1d70bfdf5f89a68a90154a800cd5202a9500192a40552a00202315),
  (0x6f68495c5b115451947e2951854a5f748,0x680260100268be29c05f83c23062c09804009cd214e02fc1e11831d360179ac23a6724626b6c01f5d803aa34000b4716db00a51d803aa34000b471d0786863850009782f15d0a0c68a509008012d8166a1534000009b098e0a00136112010025903a303eb1c05000acc600021080e952adb51dc9d592a394cce380a00159d2c951ca06700000f0201000004a204e1666474cc433a024020049e076d8da684600020b80b6a6588e4e128c00041501d600000a22b1fb95859),
  (0xf084b853120acf238189944a2928126a4379,0x56c1ad2740db63e9ba85298e1400242086db1f5480000a221a06d57ce32744191fa67402c0394c96d800002888000048874294aaa0af676c01bf9e154ca75b004bd54b259b60000f4e010ca8303cee359d0018d2d468250b670d34000004f1016429514cbcf8046a0d514e1315345480ab5c0066a90156b800c95202ad70018aa4055ae00305480ab5c005ea90156b80084b399a69d5e08e9b06a0bb6c324),
  (0x319e49ea53597cd25a199889361228a0c0769,0x69b00000948238b00e3118bb2db000009382000005141a038c462ece824010049417b6c1024d0000082f00aa122683d6d5ce0fa6012502db04097d100800000a6350ae2efd033d9d000007cf0085485d1627465f34020000029310b4274589d19d02a0001f2c020ba2aeacc93e6d5a041b5ce9b600002588ab83ae23321a586db61b4b5dd97ae39a2d26d8157e800cd6936c0abf40064b49b6055fa00315a4db02afd00182d26d8157e8008000235020c3b778968c70a0012d07450e3412866a2534000009e2c7050009e23512b1c05000ac80007bb00e9e2a0d4bad),
  (0x23d4956eadadcef39b649c5494ec87c48,0x13556bac9b735884bd804081c001d2562801f2b735884fb0079048002b6940d5b9ae0828300056c6b820a0c001ea055b2a069340a9e05784007f300a7644741a00004258051828000426805e1001fc403b3f747990d0000849008785244d07adab9c1fbc02fc12e6073e468c7050009c832800084700c8a90040126812be4d929e8a18189a31c140026e0ca000211402000026e0d2a4010049604f77f21548e03f7b8a8c2340003f480454d0561447a2c000d0f61fc8d0840d14641101e8344c2c1d8e380a001590000fca01d0c641101e8344c078d8e8c22f38af0b9f7d524e8ed8e0a0013a16c03cb998060e56d5b36f0e78e8000083b00b1c0a0014c5a922683d6d5ce0fbe0103003994230ce4c2916380a00159d008294ddf36254e114f0ab1d8000226808000095820000052416045bf2154d05144aa7d1),
  (0x563594414630309ec4254b9e22471e258,0x234a0000a48ccd20c8ecd9d54331a1f95896634a9662b08e8ca707b7ff9c29228ec8e36ce9866d90e133912cb6cc6cd0e68b23e069d66001633b12cc02f2832259d54031c0a00146118474e5183dbf9c1ea0c6262a928ce8000292031c0a00142118474e5183dbf9c1e60d1131740090b2352b0050056747588e42732d49314939460f6beb9c2b380986890f397e19d0d41a52b400000288814e7cbeba6e9393a003299fa),
  (0xb83d0a4381c4951f8bb37e04a845b540d4214dda,0xd0c0df01584b6c6611a1e41d5b3ad803533f4d6d807d7f62d92cd80000f31005b2a0541954fd6ecc5707b77056d20021707b57056d200268f5b434101000fc8180400796802fd5befc90d8c1ed9c15b280083c4003ee05e1001e5600d9be335fa91b183db382b630010404003ea04859460f6ae707d40da72c63d93e11356a498a49ca307b7eb9c288ad49314939460f6fd73853415a926292329c1edfae70a2200007c40aba2a5601401444e1424e5183dab9c1f102e6ed1047e1aaa98ad493158474e5183dbffce1495a9262b08e9ca307b7ff9c2960ad49315847465383dbffce14918ea000f7816381400292c70280052c16392b05a00a4b1c0a001428118474e5183dbf9c1ef02c4961fde15d59dea3a0d5228726d70865b2b428a33500005656a498ac23a728c1edffe70a383a000002888308e9ca307b7f383d6052d6a73efbbcc0d45c6d493158474e5183dbffce1450400000a480d8b9ac5e75f3adf647633a0000a62d43943a40b7eaa6f0295c519a80002b2d8d28000288831d4582d0052844e6e39d102e68385191),
  (0xc678ac722c404a412638377d268ba63d8,0x1ad88c9f06392bfb40132131c14002642c7050009c8224174d6db464f825678a00acb5511ab0f204e6c3000013505b3888315ede170862b00088792e1ecedb00007a98026db8150a1e4a7cb3a04a04a25a9a000004f1070b1f5a0000026880e9d2fe4ed866da0c13743e67580353434d6d80357f62e12db0696553f5c33b6db00007a18026d381506fe80c89a9d0a5034a536327c12b78a00a63a800001361029c157d464f8256f14014440000288800001321683ac3b993b61988d0f1aef99),
  (0x1591910843289c842fa87db74d017b79ba729,0x375602366fd66c3db60559b626f93980003c0804679962901e0402a47d850b3a300007fe026cf32c5203ff01511c4525b2562801fe809b641000a94d9d6c06afc75b036881526cce304ec031d8f42d9d8c9f04afc5004c8494e50000fcc06327c12bf140139064548516a71189418af6ffb8409e400154829f4d8c9f06392bfb4013c58e0a0013c463a8003f101000013a18c9f06392bfb40137058e0a00137058e0a001338116a611c9418af6ffb8409dc00152e006cb0ca327c12bf140134400004d1000004d840003ef018c9f04afc5004d41d00001350400004ca045a9c4625062bdbfee1027500052a822b8c29d80c70500098c08b5308e4a0c57b7fdc204e6000d11b958620a9d0c090693649ac63a8003e9017193e0c7257f68027c263828004fc10a9b9638c329631d4001f380b8c9f06392bfb4013a1663828004f411446e58e30ca75b1193e095f8a009b0996c512054),
  (0x283036353dbe259a2d7e4f3e30559d698,0xd35012747ad80d04f44989db3003c9c95a675b00c07ab8b25b6c0680eee01299d6c063814002988b5308e4a0c57b7fdc2053e000c54a68eb44aad7693b300b5308e4a0c57b7fdc20536000d1057c804e81940ca67ea536000056755000001421029d2ee1c9d0000029880e078e8233b30f45f817c92ace0f4552af5d4eca7800014c7511401a52a5360000567654c0000a23420000a70808ea259bb6da562801e1c026da05b7e709),
  (0x7a692a2d2d74294e332a6f6d308331368,0x1b29e000050849418e05000a50844b56d80001f6e00b4a8d80b1544b776c15544d09d9806aa2504eb6c6c5b386b6db60000faf004d8980a833f3f32743506534b5a00000288812e977144d240702f92619d351ca1a6ab5420000a2228004014a113a897ed080002926a001005184d68c56275b00a815fa6b600001f3e0080000149030152673a904eb60050ea4e4b6c6c2f8de2f59),
  (0xf48cd6037789b64e80349745c303ea78ba609,0x94d8ec5000a4b1c0a001496381400284231d4001f8c0200001461638140028d02c70280050b016381400288808b5308e4a0c57b7fdc205d2000a567da6eea128046a83ad0c750007df0080000531363814002868084a536fe49a2201209b987b38ac63a8003ed80758e05000a140b1c0a00140c04c7028005090112555cbad94f0000288abca0614e28e0a134a6c7628005258e05000a4b1c0a0014a10c70280050204c702800514163814002828084ca5dd40c70280050c1638140028180894aad9b00003f24016b2d0150a8c3ee318e05000a7c086157b3727586db58643ac36dadb46449d6c638140028a08c7028005320449456c31c0a00148810000fbf005aa9180a92ab88093b18e05000a3c0850d4aee59d8638140028d02030d4aeb59),
  (0x26400946f29100e4508293101013fa6545169,0x4ac0140159d12c585a4ca940000acc69393e1f8000ace802d4c23928315edff7081838003148d00b1cced99eb391d9320c2053f0c00044c1000044c11a762c22271c05000acb431a00a059fef0046c965ec169c7014002b20001fda00e8362c16265600a00ace946805786654a0000566349c9f0fc0005675f0c0004484000112100007f500844d92cc44453b6c6d892bb053567873a2a4ac1401145c815e2001fc402d0ea128c1eddc140740023e180008c9f04af1401197c3000116e01808007ef00b43a8d66050788007ed00bc2003f8401ce8a1a00008b1008404003f580601001fbe00a73a28d00004578046a0a808007e900c02003f740167453653c0000a22ab294a0001f9402f0a682a60a2d4e23128315edff70817580029488c7a),
  (0x2d95cd25f303eeca9590bf649444b1846a3d9,0x340d425c98d31e60c8cafb16804ef90d69fa34482efd1d8331a20f8adeb8256e9dc8578eb601bf8ebdfdee5f4f291a2d8006413daafff8a6bd361f1d63a8003c6401190146c05078055b9ac427d803cc840012b58100ff00029b81ac7500078b8020001e2e00800078c8020001e0d002958a0078c802d4398b525fc021b8c00256b0201fa0006e0d38516157c0af1000f17005e1001e0b0029d868000225023e180008a409f04af140114817c300011ba018080078a80300800f0480123e34000111810000113812560a0089c08000236c02f1000f13005e1001e07002d9a000088408f86000225027c12bc50044a05f0c00046c80602001e2200c02003c0a005ae9539468f87e0002b319a80002b33a464f87e0002b3a31c05000ab08000780c00b288ae2b380a92a66bb2a500002b3a31c05000a9092865014ac58e64e8a84c10011f0463c682e4667603e094cf81538064a2c9a1da469),
  (0x653e3c94a2c0fd407fce39414ab23e4c8,0x68082566d8141cc0025764f89359866415454dcb2cc3362672e72c6990299e94357b83ca0452d092983d82120e2a0d228c57a12d5ee0f181062a50ddc141ac0021aa834228228c57a12d5ee0f0812928794c3d81e1023257535243400008f098e28004784228c57a12d5ee0ff04a4a1e530f607f824962d14ca91a350644b168a6549a000004d131c1400268899cc0cf9a9cac9031528692b709cad84740c54a1a5edc2720869cf1cf187c11d011caf492d1f26800a6a80906a488b0030336a0c2a469231d0228c57a12d5ee0f104a4a1e530f6078824ad4e826434030f2b9a1f83c8d3019326be76f0df8c4),
  (0x3cce5384d3a9f0daa483145dee24d92110a89,0xd06381400298abaa0080104815cba5422c72968494c6bec14461152d09298c3d829308a968494c61ec144551424a60f6081c094b4cd7685821bb8284780040b2c10ddc1423c00321dd6b41aa00801018190ee754442968494c1ec100816b8d8b1949a2566d814224002000005240c0f0249d00a8a125307b043413640f144950d14b77050850008a8a125307b042c148fc0a2cce814b424a60f6083820001070490894c84b4bdc20e0923031528697b841c147751a1a92a00801070571dd4d0422a5a125330f609a308a968494cc3d8278aa28494c1ec10504ab119b56a246062a50d65ee134400008182b51230315286b2f709cc42cff1a4ccb043770507b00082cb043770507b000c8b074d0d500400870c88f74d000004d1052d092983d821422183fbd129c82968494c1ec1061512b36c0a0ea0012ffe36219),
  (0x1e97cfa3c388cc54321f2089906393aa6b769,0x3550304f05c23253a6380a0015901437aa8872e6194f825a9dc1f380e864a1bd544327380468c4cb815823a042d492981ec11e10784bde6d52789d043caab73a06892cf2468194121752c9a180c17f81bfde9690ca7c12d4ee0f64058649366661b47399803cbf45aae2c742313412ddc14274002146825bb8284e800506825bb8284e800510050084fb2be4486bc28885315286ee0a13600115941aa5a125307b041a0452d092983d820f02315286ee0a13200118756f6c868a2852d092983d820b0200010581242253212d2f7082c0923031528697b841604c8f3ab403d2340000246098e140024608a5a125307b041204000209024844a6425a5ee10481246062a50d2f708240a6c309a9f3e4),
  (0xd8943d50c42e7c783a4887425f3175618,0xd168292468a60de56e13c4b41584748d14c1bdedc278847aca4724d000022e0800004d163828004d1058e44d332cc226874a476d7ceb280002260815650d12685485a925303d822f020a48a146825b2f708bc09ab66a55933cce846c6d3ac000004d14410011a1225f861b7fa58000009c9c410011614c029501ce73a06cccd763c0b26b199b69fccfdc0f29603694943ca61ec0fdc04426613c1a4d39c183b93445a8bc04748653e096a7707e6020c1a868c50335297a340000484131c280048410d8df4649a18e05000a30b28586c6eb32),
  (0x129644a2f2fa18ac3b128cc786e6f96ef2a29,0x6800a0d1eb128000455013634ac3df93a528099d4d6a00fb0b8f54446b7102004784b77256b268b8c1bb8287480041102004685c00c149d0000013443190a1c81e4a72199a8a1c81e4e8009bd4d34003a40d77096c1987d9559070ce8185041510050080603edba7921a00008fc0922653e096af70793008291068a60d95b844204adba792375000047c1528312dba792685a0a491a2983795b84d84b41584748d14c1bdedc26c25a0a491a2983795b84d1292468a60d95b8474133d510f94ca7200008d820000132163828004c84265226eced9),
  (0x6763813eb4bb446b33451c4a4f5949628,0xd80000135059872b5e2f8480f3a2500008ea02dd29960f8b09344a00011cc0756c00004d85719fd8b65445a0576aed4b74e48996f825abdc1f0c02c8785007c3009cf198620e17ce80648996f825abdc1f0402c8785007c1009cf9af996252c633165af95770639d01990f0a00f7a013a31edd6ac9a05d49b22b34b0323d965fc2ccd423a045059a65000004f8407ab755085a000013a1015199dd55b8810023a0a8eb0f404c408011b05c3c83436762500008b2026c690f208719),
  (0x5da281832d282f5034755834b6b738378,0xd2aca1102004570132c108d52400002842638140028422204008aa025b3e1793ad4c7028005311102004530157a8e992d05092899698365ee1144059e3e8d4c339ae02fe3769d077a8e912d9be54f21733a31c140026a0a8a2c9a9aa8940cd14f7549000005316381400298835c9f149d2ac702800511068958992cc0fd2aef5bd9d0d4648996f825abdc1f4c02c8785007d3009921c8764a88b4c9132df04b57b83e880590f0a00fa20148a65aaccecccb5c8d35ed4e81987889010b2),
  (0x7090c9c56295549a5c5494d4a4f4016879099,0x5148d01454c00335234051530008412468a60d93b844840845a457f4b40054b8b4901d822680074718cff44296cc5b0661f72eea7ca4101ca8e80880280418807c7b1a125133d306af7078080209133d306a7707808024544cf4c1abdc1e0200911133d306af707808024c7fb048d1582a1405008d602f8692265be096af707fd0081c6f8a63828004c5011414312255ca096cbdc229c02b353400013d04a9ca67b654d00004ec1000005258e05000a48000014a151ed975340001390432bc332d6b5000013705b8810022f80996e4b744d7444080117405655556b33866625fd0c0a9d345c60ddc144d400335c60ddc144d40024940cf4c5abdc1fb402110200459016955),
  (0x1312044cc40b745842238c4522b59e510acd9,0x1a0a867b655258e05000a48a3db2e80f0ccb5b68000214c02a8a4448d14c1b2f7089c08000052c150b92dd1380a4548d14c1b2f7089409132aaaac19d8428140213c0229152345306cbdc22302850028051c1419555512ce83280f69aa6800000990850b275a000013c4054e9812741fa09acc433a8bb017c29d14a04a6969a6ca8000210402148891a298365ee115049541fd8bc4a905244d24c1ae4ee149520a491a29835c9dc29200008f0800009908428014029200000a48a491a298364ee11e14d3c3c11d674c0522a468a60d97b84441226d476cc6549ca304a16ff8f00a224009b000020ec02000001490b51db319),
  (0x2250c4e0f48e0ce6e09b3d55b20cd51ccb127042a,0xd24143415b817b81510050087900a3a0286800022380800008960200008b500800023d40285014022d40288028043b805d0146800023cc02491a2f825abdc1e8e00962948a91a298365ee112404a4448d14c1b2f7089202280a6c64c0001445500004470112800004e412c9329a298365ee11e201613f2ed5a90524e468a60df2f70a63380004778056a4158474e468a60df7f70a62b428a49c8d14c1be5ee1495a90524e468a60df2f70a4cc04004dc129272345306cbdc22280be292ec44e800022180956381400288859271349306cbdc22b4024ebfff256a4149391a29837cbdc293380004758056a4158474e468a60df7f70a4ea85001402b8cc04004cc129272345306cbdc22080bddfee706b3b1930000531d400011f81000004c4109d54664a700008e700ea1400500accc04004f84a49c8d14c1b2f708f40b1dfedc20b3685149391a29837cbdc29338000452805685158474e468a60df7f70a48a49c8d14c1b2f708ec0c3fe21fe6742300008e40ea4410011c815a3591359684810011b819010022840248ce46825a5ee10c60165b65d0858a6928794c3d81e660093000a4f627ce809010022740248ce46825a5ee10be0145b3d5a8cb4a4040089b00d1704c8c1ec10ba01b8b35e608de7431c140027c3ca2c),
  (0x59090522a51a944824130784c3370b2335019,0x341542d492983d821e0828c494d698c1b97b84ac14e6a745091409d6c019a00d6c03a605c13a18e05000a63a8298929ad318372f7091834d7a6b6900004841050c494d698c1b97b8484167ad8f913e2bd515b3a3500dc95a027a7dfeeaf35e93a0019990d619b2e557eb09926306ee0a336001d1698c1bb828cd800442e292983d8218f8ebc8246bd3183770519900081310a0082285c525307b041188bf8b2449c9f08b56b83d3c017a6306ee0a32e00108a93e116ad707a780244c90f845abdc1e9e00a6014010942e092983d8212f17f1649a5a98d725ffc01046b00056a735897ff00411ac00142814021ec03ec0b75b3a0),
  (0x12b56d4164d8ba5f270f274a2ac578d19aca9,0x4457c6786741956a735897ff004129c001014971188798b06ffb84129c0014db29c2295bc2802a8aa2538452bf0a00a1408000050c100000a140a1400a0143045312535a6306e5ee12b812e52fa4f1bb28a5785004a204024e498c1a4ee10b81b3fd771b625378ac9d94e114afc280298ea2538452bf0a00a682cba2a1400a0146114c494d698c1b97b849e0559d5440000a232a42295f8500511a400012681d0a0020050868624a6b4c60dcbdc24d026f48577d79ac89d4a295e14012381009392630693b841a06b733d6000020b026db36c5a327418e05000a3099414c494d698c1b97b848a058d7aeb6900004860415a18929ad318372f7090c0b22b63e64ec1a88af5458ce380a00159a400012f07428624a6b4c60dcbdc25a0c4553f5467610b524a60f608040b6518929ad318372f709682abd2f5d4a9),
  (0xa51e7480ff480990bcaa2d02f0a4ae7ba762c0b1a,0x5a905312939422df96b85515a905312939422df96b854856a414c4a4a708b7e5ae1521000024d8098e02800565cd7f0004023c001d54944514c4a4e508b72d7093602c23d6a4a0c5837fdc2011e000a1a99beda905312939422df96b85656a414c4a4e508b7e5ae15c56a414c4a4a708b7e5ae15c40000932026ebca85001402b88a625272845b96b849901358b72c992e026380a00159735fc001008b00075542800a015445312939422dcb5c24b80b58b72899882c72968494c05f60ae2958500419010598949ca116e5ae124c04e344e1db30b524a6007b054858e028005650b524a60f6082e03a14625272845b96b8493012b16e49324405a2a14c4a4e508b72d7092202b1a26cb194bb2b3f9caf32b0a008220216625272845b96b848b01564f9b4414c8b0131c05000ace8298949ca116e5ae122c056c5b904e8071a270e59764f9e7af4e8000120c0409805004090142e092983d820480bc9a9b29c2295f850051154638140028c2e6bf800200ee000b2ca708a57e14014881f162145312535a6306e5ee120c05847ad49418b06ffb8401dc001434482d4a708a57e14014900000a48c7028005085cd7f000401d400100000a10ca708a57e1401478100000a682000014781428014029a08a624a6b4c60dcbdc24080b08f5a9283160dff70803a8003468905ba18e05000a63a814c494d698c1b97b84be04d0949c25b4800025d02050c494d698c1b97b84ba059114b76dd9),
  (0x724d749ff887432fb49f796e8d0fb281a5589,0x35b000cfab00040a66042b380020085670004a7c07b1480014bc014e0354942ca61ec0fc90050a0a00fc90054b424a61ec0fc90072405299810c7d000200863e8001181ae6bf80020156000ad4c6b92ffe0082728002b539ac4bff80209ca000a5614010ec050b524a60f6087603d8295ac08162800145c1ae6bf80020152000ad4c6b92ffe0082718002b539ac4bff80209c6000a5614010e4050b524a60f608720200010e4054b424a60f608720256b020586000560543496944ac0a00918285a925301ec12304c54c028021b80a170494c1ec10dc050f02a34000096308e000126142295e140121061142d4929b0f60908308e000121061152d0929b0f6090829885004350142e292983d821a80b231f9349340000922000048844ac0a00970a16a494c07b04b840000970a968494c07b04b85300a008660285c125307b0433017c36720194a611c000258908a5785004a861142d4929b0f60950c2380004a861152d0929b0f60950a6214010c4050b8a4a60f6086203378c8bcccceaa256050049850b524a603d824c2caa5a125301ec12614c028021780a170494c1ec10bc05ed55d139460ddc1480400308e0001292114af0a00910c2285a925361ec12218470000910c22a5a125361ec12214c428021680a171494c1ec10b405e0cb51364d2114af0a0096308a16a494d87b04b1847000096308a968494d87b04b14c428021580a171494c1ec10ac06111eb68d93e306ee0a3fa00101300a008520285c125307b04290178f5b4949c9f18357b83ecc0193e306ee0a3f60012114af0a0094c2285a925361ec129847000094c22a5a125361ec1294c428021380a171494c1ec109c05e102264b5f0584141310a0084a0285c525307b0425015c634000093a02000049f012c51310a008460285c525307b0423018cd000024d808414c454e508b796b84e41598a44cd12845bcbdc2720a601401084050b824a60f6084202f78a),
  (0x231e1d36656db9b1e4d5f98,0x362e6000068ac0001a1f0000d4b3c0015e00034a6c07b1b8001b1b800518001aae60028b54002b22c002996000d299810ae200094cc081698001299810c890002570a800680215bc0014360050040b44000802190e00056fda0034a66042b6800200290c8004a66040b3c00094cc08642800154038900340a66042b5800200856b0004a7c07b16800142a005128468d6401ac80067d68002000c4260012998102cb00020081658001994014bb5deee900)]

private def bases : Array ℕ := #[
  0x80000000000100020018028040080c0812628e,
  0x80002000080080020008028040080c0812628e,
  0x80008000001001020008028040080c0812428e,
  0x80000800080080040004030040080c0812428e,
  0x800010050004020040080c0812428e,
  0x200004000080080008005000403004018080812628e,
  0x80000800400010008005000402004018080812628e,
  0x108005000402004018080c12428e,
  0x10000002000108005000402004018080812428e,
  0x400020002004000402104018080812628e,
  0x4000400020002004000402204018080812628e,
  0x20002004000402004018080812628e,
  0x400010000200820002004000402004018080812428e,
  0x200010000000820002004000402004018080812428e,
  0x40000000400040004004001001106010080c12628e,
  0x2000c002001001006010080c12628e,
  0x800000002000c002001001006010080c12628e,
  0x100010008002001001006010080c12628e,
  0x880010008004000403004410080c12628e,
  0x80010008004000401004410080c12628e,
  0x10008005000401004010080c12628e,
  0x40010008005000401004010080c12628e,
  0x80000000000000008004000401004010080c12628e,
  0x80008008004000401004010080c12628e,
  0x200010000080008008004000021006010080c12428e,
  0x100008000080008008004000021006010080c12428e,
  0x80008000800002008006000021004010080c12428e,
  0x40008000800002008004000021004010080c12428e,
  0x2000010008000800040002000080221006010080812428e,
  0x10000800400080000800081221004010080812428e,
  0x400001800400080000800080221004010080812428e,
  0x10000000000000000080000800080221004010080812428e,
  0x400400080010006002201004010080812628e,
  0x400000010004002201004010080812428e,
  0x40010004002203004010080812428e,
  0x100002000810010010004002201004010080812428e,
  0x8000040010000010010010004002201004010080812428e,
  0x18006000201004010080812428e,
  0x400000000200080008006000201004010080812428e,
  0x400040018004000201004010080812428e,
  0x80008000800001010004401002004014040890628e,
  0x10000100040010000401002404014040890628e,
  0x1000100040010000401002404014040890628e,
  0x2000000080000804002003005010040890628e,
  0x40001000400080000804002003005010040890628e,
  0x2000100020010001002001805010040890628e,
  0x400010010801002001005010040890628e,
  0x410010010001002001005010040890628e,
  0x2000002001005010040890628e,
  0x40008010006002201004010040890628e,
  0x400080004004002201006010040890628e,
  0x400400088004004002201004010040890628e,
  0x8000400400080004004002201004010040890628e,
  0x100000100800010008004000203004410040890628e,
  0x10000040010008004000201004410040890628e,
  0x8005000201004010040890628e,
  0x200008000080008008004000203004010040890628e,
  0x8008004000002000010040890628e,
  0x8000020088008004000012801014040c10628e,
  0x8000800008008004000013801010040c10628e,
  0x800008009004000012801010040c10628e,
  0x8000020008008004000012801010040c10628e,
  0x10000100000200040082008004000012001014040c10628e,
  0x400004000040002018004800012001010040c10628e,
  0x20000400002200040002008004800012001010040c10628e,
  0x10000400002000040002008004800012001010040c10628e,
  0x40002008004000012001010040c10628e,
  0x2000010001000080010038020000220080c0810628e,
  0x10001000080030028020000220080c0810628e,
  0x4000010000400080010068020000220080c0810628e,
  0x10000400080090028020000220080c0810628e,
  0x200010000400080010028020000220080c0810628e,
  0x20000000004000c0014020020000220080c0810628e,
  0x20001000004000c0110020020000220080c0810628e,
  0x4000200080090060020000220080c0810628e,
  0x200004000200080090020020000220080c0810628e,
  0x2000406002800022008040810628e,
  0x2000200010000200002001406002800022008040810628e,
  0x1000200002010402002800022008040810628e,
  0x2000200002001402003800022008040810628e,
  0x20002000200002001402002800022008040810628e,
  0x20002000200002000402002800022008040810628e,
  0x20002000200002000402002800022008040810628e,
  0x2000100002001406002000022008040810628e,
  0x8000040006000402002000022008040810628e,
  0x2000402002000022008040810628e,
  0x400080000020200202106010840810428e,
  0x200008000080010000100200202006010840810428e,
  0x200000000100040010000012402005010840810428e,
  0x10001000100040010000010402005010840810428e,
  0x400010001000100040010000010402005010840810428e,
  0x2000080004000400100002010020040108c0810428e,
  0x80004000400100002010020040108c0810428e,
  0x200008000200040000800201002004010840c10428e,
  0x20000800800040400400201002004010844810428e,
  0x8000800000400400201002004010844810428e,
  0x2002000400201002024010840810428e,
  0x400000004002002000400201002004010840810428e,
  0x80020008800400203004080840c10428e,
  0x800000020008800400201004000840c10428e,
  0x4800100002008000400203004080840c10428e,
  0x2008000400201004000840c10428e,
  0x10002008004000081004000840890428e,
  0x100080001008004000081025000840810428e,
  0x1008004000081005000840810428e,
  0x4008800100080042000810040808c0810428e,
  0x8002008004200081004080840810428e,
  0x8000100010080040000810040808c0810428e,
  0x10001008004000081004000840810428e,
  0x80000000000000040022010040100c080c5a0e,
  0x100000800400020040022010040100c080c5a0e,
  0x40022010040100c080c4a0e,
  0x80040002010040100c080c5a0e,
  0x80040002010040100c080c5a0e,
  0x100040008000040400200200601108080c5a0e,
  0x80001000800400080200301108080c5a0e,
  0x800080000000000420080200201108080c5a0e,
  0x2000800080000100200400080200201108080c5a0e,
  0x8000400300140100201808080c5a0e,
  0x40002000400300100100201808080c5a0e,
  0x40001000200200110100201808080c5a0e,
  0x1000200200100100201808080c5a0e,
  0x1000800220100100601008080c5a0e,
  0x400008001000800420100100601008080c5a0e,
  0x4001000020100100601008080c5a0e,
  0x20000800100420100100201008080c5a0e,
  0x40000200030000800100020100100201008080c5a0e,
  0x1000000000000000000000000201008080c4a0e,
  0x800040004000a00600200010201008088c4a0e,
  0x8000800040004000800600200010201008088c4a0e,
  0x8000800080001000800500200010201008088c4a0e,
  0x800080001000800400200010201008088c4a0e,
  0x100040020000a201008080c4a0e,
  0x2000004000200400100040020000a201808080c4a0e,
  0x20080000100200200200002201208080c4a0e,
  0x10000000080000100200200200002201208080c4a0e,
  0x200008000c0008000010200200002201008080c4a0e,
  0x20028004060100c08184a2e,
  0x400020020028004040100c08184a2e,
  0x20028004040100c08184a2e,
  0x40008020004040100c08184a2e,
  0x40008020004040100c08184a2e,
  0x10001000400100002020020060110808184a2e,
  0x8000100080040008020030110808184a2e,
  0x80008000100080040008020030110808184a2e,
  0x80008000010020040008020020110808184a2e,
  0x20020110808184a2e,
  0x4000200040030010010020180808184a2e,
  0x4000100020020011010020180808184a2e,
  0x40000000100020020010010020180808184a2e,
  0x100000020010010020180808184a2e,
  0x40000800100080042010010060100808184a2e,
  0x2000080010042010010020100808184a2e,
  0x100002000080010042010010020100808184a2e,
  0x80000000400180002010010060100808184a2e,
  0x400180002010010020100808184a2e,
  0x800040004000a0060020000420100808984a0e,
  0x80004000400080060020000420100808984a0e,
  0x800080008000100080050020000420100808984a0e,
  0x80008000100080040020000420100808984a0e,
  0x100040020000a20100808184a0e,
  0x2000000000200400100040020000a20180808184a0e,
  0x2008000010020020020000220108808184a0e,
  0x1000000008000010020020020000220108808184a0e,
  0x200008000c000800000420020000220100808184a0e,
  0x20000040010001000080200180100041000880a4a0e,
  0x200010000100100500100100041000880a4a0e,
  0x400000100000000880a4a0e,
  0x4000010004000800100044002030060020408084a2e,
  0x400100004002030060020408084a2e,
  0x800000000000400080020010014060020408084a2e,
  0x20001000400080020010014060020408084a2e,
  0x800080200040020014010060020408084a2e,
  0x800080200040060010010060020408084a2e,
  0x100000100200040020012010060020408084a2e,
  0x801000200040020010010060020408084a2e,
  0x801000200040020010010060020408084a2e,
  0x400080020010030040020408084a2e,
  0x801000100020020014010040020408084a2e,
  0x80100020060010010040020408084a2e,
  0x800800100000120020044108c08084a0e,
  0x100000100800100000120020044108408084a0e,
  0x2000100000100800100000120020044108408084a0e,
  0x2000100000004800020820020001060108408084a0e,
  0x10010004000800020020020101060108408084a0e,
  0x4000000004000800020020020001060108408084a0e,
  0x800020020020001050108408084a0e,
  0x4000880020020020001040108408084a0e,
  0x2000080004000080020020020001040108408084a0e,
  0x40000800080004000080020020020001040108408084a0e,
  0x400080020010014060008c08085a0e,
  0x10080020010010060008c08085a0e,
  0x1000080020004000200401006000840a085a0e,
  0x80002004014060008408085a0e,
  0x8000400400080002004014060008408085a0e,
  0x80008000100004002004030060008408085a0e,
  0x1000100004002004010060008408085a0e,
  0x10000800100004002004010060008408085a0e,
  0x4002004010060008408085a0e,
  0x1000080200080020010030040008408085a0e,
  0x800000100020060010010040008408085a0e,
  0x10000001000100020020010010040008408085a0e,
  0x800000001000200004020004018044008408084a0e,
  0x8000800000220020010054008c08084a0e,
  0x20000808000800000220020010054008408084a0e,
  0x4000001004000800020020020010044008408884a0e,
  0x4000800020020020010044008408084a0e,
  0x2000100000004800100844004810040008408084a0e,
  0x4000800100044004810040008408084a0e,
  0x80000000000100042004810040008408084a0e,
  0x804000800100042004810040008408084a0e,
  0x2000080004000400180040004810040008408084a0e,
  0x1000080004000400104040004810040008408084a0e,
  0x100180040000818040808408084a0e,
  0x100004000000000800100080040000810040808408084a0e,
  0x80008000080080040000810060008c08084a0e,
  0x1000000000080020080040000810060008408084a0e,
  0x8000080020080042000810060008408084a0e,
  0x100004000000000080020080040000814060008408084a0e,
  0x800080020080040000810060008408084a0e,
  0x80001000080000800080080040000830040008408084a0e,
  0x400100080050000810040008408084a0e,
  0x100004000800080080040000810040008408084a0e,
  0x80010204800802002400880848520e,
  0x100080010200800802002400880848520e,
  0x400080000200800802002400880848520e,
  0x80002800800802202000880848520e,
  0x10000080080002800800802202000880848520e,
  0x4000080000812000800802802000880848520e,
  0x200000000080000802000800802802000880848520e,
  0x4000200010000010080802000800802002000880848520e,
  0x2002000880848520e,
  0x400008000a00004000800061002000818080058520e,
  0x2000200004000800021002000818080058520e,
  0x4000100a00004000800021002000808080058520e,
  0x4000100200004000800021002000808080058520e,
  0x8200050004000100882000a08080048520e,
  0x20001000200050004000100082000a08080048520e,
  0x102000080040004000100082000a18080048520e,
  0x2000000000000000100082000a08080048520e,
  0x800020001000800100088220080808004c520e,
  0x800000000000800300088280080808004c520e,
  0x20000800020001000800300088200080808004c520e,
  0x20001000800100088200080808004c520e,
  0x40000041102882000808080048520e,
  0x80008000800000800041002882000808080048520e,
  0x8000800000800041002882000808080048520e,
  0x200002000080020000041000882200808080048520e,
  0x80200010000004020000041000882000808080048520e,
  0x8001102082000808080048520e,
  0x400000008800080808001002082000808080048520e,
  0x8000800000808041802082000808080048520e,
  0x108000800000808001002082000808080048520e,
  0x108000800000808001002082000808080048520e,
  0x4001000008002000800100008220080808004c520e,
  0x40001000021002000800300008300080808004c520e,
  0x20002000800100008300080808004c520e,
  0x20000200008002000800300008200080808004c520e,
  0x8002000800100008200080808004c520e,
  0x200002000080020008001800082200808080048520e,
  0x200010000004020008001000082000808080048520e,
  0x4200010000004020008001000082800808080048520e,
  0x2000080008000800140030008004048020400c8620e,
  0x100008000480040030008004048020400c8620e,
  0x800080008000400040030008004048020400c8620e,
  0x840140060008004048020400c8620e,
  0x80008000800140060008004048020400c8620e,
  0x2000080004000480140020008004048020400c8620e,
  0x80004000400140020008004048020400c8620e,
  0x8000a0004000400040020008004048020400c8620e,
  0x800200800404882040048620e,
  0x800080010022200800404802040048620e,
  0x200000000800080010022200800404802040048620e,
  0x8008000c0010020200800404802040048620e,
  0x4000100010000200080010020200800404802040048620e,
  0x10000000080000020200800404802040048620e,
  0x400080000024200800404802050048620e,
  0x1000020001000400080000020200800c06802040048620e,
  0x20001000400080000020200800406802040048620e,
  0x20000100400080000020200c00404802040048620e,
  0x80000000200800404802040048620e,
  0x400100009000900060008001004040020400c8620e,
  0x2000100008000900060008001004040020400c8620e,
  0x4000180004400100060008001004040020400c8620e,
  0x4000100004400100060008001004040020400c8620e,
  0x2000100004000100060008001004040020400c8620e,
  0x2000100004000100060008001004040020400c8620e,
  0x2000080004400900040008001004040020400c8620e,
  0x40000800080004000100040008001004040020400c8620e,
  0x100080004400800100c04002044048620e,
  0x800012000400800100c04002044048620e,
  0x80008000800010000400800100c04002044048620e,
  0x2000800082000400800100404002044048620e,
  0x800082000400800100404002044048620e,
  0x8000800002000401800100404002044048620e,
  0x400010000c00080080400800100404002040048620e,
  0x400010000c00080080400800100404002040048620e,
  0x200010000800080084400800100404002040048620e,
  0x18800c00000080400800100404002040048620e,
  0x8000400008000c00000080400800100404002040048620e,
  0x8000800000080400800100404002040048620e,
  0x800008001002002000404802050448422e,
  0x8000800002001002002000406802040448422e,
  0x8000800002001002002000404802040448422e,
  0x800002001802003000404802040448422e,
  0x10002001002002000404802040448422e,
  0x800040401006002800400802040448422e,
  0x80008000800040001006002800400802040448422e,
  0x8000800040011002002800400802040448422e,
  0x200040001002002800400802040448422e,
  0x4001002003000400802040448422e,
  0x4009006002000400802040448422e,
  0x1000200004009002002000400802040448422e,
  0x8000202010008030020408020404c8420e,
  0x80008000200010008030020408020404c8420e,
  0x8000200010008024020408020404c8420e,
  0x200010008024020408020404c8420e,
  0x1000200010008020020408020404c8420e,
  0x40002010000012202040802040448420e,
  0x800000090800602002040802040448420e,
  0x4000010080090000602002040802040448420e,
  0x80004000010000090000602002040802040448420e,
  0x20010000040040010000202002040802044448420e,
  0xc0011000202002040802440448420e,
  0x8000400040010000202002040802440448420e,
  0x4001000100440010000202002040802040448420e,
  0x400014000400440010000202002040802040448420e,
  0x4010000400440010000202002040802040448420e,
  0x100200010000000440010000202002040802040448420e,
  0x2000040802040448420e,
  0x1000080002000200010060020000448020404c8420e,
  0x2000200010020020000448020404c8420e,
  0x2000000001000040010020030000428020404c8420e,
  0x2000001000400040018020030000408020404c8420e,
  0x80000020001000400040010020030000408020404c8420e,
  0x40010020020000408020404c8420e,
  0x40010020020000408020404c8420e,
  0x10000000420010002802200040802040448420e,
  0x8000400100040010002002200040802044448420e,
  0x400000000100040010002002200040802044448420e,
  0x100008000040080002402002000040802044448420e,
  0x200080002402002800040802440448420e,
  0x10000020080002406002000040802440448420e,
  0x100480002406002000040802040448420e,
  0x40001000100480002402002000040802040448420e,
  0x400010000000480002402002000040802040448420e,
  0x200010000000480002402002000040802040448420e,
  0x8000400400080000402002000040802044448420e,
  0x400010000c00084000402002000040802440448420e,
  0x200008000400080000402002000040802440448420e,
  0x9004400080000406002000040802040448420e,
  0x20001004400080000402802000040802040448420e,
  0x8204400080000402002000040802040448420e,
  0x400000004400080000402002000040802040448420e,
  0x8000800040000802200021402004420058420e,
  0x40000802200021402004420058420e,
  0x4000100004008800200020402004420058420e,
  0x10000100024000800200020402004420058420e,
  0x800080010402200801802004020058422e,
  0x10000800050000402200801802004020058422e,
  0x80008000800040000402200801802004020058422e,
  0x8000000084010404200801802004020058422e,
  0x8000800080010404200801802004020058422e,
  0x8000200004000200080000404200801802004020058422e,
  0x8000400040010400200801802004020058422e,
  0x8000a000400040000400200801802004020058422e,
  0x80000000800040000000200801802004020058422e,
  0x80004000400100002008018420040200d8420e,
  0x20000000800040402008018020040200d8420e,
  0x4000020004000800000442008018020040200d8420e,
  0x80000000000801802004020058420e,
  0x808041010000010801842004020058420e,
  0x800000000080008040010000010801842404020058420e,
  0x400000000480840010000010801802004020058420e,
  0x1010000080840010400010a01802004020058420e,
  0x100008008c0010000010801802004020058420e,
  0x200010000000840010000010801c02004020058420e,
  0x200010000000840010000010a01802004020058420e,
  0x40200010000000840010000010801802004020058420e,
  0xc1004400800401002004020058422e,
  0x10000800081004400800401002004020058422e,
  0x400010000480001004400800401002004020058422e,
  0x400010000480001004400800401002004020058422e,
  0x10000600001004400800401002004020058422e,
  0x200010000400001004402800401002004020058422e,
  0x200008000480081000400800401002004020058422e,
  0x4000280008000480001000400800401002004020058422e,
  0x10000000000000400800401002004020058422e,
  0x2000100008000900044008004010020040200d8420e,
  0x8008000c00044008004010020040200d8420e,
  0x200000001080008000800044008004010020040200d8420e,
  0xc000900004008004010020040200d8420e,
  0x2000080004000900004008004010020040200d8420e,
  0x80002000080004000900004008004010020040200d8420e,
  0x200008000c000800004008004010020040200d8420e,
  0x400001000400080000020800481002104020058420e,
  0x20001000400080000020800401002104020058420e,
  0x20001000400080000020800401002104020058420e,
  0x400000808400080000020800401002004020058420e,
  0x80000020800401002004020058420e,
  0x8000800040009804200200200404020048422e,
  0x400010000500040009004200201200404020048422e,
  0x200010000400040009004200201200404020048422e,
  0x100000800400040009004200202200404020048422e,
  0x4000000000800400040009004200200200404020048422e,
  0x4000010000800400040009004200200200404020048422e,
  0x10000c000400040008004200200202404020048422e,
  0x4000080008000400040008004200200200404020048422e,
  0x2000100040008000200201202414020048422e,
  0x2000100040008000200200202414020048422e,
  0x2000100040008000200200202414020048422e,
  0x10002000100040009000200200202404020048422e,
  0x10002000100040009000200200a00404020048422e,
  0x8002000100040008800200200200404020048422e,
  0x80000202002004040200c8420e,
  0x2002400200080008202002004040200c8420e,
  0x40100002800200080008202002004040200c8420e,
  0x2000100002000200080008202002004040200c8420e,
  0x4000020002200200080000202002004040200c8420e,
  0x800004000401820200202404024048420e,
  0x800008000401820200200404024048420e,
  0x40042000401020200200404024048420e,
  0x800050000401020200200404024048420e,
  0x8000800040000401020200204404024048420e,
  0x8000800040000401020200200404024048420e,
  0x800800044000402020200202404024048420e,
  0x800800044000402020200200404024048420e,
  0x20000000008000800040000402020201200404024048420e,
  0x8000100010000200042000400020200200404024048420e,
  0x200008000220050000400020200200404024048420e,
  0x8000200008000200050008400020200200404024048420e,
  0x8000200008000200050008400020200200404024048420e,
  0x200008000200040000400020200200404024048420e,
  0x100000200010000080400c20200200404020048420e,
  0x240000080400820200200404020048420e,
  0x4010000280000080400822200200404020048420e,
  0x4010000280000080400820200200404020048420e,
  0x200010000200000080400820201200404020048420e,
  0x8000400002800220020080400020200200404020048420e,
  0x400002000220000080400020200200404020048420e,
  0x48420e]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let block := rowBlocks[i/16]?.getD (0,0)
  let bits := finiteRowWord block (i%16)
  decodeSubsetRow 21 i (bases[k]?.getD 0) bits

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 2 k E (witness i j)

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
private theorem page110 : Segment 14080 11 := by
  decide +kernel

private theorem allRows (i : Fin 14091) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append (append (append (append page0 (append page1 page2)) (append page3 (append page4 page5))) (append (append page6 (append page7 page8)) (append (append page9 page10) (append page11 page12)))) (append (append (append page13 (append page14 page15)) (append (append page16 page17) (append page18 page19))) (append (append page20 (append page21 page22)) (append (append page23 page24) (append page25 page26))))) (append (append (append (append page27 (append page28 page29)) (append (append page30 page31) (append page32 page33))) (append (append page34 (append page35 page36)) (append (append page37 page38) (append page39 page40)))) (append (append (append page41 (append page42 page43)) (append (append page44 page45) (append page46 page47))) (append (append page48 (append page49 page50)) (append (append page51 page52) (append page53 page54)))))) (append (append (append (append (append page55 (append page56 page57)) (append (append page58 page59) (append page60 page61))) (append (append page62 (append page63 page64)) (append (append page65 page66) (append page67 page68)))) (append (append (append page69 (append page70 page71)) (append (append page72 page73) (append page74 page75))) (append (append page76 (append page77 page78)) (append (append page79 page80) (append page81 page82))))) (append (append (append (append page83 (append page84 page85)) (append (append page86 page87) (append page88 page89))) (append (append page90 (append page91 page92)) (append (append page93 page94) (append page95 page96)))) (append (append (append page97 (append page98 page99)) (append (append page100 page101) (append page102 page103))) (append (append page104 (append page105 page106)) (append (append page107 page108) (append page109 page110))))))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 2) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 14091) (root := 14090) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance2.complete G conn distance cap floor ordinary atA atB near
