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

namespace Erdos64BoundedCycles.LocalDistance3

open SimpleGraph

private def rowBlocks : Array (ℕ × ℕ) := #[
  (0x138a86a2e0f8c46e3828ce4864f2391c7a479,0x1a0155811a3402c042024d0053bb2ac3993b5b5e278cd3a001ea834006eda62121a0034a5ec9332340090f07af4a9355025a590d6fdbed06e58e3a12b05b80a4ca6c71d095e2dc052418e3a12b05b80a62c71d09582dc05185464829b1253e11d0a8587b23df994458336a0dee578f2e2e8c7581235dc4c09bb41160493c3f0c29087b31d015dc4c09ad9116048b7b19a8a0b5d31),
  (0x5cbdaa944a23b4a2b9bbab4dd71b7,0xdacb5461ff9d00578086c49a0059869134b29b9201044ce80e6c6a1a128aca0d1a000012c40af3a4c9340365d8eb02ca92a00025225d94f128d3a0178b0fb246801f20929d564d5403e733a5214a90000149001fedbb7598a9d002f49e39e6a5719c238c1dce826150),
  (0x321f2532383c3620303d58c590e87a568,0xc16bb8e0f8ae742031286820d5c1a34c05bc02f824d180d9869095b2c68296ed2a37ee9c058cac0fe87e743b81a03476f9d17e9034b8515be745fa41a1455853d3632878db6221a0e79d0a6b9602260b9e7429ae5808a409ce7191bddd82988d19400004441000044e04b6ef8fabf909544d00000264239e7429ae5808f0b9e7429ae5808940949811a9eb6bb9ae2c8044002b23401d041c73c98673ae47461753c78f63dba8a3ab1),
  (0x3c454641171a212143e15335342f372d8,0x3402fc53ae34b723401555673cf497089a009da5ab124545317250431a6f338bcc7400306922861a02a47a8d027159a685496947886cec12c5bda9505f005258b7b52a0be00a62c5bda9505f005184628288034ce86a800023c2386c65c32d88b542c09214e8081c36326d96142c36326d9d0c18b0d8c7f65a2b90c1d5a9),
  (0x1f2e3188441f2e3d599b53599d6d454b8,0x344a7634680598e06049a0398f17c7b2cc74256e188a46ff1c480b402ed6e717e9d8db1d63343237d79d07d8541a063bad504868c50537c9a33d2340000121042c3584a8afc9a031d095b862291bfc774080a8a1be97137f88b6d800d5504ca5a454398eb6575090e24377e252d98b684940002930928000511082b2d6b3f26127aa349438000962045ec0fd5dffaaa2d022f607df10b33516045596b58d850a2b51),
  (0x392a2f3c72343c1d2b7d3e8130558b408,0xd80702bb2769dceb00c9ea8d1ac60b19400935b0a9261b0666cb6316f6a5417c014914687ea1f3e9d6c384a78bfd2d823d34a96ce079d023fa868045263fa8d0000012e162ded4a8be00970a7139a6aa0095390d9c82529e000052404a7800014c52b25376d19d00986ce3f3294f0000292597696129d4e8331d095b862291bfc7260260186cbad32db6c0d6202eabaa9),
  (0x1189c5c29b908cb87a5c0b874392090c8e439,0x4c52ed5c9d00c4578e9a0a84093e4936c138b3b66069b5f47316941c62293fffc94c0d36be4e62d2838c4527fff92981a6d7c5cc5a507188a4ffff252064cc47294f2d24507d51a0a59400022302e98822249a6a000004d86500008840cc7801c1951118b7b52a05f0056740000918200010d81376b6da8148c66817b3373a3079ce439b46960c34d5a1a8d3e74cdb625bfe0d66c9a66db63e11d22774b63551e302c64f2b1ce0266b47036328211),
  (0x59732a342d4a2f4a2a292fa09e4d25298,0x1ad86b3800044f01757ba1adb4000005119c00022680db902c13809554f70ce836293a55a496d944e956927400002410200ca1894d002b24f22b519300005262ecef624e804dc88d24851ee45499d04bca3c0d29a0c5bda950be009e2c5bda950be009d08c5049f58b7b52a17c0134400004d1d0000826026bb04a4ce400004c85315a9a9274032a4fe9a008175392),
  (0x27178b8371a8688eaa659d65280281316c529,0xd063e8003d843826212340c93f8003c84f1cd50a164d0324fe000fc539aefcae52d89c6668c2c2726cc7c5ab5cd11d2665035f8283a0530b4609068210003a08060e6a55f003a08061052d9e28e0f521a084000e7e01839a957c00e7e01000045f01d85bd7d5b0117234000117405228614d2084114fb089a0000095c0b16f6a5417c014a131d095b862291bfc73b00a94000004c204280a748cabc062d2a359c00022c80c6b633594d94d7851d0ad401d5c2cce7b3971c03c36aab87b1fd2c51d8ba352a0be00a22e80200144435d8fc8caf52ff1f99c7186487e8f85c77bc0691),
  (0x2e343d3a4a2e743a3b21dc9c9d7d2e968,0x1a0344e181646809feefc2cd268045ad7eff31bcb4acc1390a17d11c0e986d7c7cdb18994740a0a0336c8d10939a957e007f8223c186aa51a4d303bb8606c1bcb0226d7d03c957ce800089434f731706a54ff004a858f24002542f8316e6a54ff004a86944d61a341ee62e4d4a9fe00930b24480049859697e409341ee62e4d4a9fe009109922400244371c1eef65f062dcd4a83fc0159d5696ed662efe9b8cd93fa58e7dcc5cda953fc012932648004a65aeac302729),
  (0x183c4402a7c91d12412ca60741a1f25a290c9,0x340269ca57a4b1728a50a6c062293ffe3c90131728a50a6b862293ffe3c901002284dec33a02c92a1a028bff22468c598e9429b0188a4fff8f0c04c598e9429ae188a4fff8f0c04007c547419355012901449b140297405000292074050002988e35f514f67ce740c71c42f686bce5800000a4829c4ebf226411d62cc74a14e98c4527ffc7e4080488a9106f72989b4b8d786d847404750d253141cc1df212340000962000048417414000908205f0cdc264d1f131d095b0622929bfc97080001245ee8c0c74256c188a4f6ff25c20cb557783352f898e84ad8311494dfe4a84000094bdd1818e84ad831149edfe4a84289aabbc19a9),
  (0x9248564f554b49f4983d5f30292e2e1f8,0xd0c7d0007d602c7352af801c5e00942dc2ac341917f0007d20222e341917f0007ce036296a94d04a000047c1a5315535aaa8100014c43b4dacf89a040005111a35a5abb3408000a48d156d1659d0f598e9429b0188a4fff8f7404f598e9429ae188a4fff8f74040086cdc92cdeb31d28536831149fff1ed80806ae306fa59d0a84a3c43658c952474050002988f50f771899d00186c3ba323542bfe994e8030d785f6463542be06f4e81e2b74),
  (0x14a38467547b55027c468a51436120b4535a9,0xfa55debeb3a0000009e82f8316e6a547f8027a0b4549d235b4ee49d02457c18b7352a3fc0139046b1aa680000026e0be0c5b9a951fe009b8258be7af731706a541fe00acb1e09000acbe0c5b9a9507f802b3a2da8c64eadf28458e6a55ff802660b1495109966df28458e6a55ff802620abb563fffa743dcc5c5a957f8022209914800444158f51a0529363d4d0000004d85f062dcd4a8ff004d8562faeb401552db51949b254bbed9d0592a5118cdc1569948a7e6c5c64957f80232f831719255fe008c9ee62e324abfc01197b58b8c92aff0046528001c6200a1b6673664),
  (0x5e280f0140c048505e45d31fb2b4f3a594289,0xd0454be00bc62b3a3c02f175da14f6ad77c54aeaaf8fa42d1cd4a3c02d11e2ba13f873ca9d68d2ef97aed61c04ccf5fd3a676230b916b149509e1d3c00d1a600d3c0358c0532e034e8156e6a55f003984013c0d7c00079b00b1f4001e6c02000397c014c1af731706a55fe008bc0b1e90008bc0be0c5b9a957f8022f020003974017855b9a957c00e5d0040814e1a1ee62e2d4abfc01168132290008b40c600072d80317352af801cb600e8a5d8d0d941d5800269025ca0f639a955fe009a40c600072c80317352af801cb200800012b0445d9a00000099c0be0c5b9a951fe0099c0aaca9ebc54e00004ca066f8316e6a557f802650329e000052653c0000a10a4f53537409c000098c0cdf062dcd4aaff004c60653c0000a62978a97ad035c9f4c9),
  (0xc130302d2e997e33921f2935321a27868,0x3e329b5c959d1dd701497cdae4ace88eb80a48212292af3b3ac02dc339f6582522926a533ada94424228d6d81978a1d36728b2031149ff17a0aad800009108911e7725494590188a4ff8bb05b60668fdce78ceb3618f1987b2d8dd14be00b7068b3a3c02dc16c9e1c299da744a77746b631c0d4934c1ceaf40b065b0a355e8160ce8090a1a041f1392341152f802c862b3a3c02c850dce8a0464),
  (0x79ca4eab72da34d056389ed2a6f5426c9e5c9,0xd9ca3c016380862d52734fc00922481000923289d1e016380a6f0983f3da53947802c5010c5aa4e69f801292408004a58b552327e004441944e8f00b1406e3282f2d979d054581c008f0ad818008f099f9f468e78c0009e3ab16a745afc008d0ae218008d0cb5f8124d0e98c0009a21370c7db465d3180013918b552337e0044856ff37b9c29d062d4d8b9f8011c45cedd4864d3000008a278cf7861154b0c5a9cf6bf0023259a17677dff73a314be00ba8162928f00ba8148581c34c518a5f005cc0b14947805cc080002270271a73c60004f1d58a5f005c408a55340e98c0009a3352f802de066b3a3c02de059607e6ba63000273352f802da066b3a3c02da069607e6e8396747805ac08d5034d8c98000288aa0808066612),
  (0xc884c031409fcd4431d24d12841dbaa5b649,0xd2c0a0680d3768340a4a0f0f80650aa511ea24340152cd93191a0e86c9c31149bf8c2101abe075d39a4d074364e188a4dfc66205dd8b0e8f5e5a5250787c03117664024c87288e60466067d9e9fb31d000b5c04d1280358a4a3c02d5015a928f00b5404a842c694806b54947805a602d800b4c0468a10b1a52035aa4a3c02d1016c005a202850858d2903400316a8058790698b539ed7e00464162d4f735f80119056c0c00464191426ad2705fa221a62d4f734fc00910b16a73da7e0048858b53a2d7e0045c1255c43001170575a74d2c5bb8188d316a7b9a7e004b162d4e7b4fc00962c5a9d16bf0022a0800012c56c0600258ae218008a837cbbd2d151ac944),
  (0x431a0f07b219024328951e59a734c9b8fa9f9,0x68310733c62293fe2c3804546d793022a54941e9f00c781568b2f2824173a541cd4abc02c180478cfcb1ad59e54924d4abc02c08047b9c46655b8c4474301505e37785c11609e18d2cff29198eb7c1095b3d803d416b9e311487f17d80be0003d410310733c62293fe2fb0152a5e9333235b6c9e311487f17c809f24256cf600f305aa93c62292fe2f9017cb0003cc10eaff93a4fa935b6d93c62290fe2f7013e484ad9ec01e20b55278c4525fc5ee02f9600078822eed473a7d72db7c1095b3d803f8422f199e4e98bcebdc84ad9ec01f42f8000fa10310733c62293fe2f30154be8e834c41ccf188a4ff8bc4040c6c684869b3e084ad9ec01e42f860007908547ef71eb234029283c7e018e0aac17f96f3a4d337c0007a2d800bac0475b666609f966f7212b67b007cb96ce00ba40465c897f926111),
  (0x40990cc41618e4827d1f06ca2811a31959149,0x68e40034c135cc006982ca70712a226934a86bd800d104786728d48bca92d83001bc20e85f4665c9911d00338791104601152507a7c030901620e6a0c4527fc59f00a6abbabd2abdd831d00f8428de1a726802a8613d51ed08a2f6bbc02cc8041aa27d2c4d8da2f262aad634e44754928e94d500d6c00593008a9d9d22406ac28095b107188a4bfc66c08767489035a2ab3e2a6c835f04256cf600f381410002160c16ce00b1a012ac85bfece90d410002120be0003ca04456c0058b00975bfa876fc8d3e084ad9ec01e3028200041c182d9c0162402e6c6084ad9bd804b8524355e8e45c44),
  (0x7b79aae12e7d7c73c77147493a6b54598,0x684410011218c005c700976274fc0c8d088200238c6002e280561c4dd4652680000d78100004513a14bd8065a0269d6fa3bbc0e5494516d67f0079820006b40800023274297b00cac046346266288411d01c824dd6434078adac4255fe01fc25482726aa691a03c56d6212aff00fa14e88973847c9a1f018000a63a800aedf77ddb588b4dbe8300014440310735062293fe2db80655511eb3b0f7998edf418000a480b9ae563fb4d345474301eeee07712a53160e93a28ce75b1251475a8006d8299540d6bd800d905ae600364116d7341a1af60035c1212b84e121a6c1800d5041f685ffa6c8),
  (0xb23bf0d303d9bd40c41f225043379a0cd0299,0x35b26003530183d6a4a22e6b3ff00910c20003f206115a9287b9acffc02442b848007e40b5000d4c04eb24249349250f7359fc01f702d93001a880ae484004b194005e500aa9eb300a8d94e929800fa8141eb525137359ff804919b59c0178c0338000fa816cd800d3c06538456a4a1ee6b3ffc02925bdd84b7b9d349060041c19c830020e0a120c0083829250f7359fc01f302d93001a680ae484004a4eace8725a1709000f88152c30020a0944542923415092f6003de069458e1e97f32682e50d000f6818494ba18013616b3db58a72429682a125ec007ac080000990a909297a1801445318dac5171cd26dac164ed15623a0a8497b001e70200002689e7cb5153a72cd6a4a1ee6b3fc020420a7414cb187047411c51e4ea5268f0535884ae431149fff1e102cc03dcd620e31149ff8ce40467c8f80bb72b95062290fe2e680401e3924b64aecc23ae6b3802e58040001fa088cd41a1946302d0),
  (0x81438aa552b9d9029c4ea84403b3ea05b8fe9,0x1a000022c28392838c4527fc5838028c9f052daefd8013464a69f94b02b3cb9714600011218b58838c4527fc58280241f28ad497359ff80272f6f532993ee9acf8b23a36212acd66a2296dedc4d1b0ab7a4317eb3f3af91606a844aaa0889c15a3eb1d1c7431b0fc0358780bcc1a7c10c434e3a18d87e01a42c0574822fec8f4511a0e6c227188a4ff8bf201223f520516f10d4b89a07361138c4527fc5f7009569b630f20f73bb22c6ad8838c4527fc5f50093dfbfd800e5dec4c668ebe0ab806b5000d7404bb80d7359c017bc020415ae60035b011b60680003fe05a8006b2020017b40230a7834e6b3802f58040001fd02d73001ab80ad4943dcd67f80402056094362943dcd67f007ec0ae084004985e9445cd67f007ec0b5cc006aa02ca5614e8),
  (0xb71ea4a12e459357944f26542972b1c28,0x2d4fa1c62293fe2c9c015a9f4f00b270051ed5ff04debce83afae9a212c000258c9ac41c62293fe2c8c010f8f4a5925b09600012464d620e31149ff1642008924d391599cbaec4b58a7488800222085d8551a2500004785ab620e31149ff1636008b8a2d34262000278aa3f3f39a89444001161a4e2d7254b66fe009a2252e49a24d2740008908d68040832d071a46093446120008a2155e7326ca4a338b9eb3a229ab620e31149ff161a009342869f052daef6004785ab620e31149ff1616008c4a7f12347c14b6bbd8011a17a92838c4527fc584802d625c3dd7764),
  (0x772d50aa325120beba6042a5b178fbd968ae9,0x69317b10734062293bfe3e852b7d803388040003388047a79b5021b64289a6a8adfc0168a00a295bf600d4c062f87908a0634a0e2a226ba002d0c014140352657e45e146c8d18e84ba031149ffc69e02182fcb10cde04d330b1d180b4931f09c46e28a0d44b0e01b102ff1c75ca4a0e31149ff1676008e06b94941c62293fe2ce4017316a4a0e31149ffc68e026bc1ab0ae52507188a4ff8b37005cc5a92838c4527ff1a2809e1b08e0001290645000045205ab620e31149ff166a00b52b620e31149bfc686027ac6c23800049c1000024e0f2800022702d5b107188a4ff8b33005a95b107188a4dfe341012a653613945ae4a96cffc013a18ce506b92a5b3ff004e8495ab620e31149ff1662008c26ad6800002460c61200088c0c672835c952d9ff8026c3072507188a4ff8b2f004ac5526a78984700009083110004420613945ae4a96cffc0132142230000ac9dc6c7ab7662743a1d806e4091100047c145d0b00b2b00546fcbc527416c429e7188a4efe36e0567429fd806dc097e5dd92),
  (0xba6d27a88b292f3b8188bc632ce27a838,0x6ca2fe00b67004232c000134524ba2ff8037501d111fb2519600009c8000013e11254579d9d00eb4ebe9a6b14254b84f8079c09ae4a96c0fc01361110fad25a0000144516b92a5b1fc011505c001dbb644f0c0f1b53a01e33a67ecb6360576ae801f4e8358b57805ab802d66005ab8028133534d46b16af00b55005acc00b5500460fbea323000056746b16af00b53004e862d5f00cfa011537fc26274316afc035f01284f99c0ceb603ee11496ce863670188a4ffc67700a663a18d80c4527ff1ad8083acee28e7dd3a2d4fe00b4b0052b7d8033a8063a286915bf802d2401452b7ec01ab80baba28),
  (0x62241bec170a0910c14e278582474e0aa6b69,0x3645525077fc030c4011ae4a96c0fc0138818850006188023341535c952d80fc014e1e50000026e0b658aa92d7254b603f00524d7254b603f00528400002942000004d41a258aeeadb5c952d87e008dc0a8c7425d0188a4ffe3478041eaf6bda292e80c4527fc5bf80346b92a5b1fc011a81a400005116fa23eb13ae4a96c07e00a62000009f0a806abc8ceace854fb00d12016c00008c4083c488096a1e6a6212e80c4527dff22f0214b6b81b002920bfe202e674153a18b54062293ff184200800002642dead6a804001493a15480c4526fe307c010df19779b19d36070002120ff438499d945fc016de00b535c952d81f8027434a8bce680c4527fc5b7802dafca6ca2fe00b6d00632c0001346326b92a5b33f004d1464d7254b667e009b0c65800026c293ce680c4527fc5b68030d14a3528bf802dac01000009cb5c952d81f802726b92a5b03f004c8400004c85179cd0188a4ff8b6b0066b525b76517f005b4802232c00013c524ba2ff80377016eb0974),
  (0x43b4c74dcd42aaaa9a46914b4504594d4efa9,0xd620f07a55fc039c100035a80471bdf921b07c4e84abf8072823e274255f806b300be002e9401482885a32340003f9e278ca4d15128000e105713a12afc0357804e852f60189600b448888bd3272e5b59283e274254fff014c5cb6b2127c4e84a9ffe0298c1f13a12afe01dc20000052630006ad00a9283c7e0189200d2244445e9939d0ab5c0c001444c41e2b4abf8075086e769cf6be08a8b8f005cd80272dac941f13a12a7ff80a4b96d6424f89d0953ffc05243d2a5c7e00730b6a1ad849761a63a2a0001c42431cb57c0310c010dce8dad3fc117a54ba7c00ec6840001498f8c00e7203644740349234b119ed8c5c4003a46e63a943ca345a8ea54b67801a7c027354068001a7402952d9e0069d00aa0aac676240d000000f4c04618b7a641a01057c001a6402a4a0eff8061a802aae5c3545a434000023f02d7254b61f8023f02f80034b8054941dff00c33006f0b9473f1c8),
  (0x3eb85909a8ec552ea420a59a56d14c65008b9,0xd32002f1c0173576003ae046f66f8906b9504b59ec01010400008082e6357e0178a0080018de009abd71e6435d03001d302e6c2c0074c08e5412d67b0043851adb070d85234d63a3e0178200ba06003a20751efe8e3a74e4d09880009a2e99800e7816b1d3f00bbf005a63a18e98c4527ff1b34027f386f2a4b60114c40004e5d33001cd026b1d3f00bbd005a63a18e98c4527ff1b2c02f23b52679baf8c740e31d0c6ac62293ff8d9201545a717fbb8226813352ce8635cf188a4fffc82297de63d8316a3174c5f798f60c5a8c77572928637f00d860139980176a009773dfa0d0000822e5250c6fe01b0402b7c40041139980176600ae158324230748e8637fc03f183a27431bfc0382062e81d0c6ff00e0818c1cf3a18dff00fc5183927431bfe01f8862329c91a0623c51208bdd03a18dff00f97ba07431bfc03b413d6e81d0c6ff807c98e7f000ed055f48838d486b2002eac015b5884abf00d7201266a068f6b10957e01adc02f800ba9004b72b9a0),
  (0x589ba114823150b45a014748333110560dc320c3a,0x13a600002b3b15492f6b3f80213021ae600084c080004260519292f6b3f8021302000c91004632fa78738e298d0e894fb00de601d4254fa4a7fc0395012923001ca80a12a5d253fe01ca80c6924bdacfe00822a4a0f494ff8072a0287c39f60d6a9670a3f7cfb12cc80aa8571d5be2002160d8ae6d000e4405a157428356d73fa002120b5cc0010905c40038f016b980020b02ad0a1a2e110010705cd85800e3405cc6c3c02f7401718e8636031149ffc6eb009f581fa345c220020a0b9b0b001c580f2b98d87805ed802e31d0c6c062293ff8dd2016c3af324d731b098c4527fc5ec802e63612188a4ff8bd9005a63a18e88c4527ff1b9c02e31d0c6c062293ff8dce015bc2200284209439ac41c62293fe2f64010bf3efa596b1d1a0c4527fc5eb803a2dae8f4004041744c0070e02ab58e8f805eb8032587fb0f79a758e8d062293fe2f54010161c9f48e83cce116bbb0004f10b6ba3d0010a1431d1f0063e802b0df61e374eb6e89800e0405cd85800e0405e63a12a58c4527ff1b7c02c800bd10045b66ec8d295b5cfe800810adf100102179000ef813a14f58c4526fe31e401798e84a9631149ffc6dd008ce6145fbb97ce926c3802f3401298d42650bf008632431b0f8036d804acfe7991b26926c3802f2c01270946004119218d87c01b6402dce366f7a96b1d1f00bc9005283c1ac74462293ffc76409ee33404a01b9),
  (0x291b1268f84bd717b0bda9983559e40325439,0x1ac800b0380115014bd806ea0ac800b02801000344c016c06b880076602e6d000ecc04002c060059054c0da508573680076202d66005804009a0a5dc1ad73000418400021e0adae7f4004185c4003af01733002ffc016b98002058095b0d0000810800043415be2002042e6d000eb405acc00bfd00400020480965946b9b2b001d580ba26003ab0173616003ab0193d498359fc010b0590017f600c96a4c1acfe00858298359e006848023d8574d92a698359fc010460a9a64d67f0041174cc0075202e6cec007520329a9306b3f802120ce002fe40192a698359fc010140519765f492a2a698b99fc010974cc0074e02d7300042400020e0adae7f400425c4003a701733002fdc016b9800201809254af22b3aa2b880074a02e66005fa802d73000401012f76506800040c173680074602c6bf8007460200010f812e1e542435cd8d800e8405d03001d080b9afb001d080b2002fc4018ad497b59fc0101052f6b3c00dfe011ccc165591a748c0073e02e6cac0073e0319292f6b3f8021c32800bef0062a925ed67f0043605186a8b808b49a748c0073a0200010a155c40039d01733002fb4016b9800219024dcfef4c01e5074d715492f6b3ff80292748c0073602e6cac007360319292f6b3f8020c32800beb0062a925ed67f0042e04f38f669866c88e8e91800e6405cd95800e640632525ed67f00408650017d200c5524bdacfe0085409ed23865ecae22),
  (0x5e402d4ab5403e3d441c2b2f33354a688,0x1cf0600056740b1995f5971cb4e32f9f1a25ff98e8582cdcc993556c2526f9cdeff6d282e724ab4380292d905ce49568700531216ed3900831ce981d377b39744396c1dc9bfb5225023a6c26ef6598b3f2d8212b4e0bff13a11d728000d2eebac8001a597acb4800346ea85dbc80068f0aa176f20034160146a1542ede400d000b04801b3014c0aa176f200),
  (0x374a44872e3a2e32313d3f20212034728,0xd6c1f18c7b63a5adb2a28f02e60c701cec0d95a8715637908eda50551719fc3002b6092b49bace56111d047ef4bf993400d7845aec352a5708b5d86a75b068b290648d3670306aeb268d86ddb49addf4b6c1732feab9fcfce81cb55068185e3434042f1a3494216af96093400004f184580004f10b8e3edbb2),
  (0x2d34333e669a9479734f56324983a6e58,0xd06dcf46480680d27e4d96406825a32171a40d08852b4642e3483570840047843945a4564e4790d05c610011a152621c0106813d6e4edefc92223417184004586510c0082c0dd873143bf2231341cf0c000a22a819ab8be174279945d40c000a480d96ae8c35a129f3dc74006b47438f0f0998716cc0b4c82e842f686feee3a022af7419486b638a7781534ef47235b3961152f0c0092832946c6facf78226aad938454be18013a100002460b7b9fe8faade4c5480000a4ca980001496c000013618454bc3002420cdc062889b87af31),
  (0x55725e8660615657666d6967131718218,0x694a259a44f4e5d01f2c434000022c209f38d1a8e8419cc688d029c58e612143a9edc1cf134138a800238b997c3d175998655ad6042d1029b9d0017a30543f7606133814dce7f55f25500a08830e819b04a28e77996ce9a21a062ef26c87be1d3d95e234018b5492badc04113376a084d001d2f9bb11ce7987068648c6168035901cf9ebdc256ee6468284dc76c1fcffa0d8767e77b9c70ef000d2f001a45801a10c1a00),
  (0x2c5e872e352d3a572f322d2d291e30358,0x1a14507c48e9b29e000051154328c366f494a98000149117d340004c4106914c8b619d0161b3796cb4135da5844dd3632b05e49f9d02a2061afe14cba028001490e3542bedc54e83849fd49d231614822c0fe740378e16e49a038f180b329c89d73a4ce9bacd01a2d91cfdac81a0d55b516dd20),
  (0x4c6742438941d96e3d4943150f191f218,0x680a9212ba8b3531e11749100029239bc0cf01bbfe531d00cf430a1d1bd988ca8e177312e3fba8e8b7a54745f00ee179000ee12522b97052375044d5db36999c9a7416d4a8e82df01346327416d4a8e8edf013440c6703eeb8b70229cc658000272098a5aea8941d047405017300ae3889a02236586fe11c946281b2b32d10e9a58a3a2f80d181a0e8a0d042e8a1a017ba28),
  (0x383a3c85b3a589e1b573ad8558504bca8,0xd006ec5a422e72808d32ddbc48047661570569385a0356d4a8e8be01d1020003a20585da8ac81a5b52a3a2f8073c0ada951d17c0393015bb22a5d0bc8345bd2a3a2f807340bc800734099c430687b2aa621a68a0003960400071e02110c1a1ecaa988d0b6a54745f00e48100002560ada951d17c038d0115c5324d0928aa2682de951d17c038e05e40038e0445315123b1f3f2eeb8b4a82565a54439f746b8377127dc8e9d2220005717488800152122de7441a28226567bac63490000565a04a0ea34352651e492bd62f4ba0d4f950a140b2fffe350ea2ed0996c0e8407621d45da132d813297ec71724b8e8fe01d2085b92a3a2f80774087517684cb60265aeb1),
  (0x251d6d224308903a281a0d06821158d87e6e9,0x1b09600012a100694ea6c258000498404e580008a832306ea307ce925b52a3a3f5f01546307d2725b52a3a3f5f0154508ada951d032f80aa2b6a547400be02a88d38b6a3e9224a901a33b6e11180005640b725481b19525481ad9d00a1946b0176ff5a6b304dc3649896b302929ba24ce60579781d774e80cdbd434028ee1424680463cbbbfec9a01538e6ed0d754ada951d005f014920d0ea2548bb9),
  (0xd6d11306c8ef4fcafd8bb5c89ae77,0x7ca40004d1000009a2d054db809c60f709d0df59d18223ad35b005e6d3c4b19897145fee59d007d6151a2503dd804ad00b1e3e6f126800004f100b7691e6329a2687bb009520176d798faf4e1a6b39e08e21211d0070623b5b26800d75653507d2a56aca6a0fa7401b8ea0d0162bc79e0486c2380004b8794014df3355f48),
  (0xb0443cdca9242e4b2d2e2c50292450a78,0x1f448000a22ba25474017c05141a0040051416b6f3c13f448000a4ea790c93a5408a4ad1119356d4a8e802f80a485b52a3a00be029c2b6a5474017c053159a4e4c13a05b52a3a00be02942b6a5474017c051159848f41250a27b899d02a20effa4b00000292907ff0c16ce805e99144c8d29794ce029d2a0798879aa48f92400052450c43cdd00424c24907ff422ecebe520002642250d108a69f25b52a3a257c04f12da951d00be027885981b7a),
  (0x82b39b713e443a20833e4949565aefee8,0x1a04ad400de1000378495c3651fae0a72681c95e801b42e80036858e0a0013c58642fc1ca34222d256a006b08001ac20000268878058aed7cd063d351d0f806909a3c02c2a3df5931d009d5688bdbc113406890bd9db44d08a95217b3b689a11d2ae4d00d01d1804e9008013a403a82894f785901a00d277a713df206838286acedc03c08834032a3e669f706a621a00985759918d1f889544680c284671a0a210caf4b89a7c920002842000013081252da951d005f01490645348e0479943b13e48b47d12000298ae8951d005f014706801001470557e6267d0b331e2c0ccb1),
  (0x9fa680d06743436c435654a885ac6b318,0xd0a80006bc0b5cb6254747f807f08d6827a45de5493a000d6816b16e4a8e8ff00fa112410fe6e4a88e81cf51d0f806ac0eb315cc82e08cc11681b2a0035206907c64b7358951d1fff014466df51163d1b3598d1ea0069c0863b1db315d0db51d007b530f9ffb74c46956ff240ca4081475c95e801a10295a801a1023e5034d80037c163a4cd068f4af400dd060ef9cb121aca36000db04d0e0b3591b28000244309600012211e95e801b20a785c4c8749a0256a006b820006b82ab8649f59da0f2e4af400d505d0006a82c70280052586474dc0737911a465c00014e10050ed24e211845a14b56345148),
  (0x7155777f3987727079653a8287494b608,0x685b7000d3c040003de04430d39234528001a68083875440c9a000004d84d80034b010c47bbdd34b41cc828e8fc03490155e6ac6774b0fce9970fa7c43144746bd6c4a8e8ff00fa11312d4155bf5188d4dcc83ff00d0c054b505574b2c23a0e7a8e87c0341014071380cdd49a07320a3a3f00df813ce482c8db672d137a801bd0214e4e10db8a08d0a868364214a23a0001b902d72d8951d1fe01f20b9b2a068e80036e05ac5b92a3a3fc03dc163b2a0d05b7000da811194686836000d981301a6248d02db1e0036204d1d990a864),
  (0x24920d04b25940bf2a77499b0f5970f90a4b9,0x1a02c9b5959d7c9c4a235796e13a39dffca71d041f804aa80316e933ce1d088d001ae6ebdb2899f989a00b443eec9fd0e028b6191e6a3933fc6f2a1c77956156dc00363010c158606b5cb6254747f807a40b16e6f8007d0b1d4001f420006c202d72d8951d1fe01e080bcebdb41ab6a8007b0b16e6f8007b0800079c0b6000d7c056d5000ff8182ba4f448696d5000f216b96c4a8e8ff00f2810000f2174001ae80b58b7254747f807f40bdccae6ed91a00007e20001e302c750007e2b6e001ad8080007ec087bddc15149a2daa001e8b16e6f8007a20001e102d800359015b54003f204d872077d2f2d72d8951d1fe01fe0b16e6f8007cb1d4001f20006ae02d72d8951d1fe01f70301560ba743fe740006aa026b9940d3a000d4c05ac5b92a3a3fc03e605e650686c001a88098a335d0),
  (0x120c4561b230ac9e2832085b3356139c8e3e9,0x9254af7d9d0c32445d0096652445d009d025551a05b7000d0e010aaa6950848159aa4c2260001490a48159ba08f4cd625b6cb6cf800dfc055249a86133a01815d0d31c280048415b9ac4a8e81fe0242088a41f804b2802b944a1aa64698e140025c2b7358951d03fc04b840000970b5cb6254740ff012e120fc0258c019c7d72779393552506485000950add26254740ff012a1236a1b30b0b1422a4ca7800014c4193140024c2b74d8951d03fc049848e8c8e18c201f063a00b075f575744798ae1d67718682ff51),
  (0x45233e9882481e2d502a5a212a5c5e378,0x636c148dd764746de7402855ac680c500001218159a18e05000a108000098824ab6e001aa4022e15a19405000a62aadb4e003538061a79e6e5014002889ad14c64ea52f093a2a0818423aa4c226000149050c211dd005f83784b0b6b3800d360110f312ed9d0068b2a68065916ff5b088c0002b26a0a4b6a1793a4e980000aa208592a5d8aced80f055a7e069),
  (0xc0ace47c190fdef29c5cb250b257b6d52579,0x1a5bc01b340a5314035b0006cb00adb8006cb009774e80d00e8c026cc010026cc019c143ba740d0035658ca483400905b9a2e50c868d62dc951d03fc049c15b428009382d72d8951d03fc049c17144a8aacf348d0c7050009b0adcd62547407f809b0b2b58b9254740ff012505720a0024a097a5b9e29c4726863828004c856e6b12a3a03fc04c8400004c85ae5b12a3a03fc04c85ac5c92a3a07f809182b9050012305ad0bbf4e80822d844600015903261400278add362547407f809e2d72d8951d007f80aa2ad3465e90d5ef7231ca050009a2b7518951d01fe0268ce8d72d8951d187f80acce980000acc3e1d71c9e1704551a4a615004a840b74d8951d01fe0272e821f8a27d1f4c740d62e4951d03fc04985720a0024c2d17d5e051f0226a1130000a22a80001ad402d52e4961d03fc04884c04df8ab17fa62850c0002920ea28e87c0359804da59c1f20401cba8eb1b02e50ceac9827a56a2),
  (0x646c6884614a4e64a06e5f6362263d178,0x1a00d079bf69f92522fe51f185b08919cd9137b9d9a4a3fd77943ac07c7fb9c97cc463726274109a6c00004511e3699ea5077ed9f2b2f18588d328818c926392dd03fca1d0370a2efec2535a44340f4f52de0895805588d36d499b979ec7b5dea7bfb44d1b464b7255938026894f509e827504355140de2cd982e5cd632141f491af8656087583f98031f75e04ba05ade269b2a6bb21586ba15c63b7042d8271a68e60077e8171e0b7c76fc05b000d3a3009bd006c0068ec00),
  (0x5ce976d62ddf9e60ddda4893174c7,0xd015b93cd4cb630f2dab109d69d015b9327ecb6329152e5c009109e5b561ea553a6c1ebb4c524d1b12f0cd2f8659b3054bb4a3fc8a740a3068d361ebb65324d1b10f0cd48665b6075bb4a4156a745140d54344480011304e86aa346544800111053852d3415086cbf12a020005249afff9e319),
  (0x2f2999194c5747433637341a2c4c3b758,0x34022402e1496a4aa9de166dd499380226096ea4c9c011981365fd065d853a032a8d369010023c264d26f4d3625901002342911a7125b6f4d8ac0c951e5d676db30a376b496cb4ecc0ddad242053a6c3663a5728cb6c5231d2b9467404150d36714e20a8d36000024a0f28d99b4d15094f500df225497c0600029200000531514037c89),
  (0x2b32565d32403e1f2f35518d6a988f428,0xd6097e98c91adea02fd31926b6c00004d10c2a8cade65b6e6200027212eb77916d69d6d830e972d935b6622d30390df4b6cd949a60721be9d2ff2d01a01aaba98903402b5a996aa41a0614305382d6a65aa90d0450000221020000882021388f45c6184469a800011f0476580070191fa89a09840009a3302004741357d1cf72f99f205c530800139981002360a947d1cf72f99f205c74034bd53327eb8c4),
  (0x3a3546803d2b2150192c2c1d2b281a308,0x1a1004008682378684010021609e34000042415298a78cd1a800041c1000009b080000988216aad0000099082738eedb0512a389d004015d6d9400801391d2930924e8041534db0c1ff1eb6d815d6e1274309aa9ad81d20466b661490233740b0a0d605d7e98c90),
  (0xf15c6887511b282e84d5354550751a228,0x3e0a58c6005254b00c00a480007e82a5830022c252c0300298945f5eeba33a14b1800fb045430d901065f20a960c008e26404d18418453a20950e007b82f4a87003dc1061b1fa4cb0000f5043c4d18416553a016143581fd363a35b03c700924d94f0000288aa4a0001f420f186c71e3294f0000292000014900000a62f80c0005310000f610a061b1c78ce8c0e13660ef4b6d8c4ca1bd6fdf5f3ad80007a207097e5ada5b6708000f9808007c8d0deaac4879d1e65035e2acca0),
  (0x61737da14c5c47524c12225b434b49aa8,0x68104001c60c9a0ac7e1522234e78c0009b0b2839f95cc2cf5c626aa1d31800132111ae71374bbfb8928a9319300005243a630002788a539c4dd2efee24a3a05b9fdb60b57f091c5b3612120bce23a41bf6b923a01e8658e54da705134028c99a693e00a830e2ca124cd349f00541871d1603490a2bc0d000079c0a963001e7023c1a52c18011304c52c340a8830022208d2554681510600478538b2d343e030001445552c6003fc1000046844a5886cef12),
  (0x46f3b2ed0b9db65d161599ea5c447,0xd009c0669a1504aa90d938254952c030029200000298c929ba48ce8130d61e5658094e11f0000a4ae5da5675ad3a04c357b019685552ed2b2e429c098cab227b8e66329a9b9079d02280038205d61d4684020020429c5269a0db8800772028a84af092d045000758321ecc7033390e5d6159d000073822b2a0d0208003941345950),
  (0x847482191413143482457d71e5d2d21e8,0x3631712306404e1e3d5d675e34d2c458875b0334be61ea23165336d2defcb0b6d99111b6747ef6c95e94ee9ca4579a1d16c006960068e00d0300d141508145580d0001c1808000e3e0152cc0071f008b0340001c080ac2852c1a0000ef8100008240a96180104810b0d25d14402002070282000ee8174c6800012c611c0002560c22e7f80012b0444200205028a000ed8135a9534000092200004a4173cc00094822010010181410007640c8aa7a94c23800049c1845cff00024e08884004020514001d703394c9374024c28),
  (0x191c202f415886825a45534635434e668,0x1aec280d036140d034cda0d608eb7d3121a62281ca972810c8d00000970ea03fe4aae0a4d69840009a332000254211b6dc1c3c57cb69840009ccc8000930852adb83878af9d30000244203b2bd80317935b60510b5874db445b6db478f095d32900d0c762531b72ecbb34151d306661de70a46b3615ecaf6205ce4d6cd450b538da206c08b600000511d03c4bb91cad9f31),
  (0x3ea789993e89702b385c838372526b4a8,0x18726cd369b1ed4760d3000830c1edb00083080004184072585aa68e46b89000408630003b4107b904d029fc81135b934c00218c9b8003ac109c7b538f0f8e14c430da8352fbefaa8c56ce015d021ab6700ae8103b702decfe435cfc001ca0b9b800394101de9683580b6426486b06891342bf64684ae8001dc2021c4aab5d269ba18003a8400004f103d5b8d9645b72f5d0c001cc2000026881536faf6c8bc23b39900009cb61b20708d8eb82e18e8c0007620e843d9cf5c9a373f000722c8096920b9ba908b306e4a856de5676811),
  (0x118d09451370ac703613950b0b16347232f09,0xd60333651ac2506f9bd569ac00004f10043635896d000009a20dc143f18676dcdaf8ab0009c81f287e9789a9d1818733049acc192cd7332659b0a459ae664cec4285a280d74000e7813648c72d640d915d00039a05246396b20d8100041c183e80020e0ba00072c0828ab7a5f951dc86b6310004985d0c001c902e7e000e4813280c858ddf41e4311b09180040c183e560010305d2c001c702d9440012210c90c0022209ed846ce81d8ea289b091800404183e560010105d2c001c502d9440012c419218004786dac3a86cc36dcce28b593a4bc6001598b5949cbc60015936222000ac9a088da9118ee79b3691),
  (0x6cf5d5bf1bdfccd6bac57a6b19ce7,0x3400007440a4e0d018bc014140258683450001cd0271ada9418b8f00a02017da3535bd4000026c20c5c78057e0362a6ea122800056400004c87406d00e84edb6cd051fa78219d60000268b0186aab12db736be2ac00272c1f60a1dcc33ad9282684fa6b73100013c583ec3554c96f662000268b0b2ad9ebd9d800009cb615fe96e8f53ad855f94449adb0dd74720cb6000002522977039ba9),
  (0x13a0494d20d0ad1c352a8c4621b41aa27bdd9,0x69281c56ccd000013c436508002788000026a0cbc56c884001590d00a80bb463618004e66c6c30009ca0d3000858307b6c002160802d00544e825529a054022aa6b6a0100052420f73594fc002460ced276209d55b004366889520000292db313b52e7b275b0b10ec7165b0aed3965069d024729aa826a88b00ec819c7009a3005b629c6a921b242000a49354458075c0ce3804d08034b14e369392151e58082309c90a8f2c04119c90a8b2c041174e48547960208a6a88b00ea817e0a36e5b0e525b38050900c56ce014240305b38050900bd6ce0142402e5b38050900b56ce0142402a5b3805090090b6700a120162f0099d0051a00bc297b0e2388),
  (0xa8384f86d3e950b259308d4742d2e964246f9,0x12a060012219469180048861430008020307d2c00200809b482000a4883dcd653f00097c09fcedda36853b26860012c6516c60012c60d300087c0c1edb00087c0807125affcd2f8060002b3a000011904558d249a5f9da640010d8161092d4273fc4c08ec08002190307d000432042e151e55a369403178029e8044f2ad35b4e00004d8411cf238e25ada7000026420d2a6d7a99d1aa0000278b14b7fa364fb4ec9982efa97de71b2660bbb3e679d36058947126b36c98100228aed20f0e6cb36c73020046695483c39b3a0186a04001018183e80020302008538),
  (0xb09050331d0cc5036219f53aa843a9e52c39,0x699d41a064563a1a022df7091a0187c526e993400df6c809a65284cbfa0862273a066ec4801a07dec1012900681a57408dfcd3100d18bc0155403f828ac051b9f091644068e1001de80ba009e7005b644853efca1535d1034b051c2003bb0174013ca00d122429f7e50a9ae88340a1400077202d37c89e56b4553302f8869ca0000223020003b7012bdf08cbe62ed1db6a108d9040012a19462000950c080020280c1f40010140400000483014994d9eeec08abc2cd18c26b67040014440a862f00549008a8a3889b8c382e2dd074142),
  (0x7319ec47458c3949398ae7f75ab97,0xa3336de8b4b418e8448cc1c18fa3b86261cba601e744151d006ed588957bfe223247e7afb8574c7432c0d28a60d000020608c228682eb0af46894300021c258761e49a1517e7e02b23ca5ed66e3a7415089b66efc9a97c4a0002920f36b892687ae740d0237d7f1e46286c309ca4511),
  (0x75569e3a6185303c351d26314249527a8,0x16a4b5113cbfc03d605d819ccff0f9d00003c410000f4811514346394b426f803f84c729684df0079c090d28848d0d44479564bd9341f1500013443d6aa37bd3a5193e0c729684fdf009c848e0411d8fc39d03df13c11a4d00ce4ad72887f2359cbd1887108e86da50342243b920d02945e33d486812c7c105fc06111a00cf3dda80dcc2cc4d0ca07444be3ef00c628a74c000056742a179a8febe901c7471),
  (0xb933c12d2328472e292e2f2d3f5da22d8,0xc729684df007cc0800005258e52d09be00f2c0429d8184eaa04886cd812f831ca5a123be014994df06394b42777c02920318a64596ce80622e17eca42bb5344e84a07157a68000009e207c6b312d2143c90656554e36b4753a011636ed1268058f169cb23176b734134e9180248600647a8d00001f2080007c4087159a686394b426f803dc131ca5a137c01ef020f8d6725ad50f241999),
  (0x2d832b3f3d21253031343da18798b7798,0x68047d64eaca307cd8e52d09fbe013900675ae85a994e800bccdd24d601c2eaa33d41a5b00e95aa8cf5069d020b3a868005949a34c0f6693c0935802fa65e6659826225f705b3bf0ab829c356340d31ca5a137c01fd02c729684df007aa0264d58d06b1ca5a137c01fb020001fb02b0a4d58d0d19152d09be00fc81890007e40f8a690979448d19152d09be00fb81890007dc0800012d07964118948c9a150000fa810000f3404384c279652),
  (0x2a9289c542c17cbc170b87078408ca00a2cc9,0x30052852eb80f59bd19d63acc117268a4648a8446b304267ca5c78497989aab3039a9544aa14fcd45496606dcac45061da248e3adb6d88759e3ce7e273aa38b6db6ca42b3c79cfc4e75471d07381a0658352281c34000022e08328a35b6a4a396276b9d35183e4c729684fdf009d0be2a0002743193e0c729684fdf009d0800009d0801050c125b3e2a000272f8a80009a21e9b3a568b338bf80011e101bcce524d8c1f26394b427ef804f1464f831ca5a13f7c0278800bcce424),
  (0xa11e202628322c1e1f454525593328358,0xd06394b4242f804d16394b4242f804c4130c269d4ac44293a048ad29ad4042d6d68029d31c4ec13209ba26b3a18100cc0252b127a4e86a1294d0000009a248c157d4c20004e52b58773277500a67e9ad72981d00268807d54b92d82521e56cb33a317028649a60876e2852b2),
  (0x3d6a54878a611230716c212ed86b2e5b8,0x694dd461d7e09883463b0007309814f4b7bc3f1710d035642b0f8200e4a3d88d031d1e001d894edc7f93102b7c0703f89a031d1e001c89cd1624d0afd348f9e5c2139c0a8475919f4ddaa2fc31874580d020a13829c0d021e9e00bba014bf002ee804d306810f4f005db00a5f80176c02986801e146349472d8a70cd31ca5a1217c027886394b4242f804e858e52d090be013904c56ea9a23400004d8400004dc10a333bb0252b0f204e86394b4242f804f1d46954),
  (0x4aab82953874bcc75bf3972c9e337,0x1a018d7674d00209fc24b40f92d097c01c902acd45298fc655e4802e652ab887010e9d03a6087299fc038605533a8681d304394cfe01c103476bb12340a53c7f55db193406bc50004d84d394a5c452968000013210b58100d3473a0f9ad097c01d20aa8d42c8a2f63108cfad36df920a4c67ce9f4812f3a63a020e825bc52680c2f41cfce33951af41cfce339),
  (0xddce3a36dafe437f213b86a1ca342d488,0x6ce00004f18cf00004f120a66800e34055062a00404158663637f5ca98a0038b010001c580eb9ec6a9684ff804385e29c3ee3b7a211103de361f6ea8c741720b33139e4d0298a00385010001c280aae7b1aa5a13fe0102178a86d6e0c6f88bd4cd001c180be00070602d785000525cd63d4b427fc0218b4b9e3065e8b6c31d007686e79e4bc4c5cd63d4b427fc0212e0e789888f1ce4c74442b2c1a48a000083c0ac35af280024c200008b82cac76000ec8118d06c8a000910b1d2e001d70326601305002a94aa6836450004b19ca800113058e97000ea81933009818019182f5245a78b6a3d932912547bcd9d0639bc0039e042d28),
  (0x5960767aced8747e68df783a717189828,0x685400075a020c4bfb93d4a9274000eac0415635da33ce741f05a12f803a901225b6148ed1f2f6c5684fe00e9c0481a6ddfc6e52c4740001d280b9ec6a9684ff80404173d8d52d09ff008240bdcea0d1f0003a3017358f52d09ff00870b9ac7a9684ff8040e05ae2b1d0d063b0007420200010281116fb848d074000e7c058e500080c0973c0ee59340c74b80073a023ccf78adf74b40001cd80b9ec6a9684ff8043173d8d52d09ff00878231825fc647cfc1684be00e64075416569e822920888c5b78f8663a63af53340072a02a62800e540494a0d3a00072602c7280041c16b1086869053340072202a83150020a0c5c45ca12349474000e3c058e500081825fcf58a64),
  (0x188c8784021144d7708b5a1ed131fb50a8979,0x3400d26d2b921a0094afeb9646802520e653b7d26802375b79aa28f968025982afea12623b6032e1b6e6ad91cbd51da5d158ec001c0402d0a282b4c1ae7b1aa5a13fe010b05ac7bbc0020c2d7d000418400077e02e7b1aa5a13fe01058173d8d52d09ff00806030308a1ac728004085ac7bbc00204200010905d0003bd0163940020902c72800401018aae5b4698e5000862e7b1aa5a13fe010704000218be00077602e6b1ea5a13fe0103817358f52d09ff0087c0c1de6c49268000104400020a0b5f40010458ec001dc80800040a0400021d022ec7477658e500084b58f778004240002060ba00076e02c72800406058e500086c0c8c13abe06740003b5011cf55069f0003b3017358f52d09ff008782e6b1ea5a13fe010b81715fe86874000ec4046a8b7ea246863b00075e0200010b04000213021e5a7d564),
  (0x412311d45822c4b2843b1a83a160391f0330cc1da,0xa46454008a338c8a8011448c82801144c8c8a8011455191500228bbab8ccf7772a465c0171600ce32e00b8b004f8cb802e2c017465c0171600b632e00b8b0059197005c5802b8cb802e2c018c9802e2c014c65c0171600a232e00b8b006cbc8dade796c28d1b16831d8003948052cc00b8900411d4340c747800727009e558ba340c74780072500c991e00b850066388e92685494114e186c7a832d78500052400002988d7850005384e54bfbf45d4e8540384c1cf3d2a48d7850005184e3571960085e742a0384c194a52d7850005240d5c657e4cb9d0075beeb6ed796c3218a77805ba80281439846670488e80384c131d5281ab8caf66c73a0030a0),
  (0x30980fe633504c844826a585d2775bb104c89,0x6b606c5ed8152ed7b2a4dfd134a80e45db8b0a848ccc3bf8b600000524380858e244f5e2de330e10eb60a6ad00611b1ad288fd842d81f33169b44e04987e73f8718756006a55801742008ec01a85a7802e7c0131e01af40a956005ce802580d74000e760163b00073b00a169e00b9b004b0340161721460d7358f52d097f8047858e28004785cf6354b425fe011e1e542d3c0172e00a5580172e00861a07359152d097f8046859128004685114f005ca80298e005ca8026b1aa340e6b22a5a12ff008b0b2250008b0a229e00b9300531c00b9300578aad34039ec6a968487f805115759d86ceb1294dcf6354b4273fc029329e000052653c0000a232d25377099),
  (0x57cd86a35190d864240d0e5586f1c0bc64339,0x6ba7080014216ce4e5b12ac7e00a10aa4a14a6a8363ae9c20005316ce4e5b12ac7e00a62000014900000a6329b5cb62558fc014c40000028c2562a5d275b6c04f898925b6c0519da6899d30549f12ee4b300eb19da6419d000cdf12e249c7d523667403328d6c4bca486a81a69b364b62550f80278b64b62550f802742363f2c2096b60000134400004d84124f3bd19d81eeec29207a9d6087699d849a6c0c74312d96c13508d67999),
  (0x2d210b85640924ae599d0582c150d054346a9,0xdb1165afa0f460156343b475ba4f00002889165a8da7c460008f4b47191f9f18c980d9fbac06bc75b039f0db281d39904d62c6a010009cb3632dac5d4c193e86f368eb60c0fec4ee3d685134d989a0dcb6cb0b170e716c612e2048fd08e43ed7a466e62bc00d99398af003662e62bc00d98398af00365ee62bc00d96b98af00364949108706c26144d15c0346d80d006068034c1a0130d0a286364200048c10d90c00123042914),
  (0x50842c521a3a826f3c2f2c321a376e628,0x1ad800009482cd3309a75b36385000938292982a0049c10ac44293ad811309235b18e1400246082b10c84e818551ad92b0e14e10aa6b6c7050009e2c63828004ca04c3064b5b00001345e80000263021587ae276db31dc3c7a6b675b6612c59da6b603fe96896d9898a64c313a05a146b6114e2a41a14d656c000027c200001350420baeb1d27800014216aa5253a0b49),
  (0x33994e654a4944969c2484c2e122aa899b219,0x3408470000970a178f444c41f26aa0000012a14aecc965be588a92042380004985208e5f256bdf18eaad8191eeb4aabefeb314a708f800052653845ae5b12af7e00a4ca708b1dea0014994e115b9ac4abdf802920a55766818d67c4741b6597bae6e93988cc5b6d427bae6e93988cc764b7a61f801e8b62b7a61f801e88b28f7e76523dabe003430113eee81a0303406f0681e1b08e00012104450850c38d8470000970800012e1000025e0b1c28004bc1073653c0000a22ac22600014212531c28004b41000009d409c2e1529b1d8a00149638140029308b1c6a0014c58e05000a620000256098e0a001398130d005d),
  (0xa89c7b985b989baf724977799a9393448,0x680358b9a55f801f302b9a8007cc08da436034d4396b1734abf003e205735000f88129921b01a6a1ce96d5000f7816b96c4abf003de040c0d35cb6255f801e60b5cb6255f801eb0269dca0d35cb6255f801e209c469a1a06b16f4abf003d2056f5000f48120e22ee091a60d62de957e0079c0adea001e70237c4765993435cb6255f801ec3ab5cb6255f801e3023aabd00ea97acd884b000097828ca6660011e73b66c1248bf2e042e11d6db6c84b000095829cc979120d2e5b6db213c0002520a56cb3f29c8c211d6b16e4abf003ec135cb6255f801f6081478d0341ac5bd2afc00f9056f5000f90468d7e109068358b7a55f801ee0adea001ee09335291d90d0045464a8b133148),
  (0x20938a85d319a5252f88108b64a76315e4fa9,0x1aa7a070d63236e20d063bb92ce6404f6e44340cd50c005a9df3cb362340194100aca232413720e89a0073d4c4b78e6d7592ca4f8b40292e6bb62100d0f5baacc843937c7c02df805e2c566817fff09b746f0e50fb1bc0165f002e637802cbe0056c6f00597c00b1ac0165f00296e005bd00b5564ee725d35c40e6e00a9b8016370054dc00adb802a6e0054dc015370026c01225800ebbfb9ae10880d0205000b72011c034000dfc052ac00b6e011c06f28c2ec2ba15873281ab6a8007d0b16e6f8007d080007840adaa001f902b6a8007ec099e9d341a0001ec20001fe0b1d4001ec20001f7020000fc8137cef890d5b54003c858b737c003c840003f415b54003ea04b6a8007dc0a916e8132341ac5b92afc00fa815b54003ea05ae5b12afc00fa810000fa8103c0d8078a4),
  (0x4d2022698a2d3326682f36415d8a746d8,0x34218a7f805eb00cdea1a0236f51a01f119a6a728bfc02f28040aa6e1b3704a538bfc02f1804129e00005252925376919d03c365d2991e63283849379d18a4aca83473d6c4ab780202094e1d30243402e61d302468031bf50e4cc9a6a027384508d752a220000408743193fb3badcca708b9eb6255fbc01490059829fbd5f223a0172743c02e7805d766d5ccf40457074bc02e6806411cc07553c331),
  (0xab4b4a2e231f6835512d2d3843335c338,0x14974ca0004d1a4d20020f02c9b7802c2c019724f42693a000244223f5df49682dc900105811b9a69a00c403b00950403b009d0227651a124a22a7b1bfe0101815c49e9a02a4086cdf92e80a0005247187bb97cce8061affccc8c550afbdf53a000042410e6a1a00002242c6058123404cf8a9473268271480081825c203745a91d60589314cf9),
  (0x323c56932e1b2b3257344724417dcda18,0x6800efcc8a165b003e5d9d1ab8d3a0128001d680bbebe16196801cd62d549261ff004a3200632ece194a2999cce95e20e74017946b6c03d2534d2a006123a24b61440000a485587b29a0ceb603bf25df596db6db373723f69cd9d64281aa0d1e2a42b6b6928486822800011d0400011381537c8929d235d028001321000025c24a000109816c0124f8008d971aa87fc9a0aba65000278b26de00b0d00532595b0b7a2e22),
  (0x581821801ca447316b5f4d38382965b28,0xa415000584e88e73b07af1d0d580d0b029e0680001e24024292c6b70078900910a706980ab86810a00038380410b5258dfc01c1c02000689008c6c8400097823942714d6304a1c0f3d63d3156461c001ff80d1d8a67c9c1991870007fa02a339226338d800009e2119c911d9d6180347a21012d8cc6524d20319d36015f27a6854094000ed40495ce119a04a92e7ad89506f00524094000ecc040000298d1c233409),
  (0x5f705ac638c1676d50436c5d332e44358,0x3416c4a9e0070c0986176824681108b9edfc01c10264e0aff0b26800007782ac8ed602973a51183dcdfc01da0ca6c5a9288c1ee6fff805266e99ee1d6ebce8073e2b1e16797530002124514cf00b610068cc024f10017591eca06c244474f4001ce0bd8953c00e704bf068f4001ca0bd8953c00e504e1d4342d8953c00e304e10ea340000e10594e97ba6855c8003b85d0003b84be25e095256c4a9e00750843c8c7767404eaf42ff9949dd7d3c6753a1c8003b1364e0249a00a96dfb31b2),
  (0x51984da4831ae16cb596c4e5cd44c1d4ea7c9,0x6800004c856c4a9e007060200000a226776aed929d84c04004f111685ddcc863ce9b32d8953c00ef810cfb514694b6cccc8b42eed55a8e75b63e8003e380400f6a213b26b6664e8003e28058b44d49737f803e2804bb448add5e96ccc9d0007c300b62d13525cdfe00f860152a8915babd3bcbe2b90007540b98953c00ea817b9bc016fa00aecea0d0000850b9f80010d05cf5b12ade008682f4001d302f6254f003a605cf6f005bd8026719b686800041840002160ad8950f0042c172000e8817312a7801d102f737802de401519b68d0000810b9f80010905cf5b12ade008482f4001cf02f6254f0039e05cf6f005bb802af14a49341cf5b12ade008382b62543c0107056c4a9e007340985d8d82ecb9f8001050400020a08000e581da19dea62a5a79f8001030400020609a18d9f73273a3900071c0b98953c00e381b7a9a0d1e80038a05ec4a9e007140d85da090),
  (0x65a8d5067fc2d5426d670b8c89c542a4e4889,0x73d6c4a9bc0119056c4a83c0119056c4a9e0074602114932299d0e4001d080b98953c00e84058ea000fda016eea1a1e80039f017b12a7801cf80b1f4001fac02ec1ed1a0b6254f0039d01d69606c1ed34c5a9288c9cf6eff009b0b16a4a2517b9bbfc026c2c7d0007e700b1d4001f9c02b6254078026c2000026c2c4292e6f7007e700b1097379803f38041e81044a23273dbf803990162d4944a2f7377f804e60dc5415933ad8b62540780278988525cdee00fc60108852e24d20a3a12bbe01d8c020957ec8997516c4a9bc0112122895f805cd80345e01295800bacea9f8d853a018c429692680b6254f0038f010ae9a83197516c4a9bc011928b6255f0038d019d7ef2676ce8f4001c580bd8953c00e2c04c7d0007d700ae33a8687a000e2405ec4a9e007120263e8003ea8065949a34a572000e1c05d000387013b2934d0000013615b12a7801c280b5818021812),
  (0x581050455291851a8a6faa1c35fa3571a6d89,0x24e5001dc3172800ee1839400770a12242fe21030ae23462c2c4c411b5441a214962dbf803984795ce44d22cf3488680c42aaddface1fe116234008555bbf59c3fc22c4d006566c424411e6ce54daf151a85ba1ec03a54fdfe18ab464612d61a08775054b7002ef4016c012a68008180ab980d0001d980ad8953c00ecc052dc00bbb005b004a96002000380401981a0000efe01042d49737f0077f008001a0200f428c1ae528572000ebc05cc4a9e0075e02f737802edc0163a8003fd8056f0d00004685cf600044605cf5b12a6f0044605e8003ad017b12a7801d680b9ede00bb50058fa000ff201849651a00004584000110815b12a0f0044205c8003ab017312a7801d580bdcde00bb30058ea000fee0172ca68000112173d80011f05cf5b12a6f0047c17a000ea405ec4a9e0075202e7b7802ec40163e8003fa805c312d73d6c4a9bc011d056c4a83c011d056c4a9e0074e03aac0d768409828e84aef8077300b9eb6254de008d82b62541e008d823149322d9),
  (0x44775256667d2f312eec5a9a55adabc18,0x340000828230585ba3465000044415c120020609d97c8926800008083a82fbf087653100013c74f93bf3ce2b4d1f064d5bc010a12b71083b7d344ad0a9b20db7e0139006f6b14f55d2d00387abb0c9a02fcd9d135214c1abfc28e622a831bf803b4143950637f00768285aa0c6fe00ed0570480084c88ab435ca85258b6fe00eb04b2a0d73d6c4ab78021424292c5b7f0074825fae62434000083092a24ab38cd91a39eb6255bc0102139eb62546f004b140bde6f520a4d0f746085258b6ffe01245040008627ac95a40a1ee5ee8450952d8dffc0252e8ad8956f004111ce9ca16ca5c611),
  (0x35565fa3c9877d1e7b73962d383934958,0x6801d156e8914a700008e82258326697139d04314ff00b0380158785a49a0000083c0a57242a2c837fe011c55385d9c636cadc900106814ba48545906ffc0228adc09001492ccef56cd4d3472dc0070a03372dc0070a0203fa8c3ecb4c55b890011304c837802ffc0190ea1a1b56f46ea2a2943e50637fe0111812b64f524d000009a24480011a11aaec0be36539228f8c1bf803b60512000458456d775fdd4e8273ce82593404be0bd89234b403cc107dec4f35ca182908ca23a5bdcc4a9bc01150497c18e56f0041c128650),
  (0x648a4485329320f6a68dbe9bfe45b22d32bb9,0x129c22c7fc8005253800024c22538458ff9000a62c92525f959d01424ab8928a5b792ce80a8be500218b8477292ca3ec002089ac52d8006624c8c1bf803a50143d91837f0074a022df16255bc0109930a356e480081202482b60096bc0055a506f8b10a282ae0900101c05906f00587400ae4441a1a00008e8200008bc0800022180adc48008bc0ae0900101405906f00586c00ca7427a3234000110404c54ba48545906ffc02360a57242a2c837fe011b04f657f2f24e4d5400011904000026209f34a151641bff008fc092c5488653892c445ee5a67242a2c837ffc02933800047a05eb7267242a2c837ffc02933100013e14ce48545906ffc022e0bdcb4ce48545906fff805318d7ccefb34a4a063a00008a821f392151641bff0089c0aa98f9dae23146314a000113052400044c11d5621a72cc28951d159c000237033100013211758f9c1e31afa31526700008d40adc09001499880009e25298f9c1e31afa31),
  (0x6bdc200bd498c45e776130a7429120a252309,0x34000092c088a323200106815be2c4ab78020d0308b7802c96006e68000124815a54e9a2508b7f7804f85ea4b2685ca116fff009f0b21200105815be0c4ab78020b030200082c0cbc56ca6c0000aa2a800009d0eac7c8004120495eaa4d12845bf78048e05956e99beca6c0000ace800009b08f552689422dfbc024502763b1626620002642951136460dff008140996c5bfc4cf115762dcd26689aac5b964c314ff00b1e801000043c10d8b7149d000025608c8480043415be0c4ab78021a0c080021a0c97535525a59458fe400252088a9a24c8c1afe010b05455c890daa48000053100000a30ca2c7f20012704000029c2b702400518548ca50021208000050c196d2f62740912a5c2524a972433a07094a02529c22c7fc80053194e1163fe4002924a708b16f77ec0052494e1163fe40028c27725262319d012c849fc92),
  (0x2d8a46237400e088f7a7d2bc5bae3d1b7ae99,0x6885258b6fe00e5e0116650d0382ab934680e1300bf0934a81ac3484bd94a6f8a14962dbd7e01490375c85380d4e9833c2015056966360aec28dd0b23ceb1f20010f815bdcc4ab78021f03f0a96e00597400b60097b400568ed20920d63e40021d02b7b98956f0043a0400021d02e7ad8956f0043a052dc00b2d8016c012f5800a9da4b44521a4ac7920012a15bdcc4a8de00950d2b2120010d815be0c4ab78021b031837802cb20057345c94f40e46800012c61163f9000930c22b7b98957bc012618470000930c22e7ad8957bc0126164640021902b7c58956f0043206116f00595c009ad1d3500c8a089a000049163c9000910adee62546f0048840000910b9eb62546f00488590900085c0adf06255bc010b818c1bc016550031ee83d615cd1314a61163f900096308adee6255ef004b1847000096308b9eb6255ef004b164640021502b7c58956f0042a06116f00594c00ce4062cbbe390731d63c9000922b7b98951bc01245573d6c4a8de00922c84800426056f8312ade0084c0c9d176121702222728c1bf803898061163f900094c22b7b98957bc0129847000094c22e7ad8957bc012964640021102b7c58956f004220667f1a5703de989ad0a323200107815be2c4ab78020f0308b7802c9a005f6179f271ef888),
  (0x1d904970d2da60b3377b0c14ab43d8cc62529,0x68040ba6a7bbfa4d00e16c2af22af396034bc60c2fd734c431892a2c6fe00e920121ca8b1bf803a48050b5458dfc01d2402b89200232d350ee4646922a14962dbf803a380470d39eb6254de008b824292c5b7f00745008c9a8dd400004541a572c0eadba6b73e324254b6377f804e85ee9450a4b16ddfe013a18c9cf5b12adbc013a1000013a1008067c928c9cf5b12adbc013939eb6254de0088828c9cf5b12adbc0132140b8b4f29674d802f5d809343dd28a14962dbbfc0268a240008d0a0e594d54658e7ad895378022c28c9cf5b12adbc013940db1478afd3372800e6e019394007370086d87a09346c31db0f29268c1e190030cb6cc00008c82db70908e9),
  (0x8f86342f353338478355a593e0716f1f8,0x340000298800002820a4200048c116da0284d111524a1f38b1b7f8048a05ae49c859339815d7dc69f53ad411f183c4b4021649c80533805c15500c6a75866057c564ccb66d9b0990f787d6d4c51f28b7f0075f0089080012957c56892d52a8ab8920022e09a59468000123044ad0a9322dafc024c20001fb600a96535500000898295a152645b5f80488440c1a3d7ad3342a4c8b7afc02922440004b174d125458d7f804441216933ae4e9895a152645b5f8049105f2b504b13342a4c8b6bf00949d7fd476cce85669e8),
  (0x4c78672e28c0992962ae3d375a81195e8,0x1220002560920a1f54b399349a152645b7f804a4136a75e813a1288629fe016c70034ae28feb55435770749dd156d09198350c53e9fc03814010a8ade96a0f4bbe025d02d155a5f99d021000380a005a8629f0fc0340e005c313d893ec68a50f675b2a0000472044a7085e0e12d96e04800a496e240046e04b7024005312cbffca2a675b1996706cf6465b180aa0f473ca68e5b800eee01018296ffb2d48ab7090012904c8b7802d62005a5d4682975344a3152100024a08858349a),
  (0xed3d22d8f8150950e03ea9a2d197da7e5cc29,0x452728b7f007178028c98fd2001398c96f7312adbc01398cb00004e63273d6c4ab6f004e592480044415be4c4a9bc01110592a000f17801d0d9ef25b4a192480047856f9312a6f004786326f005ba400b254001e2d002ffb09e9a000026c25464920011a15be4c4a9bc011a18c9bc016e7002c9500078ac00bc46fa494c84b4a9d444e326f7780525ea4b2885ce326f7f8052591480045856f8b12a6f004586220008b0b234001e29002d2547f559d000013c43229000890adf16254de00890c440011216468003c4e00763b9b14cb254001e25002c8d00078940096e02400565ac429316f700789400b1098b79803c4a0042dbb5c6569d8db6d2b945ed620ee6fb80a3dc00c16064a2e793989b2516fe00e2100487b2516fe00e210045be4c4a9bc01196c7c6b24d2dc48008b202c82b60099ac005ad2869214105541571240045701645bc016d90025e5a51a00002470200004be04000092602b7090012f815c4900115405916f005b5c00b70efa68000124405ca974d0a9322dbfc02450295cd0a9322dbfc0245020001e19002a1b3464a53600005674000090c08000029427d128549916dfe0123c07565838287fcacc820743e9242a6c8b6ff009640aa4ae87ea81369e9000048b01a040005085349a152645b7f804bc17b969a4d0a9322df7f80564bd4d2acc12be65360000567505a4e853ff80704c00800002988e87ea056a9),
  (0x4406c5e4e219d8f06d49a59b92aaf7eb635c9,0x3360c6de90ca4cbf44eff8e4520b9e3798743b0006d2e00a3f000d002695001604015e003606014a500529e006a558017010029560059460024cc01a956005bfc008005bfc0088e015601a82028005bf400800593e002580d0001c7e00a558016fb00295600593a002581a0000e1f80100014ba8008001a41002740a30698f480047415bdcc4a9bc011d07454b7002dee005b004d0e002b78698f480046c15bdcc4a9bc011b0400011b05cf5b12a6f0046c14b7002dea005b004d0a002f1ba98f120013615bdcc4a86f004d859591480046415be2c4a9bc011906516f005bcc00b234001e37002bd4ca6800009a31931fa4002643192dee6255b78026431960000990c64e7ad8956de00990b2490008b82b7c9895378022e0c64de00b7880164a8003c6a0060f154353931e2400278adee62543780278800009e2e7ad8950de009e2c8a40022a0adf16254de008a8328b7802dde00591a000f198019b54bedd31e2400268adee62543780268aae7ad8950de009a2c8a4002260adf16254de008982c8d00078c400ee30f4),
  (0x65018b48ae903066ecc3170f60417,0x6b602dc93f565b6c60c592a2bf3d3ad82abb73524d6cc58ebb4a32dbd6d8a576b5c6c94ecc49dd8cf9b3d3a05475d1ad84776cd049adb063aeb8ecb630c94c1bc14b4e839a86b62345eeb1234d8837f49f31934ab61708cb254a5496c2bb35c6b3ff3a36196b6f5461172),
  (0x84dd827d494d3334754f4a2949745f298,0x1b08b00009b0b28456c8600093823650a9b08b000099080000990800004f85ae0c0013e16c86000928248c0fa84d80004f16e610002743a55496d477269298e00121044c20004d8524a955d333080013219254a2799d36d90c0012a12702ba68c06b88ef592db0b91fb9ac19d0d9270e0012c5ae18002588ed8da6b600001244588072912d8c00009494100e5227438a355651a294000092821d9ef4d844c000298ea0000136108070392d90a18000511d112140d80b329c0f7c9e9),
  (0x5ef99296ea76448e75c417699d607,0xdb6c3a08459badb000024422b2a6b6d86d30b5759a058ae049c6c67a33ed2433ac940cbba8d6e1143cc7e07025881ec462724d6db3368786b22d32db666dbe5da5689553a31a368d6186600655464d6db33dc23fbf7296c3266e8f748929d02b99468343214f3ccdad90d1ae18002520c8a19e66d6c8),
  (0x9ee2bbb726cc9e4f867b14d40c317,0x6b60000268b16c9b37b2d9b131081d01d9d71635c00218b00f05f849adb640591792ccb6db291645e4b33a885183581d61af4502c68a531480cd35000009b08000098820b856db6000014446b8d0cfd9282c2a708e4eb631092758e80800272344ac43293a03429adb6c188459a),
  (0x6524a2151cd26555073f8989c943e949483f9,0x350f31e07020b0286b9e63f0e04160443cc781c083602838050d11400020902d7300041204000083202100a36500004b8612c00025c28798f03810381435cf31f8702070221e63c0e0417012805365184d0f31fe070288c24a0001446538450f31fe070288aa86b9e63f0e040a0495ae600081408e10ed7528c2686b9e63ff0e0526126b9580029329c2286b9e63ff0e0525ae06000a4a1e63c0e040605ae06000a62000101811a6a73744e886b9e63f0e040205aad73000402042079a44b6dc2580004b18200043c11ae8308043c130a127319d44d8d798fe3810d064c6b80043414458d798fe3810d060c6b80043410103a2125b68798f03810b04000216090353993275b0545c68d6cad88ac707cc9499935b5c18002642db5c180027c2c69ca3e7d9d4b000013c5bd000013a160b0486b82573b6f5b69737f5e1c06a08c35d331f87021c2d74d84021c328e5c799c8f6128eb661ac03cef3aa4),
  (0x918e504c4c4f374585753e3f5351142f8,0xd13200013c5b7300402542aaeac726cbc5114c80004d16decc0100930d913f4335de4663b606acb12544f7aa12a3acd81a1a7ab74c67089acd837f401b4fef4cc59b07370a10995551a4c7401c8150899e4692810872054226793400004f184580004f102595bb4ca45445b9a00009a2d86d2465ba1aea48331987427b0a7cca9474095218325662226b6d82240883afd1c6c62db60e910220ebf471b18e80606b428e829a60),
  (0x89a8db7d517929918e263b2c211e222a8,0x6800012d0611c00025a080000093409555361130000a50d2b5c0c001410445000024b021f486a53600005674850c00028c2ab680c0014e1d68008049205ba6c8f44c2860001421d6b80c001593497686667000000a30a022033bcb30a180005116b80c00159dcfb9a041914dbda5dd4eb661d06845fc0e04b8400004b85adcee5e4b66c3a0d08bf81c095080000950d1b9dcbc9d06a34d9ab40000288868caeec152b097e4e801f50e854d2989d00d11ba3495b0a2374),
  (0x36416b5d2d505974294f402d378687368,0xdb01b64bdce9a75b000004b10993e9adb6c35d240c301245d1c5a6e4b6db62600804a5b6491891b3adf2802a8e8d6dc8400095087415474d6deb2100024c2243ac9c96c00002888d0000244269929de26c9bb51d034a758600002489c759a8d96d98677544bbcf74eb6c135011235b61e443f58526b6d8839a307f0381244dc4c2e58406ce5b6c41cd08bf81c0949b81a70e8837050477c503c2c0aaa8),
  (0x2d0f47b06838a64a361794138a053a387c439,0x3600001496c0e0359fa8939d6db019f1ede1696db05274b40af6e7507335d08bfe1c0930a0e66ba307fc38126135c740c3012616b8600093099aca8d41ccd7422ff87024428399ae8c1ff0e04884d71d030c04885ae180024427b3f69a028070512d41ccca36117fe381245073328d8c1ff8e0491328d3a07180922ca347000922968503608cecdb6074c5e053ad848ae2aaa35b11400000938272a5d361130000a10928000092c08000092821d147c4b5b2a20e68c1fc0e049204c0000298c53af3913676cc41cd08bf81c091c0a1130000a2287664dfa0b4ed073460fe07025c2180000524c744626653ad98383a0661c996db359a6d944f1f69),
  (0x20a4218e196d5b652d951d98eb2729c57e8a9,0xd00ef0300f3a01986c2380004841115ae180024f02f0a3a0a40c6c2274603012e13a00180970b5c740c30126813a0018093408740030126c047340a6c2380004a840000950b5c300049604000092c080000499012a1f6dea113a301809309d000c04985ae3a0618092409d000c0492043a0018092e0200000a489b26293b299d180301445541cd08bf81c091c0a0e68c1fc0e048e0400004b413a0018091c0800012381383a25b094a6d71d18c301496b818002928399ae845ff0e048a0507335d183fe1c091409ae18002560b5c740c30122816b8600091409a6134b3333a41ccd7422ff870243028399ae8c1ff0e048604dae3a0618090c0b5c300048604d3415649b28399ae845ff0e04820507335d183fe1c090409b6b8e8186024102d70c001208150a82ac93675a0e68c1fc0e04bc128afc5393fa8d68399ae8c1ff0e04b4135c300048c16d70c0012d04d7aff69ad073460fe07025609500002420b000025609403628968399ae8c1ff0e04a4100000525ae180025c2dae1800252094281a84675b6c3a0018090a025626dc5b7f65b6b86000928200004941000009060200000a48928433a5a75b55b1073422fe0702408090b3e20103d2),
  (0x8434242c373a422234343f3d2d32a3788,0x6d180004516e220008f09b3564a99ca54ecaebc2ce607ceb651a16869b288cc62468d8cdfcf6bc64d1b63e71b3eef4b66c31633404ae7f9d62680f434db0fc41c392358c1823f185935b30b994d4582696cd8a465351609a741757f79201a0ec48e5da406829380847004e80300f420142051379f12138440d01de0601e7c0298ba48ba3239ea20),
  (0x422a515f773c373a2c313a3930c98fcf8,0x6c6064c6674ee8af3a3941b29746b600002542122e646493589020012613574af5f7e1963640800488400000a232ebebab229db0262e897d7529d6da6255ecb4a5b30d575f5df974eb608aa71246b6073bd93993580ff3de24c852c6146cf7893214ed2b8a1939a868000116171e067a383811505c7831a67a3e38115041dd835a34000089080002260b1a30008982161d7f126800008e2e3c0cf470702220b8f0634cf47c702220856e853032),
  (0x218805a3b27225bcd99129cfaa43c9c8e0739,0x1b660a7760c42384e7404e9a0340729e18c81a057aed98037c8342214e231a4a7dab310d8470000908222a450c5496f16f18705446c2380004b840000970800009382c6860012704266f9c534b0ac2b89a42580004a8556340c00288c82000928212ce48fd1a219c2041b2284f0000930ca7800014994d8dc3000a4cc200091824a7800014c6562f273eab3ddc4366c74425800048864100048412b21174a47e8fedb3db173080025c21920e91e9ee2675510b7474484000950c98d1c0025429089c9052f2b58a0d8a6100049848907487def61e5a3463a3a256343000910854b65cab6458c468e410004b10c9a10c341d0004a268dc8200092225b039966d90a28e2),
  (0x582f2e482f5a2921235862863441323d8,0x52321c00478404c3660319680986cbb5b24cbb4b043ba743223000890a5ac9a34026639de1268138c8700114531e331b64eed6e7fae9d00ca52868035ae68d7c0c0004d85940b97d024d547ccc0004c844657af95eca9319300005247ccc0004f1148af5f2bd9d193a2712b552d8615330bfe3cc5ceb603b3b96ac9ad80d354bffacd2),
  (0x478755613239373d3434375464a46db28,0x1a72800008b82c104a3400002542c6860012a100001150465a5a68c681800531d49d14d64b46d9403000a222562869c333b0b822488854eb60295033424cb60ca25033424ce800004484422fa358c0d2a2e9c935b00e38960ccb1839b8453142ce8c68c002320c8a0c35e86f2864460011704f94dac7d646800012a17c1800095086446001150521e1df94d2692400024c20aeb39adfbb80bbca680004884253c0000a4ca78000144656cc1776684d11),
  (0x5ebe775c0a59bf5ecdb2158c5b9b7,0xd80a0747b193aa2b608900a3400009182d8a54e2774d000013616340c00298ea043672496f432806001444357895d10cdb33c727aa75b00c36125596d8614287ea24c69d30678de2049a1b163c5cdecb6172b94ea51a9d04b09f46b606393f9269b15070196cb60655b71f7454e848250),
  (0x158b4c42d2aada189b4ba38be7d46928f0429,0x686c9c53b3ad0d92d70924e0e833e0ee0e0464e4a89cdb3a190a447050d0000046e0562c8e981246c65800027434a00004a41314000044d016088e6cc4749b19600009b0800009b080001270400004c4163418004c410000112c0444736623a5b8cf00004c875526080027c26b4b2515fb994e771a600009e204e980000aa33afddac1483088d27800048418cf00004d102bf69f2a7a3e2319e00009c857e1f9b905ac4740000950b60000220808ecafcccb7c9a708e000126104a300804985bb2bf332df2cc0cd0bf5fb6e1c5cc75b0000258800011d811d95f8bcdf934c0443b2bf179bf2),
  (0x40d9c2550c8f2c5111464a530f217,0xd00cb974d6cdb6209972eb66db0f75c9e32759815c1e9a6182ae0f5b0cd56a43104e815b469a6c0f0ada35b60a056d1ba3e380008a8259251a6503c4929a000013217c0c0004c84024953a600002b3a15192660eeb1a03000ac9276e98499d3b293a00a7674),
  (0x3f53887a7c514c718cdbbaad3a512d5a8,0x25c2c0797896f32ce84ac681800508408a37adb1a180049874558d03000a62344ed9bc9d8000122118d0180056430bc49822666b6070012c64b6070012c4033b649275b1a1800491012314035b63430009480a18a01ba3e380008e40910080444806caa8d115f0300013705c5d14000044380582554d000013e17c0c0004d4100001350400004ec1650000110a010fb435b3800013a16df3300013304e9381000a10aad696760484d200004d85b67401000a62d3a600002a8cf3c4f9656766c0ccf0ba14599801009e2d85784d38ace9805d05ea4b6c28004027c2fb09a3fbd9),
  (0x4620cf4632fc844a411d97106d656c7042659,0x1a03dd29f8001261345b9cd440c5919dfe45ee94fc0009108e94b9cd440c5919dfe475c1f2e00025882bff18dd6c41069c4d366064ac36c2e08310f80ec5b30510ac36c2e08310f80ec64e78380e98b9e0e03a60e78380e9073c0c0749dcf0701d2673c1c074bb265d497c59d511a15c0a180d03810075500a260681c0803a980660d7c30001154055050940a30d1f1c00045301b15f0b10080451805971a3e380008a20200004a4163430009482000025d0310080450806e6ca78000144557c0600028c2ca628000089f00b05e2a53c0000a480000525f018000a1080000508400002820b1a060014104000044e80682f17401152f5a63430009082d994344eda7c9),
  (0x444143859895ab906947444c96b36e458,0x1a0ee0601cd0371a81a00003960429c6a0d00001c9020bf49a1a50a149c042740099c80701c7020fd268d31a0c00262088a321ee398381218109f70024d422600014c7583e5c0004820407da0415319422600014440000288ec1f2e00025e0816eaf9c8729f74a9e0004b4121430000a4cf62c6b425ab9d2b07cb800095820b6115556a9524d84562c6e3860b9d0d83e5043ef07472ccdb216b10a72a0bb11d84580004e86960f970001230407d60a0aa5936116000136100001361d60f97000121040bcc4cad9295118446000159d06ac66435bc6734960acc70f2cf5511),
  (0x7f7a5f06b2704f81499c89b026c57,0x1a145094685ecb5934940000099821381882dad2d9aca882c0aea76e973b19f00c0005643d568c29c356622ab4614dcc8811d0db51a35c0c63c3796da00001444124150363a288ed981db7b5433d6d0731d002bba31fe83c22db66078ded50cf4b9ccc740d9d51d575268d9512357f10ef8b96cdb05d9206665d068475b0addecec82688b6d8746f665e95954463eec00356c010b9140),
  (0x19251711a271b1acb88daa0fe7240941042e9,0x1a6c0c2bdc5b268ac1f2e0002548080f200c04717db2cef299525f018000a4c1f2e0002538080f200c0451a55967794cc2920380fd8184e40701fb0308c80e03f6060f97000129404208901c07ec0a1fe4bb865a1d00601f9020052f68685148344f0701f70260752652468444c780702460a18d898f18e048c144e88300fa814ab45873ac9aa800002420b1a1800484120d13c1c07cc0870324e25a5480000a4ca9800014908898f00e04b850c6c4c78c7025c289d10601f1029c914a9bc3a7422263c03812a1431b131e31c095089b0807726bcb556dac8200093084ac95a42fc3c8408ecdc820009109ac8f5571a7e8ec639b452263c43812c43ec3c05ba8954c31db01bf43afae21f14a31d9b452263c43812912d0ebe96695a74c740200e62ec8),
  (0x528ba1fd5f39432e30b6483e66c9258f8,0x68d14e80601c3402246a1af8300012120112050a4e0220200450b7a3695c583e5c000483804079006022502fb3ff6e49a000026c2000026a0be0600026a0c1f2e00024140203c803011181b8ddf8b32db750000454144ddac95f353ad863322436239d9b1598e2b0439e227199121901ce809053c48b26aa00002642f818000990c1f2e00025c8082709a0319a5496c044c6506c7a0f3ad81382d0e3b57961b3000045124dca189f85da234b08c80e03c70183e5c0004b101082240701e380a1fe4bb864d6c27356869f0600025680da0a293808728011044bc48),
  (0x4ba412e93431b5ac907b3116c437b4c1166e9,0xd0c6d25318e04486929807022422dfeee13bd38d952631c08e32a4c03811c45ce6855bc1f3ad98d946631c08a328cc03811444e938b2954b66363298c70233194c038119130348082cfce81d00c0392805229d0018088202d492a1a1d00601fb80800008b823440e8d7c1800091f008000123e010a4e0222e004e800c047a04298584934328c87b8e60e048e8040000898214c2c24b559c00009ac0cdf0b0001358183e7c00048d8040798060239031cef8d8819d9c00009a40cdf0b0001348183e7c00048c8041b01fe9b7298d24000159d9c000099c0cdf0b000133810692c3f8e6a76cc0da50310f781ceab38000131819be160002630307cf80009130080f300c0462063998b69865498c98d3a18c6029338000130819be160002610307cf80009110080f300c045e0698cc5b4c33a9c00009f8337c2c0004fc106e652bea74b270a700009e8204b661369612f9),
  (0x391e4f61b139c8c8b454c3deade783de44c59,0x6c3490540debe4c9020f645b139c3b6836d1934ca49bb0057872203a921cc00f3ad62a8d490f138e1095fbd243a0a98037c405098068001bde009d00c03a18061814f01a130295029dc0c03a08047b81a0000791008000793009d00601e4c02770300e7e015c1a1d00601e4402c68c002320c8a0001cf4026415070d00003c78058d3a063011704e800c045c1190f71cc1c0939008e800c0457013a8f51af83000126e01000024dc020a4e0225e004e800c0455010000455010cb7f4d0e80300f1601634600113040001130463bdc8307024d40254196febc48058d3a063011104e800c04441190f71cc1c093300800002921358c927559c00009820337c2c0004c10183e7c000498804079806022780c72a49709526323a180602933800013f819be1600027f0307cf800092f0080f300c044d01a65492e13bace00004fa066f8580009f40c1f3e00024b4020d8e28ddb2),
  (0xbee99af750cd1f6509fa04e855397,0x6db36814001490d92a2b1959d6c00cd9ea746cb66008a43768ceb601b5df1f4d6d80d920a39e4b6d9b367d955c856ce870ea1ac610ea35b66c1bc3eb4d6db6d8cf222da04b6db6c6e9222da04e87483d0680b1483d0d01520f4680762fce49ad80797dec6eb2),
  (0x8a544b4596403ebc1f5a5065b25e62858,0x465800027c31400085c0ba598f5f19bc223b3455ac5598f5f3ca4823b0105197ef3aa3ac4c76c28cbf79d455ce63094780004f18200041e05cf0e4de7a39ccba8eb021774e8ae36b96c0a56e9d15c6d7339500023319500023322000464e950002326bdd24accfc9ba2837c3400011b05af500046c1078d0d78a00099826282a54d6ca9b314001310412b63cd1d6c000014935e14001496cc50004f8400000531a479a3bad8d98a0009d0856415b6496bc140015216db034882b6c93ad9af0a000a22ab6628002642470d0492),
  (0x863642283b3e3c20354e706b5f81d7688,0xe53c0000a4b9a00012c43394bb4afe08a75b0f84e0413d2db0c578ca0f944fe741c770a9235b003304b377b26b6018e5358097a59819ab319a39af3a1786d01a014f46b67a40d0282adee5232cb60883468a000100c05f10a03419a714434000023608310fda55387609c4680e28d6585b2dacc3ffca44d0000004d411156ab9e812d8401d25b142230000aceb5e0a000ae3a949c0461c008843ea458389168615d1d80d837311c92d695a1628acf1),
  (0x44524c5816194444558b3258192d70678,0xd00c9c10044f4c044d300cdac5dd9ed2ba718b00d1968b5b545b4b1476db6d427833c39e6a6794740160d72838691400046841323d46914000458427159a6b65400008909aa1b3b04b600000a4b6024001490000238a8a1b3b04eb60b0d8cbb65a93808d68010572183c953a27050da5037b2b74680001261360900049841e3982926b55c900009108673786c89c32),
  (0x6c3f1f3842245b79a7465a674f3b454b8,0xd6c774df0e038f016c3c818de12db301cdfd2bb5cd3a09891d35b600e6065324b6db606cb0a0fe4d9d28a243a8d24100048c1a50db88c6e49a6b208002420800009b08b8f02cb32a01000511a4e0800288c8200097080695dadb93353b300ceb19a09351fcec82000930801739120cfa5b366c0001d902534d5a1e2d1e75208002588b003ac3326818639c88f20d2cd98d821cdfdbe23ceb0c0001d102531e5e8),
  (0x21ba244958944c29293c4b6a6833242d8,0x680e0beeb5b3410005510a800009982000101c04000014c4d761ec9b156c2099c000000a488a36ce6ceaad80001218112b54127d525b000024102d9c1000524000014c68a093eeb600004bc11416cbc960452a44a67402f6d1d25808fb565d4264f3a0000127058452b49534000024a0b000009f0b2b86fdadea51a000246095d435d769f09d8c0e294dc4b2e2946abb3b0714a2e919),
  (0x140c4785b1d0ec763617168d44d62c64f0829,0x1adb02c5551adb0c6de1cb4d6d9286588f2412d8f8060002b3a064a911a33b6d0376b719d54ec60e3342b9a0f9d6d81171e3b8b65b6097fbf588f4e8c829500f41a20010105c04fb9332e6c86dc2880040415015efb183f5391a00f14a907e7366a044d5412800009e820001044040003b701115a58ef9365f3c631524000005316ce080029200002760800040f010000ed404000029c34263be4d97cf18c742a000027208a52f6358a61e44228b6609b410404dc129464148761db21471),
  (0x56c97d7b9058c35af9e1b98bda217,0x3407132466ce286491be8b73a5282e1a70934000013613520bb0b62994c8400000a23a164c7e2f94ed8635760c119eee7406a951583a5b6d85d760c139aee7403af7804c9ad8c4db5da165296c6ca4daed0b294e8029a8d3690800238834c80f4d0d81117d925b60d60012f3b3ad825550),
  (0x77a828564b292d363a7f2d3a2b3944478,0x69f018000a50d2800023f0204536ca8c8c000159d55f418000a30d040011e811abf4c20dd835a1d1c9dbe8300014c58dd634cc27e018000ace9a6e28c4e0c55ba61674d8151031f5b1885714f3a6ceaad89412501c751930000525b464c00014c411767b98275b090e19d25b6607b956e7f2ce80279f7e12d80f76cf548034e8000088c08252e8a6b630000027887bfba),
  (0x4c5e9cdd9698734ae2894e4b542b47478,0x6db6021d47f80de7598e9f0600024c2ca0cd416dd91a1f260002442296791b00ed6015dcbe111cc1c9a1f260002589392967466c042b0152cf23601da4036d40b8d5db822d8888002b26a938081ec00411980e288a928c766c0a4e4a59e3cd808882d7872a347c73be94741cf52ce8cd8084a02a33e8a7ca46ea03550063744f6889ae1273d4b3a2e6c04d141b273e2a59d1fb602688211d9ae906e60431600002726c510004e41351658fd28156cc758024729b4d72cbf4c4d6027f5604a22403545b3034dbd24b05de1a7ce3ad805052bc35b0000022180ec2bc68f8180009f83e282c),
  (0x539f2c770e643ca73e8c4a0859367,0x1a02a611024d63022d104047204a6fb2206658c08b441011b81742bec88199d63000046a04236fd1ac366374b89e49ac36678e0dd732db36cf68eed6621fa9c361e335de15bb9d6c62000930b28c517051a0d9440012210d3220d341b2880025889117f625b3367ae924a8df133b3880025225649280e33a02c4ee8d6005ae144493580358651a232),
  (0x6c9dc804b1a91c9e582223a2662401407a4f9,0x1a0000278c900009182d8a20009e2000013a14800809440c88e5e12d8888002b26800022c80824a905433b601c15dad8929d3b240002542131f4f893433031e3c9d659b6db6548f2565eea7424004048a06606341268c6000089a020c772f1d966c6cc691e49ea314ed2bc50000449018850000e1d00545698751a0000498400004b416c620009308000223808000127810000e1b004000091827237d34d9280002442d959c7262392d938000258b694f00002932b24940cd9d0940001244939af5a32d86c89756197094e8c5000047a043341868),
  (0x1c91cde4e2d0dc68c89422d004d3aa20e2889,0x9800809e36930eeb193001013448aecac6a4a6e0004885300101395aabdbaccf8300012c4c5940a6b33e0c00049133912a6525b6cc04690a7e67470a0a0a6e8a34ca0000241808000236808000125404000390401115a74aad3400002642000024080b628800264200008d6020000493010000e3f00400004f84e401c32cb64800048204aa400404be04d91e4e6ed54c9000097822400404ba0523e9d68433cc8008096c0a3b1d2a867400002590200008c6023536570249a4900009482c9001012b812e7404c878a5998116882022f8094e335e152839d259200012505ca90010129816cb1d8c24),
  (0x869d30a12c38639950245d866c93493c8,0x5385f00c00056740001136011a9b62e593b1110005674000113201000024040254db16b09d8d123fd2859d8888002b8be018000aceea00008950082d8aac4e8191fe8cccecd8374586ae74ecc088020223c02f723fa8419d362440014c4d400004b5010001cc2008b76cd6d08800288e93a6baac4e7dcc1d8ceb6df3300013441158143a4b6df330001392929b80012704b29a71e59d3e4c0004941396400404ab016cd3624400142112800009182e93dc00091823da0aa6002026c26dcd5980080990ad26ad),
  (0x53114b2301d8e46c34239c0f8604cba6151b9,0xdb0d59d1b00ca16354b3a00f60292c34d2a99d81e75b6061d6fd9606ee5b6cd8dafb9efefde2d0931d0120966eb64d60326da8307da5b0295b6a0c1f69d6d80a042f68034079468a7640347f014a7aa1c47e4068e0201cfa00aab6f3b53fe0ea2069f40ae0201cf600d1b79da9ff075106804a053899bcfefd5953c8869f060002550350a0b02942ebd9a958eaf936234f8180009f83e2be4c0004a604900101212011f2b812623ffd5c194e89a7c0c0004f41000013d05f260002510218b20020241c02dc83e14d2e311276c1f15041d7c0300015455000044e80400009050080007388024ad373d8839edea845dcc4421),
  (0x3c2127686653232d3943c23b5d3336628,0x36669b80184821a7406c86d1a06a5c58934c1ab3a360187021cd78f7eacb06ace8d806140b4696b39b4e9d800023200ab18e0802f3a01d1b1435b01f6d40d1ae2b605c739824d054954a30d91cb658d52ce803d80a62c6a967401ec05240000146111e2976394e804a384c6dd8d2db000000525a24fb0a5e45ce80384c6dd2d2d8127d852f16e75b619000ce155a384c6dbfd2),
  (0x423e273a6eecaaf04f517d4f4ca7566e8,0xd6db063db1d7d894b6d80631c092bb39d00ec9d741a0385b9ff198c868320018280d2d8a6b9520e07691a06ace8d8060602c6a967407b0129058d52ce80f6024c264c3222b01bc9a0559000c0404000091080001270472bfb09c0e511525ab3a36019f02c6a967407b0125058d52ce80f602588dbc1b65b7d9d18eb601eb3e1d054c59862db011b0b363762fe9e28e8c6354b3a03d809708c7c66f3c4cf235b318bd2168b6dbf222698d4a02bc5c0d0fe3168c00001444c6a967407b0122114b388ad73489851db31916b93945fd6a839c746c00011e10050dbee203d312a2),
  (0x5c3d1b5263836644443c392d382e2a388,0xd9eb300004516aec2c663e9c660717d51b907ce805650d7c180009382e28cfffa34dbe4c000494172a25ca399269b7c980009182000013a12598ea9e932dbd00002420aa081bb5ac0a2a76cc0f58ccde7584e76d80f38ccdd1b39e74d874e6d97d834b6c5239b65f60d3a11dcaeda64d00d39b6abcad2a4736d5795a74c2ec6a848d6c0c5eff53264),
  (0x2880995d6333595f5d2f3e43404d57418,0x342850515435f060002520c8a888002230236d0fba35f0600024e0800012705cb1100044204b43ee9a3e0300014212501864d492d0fa0c0005310565a0a17f5b386ec0d5a0a7a760000278b03cd145d0eb53adb61800022e09ce115154cb6d8600008a82e8584545533a6c0619bbc9359b606b5d25e732d8f41b75fbdde45539b61dcd9ac24b173a7110004584b17b5048d66cc00011216f517b5049a6d9b69b64fba132),
  (0x284d4ca1526029564524322f476939438,0x1a62808d8a1b180004441006b654e8d000023c24a064b2a74d000023420000278b1aa59d00f6027882422798946000116101b23434ffb3836400311805a15938a0cd53a048b7e124d460001144c1a5f2f1aecb6d98d9d5b648e7153a024783a1ac0648e529246b6048e52924d55b6cda730a035c6529e0000525b6cda56ed1dc0b29d6c09c233669e96db31e632801973f9),
  (0x43224a2ead2e737529536d3c36536d348,0x6db6c37030a2f8559d002279ebe018000ace84ed91c9d80bc490b6675f1c000464119152ce81ec047206210008e40869851a4a2280b30a6ce00004f19880009f0b6036890fa9c00009a33100013a16c1bae4e1e49acab2d0967433640031d805a17019a6b0cdab3a36018e402cedf198e4b66c69e42799c16766ce96ba2f9a9d60d9000c66016856ade9ad836ace8d8063100b3b7c10b12db60909e3c419),
  (0x32998b8632106446995c3d1054d189d0d2679,0x1ad80b19dbf80f0e2686cc9842d81332c7cc31ff51713071f187403d3e71fe3ca376e0fff8b603a3975be8c9d8f8ed606f8e8a4e021fb0010701a035c0d01902dc1af860002330330ac6a96740f6022980a60a030d915f1c000462046454b3a07b0114406210008a2020fd8d000024e0be0c00049c17c70001178119152ce81ec044f01884002278086cd0f80c00051154c8006590092f2b55e2be0c6a96740dec05258d52ce803d80a49ab3a360195c02c6a967401ec052858d52ce803d80a62c3a013ba0cab2a8a3fadb06c6a967401ec05085c153af5c9d0d8c6a967401ec05313144f4d6da6354b3a00f60288954ebe49),
  (0x7b5c557ac13a2f2f2f2b3431476e3f608,0x346b8c0011304c500018e7002111be8681b1300044410346d11c24681b13000478411b44709343e08618e323814455128703688e12f835c8618e3e381496b818002926b8180029886983dbc2cce8661a4e90d566580a7f1852ea74003a42bf5960f307b77f19d002e846921a00dccadf3991a00d32b7ce64d55ba501cd32b7ce65496e53c0000a3080e972e0493d4eb6a80f961b044d2dca7800014901e330dbb2c79),
  (0x73ab455a6d6b46523f774d985d5d131b8,0xd02ac8006168024a693b131c0c5e5496b81800292c800615802000014c5423b131c0c5e740a893454b8403045800005241b52436da53098e81ae06000a22a8268a97030a08b6da03000524f1b52436da03498e81815d72aa1bf18c5b0d8ae6795120410daa8eb12757aed4a7088d6db36400306c0120a757aed4a7089a0a84ebebd4801c60a2db66c80060b802000014904a6d4c01cd0c5871d6db367ec31eb3a3c162b716db36e8cb0c7ace8f058adc740e0681e2a0),
  (0x4b5c9452ab293d2754543b2c3b392a748,0x341ae0c0013e1e5094a682ad9860009d092b64157d525ae06000a4b66180026c2000014c6920abee8366180026429018e325b61ae0c0013c5737068009e270100e8404caaab3f67408f928e25804765d273efdf9d02507f7e9ad93080013c466fa5b725b36610002688e551c09b3b6020bf920f00a75b00b5d1c935b6622b4e9aa596d9b292d3a6a9675450363fa8d00002460b5c300048c104c7e4b24),
  (0x4f5314191f4fad648f242245723b36338,0x36d6d887664247bc5688edb04261cbd1399956651d0260d00798680a8598d0656400318c01714d39a000002642d706000990b20018c200800009a8236ead7018002b3a0000266085004ddb6000009a3a431aa5b83e804d169a740d926096754b3a14a2cea68d400004d8420ba6ba01000511a01000990ebacecb209db1b121e378bbb3ad8c2a3da65896c66523da6589),
  (0x4125505d392d3c648d803c4d515844498,0x1b6c3066ff7b470e9d6c1551b469b00008040805db9c9268604e00021e097c7d3994cb6db2891f4e6533ad8115accd0d6c72969da8b2c8d06b830004f1d4041d07d0fa4d00d9860009a22700010504da1ee2fbf4b96cc30004e44e0002060a990f717dfa5ce800b85125dcbf26b6c06296760e923788b6037473414927fa95063ad80003e30119be2b82e91acd85cc35839bf7c9acdb12d382ffdcee22),
  (0x5a4b7b512949c02e46254a55a03455348,0xd9840009b0aad54b6d47b26610002642592a56e8cd2531a0025c22610002788b254a5559d09840009a2592a4e7ecdc15697fba7436430004884bb6569ac1ae1800258ae4e1a0025898d52dc8f601cf402511ca02584c87c3f3ecce580008d820babd69a0450ad28d12100025c21935d9d3412c840009508911baf25b6c000049875531aa5b91ec0398804664a8fcdb3b00ddad5629d3b00008240802ed6aafc29d00998eb083b2),
  (0x2a2d2945534d2e544b3c22342d7661be8,0x3692aaa3299d06c2abeecd6d8b6cd5c274d800041f01002b29a004e00020e809f5d90eb013800083602a57643ba3064b143ea68c1c22c000278c1c40ed69830000134559fcd49db366671f94bd59d009f60d3460cca0f93a4b06a3f22b133a000023102d70c0012906451533f468e56c860009382a29b54cfd34000009d0b5c18002742d90c001250400004cc1587d5292),
  (0x63308069bf57545c6f7a5240477c90348,0xdb6a02001270432d4de9c7553a00ab4ab5e65b6c316a7511ec03814012354de919b53aa8259080012106946c7b4af92a4800000a62d7030005319080012e100000a309249b6a5b3a1b9080012a12642517ccb73100024c24bb5e958ea758988001221636d7b36eccb1210002588000052497efe18654e8902001245ae90e0012452bcc95465cc4000948d975f46c494e800008aa0250a2c6b7ca000048604a29cd36dcc10004e86608004820494ed66adbd73040013619820012f040000298b559bdc69b2a5c96dc9),
  (0x1617cfeba8ab1df25f1a9b90e4f3512550c29,0x34fa0509a50343c8003fd8048c0acb862d0681c0a790007f90080002084035862d0d0000110a018856400300e0055050000fee0135456c692340000441804000093c0b5c300049e059000c0280100002498080007f500939df2d4c9b0898000508495ae06000a182628000124405a29c4925c674a11180005674000206402d7018002a8aa00033b60040000296089379ac0d2730800081700a7ea07889768443f503c1ecda23a04420011e405aa12da2429ff79684420011dc04000014452b26a8567d011db603586dffeeef97263a04420011cc04920cd147ba5116c08d0dbff7ecdd00c75b000004ac1d486354b70fa012b04d56d11dc599cb634000094820000144486354b70fa012904a6f8572a3a411),
  (0x9f39e3e95364daf732aad6d0ea557,0xd6d8006cc0429047f8c5b662613108e5f939198e981b26578fd9a469b04e940d22a7c9a1b6a35dc4aab09b116db46aded4d95fabc0c76359821320eff0daa3aab661a6deef864764bd314a780001496cc34a61b6b0ce2ff2d51d6c1cd69fba8ca7b2a2d9819bcc5db69fc3760b8e82a6d7906435b243306d4148d1b03ce098b1ec9c9acdb1b33575fda6bab0459b6d847c91259ddd20a31),
  (0xa8e113f83d1c5af5a3f45b2fddd57,0x1a66c8802023426e47742581b0d23e081cb3a61a2fb46b6660e5fecb9464d6cccc394ab94f296db3990c83f2381190aacc5157b5ceb616147a533e86b6000011481715632f3c91a000012505ae0c001361650c65e7926b6d46cc30004c84669c7002d96c00001444d6cc30004f135f999863d3b6d826e5d273b7339a4f000095080dacbf8abe96b6cc10d47b09b64d32a0e73503dda5b000001490d32517177f9),
  (0x726f41413f1273c252793131303664248,0xd66c3990c83f23811611ebad7092359b0e64320fc8e04485abad70926b6d9821df037aecb6d99a1d2f4435ad3b6c0556d9dc9d5e740b0d116453990c83f2381108106c9051a00004b8400009382d70c0012704e64320fc8e047c10920a68d703000508494311ff5b000024c2d2b1004046c135cda9a49d8637627092cecd9bb135fb675b00610b944b600d30a24b119d6ce64320fc8e04441096b268d361b5934),
  (0xa7c3454831f0e854621ba04aa7f1797886309,0x1a1cc8641f91c08f827335c8641ff1c08f827321907e4702268087321907e47022b0200008d095ca4264b6d9ccd721907fc7023a0a748c8e64320ffc8e0551d55ae3000474112b8e33191632763d9de254edb399ae4320ff8e0464168ac7b3bc469db60574c05eb92e76c0229198c7b99d004145fd4341cc8641f91c08fc08b41468d04a03b86e1849acd88c8e64320ff23813c43d86aa9fb2c000009a21ab7695841f4e6c4647321907f91c09ca6327fbba8f9d023f94c24c9adb60000233023c230c26a966c30dc9f5e2102f9d74a78516250),
  (0x55ae4d4431f230ca442d910923f1f11694d29,0x34000009b0b5c180026c2d90c0012105b7543dd57b94e980000acec2230000aa2a80003b1c011b31f2a075384653a001d8a00ac663862b34b831d038cbfe4f95f3c62f0e50c65a8556a8e835c30004b15c9c34004b10f511f0250f268364300049159c096d0ac688b09d18b916d643ecc75b0000eb900464eb34b2a46b6c1d68a114ce1726b6d85b45d705d1f08b4632f76de1ad6189c390d50ec9766a3a62942c4289829a70d1cc8641f91c088c09ccd721907fc70223027321907e4702288087321907e47022f02000088823d1ea3400008f0800022102d718002210200008b408000089e021e00f4),
  (0x49c54224f165b76ec14337eeb7517,0x69ada3164cc1000910b5d31c002442d6ceb12760b6cc98274068c0bad81b944693a00002310262933a8d364a0001dba008b3a9adb0259f25564b5b6069544a0ececb7fc5858d4e8048a9cfa6b00368519e32d8f429d2e0870d53b002acdcef7ffce800008f82d70c00125054524a51a295b2180024609b9294),
  (0x331e99e848ba8cc46e4b1188a56110cc8a3d9,0x6d80007024008346d0afc69a23a000022c80a42b20018eb003b0a6ac6800008ae02000048e05ae180024702c80063a400800012c812cd0ab5c0c0014464200048a049695c54f694f000029329b5d8c00149988001218194f0000298ca78000146194f000028a0a4fa0bac4c40009040b94f0000284329e000050c137d3ab12100025e0800005243558fdd12040025a0b5d21c0025a0b51ab9880012b0653c0000a4ca7800014a13754bbddd41210002520ad02a900001445a3ea971b2a1d00ac048e05adb80a4e80b181b5b3608b7288e275942420004b85a7d54211a5753754b7d),
  (0x58365b7f2e346c3026369051745126328,0xd80000c39c0040ec2a4ad9d80483b0a8ca676db28020014a113e6d1804ca6c0000ace90a180005110334da2dc9c634976ca3675b6c606a17deb7a0000264200001270434e9b3270c24136685675b01858badb660df3b4192740956da001c15002c4394b68fa012e1363534d9a6040027888d089f5b600008c60200002688d92b925793b000046101032a8ed719d360934dd346c007b40412),
  (0x60484d3e40393a404c49525d62a3c7548,0x3d6db19ab490eb1141a2778c7609766d3a17690d5470303bb279df0927aaa3a12805f2941ddd26800dadb1efdc1b96eb89b620ac784448d8ed3e62ae31d0c466997baef6e4d66c24ed480739ee422f43121dcb890458698ed863bbb4ea893426d0a3a031aa5b91ec038660048b8d03456354b723d8070c4009734844c000282088ae28000e178010000249021b9542230000ace84ab6d000e16801621ca5b47d0091c0b29cc23ddb400001228154cda3ac9),
  (0x382b64574c855530372c4c2e302a2a308,0x186de8a6a742a93b3412fb2f6760f5ae180025302cd54e81b2760d70c00128810e9d0524eb6c000024d808c1b2d66db7402001361a0010126404bf3b306274000115e016c4ab154229ac6d86d06475b363529724192761caa0fd3674250000453805b14a53436c9682afad0db35c8f7c9dacabb989674606b88434d1b038619e12),
  (0x3c563a4444743f353436333f7d88dd948,0x34a803ae600bb94a880001493edff34fb7e79d007412d1a6f1cb66c2b22c405eda047404a52ce4f85e28cb40000014c400000a30cbab99be4a76367719b00c7efcdb42722aa77c47404b024c2134b627ae82365d69d0257d345b5a5b30d98b146d1dde75ae180025f03f0a0001c71002ac1471a3140001182016d9000ca9801b14d0b259b4a000013104000117e016d9000ca8801000013904000026b0256ead6b80c0015c7500001370400004a5010d004d),
  (0x4e1bc0b0616c403f35533c4b3d425a3b8,0xf49c10809cbcb0b87c6740292a6d2c22600014705c5000047b80464003312004a14ba55ac94286000145075ae03000564ad1000028c29f823f75ace428600014305a7ab1a7385a766db3002024640296a2d69d9da75b36d4fbd6461ee760b272efc254988eaa02d0abafecb65200002929f924a63eceb66cbd05818ea96b6db622e6171bfccb9d8b77e74ae33d08eb360d652854a6b65e9b00000051196ca9dced4ec025ff980e4939),
  (0x34d7d4d0a347617fda6b3c522c2449818,0x3361a4148dce6692a001cc7003395000e638010d90c00122a019ca08004c2047a256c232c02024a80c8008092a021e5002027e0b64300048980479f542230000acec2780004930113020013d05594f0000298b1ea5bec2780004910109810009d8294f0000288bdb4bf899810009c827b66fe93aca427800048d01008acf38aa10909e000122c04d0000014e17ab09b088c0002b3b0960001224046c8600090700ce5040026609ae48624ed6c3847000090e02cb2a87c9d9c1b6d3329b44499d213c0002418081a3016b40dd7288a274b01e7a6740f3801013c4ef5d35088c0002b3a07a4e08404d133dc7ff09),
  (0x6949a29a76c5a176731eb5644f13720888419,0x6c2380004b901e415ae180024dc02dc0a00039d20058c0a619751b08e00012dc04000096e02d70c00126a01000024d4020828000e73801000012c2010e48fa6ab089800053879612c00025a808d90c001266019ca08004fe07c508548563b9315c952653847c000294329e0000528613c000259808d98c001262019810009f40ca7800014d0653c0000a78329e000050e0591249410d9d844c00028c2cb09600012c4045539410009ec0d8a50af9005db3294e11f0000a10ca78000142184f000095e024a780001494c08004f20653c0000a48329e000050605eed75e21a9d94e11f0000a6329e0000531094f000028e0bf40506d8a529c29e0001445b688f985b5ffd0e7615d54a0226d823bac2580004a7010d90c00124a019ca08004e20462d8af3a9ab3b2a23b09e0001294046cc600092300cc08004de0653c0000a70ca7800014104c7bab2a237a69309e000128c0436630004908066040026d0294f000029c27c653c260bf3ba98db6000026b0235d017788a9680000144494f000028427a6b0b501273b61ac918b0707c623acd996fecc7af672),
  (0xa3735c6d6c60697871893d3e4c56434f8,0x1ac6dcf6354b1f80134442a9524df7eaa0b03b378b0db36659429ea9c60eb9c3f20c10e861b542a402739a45ef7e26b661b1e24bc7125399bf98c610b66c520f125e38929ccdfcc630875b00f3e22abe7949471c3a235b6c10f14b7269a3a8e2f4cf89adb6d99194edf98025cb5782331085b0f4812efd5718bc8cb2e50c1861db19c200c961977eab8c5e45af7bdc4830ef64029b3005980340019d70020f300d000675400bc4028980d05270103a4002c701470340f0100fc50059b0687a028780807e1803b0),
  (0x57adc2068c933e7bd593a42b17b07,0x35b6f5501aa6b6db73d8d52c7e004d1598513ac6db33257661c9d6c4c034d6db2f7f54612db6d46fea8c275b00bbda8d6db06e131f91c93466a9471e3da6658cdcf6354b0fc00a496aa89ad5fa9d31e73a9c574b6c0585e2dfe9f9d0226dd06b601e136e86b60e56136e8d1bd44109b74),
  (0x414a4947323b3e70101b1f3e5a6a1ecd8,0x1adb6c0f14d212b64d36db6685e5bb93cd4b5b6db35cc247616f73b6d83b942286aa4447414d570c3548d303b4d570c3549a6c0f70554475b96db04402020b02e5663476dce308e8b06b60730d6c48b31a00001270401946680153c0063de002d4d6b9553c0063da00200000a23b6acb68b90071349e00012e194f0000970cd0000970c2780004b841ab0e90f852),
  (0x4ae9c2db9632448681abd7afe4bb7,0x1ad83dfbf4d6db60ce23b8a4b6db614711dc5275b052c60d51ad8211c00024c30787ec849aab6000002442b0d5d9765496c108e00012c5594290c4d3adb6d91708df8bba5b6db3a3708df8bba7413da1a3581d3fcc044c9ad826f846f55552d6c0b19402eda5cec0ad6bdca7ab711d030c81c0632020c286b60658cedd5a48),
  (0x9e6a93ec533d2f4e31a355747a3731348,0x682938083060016190380c2a0100008720270a71b08b00009982628000004760466aaca02a7800c90c00509b00009883cb0b5caa48000050861130000a1080a9e003241001426c00027c2000014a1a5ae5d6c0213600013a1b185359b6db6c55ca2709db0a55d9bdb3ac0213600013c6c558d6039cab6eba669380404560633804045604084d80004e738624896d2b6090040425018c7b5375000013616c1200808460322f0eb600002643a00f0804044a055b51449db6c0a4a8b88b3ad80288f3712db6051a3fa1d9),
  (0x1d39615d6b474b41283b4242444fa1de8,0x680d8d43795b6622eca0d1b08e00012a16d9884c3b8424d540000930b6cc3c3566dd952611c0002442db30eca1476a69d6db630df08ce286a5b6d8db498ca006eaee700dd9840e4fcc823a0e2df6091adb03b7f48739935b66273846562b52d6d9878ca00387ee76cc3b5af724f18c4754b6e8030d804ea85a068a59d1b00c32013a0601864025417d051aaa1683452ce8d80617009d0300c2e01000041301000087603f0ab3c591190),
  (0xeb1fd4fff55e4c946e8285b0a3a07,0xd6d94b3a360195402363543d0da646b6d9b15b229e1faa4d6db36874e10701f70279e54a3339cb6db60774e7f36daa208ebd0003e6046c3207019340279069890d6f4000f881070c62a26468c195fd2bcbd526b6d9b0d37693c14db96db366a46ed27829b73a13ba8358d8640e0320804ddd434029d15fa34c0786f2649adb01b1abf3e22596db6db0ce3c10876a9d00fc6a0),
  (0x7148283834406288dfa5bb62937958868,0x35b6ce64a274651809a2770103b25b6db0db2dd8d5617d3ad98e02c49adb08add3f7865b62896e9fbc33a90b50a22c9b8241a00010381d1411294e54c7486800040a0400011b04c509297e978c54446b600004841000083c0800332805958640e0332804f181318348c8c4d6cf59a000792029800809909998dd0522cad60516cc0000288ecd0003c7014c00404f167eaab2cf7a62b871db6d98ba3e444b29e0618fa4693a00024429a00022209a381ee23ac49f8716b614b3a360196c0229d50272ca81135b6db0549ff3cf5ac4918b6db621d4841c07f40958e6baa82177451),
  (0x3e44111f4373dd49bd2e35314635172f8,0xd61b4ce6c2e3b94b6d86696bfddad5fa74061a0e29de3465000009282754a6b600002642d8000402055408aa9adcc944e8328c055c16da72880013c4732323a0ca30157054eb16e04e80000268b621b35c4b732513a0ca3015305b18732323a0ca30153050a1eee56b3adb18ff167a6b6c66e23d124b6da24a913ab3adb61ba576b73d274ec58ce11c57ae74e4946b6daa0e2bf4),
  (0x6f22654d9678b8fa89cb53d56ded7,0x1b6db721728a1275b00008120238071535b6000101c0462176eb682000405010e35890927632c000136165000020180863535b1ac6780002642990b7f5b000001447633c00013c65c959c9db60d92aaa4e59a4e80021b0329d000436045b80576596b0560569adb331a8669b12db03b929a244ceb606251ac648010116164a9ca224d635490020224331c5c016556334a6c0000aa2d32ed6723469),
  (0x88666b554c7d5066424b24408ec1e46c8,0x1a20fc00085602f4000f76011394227ff49adb0000852022031d178a3f796d0400084e021c6709141e9d511d0000084a020e4ff30c526b1a92a33039be9f5397a00000288800005314b8c3def6fb0476d8067245d8e1fa9e8c693a00083a021278bb1c0c0222d1b49dd4c64d5e08b6c1b247842005f0d18e8110ae186830a000008bc08c6be0600026c2ca2280007a30080001168119aa8f998000990cc20004f8668001e84029802022b031b66aa4c64c0001491f3300013c661000274334000f3e014c01011481a5b35d1f3300013466100026c258c33a),
  (0x40833d342e3a422c37503194bbb448438,0xd6a8c94407f54c92df018000a48df018000a621e62919da33accd8536e5d43b2cc02c951f9e69d005a98106cb630a2b828ed6a9d00001f3c0213d4d346c1cd6da4b1b634876dcd8ce806190380c630040c28680082fc713235f030001361651140003e28041d566c2df39341f3300013219840009f0cd0003e18046af8e1aef898117ccc0004f19840009d0cd0003e0805b6456de118dfb18e9d72b50a5ff018e28d815f21bc84135671),
  (0xa536313648332f2cf8b7b0ef85a4c5858,0x1b7c0600028880000511d41d3a800137042dc7d409db6d84aaa6b0675b6c1056d025b6cc4788571eceb6c000c8d0043c8ad6d819dceb7789d6d80e6f12f5b6c0a37897bae43d8d52e1197f7022302e4418d52df197f70223028746441c088c082cf29adb721ec6a9738cbfb81108144e3220e0442041d63026b6db90f6354b9c65fdc08f8289c6441c08f8214b1813726e1c063f802c9387018fe0099070e031fc0163dc380c7f004703f1c5b268d80004098054543a2720e046c1411a5346c00020440200002660ea8744e41c08c82614b6be018000ace800005110000fbe01620d13947022e08ac45913b107e000406805e8001f740210f3cd759),
  (0x30627171cb50323d48566f45815031988,0x36cc3b1c580674c296746c032cc01088b3612c8746441c089e026db407638a82ceca7800014c75000013e119400d2a54c0000a22f8060002b3aa020005085431c70195a009da5c26ca9800014966dabc5044e9b6069ac72b5b6d811f293578d9d0d800194a0082557ad9c638e0328c011383ff27745061418640e032840128511ea692862838a21bbc64b7c03000159d02a000014c5d1d8c65c338000001446478b0ff7d380e3c586dce9d6df018000a63aa0e9d40009c820eb8778c132),
  (0x2f0e4b6792c9ccf2d36915cc52f559f524ab9,0x366d85b88f639f0231089891d6080334c014c069b80a52dba00cd100474c0dca050000f35004a5b740199e00930680000cdfc0055828d028c3402a3800cdf400510040469013ec6805470019bd8009216200808ce03b3653c0000a109280000264808527010ad4002c32070198e00c8a34a6c0000ace800009940852ce8d80662802740c03314012ae186b9b60e60020263029d2a0f6610214b3a36019820084a06ddd5c87b1aa5c232fee045d017220c6a96f8cbfb81174050e8c8838117404139400809f836795800009e8214b3a360197a009d0300cbd005ae152db7000013b04296746c032ec010b5f8313a614b3a3601972009d0300cb9005ab84604d6694b3a360196e009d0300cb7004000014444dafb89),
  (0x8bb968be3f5e3033457e433f3f806c6f8,0x1ac6a96747b00e1813a018070c0a945151a35d06354b3a2fb011704e800c045c100000126114c31049acdaa74006022a0942816fd465b37418d52c5f00292dd06354b3a2fb011304b35313cf594eb31946befdc24d2db3a003011e1174e0bdc74e7581d3c40d9235b0504007ab26b6daa28e12f16fb4b6dba0c6a962f8014962cd85216f3e79d6d829d6f9a7ae2e5b6142d6f9a7ae2e740001cc21bcb128698d52ce8f601c42740300e2118a26b46b666494b3a3d807621ad30bd126b666494b3a3d807223b8e106cb2),
  (0x27915a310874e160763c8ec8c78218dcd2929,0xd8f4508cc22ede88a263b061cc02f56716051d7418d52ef8011a81b16a158d52ce8f601df02740300ef8108186ba0c6a96745f602330274006023209d001808cc0b1aa5f800ee810001dd020e63d46ba0c6a977c008c40800022e0800023102c6a96747b00ed813a018076c0865196fe9ae831aa59d17d808bc09d001808a8274006022f02c6a97e003b20400076408000013210e4cef25b6f553a003011681000045a05c0803ae0601e110d733b636c6a970f401d503132436be254edb1b6354b87a00e98172921b5f00a75b6db3dd492e126bd5b6da730bb08f65ae9191d1c0301445b6d9dda48eafd3b6db679104ee0c2e75b67c20abb0a96db66e0401c702a18c9f63aeae75d06354b3a2fb011b04e800c046c101d7050),
  (0xdc230d42e0b0380fc452c2060fc4608c3510441a,0x36cd809522d64ce800b17b4d1980dba0fdc9660a3741fb93ac4560246a1adb61f1e5df091adb6db115e5df0935b6db6d571956db65ee831aa587f002b2a5b58fdc0609400e805dab61d5d39470e030460059370e030460059270e030460059170e030460059070e030460058f70e030460054b6b1db80c11801310e1c0608c00b810072202a54ea157ab288eb6db13999d8b7d2db6d8a9818d7998ce7400c6de86801a82f617323598d8cda0bd85cc9acc6c6f94b4a74d2),
  (0x3d9fd591340965349a8d5494b103b978ba3b9,0x1ad82a2746c030aa006201008a40bee3598ac1513a36018530031008044e06e68a92b1aa5f800efc0400077e02000011281a571bc55240000298ba0c6a962f801496354bf001de808000ef40400002230200001461a1bc5d0c6a97e003bb010001dd808c94c52ad6ccca2000ee4046d3b67e2746354bf001db808000edc0400008e82a98a37adbdd06354b0fe0054a04a140000014913b66f2746354b8191ee03b30179900e03b30171900e03b3016354bf001d9808000ecc0408997adb1aa5d0c8f701d880d0c80701d880ce5183dc86514b6fff402a10339460f7228cfe88054204fb3b61f2744a6354bf001d7808000ebc04000022a0f2b8cba9a000013c4e831aa597c009e2c6a97e003ad010001d6808000044c1000013a12fb4b5a73c180015b0400000136113b0262767c640e03a90104f0975899d36354bf001d380b18d97ba6b36d8347422b12),
  (0x743e624497e126214ecd328be91188d8802b9,0x1bcaf7418d52cfe004c4152dac7ee030ea0044501a2800e047c13144829b3800013a16cae0f74d8d52efe004f860f74ee0004f844c00404c41967971ad9c00009b0b00000a10b83dd36354bbf8013a183dd3b80013a113001013e1d71f40275b6db6568255da7533cc89527c01c0acb6dbdcd9b28a5dfc00990bdcc9d2e8004c8476cc2ccbc9a73b6db62366165a87f39fa4c1c071700b9c00009cc1ee9b1aa5dfc009a307ba77000268a60020278d82b60129c6401c08882c6a9708cbdc071500be320701c5402e8c81c071500823200604441346401c08883f095d326e1c0619400b24e1c061940099070e030ca0058f70e030ca0054b6b1db80c32801310e1c0619400b810071300af3750585ae4dd5bcc70701c4402d8d52ce8f601c4402740300e220102852d35380001345b6db3eb909889491331d803815720136c0000027298e4262275b6014c26449adb03a05bdf996db6147757db89d4e802c291850),
  (0x37240b8695e2d102bdae4a2d9c9c46f660789,0x6b6db55b4497683826d307b2a2c5b6dbe250001496cf2da0e715deeb756e43a3ad807f59c11dc11b6a95745b6db1c5d6a3247a15ae639f5f1d6354bf001cec02c6a96747b00e760152dba00c46801260d0297800c07a001000603d0009d001808d40d42f60a30d00a8e00301d8004c53c4030119813ec68054700180e4002000048413a00180908278806023103b367000027e0800009f82f7418d52cfe004c205cf1800130810000130810527010dcc00274000c05185945e2a536000056769000027a0abac1eea31aa5dfc009f8307ba9700027e083d000602842ef2a7f6900002760eaae831aa585f002b307ba8c6a977f0027a0c1eea5c0009e82248a003812613d00060298c496da19671aa5c274f701cb402c6a970953dc072d00d200004e4141eea31aa5dfc009d8307ba9700027608c6a970453dc072d009e8003014462355b2333f3a0380e56017ca80e03958069000026e0c1eea31aa5dfc009c8307ba9700027209e8a0380e56013d00060293e2a8fa433b331c01c0923231c01c092274003012458d52e063fb80e5201798e0e0394805c638380e52013b1aa5b901f6026e09dc808301370408989a94b6c6a97e0039380400072700c1ee3310a5b687bfb8135060f7190ca1ee8e04d413c4daab89d00a8e0030ee004f100c0442074828),
  (0x3053331c81d29e492c3b354a50334e518,0xdb34e5c63409deb30000049178b912693b6604a98f79674e28063497952400024a0a48003ad804f997869a0000278800009d0be2a000278a4800048c14900075900a32f0d6c00004d85b7a0000484180200eae0172b60b013b000025c2523a82b99d1b4c794824d6db30a2c794825b6cc50b1e5209d1240002589310750935b6d800009229883a84b6db08c843daceb671d08c03a38048051ada08003a2805bd42324),
  (0x5e5a560a2134d09248bf364720ac6c1f05013c2fa,0x360f7458d52ffc00950ba0a0004a861173d8d52ffc00950800012a16354b3a3d80701802740300e030042a32029ac6507ba2c6a96747fb01261740e8506024c308b9ec6a96747fb012613a00180930b1aa5f800e010040007008020000029223c9d4bf69d7c4a000288ba307b1aa59fe00511560f7498d52ffc00910ba4a00048859252ce8f601dfc0323a118077f009d2248e64a537c4e8e8180a4ca6e8c1ec6a96747fec0526533a3006029329c22e7b1aa59d1ffb014983dd36354b3a3fd80962e99d0a0c04b164d4bf001df40334001df402a58923993a41ee931aa5ff801245d25000248c64d52df0020080a6409c4ccb36dc1ee8b1aa59d1fec04a60f7458d52ffc0094b1aa5c7d0077900adddaedd7b53a31aa59d1ec03bb804e80601ddc0258a08d469ca6494b3a3d8077500c8e84601dd4029002012906148d4d12800004e84c9296747b00ee60191d08c03b98052004024e0d2356f550000ee20100000494178a877bb1816b6cb276000076d0080000484116ae53275b38e84601dac02e0401dac025bcbeb18e90000272cb57db32743a12e0008340a6c91a6b6c3546c91a),
  (0x63d932845e350824f8962f2200b4d61744157587a,0xd18b08b9ec6a967f8014305f128000a182e8c1ec6a967f8014306279b1aa5b919f6026440313cdc8c83013220106add3832541061173d8d52cff002820be2500014105d183d8d52cff002820c4f36354b7233ec04c7806279b919060263c0236ca865df676e0f7498d52ffc0094ba4a0004a43a5f952da1d3adbe54010070e802734c5b468f16354b7213ec04c480478c1ec6a96e43fd809890080610fd1269b55800012614010070c802a5997ee654c61173d8d52cff00298be2500014c513cd8d52dc8cfb0130a0189e6e464180985008368cb7200ce952279b1aa5b919f60260c020dfd12febd0a5493e2500014944f36354b7233ec04c08041d1a897f5e8538d52e349fb80e110058d52e329fb80e110058d52e309fb80e110058d52e2e9fb80e11006279b1aa5b919f6027f80c4f372320c04ff0118d52e269fb80e1100630ee17065ad86b112c48d1e2c6a96e427d809f6023c60f6354b721fec04fb01007e7ca319343a1800104404512f65bca59b62157d4765ce39d83dd16354bff002420ba0a0004841845cf6354bff00242088ac6a96747b00e07004e80601c0e00840048746c1ee8b1aa59d1fec04b85d03a14180970c22e7b1aa59d1fec04b84e8006025c2c6a97e003814010001c0a00839a3a0124),
  (0x180431141f539b1730b15d17f880e4248503694ca,0x36d8000002929b1f41abdbce75b6c037c0b1db1796db047f425fa301447400e29c69e2c6a96e427d809a9009e30721a0c04d4804f183d8d52dc87fb01352013c60f4381809a90080945029a90b08b9ec6a967f80144817c4a00028902e8c1ec6a967f801448189e6c6a96e467d809a700c4f372320c04d38044c00804f1967991ad00000a1c0c22e7b1aa59fe0050e05f128000a1c0ba307b1aa59fe0050e06279b1aa5b919f6026940313cdc8c830134a0113002013475c7d409db6354bf001c6a008000e35004000012e17095769f4ceb1aa5c4c8f701c6600c0c80701c6600b1aa5bcc8f701c6600b8c80701c6600b1aa5f800e33004000719802063a3a69f128000a22e8c1ec6a967f80144556354b9991ee038c40199900e038c40164d4bf001c6200cd00071880275744b512f894000525d183d8d52cff002920000149845cf6354b3fc00a4b1aa5ccc8f701c5e00ccc80701c5e00ca307b90c9a96d7fe8056f8065183dc89b1fa2015be0152ba25a89d0c6a973323dc071680333201c071680319b54b7c0086602b77982c32d02a4746c031fa0064008049174bfb0a114a790020129997cf26a9de760f7458d52ffc00930ba0a00049861173d8d52ffc00930b28091a8d3c58d52dc84fb01326013c60e434180993009e307b1aa5b90ff60264c0278c1e8703013260100c9cf4),
  (0x2b853318a7488c1258d57a23b22d88731176c5c9a,0x6a97800c9a80152ce8d8064d4008a5e0030738006601ac202b04019330021e60358d52fc0072f802c6a96747b00e5f0054b6e80326200475c0d46050001cba009d00c03974016080325e0049d941b0800082100ba18001042016354bf001cb600b1aa59d1ec0396c0152dba00c9680123b28680a5e00306e8004001837400274003012d07454c145711a340152c0060db000929e400c04ac13f9a3d424d0054b001836400200002789d000602789e400c04a417c6d8ccd95200002942000014a1849ee8b1aa5ffc009c100c64f743e0004e08063273d8d52f7e004e080632c000138201052701104c00274000602b3a176b1a0074d0c70038139998e007027274001809cb1aa5c4c7f701ca200c0c70701ca200b1aa5bcc7f701ca200b8c70701ca200c6476354b7233ec04df806323b91906026fc0206331db1f079d0054b00192100279003012307b4a2a18c9bac24f7458d52ffe004dd806327ba1f00026ec031939ec6a97bf0026ec0319600009bb0080d24003812104947335bdc7a5480000a22f88a0002b2e8c1ec6a963fc00acec22e7b1aa58ff002b3093dd46354bff80137201849eea7c0009b9008a000405319f87351bf4bf3d20000292424f7518d52ffe004db806127ba9f00026dc02500020288fa2a9dd5c3ac46929803812616354b8ca7ee0391c0184a60e0391c016354b7ca7ee0391c0174a60e0391c0104a600604984d29803812618deb5191d2e5aab1aa5c4c7f701c8a00c0c70701c8a00b1aa5bcc7f701c8a00b8c70701c8a00c6476354b7233ec04d9806323b91906026cc0206e749b40972),
  (0x688b5961726d6b3e3f73797e9365656f8,0x3551b1b9d42b7a453f88d7fcd8a53c0000a48d8dc9c20c3a8fd97f40c74e8eb651139e22f84c509d968b6334e5de06460151446e15e3ad8000218b19cb5abf041fe15fa26b6db31fa9a79a5669f357abbf8b6db3518a9a79a5669f357abbf8e82635dd6e1a4c41a12635dd6e1a4c435b1abc006508793025e2bea155446b63d7800c610d2c1883477942017135b546af00184204d60dd57cdf506322d800002927af0019880d08cfe8d3b2b958363adb6d8f467d31ff1561d5df62db6db51919f4c7fc5587577d8ecdc029d0300c9b8010748016600),
  (0x9140433a6a596e3d4c22393825355b418,0x1b0debc0067c0b1ae7a963f0027234d623c89d000009383a89dd4d6c00004d1610bcf5b6cdb1029d3564e8000048416bc50004d8594b3a9a1b6cc50004c8753485c7adb66280027880000511d97256b276d836dfd0191a5349e0001221090157c25a182aa7a6b66d881f56364b66c29c51f43667598648651acf944c7e5224d6c00004e85aac30d9c8565b6db21687ea84869),
  (0xaa534487334070841e3c428deb9355458,0xf40000288b8458e3a35180910b0766ada3fbe6c3d476661b74330597ae44bb8eb1876b0bfaf9f0116db6db57800c6405b3d61cc4dca5f45851d019b06e6f291ad95377b84f47889a6cc880404116276873023ea98c5b6d8d5e00311010f2e767c484687ad6e3af85030688200043a04e9868a14820004360531a000012181a5315d000c2404000219026acd000009040800009b0b5e280026c200002620ba0018380800042e04ae5519180002b3ad7828002b8800009f0ea1466f734840009682d8bac49613210002560a5624e09),
  (0x242f333b4543427ddeb4e4474a7a454a8,0xd6c2dea68d183f7e7d849a319e3b6696cb6db4176b640374ef58c3a4bb5b1926a76c60d319be19191ce8000040a0425cfa1ae95d8a31c7828c040606321af7d4c8d38458e3a351809482e11638e8d46024c244020201030b063c9282934ab00002442c0000938231c7828c043c19adb524ba9ca92e11638e8d46024a0b8458e3a351809624402021a0ca75e5c705f047430c95d8494c27e11618758ca76ee07bd863ae11638e8d46025c2c211db08300a46b3308bd057e11eb935b56ced5d03b49ec22),
  (0x634851ca90e531341b8f2b92254a543c8,0x34db6c8a000922ef2599346396db0c165387f7a8408eb74aa2ba00186c023d634db9ec6a967e0048c173d8d52cfc00930bd7800c32011ce9d4d36a8000122100002420ba00185c02287b9ad80000525cf6354b3f0025c2e7b1aa59f8012c5ebc00615008ab13f04e819b20a1484b0332c94549067401a146b6e7b1aa59f8012c4f5e0030680481d50b4d36104f4a25b6e7b1aa59f801293d7800c1201262af6bc4eb64a2cea35b600004b1061da334d624400049166c8284a12d8d8cbb25152019),
  (0x86dca75a2c35a87f244f2e596d96812a8,0x698a48ad91400122814802021880c2b3a9a00002620c22c00026208000026e0b645000486052008085e0359d5088c0002b3a4acad5e0031d804000090408f151ff7d3d7800c72016455ac4849d03227e2519d9837301e15f4edaf05000565ebc0063300b5e50004a411a6d47864ebd7800c62016bca0009382355a8d3c9322119999d356c8a0009182bc4269ad81a6b884d6c1494ca800970bb71b0c2746bc50004f1d400011a813aa0e9a36cc50004d1498e9a2a30119816dc8730b196db3140013952700808c40dbfe33ce8a7460b4ced24),
  (0x2b4abb583237826c99682c4c9a27323a8,0x1b24171ab967411200046b01196194d2a00002642d78a000990800009e82000046901512b0625b300000a4b32161f1702b3ad80c8a5cd99636d2883e6f4a9d6f946c8a0009640a4010100a016677534000027426ad7940012b811bbab6000026c26b6450004aa052008080100da44bb8000013e1000045b011ae62793ad863a6f8f5b6000026c3a0b552993b3600002642e80064700800022a809e2d53824e8061dd0f4d0c0e4318d4cb66cc69847dd229),
  (0x211047e5e4936ad50e62d4578e45b910fab29,0xd6db6d985d85e6ccb6db6da8576179b33a05a05703ab3048341c0a000010560107566090d6bca00093a02e8280001052010ed6250ed237961160001390645185b85740033a8040001106013553dc9c04de4d000013a184580004dc100001370400004c205af140013081000013a81740033980400011020129b5732e89c88b55359880009f824b38000136184d80004d41931d34546023f80b73c17f5ce3e0031d1b9880009e8338000132152700808fa03b3ec4d7a2a9ef28ce980000acce8d7e28002b34100013b0674c0000551a400009e2e4c751151808f6033f48c6112b562e94713100013907670000268c26c00027c2d47ceab5d1fc9146610002724c20004dc16cde380026e0c26c0002742d47774eaaa75d14761160001361651d000cce0100004750153124685a6c226801b249bc4a5b9316db5020004ca0753d2ba060ddc754d474292900013e1a31d24546023780c5c393a143a287271),
  (0x77ded18a422ac9365d51a9d6e4f1b200502f9,0x3556c00004c840000970ba00183e00b1ca0010281638e851808140943dcd5200002932a60000525b000013c5cf6354b3f002542f5e003074017358f52ff0020302e6b1ea59d1fb0101814d5189dd6c00004d173d8d52cfc009309b282e9592dcc40004e5d388001396d8e9a88043c1b14a99199d6c0000962d86d39a6b6db7359052ce8fd808582c81d0a3010b04c4f8b5725b6db7359152ff002120b22a001090546f8b57275be57af00182200b66a6751bab600004a858e50008282c71d0a30105047733d34dce00004d19900012616c74d44020609ec03afc96e7000027326b26e638005716d8e9a8804041b2aa846d9d6c000096236381d4849ad9b0bb2d64996e440004a5b63a4a2010617b850bb1cceb6d86f5346b6d8b884824),
  (0x3dd2b47d6c99cae1f07e178f54349a308c231d36a,0x6b9ac7a97f801014058e500080a02e7b1aa5fe0040501000080a020e5fa8d0d7358f52ce8fd8080602c71d0a30100c05cf6354b3a3f60201809d0030100c0458a1e3d6091ae6b1ea5fe004010163940020080b9ec6a97f801004040002008080000252086631ec19365184ce8f0180a63092800053194e113a3c060298eb4ae80061c802c7280043e058e3a146021f027aafbf78294a5184dcf6354b3a3ff60288c24e7b1aa5afe0051194e1173d8d52ce8ffd80a22e7b1aa587e00511d73d8d52c3f0028c2f5e0030dc017358f52ff0021d02e6b1ea59d1fb010e8150ebf79bdb21cedb00000a10800043604e8018086c084dc29bda8b623adb0c91d0a3010c813669f7fbfcace5b669923a1460217026d644fca524e08e0000149318bdbc955aba463adb7abd7800c2d005cd63d4bfc0084c0b9ac7a96747ec042604d540b7f1b2db6000014475ebc00615802e6b1ea5fe0042205cd63d4b3a3f602110255b6dd5754edb63940020f02c71d0a30107810b516b32bbf3adb6e7b1aa5fe0041a05cf6354b3a3f6020d0215f7ef09296db7358f52ff0020b02e6b1ea59d1fb0105810aac6ec16173ad98ae800611802c72800412058e3a1460209027a85a5f1b235b6573d8d52cfc009082f5e003084017358f52ff0020702e6b1ea59d1fb01038149bdc772d0a4),
  (0x9c4c2bd6fe8b49887441301daae89aa0e5199,0x6b58f7780043c16be80021e0bd7800c5f005cd63d4bfc0084a02e6b1ea59d1fb0109404db15268688ac72800434100008682d5e0031740173d8d52ff0021180b9ec6a96747ec04230138b7cf246b58f7780042c1000025c2d7d00042c17af0018b600b9ac7a97f80108405cd63d4b3a3f6021080a3b4768cc9b28c26d7fd0005118494000288ca708b5ff400144556be800212080004241000083e027400c041f012d530bbd54a5184dac7bbfc002930931caa0014994e116b1eeff000a4b1c0a001496b1eef0008382c7280041c163940020e80b1c7428c041d012a66548ff673a54d63dde00105058e500083602c71d0a30106c04b24fad0c579510000292d651de0010305b1d45100832027d38586781f688e86d8e928804170194406721bbe1149d163d4bbf002526dce58a973de20c23a35f40010a100008508000413013a006020980950e0f4991a358f7780041858e5000830b1ca001044058e3a14602088093a67db6ba4d06414002042ab9ec6a970fd0081e02758586f3a4fcb58f8f800431845af3a000a4c22d79d074301497358f52e3fa01034068d8586f3a4fce8320a001045cf6354b87e8040b0153789a0d6e31166690080409013b81ed5d7dedac63ae6b1ea59d1fb0101c058e3a146020380b9ec6a96747ec0407013a006020380840cea0),
  (0x3249d0f03b0d0a25d94a6899c8cd2a6315d5c11fa,0x288b1c05000aceb57800c7f004a5b4c7dc0616a0026294561b3b66dd000c7d004e31c701859800986b87595569d66d87973f54d32c6831dfd4adab5382cbe29a799f3ad7d00042a0545a85640031d401ec147404b84906b9ec6a97f80103058e500084c0800042605abc00639802e7b1aa5fe004390173d8d52ce8fd808720283986cd81521ad63dde00108816394002110200010105d000c710058e500086e02c71d0a3010dc05190fcde5ca08446ead63dde001078173d8d52ff0021c2d7d00041e05ebc00637802e6b1ea5fe00435017358f52ce8fd8086a0282fdb39e5b41fc289b3931d5400268c6726b1eefe001345afa00083408000428400020d02c80063680200010cc04e801808660229ba936d097a96dc549c9ac7bbf8004e66d7aa0009cc2726b1eefe0013973d8d52ff0020c2c728004160400020b02d5e0031ac0173d8d52ff0021880b9ec6a96747ec0431014496a075d5fea29cdc74d7d00041204000204200010481640031a401000085e027400c042f0113fd28cb77ae78dc4d1cf6354bfc00862c7280040e0400020702d5e00319c0173d8d52ff0021680b9ec6a96747ec042d011411dccb791a605b22deb6e6b1ea59d1fb010ac058e3a146021580b9ec6a96747ec042b013a00602158084033f23360cdd9a95ed8edac7bbc0020302c7280040604000212a6c9ee5fe00406058e500085202c71d0a3010a4052fada18771ed3ce9a68eb1ca00100810856af0018c200b9ec6a97f80109c05cf6354b3a3f60213809ee1c4be320),
  (0x1926060621d96c603b815651a6b2f0c52ea09,0x330ace82d74a9d3280a0014c554818fb80c34c0047b1a290159d8ace8253629d9bd7800c9900435468a3e9674d8154e430fe896c129e00005252b2531f999d00985d5c8b2c075c64d241aef3a6bc50004e858f7354b1f8013a1a552e063ee030c5001818e380c314004c91ca69af1400136163dcd52c7e004d8400004d85cf6354b1f80136152e063ee030c3001818e380c30c005223eeb5e0a000acb1ee6a960fc00ace864b169493a355bd7800c890044dc6873636735d1e2a002688ecf2a815e9d8564e831db4e8dbd7800c83004a5bcc7dc061720026b9e834d1eadebc0064080252de63ee030b70013820d412),
  (0x649913633338e8e87c40984d718af351b0b39,0x359405470018a9c002444c780e04441880402220d87060a4349a000009908a864d6f9d0655e53c400000a4b9ec6a961f80149148d6f9d0655e7407c25e634e960ce80065b80230dd9b0ef3fb9d009d29c709df9341b740032cc01362a8824d550e88b06debc006588026d6f0c9300c5b90c7414bc0061ca002000c3940042f3d8121a0151c0061c60026abcf6048d00a8e0030e1001d16c0cc114c9a1af0a000a22c7b9aa587e00511554b818fb80c37c0060638e030df001327095eb12a5af0a000a4b1ee6a961f8014900000a4b9ec6a961f8014952e063ee030dd001818e380c37400548e12bd6254e8638140029c3caa5c0c7dc061b6003031c70186d800cc35cbc5968d58e02800558595abc0065180252da63ee030d90013650a6dc74e9aadebc0065080252de63ee030d7001495e70a807eb9),
  (0x6849cb42c130d08457551dd3a4c38270b0c19,0x684bcaf5e00337c0152de63ee0311500152dfa00c454004c752a680000278800009d0b1c1400278bd7800cdd0054b798fb80c44c0054b7e803113001387bdad9bd9840009a214b5dadc2762c52a423674d43dfaf4d6d982828f992db6db60cc3d54f2675894c8940023c21a6fd5a6b68c91031f80e04f12192818f51c08d087b0d91625b000009a2644a0011616a494dd02676cdbd7800ccb004a5bf4018808009ae4a6e8d33a32250008e29874d849ac2192818f51c08a20d30d589f65b6dbd7800cc5004a5bf40187d8009ae4a6e90b3a8818f01c08a82004529a1a02a3800c55200122263c0702260c4020113061619e4eac8),
  (0x1b0ccc85c8825474b22d0d44a33620dc6aca9,0x6b1b0ab04752258db14b04752274b154b818fb80c4c4004b0ca3495f299000cf900467986535b8c90c6b9ea5c0c7ffb813c48c90c6b9ea5c0c7ffb813a17af0019ee00b1920c9eb00001345e800009b099000cf500461aec4893b6d99a8a38234ceb38c90c6b9ea5c0c7ffb813c4f5e0033c401119ab069adb320019de0098c13da096db0d413b5aa675b0319b69a02a01eefe24b005530018b3c002450c780e047206801008e40beb667201674c03dadfd525966050ab7f5496750c740c7a8e047c1440c780e047c152e063ee03117001242a8),
  (0x908f686788afc73332772b5c949b757b8,0x340f5e00303e0054b798fb80c55400522436b61abc00607400a96dd0062a6003aabb7084edb66c800606c008708a5a5ccce82aa5bcc7dc0629e002488cdadb6c70a0012d05b600008aa020cd76d909d6c0000950894c8940022980aa3800c52c0046911975b000024c200000a62644a0011440551c006292003a967f8c2743638fc9b26cedadc1138fa53ad80001244644a00112c0521118a4b638fca314ce852e063ee0313f00116614686debc00601c00a96f31f70189e8008d930a687ab7af001805002a5bcc7dc062760024879bac7014002b2d000317580042bb5964e400300200460803137001114a40f19),
  (0xd01a468a871309d643212dd6cac5d499bf399,0x233431d031ed470292c702800524c7028005316b1ee0f000a62000014617400307e004e31c7018ba800b84018ba800c9413f66b6746db1c200c5cc0064afb5b5465b605501e99653acce7b1aa587e005116af0018390026dc6fb5b356599cf6354b0fc00a494b798fb80c5b40054b7e80316d00174bd78c274eb335e14001445530c71c062d6002c10062d60022fb5b276599ac7b83c00292c702800524e31c7018b4800b84018b48009a1e85fc3a74db6137b50f1fd696db08cc0973d80973a019000c1680130c71c062c6002c10062c6002211fa44a1cf6354ba18ffdc08cb9ec6a9747e804651e87a81c2e9d638a00119c0670552f0018af800800315f00115650df14d0a382a97031f7018ae80088818f01c08f202caaca3400009682000024b02000048501638500092c0a97031f7018ad80088818f01c08ee035594d1532f2bd7800c1180152de63ee0315900152dfa00c564004c9111754900000508400002942c7028005085ebc00608400a96f31f7018ab800a96fd0062ae002a24445d),
  (0x1406c14d453f4f3781618ce374494068d3a4a10aa,0xd82683928ec98430a391d6c00011441487b2c3e0fcc8ae2d830d03ea37b9f490dd234b6c61b80c63c005cd80e0318f00152dac86e0318f00114b6a21b80c63c004f0018084c4f2b080e90d52de63ee0318d001718e380c6340054b698fb80c6340058638e0318d0010706b5ea0008b40b1ee6a96fc008b40b42a97800c62c0040018c580093815870d435f031f43811581431ee6a97031ffb811581440c780e0456050e7b1aa5c0c7fee0456054b818fb80c6240060638e0318900122063c0702294031d8d656bd4001148163dcd52df8011481000045205cf6354b7e00452054bc00630e002000c61c00400008a3008e6ce00004c8633c0001321435f031f43811381431ee6a97031ffb811381440c780e044e050e7b1aa5c0c7fee044e054b818fb80c6140060638e0318500122063c070228402b66a9ca34440c7f80e05663350000566748c91031fe038159d440c780e044f805cd63d4b07e005516380a001545cf6354b07e00551554bc006335000800319a8004000113e010a65db19e00009a20d8a80022302c7c5aa5bf0022302a8e003181001880402274032c4ee44c39ec6a97031ffb8110810c800612400b9ec6a96fc008840b0c71c062fe002c10062fe0022c4e584ea1af818fa1c08f82863dcd52e063ff7023e0a2063c07023e0a1cf6354b818ffdc08f82a5c0c7dc062fa003031c7018be80096854d2a39ac7a961f80149058e05000a482e7b1aa587e0052419154bc00632d0008003196800422486b9aca2961f80147059405000a382aa600319580051431e038112a01a00402254028f2447027633440c7b01c0a22544b4ac80061040098638e0317700160803177001688481492),
  (0x1e8f19908c2ce9449e22a757d8d8991d1ea89,0x35b600d6defe7665b181f5fd0379953a31ee6a96fc0088c088a0663dcd52cf187f7022302d857b4a49a31ee6a96fc008840800009f0b5e280027c20663dcd52cf187f702210282bda5250734650380e05650734a30380e0565cf6354b7e0047c10c80061dc009d000180ace99cf6354b3c61fdc08f8250bf029199d30000159d8c8c00015455000047416bc50004d84d5e0030ea00431e3080e047417aa74cf634a76c00004c859866bcf1868702360d1d81d7b26039db5ea0008c82f4f5e0030e20047275c648e235e77ac14ceb35565b423b00cc7a1aa59e30fee045411cbb7e4071e6b131d18f7354b7e0044c10663dcd52cf187f702260c1efa0d19350734650701c0a62839a518380e053173d8d52df8011104640030d2004e800180a63a99cf6354b3c61fdc0888287be834650734a30380e05650734650380e05650734690701c0a221a7a000c05113f9f68ecd0a76db30ea9e46904b9ceb600008b0ea6af001863002268593a89ad2d6c000112100000a226af00186100215430945f4f9),
  (0x3935335f38aa3845438a4749275455288,0xc602c30b82b17ce8c0e8dbc89d4b023eaa61cddce8839a518701c09d086dd5f4d1835b90e72132d80000288b4331e76a97187f3023d0240b6f1724da760181a115e2be758db621746d7869a58db6ca2746d7869a7463dcd52df8011a816bc50004e8694c614d1af0a000a63a8461519180002b3a004c47dc029cc8a93ac6d78a0009a20c4397f5b6366280027236d695749d6c0054134),
  (0x3cc5a47391e1c5fe6f199e9aa68178b070a89,0x6dcd63d4b1f80131404008ed7ccf4a7632c00013104457358f52c7e004c30139ec6a963f002618094bc0063a5000910a19d4d8c9800028424b19e00009f0839ac9a963f0026080953c0063a3000a6002026f027eeccb5193000053100000a6319e00009d0839ac9a963f0027f0254f0018e84002d9800809b40bdc76e89db01a7f2a39e799c7b9aa5bf0022e80b658107357b4ec678000278839ac9a963f002790254e3286e031e9001398008099c0f86e2f12c7b9aa5bf0022c80b7ae55b75d33b00bfcfcea2a74954520e69461c0702610206e977b4d000013c400004cc135e28002660a0e69461c07027e083442ed094d106c54001144046d92a1f40ceceed5a68529d005c6c3624d06f578f15cab2c00001444331e76a97187f3022480b682a89a8db69),
  (0x1eea66660549c154de68269a031391bcfe619,0x366c0b05f3ae79f3a39ec6a96fc0088500b58f71d03c602642000026102c71d014602642653d0d62cf187f70221402673d8d52cf187f70221402385bda8c8c000159d7358f52c7e004e10139ec6a963f002708094bc0063c300080031e180040a74cb13a0d8a8002204021209b1d3b3b0db57800c6b8016cc78c203811fc05ea872900be9d18f7354b7e0047d019144515a14d6c000027c2198f3b54b8c3f9811ec05ab2cc61726b5b000009d08663ced52e30fe60479010000051100000a108cda3389db3000013304673d8d52cf187f7023b80800009aa024ec311499d36e6b1ea58fc009a602000009a60201fd9364b6c1cd6514b1f80134404aa60031d98005400080a49fb66e6ab674d800fec9025b602a8746c031fd0013776136caceb6e7b1aa5bf00236808943553b4d36198f3b54b8c3f9811ac042f6a0925b6dea6100026888cec063799),
  (0xa711732496709d3364954996157564528960d03fa,0xa4000051141cce6b1ea5ca30ffb81310507339ac7a971943fee04c416bd400114e0100001321d7af0018ff002e6b1ea58fc009882e6b1ea59d03f60262099af3c61a1c08a700b9ac7a963f0026140290f4c7999da0e67358f52e7187fdc09f098e6cdea5c7e00525b9ac7a9731fa013e11ed4f6a324d3adb5ea0008a300800009a23666bcf186870228c0297849acb2d80002284026cc78c20381142013ae260e30a7507339ec6a9728c3fee04c8507339ec6a971943fee04c84000113e0173d8d52c7e004c85cf6354b3a07ec04c84c78c2038113e0134427a24d41cce6b1ea5ca30ffb813c507339ac7a971943fee04f16bd400113a017358f52c7e004f17358f52ce81fb013c4cd79e30d0e044e804ec57c1465b41cce7b1aa5ce30ffb813475b73d8d52e63f40268976b7ebdbae9da0e69c61c070272dcc00804e4dd5bd744614e8c7b9aa5bf00225c02d78a0009d8362cc2ba0018ef002663dcd52cf187f70225c023aa529a31ee6a96fc0089500b5e28002720800009c82000027102e80063b40088a663dcd52cf187f702254025858da8c8c000159d7358f52c7e004f10139ec6a963f0027880800009e202a5e0031e980040018f4c002d42b11c44c1cd28c0e03815446bc1400159000013681d329e86b1678c3fb8112201339ec6a9678c3fb8112201287a0098ced07339ac7a9728c3fee04cc11bd7800c738017358f52c7e004cc119af3c61a1c088f00b5d4f003075319180002b3a0cd3c61a0c088d0080879ca60ce80953c133cd4e8db0d82f8d41139),
  (0x250c8475afb0e849c2b2a2dd1845a58b8e295ddda,0x680a4e023a18004e8018084900c902d580a706b5ea0008c500b1ee6a96fc008c500c50283c0060211c02cf86b5ea0008c300b1ee6a96fc008c3008000230c02e7b1aa5bf00230c020f0018084500be350734a30e0381358141cd194380e04d605cf6354b7e00460805af140013e1d7959000c8c801585339ec6a9678c3fb81182013e0539e6a0e673d8d52e5187fdc09a40a0e673d8d52e3287fdc09a40800022fc02e7b1aa58fc009a2c7050009d0800009d0b57800c8b80173d8d52c7e004d205cf6354b3a07ec04d204c78c2038117e0173d8d52c7e004ce806696ea83998e9461d4702670283998e8ca1d47026702c7b9aa5bf0022f402d63dc3c0026c2c7050009b0800009cba001915002c70500099c0b1c740518099c0998f7354b3c61fdc08bd00b1c1400266c0345b75d41cce7b1aa5ca30ffb81328141cce7b1aa5c650ffb813281000045d8058e0a001321256af001913002e7b1aa58fc009940b9ec6a96740fd80994098f18407022ec02e7b1aa58fc0099900bd19d4d41cce6b1ea5ca30ffb81318141cce6b1ea5c650ffb8131816bd4001172016b1ee1e0013c5af140013c5ebc00644400b9ac7a963f0026302e6b1ea59d03f602630266bcf18687022e402e6b1ea58fc0099700b5a115ea0e673d8d52e5187fdc09840a0e673d8d52e3287fdc09840800022dc03ac7050009a20000268b57800c8780173d8d52c7e004c205cf6354b3a07ec04c204c78c2038116e0173d8d52c7e004ca8052bb2524c1cd28c380e04fc141cd194380e04fc173d8d52df80116a016bc50004e400004e400004fc13a000c04fc1339ec6a9678c3fb8116a011c51fa4167507331d28c3a8e04f4141ccc74650ea3813d058f7354b7e0045980495d000c8580163828004f41638e80a3013d04cc7b9aa59e30fee04598058e0a001322017aad29a839a518701c09d82839a328701c09d82e7b1aa5bf0022c4020000278800009d8274001809d82673d8d52cf187f7022c402385ada83998e9461d4702720a0e663a328751c09c82c7b9aa5bf0022bc03a0000268ba001907002c7050009c82c71d014602720998f7354b3c61fdc08af00b1c140026340294e98e27683998e9c61d47026e09b37b878004e5b63a6144026e09ef04d66559d41cce6b1ea5ca30ffb81350507339ac7a971943fee04d416bd400115601a57af001903002e6b1ea58fc009a82e6b1ea59d03f6026a099af3c61a1c08ab00b9ac7a963f00262402daa6fe9baa0e663a518751c0998283998e8ca1d4702660b1ee6a96fc008a900800009b0b1c14002660b1c74051809982663dcd52cf187f7022a40248177392),
  (0x1d0b45e4d198e87e2e24a088a754ac7e092a9,0xdb6c2b2748de7a75b60f787269a150a11c424b6000014960a296b9e33adb05f57830cb661ae77e2ca9a9d8070014763d0001a4e7a3d20006f53002b7b33c08800340047510008068010004d59d38851000d0599df4bfdaac40068527011d340033bdfe0cdabef100364e0165d0052078014f2e237db3dd55a18401a000c9280152f00192d800a96746c0325b001297800c81a0012d9354fbc5defcbb6484034001923002000c964004e818064b2002000320580063d720b2a587e4d632b42034001921002a5e00325700152ce8d8064ae002297800c812001909134e5d2ffae6842a58840),
  (0x6e5f131215163ce3772e2c37382a30308,0x36db6d666693330e91cfa180a2b1db66d1f18c0f9c36508be5a3a07034160d0058680031a4adb95c5414f29a7c14c424cb804f16cf829884997009d0be0a621265c026a09ee1e9ea68bd600001361000013304ac58fe4ed8234158db3adeac1bb569a6cd9c9e979c4b6db1ec672be7675b072c39f4d6d828471212d6c31a1b8f59),
  (0x669b82825159a83c66252e86d55d654b8,0xd1738c30012215433e1a4068ca8080014902d4ca4e34b80149038f30461fd5dce96a941e84e7c02342c6626f16c5beba5ad5283d09cf8045846625aecf31002dceb1f03000fd0446d39da34f898007d82c10d8716449a2d5283d09cf804516cf848e003e411a9f0d56e565b60005da561dad3a3d86001ea0bc8003d412a6286801d913a34000b98fd24d55d244000a108f2000fe12504b21de2cad803001497496c45800a623d86001f42b600c0053104eab82bfd3a6dec3000f6103018399fd2c6d4618007908f6984826a83ceb6db0cdd6887d01ed2),
  (0x3f05430190b0683e3c239cdbef7951dd2e889,0x6cdb08593d4604f646cc2925e69f2a43a5800d17c00d11300680e01a065c06990a1c0d1e4001f7023360d7c0c003ea040850e1af898007cc08e2bc8003e604b24a35728c300125057284718009282f898007c40a210008e82ca3b6ebda6c8100091831080046c194110009182f2000f78154b9c50c004c84186c4512b94618009082b94238c0048417c4c003da058b9c68600292884002320800009e22bffe698675b68840022e0800009a25c34802996c0000254200008a820001e9021c6db7310569d5ca30c00498572847180093086c020124),
  (0x32957607f3659e3f29a37b8ef2c57,0x346b281a07b4c9a0d01c99fd46434d9ebc015a08a516fe918d234600363ba0a0ef26b6c07b6e77a01c9688b6d81466e77a01c9688e8790a81a0dc76835905e00a104adb8ed0d600f11b9ec48d66003b4c0dac9a33582f00530965067a15a5b1a175b329e40e71b3dd802b130537ad4297c223adb6215e56d007d72),
  (0x287e7270c695cc352e6434873a3a3c428,0x68429e14e06a12a58f007f824254b1e00f6813c541a10952c7803f4100003f4138b8a868a57c00ae817a0007d8283ae0f4683e084a96c78049860bc015b0304254b5e00f904f98073649a2a000012217c00ac817a0007b8277e6248b2a48f8212a5b1e012c60bc01570304254b5e00f504eb8c8fda29d008cbf2f351946dd9d14d253a08212a5af007f09f21603091a6a1bf98404c9a000009a2104254b5e00f613d575c94d4b02edd839c23479d011906d31fd2935809bb8bca761cb30aacc83f6fba011),
  (0x4d2526304c8d3324213535362e392e218,0x683e2a00026420e1e46b6cb3f7793ac01c3c2d636172cfdd24e845ec5801ce08b6e8a6845ec5801ca0ba6a8a5ecf5802588e28f6b4c0e92d008a4c8fd5b34ce8086cca34306c988ade49a0d4786b1d132f41bb2852794a55d9aef96039d0059c23eda5e9523847db4bd3a1db6680),
  (0x4f3f80a1633c363e6e173f1b389b2a298,0x6db36151c7e0d7fd4711d650040a8b5bb2c9a0000264284a80004c8400e471c781a5f1140005675f06390952fbe011a105595be387f9d1ebc015d8084b5a0553b5c23b6c1ab2a94e2af3a005e1828a7d26b6c0bcad3f963e59b745e00acc04ab195ecb331388e81730d1a2b900072c08f1a0628f343549452ce5d2b8ce800029319d0000531119d000051863aa01ee806dd0f2754925c99449),
  (0x406c9944f284314a9d4c960ba311e0cc643a9,0x6c25400026c2ca2280002330218534ea6be51831c84a97f7c02643193e0c7212a5fdf00990be0c7212a5f7c023103193e0c7212a5fdf009f0a327c18e4254bfbe0130812fb8b5a848a0001594274000278959c00a3e019820009d0a9a92e2c4e000009a2677000cb199a4d2001158103bb52d89d1f06390952fbe0114818c9f06390952fef804f1464f831c84a97f7c027209da974d3668c9f06390952fef804d1000004d130bd2c2496cce327c18e4254bfbe0139000004e542f4b09275f1500013a1a57c18e4254bef80446043b3de9a8494000298b502f4adf25a851400028880fd09d5f659c0d6fedf7c94e99b044aba543996c0aebb0077a9d6d986ef15c934ccc01667af8b2),
  (0xcc6b5e5d6f7a86886a141621383d3e818,0x28100014448a0002243a62d5c00c304190e458868bb5372493c70d852a0465dfcba8bde9850010e8606a84b73e171dda772fc586dce980d39bc3cee48ac21d18b570031842bdc03780255ae21a66430018427b8c636dacfdd06f6c46b622b57003313a40c5437c21c508d2e89ad9915ab80188a6a60807e0636e7f2b7c59b04cac882b68d8c08dfb00c10e8f00680e01aa414580d0000e9c0443c0d1c8003a5011770680003a301b851e1a1f06390952fbe011a8172000e840498),
  (0x972dbef8b4576490434549288ae4e7a98,0xd645fc00c98120f1800f505f002b18052abed1a002c02d624d2ac8bf8018f0229601801421256470018f024259a78e0ca930928000525917f0031a0452c0300298800005316470018d02522cd3c70674c8bf8018b022960180144556470018b024ca712ab14b00000525b03015b8faebceba708001445b5419473a44e96db6ea420005268bc0061409968585f690fceb6db15e734b3a472db6c159682f138d88e98b570033c138b5503407ee02483590c006582228c5ab8019608d558b95a90d5c6095638023c22280008f0b22ae006482c8e0032411ae4cf30ffdc8d5c6095638023422280008d0b22ae006382c8e0031c12d5353ed54b089a2e304ab1c01161d4c860031413a3dde027ddca662),
  (0xd07cd26351311ed0f53338ca801b9ecba8f9,0x6817701a26143034525e3801f102f8015fc025ec1b078c007bc0922800afa010c3694c8e0030b018820022e0a9311c00f6813bc8a8d92000126114b9470c00930c1e3001eb02f8015e4025e2bb4d54e51c30024431040044c154a306004885532001838080007a40820a56c4a680004b10000258ad528b0600524c8e0030501882002220ca23001e70257d6ac98ceb66470018180c410011e19446003ca056ed167365a93383f1c011a16cdaa51830025337c07003c604e96d7974fd4ec4100116160000784085acba35b23800ce81641fc00ce81186bf4d8934c181af3885595c8810015935f002b4804a96b533ce9db1718400464eac662bd67ceb20fe0065408c5e0032a059000ca8124050),
  (0x82d7394024383b3da0b0374349964b238,0x1a66c0000910b6b300511802a9c03648966db5c84ad83d804b17400a21006536b9095b31ec029270a06a319d6db31b717dfd966d9b6997f53c56ceb328ebb46b636195c811126b636356e2fc232db6c9953c9aeb94e98d7700323016370019180b5980284c012dee506b31aee0064202c5bb8019080ba005088024cbeffc4868004de1d87348d600879cd92e165c9ad801ed11b0f225c22dac6e003190162f0018c8081197b018c3270c73320632f603102d198e80bb5d00),
  (0x94a05865c6321d50c61a0cc7c581a974b6919,0x69b31aee0061300b16ee0061300b5c84ad81ec0268ba00521802d7212b607b009b0bd2136eb5c84ad81ec026420000264200ac44493ac635dc00c1e0162ddc00c1e011ae4256c0f6013c62f7cdd34d98d7700306804a01eb24b631aee0060b00b16ee0060b008d7212b607b009ccd54b7489d6c62ddc00c1201a57400a39004f7be469adb5316ee0060700800009b0ba0051b802700f5425b000025c2000014475f49e20002b8be001814025b87a24a6cec0153cae2d34eb6016e7d03b2db3053047a3059e75b63e0019e8096f08a38934d806ecc97c65b6317800ce40429774d16a9d66e95b5980289c01338751a66db5c84ad83d804985d0028940134d81b4),
  (0x8ccb103303c341a041268f9487d47a111ed99,0x34e6c2c0072827356ab801ca0b9b40039417352ab801ca0b5980298c016539d2e4f9591a740c00718272d470038c171000e305c951c00e305ccc014c200b5c30004884d4786c6eb749a06b8600096200004b100e1702fc8bf2e6c2c00770b5cd5aae00770b9b4003b85cd4aae00770b5980297401000024889d8ce070fd7119449ae67e00ea116abba0805010a31d3a0600398472d47003985c4003985c951c00e6115ccc36f9f48d3a0600388472d47003885c4003885c951c00e211e8e39d2cee4d00537fed5e3ba1168012ee728a961591cc7e7b3be3cf6c2551d6400a4f0058b570030f80484ad9b0069602a6a80d640030e8058b570030e804763099206e42800068e021095b3600d1c043621a7b20d08400042e0484001a280bf399bb46a90d08508400042a0484001a180eea934c47b91ad98d770030a807563700185402d6600a4500695ee902c8febc844),
  (0x3912c6a444ca50e8a570b924568cfa60f8aa9,0x9221e4003aa0451fad6803fa01946520a3f0d5075a3ff28e80d2b728d95234364a1d24754cb3934db9808009e2a4cc7003cc14b40a6cebbe7045a6dcc04004d1a4c6003c416916eeb5e25f463b6db0000139678cc41ecc2ed0fea3ad9b73680071c0b6b30053a802dc6ab577935a444d6ce0944dae67f007b0b71000e2816e6600a73004c9a10fd765d14316ce09451cd67f00790b73680070c0b6b300538802e65dc60ea35d1818ea14f6b3e00dac050a5b59f006d602e6d000e0814292d67c01b580b598029bc0139e6f341a853dccf8036901441ae67c01b480a14b733e00da405c4003bc14292e67c01b480a20d63be00da404d2f983121128359f006ce0288c1acf803670143e0d67c01b380a20d65c01b380a1506b3e00d9c05cd85800ed058d870031d804c75f631eb235cb51c00eb05cd5aae0075820003ac115b55035c951c00e905cd4aae0074822d21e835d03001ce0b9b0b001ce0c12a3801ce08fd5be0c90),
  (0x9fd2282954c0c075f5100ecfab789c520cc59,0x1ae8c0e0072a0273e070039501825126b99fc01fb0271000e5404e6600aa3005ae1800258957606d35cd8c2e0072602735f0b801c980c1289b9acfe00fc8139b40039301359802a840100002489201b244ba303801c8809cf81c00e44060944dcd67f007dc09c40039101399802a7c016b860009492140d4633ace7c0e0071e023609439973008b08591d4e8d673e070038d011b04a1ccb98044844bc59c24d0076e4a7f32d60094428082f676904a253733fe01196d2094466e67fc0232e9c0e0070e02da41287cdccff80465b482513733ee01196d20942a6e67fc0232e99800e1c04994201c954f4463a000fca1a31402f4743a1234000048410b79100121043412c29cc9a0b78440053163b00197402c6e0032e80750e131d7ad4b4ea1800ee8173696003ba0594c0065b00ae81100144549a0e0078c0a5e61a5a2edbccdf4230024c2ea1800ed8173696003b60594c0065900ae81100149224e1b847eef298ecd4b23002443252c8c009109cb3001d902e6aec0076408000ec810d6fdd51a3e5a00004b15479000eb818212b53ff0075c0a4a34629fbe6711),
  (0x984631761834e9f6a0d3ce6770c9041894e79,0x1a00008e82c74380182600b1b0e00609802b7a20023a0c603001ed80c20056180200008c409f1bad2ba303801d980b9b185c00ecc059187003044018a0002360ca111c00f64045bd4a9a0000268c65800026c2e940e0076202e6ca17003b10164a1c00c0f006325bf44004d86480008c8318487003d7011622a9ea7200002642e8c0e0075e02e6c617003af016461c00c0d0056f110013218a00022e0ce301c00f54047b69e193baba303801d680b9b185c00eb4063281c00eb4056f110013c6280008a823f18da6c658000268ba503801d580b9b285c00eac065181c00eac06325bf44004d19200022608f0d9f22538c0e00752029880009caa698d250f1c01394a2128cff00752022bc94ddde674946461c00c05006280008f0c600011e11f80bd35337c618e008d0c603001e580c54f460046858ec00601802c6e00300c015a9338c387004f100156600a66f8c31c01108114364dc96800009a2e940e0074602e6ca17003a30164a1c00c01006480008b0c6121c00f24045b3d81f4a666939431c01121000013974a07003a10173650b801d080ca86003a1014d250c3004484792ff2f4cec603001e280c54f460047163b0019f402c6e0033e8044c9f1863802360963f31926a6719431c01145337c618e008a2e99800e7405cd9d800e740593c0067b0082fa47912194a934600466349a300232e99800e6c05cd9d800e6c0593c006790083dfa9aa8253a4200553802a2bc3a86b9b185c00e5c04e6be17003970139b40039701359802a9401253a43a8),
  (0xd0745e3a19100542b1f0d0d4a4603454f309,0x68b0ea1ac143a8d6d9869b0369adb361ec35cc896de8e4a6d8f33b36636dda50d9f53a5b0f4900068bb0f49000dd30146861e92003445d31692900347c0500159e009583acdc42200d64003074016400acd005240abd23e2e7e28d7100df4159000c1b0059002b2c010001b1c03891f173f146b880d71000eec05cda001dd80b200183200c20a4be1664762a9236206b2005638020001ef8099054fe248f9074b2df7e20df158e87003054016361c00c150054980e007ba03080158a00cc297dd56e8380d68fd80cc610),
  (0x121f3972b9883033392630361c4e573a8,0xd03837c50eb86800023a0a8a2e364200048c1946400091834a02a54d9880009b0c900011906280008c82e98c0009b080bf97d6db8a00022e0b651900025c2564ea6b384edb384db5a8cfa60709b6b419db6374b049e3b4eb603bf369adb00fcdae25b66627a920344eb021946b3a4c0008e26c39bbe9adb6e9300022885f927e4b6d8c650f330f99),
  (0x302e1a39ac6f313032322d38392026348,0x1a002eb864864614bb7e24d4e839251a4ad9ca93dd7b4d424a7a1361c0278b6424a7a1361c027428584a4d92d00001345b000004d84e4a4c43b3b0eece9d0229d306cc057e24d361e3b89bacb613718f965d9d362600f89269b084c34809196d83dbb4a8cf4a74ed3740340c5a6e80d039c5f98c640),
  (0x4cb9c63c24cb9635aad4d5af1bd37,0x3470cd7490d0c0219ae9234608c6fdef59935b31a4006d408b1cd40924696cd8d20036604a073502491a74060681860d084c3545018d940001230612c000246083a35340d7030005115412887b1ada030005240da938184e800209be84b6c081a5dc02b7a740a83841376096b818002920d30a16b499),
  (0x7347303a2e299678e8ca4032749542438,0x6800009a234800d6c042a752a9229db03ecdfc4a2a11223a003704032c9a00619390e70690b0469359ef3ae286b3650d7c12ac30045417c1ae4abcc0115044658e7a349400011305ae300044c10f0ed5c93670000278c678000278be09561802220be0d7255e60088821dd9c48acb6dbe0d7255e6008f0b5c60008f0e8d200349011c6c99298de9db6005d839d55cb9d6c3801ba05935b6daadb4800d0c0471db3e70274b6db6b81800292db8800d04046aab74e7f58f3adb00340bb85b8f96db04455ba7387039),
  (0x265d4f626887feaa9f2c9ee864615c818,0x37b0509f00d000379014a8c00de4043c068951801bb80870550c0d0000dd40495060078a02938344a8c00dcc0430a0001e1808c34000371010000221029506007820224546ca000dbc062955801b780c2000dbc05e955801b780b5c1800278ea0451a1269a0d9860009a3380036d019a556006da021b3d222096cc30004e670006d60334aac00dac04533d22209d000af8f224d8494000288be518254f0c01445503c5986518ca1250000a4be518254f0c014900000a4c64f8254f0c014900a9d4aa64a74db250006c60244c9c89ac14b6c94001b080b4c5f2becc473a04a34800d7c04e15f1ac49a0d7060009e238800d7404d366193832),
  (0xd1752b082766587468e2f74dcea77,0xfa420002b268000bd0454d6709dba200022208c7584db564ceb6077e6d35b601f9b5c4b6d983b476a45ae53ac0c328d6dba4c0008e22cddf4d6ce930002289b18058192db631942817fd67458750d6143a8d6d9869b0369adb361ec35cc896db31ce5b11d89d036a006834e83a00),
  (0x574d5051535e5867121818121f396fb48,0xd8507dfa316b0012506fa3a60df708381808b2d44d3615b1acef37c4fbae2d84d3663f728634ffe38e9b0f1312bc60cecbf644d3610741dd28f578c9bfe58b40a105b00a3d7fbe83b3476c35b9afc5361410eba2d0a10e9e01a06701a0e781a0b06d8a1d70d000046411145c6c84000970ca320004b849406a54d9880009e32400045418a00022a0ba63000278817f2fa),
  (0xb05c366bac60cae752c0e8f64f0d8e5586f9,0x1a06306820f0d514031b280002460c25800048c102a35361250000a22aca708a9e84fc3805086538454d73d09fe700a1080000484194e1153d09f8700a50a6e1ec6a309cbc00029319d00005265184d4f427e1c0298ca309a9ae7a13fce014c49c00012e19461353d09f8700a30a36cfdfe4ea500004a85b09c827199284b0000930b6000005312928a43eceb6e12c0002442141388496db19ae34171d33b35430400922a8208012440a09c364a500004a586b8d05c68ce814928d256ce5496ebda6a1253d09b0e013c5b21253d09b0e013a14242526c96800009a2d8000026c25252621d9),
  (0x96be29383d3f3d5175414331656a4e138,0x1ad7018002b22621801fe0a6a08abb71083798f52270069e02e9c4e00d3c05d289c01a780b6212da5966d3a04e9b9248d36229efdfa764d6ad85b63aa4e696cd45dd8eeb35939d874e864509d988eb6c55b671a00c3814bcb6c6b81800292db34cb8388f75be23a002a10ae724da22c0484b8062f356e23a14af6974748d631a4006e409636507c6c7f26b1b1a4006dc084b2b01fd99c45b6c1c5cdf6bc5347a18e80c0),
  (0x8054920b03d0d4eaab3910282326525e2c329,0x6ca0f9a55b0c01445f248000a2329be0956c30051155451310c00ff81364044d4a0f9a55b0c01497c9200029329be0956c3005240000292000014305ae06000a1822621801fd02a48089bb09c8000508494456b81800282088f084a25bd6b8180029c2cab214d725f12e700a709c23e6887b3b3364292f8943805284a36cde7f814e300b66e693aa74aa14983e3c3804985b0a9ec6046529be0956c30052485260f8f0e012216c2add440dba7485260f8f0e012c5b0ae9b625f52c1b29ac11f22af11ea44e00d7405d389c01ae80ba5138035d0174227006ba02e7c4e00d7404e544e00d740474ead24596f284286a3651af8254c3004a85f04a986009782f835c953cc012f0449ee05a6aa0000498400009682d70c0012d04284a1f92a4000052654c0000a4be09530c012217c12a61802560be0d7254f3004ac11355ce00274d8580890032),
  (0x6c7c7a595c76976671265d50637e66868,0x6b6054844f81c274c4cc5201ca16f5b32da9627f0bff1ba4e13910d670edb04465bd00c6faa42a9493699ea43a064d647245f9073863688d0c5697338a2c35371a5bc4d2a366e6e38404597b7f0020a8410a53c0000a48d9b948bb3704794abfe7a518e30e863bf01a847a7848d851ff185b33482984f54c38853f5101264e1dfc1427c034000df4052a30037d010f01a2546006f6022414a381a0001bc8092a0c00f1c04958342541801e280800078a0200168c0230d12a3003750158a0001e1808634000373010000129052a0c00f04042894),
  (0xc2b16a5a871e547cc9f21af5aaad7,0x1a000004d875000013704778a9909a0d405ddb602d00564eb60629f6b6dd100004e4cb953b43275b295535b6d40ca198e64b6c000014443541432b5676d81d687d9adca9d6c1612d8fecb6d995687d9c46e9d04a724a687466d4e0013c4648a79ad7466d4e0013449727c42760000272cc0dfe9069c53ad8183d8224),
  (0x865e5b3b7c8e6482364f72414d1020278,0x344480011b062c69c0023608f559401b52d9080023208c7810566853e6420008b82759cd19b8e488e865189f44cf164d000002642c6830009908b6c98b41d2d2ac680c002a8cc10004f1149763bf3aaee7740400134435a74dbd90b7c476e640002729820009c929d316439e311d6c501efe4b69358d956e4b403dcc33f96368c98000292dc5d6805d7e14423a06aa13928d6fa22c6ccca1cfe6bd938c18e8586865852c68a591463c),
  (0x118ac783c108b476524d9897b095a295148e9,0x1ad8357dd35b03e28e097adb32e84f2e64ce6d8474c2368eb4e82b97a03408149b0c81a047afacaa77c83468518a231ab412cb310d00001158163460011581138ffb7c097381b911a028a5266c1d4a66d22dafa268558d03000a231100044e069493b74d7f8b918d9d9e9f8a3260000a4c64c6b1800526420008940c64c0001461232b049758c5b5434c796043a549080022303193000050846476b51317eeff189e74549222000884080000531372a763ab015b1485d1f1d6cc456d1c0047c131a54cd0939fa96ad8b663460011d0583905fbcf6e496bf97605d1),
  (0x4f856ad4b38c339cf9638435eb507,0x3452c8a3266800001361d400004dc125eaa642341a9abbb6c05b50c09d6c0c60bd748000139185ca9e0813a1d329adb6a0623066b6c000014443453b3109db608da20a3aa0a75b022375e4b6d995c1481f167412a51a9a2329b718004f1192304eb6329b718004d125ca2449c00004e5b3012aee7899),
  (0x32413f2330748fd9638e696c805b56288,0xd636cf1a87c935b6c60c30d885265b6c61d030d8852674007956868714643cab468000024a0b1a18004941262ac11268558d03000a23208002460d293986b9dab294f000029329b1b8600149984001210653c0000a3092b7695c10b4eaa2410004b8495384dbf8052a489840012a194f00002988c98ca0f0b28e743125b438009309e0b450abce5b67480002442224ba4e5609ec23a2500004b1931b18004b12709ae25da5b308002488c98ca0e6e85e6610004a52cc38ea1aa111d0909b3848),
  (0x5cce4577696973becdfbb50edbac7,0x68024a8e7db3b360c951d47674f9300012c417816d35b6d800004911d4477b096336d0914d9c1d9d28a09c946b00002460b294d5b9f69ac00009083ab000004d84a128f64b6e480004b859a6b8d0e928cec0ec9d2418e9d6c66c8afcbbca65b19b512fcbbca6740afdf2c93583642bf2e305966186db3173329d636471e3e8),
  (0x3258a08e3a2c513224343222558dcc498,0xdb1a4683c64674946e220008a83ca938753632c00013c46e42000898319600009d0a32298eb400004d11b888002220800009b09db4e849cdb619c94ddbc6758d8ced5bd35b7110004584511331258db26acd1044e9b1d17fa6b1b31c327ac9636ce4a66ebb3a02cc0e86be0c00048c131403303a34caf930001210448080116813eb765e12c9a000013217c0c0004c85f2600025c22404008ac0af34bd7c4a5b2a06b46332fd8fb39),
  (0xaf6f7fa25255861b7de64537445621318,0x34000046e058d180046e0400008ce020003948045c946be0600027434a00001194041c94d157ccc0004d844c080118c04fcfd835497c06000292f99800099089810023080a99fb06e8f9980009e20d09c9d25b6800002688c52acbbe59d98f8180009cba7038001393bfc0e2efa74514166c64c0001445500001330494a5315d2a3260000a48000052400004c4100000a62c6818005310000028c2a2ba5d000013e16c143cdd6d8db21d8b1e49d6c00004d8428775adcc80004c84cc9962c66274050ed35b683258b1809),
  (0xc58db4242c373b2134343d52325e5e838,0x1a0000258a1153d09e1c025c308a98d7a13db804b8433e02f4d0000124400004a858d0c00254214364dc94a508a9e84f0e012618454c6bd09edc024c226ac416e4eb62b5af469b161e279269b06586ad4132c6c31dda563a953ac566168d36c2bc3ba624d63038efd82b2db18994c1ccbc74fbb000d1d0042d3aaa481a188140ebb406870800e5e01349e39dd7481a1c20039680528f9f7c1f906990aa41400072b00985fe60822217310),
  (0x67405150eb1c2545755c9233423e10308,0x6d93060013929100ff4a64ff11d0c1fe87bcf08844d6c30618cb15b85640316c30e80c658adc2b2018c1cf1c01d1021cf0c01d102973c7007440a1cf1c01d102f44fc3a2a0220d01e4a0d1140392868000011e11d5275a34000008d0c9cf1c01c9025802a449a1140004585518eeca840651400044840000292c681800524a35d95080ce80f5578e1752d9a14581053044be7606b3997f8d8e11d0b0d2508a194ba8),
  (0x3030c58fcb242e3b3f21363a361c4b588,0x1b1de09be70d3a4a228307351a4a14f8c38700970a50a635f1876e012e1000012c493cd934d6000049100002542c6860012a1010d49025b250a7c61c380498528531af8c3b70093080000949353f0e7275b05277a359b2ac61b24d636c8b0be44e65b36c4bbb49511ea75819f2d1ad860c55b69126b61862bc9bb165b0c14353409b4e805c946b1a0c00278ea0d0174d0d930600134464764ec92),
  (0x1b91c7f0d29b8d655c168ad0e7d2392c9e779,0x35b0bae2e3baa96f5b1d065f4f21f8b9db05c77be00a122349e00012994f000094cd000094c2780004a67000100c044c08020280a3597fe0e52d11458b30a00010040531a9429f1870e0128810000252084a14f8c38700970a9f08010f811a8534a80001278125250a7c61c3804a8400021f02608095a930ca69429f187c38053194d28531af8c3edc029892853e30e1c024d02000014953e308700874099cff7349d3603c307c96c4f5948c99d30000247024a14f8c387009220f0be52599b4a14f8c387009140b664f5947e19d029f0801088119751a000024102c18342ad3400004bc16c03b27f89692853e50e1c025a09b136f5840459),
  (0x9aeccc727b58226e5526655f2e3a346f8,0x1b19600009982628000124811628000429012666c658000262080000988309ca3e00014281000002720b28000427014ba5467800027c3aab1a03000aa25270040142100000a0c0a9a9346c678000274200000140816aed7613a467800026c229380200a22d5daeb276000014936d984b06d4767401874fac680c002b3a000083a02144e1f276cc00000a382a5819be13a360f12ea6b426f96c00050c16c159fc2ea13947c00028208692d9bea4ec02496337b3a000012e106e6a68546532c3a8d5258d03000a480000142152c3a8d),
  (0x2991c9654272911aac562b54d2420180cc6c9,0x1b35ade6ea6b2e25aeadc5c47adbf90feffd3c8e9b24d1403050ac3aa2d6c337989070eda710571d8e22d84aa976e1126476100010fc043d0a0e00fe100059cc008c91f6e643594201001f430800087a024dee170983791a00002442f8300012218c00043b01036770b84c1bc9a0000258be0c0004b18c0004390103568cc0115544524435117a93438049184000437012c3a963e700f031dbe0c0004a410f8c149e1c02529762fb0dd961714612887007cc1f10e00f98c00043301105443803e6110a00f982221c01f296b624cb6ee2623425c3003908057036f050872870071f00e20a1836100010b40440080217809f70d5858400042b0110020085a02b8),
  (0x5c1fa08f2865d9966d4818990a64f0b8cc7d9,0x1a00003f2052a0c00fc8143d4987008290080007d700dc1b4a1215e1001f702000104e0126c3286800022c21f0c00044e05f04ab0c011381445ea4d0e01298184000412804da1946800022420000112814a80c01128143e30527870094408000411804bbfd69a00008e21f0c00044605f04ab0c011181445ea4d0e01278184000410804b05202254800024d0337c380009340ca00009340be0c00049a061000103e01000081f0084a800c0159d000b4980108d06436cfc12ac30047c14a80c011f05098c1eae1c024b0202c99272fa9d03c2003d604000206c02b1ede8681117a93438048e060f8f0001238158f6f469283e0c00048a04cb8657e49b193e1e000278c64f831bec0027884a000090c0a7b0d50f265a0000268b1a0c0026883e0c00048204b76957b854c64f8780009cc64f831bec0027205c88284092f3a0afe6621b269282500004ac14ef08c56cba5a000014c41280002520ae327ff8bcf9),
  (0x6477b5a2766c767e1b1a152a1b2774608,0x34042bd613afb15b82ce3d1423494042b41a33b2d35fce8709031c26800009e308b00009e202e04a069f000382c55ad2b890a115b46500159683044a1c8a29be0a3ebac72b161c081c11281b3395b342664a24a658740b88262f44c180eac08dc592134660cdf2bbb8f985c95d664eb8ac2c0c8d2e4c6d391b4e4e0451063b5168746b000687e001a7800d0a700a7003407300687c80b300d0000df70052a1801d7403740a180d1b0a970c00eb601b2054dc0),
  (0x4d3db585f98ea2456eab27cdd12b7,0x1ad81956146b64a380010b045e1d74d0a81e21b3424a92f80c0005241410d9a127400c36189994a380010304c070a1bd43cfa73a003350d006a66a3405e1434d0f80c00051154030d97c25f418000a4806d050fef99d00161afe80cb4d824ab90be85e9d82b5e41aaeff3a01a655068099065c90),
  (0xcbb7557770938d2c3e372234922d373b8,0x347c16d350013c56d050013c4000047c12da0a0026a0ad40fad7c0c0004d100001345a5b450011d0400002660854dbfc9df3300013907d84eaa94ce8128000232096d050013e182d01f4d00000278ada28008b8207e4e792d000004d1000045412da0a0026c25ff6beeb38c7c26d3500139981002260a1677288ade9d182aea3824d6db0355d7224ccb6c0164c6aa314e8019e8e9a2a0f2f483525b34ae0a80292d7c2695cd500524299e906a4e80d5b85a8cb010b4b3c5b654e800010f0405850),
  (0x2b3254394667423d433038435488e0c38,0x68008b8da24d6a055712aacb40000144480a59bf433a6920ab00da3ab73adb0a9377c6c9cba96d894f00002924a62e23acd5b9d6c0f960b51191bcb61dc40d69814a23a00110808a66e48034104f386a40340348279c3520340549d31222de220682828496fb474d9a751068000100c04a1498558aa89b2055b0bb8868000100404000111812da280088c08000118810a0cf046c0c2f9e4468f818000990928b68a0022102715a16f39599947046dff44),
  (0x40e2c54b6edcae5ed1a2e307d1317,0xd0a353d0d014ad1119ae48d00b6850012615988cd724d05400001221164e338b2a48b6850012c44ee3de7fd3ac07bc8ceba1d4b30523233ae8753a013b434b646803188c9124d013b64e315b2d006ec1ccbee998ff2dbd31e74da50340fda50681c75fa1a0061171b448),
  (0x1a0f85c371c8f04c3f5824e06c46ab58b07b9,0x1ad86aa39db0a5b60daec19f83b7ceb05a2152c91ad8357f3bd05935b30708c79c9a5b6c2658ba5999d3a11aef2406ac296dbaa474a40d6390aaa00f48162dcd42be803d204f788553fba8220de50000f3815b54003ce047cbd08e8cda8a21b180004685f1c00046858e42aa803ca058b7350afa00f28127790ecac62050e23418b7350afa00f1815b54003c6042568b6dcd7ee9d8a44913418e42aa803c2040003c2045b414004f1596c88e61f4ae7f6dac58b7350afa00ff0756d5000ff04000013442f9d387180bba1073689a285c54d09712f15c4a78ce58000266080251e2232e15c2eb2c4),
  (0x360ecee33174683c321b0f8422925115145a9,0x36480004a84e9280012a107613d3550254141406c952509c8000524000005315141406c9d054b116e4e64c96dc224b34d2260008b0ce260008b0ca260008b0ce11b0004586220008b0b6260008b09e9eaa31ca5a1ac0f46b30498063649acc60b7349f596d8c28d4f2a52ad3ac3c5a50d7ca0b00746b600004a84179be849adb55a899763a7132db84e400029284e4000288883b26438d4a6938680012c583551cf5bd2),
  (0x312e1c06c40170d6df8128138311990c98719,0x36cd062800e92ce0589240cb9d5314007282a298d52d0931c62293ffc71602d770c4480d5a9acf001c60adb40038c1316a6a12638c4527ff8e24056db862240d16da001c208000e1040dc31120d16a6b3c00770a98a003b846bc2c0990d05c28007509e4340d42548d05aa2cf001cc295e099b85adc9a0aa98a00388400071098d52d0931c62293ffc77c08aebfb8f10f08ad4d67800ec40000292b6d000ec4c5a9a8498e31149ffe3ba04358dfe5cafaf31d60a6b968498e31149ffe391483dd033e439ea62d8296f6a12638c4527ff8e9509ee819f21cf531d0ca4be13640685f8d13f5e40d0eed63389c4acc41a48a3a4555206736a21ae5000045c101dda5c5bf6e77b88),
  (0xe0e6e4607b1a1e496d3b39191c8533368,0x3473d6a6b3f0020e0800041858f5350931c62293ffc70c09c6f33cc93455cf5a9acfc00810800041416394b424c7188a4fff1c10217639f0b2a4b9eb5359f8010304000218b1ea6a12638c4527ff8ef042a7d3aee69d364100020208c3551a3ddd2d99d15a9acfc00870851bb067b5f373a0735068c473a1a000040848916ec848d67416a6b3f00218892f2d3a7b26b01cb6c23870d2c6144db08e1c34e832a83488af434cc7a9a8498e31149ffe3884a222ebc91a04a7c4763593580b840540ad2),
  (0x2f1b815e7d65424066414d358f4bbcdf8,0x4644cd9bcf89d00eaa1a31ea6a12638c4527ff8ef81507b8448d39514001dd02937c33e8193494000013a14500076c09f0805a28a5b00000a63a0ab9e0589109179db03ad1c204e57447603ad1b8dd18a84746ca62800ef4046b84071c072db0524152b0ddc08e800008620ff38ef6e9342b6df7af26e5163553424c7188a47ffc84948b6df7af26e7445d14000724084d506b9eb5359f8010b05cf5a9acfc008708000e3810b6e9e4869cf5a9acfc00850800042416394b424c7188a4fff1c50278b6e9e48),
  (0x7446a8f3b36c085a298c46e38292120d8cae9,0x3400011904000111817428001190400021b020003a301298a00396804e36508a96c6a12638c4527fff22103cb27454b6350931c62293fff910810001d08082954d0aba140008a8327454b6350931c62293fff91f058e52d0931c62293ffc73e0307280042e04f1011f549000044c19422a5b1a8498e31149fffc8e82c82968498e31149ffe39d018080042a04f5586632742a3e0a5b5c7b0026420f0a2225d014000a4800005240001190400004f163d4d424c7188a4fff1cc80a85e14444e8053ead32c856ea68b853a127454b6350931c62293fff913058e52d0931c62293ffc726030728004160501aa6e9a128454b6350931c62293fff911059052d0931c62293ffc722030100082409ca019b24b493a2a5b1a8498e31149fffc8f0b1ca5a12638c4527ff8e3c060e500081c08467ecf2645929f71853aca000101810c2286a2e8296c6a12638c4527fff224204228d08ba0a5b1a8498e31149fffc8e27c14b6bbd8011c4c3417d342280008a328358b5450931c62293fff91449b682fa),
  (0x288c66b2117f2041cc8b1f991238613687d3c8b9a,0x68000e90400070300adb4003a410000e9a0119541aa62800e7056a6b3c007382000380804a62800e96013093686be340004885d183d4cf50024424ac6a968498e31149ffe3bf015a9acf001ca0adb400394131aa5a12638c4527ff8e9201708351a246be2b6d50012c5d183d6a6b3fc00962b6850012c61173d6a6b3fc00962a62800e3058d52d0931c62293ffc77a0200038c1316a6a12638c4527ff8e8e013170df64d935f1a000248ba307a99ea004910000248c22e7a99ea004916354b424c7188a4fff1dd80ad4d67800e1056da001c2098d52d0931c62293ffc745008c9df2e774be2b6d5001297460f5a9acff00252b68500129845cf5a9acff00252a62800ee16354b424c7188a4fff1dc808000ee1316a6a12638c4527ff8e8601989cc17421a7453140075080007509132a634064683d4cd001cc2b535fe003985bc1506b6a4d2a298a00388400038843927a43769cba149296c6a12638c4523bffe5260ea494b6350931c62291dfff2925a9acf001d8adb4003b17a92c5fc00ec44b75f702bdc23a0b5359e003915b6800722143b299dfce11454cd001d24d5d0c612b57cc758d52d0931c62293ffc756026354b424c7188a4fff1cd402c6c280d6354b424c7188a4fff1d4808e8efa06b1aa5a12638c4527ff8e9c07e14c6a968498e31149ffe398804f92484641b62942800043a0400074a0253140072f00b8c8d8cb9290),
  (0x8a586b44524f373848475279555a3fc68,0x6b600000134400004f14c36c850b17700a3b6c068f3176da53707b0e33847400204204cfd9555c680313404cfd79a903e53134c03a4d4b281849d52a2d808f315806ee8d322e3a06ead64af5483405c528b7e1e435807c8c7eee13222235809b2c929694d4626862a09abc8419254b945b3650080029255565b1385c4890e71d6cd82b487421a55139716db0d00be9b36d434665ce3ba28702a8815660354c5001d60ad4d67800eb040007050094c5001d3c02759540),
  (0x2c333c444144a95d292f384f5a554a908,0x34002e3dfc934600ab97fe996c00d94b3d95b14e8b8140040412c2a869800010e10e30aa34d800010a1074bbd34e786000531d45b4a0020c29834a8020c22f491f25a1d40c000a2212d09d58659d81d18dab4e80356fb48b2c60a6a6d9b9a69d73f00020e0b8a010541a1d0c0008282034b280e48687430002060822ca039235b012b2a51f9fdfd64d6c119600009e31960000990a37844c442d2),
  (0xedb2766a8958a38d3a9d6aab94a97,0x1a2da280089c0800010b810bf368896c516d940044a042313b96d88d4e8b68a002230203bd969a035335ca802210218bd305894d6d940047c1299e982c4e80037b0d34006af4c14254af4c142745c0a002070258650d05b42800950a9410ca3401720a0024c21ae1f3a6802e414004884b116cf25a000043c12ad12546aed959bb5926cea45dac934c53a00f3185e8),
  (0x110ac623a5188c609859425c95693180a6aa9,0x34c612628d66099ae5e9acc6488dd092d98c1dc951f8d660e50064480231ca00c89004a72800e9bcfe66d90680ad8280d01c8ed84640d5b4a00204808905214a00c83004bca3cb3520d73d80011081085b855c0a002038085d7fe99ddc184435cf600047c1000047c1000046a056d140046a0570280080a022da71aee5e6d0511a2da28008cc0b9e300026c2ca000080602115c569744c116ebb550389a000023102e7ada3a002642b68280099096d2800802025b414004f856d05001350569e928b6f17f96a8915b45001178173c60004f1000013c7400010f81000009d08000099822cf894225a14b727163a011abe784989e8a915efda3546bb8f87c5b2250237c740b69400432045b414004e85eb486bdc71cab6ee44),
  (0x430d48c531b94cd8247e1b212330e0a06c399,0x1498c980002920a9814009e2a555d86dcce835e87ed8534b31b1c96617c194879d60000471044bd9331ac9ad80c4cd9cad4b60000464131321f190b4e8316a7a12638c4527ff8ef04986b2818a2c6908b9ec6a968498e31149fffe4884845cf6354b424c7188a4ffff2420854aa692800025889008012e12e4269d689c5cf6354b424c7188a4ffff248a1173d8d54d0931c62293fffc9508ab6d0d9276366962c66ace81251468c617163a68cc6a2fce7925b198a8ffb721d9),
  (0xf11d16c71e2257c60378c07e3a3a654be6c9,0xd069409d0539400712029a141a1214c5a9e8498e31149ffe38701151a14340000227025302801138162d4f424c7188a4fff1c28091a1468ca28a1e07529268990000990ab301001330456d716d5c74a64000278800005254c01400a4cc04004c41299ae2dab8e9d6c9808009f0b65ed3911572d94c0a00474102c5c77d66ac8423a01be8ad06c9a007ba565b6193cb56e42c39e4e111c1b68840022a0ea52e42cba473f11ca29e8898e31149ffe3a2059353d1131c62293ffc7440b24a7a22638c4527ff8e8816414f444c7188a4fff1d102065d8e1e4ce85300a004d85945f4491664d541530280132146e5bc4613172),
  (0x62e0dc0e5b6f273e9516ab9a44942951b8819,0x6c6740001444a9cf5358b424c7188a4fffc80c0894c568ab1a335328500292530050029273d8d52d0931c62293fff201025300500298ad4d601e0053100000a082a600a0052c149642e8e7b1aa5a12638c4527ffe43c1298028014456a6b00f0028889a92573d4d62d0931c62293fff21a0800002925b40a0029200000a38213f7f7509280005316a5b4a002160ca708b9ec6a968498e31149ffff94614a708b9ec6a968498e31149ffff945058561528c26e7a96c6a12638c4527fffe5114a708b9ea5b1a8498e31149ffff9444e7b1aa5a12638c4527ffe42416800005084a600a0050c1a14edcd8496a6b14f002925a9ac03c00a4800020e0ca708b9ec6a968498e31149ffff94c529c22e7b16a6a12638c4527fffe5041529da3bacce7b1aa5a12638c4527ffe4141335a4337acc302990a64e839ea6b168498e31149fff90104b681400511541315cf6354b424c7188a4fffc87096a6b00f00292a600a0052467046e99800021421885b1eb9ec6a968498e31149fff906169a80b413996d2800810851a82fb13ae7cda85a92638c4527ffe43139f16a16a498e31149fff90c400cd5cf6354b424c7188a4fffc822d2ccdefd),
  (0x1108c5c54208cc563426255e37d51fd1fbfd9,0x3401d20a8d005ae069a000bf2e2097c03000159d008266394cedb1a79a1b9c486a5ce98e28f66dce876b504800d0aefcf89a400d00201551c1b0402200d0a5a12638c4527fe33fc014e2f62d5f12880694c5001db80b70500067e802638c4527e20ba007481449ed88e3b149220358b5350931c62293ffc76a026354b424c7188a4fff1da8094b424c7188a4ffc67d8020082d8010d8d24c5132952e881a5850a72800ecc071055c783266ac85bec1f01083439ec6a968498e31149fff9048139ea6b168498e31149fff9048162d4f424c7188a4fff1d8809cf6354b424c7188a4fffc85e026a3c19335642df60f808434000081c096d280081c08a72800ebc0400021680cb3ce7b4d8a7184272e0a11a0e7b1aa5a12638c4527ffe40a04e7a9ac5a12638c4527ffe40a058b53d0931c62293ffc75a0273d8d52d0931c62293fff21580c856070a1ead7a6a6e0e6384),
  (0x1a1c266e9069663e307554323b2a363e8,0x6802961a1e2871a0528348a685400001361000025608f106c75497c0600029200000990800012904a08363ba0000013c40000938207c4b992deb304e28100268cdbea8d09676601b2678022469d65006cd20b4d000013210d942000990824356b897c03000159d008fd3ce6ce80db6defc4d3b663815f4f368e7404c7ada24d366061b321acb6c611668c230169),
  (0x515a0bba50a62360fdc344cb5e417,0xd3301cf774d3256000004a841f11304b6f4d5221f5461733b605199dfcb47a76c00000a486677f046e9d6db6621d79ab76cb6db6db664bf7e4677a759800d546b6d8426791a6b6db365588ccf12d835012aeafe99cc02ff782aba9d0aa033403409b9ec5901a034a9ccce95c81a098668037be0620),
  (0x92104a63859c1c806208894de711d8d872309,0x8494000292f9460d7256fd4014900000a4c64f835c95bf500524000004f1502db08c83c79d00121401d0bc01166ccc42333dfc35450931d0003df9ad91a4d8494000288be51835c95bf5005115407dab30853f9e50928000525f28c1ae4adfa8029200001498c9f06b92b7ea00a4814aab30853f9e7405aa36989dcf88b6d80002321490947a55efd31d07868295a286340264a006940c8040095829b42a680264a0068c0c8040094836303eb6d6d522ada8ee4ec614e4a8e4cb3b198f925472119d6c045402528),
  (0x3e7f2e343a232e3a45529f65aea05af68,0x1b30cd6c7d30fc6cd264100272dcc02004e461562ab072e9d6c19e1ba2d35b30c1f62d44b6cc0f509ef9919d0362fa01a0a6eabc6406833a9ccd4abc81a0f96b04778f16620df141d817d5da9df6dc436300008e82f8e00023a083989478b7a104ab6c4681a845026251e2de8412adb1340133500341019804009f0a722d49d50f02bea163a299a801bf033008013a1a6116a4ea87815f50b1d1d0011948c5177a0ec509d13509280005117ca306b92b7ea00a22a8000009909e237a837df38e6ac8d7e2),
  (0x131a142159232080975c3a1b2546372f8,0x682c0d008383402c342281af1a000025c2d7940012e103cd00542e5549099d1badaa6bca00091086ad400dd04f10ac75b6bc2800292000025887ad400db04d3538b6275b30f5a801b209a6005a64b6cc0e51492fb99d037751a02941dd4d30000004d841f596b455820e892544eb0720847bd9),
  (0x9a58393230341a2a5d522933423d272e8,0x94d8000159d000000a6295a801a640214e922261488000564d02413322a6736027a07d5a333a00453f2e44968028cf5754ce00968cf45fece827651a02506beba680266a0068900a19d1b1c4b460000009a212a47fa99b81a6c9194e9b07bb87b524d6d98c196194bd0cb6cc62898652f433a0cec3740340cdd564c80),
  (0xd16f5d5c3a84474789483e1a1420662d8,0x1a600001445882d400dac05ae4c17b801ea0b6dcd020792de3c71c0000292d82f59d3e78c24af7123ad99826416369042278f2e2d998ca420b1b482113c7971d001986d3d71e434095a801b3020003660480cc369eb8f234006b11984225c2226802bd9ac5c4ad3c6295a801ad0200035a0742ec7cdc4b9ab9a89a39e710ca106b7db8e895a801a9402581a010b06803868c5072c6800009082e798001210415329a0025184d5a),
  (0x89ca8eaea3acbc4d73474f813bb0f8b48,0xd00035d01000345806a14000db2011cca06a56a006b602d7257a801f30200068900a56a006d7009663f41a0d7257a801f1020001f10250a61b5fa0486808ad7257a801ef020001ef02000088c08c6b619191a0256a006aa0200004b84000d540482db4dbb729340aa56a006cf00800023e08001b3c0216c9f9c44fca56a006a20200004984000d4404000029207e9f93bdd9c4755004748167b113d845498c9800029200d2354d181a150c7401a0bb6b51a7fb316db03b4923e62f260131d04ad400d86010001b0c021f75d513a4680053f934b43e4d3a028001445b07b92b1ea00a22a81b23fe6c481a022e80a000525b07b92b1ea00a480000525f06b92b1ea00a482436f2448fc6b31d3d5882d400db405ae4c17b801ee0cdb180cac7dd6c62),
  (0x5f1910289aa9c4f64f319b4fe7e391d88a8e9,0xd363a6850c5009a29840009a2bcce5d2e9371ab748c9430b624bc3948a25d1bcdb3b6a1875b000045842062e58475f23523e00f89adaa0000890818240464aa119868ed8842dc6939358f72968498e31149ffff949952716b1ee52d0931c62293ffff292006e0970e1c272b705e5fa30eb6d8c15bb55be33faada04b7830b6db61a2462e262afdc3c9bd0771850e837fa7bb237aea57b10d18d92dc4aca178d1601e9d11acc36ccb69d3b205aa1555ee7c4d6db36db70d4e5d787d3ee8b11c51085eb6cdb6de977da74d540abfe4784c30e61b69ae16e100e3acc4e16dcf943a18e31149f88b4c004011770023006c20a3c0b740a51c0352b50035f010003468052b50036d804a780),
  (0x377030382a448be853994a9a5550aed08,0x6b1aa228284a12d8e5373d0acc500a48a725152019d6dd763f1132c608aeca7abca9d01802b2483450a0e33e4949ba434000088c0b9e85314022302053e4949ba46873d0a18a013705c514b424c7188a4ffc63408011a3002320690612726854a51c9b8d13c626822a4b9e850628052400000a309446e344f189a08eaa0148ec0f5ead50c5b6c0000292cc9840009f09d2a7b168111e4ba8eb6db091b6f3a16084928b6d85fd4f03c5e717a9c755361d342862804c8530800132146a475b800d89662a4c64c000149361d342862804f14c20004f152923adc006c4b31),
  (0x3c3542401c2ba14e30403434421b1d228,0x1a181e67c76be3a582919f1daf8e9d6db05bcf8ed7a74b6d98a367c76bd3a74c32ca34cad86d77a6aae12635cf4254b31c62292fffe4c84c1f16ec4b00000a4989714752459d19f78193232ccdb66efec68c829d36c2abce2e24d36c58ec6c6b2db6db21bb5afa5da74033a86b60cea35b0da334),
  (0x3f8324604b57832088342a8a80b097268ada04d2a,0xa4000052528b1ae7a12a598e31149fffe4a861490000a4800004f1133525cc274cc3704a78b2db6d9ac7450b524c7188a4fffc80a02dac7c54b424c7188a4fffc80a02e4ea7a433269d9200012c40133e8249ad8c6b1d142d4931c62293fff200809ac7c54b424c7188a4fffc80202a4a22638c4527fe3330193b2b636d96305b4d3e7353a019c2746b303edc9be926b6db1ac7450b524c7188a4fffc864099b31d52dc65b6db1ac7450b524c7188a4fffc85c09a918ea96e33a3851041aa1a62c5ac73d0b524c7188a4fffe44a040d769a3650000484184b000090820000446041b982824d8ce8000298c24a0001461d594000110810b719e2996ca309b1ae7a12a598e31149ffff942184e51635cf4254b31c62293ffff288ca708b1ae7a12a598e31149ffff942194e11635cf4254b31c62293ffff288c5ac73d0b524c7188a4fffe47c10a1c96c26a738d2800029309d22c6b9e84a96638c4527fffe5265bb30055eb9),
  (0x4d455d309971a526bc5e968b24f552713cc79,0x1b6c6a567401070400020e080dcedded6885218e9cf635285abfc020a0b9e85628041411ac7b94b424c7188a4fffc84e02923afe325235b1a959d0040c173d8d4a16aff00818218d4ace8021280bd189c2ec7c9a7ab1a959d004041000080821ac73d0b524c7188a4fffc84602e0e58dc8d007622d69428d639e85a92638c4526fffe5110000870b9e856280438430000842024f9c74a4ab768c7300008508daae957587c97a6a3a6352b3a008308000418436cfe8bf33ed598b680004085cf42b14020421800041b01555c9390c43bb94731b031c62293f100080080235d001d0d1564982fae876e3b7a1239f85ad25040cf648ec099d4671c0c6483054ec740c6a56740104c05ef06b358f72968498e31149fff9044040008fc801d14e1a628c6a56740103c0418e31149f88fb80108d51a9458d73d0952cc7188a4ffff2420994415f8fa6ab2400025c28ca6d639e85a92638c4527fffc99081803a992),
  (0x210a4604c3b8dcb6341b101cf2abddfd89a09,0x1b36182d6b21caadce98cc4676534c67a9a2ee6b2011000ace876d44c2766c0638c4527e2029001092a0a5cce950c6688c4e12a48c808800524ca688c4e13a366f224f62658dbb5caf94734e94286e0ae5210d06b1a959d0040605cf635285abfc0203020c6a5674010d4060ef716c590da573d8d4a16aff008040b9e85628040204358f72968498e31149fff90cc0509a9537a1af235cf428c500930c22e7b1a942d5ff8049858d4ace8021e0800043c10d639e85a92638c4527ffe43101495a9537a1af2422c6a5633a00aa338b9ec6a50b57fe012219458d4af3a00910e8000434173d0ac5008682000010bc04a816a258dba22d6d8d4ace802160b9ec6a50b57f8042c1013803e8376f1862a400012474000092308b1a95e7401245cf635285abfc02120b9e85628042410d63dca5a12638c4527ffe42b011b9d2e095396a31),
  (0x44964a65d27228b10c09a2dbf1f1c0c8b4389,0x34d80638c4527e2051001128dc390ba03c9ad8db36e159896b63e9222d9e833b91024b9e854e639b607347e52783cea594771d6c3531a02ed14bf31135988458d4ad9d004d1353b3616d3501462db3662edd7c7611e86df519c0a002050328140040a0630280081409008008140ae05001028116595454246044d00f1a6c510004c416460d4ad9d004c4111418f34d8a20009f0b2306a56ce8027c2000027c308b1a95b3a009f083ba541ac8a5633a00acb2011000aca116352b19d005674000c8a0131c62293f101d80085268dde815365769e09d8364529b85676d8888002b2d0914a56e19deb06b887033a9),
  (0x4c2f68c6ddc999623b5ee92d3c303b298,0x1a32488004916b97fc2599e48f9be8674b1439e8518a012681322925a3400002520c22c6a579d004a410e7a146280496051f4486364d2116352b33a00a63a800019cc02638c4527e20690013287d1218d96f42146352b33a00a22a08000511228a00ce20187803267f3a76c428c6a5667401495040002927c12eb280873adb60002063001101eae5ca96c6042cfa1e90b9d0a928000027a0a2981d484b108b1a9599d005318458d4acce80292422c6a56ce802760a0e31f75eb3a02fa2b4132c31986c5b069d29d182fa2aff32c6030d8b60cf853a0684e6c48),
  (0x129e05e936dc285c65180fcdca8130e8aaa19,0x35b008f6759b5908b1a95b3a0099a0291a65489399840bc88d6758e7c10a754025e0b9e8518a012f041b609a68640440028422a4a52d0931c62293ff182600801044800d293609ac1d4428c50090e02ca08800531a0800121c0549450c7188a4ffc608802cd2ac6527400020ffe12ccd92440024e09390245ccf54e8c0010719896db1a72048b8b929d15252116352b674013d81313b2a92000014c59011000a4908b1a95b3a009e40a89d9745425a95adb6d8cd166871275953248800488486ae235b4a6e7a1598a014931cf9a14ea804b12a5ae7e09),
  (0x2aa34543d1d9c0de38129a8c25533495a4609,0x1a54c330020b100165350ad867510a314025780d0400095e02d3e545ee8c300ddab5b66b1b46c8dd289db6614e15222233a332116352b6740139404d6db675b5908b1a95b3a009c6027672002733322479cbfc674714243a9a30618e31149f8827c005a88756f58d9914500613802cf239f7663600104d8008b420713aab25064088004d701442362d6e53635cf845285abffc02924a6c6b9f08a50b57ff805312116352b6740135404c74ca1a275b4a6c6b9f08a50b57ff80511108b1a95b3a009a602937bc0e92db0c8110009a20211f503899),
  (0x3c8e464d72e3b5fc63d85a95257c5d1d8,0xdb60dace6eb7cb9dbd6c8458d4ad9d004c6804d56b19f3201e76db0285d912b80311d641100093e02f8284c6b8a485f850e7a146280484804c99a000026a0800004ce0400004fa05902200133810e7a1462804838049b590088005711a800189e0098e31149f88314004ca19ab3a600002b3a39e8518a0120601052d0931c62293ff189a008010618008a473b8ce9a146280480804b5d3b1277ace7a1462804bf010a5a12638c4527fe3124010020bf001147cf766cd2100025e80a571ed89d2ac8044002b2422c6a56ce8027c80a4e8ddee875c3df276000013474c92200122c04875c21d2672649100091202e26f05733a012a14),
  (0x40a716f9094f46a59a8b1589b5c74a3dad089,0x1a5302852d0931c62293ff18f600ae6a0d000010a20114942cc7188a4ffc63c802a0b3d0d6c6200090c0b2306a579d00486046142d0299202af091ad73e2855ca012081645cf835285abff009040b9e8518a012081845cf635285abff009040873d0a314024ac0292bc9f54ec9aab6310004bc16460d4af3a00978200004bc18458d4af3a0097820000092900935518ea5d2a4000052654c0000a4b5cf8a1572804b41645cf835285abff009682e7a1462804b41845cf635285abff0096821cf428c50092700a6951dae4ff4eb5cf8a1572804ac1645cf835285abff009582e7a1462804ac1845cf635285abff00958204cbf8f62e7e506b22958ce802b2c8044002b2422c6a5633a00acea14a00c6d0040018da0098e31149f8838c0040100fc0024a1434030aa9d88fac0a4a16638c4527fe31ac0152d0931c62293ff18d60080107080087d1deccc82a8639bd6212ad0fe3327ee3a8ed8da3bac79faee6edc65473d0aa6280551d57525845cf635285abff00908308b1a95e7401210464088004cc804d0fa3bd9990470c654639f042abaa0159640220015963d40000132e0132ab44446363c04a39918352bce802542d8d355687564c7d989476e116352b19d00565b20d6452b674013260140d5a1d40fefdd951f5b6222000aa308b9ec6a50b57fe012218458d4af3a00910aa055a1d3f7d89b251),
  (0x7075cd54cdca4a57595b626d6f6e38418,0x680000254220168417d643941ce269a8000093081122bc33ff68cff48b7a8458d73d4b424c7188a4ffff2442110cfff9fc4be26791d6388bef045957df12fa3da3adb422c6b9ea5a12638c4527fff9244343dbafc8bd9b69a8b62db422c6b9ea5a12638c4527fff92962807b75f917b36d3516c74091f189ddb2721388d6044e0f5af52e53e11489aca84233ed00e211c3ad62c0eabf33d96516b860a0da3ad9b01b853690c1f75b18ed16db6d9095b9af97cc94837edbbc742968498e31149ff8c830056f00685250b31c62293ff190200a6e01a000063f802b01a04294018fa00bc0),
  (0x16891311b26b5efc7781118949e37958b8469,0xd01ceda8b44b92a2d06ce8214a00cb700400196e0080102240020960d0682928598e31149ff8cb50054b424c7188a4ffc65a802638c4527e204380042b2937590d32b8a1a2ed008868e468e7b1a942d47f804885cf635285a8ff0092821874e726c75374c4d211635cf52d0931c62293fffc96308b58f7212a598e31149fffe4b10149444c7188a4ffc6578030afef5846ed8f6a8a488000121074039b212d4ed770038e845ac7b90952cc7188a4ffff25239ec6a50b51fe012e1132e4a7a964881e0ce3ac0e6eb3981928444680277a0e18535fda89a1573d8d4a16a3fc0244222a902cbaace379c716600000a4836e39cfc2e9aaf4891d6c0149f39df8b7e44b48b6613589a7dd7fc32c9b9ac74e501d661d1846088),
  (0x8e6d957e4d6e2c3ecb546e2f301e24288,0x1a114000025608a8212638c4527fe319012e68000094826a218a00cd9004ddaba224000acb68040014454400024e086fa011b98a4a16638c4527fe33540102b2c484e8a8000099081ce224ea920000278ba24800149051c449dd183844ea12db31b17452d2ef674c65250b31c62293ff199600a968498e31149ff8ccb00410ea682a218a00cc90043cafd6500800292a200012c476a71b393a36c1b897e4b360c25d1b9674024228d601d6114d66058bd5a),
  (0x2b31647aa6cfce788851724f394342838,0xd360c3bb9e9a6cc17e69d92db3622a50066a02e709f68d59d1282988498e31149ff8ccc0500a6a34c8220012c4150424c7188a4ffc6620264b686024d6c845ac7b90952cc7188a4ffff2488394a00cbc062afc295665b20e6b1f14254b31c62293fffc948454a00cb405cb5409425d4e8150424c7188a4ffc65602636b5746825150424c7188a4ffc652026ff2e13b26800004f100db3a4b734b6db437294019280c4d33eb79eef9db6619cc8f78a6fe3c23a6604204d43ca4d6d82ebd0a87c50e5b662897a150f8a1ce8d145410931c62293ff18d808fab6be8),
  (0x51af5687374a5a492b2c4d4e587e54558,0x3594e2920800247020ed9a00002642000013505d14800132124100048a0435eaa66099008800565a1d4d5ddba29000268eb0394a00c26016ab6a2593b6cc149515de6754a48200096821aa94dd460e52803068066a3086b400000a2205ac616138143e2e2967460a23d124b0000139330a1f10c433ae8a40009b09940b50a6aa074d20004c843ac60ed52474490002921d3480013c45b944b13a074d20004d16b12b2825800009cb660c52aef6119),
  (0x1892458348a54a202a160ed0187178f06c2a9,0x511d0953c142700000a4b0a188ee713a6c311dcf259998a149564b3a554a423363dc84a96638c4527fff927060e6b1f34254b31c62293fffc92e021de99549000005185d124000a4908cd8f7212a598e31149fffe4941839ac7cd0952cc7188a4ffff24a808a3d32e84a423363dc84a96638c4527fff923060e6b1f34254b31c62293fffc926023c550d7ac1b93ec13a0655b4b7b3b6cc4bfce1738a7464044002888a8c92200122c05a1edea53839ac7c50952cc7188a4ffffca4a53845ac7b90952cc7188a4ffffca4907358f9a12a598e31149fffe489011ada4964e99838281612db1b53d14a651d9cc65aef99fc2a74242803628),
  (0x1b8771c06a120381e46634e5d34ec42059364031a,0x343b925ba200db7065901f5d8921db6145bbac31f83179ca24b56792c3a2968498e31149ff8c2b80153c01a2928598e31149ff8c2a801b8068214a00c298014cc06800030a2005606832052968498e31149ff8c278015834000040b80442940184d002b0d32088004af017852f0542940184b002000c2580100208e800431b07358f8a12a598e31149fffe4ad012116b1ee4254b31c62293fffc95a0308b58f7212a598e31149fffe49a04a4a16638c4527fe30920054b424c7188a4ffc61240098e31149f882360010cd2a28ac808800511192440025580c8800092c0a24a00c238019ed29c22d63dc84a96638c4527fffe52529c22d63dc84a96638c4527fffe50c194e0e6b1f14254b31c62293ffff292423363dc84a96638c4527fff92481839ac7cd0952cc7188a4ffff254808a4a26638c4527fe308a0064fa0bba8114649100094e032200024702d52aa23a94e116b1ee4254b31c62293ffff29c2423363dc84a96638c4527fff92281839ac7cd0952cc7188a4ffff25280876a983b494a708b58f7212a598e31149ffff94a12119b1ee4254b31c62293fffc90c0c1cd63e684a96638c4527fff928c046b69e193a3d58618c1fa),
  (0x863d0b2351c964e666188fca06f1692070e89,0x1b28c2695f850051861250000a30ca708a57e140146165018e31149f887c4004169519a80002b309ca295bc2802b3a128c2895f850050850a280005084879175b9bd0e40067500ccda0f849d66c18ffbb08ced833b7368a86a75b3d4390019bc032276a75eb300000a221c800cda013563c5276d8c7a94019ac02d30e30a6d9d666092cbf096cdb25ea2cc1a729d0543a0018208d313f5aa4b5e14001490e80067094313f5ba00321bca92db7a2ad5b10c4ea519db61ebd9ad5ae9db614942cc7188a4ffc617400a968498e31149ff8c2e80102ab0210b29),
  (0x201d194685f431e0b71a4794a4b4dc7cd0649,0x6d83602f117ae208e835e140014f0497c519000c0c047466a0000acc2728a56f0a00ace8000014c43900182a00a0594b09140002b3a00000511029fc7bb0214a00c49801000624c0098e31149f8882400429a5ca4eca309a57e14014218494000284329c2295f85005084940638c4527e22070010675466a0000acc2728a56f0a00ace84a30a257e14014c50a2800053121e463ec2450000ace84a30a257e14014450a280005113da0fb89d8d8320fe8e19d7b9ac8ca7052d0931c62293ffff29c3abdcd64e5182968498e31149ffff94e100cedb6b6000014474152424c7188a4ffc6028026cb033113b00000a482463d5e7675aacc946a15a00c6816a940180200bc30b26896f7359194e0a5a12638c4527fffe524f735939460a5a12638c4527fffe524d83090e6519d6cd87a94019f402d4fffa1032db66c390019ec02c513a37e59),
  (0x42a245c8363d0862323eb1e56291d31ea6399,0xd2a6b1ee0f000a10b5e14001421122c0d6d440000a4b1b47a141ea014c52d5b9be27404f7434332a9212638c4527fe30cc015b9ac3bec773b19d000051184e514afc280288aaca6287a940186200c12d2a33a0000a4c2728a57e14014900000a4ca708a57e14014900000a108000050410f528030bc01a25a5d6d83372c97d6db436b878f934900000a3087a940185200c4dc92989d946134afc280288c24a0001446538452bf0a00a22a806f1f528c26d63dc95ffd00526126b1ee5f000a4ca708b58f7257ff401496b1ee0f000a481511cc274005f51125b606828907c58ceca309a57e14014461250000a2329c2295f850051154036a3a9461373d8d4a16afff00a4c24e7b1a852fa8052653845cf635285abffc0292e7b1a8507a805240ab0b693adb066330b7292),
  (0x3e0285ac93835c670809010ced760811f3162c465876b,0x3dcd64e1192968498e31149ffff9445ee6b2309c94b424c7188a4ffffca22f735939460a5a12638c4527fffe50c1685490931c62293ff18b200a8d568492692000014105af0a000a486200315c0180abe541315ee6b25184d4942cc7188a4ffffca7c0bdcd64e1192968498e31149ffff94f817b9ac94e115250b31c62293ffff29f02f735939460a5a12638c4527fffe53e04c7028005310173d8d4283d402988090a500635c0080031ae004c7188a4fc449a002008352001d02065a12d946134afc280298c24a00014c6538452bf0a00a63ab9ec6a141ea014a10d5280314c017135d3a94613635cf4a16afff00a230931ae7a14bea01446538458d73d285abffc0288b1ae7a141ea014474000028c21c800c5100685510ee265184dac7b92bffa00a4c24d63dcbe0014994e116b1ee4affe80292d63dc1e0014973d8d4283d4028421ea500627802c550b58275b7b9ac9ca3052d0931c62293ffff29882a48498e31149ff8c4d004fc5f43325b7b9ac9ca3052d0931c62293ffff288e82a48498e31149ff8c4b004d227e07d9e7b1a8507a805240dd15f970d3af735928c26a4a16638c4527fffe52205ee6b2708c94b424c7188a4ffffca440bdcd64a708a928598e31149ffff948817b9ac9ca3052d0931c62293ffff29102e6b1e8507a805230139ec6a141ea0148c048528031920040018c9002638c4527e223f00100419b000aa01aaf735928c26a4a16638c4527fffe521017b9ac9c23252d0931c62293ffff29080bdcd64a708a928598e31149ffff948405ee6b2728c14b424c7188a4ffffca4202e6b1e8507a8051e058e05000a3c0b9ec6a141ea01478100000a3c0a928598e31149ff8c6380152d0931c62293ff18c7002638c4527e20cc80040111e80084851c89d946134afc280288c24a0001446538452bf0a00a22ab1c0a0014304c50d5280310c0179d28c26d7a57f540149849af5a000a4ca708b5e95fd500525af0a000a4b58f70780050416bc2800282087a940188200b4f2d746b1ee0f000a70ead78500053843d4a00c3f0064e155a6b1ee0f000a50800005116bc280029421ea50061e802748cf692c7028005184000028c20d7393c9),
  (0x13cab1fcd1198e631ceb5494355d475ee6b51b23a,0x367100539a0053ce500068c7188a4fc41cb00098e31149f889bc004ce3fd000d01200a0089b4004010724002a3fd001a000a01c004c7188a4fc41c700098e31149f889ac00553982400d3a0571014f300a951ad5ac80350a50061b00a50b578030d8040018de0090a50063c400963fa8e26900d0006190080031b4014ae8018640200063bc00a852f69b7901a8528030b805285abc0185c02000c6b0048528031da005b98a1ed651103414b424c7188a4ffc634802942d5e00c2a014ae8018540252d0931c62293ff18eb002351a9fe77b4e620d042940184c02a5a12638c4527fe319c010006130094942cc7188a4ffc63a4008ce66124e8682ea21a0a5a12638c4527fe3194014a16af0061100a57400c22012968498e31149ff8c7380126e58ac8604a02e23410a50060f00a968498e31149ff8c6300400183c025250b31c62293ff18e50025049ed7b75f63c3226ca309a57e14014461250000a2329c2295f85005115696c519000c1a0162003184012c17d056935db58377f984aa762946136392bf5a00a4c24c72a800526538458e4afd680292c7028005258e05000a30b58f7078005184000029209d000c16017200317c01638140028480b1c0a0014ec0528b2738e1400a55d467a3a31c0a0014216b1ee0f000a10b8a3a00182402e40062e802c702800507014915fe3822c3c177681d17b9ac946135250b31c62293ffff28280bdcd64e1192968498e31149ffff941405ee6b2538454942cc7188a4ffffca0a027358f4283d4029b809cf6350a0f500a6e02000014dc050a50063740080031ba004c7188a4fc44a6002d0568e4e78526eafc061f1),
  (0x576d727d747a717fe9736f7076757f818,0x685a1b1620bac3c5c07788d009149d4546025c63ae420f04268006509282a0f05e406be0caf185ad5300764028e712146ea2e42132ca1f4c0690dc5effb740f3fc4e9eace1deb1949e65d118069cae2869a0573876329728bc48aa27e9ec1935df243ad5625124b4dc95e957d163130e0450b7b25052d6700292cf64a0a5ace005310f8c6c70ffaa633e499c23451c3ac07368cc2d40d660dbb925cee70b60a8a268bba38dc92b9edfb6e90eb306d197859fd0cc73311e624e16607b93d70a86eb59c0578c969ea43acd8db0232f56d91d9dd8746c6184d6db1b0552a2ee870340772772d26285b6c6d83e8d828c3056ca2797e94018e1),
  (0x3637353f35202937408a504377474f558,0x1a0540c362db99524ea2e1b84ba9d005c25c411696804b58521507079d768ac8baec88e82b80a0682824e048341fa64d622148688a0baf0cf514e46ca0000970be540004b842c571606542089a002527616fd649a6cc5a139ce862e3622947a904000ac83402f96e365e9a6c53886868675bd06a24891d000092c7017e4f8e145b6003fb6cb619ebf80951),
  (0x95d43c51494c333e33303d42472735388,0x1aab600002460cdf05b2cc004e84b6c7d2b8d2a4000052654c0000a4b67c16c66002420800009b0a6ab4995ada9d6c1695951b12f2d6daa1474e9b7968e688ec0d904bfdc19da50c76c12b0455dd8317a4c740dfe58ff3d268035d00465789e54ad00465789e75b29842b43234d8427f93388149a661b3401134f8b966c196cba7dd7bd211d0001c7fa1ac00f8e113a48d6c01207817764),
  (0x3530948c402c2c1e3a3529283c462d6d8,0x6c0414ab327667452a8a912253750f82d8660026c2f82d866002660a4a1abea900001447400000990800009882362c03276db3332c68310f675806141284b00c52e9af6741636b4d6cc020e065c44b0d2464a1b67326ec8d88629d603a61ab4d6db007c83ad392db6db361f4947993675b38a3a2151ad9f05b198009283ca93c08ac24),
  (0x47484643222249486d4a34cc346c32318,0x681501b8955757e622a49c2b5e8ec5656b31d00091bf8cc65a0988f68a3f3b3d77dea8e80982961a009850c69d1480013c4d438a3343a6900026881ed8aba69000272149980022580dab33ba01ae3000449010c2a6aa4a03d42ddd466d753000526336ba9800298c66f835cb65fc00531029216eeeb604a40402896df05b06600292cdb9095544ccceb0109004c125e8092aa5c759),
  (0x23375c5d82454d74566f67756d4b51458,0x34079514068240a31550340d16c3000f0e0116df9aa120d06140003c2804578a36ac86800008840ad86001e0c02282431e0691a00a2961459e771e4d000ca12bf65250491174d080015c4351a14f906ec59e898e8015986d241741b5bb8a3d342000565d59455ff651dd539c75c180026c21b4905d06d95028eba7080014441500cf82fbd5b2198ba9080014903e723cda32822c6a3a000fdae2914fe5aa8b6c07da386dc86a7620a3a000228df8a9c7c44),
  (0x6b6f5054678e826d5c605e64141813198,0xd61b3e36cf438674441dacc8185b6c0b16941a9a0bd677b5d488287581ed5240f5d19b91c435b0164aba2771316212235b6ca1271474c22f221bc19626b6e32c000132108c87bb439b9811f9a7345adb000013c41b975be3687ffb004fa78ed9a31dcd874ad7bdae1f70b4085c5f995c51957ea0c65c51875b07466622701cbb2acc4d135b0f926824fcffa3340b9e2db09d699b542e09c501cdbbf1d5800d16c00d2c01a08700),
  (0x8d7fd237492a2f44317a7a522b3d45318,0xd000025c2f8300012e10c88c0022502954a687c06000288aa0000446044a688aa9af831a36001496340c002926346001108131a060014c4c34ec0c2741b340c366f89600008e820428e6b86740086cc992c1e20a1feab3a191180045c149851a4bca03e2d74d9c00009e33100013a16c0d212be44a70000268cc40004d85b0d92aca1399c00004e4053bfc0479fa75b1e3f32126b6d8d3e3c7b86cb6db6cce5a55d81f33ac323c73b324),
  (0x953a68624e3c3e64522e3a39433a494b8,0x1b6c00002442634060015930c35a4b9120e53110d692e4426b0c74631a18004910f1557f8183fcb631a18004a4502aaff0307f9d0000022a088e2c53b234c0fadb53bc7e934d82ee8bf3d6df2f8060002b3a06cc791722cb11db06ca7197dfff0f538c7402389dc2c8d007adb53956693405dd17e7115e5a07cb31e45c641446465f871333ab31d0c68c002290290a18688a191180044e04f98),
  (0xf8c85e202a9487c4b259711ee45e44126c99,0x34055aba6b60e6fc09d25b3148fc09d27537ed0034b8015880977dfe25a401a5c00abc04cfbfc4b4806801bb7c5ca51101a00d268f1823f6d51034023149428983f4710681614598ad6084741d258868515e2800022902c0663370c77af80c9688d0000048c163430009182000025a080002270203319b863bd7c064b44d1f018000a22aa951020044a0591e2ce9cd921f216f35e2f80c000524000029200000a30b1a060014614408011181a40f1674e6c90f90b79af1d04ac68180050848a88a86f924d6ec7f30085b6c681800531d18d0c0024c254d10071e53341699dcb1d7061),
  (0x82b5d4460edb1038d3e6a78a95307,0x61b0a7574741036e741bb468d2c9a185fcdab749296db316330a37ac39ce860d7465d3268615326d533152d899768b9f5ae741c340128a35b12b949094535b36508002789b2840013a11b212c6b5b000009a20000136105b43209db6d87724f3f1d9d6c0deae6d35808885e12d984d5483ac9),
  (0x35aba505b369306879280686e72309705a309,0x6c82000918224e1800246082954d561130000a10929d244000a2200004841a5262023eb6704001496c233b2000a62d9c100053135d29e3000526610004b85b382000a308db5364c275b39840012a163abc2b9896d800009308000053104a99d42674cc000091081e14424b3046427171b6764d09002488939a32004910f09f3258984001291d2138b76b3a0169468e551474cfb74d04a000027420000266092233864ba4e1000298eaa2924a8ed7b3a74c00005644eddaf3a405392ed78d37a9d6c18eca9fb2),
  (0xdb9e655d5f605b656713161713171d6c8,0xd424e7b1b7c00278c24e7b1b7c002742d8847ed66344fe03089df45a0000268800009b0b613963f475dacb9222e7f8ec25dcb8cc682b4c465396f0874615bc4b09e114db6773e89a6c2e52ba8a542d8ee13ff8b62698a3feb4f4904a0a403c74d86f0061c1c8ff1c253a268d883d474c534bc9146618f8b6c34b9ad98ba9c8045b910210e9600d1dc03436c0680c0d074c1b30a130d890002310318500023102a2838),
  (0x1a8e472350f8887076915ccc06a1d9005c4c9,0x680406e3645193404edf903d62a5a0062e40f262b9969671dd86308e81eb4a0d028ca7434450414465692340000970c2380004b8409f11e8b64d8c25373d8dff000a23184e4e7b1bfe0014461130000a22a812a97800c18158d55e825f4a3094dcf6354bffc00a4c613939ec6a97ff801498454b30c00a4a960180149052c030029880030205467353e3357ce8194bc006782325e45b8e396db84700009620c40b4c8050023a00192f22b9edcb6c10139a9f065be740a8c37c8c8d25e56c493fdf32bca4),
  (0x1d898b43b1d8fcba5a3b1f0f0a29e1188a2b9,0xd51cac0d36f0c7510514600d00061e02a5e0030f010c034640030d0136c068d8006160263c0df146400309012c1a00010d046c003070128450d004552f0018280ac572da34052c0c009708003030151afb6724d01500002542a5e0030101156e5f132a4a96060049840019f0226742fb6a9d7c4a000288ba307b1a7e0014455074bf207adf4a537c54be8c00a4ca6e8c1ec6a97ff8014994d4bc0c00a4ca708b9ec6a97ff801490a55f903d6fa74db019d8851ff7b72db03759094c5f6488e8010c0d848),
  (0x171719637f8e1b3882673a3140343c3d8,0x6815e0d04261a4a078d9400012c612c00025881d3a9a0119600009f0a32c00013505661ee6a3252f06004e851929783002660a95139509d039651a0095cab3bb169a014b018013c4a580c009d0a93c309096800009a2000013612ff868c99d808c9d9df647a7400be2a5c8c9a0061ab4edc5d4e54855a76e2ea73a00317fbe3ed549a000d88189733f2),
  (0x573f6139523a3d4d2d3ebe653d4138138,0x1a00000484132b7e04739934150a7b65b6d8295254b00c00a48a36d96db60a7403d021d7174e5b6d999815a020918a388e862a823262fb49a1b16b6999958f2d8db0e55a3793f94208e835337dc3234d429c128186ea4d1193e0d77e0009a3193e0d7297fb00268859ada843345ca72a580c009c89bc4d4dd24b73a02a703a83e48e4d6076aaa665ec4116272fce8f89afce83c0),
  (0x90c17ac60b5d36bd4ddb47aecdaa7,0x1a000000a10bb938613b06e55bc0633ad80dd62416b6c074b120b75b6c15223e6b6db0a488f9ba0000111049f546b66094b1bf8e9ad9852c06004f128bc32cc96cc6800009a20ff86b059d9835cecf0fd953ad803f2b098c9ad81e2e9e6070d2d98532e9e6070d3a0dc54340c515b8a8),
  (0x2b9fd8f6f209906a3e1891f0830340b8f62f9,0xd0f835de0008f409a16331bca000011d8149f06bbe00092c0ba853670000274319e00009d087c1aef00047204000049205c3ddd4e51a3e0d77f8002b319a80002b33a464f835dfe000ace80001238193e0d77c00123810a5803002a424a058b2249f5982a588d062f4cecc14b00600564a364ceedf74e600b26469baa76c0226c991bd9e9d0000012d05e6aa4b4a62838aa776a8cdf06baf80029880000526337c1aebe000a30c66f835d7c0014106337c1ae52efb00282088cdf06baf80028a09ad404dd256c1b8acba8cdf06baf800298b60e5a02309d1b0cd224cea842a5806005084000002942ee4e424e8d838d8909a),
  (0x274d4e75488e72a853363f333c3c35398,0xd0fc14e781a0d760007fa026ceca0db1400003fb0138d17434000119041aec000fe404e186dc91a019422acbcaa344c9a014b01801321296030027c2a574a2e8de96800009e2000013a11a121dc2d5f309140002b2f9460d71f8002b3a03ec634b80704c239b33600d613b0460264c7400bdef24eda4d0031ab2fdcb55e54cab2fdcb55e740062f7bc93ae93400361c8267d1c84640207415823a3e145785bcc90),
  (0x827777725e7b7c4f5d5b585c5c1418148,0x336000009909a70948641f394bbc253b1d703000524012794ee7837ddabdb63a3000004d10812d201378c2779648b000004e46a025a4026f184ef2c91d6d4a0e4da9f043c7b4b07135b6a000026c20a92873e322d8143916c00002888d34be514beffb0c5e63589743437edc37d6fc52d1d6d9825b63f7df6751ee8b16cc05fe3b14263b2f4218d1d6c08310ea508228e2b244d6c1842388b6bd7913cc162db6065f7c92ba0fa8e420d1d0e00d05f00d0780),
  (0x220a0605c1f1f91c57262acc6a086184aa669,0x6800170e0084eb1a068052758d06803daf9b04868117e005c0802b430c0f646805297fb845cf49a000000136100032c8042ad3ab253f96b80c00159d12bc00b7b00438dc2fc3e7e23eb01511ca7493ec0ea04c7600d89937592f53c546742080139280100272055082004e5108ecc1b0f788e9ae0c00135054501f1480764d8c98000288aa4bcad98600099821b6fe4562ad28c98000292000014900000a62000014a16b818002942d98600098822957f22b1569d0d9860009f09762f8ab6279666d9ab70b9233bb8684475b1b30c0013612e9021f1fbf2),
  (0x606a664b65495647478378413d414ef78,0xa4878800784095d571ac3739d0a87c0c0004f415611ad089dcb6000014931a229b149f1ff611d6d50c456fdb09f7c45d080002922e39a7eaee9a6c31d6c317c05943e165316db6c1ba340dbc4c0bc2a3a00000f3043efec92358941cad4e19429326b000009e207c0c0004e85af540a57b52c0000268b4000004d855d82b5bc879cc0e8992080bf17ceb1834e211d5029358c1ac90418a3ee5b6db0794e4e0512f308cdf80171200c9f80171200c5f80171200c1f801712008b7e005c4802662234),
  (0x655e3961393d3f59342e1f5094abdb6d8,0x680aa96018014e138e1b16e2ca9252c6003fe042782e07fe9d06a1c25c33d696850100028892d437a9d869e735d6716c190223ad806b7c1bfba72d804b916d2f35c23a014b1800f981186c5a6b2d1a268c1f916913a086ea8fe74001928692280000f58168a62f468000049c16b86000938200003d20459677926855ae06000a221e2001e7020000265030556feb532f80c000525f06b87800292202001e502f81800098c0bdd6f1bc20d3a1507c0c0004c205aefcd448b52),
  (0x6f8282142d4957403b68a26b4e4f93d18,0x1adb0e6abe948d58a3cdcee5692135b6db069387f589374ce622fa8f42a42db6d8748270feb126e99cc45f51e854876c0034a20146f001a00289e00774053c00d00144d0023c0a6e02ac01a3200512c0096601a3200512400a60343c14002f5401000609009470340000f34054b1800f3404002f4c01000607008e0d02960c008f83e2800185a00861a0151060047410da35468054418011b046e2ab4d035c0c001445518aa58c0078a02b10d9d625ae52c1b00292a580600524a58060050410000f0c0542faf75b19),
  (0x3432223555232f649ced4151bc41676e8,0x1ad985b11dcb25b3328623b964eb631eb69acc32281eef12cc52430008cb29288394ceb03d4b50d6c061a4ec91af8180009d0d2807931d0f349b19300005115495f33000136107ca58e98c31e519300005240000292000014c5f018000a62f9980009908522963a630c79d18960d38dab79116db30992456b8073b5cc69388000a30b66e9c0e0004e5f030001391aa098939eb88b5bd40cc46a8dc5c9ad800009a2c2ca1e2508cc508b6e64000272c25c102e9bf397d31),
  (0x544a2e4437293733293b2d74972a341f8,0x6836244001445eaa6a924ec48800292a1367fc33a03535bf42d6800001444ecf4d24e0256d97f48da9d01baf9809682afb1f21c959d82dc1b2142522ddb0d7f29d000008c8208151aca1140a054d566200027c24e00004c846c88e1aa4cc40004e85b122000a493800013c4a488e1bac243967096cd82956eff0ce83dfd74),
  (0x1795074371986c726a582d6387f4e96ca6489,0xd06a51194c25ad800001444660a3fc733b3609441b1a8b4e8c0c18e3f6a32d8045caea4a53a0d9a8347c28e803a5b21a285000011e811e375ec5170e468000090c0be0c000486040000476040f42807b8202268abe03000144452c5a22008e4098b10ada71e2198318b6244001496be113a000a486c4880028c31010046e05b122000a082d737da4f48f93d54742a362440014211ed9efb2166319e5152422d110046604000029421cc14d7098db6c5c75b1b221bb889e45b1d00716d81737ff1987615c1e91d0033df642cb76b4a2),
  (0xb0a6d45b769ea6a54a9295d0142f7,0xdb000025a0811525486059d62447a7097480001396d8dda29b3dbb3a90400127045e0734d62530c0024a08bb11df2259a94c300091825957609cce30361bfe27c9ba74946e05f4d9a00009e2323a23bda4b6680002688cd2aec1259c00004e5b05bfe4095ea75898fcde49ac4bb4957596db06c36d7992d14eb60d861546b3603ecddb4),
  (0x4e451c25303f23383b3621386ca3694e8,0x34184c01004d16d7a47ad84c01004e695e91ee80054a69b01f8c6b600894e5d02764a0008b0b4a154698314ae8d660edff296b64d66c1f38fd226a580319a06bc9dce848ef7434e145a758d1b237952080024502e288e53ac68d9349400004e852080024302000026a08dcb7d697a96e4100048204d2a58cc52e686e76d8d0c6cc6933613411),
  (0x713a5b4dc88c8a1b2c666437422a33488,0xcd9b3004013216db064b67179b88d6280a431916863a66000009a216e11bf499cb0c08e627ad5bcb13063ae306b96c4abfc0116816106b96c4abf8021180984c90e4549ad3835cb6255fe008ac0b075a5eb52adae5a706b96c4abfc0114816c2954bd6a55b5ceb450b8d6ce514579cd6f5000004e84000013304da2a32300005674000026c2336a77636ce2a7fa0a4e9b000009e22fd8359a029cc304edb01048564d9d0c0645012a40212d4),
  (0x4570ce847b7440723575986c5d815b708,0x6c5000115405e142636480008a60200008a6032285a75366080026e0c8200092c0ce2880026e0a4f280024b02e52892da8cd400015475500000294212bcd3ad3898cd4000159d0000028c26a609fd2333f224000567400000a108609fd1ab399b63ed0f4c85fd3f224000565a000005110827f39cce601a1e980d8a75500000990800009682115093ad25494674000149000013c400004ac10a2849d693a0000134400004a410b008d2e65b4e2880027212e97c3e0329d6ca200092826c9f500049417296d55a69b000004e8425897c5b292f58000026c2000005312f5b45e19),
  (0x5e7071595b65a1c86b796d18121822248,0x341211e6602402ece98dd084d6d813e749debbbdb7a445ca10c2db0ca319d277aeef6de911728430e804379ce9f84c41d44744340b8557da0e335f7355084680046ab63e6abcf2782e8c6135505c92af0035848b42f5bb26f9d27615640a285498ce80002920b9255e00690946217add937ce93b0ab205143a03b21a7a9e207de3487146070b60d58a3aedc24035f98ccb8acb82429b009f10cdbe0eb7746c9f729a1d13300d1e0341b70340781560d5c141bb0),
  (0x170e45c5c2d1fad4a747920e08e202fd32459,0xd6c0220fa44b6db0a9ec26f2b3a0061542a286804a80c011081498678e2468022800011f043f9a308c9a0000009f092a0300474116aeb50d29466a0000acece919255e0600a90ce9193e0d72d8957ff802a420b96001ab033a46495781802ac2a39c555565873ad82e6957801a90319a80002a42a48788e5870c0475b073946895781802b8a519becbbff03c98ec0b3a77a87b7b2ba8ed823350000565190f1079b65308d271c0801399c502004e401a04d87065a423a4a03e836c6b6749b192558180278c64f835cb6255ff802788137adba06dcfcb400004d17c1ae5b0fc004d1015982ad1bdae23b0147aaa2a0722831),
  (0x6729394b36341b2c7185563d193348378,0x1b1aaa5400600aa2454951dd3655dad0d9bd3b0686ed686cda9db6035598f12f617c23ac07cc7307f99660a463983fcce81c228d0ca4cd05f4d0000026429500600990a4467b4968552a003005514c02004f1524951dd96752a003005652ed7ef60e99c80c376bc6a114e8484535986a4c45ead680000028886806da4e02cc42fbb7339),
  (0xcb2b7c285f4e2e323834344e2834212a8,0xf894000525f128000a62f8a5450c014c4f89400051c17ba4d3ba028aa231ebe250001497c52a28600a48c55db61274d40a2316a88b4f89400053852abb6c04fc4a0002942a29685b33a1a94227b496c6863f295933b6065b6489fed3ad832f97f5c65b064b2a9620d3a0d7a80022f021445ed692abb6b84ec095c5c29474e80447e53406548bc9a),
  (0xc742465159367c7d59504c121f2340618,0x363e2d72d8955fc01297c5ae5b2f800949eeaa01e30503b928eb01a5ddc11117791a0c1a5e215c0b54626b0330d1742d13255928b6cc076a2cbf445ad9ba4e3a002475ec83a46805c92af00345804694bafc2ebfe226805c92af00344804902074a36c8218b5aac098c3978dfc4e6e8a3b600f6db6f1950c958e3b00f35262254ccc7ee3a0f0681a0ab0d130a0cf1a000009440808579a0a92a5400c0142148b1576a),
  (0x2c3b5624675a2195c8cbace04087d9908,0x6b61410e5c96dbd0971f831719cc0001098100b6c00a50a74001953d3401734abc00d5e011ababc9c95cd2af00356804a57579393a0e2bcd0d5284a806009683a28c8a026640113d86e164682480010381849cb67c0040e049900c012b05374c3a413bf2682480010281849cb67c0040a044c8060094836d47e6545e622f8b5cb60be002a8eaa0000024e0a84660720e1e6131f8b5cb62542fe00aca5400600ac812a018024a0a4e1caed0b9e9b251ce06cc808e203d11d7c5ae5b2f800910894022a891d7e57a91af8b5cb62557f004b125403004b1025403004b8526632dd497bc44d6c4a806009220000491452d9ddaa632aa62),
  (0x86a5834804c89c423212161282b1b930a2249,0x42450000acbe51835cb61fe002b3b183e6d72d9fe00268be6a00026883ebe9b2c966307cdae5b3fc004e5f350001391668898c869d0528734d42e6957801b4403300801361475a2b4000014442e6957801b3c033008013216ab39bb05727e62740b0fa75b63176e4ce24eb94026ca6aa4a9a00009d0842bfd8d5240000298c24a0001494d00004d84295fec6e8c5892d712c6cc0255dc0533a2680002688b0e104259800021b02012adcd819d6c1a63f4),
  (0x392b472381a9709622108987e7d59456f9439,0x68a82d90e0037b80495ae9fd12f654935e14001490b643800dea0100000a6346a7f44bd9d015774ac7d0296c06ea6ae86d7ce801ba563e6f4b5e0a000acb456011950b3e7301f9df6a96e51d998e87731a01a1dcc680d066b98d034460af9e4065d906dc28835cb67c00421017bec01fb8e436300008d40be380008d408000083e02e1837cdc58088d8c1f26b96cff0013617c540004d86327c1ae5b3fc004d85940d0aa378b3e9475c8626c60f935cb6255ff802642f8a54a1802643193e0d72d8957fe00990a540180264204a803004d60529a17ee8c27fec51460f935cb67f8009e2f8a80009e3193e0d72d9fe00278800009e21a0000134811516490b173030c71),
  (0x1f0eca04f42138d28139c16dadd538b8723c9,0x9760a0bda3f54d4744fec6a3bcaa226b360e9ec3fa1322123167ac161b3f80aebc8251db6cdb6000d3816bc7989c4b96dc63571d8222dc0e319ea62ba47416cc00342c01000342c0120e1a0b6255e00684802951801a120084928d05b3000d07004000d0700419c1e9b19d000051155d014000a70b60f72d83f0014e1e51724abc00d050046d78422928ce8000292000014974050002942d83dcb60fc00528400002942f835cb60fc0052845c92af00340c01295e108a4eba0280014616c1ee5b07e0028c2caf835cb60fc0051842d40eb28cb41d414000a10b61472d83f001421553d75bbc4c94dc87f1d2e3f3a0363bdbeba879db6267323b6d739),
  (0x6eca114ab188aca43c1b0d4682c1d144742c9,0xd740a0004d16c1ee5b0fc004d100001345f06b96c3f00134416a6a6c64e8255d18027319360f72d8957fe009cc6495606009cc64f835cb6255ff8027216dc4ea4e998ac833000d2c056c87001a66009a4b29a600002620b20cc00349015b21c00698802cb2242eb5506db169893a2c6874b8675e0a000ace871a1d0459d8d802c9d14c5e9d66c1d2112c44b3d6124a46a733b615d9cfdef53a6ca57616e9a6db51ac225a896d80000288b6cab1bc66736265fecd99979d077fc17bb2),
  (0x45a792aa057b0e82866910d0afd3999d092b9,0x68001b7808001aae00a546006ab8026d940d00036d015b3000d550056c4abc00d55004db283416c4abc00d530052a300354c01120aa26ca1a0b66001aa2008001aa20092a0300447014a3651a0b6255e006a7802951801a9e00a8a00004450113653416cc00353401000353401000013304950180221808bf24d7b9b05b03f001596bc14001597c1ae5b03f00159d4a80c01104040001104046450123b00214499c27a014000a90e928d2003524010fa69cf999ca344abc0c01598cd40001599d2324abc0c0159d0199ac7955a7606a32713df15b7cd270100264330080132100ca71e33d00e654a0000566349c92af03005674a9066001ac80ad90e00350401454cd59704d3b6c2e980069f802ced38aa51a4ee76d87c001aa809a2712e93f0fceba050002642d83dcb61f80099092836e6c64e8255d180278c64d83dcb6255ff80278c6495606009e3193e0d72d8957fe009e213d78a),
  (0x3d3b3f2d3c3a1f2326363651313560c78,0xd6c6cc2fea64a326b6303294b31e52d8db4c5075289853a01fd4c6a64d6c1e313bc099d2d98a462778133a741ecc506b06296d0d043084123460ddceace564d183e6beab414b6db601cd98f932bd5a23a0cca6f66400d0339fb0179006e60ab60292eab2fefa6188068001b880ad98006ac802b6255e006ac802342ab2fefa61880),
  (0x6e91474381f8bc5c3b1e8f882492517a34b09,0x3e0c68d8005258d03000a498d180045858d03000a6261a695454a2f3a0db40eb7d5a97672c09722e45349847401adf5695c9cb0f12414c0418e08eb07b839c490d00997ad93234c1f1d2ba6a5d269b01baa01b20fcb60e5cf0e6d34111d31a60010906453068640c0020e086e094343206001050476ab68d6da80002060d29a30f0e8935b58b8ca095191cfd0268b58b946095191cfd026898d0600134400004d10755f108cb2db31a0c00272634c0021c2c683000990986b7ce6fc29),
  (0x2a313c7e46494746411f30365b6461988,0x680d8770891a00dd7a13964d0250b54ae1eed2d0000002988000750ab034cca685dfe6889a64e545ad49111db606723a6a3563e88eb36c00649b8ba2ff2f408b7230013293c4703546ca36bf0c663a006aa03401f9dad890340f14d3b5b120d0c68c00226098a13b5b121a06446001110434963f7a6e91a064460011e127493ee015e4d0f80c0005115400008d0929a2bb87c5feba22),
  (0x28393237391d2122342f87962f3d21308,0xd04c368624a80d2cc3552e59682708e23efa5a065bb4ac189a701dc6568436873a047150d00b1c546809bf2e95d01290952225a0262366aacbd8de000fc58d6000fc7551a56d991f874fc0007a20001e8b1a03000ac8c3c099db1227258133b6243e7470800e90534281a052d0a0d00598770890),
  (0x528a60807ea45f483536567232926a608,0x3761470800e4c04c98d40d0000fc816358003f20470800e440531a8347a0007dc0870a42641952434820007d408f86000225023eb20ca9235947a0007cc08000088c091faab8b64d00001321208001f1023e1800088409355c6717d2d0000e1c05561bb072792d73c2808d3949aea5fc2229ca4d752d811d0394b30c8589340000013a125986a824b2d02327c3c0004d8559cb6dcf454a7664414201f39a464f87c000526327c1e000292021fe648467408c9f0f00013466f845890752cc180007540b06327fa78db9),
  (0xa2f05f62965a9c6d4c505f5d141814218,0x1a6c2a000048840000908297b2b6c25dd4d5492d16c000005256c4a8c807d025c2b62546403e812c5231cec4e546aaf3fb978eb603e39afcfed5d1a84e162db01f60d821159d7d8ead8347582d8951900fa048850403478bbbe50495d88d3615c34bcabd3bafb9fd134d82d8951900fa0491185358dfb550a315bef8b6d81f1d7351a376b708e255e843ad80193d3143bdcb711ad84412162b3b5053c89a6c0f8d79c06e1d498a0cd8b6c14835e701b87526283363a5801a17c01a1e01a2a0a380),
  (0x31343d202f375248353b43411f284ebd8,0xd303dda17e9269b03c3184c196cd873b6dc053ba740c0d94340598130724680941ce5ee464d0000004f10bf4b86654b6de81014c1b68534e448b88e0764e23ac07ce92391a6935b01ef5998b967796d8135893bc7091e741a6250684c8328486b629545629630464691a6c2d8951900fa048c15b12a3201f40930adde1ec2261e4),
  (0xab859bc6cf55b980712adaf5993b7,0xd1f018000a63a83d2398969b7d0600028884ac12af286760b81a83fc94eb66069ab7bab596cc05912d94fd3a0000224210c7e8d661649e649adb6035e84e932db6c182c8d337129d004150d6c1450546b6194751bd343e030001445503e275896fa0c0005241f5ff4bf233a180af4db2196cc172b7cac67e9),
  (0x209145c402bb71ab3f7615d4074388f4dcad9,0x6b3661cd547939b4b6cd84abb067f6fc73a079566e120684c152d6a5e829068315617e14edcc77d0790d0b62546407d022902b62546407d02220800023d021d1534d208888d3e0600026424a000022702b62546407d023c2c1268c2e383da6269193e0b62546479f409e3192d89519187d0278800008d0ad8951901f408940acb94bd3910a2a2a2f8180009a200002689a000088c0ad8951901f408b085a19ac7aafef3a71d8128c48c0add13a0b3d23a3000047c15b12a3203e811c44ec89efcc028289acc0000228b587be07c23ff2a49c598600008cba01ef81f08ffca9271d00fb47328cd0886b94000045c13c3be7c756280311a00002542f8300012a10000115042bf1a2e6749c144),
  (0xfa5924371f3a2e76d57bf7ca95347,0xdba2b6254646fa042426ae6fb095b7ce82dc1a38a108a1ac000022a0854dfa35aa9402d88249349880009b0a6800026883e5b862d6ca6200026429a00009c8522dc316b67409cedfd064d181bf05e6a58a5828dc179a9629d0039cb046c9ac6319d518f58f4b18cce040c18b939d6039884f4358116e7c48d6c01e5a72964),
  (0x2a2b4e2c43b43f97c432250f45b90958fc629,0x35cfc00080c08c28c1b2834e7ad895191be8100815b12a3207d0201022cc2f3a1a73f00021e0800043c138a10bce8d1cf5b12a3237d021a0ad8951903e810d0400004941085e74d2a25743000216094a115c9eec684a930928000531849cf5c000a62e96000424121250000a30c24a00014e13c8ceac9ace929c22b62546478fa051194e1173d6c4a8c8fdf40a22e8ad895191be81070494e115b12a323c7d0294294e115b12a323c7d02843375f0a9e32946135b12a323c7d029328c26e7ad895191fbe814974d6c4a8c8df4082824a309ad895191e3e814614a309ad895191e3e814c636da36e51e9d1ba58001030466e95c125db2ce8600040410000029200000a62aebd6462e9d1cf864004386010010e1156f362ccb74b00021420e7645ebe114d250c4002533943100094a504400252e7ae095191be810615c12a3207d020c21a55110ecb5ba18001021074b43ca48d37456c4a8c8df408620e7090a4c52934dba1800104416b72e4a2472),
  (0x956d433447511c282f3c79344534433f8,0xd00000278b9e30002788000214217f5bc8d296ae0951903e810615426e9bda8e6363b871bf49b2028e8021213064d26b6c63dd894a37e372db3366cd590a4497cc88e80415068089040e868029cb1aec8d0941d54e58d764d000004f173c60004f10bcb7c064a968f198a51b75ce0e919765c7a1c2cc740aff9dbebe9346c17776a43edaf96cc52b76a43edaf9),
  (0x5f3398f02518ec9650288ccaa350d880d8589,0x6820100106818456c4a8c8c7d025c3010008483198df4449a5422c4a8c81f40838200004a85714a8c81f4082c0dbf4c261952420100104818456c4a8c8c7d024c30100082832db33528e9d2538456c4a8c8f1f40a2329c22e7ad895191fbe814440000818299db505a3d4a92e7860005242d8951903e8101064299f71de41ce9806821f93e6f2ccd822c67ee03292223a0808004184f1f004c91a04040020431fc2a0964d026d9af39ba5a000041138e04cfb6ee3935a02034d0a08e8098a0d0608cd0d01704a8c81f408082770690048d04a00008709c1fc9e7664),
  (0x69705164a1935c5a716c171b2535b9ab8,0x1adb005d3d5e37c089a12003042db3088ba706d1a04b9f4bbb20861d01aa703f1bd64bd62c468128b8bdafdd2196944399a268000009e2b6828009e24e45db77bb7e588ab278b63d69820009a2a4b9ed3c83b86d96c236810c8c30a1f7382ac011529630e81251eb7337f4706528789adb1848a6ad004dcc149e4774042db0c2a0e0c8c9fbc02e389f1061d00601a01e60340340a981a3c59851c14e0d0b6254640fa0422056c4a8c81f408682000101404412868458951903e810b04455c52a3207d020f030b4a568),
  (0xb0e18452822e6985928c12247377324a8,0x6c22600014a1a55b40a0028208000122811143e27bc94a6c0000aceab0a1800051845d00a0029c3ad0100090c0c33d6d00267611180005642e8050014a16bc143cd2a70000053116ade99d03698446000159d17402800a10e970be5a9a55e34e027539d6c1956ad800d48168af4f44d96c196d02800a4b4800d381599dbb33a1a75b6000012444ad8d3203b40923035e962f32db6000012912b634c80ed025342af4b1799d01635b128a5534db260200278cc10009509ebf93d66cd000009a2d5b001b60c85c886c9cd804a95d63674d8d5b001ae08d46b4),
  (0x6c9f794a554c51563e45524f201c368f8,0x6b665000009082955bcb0a5a0226b6f80c000511546ad800d4c043ddeea332d1a62db6fa0c0005241f63f0deef0a04b28eb009abdb9bb66c8d45b6d805aba44c515390c71d6c0df66cb08e3a38c4d6db02893b89fe1d0f516cc138a9ca2633408d8ae3a092c782628d4446b60d9b27ddcb0e3134d819b9d8ac5e8b4e4a2cd80f1de58b34ceab4e3a0696941a08b4a1a122921569694680000127056d0a0024e08000091c0ad4d34),
  (0x8a9c623855574c6b442e3534243533358,0x68f80c000508495f3300013a10caf4a5725f018000a62000014c5f330001361d1654ee59b39b600001321d1037f053fe54ec072e9b30a63ce8f9980009a22ddfe28acbe060002720c57f62c4034eb60000123054af14ca6b6d400004841000009b088367ad00000a22053a1ac9d98412f103675b606ef8aaf25b660e550e85b3ad81ae569adb06c7c54292db192550e70b3ad8314c8d3468),
  (0xc7e5e3777af1c250d60c7951a6797,0xd6f51210004441212cc481565bd00000a222420008f092ec26d3969db18e2fa7c79079d6c1e51fba01a598618be934629e75b63e116ea00238906e0966d326b6d9210004511f38285bb152db61b18c9c4438ae7401c6b32434c18cf3317691a63116c7d10e49e4d318d57509d4b64445b61a61d639adf49618e81a4006f602c4e8a1a061469001bc80a7451af8180009f0f28d5b001bb808d7cf4),
  (0x67af9ef264b9d1ea5a37a5c76321a8b4be529,0x35f05b750011b056d140046c10b68a0023b02d20035a8056a4d46be180008c8200008c82a5000011c816ad800d66011b0969af82dba8008b82b68a0022e08000026c25b450011b8169001ac4025e94ec4a728d16df14005663350000566748c96df140056756d140045415400011507510309d5dc19df05b750011305be180008982c4d52cf6a4ed36d1400444100004441052cf6916d3d47adbe8008f0ba6fe0004785d27adbe8008f0ba2fe000478406967b48ae9d6df1c00046840cee5ae0935b7c96dd4004584359cc32d3ad96b6f8e0002242148c96de2800a22eed2886ee9db03c8827f28f73a09c1ad004a96c18c9decc3ae74714704e8a1a00004541000023e08570da3694000044c119b2eea24),
  (0x474d7a7e4e563c7d6a66353442443e818,0x6b331b0d8a0afc2672d8d8c7b2d17fdf94308eb198c6a56640ed0236088787bd1b49ac66316969903b408c826c5057b62b96cdb19a4b45ff7cf8823a0b88a0022880d7bfdc2468328b3041c5b326800000990ada0a0026421c504daff4a74c00005675503e53124cbe079d7c0300015904922dc04c5cc45c8c58e1d00223a018715f69f49ad8272dc6d1ba6b96b609650ca68b4508e48cca969c150863af8600023a0e8a3a15ab60035b805a30),
  (0x1e174643837a4630e42b8bc642c280a0aa479,0x6b6c154e42c31496d84a780001494ac94b4b1675b0985e55632d81f2ed24ddf29d0b88a0023980a210008dc0d9851a4ae551562800011c405ab60037580582614d5b414004f12da0a002742b6828009982000013904b68a0023780b4800dd2016281dfa9a200001361000013104000026e0e800011b405ab60037380454dbd09b6828009f099ba17a0c293a606ccb4ced34c0da7e54b12d8909f5e419d3034800dba0192b55f4d007e18f92cc0d20036c8066690b164e86000045d010b5234),
  (0x119790edc6d5310854269e0969a729fcfc389,0x342c8153068b68a00226402e829902861a50a171140044b8047058840022d80bee34000090c0be0c000486042e22800895008000121406210008b20373653c0000a22a9f018000a1092b94000089300b56c00686802c178a94d6dc2800a4ada05001493e0b68d4005315b40a002988000029425b450011220169001a1600b14f40dd360b68a00223c02d2003424019a8a9dadcd00009582c3754ed4c9d0d4000088b008451ed6da00000a2234800d030058693aa44ec000005242fff47e19d0f80c00051154ca31a959903b40892022281ebe0b68d4005256d02800a496d02800a108c5a5a640ed0223809a4e9b93ad8b6814005310000111405e2177264b6d2da05001444000044301105087559db30287c8d5629),
  (0x28345f698d3c443b6f492c353a421e288,0x6806b09b6868062d8e29e2468b6828009b09941fd4c9464d540b98280099091d6aed3d1295263260000a48173050013c4a65abb4f44a740cdbeac9b601cb31b1b93d9c43c60475b6020e6aead526b6d869001a4a00b0d890fb62bf2db60ab2d1702b34888e814bb91a646806d579cf2a9340237534c99252c3311d8c3dd1f4ce74059280d01e480b40),
  (0x7f79fc2cf122417fa54b2811a39c7,0x36011a3136f16f88eb66000089821d6fab7c90e5b028d189b7a550475b2a0eb7d5bb13f2db18000014924c68c4dbc5d623ad80d76f781ebe845b006f6a5f1b6a9e63a619c943c41b89a4d61b0b71ed8ed4e5b666c0001190c20c982bf78511d00c733648698144f291d91a6d85a77fcdb7b49adb00ef3f1e6957f96c64daad4d62054a11d01eaa0),
  (0x2a391c1b347257575b5527255463ade08,0x3405769d492d812d7eaa4baf4e8092d468012d4d540945c7fdbaa48000005315b40a00298948ffb7742ab681400511244970c96c6a01000524bb254a6bd9d36b694004113090f0a8c25b5b4a0021263503c2a309d5850bd941a78a17650d08820023a090b17df448d5142208008d825888a3b0749adb5328000232098d4acc83b4080c0b0eb82f8f5bf2d80000288800002843a00008b826352b320ed02010263463218b7b11),
  (0xd172fb776f8e4ea0f4d9aa7b1c6d7,0x6c00004984000014917d50746ceca78000144556c03d8fbc96db4a980001490faff9c7f59d6db0ebcf77765b6c328c938d1d674000082a021ad28d005694d6c09820012c659ffe6b5b0260800491d72284276c04c5ff10c78d3a0498a3401314d004b3040025432afceb5a000000298cc1000930db90e113b06a5655dbb633480000a4d010009633cf61ac8d9),
  (0x582b2a2d323a42a07ff5a095e68256d78,0x36129b00002a892d6ded42701f6a56584c5a12439933ad802111e92db40407887f676d9827eec46729d241730505d9f86834000203808000431015b4a002038085cffa476434000085e02b14a16a156f96fd4c32e46800010b40400004a415b428009482000048604000094c0bddad485627b31342da050014210000251024a161d15b9166fddb8ada02800ac800012f0740a845224c418940723ad800043a042da050014458b4b4c80ed025a0c8a93d7d85c2118f62d8ed85b40a00292294796c28f206949e1a3a3502ce06e980cc481d916f40000254200000a2295b1a64076812a1815790e9f2740288cdb1),
  (0x127ce6562e3070304f529c59733355368,0x680b9a1f018000a22a8451ab600374c0160df05b46a00292b681400524b680a002b6080000538469001ba2009964ae8554a34800dcf00589d154612502845ee812aa022bed7c16d1a800a480000531068f5e44eb60117ce94972b6c00001496409a5bdd0f80c00051154ca02cabe0b68d4005256d02800a496d02800a10833b7775b0b681400531d4f0699f5b34b68140051100000a2214c11f276d8080ef196ce87c0600028c2ca047cceb5b156a4ed064d),
  (0x75c42f326933702e223952392e3346308,0x1b380001310408810023a0d2d833da952800015968000102c056d01400571d4000df300459f3149d0123ea8d233b0b79757ce94edb4107c200405013547d468967609a8eb0886ce80000401010000de90043df84494bccf0a3c2d3a02ead7a6b61aa5a1ad2e4b5b000000a22d2ada3cd9d80eb7fc80d654e81b0fe97265b05bfd15a2ea7400006ec8020b58d0d007af981048),
  (0x82b97557ed38d2d3497637a4a4247,0x6c68bd8c9bb5ff9e6e32a4dd82f938c9bb5b75e74088800238e885ce7f349a009dae090ea5bca8ed7048752de74000084203ca00034120049e81a1a04420011a13e7cff024680c5a5a640ed022d02df3fc09340442001121b6484c532d0b698ad95a75f00c000564267013cdc4c7ce01acac0472e28474030d022040088409b48a8d3140a454),
  (0x190f06c6853a5cf88049b427eca7839da4a49,0x6b03317109249adb6c8afc493f65b039891f186ace801310800ccc0294a81c4b20068005cc400991404c3e0020017d1002636474af200d1580500261d001000b9780117bd1dc2846201a044050002f9a00450ee2d783767101a070800e0f004ab5949c378013536881a3d051c20038340157d1a70b962066d601083400008760362a42960a000688c00acd54b47f618784564d82843400008720200008c82000089c0ada28008c82000089202000688400990b633f37b62cf8a0c304846811100045c1116210008940cb247e19485cf63a079e7690b09a0484001150632c00013e1904002230317b68e3eb01f9cf9397fbd3c0685a0444001130400004e86210008840b3935787a11451b877098fe3a0787e018000ace95000047c1255a73959f7d1e5c98d23beef03a7221d5b40500159137a48e3c2ecb9374ea9f2f6d9e261),
  (0x36a76b2f2a30304436314129643f421d8,0xd6d928e580a8534db6c16c3209ca04f11b05b0c8272813a135426cd6f5800009a2000004d8458ac609db0233d69933ad81eee69a69b604251c496d8262a5a724eb6000024420ee41a6b6c0d300eac25bd0119fbb159db1936ebc0fe0d3ce992830eea359b05b0c84e50258b0875f6d35b66db2dc24ccc96d9b6cd924a4b8fb3a0deae8),
  (0x36c74579ebaa1e72de0687a699427,0x1a04eea354a18a463ba9ba800004d84000013104917775b00000a22db34e76d44d27600001496c392a24e2ceb63311e6a25a9000027261921f10b4b3a1ed39a6b6db08a238e44b6db1a8a238e44eb6c0002188e815a699b466c320e50208a6402e5896db63494aa9df26740cca0d6c1d5d92d2435c8ac14b45d79748),
  (0x2d1408a9349bb5b38c3daec9ebd4c24e00979,0x6d614af538b4c2a8ef6012388f9278ac5448609d963ab8512bc00b8c0460d8200042a04d8300042a044b0c8e80b840461ae8c80012905b18396c3237940948322835635d1900024e0b63072d8646f28127040000938308b5cb6191bca049c1059b29e0000511549696116b96c32379409282d8300041e0408ae174a94db0d2000a4b6024001496c04800298b63072d8646f2812305cd8c0d8002988000051860800106811b012000a709d50d1dd6d8c1cb6191bca048416d87350f6f5b845ae5b0c8de5025c2db060008240800001461162c87275b3000081c0840c3cad6dd1900024c28a00040a04839b15b0c837940a627589e6275b422d72d8646f281221360c0010181021dd6b66c60e5b0c8de50258a08001008106a737e4eae337358646f28124571939ac323794092315b5a0021e096d2800878204389d66c60e5b0c8de502528200043411250a178899),
  (0x3e4044e1122d78623a4f256d36341c2b8,0xd85af420ba859847406ae803526e044718329bb6d22fb7cc6918400878242308010f06208010f04151840087825636200ebb994c5a00c6b12b062a0b359f0300013c587c0c0004c413ddd2b6800009a2c000009f095335ddb6c46c682370675987c0c0004d84f4eea695062336b0000052587c0c0004f11aedb213adb617c2042496db628e102124e804e0a6b3072874ba),
  (0x7a0f8ae531e1d8e27f428f89ead58c746a479,0x7c12a30c01393e09518600990b5f092d8951916fd02720adc79632f0a3a28e814e45a8ee99889a3360ca6e2d02bf335118b3631a8ce2d02bf335118e8270236c20a22269b009886007a26a6fd62f8a6700c5b181310c00f9511bf58be299c031d04a8c8e80b32014ab002cc805273281a150a95191d0165c0295600597009cca0d0000084c0819943428a25780164c0219946c8400091821b218002460896191d01644022db0d8935d384000a22d9c9cb61918f28144454729b2bd511565d384000a4b67272d86463ca052400000a4ca6d72d86463ca052400000528548af544559d009892ec05e96f42a4f601fbe60d39),
  (0x3589058251b1d8cabf5cd70888017931fcc19,0x5261250000a48000029881d3bfdd1837127adb01d9cee89d6c12c1dd6db6c4cb33a213a02541801e5020001e50206bec24868a512bc00b76010f52eccc5236420004984364300049844b0c8e80b720110e39423120226ba708001445b39396c3231e502889506a438e508c4808b9f09a5538c01496cdf09396c4a8c8dff40a49f04a8618029329be0d72d895191bfe81490a321c7284624047404535c2cb76fd98b6302621801f20a71a245dbd456736dc740114a2ab64692b941ab154b2c89f26be095186009e27c12a30c013a16be125b12a322dfa04f109b73796247603cc5a0000268800004d85b25b0c88728134415974b892896f151),
  (0x8d2fd0c81482350286199b85a50168d1042e9,0x6a307c92a78600a10be2500014218c9f04a9e18028424a095060079e020001e78081b95a0a9183e8953c3005317d0a0002989340c00f3404df29476307d12a78600a22fa140005113dcb36498c1f44a9e180292fa14000525ab20da4eb66b619107281470412b8a12f0c00f1c04b68ab68b619107281450680400145041bb35768b619107281430680400143046ab6bbb6d16c3220e502820d0080028209693d6eb54629512eeac00002923109280005185174bcb75aa302dfaf5c24a000149182b104b93acc161e1792c60ed733e2a29a4a0ac30047851941586008f08114a3eb4a894106eca),
  (0x27148c68f62ae1e4826ad1274b5419a90c519,0x6d81ec2f292a66361aa3a25780160a00959ab6806896191d01606009b2ef14480d0320a02c0401000b010069055175d044c81a095191d017fc02956005ff00a541801f380a558588667720d00414c8280bfa01000bfa010000f940459492ea94e110d0000047e052a323a02fd8052ac00bf6014a83003e3011a7e2105f3c94a23404512bc00bf2010a86f5ae37e7779c4d9840009f08366180027c2258647405f70085e4bb0b7c87c9e691460f925478600acbe228000acc64f825478600ace82541801ee8080007ba02030dd6597bdf1941b58cdcda2d86461e502b2d9a08002b22746b96c3230f28159d09786007b6024b274dafda61531405a3d482000571d356cc30004c8404b3daa9577ae35d5d4f1d26100027891d91deb1acffb358ace043b6c2570de9de0a27adaeba5030eda6100027214a2136d6317d9978c4bfe3a00632dae41366cf9244),
  (0x5d424039755d889a5a4465373b52874a8,0xd0d6d0a00244230e0c46c3268d8dc5e4eda280a5bd6c0c5f30975473b0deeec2757e69d6dca25c6474058f802c4cca93a646ead8000095082f623409e934dce00004d12620004984fb79858f077cb6e70000272498b9b5870015c56e2cd38ac5311d6c00004b103a8e3d9ebf935b009c0a15bc4d88b6c9080012939c8dceb88d4823ad80a7990ed5235b03045e20e57269b6a8d14dde5614ad845b729b16e6e3c0052468718b6b0cf3890c74db136321d2f013a62),
  (0x3b1cd7d197d4ca4b3419b18ae891e9b8dc379,0x34db0d92d8640f281244d96e0dbab2db0d9adc640f281292edd8cc422d3b08e00012a1a52da140048a04a144b0c8e80b43005c56546c22c76a001261638500093098b734780090c0b1c2800486044b8c8e80b410058f533d3611c000244200004884aada14004820400009040896191d0167e0098065f928458ed400258b1c28004b1316e68f0012f040000292c70a0012f044b8c8e80b3d0054137301674845ae5b0c8de50248b5cb61903ca049131c28004b41000025a0895e0059d8022dc1bda6508adcd6191bca04a56e6b0c81e5025262dcd1e002560ada14004ac112dc00b390044eed093453a7cac45c43fa3400004a856d0a0024e080001270496191d0166a009bc41224dd4c0000930b0abda8f165b6d300002460895e005988022a71883269db302c0c965ea1ceb6d9b12bc00b2d004625fb057a5b6cd896e005958022852e4f797ce86ca30b98c448),
  (0x7ec8462b22a35cf0b45a264fcc56f1bcc49d9,0xd8470000922000049100001230400009140b1c280048c112bc00b670044268d422b6e5001295b428009496d0a002420b16e68f0012104000090c0896e005b2803333ca374d84288a8351a0000254200004bc1638500095092bc00b610046c05a6ea6c000096820bd299896da6b96c32079409582d8e14002442258647405ae8033109d5d819d8dae5b0c81e502520b12509d0e9d9d6d9ae5b0c81e5024e0b6258647405ac8030157344232db36b96c32079409282c4b8c8e80b5700606866db4829d6cd72d8640f28123044b0c8e80b55005a59946b66500002420896e005a980325aa069aab66b96c320794097080000990896191d016a20097e58412a4000052654c0000a4b6000013c40000950896e005a7803334dbf8275b000009a2000049841b430e5596d8739420009cae52e09739d3ad9ae5b0c81e50258897191d0169200ab4c1324),
  (0x2e9f4c22249170b846180f8821e178a93f379,0x180ba0140052763cdcc4a1f9d0000012444b7002e14014ab71f2e194a425b80170600d12dc7cb867408a9c68d025254647405bf802956005bf8022edcac935b0260200278cb53f65c8cb5b0260200268ebf6123a0a766cc34661785525f9d009dfc2a664d6c05cca17b89d4b6c065c5f3fb43b73a006ca0680d1eeec120d023ddd8243611c00024424a7152144af002dac01603ddd8246c22b6e50012c56d0a0025896d0a0024a0b16e68f0012504000091c092dc00b6900529bf265164),
  (0xb1b1a2cc84d0f8663d458d052604f2f514899,0x1a31c280049c15b9ac32079409382000049c16b96c320794093820001f70295191d0174e00a5580174e008a35355844c0002888192140024a0f2add261903ca049419e808ba94f000029329c23e0001490326280048c194f00002942b74d8640f28123064f6ceb5275503262800484194f000028c2b74d8640f28121061de1b044a920648500097096e930c81e5025c2d2a67f799d36d84e64199c2cb40d653121a74edb094b29a20d3a7406485000962b7498640f2812c73c23d496808692619c2cebb4d93f8a7408a25c647405c8802b898a34000012e12da14004b8497191d0171e00cd9c74d05b40a0028424a4a8c8e80b8d0052ac00b8d0044037f4942230000ace8258647405c58025f588c9b329b00002b3a02e8050014463a67fe197e9),
  (0x290aca68d570d09c77178e8745715160a92b9,0x6812c323a02f1c01696a1a5280d593a3412100024c24757d4d12682a0000244297191d0178200ade3973f2ca925b40a0029200004b14b8c8e80bbf00686c72e7e59d00f9a4a54752ccd8d089c7b9c3a7cc4740641405dc802001772008827f9246809ae03c164d009ccf36ae074b40263043b8caf9db6c63698ccc0147090c63a1f0a052a0681e1001fd026bb5008190681e1001fb02ada8040c868c70a00129056e6b0c81e502520c8a0001f90295191d0175200a5580175200ac49cafee348),
  (0x680d556601f352589660acd32431aa206a2a9,0x95030040858e028005674641405f38020017ce0084e3e0191e3910f650f4c4208e84a81802088320a02f8c01000be3004583a6042cf296e005f080260c2d8a710a11d025e1801f102d834c7140022e0adcd619079408b82e28c8280bdd004002f740158c34c7140022a0adcd619079408a8200008a82d72d8641e5022a08c8280bdb004002f6c01122a340644a0011306956e8b0c83ca044c196ce0b4d0192280044418cb00004d856e930c83ca044418bc352b89680c8940023c200002642b7458641e5023c2d25362699c7014002b2b73586401e502b3a0bb769609bb4e67a3b63283956db9b661880a85f88e819128004715ba2c320f2811c75631b926802b617c8d4ca8ec2f91a99),
  (0x50371af035f1bd5962d8613685324aecdaca9,0x6a558016070020700a64501209c002ec802a0e006a54647405814009905016050020048250009905016eb80099405006a55801603002001603003fc0a64501208c0020016ea8009acdd00d4a8c8e80b00801320a02c0200400904200100037e804c8280b74c004dfc04901a09506007a2028829905016e88008005ba20021d77ccb206878a4bc3003cf01273c33dbdd20d000008682950300434125e1801e680b71d10378b90d12a06008582d62dc640f2812a15b42800950b5cb61903ca04a8694c8280bf9004002fe40150932b7a954e223400008482d62dc951903fa049856d4a82e00930b5cb6254640fe812614a80600930a54647405fb802956005fb80291943ccc5688331344a818020e0b58b71903ca048856d0a002442d72d8640f28122100002442a9905017ea008005fa8020da1bf2ff0240a8a0a0b58b7254640fe812c56d4a82e00962d72d8951903fa04b14a8060096200001494a8c8e80bf30052ac00bf3004135e9565f639de5c740179d4e63f894527d7151c75398fe25149f5c74000087084a8c8e80bed0052ac00bed005a78c72c8c2e46804af002fac0127f7d1f130a113400004185a895191d017d200a558017d2008af761ad68d3062),
  (0xe6b8b45f6979765f6b76545f5f58316a8,0x35b7ccc0004f85b111000566680002789514b73d6d443dd2d1744cb821db7ccc0004e8668000268e8b1882d414b1b692e3d9ac619c00009cb69b6388002720b1856a0783251eaeb05ac61d6c172d50ebc15ee1a47f789a1b60a78865c6557f0f86cb042cdb6da8d3f39f4ac0a515b71dff430edb60a8c12d17d5788307d215fb143acc2d65bba9671fd056b6f1359b305386f957a3d80b06d38216db618c8fce02b7eb8687e2fed90c3a0061527f1e052b0bab11a00355044e042135cf7e2d13400bc7d23e12844c3eb7af10b9eb6a21ee96991cf9410e82b0029ac00340090520013228090520015800),
  (0x4f52292f2e413d445b7a73614fc392ec8,0x35b6c63321b8bcaaf1116d9b6342d942edb541623a254461200d02c54461201a065ea266406816d30e4957e11034154c39255f8441a01bd4aa02781c621a0050a2a891752a969cca23400000090c09952831c56812d1e9c4d0000002642071ff031af7cc8fa45a02a7f3fc95807a528c88eb1eebaad3dff0e0d1ed9a33a404009cd002004e402a901002722129912b8ec6ff1f76c7595f0300013304c501b62f0f7cbf7196de44d000013217c0c0004c41000013104d8a200099082d55f2a4d39d705d562),
  (0x4ad1ac874a6c479d30fb26efa2dd7,0x35b06cc4d1adb06f6c8bc49adb078e91deb2db7a36e8eed6a42369db078cdc17e20e743b1c9f921ae30001021197ccc820191adb636650ea4ccb2935b6c6db668212356772db6c6dcd627472fd539d16d4741ad819c7368486b606a561a02c8d6d83306b2d6de935b60a9b6fd62902e5b00000a49829b7b9ec4aa11),
  (0x35493a2d394d40323a1b2b51606e918a8,0x6b6c1599a1a8cb6db6da405b4e3a6fd39803015536543ce83766ffad9341a991d9bfeb65a000014452fa6cc29e9db6c1b6fdfbaa3e9d04b041689f48dae1032cd41111d0f4281a10a0cf4283400021e0a8a0f20cd121ad8000226092818d0f434591a00010b04000096209d341435526b6e7000109066080049107db121d7f7e308b6e700010706608004a42956243afefc611),
  (0x2b399a9b649e32392e40a274476689cd8,0x1a0098dbca4b6360ca275b8033adadac94738009082c6340c002889c0b1b7a096d6c9471800970b063e116f60012e11091eb899d1512863460011e179636de92a4be03000149000005310c68c00234342c6dbd27403303de2d32db30549f04e714e80207a9b565b307daa237e76ef30945c003fc141b17000ff0591180046458e8dc246c16c7000fd05eb638007e82024286b60001f6084156368d6e2b638007c8252a4ee5ce893556c0003dc126d8ad98e0026c20b973a25480000a4ca980001496e2b638007a8200000990a6a97f4812e9),
  (0x251309a29118d4803c1b8bce86b3b2ded7b19,0x3424100048843dc56f4d09040012c4588b9892d000004917192a363ac8bb5943eda740137a346b66112de970935b6c01ce3a7376cb6ccd4aa25b193a7602c2eb5ac4dce820a066d540d0000ff816358003fe040e23b5920d0c68c002210210a0ab93847d21ba2991180047c10f92916f07abc446800012b05f06000256099118004741136693e417e20c4d6b1729c78e002842d62e728f1c005085f060002520b1a06001421255be0c947b800948254829abd85aa6a93145ac5be129c7ee00298b58b7c2728fdc00531000024e0be0c68d8005317c06000298ad928c70012704f80c0005247b69199bbac5963a71),
  (0x348b4cb123647b453245235a525c5b248,0xd0250a298e854d0000013c58d060013c400000998270c7758d0180056740ac49c9345b01c004e66b6038009cae4c0e0025208010f4348d9d00795c69a6c324180049416acb00a4425b1ac906001230400001446c940e30676d9b31b5d8cd34253a6c5b6db02996db00df8c1069ea2e7401e565a6818d03000a22a8100a3e259403000a489673bbb9ece97260700124400b6d332d96d831a18004a5310378ead9d06502528),
  (0x333d8788435a38454e4f1e303e3d409a8,0x1a075bc50896434650199c87c4691a090800122194003208045d3992a8e2b934121000258ca0018fc026b44684620308b41232f5ff21fba18edb36c2bc39042ee80f5ea3a02ebb17e6f791a60065c0cc19a9844d600f8b6692872d0618b618e2a3010e00c62718e846ca01a009bb889901a36149e5ce015206806b57036ccdc83405839ae6261c443431a1800482042140003ea04696b59fe7b0988),
  (0x468760464e47313641488d494824232b8,0xd0010d994e576eccc7a2c003a411c8003a410f3590add121188e8e8b000e7041b9f991ccbf268c00d76e759637c45ac02459bd3af7491418e00c4c763671e3a151d0059c5b24c86802828a8d7a91ac022e146bc34ee4d0a80ab91e1fc52c22ca080005241d46001d89bde1eeb3c27ae98eb004f67689b347e18b00556fda7603e8fd47402ab4a0340e829a0680df914120),
  (0x2b351d272932304a524b5c6bbbb5eea38,0x30352d9d544ec61849305e2675869051a6c0449053405430f175b3015e63e124eb301c1098896db66666ad70ed09e53ab0a34800d14057fef4069c8003920416bfef40d073d80071c09bbe8c4f320d39ec0038a04e281ea107ae5f21a3a2c00386051080045418c00336804578f14db5a12a62362100089823900070409940019ac02123c536d684a989a3a2c003bc144200111058b9470c004c863000cd20119c5a2e1f15ff95162e51c30013c4000004f11b01732bdd82ee9c0c71),
  (0x864cc9440f3b32a90982493495b47,0x675b34eecbc5ec571d0981a016e0d0130d1a290f8d314000012b047cd990000988339500009882052a5e2a8c23750519ed94d8000159d001562be09db6cdb1d43dd7f0674012358ae724c3de3ee675b000013440f9142b5b600001ad8090ac5b6c4eb00cd0e614d6db60878075a),
  (0x482b6032293139a0e3455a3e4f474b548,0x1a0f2000f18107b9669a00a0a2684a53600005675984743d54336761af1eb040e9d0058855d06804bdfcf7643401cc2828f5f91b4af918007a82f74ac003d41043b57fc5675f089a000026c308b00009b0be46001e60bdd2b000f3040f003087818e198b42c39032f179866a3b363455e632f5dbf4087989c39032f17aeeaa3b30105197aedf94164c75b0fb7612be1f2e626801512b6ce733c30a2d009f524c6d2fea213871),
  (0x2b34393a355353996c6e321d273025478,0x340327d382468076efb691b26809ed53b1f8f4b401e310446fbf9b6aae96708588e8000043c1000355804b0d0f750007dc0994315ef1a1e4001f50273cc0009108e7980012105d29d4d0e7980012e1000025c20087b9ad3dd4001f1020000248852d53d276088e2e4b519d00d9146803bda274d009e82848920928a8face83c8003ca0419b028),
  (0x652531244f542557787b823d6f3b373e8,0x6d80001f18086636b9712da7e740099fbe9a0074805c192a4402e0c9d03c8003db010699f9e9a0790007b2020904dfb24714a5c599d0f750007aa023147b3251a1e4001e9809cf300024208e9b2be9a2a7ba8003d101000012e10e0a0be4a927900079e0273cc000950870f54d799d6cd48dbb1920196b64a6e7e600051123aeca745429db05ce66d652473a6c4d54b317d4b30c272e8938baa9),
  (0x7d7e1b2b45779295698460a59539655e8,0x6b6db0cce7f8d5a73a4aa5498a82490b6db35089cff1ab4e74954a931504921d083801b3e028ab8034000c9d0076815e01a2702b4800dd6016c00326c01336037705000072500b4800dd2016c003264016c0d790007ea02f750007ea026c1400192e0093068000020c808001b9403b0a2bc340000105c04000dc601000047205a29e341eea000fbc05ca28af4a35341e4001f6809cf180013a11cf180013305cb0c7f5a7ba8003eb01000009b0800002620a57687499283a08a4a962cc6460000aceaa065ae113598a7590088005642daf187ba779),
  (0x86ed8b58908d2783e2758c4cdfc17,0x6db6c116ec2972f69d6c0000f614eea1a60351829248d3064fe959fb26b6cd885b66fd34696d9b65136cdfa68d3a1c2a0686156f120d6ca086ae4a805486b6f835c64785022420695725402a46b6cd9b6bdf13f598dc9adb66d9ba575cd0f303845b6db6db6df6329d30fa3be18e8f507415d390d60217507415d391ac0688d3cf3d2044),
  (0x1f3c416386442f675c303741381b23358,0x35a140e06be0003d6040ef06f8af8000f48103c35b000047415140001e7026ac6b600008d82ca000048c100007940953a9ad80000990830c8f5b034153928276ce30a00045410d8885035bace230a00044c1014b99f6514eb6db0ded1ba6b6db3388e3192db6c1a8992a409eced80376b5da9b4e813328d6c3b45e9adb0437e62992),
  (0x7b34e234ed6c4876e59e25cfa2c07,0x6b6c1adfa27d8b4b6d9848d68dfa43bf423a005141ac0ec51435b03b3a346b6f941cace8d35b64a000027420a08de04b6dac36ac9452900b676d8c35c3e1ca74edb041c528a52675b60ba60f5d96db282000272db252ecf75ad3adb0c6e39926b6d86bee9836165b6da2ce5eee5adbb9db06e37ef7d72111),
  (0x647e555b4f272f2e39363880554b403a8,0x35b35000022c2b1bba3604cbcb600000511d00002242271f9fec33d11d8c23321aa5a76a04bcb8eb000008a22d59300dfc622d8c4da45116dbf05bea3ad81ad85435b6074b27b46b60d4164f69adb007e6e6d712db6014cdcdae275b6ca0a29e34935b7193e0d7191f8502642c15d29cf6cb6c00004f1d059308936d3b6c35b997602aafc0e76c0a72241baab4475b606941b43d64),
  (0x4a75a47a3c3b79612934422359421e2e8,0x6b6e2800012d0415429b0898000531d400009582ca087bbaded0100028425080009482850c000288c2d4e7889dd010002988d0a18000526c8302a7675b654d620a2b24b6db08287aa8b0ceb70898000531d400008f8220a2784b63d42860001445321eaa1db32abcf32aa9d6cc176511eb2db6d820b264662fa75b06e87a6b6c990001244d91f9a164b6db366db2a97d9d9d6c2eca35b61afdd0b4),
  (0x8158826561672b516d482a2e41642e258,0x1acc01900050278993a24ef82a7924dc4d6c30b2f8d0c4f4ad61b22cc0332000a04e66515d3c21a18762ce475b6c044d66a2bad3980711589ac60023e1fbc349416984da2db6c13a7634d6082ab59d0c5a3a1a82932503400003f3012e0ae2c941bb0a00001f880800020a8093250d0294000104c041928d000d70a5d3400588b3d92deb054a592a34ceced84e980000ac93d76beedb94e2ddaef95453adf8a0e58),
  (0x46239c86e1dd9f1eac5a8f884312aa6d10579,0x35906f0007b409906991c501ed027d8b07435456bb0003d604d71918501eb0271c85248d9400012305f2a0002460b20de000f481320d3238a03d2051e5d41464d0054c800140a50d28db093b4d48d0e4958b66f908eca2f74e0c6ff8005117c92000288ca6f7460c6ff800511641a64714078c0aad71918501e30202067f41bbed72945ee9c18d323fc50292f9190902814994dee8c18d323fc50292c8378003c204c800140a4b5d8001e102018bb33d091d3423a320d3238a03fc16b8c8c280ff041854121e4b2e045b6651a6471407e82da1918501fa083eabd28c92e63031d00019fd06ef79cb6c03f4597c1c68f9d6694eb0a7646b256d81ca83074165769359900050278b6c032000a04e84ca589e47d97960000268b6c1a000013612fc3de59a5288edb6d81e2f127fe5751831),
  (0xb143555b363f455cba527f4c477d731a8,0x34d7600079a020001e680819900140890aab24463d791ad82742a8b2d651135b6d83270c692dedb50c5b6d8ccbb65a7b5539d6d9474005178e5a690d603f9d8baab1391ad80ea6e8cb357044d6deaca20bddca1e8223262d6dbe0d70f0005117c1ae1e000a108855705874fa8971476c617147e38da51f8d71d6cd760007e4080809ab6f3dc2842145b0294c463cdfb3e60e3a03356de7b67adc28b6cd760007cc08080ab82c276d990aa3ad760007c409ae3230a03e204b30343eea0),
  (0x2a1ed9b08844b4ee8d1a9d0e8b0240e85c9e9,0xdb4146401407da027a140d6bb0003eb0135c6461407d6027a141af835de0008d8362b5c6461407d2026401407d2020285416850d7c1ae323c2811904c800a046416bb0003e7010000f9c04064005022302653c1e8d7c1aef00045c1000045c16b8c8c280f9404c80280f9404194000088409a921324d7c1ae323c2811504c800a045416bb0003e3010000f8c0400000264264005023e09996a45d9699001408e8200008e822483604f69db7a6400502220800011105224c023c7afc87e1b5b6d980475b6db13230a03db0103b68a9cc9935b6db2c000f64046a9ce06463754b5b6db13230a03d701148c8c8e0140a2278c9a5bde2e76db03b5af5bb071c474026b014dc7f729fb9e33e25a74d7600079e020001e78080c800a04584c9841d0),
  (0xab3651eac721c10e4d2e925022e76cdc824e9,0x2307c9aefc001345f150001346327c1aefc00134400004d16b8c8c280f1a013200a03c6804342483af1869db7183e6d77e0009cbe6a000272d99918501e2c020f24c0a8dfbbce8d7600078900800078900829625e5466864d6a6bb0003c38040003c38040000026c26c161d6652848a000159d6b8c8c280f0a013200a03c280400000990849946238f79db718000f705b1e9f91d49e24911d19900501e0402000004d10a03fa453de5b6cc231d6a3fb5bfd11d6dbe0003c4105ef63ac8526b6d86b992b53151dcb6dd1f33238a03f9010e5c72d6b7d4c23a0005e68c926c24a0001445f28c1ae7e000a22ab5d8001fa8080007ea0203c4cdc83aca1250000a4be51835cfc0014900000a4c64f835cfc001496bb0003f3010000fcc040a04cdc83aceb6c085a6d06eab4b6db60d9b659464c1379),
  (0x218b852301b0945a637a36a009832962e59d9,0x6d86bde616a30e9b99985a8b871e740b5398e49a00f1c5c2665b609b899cbc4ce85e0d340343a30419901b30b7829f02867686c0ffb90340003e205aec000fb405aec000f3a0135c64614079d009659d515f8c6188340003de040003eb010000f36011900501e6c0275b513e1cda52710d0000f6816bb0003e9016bb0003cc804d71918501e64027826c048fb3431d588d01a99000502610210a1bde5a330d739d4bb44d0006ca7167abc4afee32f6f1530538b3d5e257f7197b78ec60f935df8002642f8a8000990c64f835df80026424ad71918501e440264014079100810264d4d6995962ff69f89b183e4d7191f850278be264281409e3193e0d7191f8502789900050278b5d8001e3c020001e3c020313d7038fb535d1e4585842),
  (0x56d272b5275e7786d14b3c0b9fbe7,0x6802747da12c19ea62f2dea9a3b000d381009d1ee24b4013a3dbc91b43b926e674008751bca6c48b1b96be9a4a000027426c000009b8362315a4b61bd2a8a92a3932cec0576b374f14abb59ba76a74d83c78e23996db65200004e50b5ca766cb4e9b09815de49adb6c1a63b949ccb6db1b2ff7cec2a9),
  (0x392e6f6031293e39443a3f4b59a674ca8,0xdb307d8791b80ce84a0e3ae469a000009e2e8140009e20609fa04b6d84c80004d16d245298eb676257121a62d3a01b901224d6db01c5d86e00cb6d80d4fa576c53a0006ec0939148901a00c6797b09d206801313b71ce0220d01f6508ab9d1892a21a628160b819444ea942c88d910001210651a0002420800acce1c773e42dedb134a812995148f87bd360b5fb5f8e8a93193000052400000298800002842a211f0f7a6c16bf6bf1d1),
  (0x3f3b6748693a19142665bc8880322f398,0x1e5bda99855c1098e8026c3aa68c9a4d027190e0022425dde53f485e5a54345990bd938ea238d0180056430c6612064bddd31119848192b8c8c74018e1a0071a018a14ca6ab1930000508496941c60d9ea93193000053100000a6200001461740500028c214306cf763260000a22a92ba028001421060b7764b6e3460000a49410000a623ac52a4d6675805c7c56892c30a47c56893adb03807c56092),
  (0x3532305e3f7e7e856ccfae57675554558,0x34c18dfd576765b0a43faaecece8064564424068641405ef80218f12029481a00cc4b094388883431a300088c08c281bde63dd7641510d03223000884083d49adf39588a7ee2340c88c0023e08a2aeec0f174b7a8cfc89a0a995ca68376078ba5bd467e458d03000a498d03000a1098d03000a5098582ce481ba32abfbec740c68180053131a060014613096e7e8b71f56738b62d00bc7f19207a8cab9eba3b360d53f83d3ff48ea158a0bc74002dcfd0ca50ad89a6c4f0b0845716db3144e93a3a0016e7e8652852e47b62),
  (0x54f5bc432851c4f57593466fd72e7,0x3468707c0c8d606660e2964b526b0360e2964b52db6d90df9da452cf9d162506806d8943403b4db469288ad83de1e0d126800009e319600009f0b60f8c3c1a25347400004e85b0724100199d8519fd57fd674d83832d3d1934d83832d3d196db34cee9288712978af5e4144e740dfd576764),
  (0x5228604f32275219813d3153296c44478,0x6b9141cf32305020902b1a294451019a6a00001361000013e102dd5b6d800005111ad340136420b053a10c9d6cc106475b6e804002721d2a6f2c4e805a52139458e6990f7140af8802db037059f5adb0000258852d4d6db622420fd6db6a4e800094a5c925c9d64a065d946b708b9e64782812c41162313126b6d9b673c35916596db66cdf2ed2b44a69),
  (0xd67d263caf72343235354f3b373e104d8,0x366e868001245d05000248c100021a0c18d700086820b5593ad05294000129722000858218eec1bd3397ceb60ac0fd1a4adb1cb25607e9a849cf322e0a04f16d90939e645c1409d0a12112984b400004d16d800001361525234e19db0aece9a2e69d360ce3b5dc934db0b1aacd665b613518336419d3712000810871115e49a6d841e134dc4cb5b05768e27654edb27c650004aaf3a2c1ac1cf32305020b02db0),
  (0x301343c1b150907cd7554e36bdd3cae99eb89,0x6800009e2f8a80009e204bd569b134000134549535765b52449d025529a18324610d6c2923086ec428741594acf41ae79918281078173d8d323c5020f021cf32305020d80c1d0a2f24354500008340b1a6001068100001064054b06d4f948d940001230612c0002460b9e6460a041605cf634c8f14082c0873cc8c14082e02a9bb8c93d3c44d8494000288aa0000484194e1173cc8fc140a10ca708b9ec6991fe28142173e26470a04120494e1173cc8fc140a50a6dc64685ed8be31461397800052633a0000a4ce0000970ca309b9e647e0a05319461373d8d323fc50298b9f3323850207024a309b9e647e0a051851b75a42f84ede4d475280002542db09c8c7a8bc97deb14509600012616e0400101810000014c53ca92892ec094a38e8e79918281008100008040b82da700100810c63d405321306a2db709600012c6040010f0400000a495f1494c8731f0671),
  (0xec895fef4eddd97af1eae710c91e7,0x19b1380002529a00012996dc285834e812d5ad1a256cad5ad3436d3100013c66800049c13d8027312db4c40004d1d9a00012506caa9742665171a45ba22f88e9b0658c8e4ae24d54d800000990cc6a90359524d83bb5810dda746c2fe7340c874b66c2cc2a57f9df3a08c80a9bb269b07cc82f7ca9636c22606312983f9d01e349407cc),
  (0x244b34202d81803c8f7c8a524f99bb558,0x125433719d6000024898111b36258c0d20a40bc33a02353d1a01ffc4e364d6db6c422e7991e0a04918994af7a2e96db6c41ee8991e0a04a5e6d60450fbfcea8af0a07c553b46800012305f1a000246080001268104553b4d7c4a00028420000496049428394592d01f428000a62ad100009240cb43d758a67e850001445b03fb991a9fa14000527555ccc9c53aa80001221361cf844c8f0502443277a81efb2a4ca7800014900002589b0e7c2264782812c68d7a81efb3a0000491360f8c24733d2),
  (0x25406b929c707172403b63572759606f8,0x1adc8a0c98d6c000093822284cd7c4a000284200004941250aed5adb00000a62a8422e7991e0a0492062a8ceeedbe250001445841ee8991e0a048e05eebd1364edc22e7991e0a04b85820ab15024eb6d841ee8991e0a048605ee2336b6f5841ee8991e0a048205d9fe349db336c611f94ad99d600004b1614229adb634a0c6ae001245921806b6db1a680004a5b6da2e04eb7ca1c328d6dd093570009508cc90ca6b7aba126ae0012611a45ecd6c000028880000910b4345b51709),
  (0xa74fecce28728164c5680f8781c72485ca379,0x1af7461e0004985f1a00024c307ba26478281208183dd1634c8fc502410220f744c8f05024780beeea5a6aae8280012210000244308b9e64782812f061173d8d323f140978221173cc8f05024680b86c3f12f7461e0004b100000a4be340004b183dd1323c140968307ba2c6991f8a04b41107ba2647828122c0645321996747c68000922000049100002560b1a18004ac10000048901586918732f7461e0004a5d05000252e8280012905d0635700094821d0500024380aaa159ae6a75b845cf634c8fc5024e0b1a180049c1a50d0eea35b845cf323c1409282000049416343000930861d5474d6e1173d8d323f1409182c686001230550000244203f2c6496e1173cc8f05024208000121040000292c6860012c4082662b6ceb6ccdd2cc8cfb65b6cce9566467db3a004b51b07ba264782812217414000910c22e7991e0a048840000910871a92e9b07ba325b0c8fe50258ba125b1780096308b9f25b0c8fe50258c96c0e0025889d7e57692d83dd1323c140922e8280012461173cc8f0502488000124409279db2cedb12f19512de9),
  (0x3211088783f11cae44a9090706b963f24f1e9,0x36db6c0d5d044f629cfbe3164740359bdf97d390223405d9df9a02aa1313418d03000a63a81357ce05cbab2a8b40ca018005110963ff8b055670c3d71d22ec0a9493e16eb23a0c0e35a48a37c5e6d8b8897d36921a4e3f91c630c00366c017c3000d9b005d0c00366c016c3000d9b00608006cd802b86001b360091061b48cc2971710d01b02860d0000020640230d7c6800092824aa2ac2864158b1af7461e00048c17414000918200004b174140009240ba0c6ae00124811d0500024b80a653a9af8d00012104000092200004841000024702c686001238100000495015125b5ee8c3c000970ba0a0004b84000094ba0a00048a05d063570009140874140009260337462775d0500025434b08b9e64782812181845cf634c8fc502430221173cc8f05024880c5c328),
  (0x4a755c544039ba38802e73366460383c8,0x1a000008c40861566146831a0c0027434a000084408380cd3403260c0026c20f9bb2384b260c0026426b4a86b786740548ebf383e14a7606ce6329990733a018009cb27407001395ce80e00272224df89f7b9a498e825038e1dff9268000013c5cf32060a04f101b35d66596852def03bd3b6ce7990305027207156627162fe746a05fd469c64d6cd930800134577294b02252d9b64c20004e69594a581129d6c0c1cbf4efa4d6c0e19cddb55f2),
  (0x3a28d3e9e618e8b6cd19a98d4591d0bf46249,0x1a19405320a02e8a0056202a0a2501a0c80501cc6008005d0c008c80501d5e0099225034000379c013201407308020003984013c15a250680000e5f004c8280b9f8019140003aac01244a1a0640280e5d004002e7a00400008b82640280ea9004ce7ba3403143da91cd24d0000004c415296fb52c3658d018005674000101404c80501d46008000ea30042c9cc5ad69d0bb1b6c4dc73f224000565d28bcc8360a0565a0e14e7fd9e8cb08f444800159680821c351f3a2263b660746e34e625bffefd71d0037da82f6334a8eda82f6334ce18006e7803286001b9e00c618006e7802f86001b9e00ba18006e7802d86001b9e00c1000dcf00570c00373c01205f8023ce2844d09850f70),
  (0x748ab55a372fc394de0d0a9897437,0x6180cb76de89f73a039bba86b728002ec20042302d091a63500002542818c0b424d00000026880aea964d9660a010009c90f33bb31174eb6d89020012c4f545e96264d19b32e72d6921da5b6db0d8f030f4f475ceb01928bd2c0c8d6c0038b7545ce726b6c609d0c8558cbc4116db661f6460afe6779118ed2c0299050174b002ee4e801a152497c9006f680a250264c2900),
  (0x60464c7f996e8051303f61323f2e3d528,0x68000004d10000252084036d4c08004e485a737713a84580004e869402629a844c000298eb09b00009b081b60acea1130000a22000014461360001321685b91f093b6cdb6844600015a18a954d2faceb384580004d12240008b8235c27a589426c00027262c7e675b675b63202212d35b6db32ebedf6896db64480011e16c1caa4a36676d892a93e2d9d0000116106b4a51a0005ea46926b6c02753fa08ccb000008a3a0afd85040a9),
  (0x3a362132353e394b5b604154d363a7cb8,0x359b0376e8a25b2cd851add144b6740229fd1ac03e5c789926b30263a9ce4cb6d01eaed6aed0a9d80b199bd38c3ce8b800b3405ac7a0900d0002f2a00461a5df8fe901a190501793002052efc7f481a0eb82b40f9b8220d6850b808a4bf645ec710d8900022b0318500022b020850005e340082c8555a047c4b42b11a0328044f59c14368cbacad1345400000990800012d0500f4ea414c456be70d2f15261130000a48000013c400009582a00f4ea414c456be70d2f1),
  (0x411f50a97a2b443c3525303c1e233c758,0x36db024dd8cea1ed3adb8a1e34979400009282079a953400004f1000013a100002460be2a0002742030c975b6c00004d17b2100024209aeb12824ec70f44a8d9d600004a8581e06f4d36d8634807d392db61a9201f4e4eb60780ad35b60201f2c4b6db62d4281c90675b04328d6c1b02e9adaad83500d9125b729b5c64630a0525b08725045f59),
  (0x1f90cda6c228d5f4b1a20c48a3d2d889205c9,0xdeb66bc9d5aa25f3b6c2afa568050784758c2e6646501a5809da81390c659ac2e6646501a480b5fa154e453b6c1aee5e87e151b9d116450d8578c6b5c640c2812e16b8c8185024e0be2d719170a04b841ae32061409640c8d329aa800012a1000024a0be340004a840000095c088645aa4000052654c0000a4b5c640c2812616b8c818502460be2d719170a049841ae32061409540cc50bddd6d804067d896b6db0ad1c3d1cf5676d83e55152896d3b6e6800049843ac3ccee56749404aa8d6d719030a04b1035c640c281248188d8534d6db920001244384806d012),
  (0x43ccd0e972d995441c4e944eecd9a3715ca09,0x3653c0000a22a8941aab480e19c27e6e714a6f82d9b3001497c16c19800a49f05b06600298be0d72d8640fca05310a32b480e19c27e6e71d2ad71900c2814442af378dc3b3e48fe45b6db5c64030a052598e1d6c2a124bed23a92c75b01cebc496c7392ef7c916db6c199f3316838ddf8abfec745b0c8ca03630164005af00ad98006c602b68940d0244a0d0b61919406be02c800b56015b3000d7c051128685b3000d740448a044a342d8646501ad8080000127046267a6ba7080014e16ce4e323185029c2f89400051157941add11984ba7080014a16ce4e32318502942f8940005240000292000014a194dae32318502942146e88cc275d384000a30b67271918c2814616594dae323185028c21d027324cb7adaaea420005084d9d1c64630a050863ac7e3f6129db6ea42000531367471918c2814c6de8f8b62539),
  (0x270c0684b2427582c07aae10a857a44528909,0x6db06db32cc2998a18f3a0dc18fc76c9a0e6dab47cda5b6d834d18c71ed3f5e760089b2eb1ed80a04756cc00342804281464140583600240a98bdb201ab619194068300990140683008002c1900118c472f45fc80d3c5320280d02015c005cd008001a0402c6ebd520554cc40d16c3000fd056c323280dfc05900172c02b66001bf80ae67ee2cdb2bb9710682d86001f6080007d82001724021513190a1042854d88680b898007c8234247b9640821efcc3a23405c4c003dc1230e4d613075f0d20cf89a0540003d41320280ddc05700170c020006ee02534bc2edeffe20d7da9085495b0c003cc15b0c8ca03750164005c100ad98006ea024a07e5183095f117c5a1461d00320a02c090015435447e18656d8ebb15e2b01c00400001490977355f3e57421d832821),
  (0x3e46743d3b203344495120213457a9498,0x6b6d8053800beea5b6cd8c64c0d8bebfceb6f86000238800023880fe914c32698044a70017794b60140a70017794e871e2686b365f1ca5848d6c1b6cca095e0664d6db66cab94d5deba96db6d9b6dd976e670a6e740d1d54340ed49d1aca06b80ac249b340001321055e3b8980ca88000278800009e21184e4e7fe000526594ac45953adb66cdf79c10d9cd2),
  (0x69a7448c8b714545363e1b3a7796512d8,0x340001150400008d408657bfde9a000089827c3000119811193e1e0002642e0a4064b6d81aa99468321c676e327c3c0004d100001344088b2649d6fa76dc64f8780009c800009c80d164c93add4e800022c27c3000115810f0caa0935b602ad0afcf39e65b6d8d95a97b579f29d002db32d4334b6cc055ba5cc2df9d0715e1a0f8600022a0bc6b6f860002260800022608529a2a54d6df0c0004441000044416a000004d841ec0eb606800005114198c6293492e6fa2499),
  (0x3e768e5c4e513d494c5450131713366b8,0x70e44e691fdce28eb6c00000930ea9980ce694294f4c5adb00000244200001444674f3f9d82b9628edb662aafbc24ea1bfaf3b8e9b01a1e58ad383b71459b03f4e9c29fe8131b51d6c05b728f7a9e46b607c8edea5ed091135b609014f805a80718b6d010387295da9ba9f9476005e69d0bdb5dfe59c742c0681bc0d03c1b22b21419c3a86800022e09f0c00046e041a43a8),
  (0x2d4531231e1d284b23352858659268458,0xd30c6a417e5618d00000a2234257761865a8a8f13a000f8c684e41b09d00044a68a80802255261130000a480a0225d000acd35b00ed081804d9d09140a428d6c482000938275b6a3224d6cca4820009282bcfdca7c694e980000aceaa000002460ea81c66b55b0cf3b088c0002b200d994fa99d1423b6c12cc9595fe9711),
  (0x3d383f7bad6b45164e7b4e1e2f30323d8,0x1a1e800397011ae0d0f4001ca80970d000039301110ab1a84580004e41914000024f021429a33508b00009b82000026e084a000049a040000131810d088c0002b3a2a00000261023117300000051188964da257e6ea1130000a1092801515a428600014c5d222000564553d320f721430000a2235b6bcc9d456fb275b3035a014d6cf40ecb6764ecd863b13a5b3a0000049c101f94),
  (0x2370a1282d36213a523f36423d3f3c798,0xd52814fa9b340001361426c00026c2050c6f51a480002b30a4e2e7ad9bd800ace80ac25768649d9149658d9d008a4a86ecedb1d7088c4053a02c69f4d6c0d6320975e4bd600000051192513e6d9db6c215d9545ded3ad564badd5d596db602edd947122d3acc603564b502d2db6c20c94a7b89d3a6c1419c92f0901a0001cc80970016fa009579c2a0a40),
  (0x7f269b4873286c428b5f8facd7967,0x1ad987bb06ac137cb6d82d598ff9c111623a3d8c00388429d7471323434ff4ffeea935b06034013cdd7396db60b4fe0cd0a64e08e85c005d7802885651406864005d68025b180073c0b28a0680b0a28340851450d05b180072408000e4813281451a01726001c70291001b54026f843e9a01726001c50291001b4c02788b2e92d025dac8480d298cc89fd0ae740018),
  (0x63498b766adaa990afed2f0de5377,0x1a00ca41daef4d005400004c845f99064a920213ecbeb3a303e59a0f14cb60a459a0f14ce801bcdef24d0035b341e2590bf8e7845a747b1800768220e19434c502b30f46ca00009082ca3d8c003a410af3ad893550000132105763ad232d80000526500004a8416ec990e65a9d6c1eabe5b50a59860a165a0de86df08eb60bde5a8f164),
  (0x71a8b7825c5b8a2a61b3af3b8e6a22668,0x6800012e17c1800097081b1b61c9343e0300014c752d8c003bb01000011b0461b1774cb40fa0c0005112e8c003b90150800d270052f10173e954fd060002925d180076e027cccde4c2173ad800012c403a70973bcda5b0000248b409766c35ff8e7d8c00381013c800d1f004e9d7b567aa411d034744b92346a5b180075a020412c2e2c9ac2620002689736001d580a640068c80276a27da9434b0d310001392e6c003a9014c800d170054ca27da9434eb30243c36f79a4d667b180075409e4006898027a087d4e37cb30c0016958008286c510996f11d51407ac3400011305f0c00044c1014b28),
  (0xf0904b142b8b4d8222a0f04824121246e439,0xd00244a34003122534003079b507ba2b60f6002b2e8050002b308b9eb60f6002b3ab63000e2e010001c5c020a9bf593af88a0002b20249538292701213e7fb33a073d6cd8008708000438401451a009c28a6803a6b96c004187457ad6802baa66da7d4499327ed6c8929f03ac9929ef90ce816c6001c0c02dea83400429bb20848688a03f43dde03b48),
  (0x5b1a48a249b2047e4215c50fe358f388fc2e9,0x6872b9eb66c004360400021b02000024102000024d0239a0a80016c1800800009782362aa4800009b09c66706e800bd2ed41ee8ad83d800acba014000acc22e7ad83d800acead8c0039a804000735008000091408a999993a039000703009c4006b08021097f1619db6018d5973a1853a00005aee0022a8a6801297d1fa83dd15b07b001597402800159845cf5b07b00159d5b180072b008000e5601054d2509d01c8003b90138800d570042133b5bb3b616acbbba3e9d20f7456c3d800a22e80a000511845cf5b0f600288aab63000e4a010001c94021ccbbe4a0f7516c3d800a4ba828001495d180072300a84006a88026ce26a03d9d0390007620271001a9e0084f29564c8d6a6070a2a9),
  (0x274a392b365e383838374676afaeeaba8,0x1a3503158d3460000026887074812db60547fa393cceb607927cb4d6c9405fc2fc4b7ac00002988a9130f391f59db606a794a5129db602a773f1f29d6d8316a8377b2db6045a72e57d3a000591c009c2ae8068b8145c00591400c70299e6064901a0001c540232002c860056c6001d1402696f6b26290340003898045c00590400820a0003a1805aded64c520d0000e22011900163f002e7ad9b0010f815b180074100b6d13cde1e044341cf5b360021d0200010e810c29e15a6cd47fe9df25288),
  (0x2f1e396c332f3c515a4e39338c6e3f4e8,0xa7081a4cf0122932aa4e83650d6460d06b4300000a10800000511331ce4270cc073ab3e0ce81807bf5d12db6c086e75492d9d464c0001445500c14ad6dc68c000149607698e4713ac3000009a203df04c96db04438abe436759408a1108ea680000990c6580002642000004f8403d1fd46460000ace8000009d0898c3193b6c69c5b9bdafb6761220035c18e6f8d819),
  (0x29286ca2694c38331c4b2c5b6278837c8,0x1d93246e2d3a0b88c2a49a00ab2002d2e00494d2fd070b654964005a5400990002814900000a63445fa0e16ceb6db0c800b498014db3e3f494b6db6c07f4cfafe1a6e74003db3e3f43493e99f3564c5ce8b59406832002d12004595940d00a16be120d040800df812ea46a011521a081001bd02d3b478a19344468064005a0400b4579fcf5bffaa4626c64c00014212503153cac88c858088a2d0000014104158955d585bba2b42471),
  (0x3725303892356241331a202029785d648,0x1b0316bc70141e7400dbb4d1a009b6a69c49a012971d12ad6508b9e3c000ace864000502a895576b4fefb4cb31f076307847000071408206cc7c2eb20111d000db755dfdf5b9533755dfdf5b9d172a8340b59543411ccaa35940bbece9b3800013218cf00004c840b051e125ac800b4f80154c91a0c7e99db6064005a740092c99237229),
  (0x2a4f615ebb72b560335fa450403d3b468,0x340381e0a92c8000a0565aa340e1733b330000e34040c6c978b15a9d004564005b5400e8a68eea340000025c2c800b698013200140970800012b065eba212680a894c92080050a067abdbc236529e000052529e00005314993c1000a0c0c9eebeca3ce9d0154810009283b13147db5236c5deb0def73a04a002d920046c4c51ceb4a8b64bc007740a8b648c8f501dd02df8bbd61a9de75b064005b1400a376fa35b6c03e7a10cf193400557378ebf7a5b009f91901b62a74d804c6ec981b67f2),
  (0x22104c302b5ad0a235188b52832158f996899,0x34e7e00041301076c34a14000104404171a000048604e7e00040f0105cd9461373ff000288c24a000144653845cffc000a22a852b2002dea005c5325d2a5184dcffc000a4c24a00014994e1173ff0002920000149000000a30b2002de6004c800140a30800005141a25d2ec6740001445504ac800b788013200050284262a43b9d469400014900f14ea712740cd3d0450a259a4f25123d99d001a9437fd466a0000acc2728b9efc000ace80422769a64ec00e40becc33a00a0496c4b6c021e874ec7329d9461373ff000288c24a000144653845cffc000a22a8070df3528c28e7fe0005261450000a4827d3a8d09),
  (0x919ab7e6186af34ec1829c0efed07,0x680b76001b208cd594680b6e001ae0800012a15b3de9a02dd8006a82d53f310c96800002888640501b3c022021e67a1338054eabd6b53a360c80a03658041667709b2d80003648041168c87a74e81a4006c700b4c82a03638052aa8d0065aea69a013b00d6025a00a4a08a6332f1e9f4be9d000b81801066015c9868900d37051ac9868901a0000ed404640280ed406dbaaf9fa40d2a0a0fba0d4964ee220),
  (0x71464e1418135cf0d2d51e2334952d378,0x149844c0002920284e4f774c05a11d002986505cb55618b330c4dcc0fa191c9b51d02c0d01a60d0261a0945b7000d681514614cb1a000009625bb000d5816b860009182d70c00120816b8c818502460add329a000009222db8006a4080001210400009782640028121054322d4a45bb000d3816b86000970b5c30004b416b8c8185025c33542f774013428d005af3e9aa810900d732529b5d8c0014994e116bbd800292052c035cc9d04b752e85960232ec6ae1c69),
  (0x302f69609680232e24465895513f4e378,0x52401ae487e4eea06893c69294e91f0000a23a336e95773d2cf29d23e0001490d81ff36914e8d9b32001409308c80a0343401103225e5365b360000488400068580218c5cdda09d3a01a0d7eb40435b407c9d2539b1d9d02d980068e02494a34094640501a02008684a534000004f16b830004f11901406ff0080f48b5088c0002b3a004c61989d9b046c56e90fcd3a0320280df201024f5a68a80816f7d912),
  (0x5a9f4f8f63919e7c483c376aa687d6588,0x1a076e03ff5c8214fcec9f16c18c80a034cc010d101e86d2961267a87c23861d01ec3acb9e57c2afc89a0d8c80a034bc011211b5c528b71c6bcdd8b6d82e1e5227a8e8e5ad8ede8e86c640501a5600890877040f887e89b64d1358d8d3320a80d29006196cad31ccf7290a6f9e2cdb66db66f8bc40986d572195cc9021d2e14b800bb58012c0d0f2000fa811ae0d0f2000f9812e1a00001f102b66001b180e8a32c6800007bc0ad98006c20200004ac119000a04ac159aac22600014440c52d92e0035f014f5baa53c0000a4ca708f8000524253c0000a0825b27c006ba0293d4cfdd54253c0000a70887836fa),
  (0xa62f8d516f6a8a3229632e22407652388,0xa1000052693a0000a481020034c80515bb59c401a7405c78e1d59605bcc003da04b63f800d2a014b295fc67a74450b66001a4c0212151b2800025c2f9500012e10134fbd340a8b6e001a3c0225318491c12a48b76001a34026b81800298994289f326740037e06ceb234bd8f0f74e8034c82a0350c0137e0351b231a5ec7181a740954fe8da5062893c398324dd400004d840000098821dd9c0e2cb400004c840eb8896d229d81dad705f9579),
  (0xe7cf4df2a4898c705d404492a19527318,0x5b0c003d1010000f4404000d758013200028159d07a9ccaa806abd3a91b61906501f426401407d099050178180080f53995500d5728523a02bc2e25503f01f9c4d02d86001e5808000796020006b9400990002814455149f46ba13ac688c8ae86001e480a84006b8c009a10d0a062bfb1965e47400641405df600209732eca1f7b1e08ec5b00ba1906501f32c7994c4be858d2a4c7a3a16cc00355804b61800786026981a0000d52015c005eac009e0d040800d4e011ff0d00005de200218a58d1aad86001fb0200035aa004000090820a153409880009a25ccc003f205320035a6004d0f3275310001392e66001f70299001ad1002a43cc9dd011f95f69aa80788c4a12),
  (0x9252d489c789951abf36180a871140c072809,0x6835c180026424ab61906501ef026401407bc09901406ca802641405e4a002e540db104926835c64061409e264001409e2b618007b4080007b408001b26008005e4600232000a04e84c5333c86b2b6e001b540264001409a3a0000268b8e483944ce9b6e001b4c0264001409c800009c9c980f6525b9d05b0c003ce040003ce04000d8d004002f1d0010c8002813c5c4e72c0032680640501b160081b02a98c94adb8006cd00b4c82a036240128a840906273a02d864194078409900501e102641405e2e00207395f019340173320ca03fc157a6a281c94ae66419407e8347535140e4a74170017c70027415cd5034190017c50025b0c003db0173541a016c427a1a023a2dcf891a4a015fd213464d9c00009e319e00009e201755da1ec52),
  (0x3c1b4f67e42a482e162123138fa42c45df1c9,0x3391cecbba516352fe777d50b1af10e80db9ab95cbba8c50117c746843580636ec2b42ab1bc142d469ead7846b181dbb0037425232c5e44d8decb109a360075dae2f8da5ee62ac2e68c1264c2d8d984d1c36043a845b81d548516fe113ca874180068b001beb00b9a80299e0068005fa4008005e66002641405e66002f006ad98006e500e5028005f9c00d080b1700a67806ad98006e3008001b8c020017e50020006cf802640501b3e008001b15002f01a68a0006e100dc2ae002fc600790533c0d00007d82b66001b7c02b618007d40b2002fc20056c320ca03ea056c3000fdc05b30680001f208001b74020001f302b800bef8013200a03e6040003f50138450d00003dc15b3000db6015b0c003e20590017dd002b61906501f102b618007e6027537e8),
  (0x222d3c5d36451b2c6c387a5746e135378,0x34016a2e8d001d1a8a126815062bebd82995258d03000a48512faf60a67400b6976a51d2d80c9388703d2a208e84dea0d1450636f50d0000113058d180044c10760b68d0ca063bce0924d000002642c68300099081df91dfecb1a03000ace8164e8a5e34edb1a61bb1d82fa7f345b41c004e66b6838009cc96d1c0044862b68e00224215d8ec17d779d6c06f2be1432680036c222dd52),
  (0x3f422323335d5f8a37453739463a1c248,0xdb461c6654281673b0a32f8f3a8b8a98e804d7750d002d4bd1a052928d4689346340c00298ea0efaf61065aca01800511066aa036de8a7331a06001492e8d03800a4959276649ab9d0006d2ed757a5b6181ac9e86cab239d0632b202550c9a0d979905db1d2d9b68f98cc94478be7642e3324c782f9d04e2a0d00347150),
  (0x59343e4e545f7d568532352f362431318,0x36000043a04c05512ea91d3a360b1d5d4765b1b069544baa3f4e863430009282a2b6151a0c6830009b0b281b4369a0559306001321195d1c3e4a92c68180052593060013c4a57470f93a064c18004d15b3f1ee596c6b9b41c004e58d06001391bf913875a758084bb46d24d6c04c75cf319682ed6b82729d818cce374ade740029cda3400694feec49a0098e1f6ab2),
  (0x1a15141534643e4d90615c5036435c728,0x681cc01a1300d0580d00606815059415d706ec28000020980800042301b868000108406c5031a14a90800129059a7d4d00000136163418004d852100024e0e8c0ba8cc0e8a8000125058eda8ea4c6204d00002460b92a3676ce340600159d292a366ccec005daca47353a1210002543b61ed346c000114811a98e237e84b6000089c0b400000a2270f87bcd9),
  (0x3a9d43975022c581addc384f1e3f7,0x68380a0341128bfa0680bb45fd06b001bcffab66435b019d9ff56cc8d6c11414cffab664d6d9940da638756a963342a180f320577e7180acdbc8aa6444784d20001596d0559b791524d88ed81603cba70ab9d6c07ec797e6ec4e5b00765908b8b5a08eb0234ab90dcbd26b013357b54ce796c09c56e581344f9),
  (0x4644649e3a4e3a433a292433446440358,0xd6c3097a9e6665a3cb61b146d4f3332d1e742a0000ed042578df879a714a92f80c0005240001d608000014c681bf0f34e29d001a9e696c5fcb6ccc1223441f722f311d001a9e6316c5cb40fb1a20f9fc1308d83e6ce24303263a006d379d0d0069bce8d000417f18ec9a6ca84a4cce7609a5b464c00014908dbf9392f1373a607d87e0b3053e52c725a3d84311),
  (0x5cfd9e558a1ba169f3f5358e98b07,0x1b19b0ce99e6fd060002923ccf0dd6da8ca171b15b000005113400002842252e7ddb00d8296c9d6c034783adb017a2f0aa7b3a044159ad80bf17530b19d94f0000298eaf80c00053879404a2ad9530000288b6fa0c000528412d41a3654c0000a4b6c1ae65e04eaad8235d0d525b303cb622013ad98488dd312d9812aeb8099),
  (0x445262686e6413403d3840181359a5738,0x340388a5f5ed4d4c435b00252e0230eb762388d6d806cbafbc4d331eea00b135b6604f276c12c825de731478b601a73744b4154f72ef0789e02162c5e2380e675abf3e4f264a1d2e01a4c14000ccc04f01a38800722021dc0d1c40038f012e0d000019680fc28b0d006d8d00d9a3e0300014616548a1614694d8000159d2afa0c0005085402000a382353fe0aebe018000acb50080028a083d4d9d),
  (0x9f3f2fc6acdb366ab5c3a9d28da17,0x68420003f41314b6aa68d0ca0000fb0478787049a1378a000990aa1376e85cd329820009e2f9c40005241fab84a19c69d0079faa7b5290edacb8520a39d001b7f52e1993400f55db715523432d2e0f9808e800471549234007d5cc70119346017981e25fd2d00007a258cc7750e7e761b0eacc6e918a1e11d0f1a81a00fc6a0),
  (0x4c4e4f3a3a4380d04e5f4d53132333458,0x6b00fbb28af0ccc606269b02a24d2d583d2c545b01391b303013840e547400d50a6895290d005a31f2d86723400120db76a0d8226a3260000a22a9281e10a96992e80b31464c00014900000a4800005317c060002988280854b4c9740598e9b004d08c00389b1945b36c1911549111d5b86a99c74d804d086e1b53895459b60554910cb7350815c743c0686146cc0d0000784082c1a108000ff04558050),
  (0x2f582365332f241d282a63a22b32332f8,0xd6c027628625b6c000008d08c5fb384a33a0053f46b67c03000159d15d46ea400e13b183456c9376760680680dcce8054e94ce80d5543402ed6cfa347285ad9f4d6caa72810013a104b3aad9f5b4a780001494c04004d844a7800014c65ad73ae4e8055cbed92c03ec8f9bc7674c03ea68ecc96c052a68ecc9),
  (0x995f2ddcb09eb8951a0f3d6a58247,0x1a00c91848ed2d5e5711a000beedb511dce1c4db1340022eb7cacb3a980ea30efc5ab8fa279ee761bd5eaf8c21c085c7dcb3c5fb0fadc50f810e8f0500033b804f01a3880071a021dc0d1c40038b012e0d1e280019c40370a1c344440011d042747a8d11100046c10d1ea687c06000288aae500002310231eafa0c000524a0040052845f997dba06a35035ad0049d6fc609714b39c99),
  (0x279d5411b4a13c804a360d4b6451f0745e2a9,0x1a35c60008f0f2809cd4346c4c0011a111800355804da81cd1a36260008b088c001aa40328e000e381d8dce849ae6b2538f3800511735939479c00288ca380038a05ae06000a22a8000e2810e1b194ecb9ac9523ce001490da030005243f8b86e267a74000008a25c25d956296c016aae32a57edce80c6e000ed05b3e1a1a31b8003ac10001d60861618891a00f58f88eb64d0272c001ce0af32031a6a5b3680d63324ef73b9d81b31cb4751c4474051a81a01c75528483408eaa5090),
  (0x1c2c6c5e837a43333d3b2a2c3c3f3c1c8,0x3417a2834c501b5d143400011105ae3000444102da91a3495b8900023c2095c3c2c24d8cb00004f16e440008d0823b0d5a5f65a0000268b71200045840b76958e5f4ed8c1ee3283f2edb9d6c2bfab01ec9ad81b7846714bd2db05c6500375ff3a30c51a1e8681c76b4a2468c3728fdeaa0326b6c067845afe452d98145a3dcd0a39d06e6a0),
  (0x55313c3a6e7578d6943441242b373a388,0x293c001d580b5f94106353a001da26a664d601d2fd8c57a52c30a45fb18af4a74d7180023c3ca00003d30116c50d1b13000468446000dc60135a057468d8980022c2230006e100ae3736926b9ac94e3ce001445cd64e51e7000a2235c0c0014455030d8ca065cd64a91e7000a483680c001491f45c3713053a00f097624fa5b3026d5c654a3b79d0096e7d0d0021556491a605963e178993402733be6c9252c026303c195339),
  (0x3a404f4b4559879776a5ef313a4e7b368,0xd0079eb07c0c7234039064dded781135b0179b1c6e6e65fb316c0065c8e27e57bd951d0000d050059829e068b855415f0006818023d834000042a0400020980be000d0100745d868f80037f805ae180025434a00003ed0114ba8d0d90c0012611280037e804df247d34364300048844a000df6019cb00077202f1181d25cd64e92e3800565cd65272e3800564000041a05ae03000567414951c096740ddacc8d2d3b0071993c29dfce8063700076202ec92d1a0c6e000ebc0400075e026a6e6418934007d33580532),
  (0x2936393c1e2334813b444646373e4c298,0x69860d73ba34d8655a962d24d361b5c71563196ccc3976b384b94eb090aa1ac25859a340a50b0ec40935b6c0000fb0400004d85aa6a83495c65444699d813feaa76c18f741f56b5aee75b6db06ac21f532d2db6d8377fde7d282e75b064fe7b01b268d86cdfd45a51a5b666db548ac201758f3a006ce15d0),
  (0x3845421e53723a843a37443a3932543e8,0xd6c243c39456a4d36607af499cf1ab96cc3a65e9339e3573a30a0986c6000110816122c34aa8d116300008f82c000009383b8b2d346a194286cef12d9d040002888a004005085abef12ba759d9836930fac14a75b31bc36407596db6d83d542c0feb4e8d83670d8fdc65b30c62e1b96729d018671cf04934d80002342c24cf158acb36c152c77d3ade9),
  (0x557148546d353062265a312f4d9d6b378,0x35b6a045000022f808af15a82000144450020029c2d5c4cebdd410000a483cee9c09d6da80000442045b8a55ad80000288e8000047c10ea765e4eccd9c28ce3f675b60e182a84b6db600000525b7050a339399d180a274eb6f40000115055415274749db027ff88cace032ffef45d9d6c958000047846930a69ac74251ee0013c5b61d0946e0011a119e12e6b60000268b000008b0e92da1984ed98652bf0bc09),
  (0x6c4d504d326d8a874d414a3f37503e438,0x1b0000848204fde60724fb4000e3ad8217783139d078cc4d6d82d13024583a0c8a2d803cd4f40cb9f5a638e800513cb3991a1ae60008708253974ff790b0e4d000010a10d7060009e26b9698f7fcc408b5cc001061d0000026889e073cac332798ec0bb4716141fcf24d4740155d20280b9089a00c9a11cb9d111d31531a11cb9d111d31d3c4003f1017c1a3428000ce7006505161a8880022b02087c6d8a888002290207c),
  (0x5521616de1d8f4d035222512c75448e0b4569,0x1b1635c00219030635c0021902063700071580315546c22c000262088a00010b810915735d4d37574232637b8004f85d263638004f864c6b80042a041d263638004dc15bc035809520000288c22c00027420000274200010981d000001350524a08a6338d802bb19bd1aa75b6a81321ccbf65b6e931a8e00149035515224bd3a01ba367c82d2db302fe3378214b79d498d700081c0b07498d8e00132187b8f9824d671635c0020503140008140b6c3363a9deecb600010181d00000268a5b76798153b7040008040b84000402042606430915f9d360941b7ddc24d0c4c04004f12f5051850cb1b301001345afd0ff3929),
  (0x15924924d451e90ee0638c204763889558a79,0x1a3340536c0340001b9600a480bb01a22814000c1e8014c0d4c14f1000f86011bf068000411016b9800208809e2001f04023e1a1ae180024e0b8a000306e007e142c688a6c860009282250006e080262c22814d000013e184580004f84d90c00123044a000dbf00400004c4188c0da94001b7a00c2230000ace80006de802ca0000259022b6a3b13ad564a8df933cd65272e3800565cd64e92e380056400004c85ac6ce51c0026420db76b30da54ecc6ce58c00278b061bc664efc417334431b39470009a20d2ed66152a9292a3762cc67270008740a2e9380043a05b2180024884e3c37924e580038b4010e96000e2d005b218002528a6a5824),
  (0x122948743a373428598f36402a363d438,0x34038d02951d48a6ea0000009b0b460ad508000288d2740001445a12da8f44d24c1b24a8f3fb3acd813a23d2e4b36314d11e97274ca0f4d6d35980000990aa0d509213259800009e200001496b81800292145092132759b057dfb40b2d99815ae16c3f8b9d012cd66c9346d858e7a7d32cdb0c55ca4dfa34e84300a213ed71200),
  (0x946637303f39303c2e282d3d464012168,0x68000013c5ae0c0013c4000009d0bbb3062d96cd86a61000268d2d7111e3153b0b6b637f4e1e74037e28d29935b6605aadb17ba96c0160ea4f76ae74027dfbffd9340034d56c25474a91aad84a8e9d0981d3490d1806074d2468cc65c65cfe95934db30ccb993f43052db30e89cc9fa1829d058341f70),
  (0x376b72b74d6cbe38ba9b176ab9497,0x340d54a682ad703000508494118435408000a4b680c0014c53a6d7f44e80288f3192c60c26c53677e6758c09311e48258c1476003130130f8851d99ca20011a106a353405a0535500858c0daa4c22600014900a58c0dbadb058959012cdb60ee55debe33a9143626a86800011705ae300045c1123b0cc91a09472b5c245dd62a4),
  (0xc7514c54495126413431a7584d4e2f1e8,0x129b20a5e8e00524dca6c8297a38014c424f8680de6eea02d474606e938f82b73842945b0afed64110552cc4e3a3609792d59303ec13545a03e5ef9bc99eb6951d8433fdb056f258cb238e844145ac1a1a14000207808b0d000008ac0838de51a2bc54366800009d0c22c0002742000004ec1000009e82d7aa8446000159d5412b5d4d5dd6b80c001590eda8ba4c2230000ace83b6a2693b01396b23c255b51189),
  (0xcea91e1e528387314c2b34333b1c29468,0xd9c00012b040000958319320a5f1c0099082a0b1c008340adbaaa0b1c0082c0eb5c06000aa2aad83001058100a665aec544a49b150513a650541638010281aeaa6854163801018135c0c00144550088c9ad80aa2c700201023680c00149479222213ad80183c0812db0000139050a214299d361291e569a3611b0c4f625a6c2494c8e26760c697695ea4b4e80a6146817111589355364a13d7e82a632),
  (0xe9e7bdc955aa41af7aedc27067e97,0x6835c180026424a009cd4624704226b600d9860009e28c833b3045d9098b601ad9860009a3b28ec8fbfe87fa8edb602b3f575cf49125d3b8eb600aca1140539d189ad981a5f64561ac844a516cd80b1d152407325de38e84b2845717c626235b0251e16ff79bcd642e26b6c08daeff15e4c200d5645eb6048c3de331559e1221b1d8172ef0bf53920fe84a7f1d02c1a0b60c0042605eb0df1415058e0042205fb1b2800025a0b282d8300107812c),
  (0x4f5330382a52575d353823303f8b21338,0xd8494000288aa0cfe1758851400029210d7220d2759b12139844b36c0e4687cdb674a5006a594d000004d840d4a1c70c4a1228000567402851e100ced8c0000149198a6014b06a74db1310dff365b6c05b7041ff53a00ac1dd3401621c030cb66c06b5432afe14ce310008cca310008cc420011907b617724d022a6a868228b1d74048),
  (0x67f0ac7f6c4d174f242d2550538d4b368,0xd84a80004f8795c5485d850dd9b09500009d0800009d0800009a82000026702d70600099c0800009e4086db09140002b2427400026c2aea4a9840009940a8f9eb90a50000990b73a600002b89a11501b6139700009e33400013c40f4fff7214a0001344108a7fba94ff37562b5c180027608d30a6b06c19856c0d70f300b7639deab13a18ad70600099822cba9aa8254c20004c41434baa930928000524000005314c20004f854d2eba154c20004e85a2feeb6010f2ae93cd9),
  (0x5b403e294a3024243034213531543d868,0x36908ad98c0049116bb85c4edb6c3728a62ce8ce88400041c147f51a1ca0f5fd4d0000013a112962f2eb4a8d96d4552649515e86649511ea67401562300a4b6c1e4abaa616740ba5ae9a6d83c88d4592d84d8fdc6a0ce8b60c0041f010b7a5bd06808282be0efd6434000047e056c18008360216636bbce3c8),
  (0x61998868030139d0ad9b09876331b100aa4e9,0x2518516cf1800a4c28a0001495d060021b0207ed5ae0c819ce81701800864083b706c9b72e5b04ea6df0d4dc6847405b06002150200010a813c4f372054ae83001098106f6ad706256e7422c200021103628db8d422b6630012e1845ae5b37800970c56c980083c0c22b663001290496cd5400004a85ae180025430800083408000127045bc55200002932a6000052508ad98c004986116b96cde0024c315b260020b0308ad98c00494126b9cba6c2c565d69b54352da02309c19ba3f7a0033b06978fd5d08cea100010081161946b108ad98c0048847586535830000434131c8a61a),
  (0x55a69ad46e39a11c3a4b1018c498a26145249,0x6ad8300106c045b060020e4022d830010da015b8350d000083202242800041b804000086b0095603a356c180082e020000123815b060020d4022d830010d2012b2e6524d946135b3c600288c24a0001446538456cf1800a22ad2ad830010540400020a80a450856a57a2688ca5184d6cf1800a4c24a00014994e115b3c600292000014900000a30b5c0c0014615b0600209808000413010000051c100000a7834457a2688ceaa1280008220222f88f6d43a952633a0000a484a0002078087c5dd8a09b73a01f7f39d032b96dae0300102c061000102c042d9948ffd17423a04a01e23db2f0a519a80002b309ca2b63c6002b3a000014c42a40ac0c57c8d9ced8cce90b66c79f5ae68dc0062380336e00311c0193700188e00c5b800c470060dc0062380204b66bd07bde75b6c2d830010a601000085300816cd7a0f9dcb6d86ba0c00428805408000a3097da82ddd2eee11d946135b3c600288c24a0001446538456cf1800a22a8b60c0043a0400021d02f11ed974d2),
  (0xd7e3c398d3abd7c3933df7ce49c57,0xd6c083503379e6746958b4b6109adb6cc31cf0372e68b0fa667ac0185b6d988932a67f75ad72a1e05f0e143a1ae1b7e510880d0863849ac207e510340069f98c6ceb0f5220d00f890f77251b08def621a00bd5a1f9a5ba5d20fa23400d631d603d625b4c8c5f89a00b4d19d5bcd48bc55623085a01c60ab1d6bb4e930179a818462d0100549c85e3cf998850e8000c670040ce01a0003194010380d0581ae828ec0a6f02b160),
  (0x3ab98586d18d302e1d2e705e5c4134288,0xd2dcc0038e0498358b53e0eee0047858b541eeee004784b6060023c3ca061a316a7c5ddc008d085c430011a11ec728d18b53e2eee0045842e218008b0978abd34316a7c1c3b8014458b541ee1dc00a225b00600288aa50d9d7258b53e8e1dc00a48ba00c005246d0a39b459d00186c5ffb2359e0b828da74007aa1b4a078a8a346800012617c18000930805b0e112687c06000288aa02bd46a165be8300014903ed2d6d8bfd3ad9822712442f1d2c05d61d2a83b9d010181848),
  (0xf95e3aa68f1bc3974664c9f5a3bf7,0x1817401800a491ca7de380e8a51e1523acc0349f429f10cdd87c882ed39d5d9d5fae548e9c54ffbd01a04291621ac81a07cd8adb098e41a06d8adb098e434000fc3f0fbfa0446801f9fcdac947c34c4d3501a8393c8ffad8e516813cd1fd5fd8e43b38ec1870e40c0f34640a8e980db202a3f6e9a7ee2cd8c177c20ae2888767e4756c6001cb02b0a1c0696e6001c90234c0),
  (0x6589c264f8b01c406d6eea2a54607,0x6b61311b35b659816c00c00567436dc2aecd4ed8036d991f254e818623dd1a0eafc7493585b18007682d8637dc009b2c2d8c003ac16c742bee004d9d04c4a0d0346250d046251a4a08cdcbb4d000013c632c00013c412128d64ad801800ace86343a42326c9d1bf469d04c461224d00b600c005115437e838432),
  (0x54347f49655d87544a2d98402767a2c88,0x9b3b001cded75deb4f1d1d14146c14b980d0001c180ad8c0038301000073202981a39000702024853e60d1e8003be04e7e00040e04eb86f28e4001dd0200008140a63400009508f4001db0273f0002030294ea6805b00600288aa043dcd5d006002923f98f9013a00182835128cd400015984e5173df800159d0102ffd79e19db6c13677a9a8aa9de505c7751a00004a856c06002542137ebd355845cff00024c308b9eb67b00126109484a9412a4ca78000149845cff000244308b9eb67b001221091f977b59),
  (0x62b593c34914db5ac9fb276f21357,0xd8a14ce33dcce800300bdc934003338cfdb2d80236a5be474e9d11c54340066e2a341943b4b69a0a8000c088011a1f16a24a929ceaf7133a000af67fad960042456b2326c79d00116eebd493435068c75e9519511d01172da0294e6c06e8b5ee86c373a0039b89edc52),
  (0x4855524117205186822c2e231b83508a8,0x1a00c1b1d0faba5c289a604244ef02e6ea22a0e2d81220afafb2febd682474297800c1c801381a083834f1484c36948b1ea5e70023a0871b2800024c30960001261000011b0474aa6815297800c1780100060bc008d10f6b5494298f8f13a000413d0c950c13d0c9d039451a04a52f001825002000c128011a3760d3400000013c509c29304a68e94bc00608400800304200410ec5e5d9),
  (0x96455582583188595d3c3a272e3a38238,0x1b362d508bf9c0093080000498584192a3e34ce82410004885b8c2d358c0000258b08511e9825b60fc006164008000c2c80108525724ce6c0000252c6a163c761eced2851502b4a340000930c23800049840000123047490d34844c000288aa00f48f425b70a1800052410ce7472159d6c30e756f97e32d98c51aadf2fc674251a91746b60965b5249ad8c44c312f7196c6ca461897b8ce8007f268),
  (0x2c37297637553ab7ec434158454e8ba18,0x3400e8691c9340036b6ba6a59532dae9a967483f001879002000187900206f368d01cadd42b6a49a0a8000013a1d8dea8a32a4802bb5941e4a758b5460f39c00a22c5aa1179ce00511150bbcdb1079e962d5183ce700292c5aa1179ce0052400000a4ad803001491730a3a75bfce9b66183a2651a7d2db36280e899469f4ce5800c348010cd7f8beb268314b618007bc09634941208002420a1a954d000013c611600013c412080025c2d182f5088c0002b3b07e0030c200400061840085b51ec9),
  (0x199547e391f1c0e0a2a3ee5f92446a9e30ab9,0x68546c88e9212a4b5c0c0014929223a484eb66c0638ee1d032d9b054c1c5cfd4e81b02848cf1d901a2d86001ee80ba0a1842ae8d3c81a2de6001ed808d67705cf609cc41a2de6001ec80a0fc00624400dbeee3ce3e69bb886b16a8c1fce00492058b5422fe7002490307e00311e00795c5485000623c008b18681895268a918d88d62d5183f9c0091c0b16a845fce0048e060fc00623400800012a1000024a08000123815b0180091c0800311a004075e20ca3b11f3d29a26aa316a941fce0048a04481000914092c820009182dcb18ea53c109ef56acf152462d5383f9c0090c08982001218194f0000298cc20009082d7b7bee2f041af3e8a5f810e802b2080025c3aa79e2811d29496368810a53c0000a4cc2000950e8c22ce2a0ec6a30e7d9230d25800c418019cb001883002c5aa507f38012d049020012d04e338b3cb058996f24cf16907e003102004000310200410878796e06d4b8ce88),
  (0x864d3d213630206696212b373c1b242e8,0x68000013c5ae0c0013c400004e8470f7b5ae0300056740576b709db660698a535d6ce80f7ebd3436645828f992d9b52c147cc9d03df974d04d8f52f38011a11160a3da4a6c7a979c008b0d26c7a97ce004a4b2ab91259d0132014686c43e2774d66c10b052a525b1b197a4a2b48b3a1209434d88704a346c65ddd3b4),
  (0x35371a267f81342c27323235203358488,0x6b6306a1ae644b6d9b272a58164e86eea1a19405dd46b06494b9c00808321000808284cb1f4d6c19252e70021c321000870a44627497a65292a3912ce576b3740b4eb044de868d6c10f0aad0935b0586a473b2db09a8c8159ace834cfd0680851114cfd0d000008f82e2929d9cb8c8d04bca35c1d07712a4),
  (0x3b3d433d4411546c5c86832a3240272f8,0xd363433e18df4c9a55b139c0b7dad2a4b635bb4d6c9f073ad9a6ee8dfdb672d8cd2b4df10bb3f11d0b06c8a63d4b9c00834090986f2800022e098f52e70020b024c6b663d4b9c008240ea0350a6b60c9a97380103819880040e04fcfb8f5b30c9a97380102819880040a054cfb8f75b06adcbf4d36002128d84b6cc06e8b760216a758c0ca1d46b6cc45d81b4),
  (0x3e242016a44b09249e44971c6931d0c8a6349,0x6e4200106406480010581916cace3b4e35cf52ff00209026b980020902073c4592cec6740001446139458f52fe700288aac7a973801038125000081c0841413cd89467400014984e5163d4bf9c00a480000526538458f52fe700292c7a973801028100000a62000102810a28279b13a31ea5ce00406055000080c085760541b2db600004b16454b9c0080409917a97b80100813a9f4825ba75b6d8f52e700206808000206808175f9e432db6c6514b9c00816034100081602659293cbeea758f52e7002160b1ae7a97f8010b0449451a4adf2a08001090529bb069a8498f52ece004f16e1263d4bb38013a1324f52f70020e0a1a1293a4b400004d16c00004d8504000828249293112cec19add9d3a0553a6336e02c01269b4100021c298ee26fb2d8d3918f96659),
  (0x251bb884a28194b45517afd0f13555f5c4609,0x69b02639bbbb70de0c5b6000009a2106c9aa0fc2412d28d21800c9d8019c300193b00328600327600630c0064ec00be1800c9d801361800c9d8014100193b002a8600327600641c51483a783d8157d16b6039cda8a380c7089ad95037658b77d7694c5b00000a481598035e761c8751d6d83679264b7dd0717828b6c1ba44992df741c5e0a3bb0b4828d58358f52e70021902c6b9ea5fe00432058f52e7002138090b86e8a00010b816b98002170200010940458d9400012b0612c0002560b1ea5ce0042a058d73d4bfc008540b1ea5ce0042301252a9a06b8180029434a52f001927002000c93801043dad6ca309b1ea5be7002a8c2450000aa329c22c7a96f9c00aa2ab1ae7a97f80108816b980021102094000028c2e331f1e276db1ea5ce0041e04000107811ae030005716b818002842950acb0619f59b5c06000aa200e788be19),
  (0x8c1c24454d4a3928373c212a3146763a8,0x36d8d9452d380119a04002328792948c81a740529434308694a342500000416042529a004c80004f16e762bad04c80004d1d71d9d273031ba55319cb3ac302ecce9acd8201fea4a4b6d819ac28021f6740688aa1a048bfee246872862ffb8934db50cad75d5266b2d80000288e800000a10bb23268bfa760d5d5fb07abb9),
  (0x286d773c764b5752363e3c1f2c57aa3c8,0x358cac45a5342a000046604000040f0110e3f580a0400231025040002932f2436f275b36d9d206f624a33931ea5ba7002b20b66c040dec49d3500000407010da8e9ac0132000134635a8c3a4b6009900009cd2b518749d66d90d2e5b8935b36c8982ebd0b2d9b6d37222f5699d1829751a30981b1249a150000042e045d968eecb28a5a7002320d020011904a08000525be04ab501e9d6d8035590c6a52),
  (0x199799629188a456281b21080aa5049970a19,0x1804b438f05d67653c0000a22a92a940d494a94f0000292000014900000a6200000a30b5c0c00146102a58bbacd826f7dacd826ac40d44eb600968f6b600ac2b944eb6012319d6c01fe2ef33db3a297800cc680100066340087c14c9d741a3c28082b524eba1a10a31ea5a70022d0231ea5a70023f02db2c06ae646ca0000978212800022b02000023d024960357326ce0000968200004b4123263d4bd38013c58f52d3801148118f52d38011d814cb9635075e5ac7a969c008e40800023902000020a80850cf46a859223b6d8f52d3801128100002250203e8e16cf3b3d31),
  (0x6fab464317124c7c474a3c4d874250248,0x6aa3611400084c0c9b6f235f2af2a4ca6c7a9793801491b08a00042205d5bc076fc5023a1b075d58eadd9d1160243ac89d1993831d00d31a0266835c0c0014616571474a6c0000ace855ab680c00142137e52ec6d01800298bd4e2dd81b406000a22f46b37680c00149d404f74544a000010d060969549844c00029200000a62000010b06896974000002120a5803adb02280010705d5c8749d0012a8da),
  (0x3151372732848c655b224d342176554b8,0xd80578be0e6ce80000020bc020885064b6139024612034e80614a528d0ca2286b4a53400000990b5c18002642000027c21a52a1118000567400004b410000104a01147e3767ac0d730004050170ada4b93b30000020180c4c483ffe674036edf4d1b0000040e8041bb7d6c00dba4372e4e80d902d34844c000298ea000008170083205ad042860001445ba431c44c286000149d0fc6f859),
  (0xa4a2cda4e1789cba76478b44c30108ad12249,0x5200002932a6000052463d4b270024c2c6b9ea59f80126163d4b27002470231ea5938012240669401f7463d4b27002442c6b9ea59f80122104b7542230000ace80000213402149977400001cc60085762189cd8a57c9b893a0f854cea34a531ea5938012b044a33a9ba8000026c263d4b270025208467542230000ace800009640800008410085215dd9802b69684e8302dccf5b03719d44393a036f534d04a026f535a0ca2964e004986808004984ac34e34a09d20557b59),
  (0x3415cba37280dc60301b0fcb4ae859ba56e19,0xd35c180027c3ca0000f5046514d6a06cc30004e850d03af544740d9860009b0b5c8dcc9db017a55984233a0d9860009e2b0e21725eb02ecab74736765c1401b98a75b330cead7d35b331b8440a12db6db112343416b3a14bc006016002654fc1206bd05297800c0240040018048008b605699f5d554a41a000087602d7300043b01297800c01c0040018038008000085900985aaf658704434115a143c15aa9b3891177dea88d18f52c9c00970b1ae7a967e004b858f52c9c0092c08c7a964e0048d0192a9b3891177dea89aa800004a85ae1800254200004920400002458094c849b1324ac40e2),
  (0x6b7e788f2f3672303472b43e3c3a381b8,0xd1ae06000a30b280003ea046dd529b00002b3aa81b406000a10a1e79deec2230000ac83680c0014c5edbb564edb847000094828c1e7001ef026c5da2988993821458317baa8012c94166d52653c0000a48000000531a282cdba0155018f225b6c161e8df8b3ad9568c1e7001e30212c5bd9d1096d0898000525a1179c00784090898000531848ce8ebaceb66620eb7d0b265b66628d5be85933ac3094adbbb9196c30a456dddc8ce814a28),
  (0xc9b3eb3807956d409954e66f1df97,0x3600000a4800009b083539382761130000a22a800004b8420baeb6dc2860001492808004a8445a4cd493adb001eeccc4b6db3620c3c7965675b019d4d36c0205f6b6db6e3079c0078e02c89a9b6193ad804d51adb0e89aa68150116cf5b600000a48242a77704eb360087d8792db6c0790f7f8399d18502085f04891a00004820611c000241020217c1224),
  (0x6bc5662e2e596f85693e665b506b23698,0x34328715b218002520b75b47f9268000013216b830004c84000009a82d90c001270763a50bccb555b0c003f1011a6ed6a54ba938ccd49d68e463335259eb9d00d90c0012e1cf42c753268db55b0c003e9011a79bc80d2d2db40000288ad86001f380869ab13874fce006b86000910a9224c2d3a184746c06ec9b0a2072cd800000491409224c2d31e04672c0060d20020ce88d11326b69156c3000f740471c6b622800009382b618007b6021cd06a06dd5ad80000288800009d0848d0ced),
  (0xeaf79d9c65773a7e3a505e947d7e7e828,0x1ac5aa117f3801274058b5460fe70024e80c1f800c27c004c51d05016546b16a845fce004b4162d5183f9c009682255b0180096820000e038010c5ab4d36c5aa137f38012b042e60c004ac133ba240c96d8b5426fe70025209a5cc18009482795236bece6db09080012616ebf81de9ea75b62d5093f9c009260203ad0bb89269b024b1bd6d065b6c5aa127f380123c0740b54489d514ed80b0bb2f0c9f3ad96c0600254201289d1adb0b9030012613353e8c926b55b2d86001ff80ad80c00488459c70f1e196db000002925c818009626a2094114a75b6db8c1e7001fd80b6e339b0b8d8d2db6dc22f3800fe405b70b7698d95dce7483f001840800b5c30004ac1b1401fa8),
  (0x191d550741ea9e1acb6b980de5e168cc7e3e9,0xd84a1fd6c90a755316a8c1fce004885b12ae33166529c22b678c005258b5460fe700258b625912fb8453a62d5183f9c00922d9a6e4cfca8a5b322604fc393179de56e1179c007ab008c5aa117f38012cc059a190d1a00004a858b535d183ffc009282c5aa307f380125058b5460fe700253025c67e824d000024c2deb08bce003d380462d508bf9c0095e036fd28de652a500002b3a00001445ae5b078009082b60300121042b6cccce9a63260000a4b6698134e83b3e7528ad98c004916ccc9b69ddfc294e000094b665dc638d820c73ad851c5f048d36239e5daac9a3667ce0bd72bb4b632ae3274916179),
  (0xd0320e4df60d42689fb8d92045d0232d286b0eba,0x1a6c06900d7125b06c92822bace6c00bb19da1da7611c000242088ad70c0012d81d850000f9e0164145c0ac428217b646c22b6630012e15b01800970b5cb60f0012c815b018009640ad86001f3402b60300125c04b60300122a0159b791309ba4d8470000950800012a16b8600095c0800012b81540003e5804000092a020000244c0256cb7547cdca115b31800930ad80c004985ae5b078009540ad80c004aa040000292b618007c900ad80c00493012d80c00488804a32587d10aa11d94d6cc1800a22ab16a6ba307ff801298162d5183f9c0094c0ad80c0048840000910c60f3800f8e0162d5183f9c009220262d5183f9c0090f00c662374eb1a529c22b678c005261130000a4b16a6ba117ff801288162d508bf9c009440c22b6630012c611c000258c22f3800f8a0162d508bf9c0091e0262d508bf9c0090d00c16eb0c6e5b9ce8dc22b66300124611c00024898b5422fe70024680b16a845fce00485804f6dc1a0d7a796e115b3180094c2380004a4c5aa117f380122c04c5aa117f380121201a2adc1a0d7a79d6b96c1e0024b02b60300125815156c3000f7e0116c0600241c03168f297edd235ae180024902000049204000091820000487010b02d727e5f2692b5cb60f00123815b0180091c08000121056c3000f760116c0600240c02515e92b365b116aac5aa307f38012e162d4d7422fff0024502c5aa117f3801228100000a6308bce003dc80462d508bf9c0090100c95bb6ad6c385818eb16a8c1fce004a85b00000a2218b5422fe70025f80adf199b08d4f8551),
  (0x2d6a22474e82305c4d36362839441b208,0x1b6ff7eae9e9c83f00187e800b600bfde8f2aa742450678d0000024e08115d3a9b0898000531d414323d4a6c0000aceb70a18000511036a9c9413b61a4c9e8a33adaa00001321011100e3625b6000001494e77871d9d6cc05b9283acb60622d57a7769d3601da1b4d6db02eba387c96db61b34695240f6ce813328d02d7974),
  (0x531d223a516d32385660a260832e573a8,0x3600004841037ee59d474e806b2a3403d7634d366a0f601ac84b6000005113564a08a8339c1f800c4540040202ec676abe9d362db8e0cacb607ebb19dd35a746b860009282a284a6968d6506c86000918286b4c6c24d0000132184580004c841b218002420b63a1796ca680002788a8da6bb5a789ba68800026893a600002b227f19ad530a7cec66e0b31773a0d90c001221682f151993400db9ce3700d2),
  (0xb6d59bb910d146e97192e66a1bb67,0x1b3400013440f98512df8ee6dca182d106e23a0b111d421e935b174130a20a796b60cb5a035ba3fe08ec2c3a5871408c631d07141a6340000092822952994d21130000a63a8000120810384d5ad6e1430000a2209453a4889db044af7b7e6740017e5e592db60de1d04533a6c03ae9e9a6d817dd1ad84b6c68f2a47f219),
  (0x2645311b2f271e1a29412c4f679b22418,0x4f8740ba0bae0300056742d4b0dc618d2d77b24e86b54ad6d5036a64bbb0b62e002758a98c9d06a9534db50daa55b00000511375591ddb195c80249d129e003149001cfe5f5eb6845e7001e7a0086b7221f2794f0018a2800883f0018a2800b6058952c078ce9283d1a9b3400013c411f46a),
  (0x8424d5e2e318b070631c8e4f85f2c924a4839,0x253c0000a4ca708f800052613c0002560929e000051414c400091a02944952b53675584f000094824a7800014304d08c8532ed952612c00024e0800001410521000244809eff8af5de9dd41df1ab84a889b000024609a359543f70ce97eff7c734eb60adc01394996c253847c0002936c9e049129d1b01b9745c3696c63166c8eb6de76119620012c6408004b103e429062cb613c000248820f76bd6a034c2780004a40f8ce14dbe8e76615ae1800253020f1a62810a908001288147e692800009882000009f8290800127813e),
  (0x2588cea330f0c49a63180cc366730ac64eca9,0x1308001350643d17b967401c2e2d6db16a849fce0049c10353b538e72736048502e78ce80253a9a6c6a9a8647ad36000002888a936ae4e3707e00319100100ffc9a619d1b00806f812d9b01cef0c0b3a0361534d8b5424fe7002488042c2ddd6d8b5424fe700252014b0b777611c0002410210a982ee0ab618007bd8021ac7547891b08e00012f04000097820000491016b860009220200004b5015b0c003de40106ea41984a9355844c000288c2580004b411c548400091e029bdb45cecaef2),
  (0x408777303a3690793e3a2d684d9a34718,0xdb61a26ff47ce8e9d422600014212506cc30004cc1ef935025ae0300056740018dd80084aa25ac6741bf81bd2da7660e5d2944d7b9d6a02600a88ccb40000288b6845e7001f520085cb2781838a76316a7ca3ce0049a044bb245b15673a36123b97ccce2966c4a1ab8ff5673aa2800855ccd000013304294000009f82972a8446000159d1a8e8cdeedeb16a849fce004820400004f846345ac48e93b33021e8942333a600002b3a0000026e085623b89),
  (0x9b5b583d6b2a30ae4285639e5eb3ed7d8,0x1a316a849fce0049b01650b90300126c05f165d3406b30800132123c45cec9511d9840009e27957532ececd86bbfe1b919a716aa4a7ce004930107c821a61968077a6b049a00ecd0cf2658b5460f1ce005658b5422f1ce00565a0bd53ab09954ec6c41b22d4218573a1ae0c00131811852d86001f86008d214d2a1cad9860009840a110557549844c0002920000014a16cc30004fc15220aaee8195b30c0013d0510e28125b07e0031c50016b80c0015c75000638a00204ab74dd67462d4d7422f7f80139058b5422f7380139048c1e7001f7200918848fcb38c5a9b4845eff0026e0a7eca2157ae9),
  (0x81b894e604d1593a295c4ddd0ff128ad528c9,0x18b54e0f738013981d6b80c0015926040027302000014105b30c0013306912d5f716aa41ee700271025008004e2069000014e16d030004c416ccc79c49d20fc0063f6002d7060009f0f28000c7ec00404fa9a0a8656cc30004e85b0f5df5496b81800292000002842d9860009b0d21ebbee8036618002643101503258b5424fe70025780e8b9030012bc04f2aa9d7d977f40a6e94d27800c7bc004c5aa707b9c0098c0930200131814bf9fd6f2b16a8c1ee70026102c5aa117b9c009840c1f800c7b40042156c03001308100063da00201514d0c5aa707b9c009f83a93020013f06307cdcd64bfc0028b1002e87a59ac5aa707b9c009e83a000014449810009e83183e6e6b25fe0014578018b8fda1272aa9c519d00efd2f4258b5460f1ce005658b5422f1ce00564d0bf2a995419db00003f5c0116c030013505870352a7ca9),
  (0x218f8ae562789c5a42289f1627c574b701f39,0x46597d733d3409251d03a9d5dac8341135b360ce4de36df1d2c1516cd874349bc6dbe3a582a3a39400a3ea002985400343cea3400686b40e09003508802ab64c33200d054802885e84e8e5c806800034a7001bb80514d06f9fe94c4068b61800780400804028000d294004d81a775194d510345bcc003ffc010ddfb3e4affc3fb88345bcc003ff40141f800c81c004f025867a1acfaf910d62d508bf9c0090100b16a8c1fce00480804b6030012020102050b4050aa65cf855e968b6c4692b16a8c1ee70027702c5aa117b9c009dc0c1f800c80c005ae0c0013705c5b8500064060021605bb8d2809a62923ba26800009e2c5aa307b9c009d40b16a845ee7002750307e0032010016b830004d4100001350400004ea056c030013a81000640200201617ab6d5efd22026be2),
  (0x3040424b4f5a1b21232a303b45893e5a8,0xd15a3e3a6520d6c1672c1566cf90d6c186267de5562235b06778b571ee9be626b6c1d0ecc12d406c0a2db6c105e69f3400707921c74e5280681b94a0340ea6da0681427da241a00d377dd321a0068e29d92ad23465073e8005679fc9a00000990b9e300026420ea1f45736ea22d704407d26eda0c76db0699d9811e914b3ca51),
  (0x242e36296f6d9096aa53523b4b5454538,0x492a5c60ce8124a9497b3b1b39a1db4fbced8a0d9128340002120b5cc00109042c7a90486b6d7300041c1a50712c24ecad235b00008282d70c001261069a6b348def21135b6b98002060aa000048840366579b2aeea62d8000404100000a4b5c30004b1013939c58e42591475b18fa1757cc26f0b0516d8ca342eaf984de160a3ad81ca7448f87235b081a80cac5fcaa626b6c26e1757cc26eb10516b6c03c9bdf616c82fc38ed828c40af443e696d291),
  (0xe22a0a5c3c8e46439188f844321708446389,0x1a02c579af8940005115795ae06000a7080c59cbb54a6f8f400052653c0000a4ca7800014a194daec6000a508253c0000a0832b534f7556c129e000053863624bea92000014216b81800284204b938f93a6d839b8953692d6c247ef33267360e4a3f7a0033adb036d892dad9b60994ab25ff67404891dad6c0f96d2fe27609253a6999d0088fea68048bcbad3615525b51549),
  (0x888a3e1123274486333b3440283f60498,0x6831f132302811c6280008e296f7fae1326831be2646050228c50001145f07f804aa58c16302c46d0cfce82c34c0de5d469b03e2d34d6daa2507086cf012db6b818002926b81800298834c28e6da675b02c364535966c112ca1554fe9d6c0186c890b2db040d5c659fd139d00c893340d034288bff4bba41a00000416042e60fa1bc4221a00edc18ef2394c188),
  (0x46373e3e423d45464e32c7c68a7d7c298,0xcdb3144e0add43e4e740254d15acdb269b0466d417f2da5a6c132fde4f04bce6c15c934cf68f223a6c2533753f47a4d66c22f57e3d01ef97a6c15980e4fd0d6239b606a32a0251edbb98eb2828ad6e0a1af81918140890be0d7191e14089083e06460502260c6595ba347c0c8c0a0444100004441064014078c0800078c08c3b9124d007ccc8c0a04786680008f0a74ea5f9acbe66460502343340004686993a97e6b3af819181408b081900501fa0837bba1a04ec7c848),
  (0x3b2464506a81c5847d36220fe3f1a920dc4f9,0x68640501ab40226140003d901100a1a0001aac020c80280f5c040001188133cde8d8c1f2323c0a04e85f1500013a18c9f0323c0a04e86941900501ea8080007aa022a48ac9361250000a22f9460643c0a0511541183e664781409b0be6a00026c2fd39c333b28494000292f9460643c0a05240000293193e0643c0a05241183e66478140990be6a00026434c9ce199d9d008c9f0323c0a04f17b8493fe697c45000159d0460f9991e050268be6a000268dbb21f3a1273b08c1f2323c0a04e6329d37757c5511d84a80004cc12531409a2b25464d0109d000098833400013c4f75306a7c5284e80004f87668000268dcbe08e6f8727f23ef89ffd2c4c74036778339749aab6084d5fd61affe5498494000292d8291abfac35ffceb3661aae20d2876f622),
  (0x9159624a58675f68755f6b68276053668,0x6db0cf80c000525e5763a3eb945c2a5f89bc75b60a153a89dfacaf78ac5b6c103697733869fd5c42de8e868e4e075896c35441acdb1d2dec78d12a6bae21adb36db7d7dd88f882beedb2235b7a8572ec67efa5cb6cb626b6d81d91fd9fbe420099969d16db6c36d1de81666dfd9bfe096c7c758033198e6614bfe2a1afa26b600c718b0799dc7ae2f4a47e2d803a40c583ccee3d717a523f1d35028de01a000359804640501acc02f01a1901406b10087415030340003578041900501ed809960),
  (0x24160b41b130ac7a3920114a9221a908fe5b9,0xd6d98db4e4996725e4d6db6db6d9aee5a46b2872db6db6db96b93315429a0474351406837942681ba2839426835b052867fc6db21ad80318e441348d003a507fe8719e4d0c0968aebca795116d8d1370e42a9b75ec828d2380068c0ce380068c0ca380068c0c2380068c0be380068c0ba380068c088175aa7414f3ad855c1db2a90d6d86556d15aa97235b728b1a6478a04184553e34dafd4226b6d865603ddd10d0374e62),
  (0x77326cb4299132b506f466afe3c17,0x1a0aacfa0ddb81135b1b4ba8818b2cec88b5b1b1920bbb14fa6e63b1b5a1447b5d0ad494744aa8681a039550d06822aa1a1a06538aa7b246b60000012210cb483766c9adb0196993826bd2db000000922d38ac9a90ffe76db02c7fbf9216711d6c03406a076469b0d4b09f4a9ea4d36c01c9a2caf9cae5b6052268b2be72b9),
  (0x50d5b4824adbd776ef15dd32a4b57,0xd601ac6d68d600c7d28dd126b006f1c111965b36c31cc664c8912f3a05868012b665e8d6c031f4cb5649adb60000024886384a14cb6c039a6c2bf76ced2b1b45178bc48d8470000930b1b417f49951935500002442c6c708cb0dca5498470000962c6c5d9ae3541f9d6db6d99adbd51555cb6db6dd16b6f5455573ac64689a614c8),
  (0x1c8ecc0441f90c9e5187ad844471217c72599,0x1a601f19779eb64d3602732822a6a5bd6c000004910c664dd76773b6c1598e823819223ad9942e67fc4fb235b6606e1a305a5d26b6db1b466eef7cb83f2d6db6369726f7de58f88d1d09ca3f80014981a39f3947f0002930347ba728fe00052604c26626a7ea09c695194700021308e00042628001097470002127a39d7b6e723404444a0d0000e4404314244a1a09432251ad800012c400004784b6eed35b6c0eae8e8725b6e9360002520b2a4838d9),
  (0x6ca92238ac97226ccceb570fde267,0x36603b1996de99d00dcf4ac494665a6f6742504e2a68000027881aa1d36a68e8158b148947b25e5d18a74028f1b4d6d8072102064b6c0e92102064e80024a34d80e74d40649a6d80f0b883665b00f9815cece4be7400008482048943401949128),
  (0x656c2226426a866657c7544950762e468,0x35b066b88834639877420b9b45b6019d2c872e3b1ec6a6e78abe3a46054c06830286981a0001e040234153068000102c0400071d0089850ce1a0000409010001c6c020000118812429c6be060002720c8a000022f0259aa84b4a0000137044159abe030001491f018000a62f80c0005184f8180009a821ee930ee80f81800099820dc3e8d7c0c0004c411470fa375d379c0009f0809f58ebe030001493e0600027420d5756bc9d1a81edf576b4000028881d89d689),
  (0x444f333b5f3e40424e2f6ca4502636398,0x35d00038a0410f8a835d0003860522871a068680e551198848d6c01ab338a38c9a6c0000024c3a8e654dbaf4b60363f9b13d5df9c6c5aa943f814911d1b601b9995addbcb36d8195da6ccbedad11d6ccece85d91adb93dbc0038411a37fa8a1df49adb93dbc003b8536496f6fe002289bdda7ddcabe5b6db020599042d093623a3c295e486b01a50e8f9991ac1a43b9b692a4),
  (0x771603e811eb35915eaab76fa34f7,0x1ad81a9639d505935b6018f556c7569a5b601d32ab63ab4d3a3610982e69445268d98b3c36028ab96de8629cfca0a5d211db6db6391a739f1c2514475b0c3f7c7ad91a6d8db3b63c8061749a6d9b6336adc2af557088b6cdb1ba32b70abd55c223a00e39f22434d9876fdf1fb6469b36382ff356349adb6067407eb494f96cd80c75ea9a67bd7311),
  (0x9cd583c4b5a73754d1f2f7505a5b7,0xd0000026420c202a164b6d861cef44e33ad80100dd325b6cc171cef0b233ad81da1b4d634c40009220d1d1c3e4b1a620004a4523a387c9d000011e116351ac0106d11a6b01a8384f0096db68da9cdf3a8b3b28ae042ada75b605f33660632db6d8a57e5079914e80b1432dc2e86800000464108a6899750c8),
  (0x4f4e1a2d49252d51345f36356b8e56928,0x6b6db0cdf08c314ec822db6d8a33e118629d9047486140d6c143a98506d428000419011461434072a1851ad8036c7234d0000001261d4445e7896c06d6d0235ccedba0007660210a056923e29d6c02e37f2cacb6005dacb31ad3ad800022502e8001d6809c519635b000044605d0003ab01000012505caa9d4d54000009d0812a42191ea9329e0000524000009b0800000531504323d),
  (0x4ed9bc5449933674e654130b14ae7,0x35b188d1b46b6cc3f4562a49adb0c637d4e8cb6db619a4961e14d53a31d63506b194771a1adb18ee346b6d83778b5649adb61bc76142996d8d0bb5af1daa76de8da263339d591b9db61663fe718dd88e8e1506b6633198686b666c661a35b60bfb4824),
  (0x6a7e4d4b518552d48df590a74668354a8,0x298800001161d16cc86071d4c11db66e8001d0c02d67719849105b728c76c62c39833a20a3d4a3ad819db5861ed0d008b6d863587747a48ba7663186001b1e00be18006c78021ac82f3190d74000e720168a6857d835bda646280e6e0139ec6991e281058139ec6991e2810b05ce1943588ae8001cd4020000848200008240a8651ad800012e17b4c8c501ccc0273d8d323c502070273d8d323c5020e0adaaf4d6dcf634c8f1408282000102811508285992db9ec6991e281018100008182000002921cf122233adb6a99c8bb1af4996db8494000292670564c85f894eb60d54260174b6d98ce9ca10b81ef11),
  (0x82956b7bd61b6a6b0a0517f22a5d7,0xdb6d8a9542bdef14e800049b435b01d4126d1adb281711df89343e03000144550186b2d8b2fa0c0005240da3c523c0a9d002e126fdb14b6d9d0003ab80420daee28a0b39d1b010471c2326b36036d5e6e3aca59b3052aaf371d653a00006d18027141b6da0d018a26e160dc321ad8334eedd78413b91adb619c3d57db11973089a4adb619bc08c198f2bd662),
  (0x454247818887a32b3a3b2a3d392652368,0x6db3288dce5d376be74000085408206350d0000213021c506351b196000099092be0600027c3ca0c5d34d6db7ccc0004e848cf00004f1548048012db6f9980009b0e919e00009a32554dae33b6e8e9f000ef201651d3f000fe4046cbfa14654a7581519ec926b0d87b0b520c65b6033bb48bedca7460a239f24d1b085a9264f9a96cca26a4993e6a7405e98ae8d128d00042c10f165b4935b6c186bbd032),
  (0xa525363b5335331b575a5e3c223d37428,0xd919e00009cbe66000264349d0004170112e3f044eb18a73dd35b66268643492db660ce4a662ab3ad9b5f400103c0417fbd35b30770320325b6614703203274058546b691000226087cbd4a424d6da440008882263b2806cb7ad80004030102ed6c034e9db016333aedb6b9d3289dd43580002242197751adb61f2f52e8934db61139bc0f6752),
  (0x84b670a4f427377d5932506a29319b7d8,0xd7c300011c81c8574000e450041828cb0d7c300011b81000046e05d000390c010000220809a15635f030001310445000047e0448a7363260000a22a92be6600027c33200047a043ed9aa3260000a4800005240000298be0300014c5f3300013a19900023b02296cd75b62c55dd6db31a65c9f949d6df3300013c5f09f00022b022c4a2d6f5b6000004e85417272a276d812acb9499d6c000108c0412a01c54d6d8000210808000013c41ea4eb7a098c4693b630e6f523d9d8cb00004f1d5f0300013a1a500008360201129ad919e00009a2f9980009b085c79f5a),
  (0x6e99bb3576eb2f6ae241d4cc19b57,0x36cc3687c3f10ceb60b96f69a6cc0f6231684b660e96231684e9ab05c67f4d6da61000268b07b1177525b69840009cb0e9622eea4eb61abd39224d1b00b728bd196d9811dc7988b4ca380068940081a494680d22a35b013a454d6cc08f8befad6cc07b943f93b00df2aef5b59),
  (0x75394b354c96cf530a038df7d8af7,0x1ad8154142e78c96cc00000292a285cf193a00aa8a19ad9b036ac59413a00c2d07896c135e2446eb3a15079899baa4be030001490a1899bba018620f12c6d9b6c043dc71d676cd839aa0f9414a75b0528c5768e535bd40000026c200001310745f4d6b6749c20005110535b51909d80692a5df4ce8d8388e4492),
  (0x20354028395833688f8369a1909f5c658,0x1ac611251acdb6c45c70b4d6db6d83e88bcc12d12aea7d19f4c017fbad67d4edb6db6d2d7266b579bd08ecc80a25b6680d0001d2e008b80a1a48e7ad640d0001d2a00800078a8028e054cead6dffe41a000034ce004782b102884279504804434004143051b52e92797e4cb511a0000012f8100002408082173d93aab9e20361c4d1f018000a22ad28a28d78ab850944321922fa0c00052680800146106e92235f40715c018963a00aba15abd72e2856ef6c5b00875d8ea82ef99451e776f1),
  (0x84f9ecd6f5293d7b027455eb5ec87,0x1b6db107241af12b4eb6d80d340d5fac9adb60b99889dc52db6d895663aa934e388eb114c0620bbe8d600004b84c1a9a6c0724d63000001344502f4a6cb36c1ec57d6809d3adb60dd9b8a0f64d6db60f996196552db6db35478cc9fbef2e76db094c58ab054df3acc029b7b92340318cf00c9a6c10ebe9adf252db36c1d65a61153739),
  (0x3556323c303d61a2d5def3424055977b8,0xd3181eb8323497a60000013c642544f74b3a017e4c3fcf4e660b2c9b1d6f7ce98c04bd4c12680054af6e9cdd4a92c00355a0044c58956d4b73ae956f6191ca03be05b1a646280ef810b15006146b3200140930adece001dd02d8dc001dd02064002812904c7129d35800012215bd8647280ed816c69918a03b60415000024e087446112cc80050258adece001d902d8dc001d90206400281250400002921ce2e29b3adb6d86ba04619196db6d8a450230c8ceb3019000a04b84cbdb7a356f6191ca03a2058d32314074409a8544b5926b3019000a0498400004d1132d037b2),
  (0x28908a4501a90498792d1306e54188d39c2c9,0xdb300da44d4ef96f4298e8004eab4276da089adb01d14e69a31578e316d98290a734d18abc718e802ff7c1b7693400469b20ab609e5b6601fdc1662dd44223ab7b380073e025bd8647280e7c0570d00640028124407c54414634064001409d0d299c53400a9bb927449524c800140a4d1dc93a24e803d0ab03acb44ebf46c8d9a692c00357a005196001abd003096001abd002f96001abd002e96001abd002d96001abd0032400357a00572c00357a0049128e176b1c58de663d1d00328bd574),
  (0x32577538d88a714ebb1a1747c8d36a8854319,0xa4e11f0000a16020006968c12d8c1cd93d6cff00132174520004c86327360f5b3fc004c856f6191ca0385804958d32314070b00858a8030a6c60e6c9eb6191fe50278ba264241409e31939b07ad8647f9409e2b7b3800709009900050278b1b8003848040c8002813904c5e786a307364f5b3fc004d174520004d18c9cd83d6cff0013456f6191ca038380400004d1634c8c501c1c021a000026e089d72213b71839b37ad9fe00272e9a40009cae6c32394070500b26646280e0a010e8f06d1019d16f6191ca03818058d323140703008a5049234d1aae6c32394070100b26646280e020111adef8025a000005115cd8647280efc059332314077e022ca881dc67661bfd07e6fa743a71e000474112debee265b60cb97f405f3d4eb6dd1a0004641638c8c501db8084908e4935b6dd38f00022e08d52d3119b65b6dd38f00022a0d1d332394076602397f2904af4e803500bbe9a003d6ef5792),
  (0x754949848a6a737a12837fcf557a2b5c8,0x1b6c033c5a4a0c306e48a35f27b0a1d0039b63e18cb82310681dd76f2e6b40a1c43432380039380442cac767ca6d4f96562358647000725008ba09019d643273132bc4d0c12e6a43a907f005913cb410b66066f6e6ab3719fde567ce74c30eb1b80038f804c69918a038f8047701a2606adece001c6c025bd8647280e36013b60dd856370007190098d32314071900a61b1800047205d1a000472056f67000e2e012dec32394071700ae3400c8002813881658851949c23e00014d8100c800140a4e9ae56800a875cdaa4e11f0000a5c0a74c58a89),
  (0x72710a483897bd34b743c7e8d8337,0x1b601b4e7ab5859d047250d0075c94680ef11fa6b546c6e761b3764b94f000029236372d253769d9d0770d9bc9658d8c76ed2c22669d0dc54359286437151adc22e7b1bf8004b10c89bf2e9adb60ceb0d91125b6d833f494dcfd6758388df46b03e6188d926b6098ef83d32),
  (0x9cd7624064354160406e2c3c442629748,0xd0c69918a03b6804c80501db4023954580db934d094c69918a03b5804c80501dac02000004e8400004cc10e141c25b6deaa0000053141737cf5acc56043115c0cd754d1d0e001d9402db624ce1feaceb6604ce1beecb6d8c1dc907730ed3a18d32314075f00817b4c249adb6cca266f16565b6dd1d0e001d6c026163bd6aaf4e8005ecc7926b6c03c99bc24d96db6066b7e50c29f4eb60458751ad8c5e2934d6d8c69918a03a78041b1986ce812),
  (0x6b735b5549dceb5eba8b74945dd77,0x334c29eb34ff73a32000281594b5c4af03573b63a2c6f800431096b895dd90e740076fd071865455fa0e30ceb20a4c6a0db8514144231a86b42800023502000088602231a8d002511531a9ad801b3decd6d80000013a1d172074276c06e95c5a2a4e800a61da6b6c0000009e21be08c4b6c0d846c9d4acced8000233020202d4104a9),
  (0x6b2b292e2a2c333832344c8f212aa1468,0x1a0000268800009b08cc96d2f527349293266ce830d6d6ad34334889a012cd396161627419a1ac2bd34a99a44480495243358d1e434ce8cd31dfa6e6598e5b76cf3cd3ae28c80140838299141a73d8df000828273d8d323c5020a09319143401d6451a02e230a12686573d8df0008709cf634c8f140870a5fa0e14cb415350d2b8ca07869),
  (0x240a083c6fcb6120381f8fc8c2c1da3474ad9,0x64000502b3a6487784e86ce94b0cedb0055812a6abda765184dcf637fc00288c24a000144653845cf637fc00288aae7b1a6478a04050132005020280b1a646280e47004c80501c8e008254082822929461373d8d323fc5029309190a02814994e1173d8d323fc5029264000a0525cf637c0020180800040301637000722802000391401064000a05313173c47acce8e7b1a6478a04010132005020080b1a646280e4300430bb19ef196db84b0000970c0c8414087c08316cb7af94e800a8bb1296196db00f62d9680629d6db006a9b2b66a5b6d81d24ef0efdafce800c140fc96db008cec3fc519d39ec6f80042204e7b1a6478a0422052594692f28cd29bb169a849cf636f8004f1849cf636f8004e84668684a4f92),
  (0x3d140b45a2414cac7c2d14cf22f60a2e2a889,0x19cd00004e58dd28c850837f93e92b8e9b05bdd34172397dae26b6cc39b374060a20c87645b30d45f761eda28f2074d8eb30153e2d08ead8c46b301b2391eab96035944d6660969fc72221c2f438b66e1000391d1ca2361b2e7325a8e24766608c6194b842d8d429b1d5b014640280e5b005301ac6e000e59004c69918a03964014c0df85541434c1ae7b1be0010e8173d8df0008260273d8d323c5020980a170d085000086c080004110119002810440531b2800025e0c2580004bc173d8df0008640b9ec6f80040f0139ec6991e28103c0529d4d000003776004c800140a4824b22887b9a),
  (0x608e4f83e178e0a4371cb3e0d54680b874669,0xe8050002b3ac6e000e8d0040007468020000091826da88e4ecd8d849502dd674db1b8003a24010000025c2623cc84b36db0acf13cc8d9d6db12b9b169aab6d8b0d48e25b00000a4b3358fd3aa6ceb6c0386cbf6b2c6661256ae0274ec1ee8b1bf80049c17414000938308b9ec6fe0012705c5009128d7c540004c85d183d8d7e0013212583dd2637f0009282e92800125041d6a6f0c935f1500013c5d183d8d7e0013c400004f1845cf635f8004f183dd2637f0009182e92800123042e38b644ca0f7458d1f800565d00a0005661173d8d1f80056740bb59c7f2a46332a702779d6acc07ccb685934673400013458cd6ae896e4d2),
  (0x418c4bc3f3212c42fbaaa350e2d4ca14604f9,0x6db8b700072602d9bcd5abacbedf29451d000397d2b6469b84000e3c0439872fa56c9a6603dd7b08d7b4b37b08001c580878c54bd2e5e76db0a965be19d3c188e800e14635f1500013e17460f635f8004f87958dc001d3e008000e9f004000009140b8e6be2a0002742e8c1ec6bf0009d0800009d0c22e7b1afc002742c6e000e9d00400074e8020000048604d9abe228000acba307b1a3f000ace86a7599c5bb6e2dc001df03af8a80009908f93b03727311e131dab3b6df350001345d19bd8d7e0013446d34ec0c49f9a80009cba337b1afc002725784d506ceb332951ce2a6eaccc0000136168bafa),
  (0x992c345f33385d7d8497334f374552728,0x36db8b70007660308b9ec69f8005247bb12fa93a304dfde925b66c232ef0133a30001d8e008000025887e535b6cc423eb9d6db661d6d9a524eb94c69918a03b04010044a34490000950b24646280ebf004421129ad4920001261648c8c501d7a008916235b00000a22dc200074203a00002442e56d3f82766c292a1448ceb6d80000248a88eb612cd80ce347ec2b3a3a000732020f72e8d2100039701179c5a7d935b6dedc001ca80b67136c2f018d2),
  (0x853c383e45505094c6bf8d5a4d734b5a8,0x1b064001409c800004e551f87c09c3d411d6600c5fa794364d00c2c20b6d3d2cc03988a73cf03a74cc031e26a56679c9ad9981ebe27d9a816045b6d854915af3b5876c63a31a646280edf004c80501dbe008f16a16031a714c69918a03b740132014076e80200000968200004a60466be2500014a1a563700076d8020003b6c01000004ac1162adeababe85000146165300076c8021fa6706edaafa1400050846b440393b1d0003bb01058d6309dec200077202000013a149ac97e13b000004d84c40b1b1675b6e10003b50154727a93a),
  (0x3052744d54b0b475575131562e247bba8,0x34ce801bda1935b6db6c2a83847fcf852db6db60c800140a498c5a3ef39439d6db6c0675ba34806b96db6db078fe43ef9aad08e908001ca402e82800122813a064282812281746f4746822c200072700ba0a00048604e8190a0a04860637a3a6be2500014c400004f8750a0f21c4be85000144746687af81acfd0a0002926aae036f9a75506727114f54994f00002920ce8e229ee83370e57f24a3f572233bab331a646280ef10042950185d94934c800281345998dc001dde008190005026c263309734b2),
  (0xd04ba26bb687245c4c26477b524b2a238,0x7ba30f0002527c6800094a0f7458dfc0024b02ce8da05e26edfce88b08001d440267198d000025c2000048e04000091602320014091602b34940000950c200074d0099bb956aa000014c61173d8dfc0024c316e000e96013393a669ba000014461173d8dfc00244233768e5b273562e0f2747ca30f0002488ce3218a6a680004a466fb6d18427694cdc328d94000126119c64329a540000910c5b80039e804cdee2f66a93280002588ce5a044c9d0000124433711e79259a8fdce7cce99d6ad68),
  (0x7ed146639120d8529bb14dac4978dedfe6e09,0x35f128000a22e8c1ec69f800511558d3231407134009900a0389a0040e0fb735f128000a4ba307b1a7e0014900000a4c22e7b1a7e00149634c8c501c4b002640280e258010503edcdd6cc0ce8a5825b331b32a472d19d002ce4b4d001f6409514ca9990254533af8d00012504954574000eca01e8584146430a35ee8c3c0009182e8280012304000096308001d8c02e8280012d81741400093e02e8190a0a049f013cbd14524d7c680009082000049100002420ba00076100800012c81000024e808c8005024e80ae91a75ed4bdd18780012e17414000970800012984000ebe01741400095c0ba0a00049b013a0642828126c066ea89821f29d7c68000950d2d42b20a320014093202a2e7d1af7461e0004985d0500024c2e8280012981741400092e02740c8505024b80b79a2c79936537435000288aae82800122100002442f6e000eb201845cf637f0009440c22e7b1bf80049501422e7b1a647e281254062b820bb81b394a6f7461f8001497c4a000292f7461e0004b17c6800096316e000eae0183dd1637f00093c0c1ee8b1bf8004930141ee8b1a647e28124c05ee87c900d2c011d3dd1878001244f8d000124507ba2c6fe00126816ceee14f71f42822),
  (0xf21c3c4a2488838276d411ea34168c462389,0x12d5e244e34c8c501c6b002640280e35801345433d1690bc2672c0034d300101e8d4d03532000a04f1f44a68013e89528ab15ba0162fa15360f7458d3f000a10ba028001421845cf634fc0028424a01146f42a83dd1634fc00298ba0280014c61173d8d3f000a62000014c40000014e16bd589df88a0002b2e8c1ec68fc002b3b07ba8c69f800511750500028881dee40024e1b18960cda6ce9982a618eeb030379b48393a6d82804fb92db33010f433d99),
  (0x1c10880221a948f50273c35967e79cdce4639,0x6b60a0e83d53526b6db25f08ce293a5b6db5238467149d3a473fa00683910b3bd480343bc0165741635a73100d270178c05408050d0ae82c6b4e62034000712802c6e000ee10058dc001c7f002634c8c501c7f0023a15d058d69cc40d0001c46008000edf00400071f4008c80501c7d00297501ddaa2909c41a00038840163700076e802c6e000e3d80131a646280e3d8014b0f2ee8dbca9f2b10d00000d394004c80050256403b0b640a17e3f733255c5d64d11a004531645373a243d525e1765e39e2680000013e100001310400004dc132000a04dc17a543a5cfdd988b79da04283dd16347e001597402800159845cf6347e00159d0c8000a054849463040fa64f1a9c298b9c8c3a2a3e62cca82c551a43bd8107650c82f3326d3d4a2069831a28e1),
  (0x8305fa14acdb4180894ae91b71c57,0x6b6d89be119510f4b5b6c2c65001a57f3b02b5af724e25047416e2341ad85b88d0d66c9a2143091acdb5047ef3326b6d819e13110dd4b6d83a17098886ea740b0c7a0d606cc31e86b60a3672c91a4adb6da53fa8782c9b19600009e2db6da2f8466724d2d00001345b6db2c65002d38f3b6db6cd6ed2c259e9),
  (0x334a443f2e1c3b9d9fc6c1cf4a4a37428,0xd000b0d7c8665aa9b06b075c85eebb4e6c0e1320f6d070bcecd81dafe533a5798cae40b8d4a7401b5036c503856d863d06800042416b96c4a9f8021208000040a06618f435b8200041c18396c4a9f8020e08a58d44c886646b7140008283172d8953f004141108e000126183838ce27949aab7040008183072d8953f0040c10000048856b6f0393872a4b7140008083172d8953f004041108e00012c553af3521c3023adb6d9135b7aa2c0b96db6da5982b0665e423ad852ba839cd235b61b708a25ffde4),
  (0x437ac26032d31a22416839789720272a8,0x340000004a856301a6855ae5b12a07e00a2204b2704b88251930000526326b96c4a99f80292119300005318c8fc289ace98119300005116cbab6b4d9601dd9423d1d32a47800094ca71e000252946800094c9f1e0002520460c7e14d4b5806d8d6c02a95355256db6d17126354994f0000298b6db68cb698413adb6db389537128d272f0000549016db6d2ed7f05ba9a4e5c000140818ce5c000140816c12fd073465a02ff7a1a01e2ff7a3404c5e5324),
  (0x74711a787a2f4a690e0a56ee717f7,0x1b6c330a934b39ce81f0506b0237050d606ed44d1a4acdb6e4f0f0a093632c00013c59b6dc661ab4b6cb400004d166db6eed2b1cae9db6db66d8ca0fcb5de7581b7f5602d9359b6c8bc23388fa966db6a6708ce23ea7575640901a0261575640903401b85c3e0da41a0f140003de05e10b87c1b486b94000011d040003da044d4595ed1c8),
  (0x4e3a392a2f529537503a571d2c4049458,0xd6ce4001d7022e6450935b607f6e343b32db60a35b8d0ecceb60f2c93d1adb02f3a18935b6ab6db25896e4ef432db844c000292db6e1130000a630364a8c3b54eb6c33e97d7c52db6c2740f722ca7a5e31d6d80cfa5eee34b6db6d90e07b915287a918e981d94359b17515da35b6db368f1bc18935b66db6e331e2e6565b6deb142ff7e7c869),
  (0x303e34333b1d324f3f868b65624d76388,0xd6cdb6df6a54d6db6db6e1a307eb6c68d972897276cd49576072cedb662ff7daa929d0036a0682e15be18f41a485000008540b618f434e5714144c886646b6484000950c900070a025c677823fd49ad92100024c3ac9000706029b9ccb3b75cb6d0000244234d98ebfc8b5423b000047c10232f8f954bcc98eb6d854b4cb6d21a508b6da9298e0012612491e714e66a831d6d84ae7097148),
  (0xb1eec3f74fbbbe74c18ca74b981d7,0x1a1565000004cc10e14732598a0200052688003b5012f3c1e93267598e4001d9808cce0eb0cbd6070b52defe614ec1dc817185ac73ad5608099c1d2d9600001497092800052414099c1d2d9d30039a6ee6a494b6c05d268d653f9d003bbf01324d003c34391996cf4ccad25b6e5928d3b18f02e0138a5ccc0b4d3cde73a000003f8461ac18d78),
  (0x1e29695d7d3438212d343a31356967928,0x34047f50da501d1fd468000126173cc00093081389cd3556d2200024421390d9c82529e0000525b4c800096212b25376d19d6c0986ce3f32cc1d2ed2c253a9d04b2f34683031cc50934cc150702c0cb36cceb6e3f0de9d0150a5f81a068034e953b2c83430a00000f88140e760637d721a0000008840cb08d32411026234000047c1028a0001ed023717e1318c68544),
  (0x7f5dadb3922655beda03a46cedb67,0x1b6d85cb6eddc97a74db9b27000471059b1c926862a598dfa6cb51b29bc0023297f1bc11f4e82432869b9400072d00821946872080025424665ada6ea1c8200093092231584b6cda00004885b7092a3930cec605dacdcf2d3ad9b310b1e388d659b6635ca766c94eb01192e8d3605371f3249a6cf760007d8205d86d0ecb631310e24a619),
  (0x58555e80ad9b3d2e5e66435b7c5b293b8,0x69b60001eb8083c41477c96d7a0007aa0214285ed96763dd8001e980829774f02a9d6c000111813dd8001e88092879df2b4d6dcf600044204f4000f3c05cf180013c439403d5896c00011f074f7600079a0200002688314961c59db06975c24e9c14eb603845e849ad9e8001e380889b73c95996d9937700078a022916e792b33a6c0003a180410aa34dba592000e82014665aba6ea6d800009b0c900073f00a4462ac96c0000288b61ad7254725d9776b37cbf4eb6d8378f1c4632),
  (0x3538616e626d44155c8e78a3c49c91508,0x35b019148fe091adb0240b39a4c9a1cf0c000a63a8784a93ad52d9b7503000288e86b57192edf8e76ea06000525663538ded0811d6db7bb0003ed01075bcc26a4b96d98138c60a2db508e801835cf60004720721411056cc35cf600046e0400011b811850000044f0198d1cf18001361653140007630082a54d543a630002643304001310668003b08051afb935498c980002921d3180013c66080027c334001d7c02a57dc9ba1d31800134660800274334001d7402b124ba25b6dba2c0008b40ca310004a410672aedc599d19e8001ec8086adf5f4),
  (0x3a934888ada3747471b64d844c4f4a488,0x31b31252a54fe59ca3a664794079500863a8003ca8043b90ed93a3450000082c087e51a73c60004d415152080025608db880e649a73c60004cc100001330695208002520979fc001952d800009882ab5eec000f1a01d4946ac66b5c62d73b7a3dd8001e2c0215992b875b9e23b66dcf0600056439d992b87757423b0c7500078700e8acc95c3adbd11d8000099087bb0003c2805c8003814011b32570eb6ec475b6c6c6cdee2c7cd9e5b36deec000f0201d6dbd569e0427958238cdb287787555ea8663a2410004b15800f5e1935b36621ef716592c72d9b3651b7b8b2c9639),
  (0x54b66c9a2b29293aa5f3f70910e07,0x1a01263abc4ec24adafba67439e180014212501515d40c000a63a4f4c83dd03a818001445a9496e4ec595e6e26ceb07bb0003d580424d1f586055658c9d00044a6806536912b400000a10ad50adcdb5aac79b9237139b0106551e99326551e0033a057e21ad19180002b3a6543cdc86609),
  (0x2b4548472743654446519dbdc1d465998,0x341049819b26b36397a08694cb9cb59b19b90150369d047363a534704ec4c698e9a75ac900d4d0146b841239901b2c0a000392c011d17f2a4a40d008414a8bf952520d003585d1b8f898443402616d75c76dc0c5311a000012881068a000106c05a3a19b3d73640944d0000093c09ca000004ec100008320217b73baa5bbc8a7173c1800159dd400071f802000009c821181f420c84ec2aa4674c000056741eec000f7a0172000e3d00450dd57a4e5bad78fac76d80f07913480dfc8a55535a33a600002b3a00000f7201042457058ce8ec771),
  (0x2094e081b0c0888234208ccb8583210c84309,0x6b6d9bad7c5b3ddcb6deb63915a36ebcce088ca347c1aefe000a78328cdf06bbf80029e0ca6f835dbc0014f0435a36b1887088eb61560d6d8b0d64a32ea35b600004b11b5e69ac6c34fcc8425b6db6c8724f41c19d52b638aca5d1a8470000930b63838771249aa80000910b6330d59bc654942380004b16c659428ed753adb36cce119c5174b6cdb745c2338a2e9d361b16eb248),
  (0x849942f8a9f5c39772a4b48b1c4a7,0x1b66db364928a7f2ce8096337d1a037f69e49ad85d9447acb6db635ab5d545ddf3af944b1a835b5eb62557c010a1629bf2da486b6d8d74df2ae5948d6db6363e144d5fe1c9adb6db6db6576132b3ce045b6f5b1b8ca76f4c954c63b6c386d90fef3e04147413aa7e8358cf3592643581df65d5f9f235b6c6675ec38cf6c44),
  (0x828758e78b312c50326238334129643f8,0xd6db05b12abe0080e030200080e023bc35c8adb05b12abe0080a030200080a023c6b6c9794000201808f152a69b6d7ad8950be009e2d7ad8950be009d0b5eb62557c01004046a84dbadbd0000134400004d8400021f020aecb593b6c11485b359d6c641df734d36c000219020828f212db193152de1275b00002442000084821df2f4d6d8c69807ab92dbd02292c3933b631adacb721fa39d3250921946b35eb62545f004b1614ec0ba6b66db35b8280692),
  (0x3a368d8429324137392939282e3f3d758,0x35b6303a7e13b12c6db1316155a2756c4abc00d0a0100034280400021608c6a1a08a5c52af003418062800683009f6351adb01118d4d6d812922e4eb6da055b24a7f2233b604bb555f14a76c025daa2b7853a0388c4492d80d96dd7c28d4e801eb02b46b1c196790c9adb06ce1387ca14b6d852384e1f2853ad7ad8955f00409016852414044a0),
  (0x2c3a3796924a4e8557304c33312d5b2d8,0x3400f1e49c9346c0eb7e9d0eb2f582dfdf556cd398b8a55e006a300c5000d46017277f8483b54e96c4abc00d420100035080400010b810e2a1a08a001a7c02df1c5468c508a001a7402e38a9a00002620896956f4abc00d360128a37ad8000028c3aa880aee0c93b3022981b3b3800000531022981ab33ad810217a144b660a085e8513ad8185e4a12dcf5b5d001121021edfc9b3a36c24b2bb4),
  (0x59c7c94d075918c46518200fa2e41268ea4a9,0x352145055b12af00364804000d9201000020f80b43f286800022702000088602d7ad8952f8022702b6255e006c7008001b1c02000041d01145b68d294c50d15aea4d1893400001361000013105af5b12a17c013610000013b05df6a878cb719180002b3ad7ad8950be00990abab5eb6254be0088408f164e6305d4ec6d86abb1b7630ef3b6c00004741226ec6dbdba1cedb6000023608d57636dedbfe740368c12ed934d9b6bd6c4a97c01170448da839c9b4b66db5eb6254be008a825036a0e726d3a04d1821ab269b6ab5eb6254be008882246d41cdc7a59b6bd6c4a82f80292c00011e1146adc7f28cbceb6d7ad8952f80234219e7fd79abcb3631225c0fe4b70f11),
  (0x3e8ac76456b491588055304dec764134d6239,0x300001190001ba40209135ba6dcd3a63a02d54dc2435b00eb4b793e646b11580b0f062faa9342a4ab6254647d01b8402640501b8402000020e0b46b7edc68f72a4800005316bd6c4a82f80292b6254647d01b7c02640501b7c02000020a0d035bf6e347b9d05b12a323e80dba01320280dba0102bb8961caba22d8cca1909406db009f2be008ca9ed531d0b6254647d01b6402640501b64020aee2586fda08b63d6ba254647d01b5c034321280dae013d57c01195325863b032005020c214b89a36b2f6a14740b6254647d01b4c02640501b4c020000408503a54fa548f26816c4a8c8fa0368804c80a036880400004310e643dec279116f40e6ada21fe1efc4c7606400a04241c593785fe9caa8e80841460),
  (0x99dcec10175b1de43316a8d7edb1d8e0ae679,0x1a190014088c0b5eb62542f8026609298ab6254647d01a1200990140684802000043e0503796d34000044205af5b12a3205fa04c4132000a04f132000a04c415b12af00341c01000341c010c80140874098b85338964005023e0b5eb62542f8027c20000268800009f0ad895191f40682802640501a0a009a00010d810783d31acedb35b12a17c013a19820009d0ae695191f406818033321280d03004eb3aed5274000046c16bd6c4a8c817e8136132000a04d840c8014085c098e109b12686400502320ad895191f406ff009901406ff00aa14197c1328b82d7ad8951902fd0278990005027881900281098100000a488afc8542a7430363a3db896c148e8f6e27400004441328000dee010c80140834098e0e52126800008f0800004c840006f50086400a0416055341957832c800a04684b6254647d01bcc02640501bcc0200000a484915818b53adb36149d1ec24b6cdb144e8f6127432002811c400fb6e33b2686133220281145b69bce2c5d2),
  (0x6b5d446e5b628f60649d586593a92f6b8,0x36d8f440466db2faec9db14ece8ed80a336d97d764ed8be1f475b27093dab33a4c4346bf0003cc128aac2e031df3b88d6db115634978b3b8e2bc89adb7a8a823499ead5ca156b16d8d6be5c001f42427bfc0a1385325a3b7d1db626b5443a7d24ff69adaf1d60a9743df9bc38c781750fa2d84a6d5c5fd5001493db975c61e5f016c6eeff8e85a80a1179d58b26643f160175cd5ece45e9c8b7629308756c4abc00d11004b6254647d01a2200b44a06812ac00b66801000b66801320050202808a0a51283401c29a9128680000044a04c800a044a069128),
  (0x6c38385273a195ab447f3b853e563b4c8,0xdb0df3a000fc811a604154ca639d61878bd63b7d2c315af1c5c30f9d6df0001f303e28d959435b315f0001f10200008e822b24f46ba0500026c200004841656bf0003de043012ac935b1d328001321d5af9f0007b40912cd3e4565b1d3280013c40000288b5f3e000f581d4bf8eaf01a76db099977602597e693a0002442dba650002729976bbb3a96b660f5f13c4b64d6c0001e302d7bb8003c6041b640177696d984c547cda11d3a37c68003fc11a8b07824686d8fe09295264d6d99b6e339cce906d2),
  (0x73b861d0592ddeda991a8e48877811e526a29,0x35ee6c16c4abfc0113816bd400113817c1ae5b12aff0044e04e1403b286d280001eb80be0d72d8957f8022a0be0d72d8957f802250240d15da35d0500024c2420003d5017b9b05b12aff0044c17b9b05b12aff004460473bcaa124d00002442a80001e980be0d72d8957f802220be0d72d8957f80221021bf22e5d9741400096200000a4a10001e880bdcd82d8957f8023c2f7360b6255fe008f822aa05036fa75ba0a0004916c1ee5b12a7f8024880001245f06b96c4a9fe00922f7362b6255fe008e82d8a80023a0925b60d31ca96dd05000252d83dcb6254ff004a4000094be0d72d8953fc01297b9b15b12aff0046c16c540011b04a26d834c72a747b9b15b12aff0046416c5400119052248c891a3302090b0c64d198394d492d29666cd0ed60579c11cec16dd000f0c056d5000f0c0415750d5c5aa8008f0bdcd82d8957f8023c2d7a80023c2f835cb6255fe008f08056d3a347c0007fc0b5ea0008d092352bf249ba915b74003fa05716aa0022c249dd679ceca90000144747c0007ec0b5ea00089086daeb83ca9),
  (0x1c0c044371f9d2470294e20fa5a34b295e929,0x1b1a2123f7291b3825b78375a53a02e427a6b3303c88bf492d9b660da3f705733acae2b5f8001f780b42f428e244a1ad7a8002242e6c1fe000890800022a0be0003ed016bd400115816bd40011d8119c32d7923400011c400011305d0a0004716bf0003eb0100004520400011c810c03cedbfa4d6bd4001145cd83fc00114400011105f0001f480b5ea00089c0b5ea0008dc08af3b82574f97c1ae5b12aff004785cd83fc001197428001190000f9c05f06b96c4abfc0112817c1ae5b12aff0046a046342c7d9441388ebdcd82d8957f8023302dcc28089b343580003e30131e61ac8a8c8d33e0003e10131cb4dae6465f2698f935cb6255fe008e309312a7c00f7c059aed0ff7226dcc45a6bf0003dd01000046c1000045604118e8c2905b84c7637b9b05b12aff0046411618d198739da951),
  (0x33372599249793cabd40646364575b388,0x346c38f8990ecedb06e0d81f9a9d0023ecad74028001596c1ee5b12a0ff0056740dd679f1274834dab6745b12af00367c01000367c0100002210218d468228b9255e006ce8032400367401916158d4d32800004f845c92af00366c0192001b3600800009b8362e4ea742d6bc140015c750000f12015b92af003664011b6a1c93b6cc360e4a867a33b36f6c0340015915dab4bb453b0f8000f0601082bb54f902a74d96e4abc00d91004623b5a4b635200004e46587c4158ce8424c4a9f003fd014da234d63303b88e2f12),
  (0xc0a6c3e911c16c6e3815c9f18bb9290544969,0x1a740a0004f16c1ee5b12a3fc013c400004f17c1ae5b12a3fc013c56c4a8c8fa0372401320280dc90040000222087ad1ae8050002b2d83dcb62541fe00ace806d98c5612d318c32742d895191f406e1802640501b86008144ce9a2a00dae05d1254935e1400149014ae05d1274cc6599c5ed596c1b17549090b4e806c281b50d74140009482d83dcb6254ff004a419156c4abc00db7004000db7004000047205a1dbcf491ae8280012705b07b96c4a9fe009382000049c17c1ae5b12a7f8024e0ad8957801b6a008001b6a00800008dc088831e64349a3a028001445b07b96c4a87f80288aa1cad94144544ebcba028001496c1ee5b12a1fe00a480000525f06b96c4a87f802920000014a1a450511513af3a011f1c6ed99fc22f5c20003ce805574140009709470d2051762264c7708000f3601741400095095cf2221cc17e051),
  (0x4e88cbf97d5b099a572fa0c5e4d331643d289,0x3404ab002f4e004002f4e004c800a046206214e1a01629b63400000094826400281290766864002812705ee6c16c4a87f80288b5e14001445f06b96c4a87f80288aab6254647d01bc6009901406f1802000022b028178a9282f7360b6254640ffa0525af3202850292f835cb6254640ffa0524c800140a4ad8957801bc2008001bc2008640050229026196c5ba19000a048c116c4a8c8fa0377c01320280ddf005a844fed69744a8c8fa0377401a1909406ee803432201409082ff32042275f4e000f960168565a78ce81281900140884088577612d55408000a62a2001bae009d9e241d5b3b6b33c479da6810001493577cff4153a1b34c84a03744010c12fa2d96cf400373c011a5f52969a74034828d3a050002642d83dcb62547f8026424ab6254647d01b96009901406e5802000011305a2414),
  (0x1b0d838210e0ccb651208a47437212c92b049,0xd030c63a9b18cb60d36e6586f99d04e4a0d01a39286811c9469298c94df9b4d8cb00004f13191b0d91225a000026898c925373f99d9b6c79769612834e8130ee4c934c117846518452c6533846518453be2028ce05b52c806ad8957801bde0096c4a8c8fa037bc016c929eb70b901b740a0006f6802320280ded005a4a7adc2e40d7c0007db00b5f8001f6c02b6255e006f58025b12a323e80deb0059253d6e1720),
  (0x47482b434039513192272d3a3e2121338,0x69b6020eec8508f5f2db01f25cf4f00c2511d1c50d8eca1aa5000022a088eca34000093080b7ead35bd407afcdb225b00000a221ab2a980399c317f21f8a14d2780004a653c000253340002521af06a0065ac15c581a359878d23049ad8618c361d2d96d861e45c36e85d3a121b9d0d0286e746b603cb8e2d24),
  (0xcabe7cc7c956585ccd81c409f0b27,0x1b6cd38c24001128144d4e3549d80614030eb3a3600008840810214f6b600008f820d1538a3276d81fa970b481a9d6c098c2a6b635245c7d6cd800022e083506da86e4ec064a7e2333ad81b2232504b631491192827406caa34045655341aac5cbd6d9b4e3090004485176d43b2763072542da99),
  (0x6b3ea60c5d49a68291fcbb75e6a37,0x1a067695c23f20d6c14bc84ab451c92a21ad81bd4fb5b1f5426d911ad832bf7194535c26cc1ce89adb0bcabc2298ce9b48bd1f16db603ac60bd2e5e0ef3ecfcb90187416068b8286cc1aa85000041501130d01428678d00000121811c579a000004d41253945cab7a2a46120008b409aa5afeecc46120008ac094c79609f86000229020a63c864e80185a1a),
  (0x343e2a706380859c454c3a323c4446468,0x1ad802fce3e865b020ac2307fb7fcee8a0708941a00010b05cfc000858202fc96121adb9f80010905ca1e2fc961235b0000838273cc00095087178ba45d935b55cfc0008282000024c206aa10bbba5b00000a4800040c139e600048840b07479e9bf3adb19364a9e516ff2db69a8ecb3cd54acf11718f7bc5dfebcc75b0186be82c8d6c203d7f862ea4d6d84de4a9e4d9672d6d80b2cf3550c70476c1477c88ea08ee31),
  (0x203c4c56789b35443e303a1b23273d5e8,0x3402853834514000080c08c340888002260b65741a34328888002220cc71f824d000004c8550000023c2e186c815b29e2000014973c30002920000046868186c815b3a00384c34b2d2db303555c658c00f9d0000008e238abd34020df9ce64b1b612524f497d9d00a8a1a6074a8a34d816f91a6b662a1e212a0a4b6639e18001490e30f660119),
  (0x8aaa2273c7111d5d5944554c539e7,0x94f00002936da8ae4e80b1176825836db6cca55d4e233a00d9bfaeadc69f49d048050d006900a34024029aad2803480552653c0000a308035a931ba0159179b529e00005265b51589d01222ece4b6c0255d4e1b3a00d5bfa6a5c69f09),
  (0x5c78da65f910a65ee0ea138bab287,0xf4055394273654b7f89a6646bba01a572fa680991461132d86c0001e0c02102ed7fe3ca9d05a9c346807b53869a0164515f6cb0036a612f5d9a740b02a1a01ac0a8d016054d569401ac0aa9329e0000518401b5499dd00ad8bcfa),
  (0x203b6b5b947f484b4e2948504e3158548,0x1a1082ac1a26149051b60d43471400008c40800022380960d46928e5251880024a09b60d4d000013c44658000274248200091826e8a5ba9a26800004d84946200090825b69ce932080025c2a58666093a04a310004a8578a0d340904001261586ce61235929bb70ce908e00012c42d4dda681208002489ac32e6894233c800252a6865cd13a0c50db166e8d19400004841160caa8b64d0000132100b84e1a89d2),
  (0x9cf25348945dbaa51204da364c227,0x1adb6c0d06ffc3b1cff97a52d8d7a60bc88ec08c738945d6560063a031ab99b0b49ad984dc6519e283e5b6d80d0ae36626169b11d00321a48383349a00b19384c45f96db306a0d0c4b6646d623b017d07925c165663a36c3341488fea91ac619329c56f4bee844d636c6deebac7e7377316db606635704de32412e947419e0342f02bc0),
  (0x4c1c313547452e5b7c8760849e605a598,0x6db6d9b6f976958d194e8deae86b6c7c58801235b6cc1253b4c9adb1865adfa3cba9cb6c63a26b7e8f2ea73a0d07afe320680001a96008620dcfba720d02e0953c00e681115be0a8b901a310d02e0953c00e5810c2ad7033a83ba0a511a0c5122b74309dcba9eed389a000004c41d4656b9263eb07f00a98a453e1d00000a22000005085ba9eacdf20529363d8edb00b65e1b46bcf1b848468e80ab84a7afc463685f6ec585e6cbc368d6d9d2e254d1),
  (0x751a02058da0c47d525c95195dc47,0x1ac061fe5207b526b6db1ed00457898e5b0398c4c9ee68f73ad98a061adb6dbb9551adb6db367165a6b6c95b6d223d104b6deb5440c952274676d81a6ed6e78429db6000047102ed6e782e9d6db6c4eddef96ebbe5b6db653377be5baef9d6ca126850d6df05b12acf00448429b29746b66db2ec3b8924d6d9b6cc786acde32),
  (0x36a76b2f2a30304436313b29643f421d8,0x35b257ca206994d36f82d89519e009e2df05b12a33c013a10f50f6f5bd00001345800009b08362c87276c08d0604eceb606bafb69a6d810933325b3098ae67a13ad8000091081af8e9ad983cc035f496f40467ed96676663f64a8471f4e992848d0a359be0b6254cf004b10a7734d35b66db2dc251c496db36d9924a4c2eb3a0deae8),
  (0xb3916c3b463540403b2d3f484a4427428,0xdca78000149026080026c329e000053196c6505fa9cf3ad8130400132194f0000288caeb83ab4bd72d800004f16c0d06e471819d9211d005d701faa18e5b00eb660bdc290408eb601d71b654935b6d84763c59e8cb5b6d86bfdf9db0a76c1730c9e5af7ce859a53333235b01d61d55c89526b63623b77951133b96b63635c9bec0f1cc23b05924be1edfc4063ad82c2b8c35b91400001148118),
  (0x5598a0353a3a4d222f2934352b70896c8,0x3400008f08941c1968b2c9a000023428c9f05b12af3c013c41eacad6fda5193e0b6255e780268800009a20d32bb07b7d947269ca7f8d3dc11d006911ccb48a934026b846972b72db006d15a3940f71488e81c767a1a01a45c6f123407171bc49a00d6f979d465c9e5fd63d10b9d00285024a1a07c16c4a99e009483229b672dd1a3947c16c4a99e009382000049c159cb74d6d50272840013a1259d8642c92),
  (0x238eaf692b3742378936572d3e4a2b478,0x1a02d187a34d96c4a8f003d58040003d5804a570a30f4d37a96c4a8f003d48040003d4804000013610e05fb25f05b12a0cf00567488e6f66319e456f9933d3a0021cc55918cb1b6d9d2ea8065729d00949af2a9249a0000009e2f82d89519e009e2b8caa5432de80bb56c178a76cd9b6c83662fe9a60588e856e037c59346c1d79a45b5652c6d84cb9349eca288474c5035af2868000111040d964de8),
  (0xe568941e32372e372b8a3737402139638,0x1a000009882f82d8950cf00508496956c4a8f003e68040003e6804044ad1f05b12a0cf00551544e4ac8d94df05b12a6cf0056653600005644acc43949930e57275b6c0402ff7adb6303ea870013ad80201252d6db601ed4215c9d0194274729a000000990be0b625467802642344ac3896f4065254bbe99d834ddaffa6f53b6db385daffa4c53a06d0874d1b076c8a52b1966019000140ae826ff9015a29),
  (0x29a1946ec918c05e821307906872107858349,0x347414000347200790518680b8a54f00386c0189000e1b007e14db1a02e2953c00e190062400386401000025d02d0bb340000135817c16c4a8678028424bcab62547801f9c020001f9c0258ad1a6902f82d8950cf0053100000a62000014a1d5b12a3c00fca010000fca010000029208622ef5b6dbe57d6ecd805644589d06b62547801f7c020001f7c0231437ab69bfcb15d54558d27412ad8951e007d90080007d900d286156be0b625419e00aa2ad00800298b74b07da01000511d59123275022289d6cd802509adb361ece0f609),
  (0x72b9d3840bde41bf129479f29cea7,0x1831f2b8475b3a9d6306e32609358d8d96e2dfd32c6d948b716fe99d03e24a0d01cf0c7a921a00419be5dad291a1281653e6ee3de4d00000278814df120bfca445a3ab0897cfe2ae0a3b60216ac225f214fa728eb022a43a290860044d6c083762f14f1f65cc5b026a1700cc56e8d98e8e2053af43090342d8951e007ef009d364cf3520),
  (0x1a1e30a16334515455205a51223170518,0x1a0089868071531a04a72bd54a9a073d6c4a86f004f11cf5b12a1bc013a173864bad000009a2000009b0aaed1193b0112292c4933a1ee9000f88103bdf634d07ba4003de042828f012a3a4003da046e87aa9bece816faba681f0001e9020cedcf0b365f0001e702146b73c2cd9d004100a34312863affe9ac339eb6254378027886500d8b258600001344d31495a999),
  (0x8b99bc13aa74e0fed1da162edf537,0x3599aa6e6edc93b16599ca780001493729763401034e8c6f3eab476d2ccccef18291ea2bce805594369407c5651a00004985f0600024c204e1cf4d6dab24000244209c86ccf92db94f00002933400025882564a6ec5b3ad8130d9a6065b6074bb4b0730a7412d2ad1adb03c738224d66c0f2fd347865b6c0d77f7d4a694e80001a7b002b0a143da0),
  (0x825b2f7053292b62291c85304748292f8,0x3400001fe80c1d2001fe80876bb31c5d2a10007f60245b08b24a83f3a1281e3591d34000013c5f0300013c40201a3a4a64000268e8a487a2038cca9e8912fa74015c7aa926b109c8007de02232fc504b642fef7041e9d018550d1b5b12a7801d12008000e890044a215468cd8465f7fa6b6d9b6db6d88aca92db6db1b72d2ae9fc59d181c8973468c30bc44f24),
  (0x38424c4c4a3f91c7a3c79b4342474d3a8,0x69b6c6a7434fb26b618546fde1127a5b63363347f1bc4c63f3adb60d98d5302f069e5b6c1b741aa605e0d3cea4283e15e4e69d0d000044e05f0c00044e04000008f40939a7468f8180009b0b296c4a9e007578020003abc0138a20bf3b764d541f3300013212e6953c00ead00446ccce70f9a5498c980002920f9980009e25cd2a7801d56008a54cce70f9a741f330001344b9a54f003aa4011779ddff2d796c012e4e88430cd11d6cc0e5112b0822935b6ac0b41317e6ab95111a30a74423a55484441103e34f88d31),
  (0x6ed3a50989a9d5b3724b365293397,0x1ac336ccd5db1eb0cdb374aed8f75b3e180008e2646190008e2ace6d35b600008a20a6114464b6c000119314308a23274c5037650d46000111041b2302cc91ac00011e161b538c0b324d6d6300008d084be606a596c00011616d1b76d924b694edb636d981288a08fe75b02a4227c096cd124a46ee33b6c6c19b18d96fdf3ceb37c797a1a6d87e9d0d3ec8),
  (0x2157525465accda77f4c4d70475356698,0xd02e409a6b6c2220008a27488bed12db611100046549117da275f0c00044a04a140959435453e3800088c081f619c0091a000048c17c1800091827c70001108105889ffa4749a1f018000a22a96c4a9e00778802000361a004946b834ff2bf2d81f418000a49744a9e00777802233546f144aee23ad816f4a9e007768022aeed39190888b600e4fa8cfaf97ec0c742a03c57769c8a60845497c060002920502bbb4e4530423a000f79156a9d9218b6cc142909c57dbafd028e9f1c00047842d3a2d8991a1b0000d7d801d475fe83052e4),
  (0x3d4d56b2353b3b371b2a49ae3e5a33308,0x6800002270250aa346c22200089408ec2a9a361110004460496c52fd6c000014c5a5b12a7801c17002000382e004a8b402b13b0c311fa329d9d9981023f4626b3a66db0ca18e504b36d8e8a18e504e80aa28d01ca35545340000009d0eab16eb5f00c0005674b6254f00380e004000701c0082da8544ecc039dda92f0f53a6d84440011a14e445cec96691b1fb80019c16dbc0aa8e9),
  (0x2f99527dd3b1dbd69274ab645a4f7e538,0x60eca685c5e9d0000f1b0045d02ad8953c00e1d801623b6490680c140702a99196bcd21b6280000110405615ea07135d5a8888d00002520be0c0004a410000023f0200004920559b299f9c12989a3e0300014212508880023d0222babf7cf24d62a6aa2f80c00053100000a63a11100047604000029c2ae6c44466d0a290e3f00c0005674b6254f00385e0040006d2c008408cd4643ddff3448ec0b7a54f00385a004507706f72b2754f3363a04440011a8158ae7392a069f6dc5b3d60001c290020006d1400aa20466b4408294062476cd812a0ee0f2058dca6f0ec70d867873622c4e02d3de71d0048ae3fafbf50fa5c5b0000780803a18c08cd00bb42f61348ec183b82e0201ef1e65b1),
  (0x7e8483414e5473e677377a50637c6b318,0xd61c22e7ad8957bc0125047170c86c9358707ba2b6255ef0048c11bd5d9b212cbd0e1173d6c4abde009082336d78fa294ec363d8105f2d19e74e10001e6a00845bba8d1c60003ccc01084dfaf4d150000f310040000910830d9172529c22e7ad8957ef00525f0001e5e00c22e7ad8957bc012c4187bb82cceb1c22e7ad8957bc01244386a47632d8c26a2739ea33b174800794802f74800794802059146908000f27004356d13a6ea49d2001e4a0086c849e312a400005113610001e4600852525ec99d8d09d0007908022e5d9cf933d3a305912992b2),
  (0x14a95ee3231b551af89a5109e7c40bb1342a9,0xb76ba759d4ebe250001445d183d6c4a8f780288aa01da237e84be250001497460f5b12a3de00a4800005261173d6c4a8f780292029a237e84e80db220f85659b6f8000f550043bfe38041a67248008640a1248008640a410010c812e490010c8176b3f2bb349af8d00012d0497450000f51005214349128d7ba30f0002560ba0a0004ac10000258c20003d3c01741400091c086bd91f4d21173d6c4abde00922e828001290400009482f8000f4d0061173d6c4abde00914086a849c212f7461e00049c1845cf5b12af780252f8d0001270630001e9600c1ee8ad8957bc0121810d914b727d9d1940003d2401062f1d1a3a0a000488610001e8e0085789c849a3488003d14019040012c4877e42ed32d7414000970800012e17c0007a180308b9eb6255ef004ac10d52525dc19845cf5b12af780252f8000f410042bb39fc18a7464c214448),
  (0x38614a542f363e74817596ad3be04a408,0xd02e815d3cf37294f00002927b65d52990eb08e8cdb031d028661f6e5b6666d9f4b83cd8b86023a04a43abbb2340241ca1e2da4d0069adbc83ec3cb1a339000f6f00445b3055f31d444740e7ad8956f004130100008260268a31a0422e7ad8953de009c83229ba7d4d0e521173d6c4a9ef004dc1000013705a302ea942f88a0002b2e8c1eb62543de00ace82a71b6a3a93461068c951b49660f7456c4a87bc01597402800159845cf5b12a1ef00567404951b29675b01b5612ed6525029db01a67342908e39),
  (0x411c2f867e2f20373421343831776aaa8,0x6db66db70d727052740044a3497940f844a6800009e200002742f8a80009e20916235b673400013466400026c23692da7f04e6092549af19d04e0ff4d66c0d511e15259b30a288f0a93a04de5b4d6d98288eb612c6d8791a3f6159d11407c4d5346800012e17c68000970811fe851964d1280002542a8259ddb3a9d574a70000498653c0000a4894f0000298cb631c436b4f9),
  (0x2f3b3a4c2b7e80b355294b4e311c26338,0x1a0579e2fbd934010bcde0d2aa96805cc29496d1739998345ca12782aaa23a628162bc634000090827c6800090820000025208cd94f0000298eaf8940005185940d562a94f0000288800005117c4a000284200001421682a659b87d0a00029884ad898249d6cc13d81d6c4a00009621d898b49d6c07c680009225eafeb6036aaea2e93a008e51a661151ca6b1b365d88fba),
  (0x83249ac862d9d980731d2ec883a27a04fc359,0x3e228000acba307ad8950f7802b3a73d6c4ab780210c020001086010e12a473859e7ad8956f004208040002104020bf431941a6929a9001294a624004a4e94d4800949729a9001293d281be895f2d00000fd7005c40039ee0046153056bca34244001faa00c8a376d07a694a488003f4c01000013704cda0f5f114000565a000048d0173d6c4ab78020dc023568b627993ae7ad8956f0041a8045448fbe166761912e87742669f88a0002b2d000024380b9eb6255bc01062010247db8a33b6619a05d0ee833d3adb504e2f5f40968000028880518edfa59c6639eb6255bc01052010816489aab94e8cc73d6c4ab780209c02101e87f0765b60e2987531e9),
  (0x16190e6dfb6c123a9461078606da6244f2899,0xd11d00a6780dfb0142d8953c00e8d80134c0d7c0007fc8022f814000746400bc1b08000ff70040003fdc010e7ad8956f0042e8056c4a9e00745c00bc360f7456c4abde009782e8280012f061173d6c4abde009783e2ad8953c00e8a8010001d150020006862002240a31a083dd25b12af78025a0ba4a0004b415c92a7801d1300322001d13002229bce29a083dd25b12af7802560ba4a0004ac15c92a7801d1100322001d11002000027c24af38ad0000028c308b9eb62547bc0146154a3d4b4da400005086908b9eb62557bc014219d300001592716d0d0275b351c9d00a84f635baa4c22e7ad8951ef0052451d8d6ec28e92e6957bc012e1845d25cd2af78025c283dd25cd2af78025c2418e92e6957bc012e11372d742ca96841ee92d8957bc012a174940009509b2ecd340422e7ad8951ef005084948ccbb3508b9eb62547bc014c40000298eb5c55d09),
  (0x123349332427503b3c5e3832233227948,0x680b9a0095c51a5e2a988000051416ca4d5bb0d06d5dc172745734ec6740d6451dd6b80c00159d0dabb8364ed806d715e10f59d54d869c85d9b1294f00002926c34ac94bf22674d81ee1a8e42cb612ff3adf769d007146f5b068d6bb8324ec3d792bc9d12ac00bfa4004002fe90010ec01540f40900),
  (0xb79764093516b79119a3168f89977,0xd350000024a088806bebb49ad8c00002689a9505068758f2db1cc40004e58f683cadf010511d6cc0f53d73f8ce4d3636338c473507811666db149f3f145fbf0b98e86030e219234302201afbc526b66c16e828343b3396cd98a350506876673a6c17186fd891a6cc461bf624d6605839d14b2db603daa0fb201a740b86806b8),
  (0x38351c2f2e394c2a3b1d619d624359628,0x69866cc24891996c352b09224667403715340251ac3a6d5316db931713b6806b2aba6b59a400005253d14a81b19d0160b2ce4b630dd7f618d174e816194349140214c80a034b01688651a000012704ca000009782640501a4808c407b24d6c32a000024a0a1cceaefecb619b6cf5b39a4ad4eb6000002420ba702fc574b6d98000009ca0da79e09dff9),
  (0x2e3037715d2e23597a2f325880763c2e8,0xd06a0da1d26a888dd7262c276c045955d356ce813100013c66200027e09fe0be6b1b69120004560525b920213b0595422e2ce80cb1cd4d1b2a44800112814a43a8d6d193000052491000223028db3f6793a3612088cc4b0cd91f834ad9d36252240008e8294682b4d368cb00004f12440008d828d85d9b12d3600001344890002320a494bf226761b34bb4aeb65a74d848041324),
  (0x57194603895084444f5696d268466a1906509,0xf835c3c001496b8180029206b81800288b4c28e6656690a00044610010c030d7fa465a0030d724b65a03c52feee94d3483dde00088b6003383dde00088b6003283dde00088b6003183dde00088b60020221854a0ce86acad03409595a0d0a0abc1436deffb6321a0000443016b8c00110c0400008da022f729fbe01c8d02c59851a520d13546a089a0000009c82000027102a58e30ca29992198a6f02d7018002b3a3535662582770e194674c000056740000050842a640501a1c02e0d1c08d5d5702bee34c434c80a03428043a1cf003019e87b48ecdb489000237029368e046aeaaeb5171d837431df966817d7991),
  (0xfbcbcb4b7759b78ea9c3d768d1e57,0x35b000013c47c0c0004cc10e704cac25b00001347400001310428d0598acec00004e47c0c0004f84512eb2d3f675bd40aa38e4935b7c0c0004d102bacd49d96d8e610002724cb262f919a75b04d0d5ae326b6076a03a7752d831cce22148d12c23a015423f926b6072bacadb596b6075b262ef5fa76c0b38827d0afce801a1128d009c1fe9a1f018000a22a8357086cb592),
  (0x1c914a2794cc10b6621f164b02e180e854459,0xd802aa84ca98dce8000036e804c4f543400001b6c0370a6a28d1a35c18002720c8a000012a810a8a34d8c98000288aa32845366180026e0b7381d809464c00014900000a48000014216b81800284200000a709b30c001350699c0ec04e806cc30004cc1d8792c9b2d36c000004c4170bfd0964fa76030e60a9cc4839d00d9860009d0eb7b5b099680000026c2f17f408efd48cbd00b7e773a01ab0d7db65a011d7ee4912f4b60aa599a53ad928a28727f7e424),
  (0x94413e448e4043441e273158583a36388,0x274c00005667432300281593fb32cb732bd847403599352869a423ba540ba842c1818ec025426965506a18e8d70c0012616519001408d8200037b80471a01b2180024429d9a00d90c0012c75eab5c06000ace8b53574db51ac9d6c0705651a0945a9bf724d013080013c52d85dd1532d01308001345aff34ab9a9d8019864d5bdde75b001a5a50464d1b02994471452),
  (0x3486291c212f23222e4b97831d21235e8,0x359c1c95153c67c8003c4804f3208a03c48058b25412dd9d001bc60dd51e306ee817614d3401ac46fa8952c46fa89d00b4cbd345457e54992a02000524da49e73fb3ac6c3200a03f7010640501a1600a059a20b0cb1b00003f501000068480263168ccc314e80d22a3401b48a9a01a2fbeb405464000502a8d35b519c9),
  (0x5d27634d64ca7fca51826f4754326b518,0x30374850c130d2ca4dd75163a29028cf0340000f4e011900501e9c02f06819001408ba02e82ac346b86000908222a2141051b6346b86000970800012e1000012781000025f02320014097c0ecd156b818002888946c86000950a7af1529e0000526536bb180029294f00002988d98c00126149ea6a6e806cc60009109be2a8ea936bb18002860836630004b13dc9f649d24d74c001246500004910d153b5b318002526d6d3be274221464002812881d2aa34e528a1da554d09400004e84000026608d17ef5ae06000a626815b51ac9),
  (0x6d0bdba9a89abdb53a24c86f63c67,0x6b66db1792c449ad98a9a0b72631196d98f82d8950cf00524d06b8484e6e9d6cc0cfa2fb2d4b66cc2650be0b2986823a0418fa86807ca2f99fb2354a03838f37eb49a000009b080f26612c3cf9682a63820720c64d1863a3b2d9d4c08a15aa3a064b2d9d4c063232a2db875ae8a14dc1dc74033e11b2a35fc9ac034aec1beb87b88b035c653b658ec6531),
  (0x7b15ebb3ab754d5e919ae4eb5ec07,0xcd10b19a1a273dce0b719848169fd6cc75803e739b5504a5b00a4739b5504a74008b71a3094d0ea94d631f05b12a33c013c4d121efeb180000268e9bb164593807470529627460f88fd346c32c14a5c96cca58294b93ad80651ca35b0353b59e9acdb6c4d7e63d92db6d8cdd2a97b5d9),
  (0x1b52698a47ae403d764651383a5a62938,0xd052941a04828001aeb8008252868d70c001228128501aba35692346b8600090c0800012181028b607bf8764d02bca41f0974a0fa5f05b12a19e00a4be0b625433c014a11f2d771be6c7ce801f35be3a51079683a75ed5cbfa446536000056745436c11cdf0fbd8731d8b8f66196ad5fdd476c037184616320fe7063a03d6f8e93d0e467439830431208e801b2180025c26b8d83249a006c8600095092dc78ade195311ae0300056741901406c08022ed6e61229),
  (0x7f059ed6fd6bc560e622b58ea13f7,0x6b6036f3f510cb52d9836ac17b0a625ce86281a1aeed0d000011105ae30004441006bbb4682506ba22bd24d00000278b5c180027883beb8ecd96b80c00159d02c9ca9e969db00e26ec6ac5aa1ce806c6a385b268318da58213b4b6c06e127a18640ee740081e2a4868c040f1524698c1933f009ac9ad98719b4f9277e96630e6ae773b4769),
  (0x8e89a48bd0a32866ca9ba650e3bd7,0x292d70300052451b8ae8068d035b63040b05f613a00002442c0db94729a6b86000962c0db5c38df894916d06ca1ef33eb39b6db66b5432a6ad4e99b1d655468072ec7e6124d19a918fcc24b300000a23a1989d8ef8cedb6156a1170553a183832cd0596c6cd132c611dcce9d8646d3b2a65716423ad80cce0cb35e64),
  (0x88a523332c1c6a294c493579293337268,0x346b8600093c0bc28b8a547801f0c021b6346b8600093408000126811714a8f003e0804285d9a294b149a8c3aaea3666ad084a9291a6e929186eb80c00159d80800415013a45dbb00d6e7209d0d70300051859490ead7018002b3a2a69816ec0d6e160c57275c06000ace8640501bd2008b0611938117830f19d6d8c0808f6b5b6c06d72ff1e274150d6e2a),
  (0x943b1d409f764e40502f49472e474b588,0x34609b5d2320e940922d70c001245a557f4a4b63604b86f8548ce802a8a3694031606e776493400004d8611600013610000004c413d1b457da96b6e6800026420ab595b0c2da3b973b6d815b768cb3bdc508ec0b390ff798f588e6db6087390fdc91a008e805dbb74164d6db00f7809ca58ff96db0652b809ca58ff9d0176e7a35935b60273809c9f62f96db0256ccaa0b257b11d0e0a0000d8ec0041aa4d0),
  (0x725b1e3365332b48462f1ba9844a82b38,0x13a600002b3a000014c55020aa1bed11d8446000159015b4710996bacc275b0d4ca7ea856f400000288800002842d564376d8116e4cca4eb61567f2dad800008c40849d59cdd027000026899ec06b6017ae40104e81a894d21130000a63a96c4a8f003f680400036630010a256c2860001444ba2547801fac021ba4816c28600014906ac78f13a35413919044a048840000910b8336cd6d703000524136ba4641d2812c5ae1800258b4d4a5c49),
  (0x3f282c324442606f3573926c8bea9d538,0x1b6cd826c52155e675b0654d0a35b01975e7d35b30588dde92dbd66c74b2547ea59d982538be73f8b5e75b2d8951e0078b80202a85a34632e4951e0078a8020fcc6c71269b6063699dacb18cb92547801e220089a897ad52ce8d70c00128818850c80a034960044dd32491a078ad90c00127813f3154aa4c9a728000009e82d90c00126816e6369c1b4a11180005674b62547801e12008000784803a8001b3f800863323b68d79d7018002b3a5c12a3c00f070047663917883908ed9b025c65ead28517331),
  (0x833d6145454b2f3c481c444d7a53602e8,0x1adb000013a12548800091823637bebaca989a0ddaca616d3b3d000012e120e3323b74979d9b036639052ef408eb6cd84de6d898614b66db1a5b30a3a8a51ce805e70fe964d36c1328994c8d2cd9b60ce2fa1ad6e79d022878d6c00004b8410a9d4d6c00004a84095426bd6f6111800055154000029881a9c3813b0482000910a427d9886761c6180008c6021427d967674d817e62192),
  (0xd08553950da556a1ca4d8c705fd57,0x1800005110000132136b7da2efbad5e6889d1b075b5d6b36c363db629513a6c3db0a69ad99ac862ced96db6db60dd5150189d3b08b00009b0b280454d0a695426c00026420866855261130000a4a13600013c414cd0ba426c000268868a25adb6c00004e5b60ddc9e689d6cd6c4a8f003d2c010115969ad99b69967438c32d99b6e9167438c33adbe548800092821b9594),
  (0x3d5e41c6717f292a4c2d5849492a2c448,0x300a469226c94a73a220a3305320280d5e8011c688b22961436160b3400004f8400004dc184580004dc1000009a408000009e4096d84460001521250000099c08165aedcd00004cc10f67000026c2ad350bedd81aa686a4ed84a98bb93b6f400004d101da13bbb6c2d4b2c09d2584580004c840b0aa994d369a00009e2047a656d34000134468f563b76c0dc85a49da518a0a554dd5800004c41052aa),
  (0x65329a44eba6645cb664fa3b11307,0x6db02580f4633a109b00009e20f0cab5a1c840009782dd725b226caaa55b6746c0faf6a69ab60b14975ae0300056740b4026138b82547801f2a008e3f43cb33a36043379096c13c4a2a3676116000132125006c534213600013c44abea7d68426c0002688b7212f2736db366b86000910b84abb6d96740280b34d009483eb492),
  (0x7d295d83583f3d53602e4bd694d5252d8,0x6d0100029c32a600005113fc26026167d3591a8253a3512100025f02b334dd3b2d84460001590000009740ccdd52043bd380000096c09c56683d3b73ad8081a6edff4b4b6c050a9bb7fd2d3a0000004aa04cbd1d7aca1118000567407ea9670695a75e7e4cab039d1e15ae180024f02071a84580004cc1317c55b12a3c00fad0040003eb4010001b91800866aa19613600013104b9a547801f560086fae5524000005085ae06000a10c26c00027c25cd2a3c00fa900451eb97400f18535a037dca2709),
  (0x753065edd60addd25630a08b45d1f8f47a619,0x3400002550200004a3016b860009460200000955009901406c7c00867d4d94f0000288ab08980005084941a2b5c30004a101713d77d4a6d763000525ae06000a4c22d71b0005316b8180029881ae06000a582000049f0169d4cdf09d845ae36000a22d70300051101ae06000a482000049d0199b84d589422600014900000a480000014705ae180024d80943b165567653c0000a63a9941ae06000a28200004990189b83b3894a7800014440000288e8000028420d70300050c1000024b809c3b11cd67600000a620caa5b70b5e9d6035c300049301299baa3596035c0c0014a1000024880952abaab5d3a6a0000024780a995061597420000a220d8fa96db95da76661ac49232523ceb6c1ba6254bc74b6c1bba49f650773b29e0000531d411417074f92),
  (0x414f464e5b714e99394a4d9d246384718,0xd120ebe1e65269316db1a6625d9b5d684751d6c14b028ef0972d235b6db61ee79b62de4e4d6deadb6375a881d1398045445eb0000012c4c91efae871be31db6019868773f1014946938c1d6c001481c005b6db64834beede8754c5a00af0f5215bc8d6c07c94cce4fd961135b60480bf7929826cc5b749c60eb6000a3fe0026c5261cab64e5fb0b51d1d602bc0d21c0516c4a8f003fa4017bc1a4602800010850045b12a3c00fe7005e1a5c2ca0a2b814c80a03642004d38),
  (0x3242417e63d29c625a2c3a38503e56408,0x35981dc0e2a64d6db02fcf92c2d94b6db051b3e4b0b653a1ae180025e0f8a00006d64008370346b288a036430004b417d37034d00001321000013e17c56c4a94f004c8406c86000958361e72c4bd64d00004f19c56c4a94f004f11552c94f78267604e980000aca76ed7e5cb29e700002642c05bb5d9188a74077150609359808b8f09bbb2cc0d4ac784ddd9d06c86000950cc1ca424d7ab02263bb806cb00000a22c352ff7d32fe9d8c2e661713328f9),
  (0xbdc9962477edd63cc56a28735da37,0x7ac0000049141cc29496c9f3b66000036fa004d1726d0bc13308eb31580615c31ac00009082d940000048204668150166ad80000524000004f180a195badb1b2728800134671f51eb6c6c9840009ccadb344c9d00063534db18b9089f5b636524227dd250100a34cc00000962d300a69b09080012461217e6b6c6db11ada2d84e801011e8),
  (0x1cb0c663c110bc60312f3261ce52c1f4a63b9,0x340a8d30d23036529be2b6255d3c01494a6f8ad895191d3e81494dbb4a8fd3a7409c20aceba9600d3193ec7fadce811dc6d1a00d6fd77893402e3b6a7acb1a5dad9106d3a1ae180024a0a8a170a049468651724a8c83e80f9c0646409407ce02d90c0012305bb123d3400000990b5c180026422e4951907d01f280c8c81280f9405b218002420e88b7c92f8ad8950a7802b3aab5c06000aa200006e24008000128818092a35cacec0001b87002176b299914eb830004e5b00000126181bb594703a740364300048875e98b126b6010d8ec93ab2),
  (0x80705d3a443ba4433e4832ca92b4222a8,0x1ae0c0013a1600001445e81551268abd3b66c1901406ef400cc5456bb4f53a00002642daa0799adab252a483574337c02e7401b37b9d223ecbcb6e8db9d223ecbceb62d8951907d01e340264014078d008405cfb01269b1b6d0f335b3232f58083bf282720a766cdb6a6535f06eba7494a28363da8d00000962f8ad89553c012305f16b96c4aafe0091820d7747d340000491000012105ae180024208486c399294be2b62554f004b85f16b96c4aafe0097084e5739149d025971a3404c04d024),
  (0x59bf3344879e384f7eb75cac894a9f648,0x3464001409982d82a08087590002814c56c4a8f003db8040003db804000014912fb65275b300151f4896d9b607d498e6c4f4e8f56b62547801ec4020001ec4020e2a8ac0000288bd5b12a3c00f5e010000f5e0103320f76cdb6ed3849b274c800281345b002014d6b62547801ea4020001ea402097dac13a1ae0c0013b06c51724a8f003d380642001e9c03f620d3400002720b558329c9b106b5c180026e0b6b81800292c1ae06000a109a752c25274d7060009a82d835c0c0014c4d6b9f4925a0000051128714490ce1ae06000a4800005240000de180166a39222469d35c180027c2f5606a5cf8d12),
  (0x15a88d49418ae87e4c67c293ab9162c592389,0x34591f3a1cce990005027102360a9901406ff400cc5d0bd79e5390005026f02360631c78e48a9ce4001409b409b0640501bf9002312b4730bfce83648f942667e2d72d8950bf802b27c5ae5b12a3205fe8159b23e72399db606e0e47c5e433a00a14c8002813281f9a32000a04c605aad96455b12a320fa03e4804c80280f9201081a6102cc800140a4b3200050284264000a051c15b12a3c00f8e010000f8e01061c45d000009f82d990002814c4c800140a2820317e551100000a182b6254641f407c3009900501f0c03a132b770c01390392747ab320005029c2b62547801efc020001efc020c585580000511664000a052856c4a8f003de8040003de80468cc90ddb36d9f4e0e989),
  (0x3508c6e34512ade95547abaa95d3dc0d9aae9,0x1b72a312a4f0044846d8cfb594ce8014a1b4d6d80fafea1225b6c0a57f50913a2d8951e007f10096c4a8c83e80fe2013b3108486ab050640028120e010003427800438144427c1b148d0d70600098c08c28b92547801ed700321000f6b8011c14de2e413504b044d0d70600098408000098408b92547801ed500321000f6a8010000131404c80028131405e026a1b2a431316aad7018002b8ea4bca3261ca2284e3ea151d7018002a8abad28c8000a056851e69b4f204b0801c7e2d72d8950bf802b2f8ad8950a7802b27c56c4a853c015617c56c4a8c814fa05584f5e69b4d8160bcc1c7e2d72d8950bf802aa08f8ad8950a7802b2f8ad8950a7802a427c56c4a8c814fa05485ecf34da6c07f11e0e3a6a320002815c51e69b4d80fc8671c75c06000aceae307b12a1cf005512e307b12a32073e81546446daadb88da68dc8fc56c4a853c01593e2b6254640a7d02b323192cf5f69611ed2c7595ae03000578795e2001f6c02479a6d3603f08e471),
  (0x2f8e4e2bf891306824180cd4312520d044519,0x6b6d800008a408ab7648ae52cc02e9a316b0fce835c1800262088a000068760023361250000a22f9460b6254f3c01445501b30c0013e17eb35424a0001497ca305b12a79e00a480000526327c16c4a9e7802920366180027434d66ba01b30c001361d128b5a02a96b9395136585fd533a01a57242933b03c1592a9ea7612a00013217ca305b12af3c0132125072bcab29b09500009e2f9460b6255e780278800009e3193e0b6255e7802788000004e84c2d2d6db84e80004d17ca705b12af3c013446a96b11dc4edb0587a30d4ce803192e9adb600008b0827fd5892),
  (0x25a745a2782c7d4231371847ea17e2a8802b9,0x3401b30c0013c7c32dd42450000acbe5182d8951e7802b3a00ff725b5270de585f1ab3a0228154535183e4b6254f3c014c5f128000a63193e0b6254f3c014c750000009e82e108635183e4b6254f3c01445f128000a23193e0b6254f3c014440000288e8000004ec113b36c276c8c1f45b12a79e00a4be850001491f9e1bee733a15007d76a12d800004f1000000a4c43c38393674db1f1c00046e046c4df7965b66c72adfa5a50a7612a00013217ca305b12af3c013212500f0aa069b09500009e2f9460b6255e780278800009e3193e0b6255e780278800e6cd925b6c84e80004d17ca705b12af3c01344da57848330ced8d8fd245a2b854e80054ac024),
  (0x975b5e7d563a575c543479683ac3c8ea8,0xdbe380008d202f1000fa180125de6471fcca23a656b830004d841a360309340566100026426f84fb1fb2a4cc20004f1320005029347613ec7ece81308001347f10f70e0a581bb30580d3b1cec254000278ea068802824d084e80004d106f84cf2db284e80004e428ec26796d9d03754ea48a64d129b12a4f004550166ddb3b5b87296a9344004530167b2fd3cce29cee5c84c0453d823a0d7060009d0d2ad8951907d01e7e009900501e7e008b0a334151734a8c83e80f3d006664094079e802d9860009b0b7d8aa92d7030005245cd2a320fa03cec0199902501e7600b661800264347b15),
  (0x2a1105a468a27e2f6a512e0b8c2580a906329,0x286409407bc80317303027680c00149f72f6a274004a509df5a000014c406a70f84c2450000acbe5182d8951e7802b3a5b12a320fa03dc4013200a03dc40107884fc2c0cdb12a320fa03dbc013200a03dbc010297006cde9d8494000288be5182d8953cf0051154b6254641f407b68026401407b68020f0fd459250928000525f28c16c4a9e78029200001498c9f05b12a79e00a496c4a8c83e80f6b004c80280f6b004281fa8b24e85b12a320fa03da4013200a03da40102cfb04c65b61744a8c83e80f6700686409407b38027e8af0a071a73b09500009f0f2a450373629b09500009d0800009d0800004dc16b830004dc10343718c9427400026c3a566100026a099000140aa3478fd4a50cbdb7008ecd3a109d00009e24c20004c417b6df550ea77e72241381b9),
  (0x23281e03d6827e4baa975f590720f30a4e959,0x34956005ca7000a600d12ac00b94a001000b94a0012f40147b8014cb00d12ac00b946001000b94600100034bb001320280d2ec004000d1ea001580d24c055f40299e068b62547801f220096c4a8c83e80f910056c4a8f003ef6005f3069f0280001f1e008c80280f8f0040003ef2004f0d8c000227402f8e0002274022d8951e007c68025b12a320fa03e34015b12a3c00fbb8013c6c60f92d89579e0099c0be2a00026703193e0b6255e7802670270ab62547801f750020001f75002640014099a0200068eb0009a0a19a0d70300051156307cd6c4abcf004ca05f35000132815cd2a3c00fb9801988007dcc00d29a36b8180029200001498c1f35b12af3c0131817cd40004c605734a8f003ee200662001f7100200001461320005028c348f42307cd6c4abcf004c205f3500013081094c800140a10c5c2b48c9f05b12a3cf00551547455a0df733572674110013b04f9d144004ec1173a288009d824e69f578f3b9d06b8180028424b183e6b6255e7802720be6a0002720ae6951e007be80331000f7d0062cd5193e0b625479e00aceaada0300053134559bd),
  (0x5ec7dfd9b4e13982fcea948d9fba7,0xd00d61886c91a052d8621b24d000004d84000044411a9c309804e653213400011e100000144422e0b583a9db6c6cd6e2d05cee21ce800002688037e14ef652d980911682e724ce74602526857acc9adb0117390bf8c52db0652b390bf8c53a008750d606c9e8b46b004f45a6b6c0cae7f3b25b6cc31a4a911976752a400a970b400),
  (0x5a2f3b3e82e24454475340457e1c222c8,0x1b6c1c63461c29b5d1f49d8e80af22db590d004d824404e691a07295048809cd26b61ed3218a03cc12a2583d4cab026de5b6208001e209f0634c81b140a627c18d3206c50292f94386be7a6088eb605597edbe8b5116db198c9f4f71940b2a18eb660ab2fdb7cfac22db6c0327d3dc6502aea63ac07d61f7a57abc9ad816cd6cf698a222db31ed3218a03e4c671973a55b1efcc74154503404ca8a0d038aa3a9d0),
  (0x7699b3497caf6070fdac49f01ada7,0xdb361b9e2171e33a3184789a6b1b0aae00fc258d9965449ac33a000023608314e100a3465000046410000048410c407524d1f128000a225404ceaef2cb33e8500014904e9d654e07a74601a702f63b4b601b6d3cf048e3ce99807fa4799935b3304dbfabec694b6db66cd7b2e30dde59ce80000448407f8b4680557fa469d9341392800228979c79d3152),
  (0x5cdda2d994db324ad19a54ec1c307,0x18013e9398a4eb660698483692d9b050c241b49d6c6506cfca6b60000099085745e4d525b00002390205b51509d6c311622eca4b606b2aea7059d6c36ab1a6b6627446cb896d9812aeb6299d062961d46b60cb21d4d6654468779adb6663fdc99109d301982cbe92),
  (0x353934536cb6e999e264a859637e82578,0x35b0098ff7b025b360812aa28319d6e0a1a3fbf40d00007ea023ae27d3ea41a0000fcc046c15bd0fa6647c221af8d00012681685208001f880be146b5377d50dc619446be3400049604000092c0904000fbc0400004ba0562d54ddf5437186513556cf9500012481a508a36a1a19f741cf49dc5496cf9d0001238194f000028c294f000029c233c4457d29ac690bbc8eb66a52baffad2a85758fa9916cd29e0000518529e00005274640ca022405cf3ad8eb60d6584b35e84bda00d8b6d823467b16d5b220215dee8eb6109500009d0ea4122c37609d44645b34a780001491b460917c5500c41eed8e80a951cc0e922b9282b22),
  (0x3011191b2c452a89672a492c353441238,0xd8aa814a8069d0986b0226358a5266b606a33bb56c000000a22d7467776015629b09d6d8c6990c501ee09900501ee08204453d6d800009c80003d410ccc7e5c9d014a32805340000009b0b550bf35b069ac48c13b6c010f3ea219d363617fbd692db6c1b4c7fe0b76ce80280934),
  (0x303c557e30a488fa6b3e4359904b614b8,0x1acd850cb3925b6d8132298a2a33a020a3200a03c10176940d18d6000ff8131a6431407fc0bc89683458a34644b4343e0c6ec0023209f0634c8d8a046418da2de1eb23494000022e08c800a045c19c7d76e1df93670000278c67800027887c18dd80045413e0c6991b1408a832890393163e22d32000281594b82074dcf562462ecb68af142118a8e86729d066dadcc44d005494cdda21e33c78a315240000298990002814c68ced10f19e3c518e801c9b61449e3c12a2db6cd82031fd07e0c472bdb8e801c9b61449e3b4ca2),
  (0x5b59cd5a999cb3fd8b1b14d49ca67,0x34d5602f4e75b31d0800029213e92ada4eb3619d9c0f084b6d80000099822544cf033a19900501ee8082284729a180007b602000004f843d66d6f5b18ed3aeba27330078966a2ce831a6431407aa026401407aa0201ea9acc1933218a03d3013b3d15d66d0c9990c501e880b5c7e749cc019554dfacebd5809129acc7340001344274079d6d9b30bf72301275b04a8374),
  (0x323c345189af2d671d281ba1f3bf9c618,0x68672fd341265a19b65d9d5071539c2dd95436d53a0114640014098831dd4d541f1500013e13e264281409f0c2c3acd5261250000a483e2a00027427c4c8502813a1a2c3acdd0cec14a709464f831bec002721b51f86d859d006e8a6801b43a9d5343a9dd18a634c86280fbc04c80280fbc06c50614e0e2a6800004c4112b1a6431407da026401407da0200002720800002610207a93a848a000159d31ac001f58080007d602000004fc1098c4693adb61933218a03e90152708001445d9cde87d33b6c0a4e1000293b017506da9),
  (0x9f63377a95e2ad24ca37c5db8533aa3c5e2d9,0x212a00013610000139000013610000133810000138817a0007ca02000013b8119000502770334cf5d7c540004c8496327c18df600132818c9f0637d8004de060d6000f8c05193e0c6fb0009d40a327c18d323d8a04ea06565d4d83e51f00013c612a00013c6307c98df600131818c1f2637d8004da064d6000f8405183e4c6fb0009cc0a307c98d323d8a04e6060f121b5af8a80009a20000268c64f831bec0026103193e0c6fb0009ac0c1ac001ef80a327c18df60013881464f831a647b1409c40adb4bd8984a80004e400004e4000009bc08c8002813781925264d19d657c540004f417c540004ce0628001ed8099cb43a9a00002642000004d60464001409ac0a4531d6800009e2f8a80009c82f8a800098c0c50003d701335aee1793a8c9f0637d8004d10ce45322eb66327c18df6001398c1f2637d8004d418c1f2637d8004fc19358003d301338d8db7890ceb2c60f931bec002660c60f931bec0027a0c9ac001e88099c35989a6aa0000264219d8894d12a400005254800013c46378fdb6bece800009a28c1f2637d8004e8433b9146a7b2ce5daffd0fd3a19cc731c24),
  (0x15088523c1d910c2562a0b8bccf5bb31a7ba9,0x36d851c3cbdd60dad2835872083921ad82391b8b7ca91ad8c691b8b7ca935b6a81aa1105e4dcb6d8000052404b8d8dc52c023adb6c109e8c379f64e0316db63288f461bcfb27018e812458c9901ac414c40a339c7b29386220680003ef0131ac001ebc02c6990c501ebc0278ffdeacb2d06a20d00007da020000f5a011900501eb402cffdeacb2d06a21a0000fac04c6b0007ab0098d3218a03d580587fef5659683511b09500009f0ebcab0b50af4000fa405b0a34e708ec10f23c8f91360f947c0004e85f1500013a100001345f15000134817c540004e60628001f3809f1500013c817c4c8502813c813b46f43b4c84f71d9762),
  (0x2232465f456e4b499f9f1c4d351c24308,0xd18507b83400020102030d6e2a240010f043e635f2800012505120008682266b64a00010b0405e2b5b00001361540000298840d0d3ddb6000014441af3e893b6c0000292054ec989d6dc22e7b1bf80049859cf837c00206089514835b708b9ec6fe001221673e0df0008082c562dcc2741997535b4e00009220890c4f5b6d831dc966c9d61cb28d660d6594d6db0638797a),
  (0x892b294c6494c835493a27394e41323a8,0xdb6640c00201027430002010228a42886ce8007e58212358799c06ceb674300021608996946b6a57458df000848249ef9da6aada708b1bcc0026c2e8600041c114363e895200002932a60000525b00000990ba2c6f800414126ac40f44eb631623667ccb6db6c6bc5b70aba4d3980302e60aad5ce83c380624d0d46cc3558e5968000051125fe7637ad3b6c22660c37d4839d04e24250e7495ae487e049bd11),
  (0x308bc7a432414100600a134ec664c48322939,0x1b19833449e48b3af09fd8bb1d02f0eaf1641a01af4a794f6390d02d976dd76f6f311a0074443ae343d6289a0005edd754315acd1c5d4820005641a0d09cb5ddc522faea923b6068a988f934699a6233563a0181ae7e00041e05e141a60d73d8df0008340b1a60010681061c35cfc00082c080004160445018d73d8df0008240b1a60010481000025c202954d94613637cc00288c24a0001446538458df3000a22ab1a60010381000081c08257884d3a9461373d8dff000a4c24e7ae00052653845cf637fc00292e786000525cf637c0020502e7e00040a0439e180014c5c6b110a4e8dcf637c0020302e7e000406043917e59412),
  (0x31231e3a7c6d92406440433a3a32393c8,0x1a004e709c012a6709c013a00bba868a281922f76891a0000123058d0c002460823fa4fa0c9aad2890400121042376cdf8b152a4ca78000146113080025c211d8c70f7d8ae75500bc108afa3dca53c0000a4805b32bf78943847405b855d6494d08b612492c3105afc18e805d02ee3010e51b65d5436c0008e8c1d1486a191ac0dbe014895a4d03067f3e401bf2),
  (0x53593a5a525f82574d33614e394521228,0x34064c18004c87448d3c96da2a0000278b44abb5ab6761986ff85002a9d800008f8206abfe13feca75d2880013610ca0ca634d540e9c40009908eaf875325490e92200052474e20004f1295f0ea64e81d388001344b90a35932db6cdb6d157fc56edd4eb6090a7f5d24d64880011105506cb2ee3dd96000014900dd8492e3d3ac30f289c47852db330d317d0e2a31ce807646a3400d9234),
  (0x733c3521202f2f29243d4b679770799f8,0x300000149190002814997f9da68b4e81b040c357ffd96c35030d5fff6740358651a09c51e9a025a12bc04b4049565078cdc13fcf61a7403a7aa0340f828869bd0c81a1e0a0ebab7bacf7c835e14000081a0215ab7bacf7c86c4800116818c280011681014289ab7bacf7c8d0c6830009f0f281c94edfabac44d54064c18004e85d92f4843c9eed315243a488001490c9830009b0d312f4843c9eed31),
  (0x301a0803b2411828180988898492b98e06389,0xa48c800140a4a99893a43d29d360c80028134415c32261ed72d801fa9f96d91a11d36007665c61949adb007d874ee55cfe5b6c02950e9dcab9fce8260680d3068130d51404663611c00024608085a9535500002420809154f549847000097080962dff2758d03000a22a8251a4364e094a708b1be60014994e11f0000a4894e11f0000a6294e11323c050298d2c364e09d066cb86b144b2),
  (0x411c212322409a54463e373c72455f408,0x334bd69375b749623a174281a01dd0a0d02c66fa1a048cdf468194c519dc7d59268000004c8400004c4132000a04c84ebd748a659000140acb450d53c9353b6cd112988c515a9cec248c492a76a623a025375e51059346c00c4a392154b6db05080077b00e9b3f57b142ab9db60aff779f32f508e8190005026c2cadd7944064d0150db128e484d2),
  (0x50355584312f414723262e357933493e8,0x1a0c80028136165bc01e9a0543686c9792a48c800140a4a9a1b25e4e8c8002813440c80501d58082c3eb73d960592b785f5a7401ee1b8d9269b6364363becf4cb6cd8d8d77fbece6d4e8163c9d0d00ec793a34096c32ad24d5405c35438195200002932a6000052409ac6412c66740bc631f8ae96aa0cd4b817306648e70dab50e2ac9ba11),
  (0x4030f7a9251a942c2d22647c68402d348,0x786020348d03b7ece825117c51ae688c9f0f00013c6327c3c0004f86327c3c0004f418c9f0323c0a04f853d78ad00000268800009d0800009d8264001409d096a6a6e6b6e27527416454d08c9f0f00013c5193e064781409e24d8a77ad0335b4eac9c06929cedace872ac829ac12c64f8780009d088b14eb5800000a63b193e1e00026c25b69d513b06358003d605ad9aa4a6bfc33b01b31dda48f0ad3a6c586a5692db06d25362659),
  (0x50555b6b6d4f608156736c9485432e408,0x68074aa91ac5baf68b886b00e19b4b30781c797623401bd47e0bd9f5e2581fe269805d6f271690a6bd10234f842c6300969d88b69c27e2c2cce830e8640280e4e014e05780d5c158d6000f5c04020535c0d0000f54058d6000f540400007fe037068082bd0003d30110b0ea1a3e180008fc0c10003d1010fd0ea3794000047a05e8001e780858753400004e847c300011d818200079a02161de6b1ac001e580b494c8000a0564d3b163413e480e8324681dc0674ec97a64ca9db600dd7ed8298b9),
  (0x7885c5ec3938469732550998e7d97,0x36d878cd104492e740d93541ad14267f2ceb21a00002360818bc12e68f2e46800008c82a504f04b9a3cb934d400004d84194d19368e508b66a808001444acde045350307cc7634c8b709c416f551d6c0166d3e96d430cc5b000a37f6fe7aea7ea3ad80989da5867870226b66a11fe9e4289f3d316803cd0d2a4d0240bb8ecd80328c5e41549a5865d2b1d0300a13a59e97a255459b003439e7f01670877571),
  (0xbb0cdd27b191c5989982c7089b387,0x35ce000092231956cdb60565b36661cbf8f26c1a74125546b3000043410338f8d849adb60995f30a5b2cd9b668ebafbce1ba77940a4d46848800095084d9353435910001261162fcebd25b51a49d983254534d9d36488cad12ccd86b1fb887d9d6254c3a34c0d20c0faf64d30d39ce5c3552),
  (0x687922237360708dde2b382e1fab7,0xd86c0ddb51b09d6cb26a358c3593534038bf3a9ea2ebba640c002190216354d0d6e450850cb1aa68d6c0000938222800012f0458d534d6d9ab1946e189004b6c00000a22c00000a10eb87b8efeced980cd6134795dce75b02c1cf1e596db6039aa0fb451a75b619e0e78e6cb6d80ad541f68974e9828374824),
  (0x78d73c05d7b3f15ca4dab4c6d1a77,0xd001371436fcdd2d172e86fb127cec0001138101c2e28a0054e511d190300083a02170d315bb143ee359400009082d8000129045cd000025c26340c00288aa0ef15ba400012a10ca018005241b519edd6c022a288eb601a9d8b13a04975346032c3ccd6c0a58799ba092ca34c0c92ca69b048bf9a),
  (0x1e8274ce7ab3a5394d7347523a483a3b8,0x1a0136a068c698004008040814000729008e34f41a30a382b2060010fc04196d78a121a00008840800022280b1a300088a02c8180043d010b4bd3766468d44563418004dc17140839af85949a01930600135053100013466100027c2bd0f711dddfcb260c002660a620002733080013a1a643dc47777f3a01f099998b1e4d54011b446c056b59115263260000a480295446c056b5911d005837df5ab3978c58d992b31289b70f21e28e802e13332665c9a001ace1e8d69078454a9c3d1ad20f08e800709998b49e4),
  (0x64647fee7d4b4f4a4847523437484b558,0x3403a2c0008b828ae3724c5d23401d160004541bd00752c17935b2a250000089834af55dbac16a4d116ce786000524e7860005310e7b0002220b9e1800146173787e0453ae2863ad80dcf0c000a10b9bddcd7e567f062db01ab82c707a8a76a3ac0124f7735689d8b98b600d5c16371bcc5a51d6c03ddcd5a127c062d0096496a50616f4a3b3002d5d15fe535e0fb8e80a70bf04548680ecf61c66fc8d300662a6d92e29c44d3019712056450858c5b6c00d5596fe1dbd35951),
  (0x553e3c1c221c52952c41382a3b7c1b508,0x1acdc880021885cb57af24d6db019e3a2e1ccb6d8351b1d170e6740ed283404d5a50d012d28d1949100040411db2aad340000132173c60004c84910004384d1188025a124a8e3633b37a1b2ed66dd669d8263329d7a779d01b02b089358db64c772885968c26f93e0002b0402c02ed35fb7bdce83aca0d39ec0008c8322815650),
  (0x5f195ba83820ce931d1a480e6ca37,0x1f19aef1ed1ce00845991d3dac8a23a01c766e1235b012de5dcc764d6c04a7aa8ffdae96f4000086822aad6b35517fcec04a195c699be0476c0423e895578bd2f31d6db01172571ee12b96db0c52b2571ee12b9d008aaaa1a25015551a0000025889952e9ad9b06d847f112d9ba4b00009485929279cce80300ae8),
  (0x23322e342331343e407daf6f9a6743438,0x68011e568d301c6972a89340165cb2232cc1310370bb19d00239ed1ac070b5b3824d6301664a6932db006ba5bcffb0a74b8534143c5c6e83400008540800040b01185261dbd9b21a39e600048411140001108100007da023df60170a723401d2300025c2aee09b05bae82268139480023a08e9180012a17802d7ba101e4c5b1a2ba8968f8721b960f6ba5473cda618aec507db8e79b0c0e5bbf0b771),
  (0x743629234d362331234555a67b80343c8,0x64c18004e85ae98c0009e3ae41744e8023a549413b3b055029ce9d005beb69a000022c204a807b112890814500f62274006f7ba6800d5f18f04a95f18f04e8c8180043c1161d435a958000434128a698751acc6860012616c6980042c131a180048c1316ac3a682ac68600121040000908207e59492d80ca060012e15010002928eec1e7f99d6c07664a75b2d9819ab8083f0a9),
  (0x3833473445303b3826293e395c96b3898,0x36d150366c5dd670030215d1bb4edb6630d6042ba2da9d6c0166649132d99823a3cbd75777ce9b015c7ce9269b18a76e2f7fb2d8d946b717bfd9d300c66fa34054b82e49adb3033b2e56c596d9851acb95b1676c5190300086408752ab343400011905cf60004641190300085c08a55668d1cf180013616563418004c4111400072780218332049a0193060013e13a6300026428d3a86e632),
  (0x88b6ebe42c1cb648c17b79373dbc7,0x36d80e2fe4307737e75b058e2b649ae7000049106cab66d57ab2c6c634bf8f1bb1a7416b97d1a36038e3de49a6c0393ab315b2d81d2275662b675b354e1a34195b1c32093403c78c09d966c06983a6c169d320600106404343286b37158d300082e0218e1946b3000024a0f2b1a6001054043d8174d19992807e5e692),
  (0x1f4b6d462f3a7ab6902e2e403964693d8,0x1a000495340000122154383b14d4b100000a4b9e1800149140ec53740000124406a30612d80612a98333adf8a70a19a1546b600004b41714000091408d8fca249a00004ac173c300028424b4ac698004018043c36721196e900004a413553a8180014c48f4bfc0ec54facd972b0d73eb2ece200fceb60119c270d3e296c076bb92de4ce7439e18001445501e13869d54b6303a81800149758f8c0af8573a0006b8453505f2),
  (0x5853819d755a97525a35262e244e50818,0x6c6831bcd4fdbc6742e638ec0388df522465cdad191d73d800115405505640c0020b4020dd86b9ec0008a60200008a60250ac81800415804363473c60004cc1315228000ec300439aa806574c60004c418fb255263260000a48000000a10ba6300027c347b25d01aba630002743e30c6b0dbd0001d2300205ca2809cd8309576c00ce8000fbb75a01de47d9a4f8a90fd0ce8e7b00023f0200e3129a39ec0008f408090e5f5b6c00009508c6980040980431576a549),
  (0x45244954812b513a2b3d2636341b2a308,0x31b3331cc2a0d1daf3a6c915f71a229b0000093836a94d000004f84a865648aa9a91820000142131a03000ae3a82bb8a44e80486cdf92d800012e11a08a645b4cedb01e6299156b3a00e1b3724b6303357217bfb53a3627169a68db0e9052bc25b61764a2b5433a091ea343064e2b34d0d8488f4112),
  (0x4144343d3e407f599e658a2929523c348,0x1b7ac066143791bb9c6c1c066143d4caf9d6c65859d92c8d6db01dd6b91fd2699989add9216be5b0c4db9579c48623ae7980012705c51903000865008b0ca34528748c0009282cdbfd69a000004d858d060013610e918001230744774096aa1304001321d45349521bc6674c00005641ce980000aa227eed8015569d76bf82cd4ebb5df9fda740748c000910ec44e924d66c09d8f022432d00aff7dd4129),
  (0xe1de331c4d59e13abe031e092a407,0x3409020012b04e4400048417e9c5346509020012904e440004b874602d508755d4364b6a3913a639254664d9d998000402401338c9519736692c6e4a8cb933a6d98223a7c4b36d8000400c010e1d8e609b3a023628d63606bb9c69adb336cfd11d0e2583412aebda99d98634c0021e40240e614c08edb9d3280a2a8d66d89100012214dd47f4d6db1b36688d7a92),
  (0x7502a5db191c69fd93169c2edd2a7,0x1acd8189d5c2f296d8d6eac6e66eb5ce86a0000f9d00461908926999302001344334ea4c9acb31cc08004e453275264d675b0c69800409c0117e9db99934d80ca4d211d4b333a4600048418ba639ba94873a39e300026424a000023a808e18fc12699b074c60004f14eaf85b5d966cd1d3180013475fbfc3c9d3b6c748c000910aee5d2f3167b9d6cc748c000962bafd3d2a326b36039c59187d2db011f4704d2fe758c5345018),
  (0x53574a6e4d8a92afd0a58e565f5e3d348,0x1b31a4c40004d1d723da27600004885b0399544c94ceb600004b16072d63e9a6c456f3232502096009bec23c96c000094b0d335b1c5275cf30002550350ac81800411c010d1aa68d329cf180013906451428000ee380102354d342a260400263029a0000990ba6300026e0bbb538809525cf0c000a489810009840a68000278ba6300026a0d1da9c404e813020013f05340001345d3180013307ddbea1ccb36d800040f40100004488059c6febd972a9d02500007d58021b48e49346ce6040027888e9bf19d5969b39810009a235f989b98d39b60e60ac127d79d1b00e9589164),
  (0xc13c5252513d263a301d7558888570528,0xd134000243402c9830009e829a00009a33100013305eacb6e66c128955cfb0ce8941911800460806c5a9a3362620002789f4535d66c6cc40004d1d727bd271b6d97255b8ce33a1b05991a6b1b6cb8e46d8259b0a49256233a011b14d06340c00288aa0000fcd00443a1d61b6500c0029223a6d3164e980001230431a600105900489b9ae57596c0000908218d300082b80250ae6b95d6741280001055004000115201145535b304c40004f14e82a5a),
  (0x5b568e313123af25239641632393b5d18,0x1b0000122c0583cc81148d675b000012240550714b81ad8000090e02000014973c3000292142970375b3026ca2525b18107b5c7d9d0540d795473d8d8f000a340d1cf8c000a34080003fd40114503740066f2f51d5b2c92741cf0c000a22a800020fe008000234c0228aaea060005253e7c96e808adc6464a041ec0122995a8eaad7313b10ac6860012881640c0020ee0082605d0ca344a0000488805c531a0c002610210a000044f40104329a04d000090f00b260c0027e0a68000278cc40004d417f84c4712),
  (0x379dcec1b14a8cc69c85bfd8cc63a160a6889,0x6c0283207a65f7103183f04de0e1d66c6329a07dc2599cd6e90b9e22859b19d11340fb84b339add2173c450e807380d0064028e068c69800429c01a70140007304008000e0a4005e0d31a30008f900f90286d01561ae798001268168574159030008518021f8159b1ae7980012581000024b02000049b01634300093602c818004284010000049e805b34d4000093b00b9e180014906456340c002810210a00038210010000459c0103694400024e402ca0180053c1508000288ba8180014705d182b473dc0009140b28060014d05420000a4ba81800145062937ee831a0600146165000078240088b56aa06500c00284225e5faee819403000a623dcb9f49d98d0c0024680b9e0c000ace8345a1c709),
  (0x6435904e522a382f2b33681b235c623d8,0x1a00001170464005022e0d9851a129ca33e0334d000004f1000004e8464001409d0b7e6ea12c8000a05674c27dace67000009c822a96f7812e9d00f0f0b8934031b59aeb90cb3a659aeb90ce801c3c0e24d360a75304a65b3099000e6b8011ad2b2cd9453a160143401b553468091000e688011ad331a1268091000e678016b71c259365b340caed66498e9),
  (0xc32e7eebd6ae559f4eae2b6509207,0xc1b05287c6ba60e7bd7e60d8e800c9e476f85dd0310d0394b598b34ba500511a0000004a844f91226655fb6ae2680351c644176de89a10be4544764589765a9e5e497dd8e0046c58992b4da8cf3cfd8e808afba6eb7242dfe0d8841793d5a3caae1458e8eb00fd6a3dc147171b388d6001bc11dd9ea2752d226b600344006263ec8ffd8f6c5b024a4c094ade5b407dbac74170341e0d1228d70),
  (0x68f24a3548a42bd0d91d962bdbc17,0x1ad98030ba06258cd98c9cf46cbb3a1299000a04886c928d0619c929a061a43c7d669ba61bba1cb12001cd80d9051a3d46539053437c16c6b8fc004d119521e2eb1b1b3358b1c49d60745669adb00c00011a1198215a12db1c73c2c8aceb600834f4e8d36004155524c9ac1819666693ea52),
  (0x2b969221208920aea81ac6c44a727a8c56319,0x6980cb8e8547a32c3bc644d3034b327db0e54634ced8b60722001d47002638b1e277fcc1fd65cfba3a26068983432002811c81c852c3424589000e9f80108535c6800001270624003a7a0040000978264002812f06e682a4b4a19de2be0b635c3f001497c16c6b87e00298be0b635c3f0014613e0b635c640fca05184729356e807147b5f05b1ae1f800a627c16c6b8c81f940a62375dc1c2742a32000502889c51dd7c16c6b87e002927c16c6b8c81f940a48dd7706c9d002a5146f5b003f4ed9bc9),
  (0x7ec7c3c8b9a3d95f85bb591214b87,0xdb6036493a404053a2c50d9b3cd0d000008c8232002811905a9da992c8d019641d07d7fa4d0150dedbfe7c32b952464000a0525475b7fcf86573adb07925dd4913008b6d8c1b1991b32c3a8b7c63a037f56045934064000a0531d4e52971b9a5a6b1e60e9bd9e6c01fec1623223adb0031bd0742569e5b60223f5d38c755223a0d542f090d06d4df15cf748),
  (0x92b9bc5e2dde53b542c3ff6c5a367,0x1b6c196c85656aa7e11d6c10ec659235b000c98891b26b6d804598ab1ccb4b6db122001d8300244caf0343aef3a00002320819e34000045c103a6534064000a0508494c26ad42230000ace815369b42a13a64000502b3a35a436b3b6c00000052501e39e89b3aa8009645f96c44a9329e000052400000014c685f96c44e800d9f8d9acb60092779ef3a75b00166542d32),
  (0x70a58499142b38a6ca02c7d55fb67,0x1a19a324a8f78b32ed6a1bb69d6d86b6a3f24d6db6cdb1ec74a67996db6c6d2f7fbd34b54e8320014094829151694680190005026c2651aece9a002a6cd60a5254932000502934cd60a527400d423778b2d806cdafd177eb69d361b7c2b24d366a224e8e0cecb600000511d25d58ee9bd3b18018af2d8a0ee75b12add181b52),
  (0x5159223f452a96f056254d6a4c312f708,0x34c364c802ce8453d30c5986cdb6c43b7ec850f3a31d06051b035e8001e04021bb06b60af4000ffc046c34085010598d0000115c040003fb01000025e0b288a34a55340000455010000fe4040000968200002642000027c2640014099092134eb6410004ac1543354e1b89684fb080cc8200093823427d83d674000044d0100001250754d4c34d1b0000134427e57c12d800760f39ace809436d4bf4d0000009e232000a04f1688d8292),
  (0x3520315655758fc399313b3d7629366f8,0x335c8828404073a2e43741a38a0f190dd0d0000115054a4a2f35b323400000930827861145949ad83599000ef08011b4d72e1cac72d800000288cc800777c00b75c15ed0dae023ca93e0000554136e549b63e2000aa82cc69229944d6c608c693880025329c4001299840012903ddb50b09a5a60651815c48d30319b4863ccc9a606cf819de3752db60c80501c1e008c33815d7a48be7411d149121a00a5a8c924a46b0391000ee68011ad14e02e34e4),
  (0x54726c26504b68583a813c361f31393a8,0x69b600004b102c46730b269b6c4c80070120020ed566ce89a5b6c4c800700e00252aab36744d3a628668cc6c23800048410cd0b52a6aa00004b843348aa7ac800140a10800005085d8b7fc9d00c800140a63ab86c9c12d81a1ac28e632676d864000a052400038d4010a15e1d0b3adb600650d8f425b6c007895b66ce99a4328d061ae190d1268334f61aa09acb41996ed2af4769),
  (0x4f4e5c8d55da253c3b35642958543f3b8,0x1a38a320014093828b4a34032000a04d85949694d0099000e09c0055367bc7a99000e094004000029264000a052699ef1ee804c80072f8039d2af84b6d99002810c8119000a04a84640280e5d00460000272332a49f619d0001f81a69b00aa2b4ea3096d8189d29f33a19d36049a1464196db00001ca6008617e5384994eb60082aca340000727802094ee776c935b0000004f10d05584ecb61a03d15f803cf4ec02c5786a68bf9),
  (0x5e12246037a36d75702d2f24242e3a358,0x1b660c2201f5194b84cf7268e8b81a7c1435c1a000083a0232005020e80ae1a245785f851a63400001270400009340800012e8132001409340a6680000096c08c800140a63a95c2a810004b2068400383d001d379845b408002470342001cee00f9debb13a0012983bfad151e98e9193a0b41b2b39d9e5fc33a000be605096f40215e1b669b3b016de4c437a9),
  (0xb8cd81f6acaeb77addfa55daf5337,0x6da440004a84c548a53168ceb008c827fc12d8052413fe09d09af9e9ad8055827fd92d8c14b04ffb275b31900a03a6c011b197651adb336c77187d35b666dbb0d2b325b6da247e9b78676d81b56db5caeb4e80106094358051d20a48d66122001c2880098f33442bac9acc24400384f0013dccab286296963327959039),
  (0xa8bb840c6e1bab635f01d372b4b17,0x69c519001408b82d0a0e868a50da141d1a000009308c8005024c2d8cf3249aa819a7b0d85cc6529e00005240cd27bb4af29ca74336e138670f4b0db1941f7f5fceb0cf21e248d3090404e5b269800022880cf29a11b9d2db2900008c82b49c881db939d0214d86945098d600002460d2844a6535800009082000026c3a890f6f5b0034576b649),
  (0xa8c262d8eed8474cbea2970d9dc57,0x3400c8002813104228a95340054dddba6a9264000a05268eedd37400ee930d25b5956adbeca925696718dbb7e8bc5354e3b7e8bc3b94e6ccdbf65a8dc2a039d6c07786d346a139465896c0000144744284cbd20caa565881ea74d9514ea3c52cb3116b6aa64029d36c0d5d6958ca5b6d83e498b0ba3f79),
  (0x9391574651483346485574547f1154a68,0x3400004685f0300013c41ee2fe76dc56606516be180008b0800009a209b86ed378af8cddc760223d4d50b201ce9a4c8e8162fd36003311289a0194d69c1c6df990ae2a526b4e0e36fcc8571d03a5516b0521a0c673a32989e4044683378c8f2c22d5a6268054691883f4dabdf5a8a9232000502931ce5d0a2acadff9c75b309365aced5c8b8138b6d80001dde008d40ad62e4920df9fc8e8983508000f9c04a1761436c3508000f94040001118100004720464005023902d8),
  (0x5e703d28a8a6336b5b3c59366f462e648,0xd80000292d8031b6dbc3d1a759b64880071d2002daa616febacb6db005da47616d3a094c37449ada6c6c7c003cd8066c6c7c003c74011f70b7fed65b69b1b1f000f32019b1b1f000f1b004b7f99e1534e84281ecfead0d000047c17c300011f040cfead1a0190005027c3ca6df17893400a9b4e8e134ca9264000a0526993a384d33a00d62ed93fa96d6e300008a82541a65a9b177db9cd81cb8473ff633046659da134c79d1f0c000478494209d357a464),
  (0x455b496eb4397a444e1c1c30513744728,0x346dea1b6534f9b7a5b600001444dd976e5f2afe736c6cdc5c6774abe23a04cc82501c41003afa5aa2b4f9518d9f8007bb00a8c6cfc003cf40119e4728e33dfa118e9b010eaa3da29346da6641280e1d80136cb229aab872f4006e0655f898811db6607226cac398bd0c740c494340224a340451131c2d34000004f859490d2ee25a005447e9bb3676d80d78b6db2c41a76db1b22001c768008cedb6bf5869),
  (0x3d3982563b775c34565c3661363d313b8,0xd66c03ec3c8ed596b601bfd09471a76db000086e0200008cb1ce60a98b57b9d00c800a045a04d0a169434014536839c524680000012304c800502460e839c524d01900028142112b41ce292d546f0811afd9d19000140acfa6bfeab6a6840038aa0053591d130e8e7402a095c915b2a1904a038a2004d872c1aa0ce800a1d67222a5b6c048bb0b164f9d00d2c68ce6468d94ad2c68ce64),
  (0x735f687dca5764373d40715f598437558,0x1af8060002b200010360105540bd276c41f40010320110e5fb404ecc14320940720c009fa5d2904eb6a800040a80400011081129e8121eb600001497c06000292000102601000047c100000531510243dd6c0002044022a45db8d25b1c1f400101e0110a0ef443b3ad9b0003082a4b6db01d5daac6a33a2220008a8279051a00001e470020000459010ca2414d0138000f2280106f0dc872538000f218011af2adbb8d9cdb00008010080002342f4ceff429e0a9d82cc15476eef3a01900a038d20040a12b4),
  (0x222448333a605dab70a0e4ca804c8dab8,0x1a006692a6801c20dd64000502b3aaa70244ec1a109eb5399db600a5b2a18aa753a014640280e4e80149aa0345c0599014378056e8b0681ab40a0001e2a0080007cb802000079b400e7dee848340003c4c01b853d0595721898a4348c0007888031100046a04214379cd8f9677022348c000787803110004660400009782320014097827fc9ec666b9ff513400001e65002000047701190002814c5a856a1133156e89ae2a4000798c009a683c4bff8c604dead9184ea3bc89f10948f5b1d00320140722c008ca2bceb5ec322446b9168a800040e804000114816a7a44c97f6fef763803b1),
  (0x17122ec78b4e7c544d242e4831583d388,0xd01ae1a05c683572e8a679a000001344c6830009d0b1a0c002760b1a64031409d0a65baa7200001361000013904c80028136199e5ae804a32000a04c85ad29a031a0c0027898d32018a04f17059f5a132001da0b38da9bb61332001d60b3b0a4d0dd9d0e505294d0150cdee9ea92000013615533d82740154e29ff25b6000002921a62131b7cb3adb00e935668632cd802fcb0f7229),
  (0x3c2973b5ed6c973e483b2e205658411c8,0x6d80fb15eb32c94e9450cce4a34000048c163430009182363ecb1268c68600121040000e14055a53200050288b5e1b3792ca5c218dc001c180b1a06001496340c0028c2c699006281496250fd5032d3a30ab1b800381011a709bf4eda58d0c0024c20000029200000a62757199bb8be7400d6b83e307ef2d80cedfc89ce763d11d0019f09bf4eca546e137e9d94e86ae13468000074c0b19c18f8ecc9a00001d102cde286b13fa59c1a462c65b1c011d05eea0),
  (0x4956e34793174c56918f2c3056347,0x68004029a6b6ca8000026431bfa984b6c5004002921cfc65dd65674d81cc1dd38cb60365a551597aa74064001409b0b2c7f5355008e88ddaa20000524043dc9bd89d00b12a442564a971833a04a0617eff4d0000013c58d060013c405ceeb04a32634c600159d001e1260bb3b18324990c0d4b39d0015355824d6c013e21d232),
  (0x1f557c33234c518425285ba7596844448,0x45cc7209d0000070900b55b5b8b5d63700070700b6340c00292d929beda4e80333639ba92daa919113a0ca32000a04d86c229a031b8003bf01546908ac6e000ef4040000292320005029344845d602221cd6c0ea30424e8529900a03a26004182014d00000136163418004d84c80501d110020109a952519180002b3a002e79b8999f4369820009e2569a2de0729a9c3664f45a7e8973b9c1b34f459a06607b9),
  (0x61d315cd3148c8da7a3b94c506e258886c369,0x6c658000266098ac6830009ac0ac2c200021f80aa14b0535cd8cb00004c410000131058d0600134810000134818400043d01000009cc0800009920264001409cc0aed8c8c0001598cf00004f849464c18004ce059451f397634c00013a19d3000015c465018004ca0674c0000548446299c6e80f735c027633b2c482ed98ca7c000278cc80004f101e99a6ec698000268865018004f41118a65fb1a600009c865018004ec1116e19f2740c28c8002813181b30a6ebca05985520000288d1000029421a37a7c3b440000a308cf687ee274068a85ad5466cd727ca27656d72bf368d9),
  (0x51352b322e50365330552a3633947f888,0x1a32000281594a53a1289d8033825c774ceb61ac8a534d30191eee9e4b30523ddd3c9d064001409b0b298a3f4d0054d5c793e4a9264000a052695c793e4e805a152bad961c40039c80414a927c3674025e28f24d3021d6f8edccb0ca356f8edcce85028c76000e620171000ede4004b09960906800040180463f00072f0089b0996090d0000801008c7e000e5a019414a84cb048),
  (0x867d713d777c79c42e364330245479d08,0x18d77000ed60131b8003b58045120f0fa4e87c16ee400451000045101920f0f24be0b7720023200008c814483c3c93ac7e000eca011b0d19077000ec6011707640042605bb1a314c83b800761008b83b20021102d9a0e2001d7c020001d7c02a894c976ae2001d74020001d74020000149190002814900000a6344bb5d6c055221ceb600eb04f38dd9d0000026420910d35a2a37a9d1c93e211e9c33b88007510086e15e14133a3880074f00800074f0092b94d2154d1c4003a68040003a680400004f11900050278800009d0c8325a),
  (0x6050aa4e4468ec38b4990f0e23b338f47a889,0x6d2800022702c68c0022702c7e000e0b00473f00020d80b66ce00004d8633c00013617c16ee40044a05f05b1aefc0044a059077000e090045c1d900106405ae95f05b1aefc00446058d180044605c400381c010001c0e00ed20000296099000140acd2000029e0b5299aefc16ee4004420400011081635dc00381401d637000702802196c58564e35dc00380c01637000701802d24680a10676d80364b487614e80d50a681c4003be80400077d00aa2299000281445456a4497d635dc003bd8058dc001dec02c6818005258d03000a70b1a64018a05258d03000a182c5a75a793a06ab0cb094532549000005184000029c290a285359d036552fca8fd658da7000ee6010d156e9ce22de75b600ed893440a5b6014597d422839d031aee001db40263700076d008648871a),
  (0x49735e5d314953538b87535a647c7cf08,0x358254df93523589511ad800008621b1954df935235895135b6631a2e4768dca23222e2db31b520b91da37288c88b8e896ad9b3148358019c066ccd7b0221ac3634a789987f6948a235b0354a789987f6948a26b6c132001d3d800b0f30fc4ca58326dce2db04c80074f2002d4c30fc4ca58326dce3ad8604a8dbe5f3f9b87135b00c2bdd9df96dd7bc122db6d8634c3de980f6732828b1d635dc0038440171000e11004841760d58563f00070780239f800107c059b0d7c16ee40045205f05b1aefc00452059077000e0d0045c1d9001074062f8),
  (0x3a37766c464d4c964ad99dc53334c9d38,0xd618d95f110f89358d45c780e7596c31b4e001c8e00eb68c5307373dd3b0c6d38007228027ac9e1d130f3adb00c33ce41a98296db31b63916bfc3ec0e74c801408682d153aa835cf634c8f140858273d8df000858299027890d250228693747b33d23400004b1108b9ec6fe0012e1422e7b1a647e2812e11d4dd1eccf49a00002488000025423200140950a6a9817bcdf2948845cf637f000930a1173d8d323f140930a72e3a2a3525ce8cd2664fbec8d0cd13327df64d6db1cf637c00214200010a1320140772c00b3683bf0ac99e96db1cf634c8f14083099002810610001dc9002cd99c5a0ba1b1f9),
  (0x6ae6226ff422bdca6e829778e6e77,0xd80688259202ced800a1a06d90a7400004120472c4a53435482afadb3200281150400000a223499a9bae13b6000002920613b63233adb6ccdb367b15192db6c0d0953e9fecedb32002811a103344a9f1bc674088aa68064000a051155c209d66bd4e8c1275b6c0193e802496c1900a03bda00460f0dd3219d39f06f8004041340286800010e10000e4d004d9a4028),
  (0x30343c2430342f2c66af92ea7a6575468,0x3418d71c54493406ce3c6160cb003368f255a01a74ced71ba3418d71c79493406e63c6288cb37652bea6d4efc28dbe2d069cf837c0021d02d0a1b37c5a1a73e0df00086c0800022b02320028115816a754e4323400004320400039dc01115e29a41d0527ea4d000010b810000e7500400004f8464001409f0800009e8296dff38b93ca7608c8000a0571dd424629cefe0111c8000a0565a9bbc97cc628b18edb0000026420632b131efe3a65547669b7792f98c51031),
  (0x550393e66f91d05f51851dd370c17,0x6b00c7c4ee9adbd59b6ce903625b634c80501c218008c318f8b1f6ce61b185b298c5bd3ac0dd06ff44cb1b30da95cfaa029d01987f51a230001008166db7dce9a036a1a1ca4b5180008682ce41437276733a1f7c6aca7422c60002120b3667b51a000025c24b180008382cf7131a680000278866e1b3884a4c20c8000a0565ae0a200333b6c00ca87ea1b2a9),
  (0xe987c4a321b136a1543a908764a540c8562e9,0x4a61173d8dfc0024e0c22e7b1bf80049863000103c061173d8dfc0025e0c22e7b1bf80049a061173d8d323f140978308b9ec6fe0012b819b5324dd3369851a336e0334d030da1b2704b030cf25374919d5146400281250561546a1173d8dfc0024c3180008060308b9ec6fe001230508b9ec6991f8a048c1845cf637f00092c0b2eff3a6a1173d8dfc0024428c00040101845cf637f0009082845cf634c8fc502420c22e7b1bf80049206c364949422e7b1bf80048e0407ac47ea1ea67419cee058b6e6139cedad7b8cc2e823a2519000a048856114683845cf637f0009282e1173d8dfc0025e0b2eff1a68186d0d924259a8d0d924275b66db3c028),
  (0x3728cd4473d9a94e8630a38c03921a23d7479,0x1a06367c003bac015437b34b1f596367c003ba40100000a48c800140a4a8eb34b1f59d18c6cf8007738027cb5e35af4b6d8d9172eec0279fce800002460864001409d0d2bbf2df24d02a99000ee100751bd7baf7cca9299000edf00400002888c800140a234757baf7ccd26c0004a843a7800109a013e328f823a5a1899000edb005f17e9afa52d8000013932014070ea002111974ae2eece75b4600020d8086d7b25105934cc0f07c1ec9a5b300ff1f16148e9e749445d160f637c0020a80942cc2f429b63400004b1845cf637f000958308b9ec6fe0012e18c00041301845cf637f00090c0c22e7b1bf8004a2061173d8d323f14090c0c22e7b1bf8004b605ef52a68000092200004a840000948307b1be001044040000904080001278132001409040800012c8168aa7a),
  (0x415f2f6582414a2f3a2f38713a3947518,0x1a0000009e217d1fadb7b1800080d0086498ce993b6239c5690675eac0c28000e19a0015281129a67340001344c99000e19600123baedd6d9b6c6d3171d7527598000127816296674d3602f7a5425b6c0467605252ceb6d86409274d6deac4851ba92c0000288b000024503a18fcd874ced9805b6947b7d3adb181849a3832cdb1b708b4117deb73a0c6e000eed00442b5b4),
  (0x3687397666a3585b403748528e443f408,0x340ccf8cfab1b2f8300012640464000502b2d2ddabb119d3b02e330bb7b079d0000092a03ca32000a04f850fefd341599000e11801d4377b25512a4cc8007084008000051119000281445477b2551349b000123c041ec1093265a099000e0e8013d8098cecb669ba5bf81bd23a76132e9537759ce8000071660020c51e6aa194000009882406cd549424a000149000002842000004f84a0d9ae80000027420bedad6db37a31bcc68789cdb636d6e759c999),
  (0xad4d6f37288a686f3137383e50c65c358,0x3612a0001390645000025d80d428c8002813a8124a29a0c800140a30994928a8c000425804c8000a0565a5a157ba1aa08d521112734afb36d6693600025880ca6c0004b101610abb4e7d9d0e8b1a64271409a40aa555a5ac00001490000026702033b32fc93a015341e4012cc19b9de089fb3a660652c50bd65b318611a66f41d4e890200128c0599b108a6b5000025080800004ec10000131404c8002813b0491276725a90200127c0599e0a46d4b39a7e88393ae69),
  (0x2f1acec512fa8d108e53b5f22d069a898a529,0x6b66a3ef470edf20988d9489a36d871d2d77934684fa1f5de8b36db6db977b40aee29f59e2cb03f1d0b8411b2935c15855626b030cb5debf49924027c5a2db6c28641280e3f4004ec642d805e1663db9605e3b8c0ac7e000e2f80173f000209e00867c1a00010c20163b00071740080004134010d86800042f80458158fc001c5b002e7e000412c010d8d84a80004ce0794e14000090900d428000e2c8010c16d05dc14c99b09500009940800009d08000099408000120e010000139810001c57002000026080800009d602640014098202000027a80a684e80004c6066800026c3aacc800715400ea320002815c548ca5a4d800090300c27400026103340001321d74f00020860088a007b09d00009f82c9e000e28801d19000140aca28016e884e80004f419a00009a29810009e40cc800713c0091400376c00004e59b1b5cca209),
  (0x238c589e2a29302c2121313e80342e838,0x13ad8a4a4e8845cf323c140908308b9fe0004841b1ea6805464000a0511656b8f56340c00292634c803140a4b1a06001421649fb9ba0d4027f3d6867227d32701ab5e5206674018cd3f76b3a34fddba01ebf28d0a52e3f251269501293ac7e4a2529e0000524129e000053125a48411b33a0a960cbf08643b749457b14d2000028c2ca8cb00004e41b84e223a52),
  (0xaa3c462e3c6f277b72361e222b2f2c228,0x729c22e7fe000524253845cffc000a6225a45c9edb3a6c1a59e47fda65b6d98d1f7d4be12d4e815a30127659b01adcf036fbd3a408002018099000a049205216e34195c51ae6800000990800009a826400140990aec6980043a05a320002815955af3d61d200b405393dc674e3b742956414d356c0f6415445b34b52a3700656c0b0274056d6ba),
  (0x3956774d91b3bf432e52c4d85d57203d8,0x36c00db694d87538dc001cc9002192cfebe4f3f0002148080004290103259fd6c9d20400109c04a15a01468e7c780021280a8b08b9fe0004860496805359473e3c00108c0400004cc1845cff000241023452ad73d8df00084202c6980042101d0001cbf002575325a01449e5e8011923f4505b38648fd13f4ce000106c040d23f44fb33a0e7b1be001064058d300083202000396e004daad90d9c925cfc00082e02000105c058dc001cb50026d8d03000a4b160a2005b3a0c00020a80866986c24832c0002098086e9186c24833a0b45c69aa81289d864f212),
  (0x319d1f4444fa7528d7293c56b3e48ba9605f9,0xa1000e75801449a62ffabd023a01900a03985001350c9a1fe57be519a80002b309ca2e7bf0002b3ae7e000404804000202402104ec9d107e1d88e6015e363d0157718eb6dcfc00080500800040280420a89059ede5822db6e7e000401804000200c02144a24167b79608e8102b1a60010020163b000737c0082f00bb06b9f80010fc05cf637c0021f80b1f80039ba00473f000202d003b0d2040010f405c5d851b63473e3c0010ec061173fc000928308b9fe0004b2061173cc8f05024a0a4f9aa90200087202000048c100002570264002812304d78aa4000052654c0000a48e7c780021b80c22e7f800121061173fc0009540c22e7991e0a048414db3974422e7f80012e1422e7991e0a04b84d15975cf637c0021980b1a60010cc04000734400e9299000140acb2b52d01184f3f00021880800043101d637000733c008658fd5c54ce37000733400b52db84bdaa9),
  (0x1fc933e6b4eb555c8a9be14b03d53275b0869,0x1cadb6018fcbf7467633a0000a2309ca2e7fe00051155cfc00082b008000415805958dc001d09002e5410557ea33a0000a4c2728b9ff80014900000a4ca708b9ff80014973f00020a40200010520100000a10b1b8003a0e004000014a1510557eeb6ce7cf800209c020c84249092d6dcf637c00209402c6980041280433945b6facedcfc000823008000411804c6e000e808010000053145ca9f1c66741cfc0008210080004108058dc001cff00230eacb92ea600040f8058da7000e7e8010d1505f42765184dcffc000a23092800051194e1173ff000288aae7b1be00103a01634c00207402105fb8c94a309b9ec6991fe281498498d3214c5029329c22e7b1a647f8a05258d3200c50292e7e00040d804000206c021404e525675980002064021173ba88cb6c04251d5241153a0e7e00040a80400020540263700073cc0086449573f000204c0200010260131b80039e200451125741cf637c00204402c6980040880400039de004c800140a63a9a2aba8c6f80040780542001ced003a344f92d),
  (0x4648c4d9094c17096d324c919364f5140e81c469a,0xd63700074ac008000e958010001ce38008000e116001320140738e00200038f98006606960b2c0ac76000e948010c8050f20159b0680004090173f000212402e7b1be0010920163f000749c00b9f800100b80139f800103b80133e1a000101c04000211c02c698004238058ec001d25002000100a80100002075002d8d000080a02e7e000422805cf637c00211402c7e000e9180173f000201300239f80010398016cd9461373ff000288c24a000144653845cffc000a22ab9ec6f8004218058d300084300b28000e90801e57859853269461373d8dff000a4c24c6a980052653845cf637fc00292c681800525cfc00084100800042080400002842c6e000e8f8016340c002942c68180051a058d3200c502942c681800522052b94ba39f800107e01000083f0098dc001d1d002c6818005184c6990062814616340c0028f032584569cfc00083d00800041e804c6e000e8d8016340c002842634c803140a10b1a0600146815a137bcf637c0020ec02c6980041d8040003a3200400002988c800140a620000145818250bddd073d8df00083900b1a6001072010001d17002a8c800140a2245a573f00020dc02000106e01637000745400b1a060014931a64018a052493e9f7400001cd78008651a52a5184dcf7e000566122800056653845cf7e00056740000014211a331e76335000056740000014c419c83093b6cd6370007434008a21cffe49),
  (0x26373f263144344519242f3e3c3054c28,0xd6c03797d35b601eba3cc096db1868d2a486319d60ce30ea35b63071ab0e9adb6d9b6dce8cfa25b6d0a548fab33b6c36ccafd0f697a9d1c3286b189e1946b6c038e28f4d6db360f5d20784b6d8d3cca922986701bf44e878a74002da1800489134a640358dc001d2d0032d00ae480288d0029f50029a4514331fc80),
  (0x88e5c44745513c613dd24e4c9bc17,0x6cea329e84072a318e80fd06911cee9340bbb89ba5efcb407fad3790a4b2846ca69b8b6b62831d0030694283e61b22800022302131ad80453c54a9adb28000004f841f726a3a0eaa0cec0e092f09910d9d800012e1d00000a2224bc264336760648ac44aa9d6d807ae8f7e25b6cc668d2a487699),
  (0x232449a88294375b62593357592f39388,0x3401ac1a86805b55f4692b8a78a1f70f0ec93400004f18cb00004d41232c00013d043f61ab4dcca68e800009982000009d8216ed2b1cfa99cc6580002620919600009c82295c2338a9a9d2502c196a2ac9b19600009e205e1387f3b4a620002689ad9ee3283f2f1799880009c8b66173eb07488e82c4736acaa4d6db6cdb340ddf1cf686e5b6db36ccc5da7f1e0d4611d023faaf10c9a01f3846710852d02632801b8e39),
  (0x4672492f343f499f966c51864b3f12478,0x6803ed4fc534224889a1b7c0007d8224e0450a0be74e316001575b35959e2454740181c90cc86801b75ef18a46801ed3b936548e4d00a5b68e25185c4116aac7014002a8be0003f849441465f152d013231dc20003e85f00c0005710f78722ea37c16c1475f0001ec2a858722a2dbec545476602f34980519c646ae3e8001f8b1eee000fc4b0e4545ae2c5728e801ac0233419973a62a540233419973a63a260686400a041a05a1560),
  (0xd8d6c2c548d43a7b9f469b991bc97,0x1a410003fa0590770007f409c0a9ac66159388e1ac6623260000a4c659fe5c9d003842b392d947e4e2c67403017e86803d80bf4680316c160732c9a1280384d4710d2d18e028005515438b4833140f3b1b00000288b1542e99dfc5223b1a81000149195da1032738b11d18e05000a22a8786cbadb2db33280a001490d6ca156d369d6c1709a9038a5b6d9824daee44e6339),
  (0xad867a7852c84e451c27253e37405c5e8,0x1ad9bcd0004c847a0007ba02c7bb8003dd0126fb6812d15840007b6023e06000278b14503feb6610001ec808f8180009a2ab8d0ca769840007ae023e06000272ab65a9c1e9d094c548a000088c098f34000013c400004c4163828004c41000009b82000088409ddaa68b1c05000ace95336dc000013a102669786e8050ea6805c88edad12e4dfc4edb069c255983bb3b600bfc169b4a743500004441386535b6e300008f0b36e4e23aeb6dca00011a166dc659fe709),
  (0x150f94a727dd3e5ac48ba8d72c584b3506819,0xce4abba7d67490504a0a793d50d0000447017c3000111c04000008c60234e36e0646be060002630230a00eaee903a5c9f00c000551d35e57c0007ea0322be180008860200001308162732859fcdd08b455f018000a50be0c70e800528610001f980be0300014704000110405f0300013f04edca3cae0832931524000028c2c7028005185f0001f8808000051417c300011f81000009e83350295d74866b4c7550958e05000a10be0003ef01000004ec149975dc04bec18be030001491f018000a62f831c3a0014c610001f6808f8180009c82aa82b43e5948da8e8f80c0005117c18e1d000a22146fa457a9fa2ca2db6f831c3a0014931d4001f4809b383711cfce1dbd23b8e8d5f0001f380b2be180008d40800004cc149975dc047f818b400000a2308000f9405f018000a108000233027c0c0004c4162aa0ad0f964266a349708000f8c05f018000a62cf8180009f0a6902354a1d6a8b71d6db63a8003e1010805a547c061959145b63e6600026c2c8559b89fce40034d71),
  (0xc73f662d3637323822264f2853202e2c8,0xf6c2549f68002b21ac7014002a895000044604d50255dbe4b3833031bfe1fdd2a706064000502b2dc6ff87f6ae9d17fc3fafd4e60cc2e98c6473a0cc102249744b31a0e7be12d9db66e2e66913a9d6505a45355058927aa040005241fe4a4aeab3a09094ad253100013919c6452ddc8674174bdd3406d88d4992d0b2aeb3bd9),
  (0xb305ab590c15304c8182a34bb51f7,0x4e41d6380a00152125174172000281596ca93fb1f81685ac8d09d8d809147494ce8c8000a0565eea4e6edb60ed61324eea0cdfaa15447419eab21b8d6e4cca4e834552d68cd3ae4fb44e7257e6d9b3a0b52a682a228d6a554900000a708c800140a70d2d4ae857f2fa),
  (0x8b6a332f825e6766423f7b5952122b5d8,0x144400009582d840007dd0099b2cab6aec66520a10001f6c02676ff3a51869d067311b2d4659cae472daba74f80c000531d64800048c10d914ba432f8060002b3a066bb600418a65363b140029237b19c2b47b7ce849af68002542ce749dd5c3a5a0cd9ad7f28fe2fce67aedc0a0b32f11d9400012c64f8700012c41b22955965a9a00012441faed8008a699a0001290d8ce15e521e740d8dd14a850fd9a00002760f2800002730236),
  (0x278fcc82c170c47a873e17548f2b6c61f4669,0x1a0000278b63696d364276db6d34929bafeceb1734abf003c84d7699ba974eb6326d90fa6b6091125d25b1b4f599eb89de2050c8514e920680007ef00b1d4001fbc02266617b23f20d064005023980e60aa2176f1a117310d48500fd4104b9d3791a5c468000123817c1800091c080d85500dadc6fa1e3626be03000144553164800048a058e05000a183e289e889cfa32955bb66074529be1b00014994f000029329e000050419a0001218194d8ec5000a08329e0000534112772ef03476bf486fcd9f1d5653c0000a70cd00009040ca6c762800538653c0000a58221f557944c6a03650813e2a4800005286480004bc163814002942000014904363e5686b32310cfa3b10877506b1b0f9edaea1072450842),
  (0x5819134760b15a4e221e794b5c3931598,0x6db02dbc578edd52f29738e8035c3405c6863828004dc17140cd0549695930a0013504cd66aa48000053163814002920000146164c28004cc15359ae82a4ac9850009882d0cbf5402000a486f95550f4ce80109df46935564e831c0a001445564c28004c8560856b280a001491b6e47244eb60c7050009a22d3e571496d8c30c3c98c467595b1b4a2529b1960000990b6368d89e9a),
  (0x884e418832255634b2393a4f47252e3f8,0x1345b31c280049858e0280056462b6a11938e14002442166da8404e864850009625a7534d8000049135cb6255f801e380966306eb010d0520b119d022856946b69080012e10d97435049a0a831d610765b6000024c200001496b16e4abf003fa04b1258a725b4eb603e6daee334b6686333840d079db698e9598fdebaa0023b6093b2849d6f23c475b054dfd1a00f4389f3269b609ac17b2d152),
  (0x3d3c6d6e8c3d422e64393c46488edd348,0x6b6040d13d21374b6c0a0689e909ba741ac5b92a1f8024608625b54849a0d62dc950fc0121041ad2fe0d96b62bad26c5b92a8fc013211294343883f4ed8099b352bd17e76c0425314c287ab994c521cd28e741ae5b12a1f8025888b5bb8935b0192d3a65065b602edd88899053a18e140024a0a8a2c68a56485000918232e680000136163828004d85921400242096f558e0a0013218446000159d000012e15756b96c4abf003d10138d4d5dcdb3455b51689),
  (0x5d554b3142846727316799755e3e5f418,0xdb4a6c0000aa261d6db5d84ed9ec84000950893b7072744840009308e74cf64ed81bc4efbc66410004b124e92489d000001245ae5b12a1f8024d02301771a94b5cb62543f0049604a01771ba12146d0a3428a10a03429adb51966040027e0a59fa8d64b5b000005110000028433020013d05a553363b3b00001208100007ee022ff8c121a9d6c56604002720adc1479acb6d8136fe8852269d365530200135056d08ca165b604b65de39c26f9),
  (0x4c991547a168912ea781ae0ea324aa40c2639,0x6d8000093c0b66b16e4abf003d6805334a508276cdb1c0a0014b04d134a4e72770a18000518758e028005654080024980aa4f4f25ddb6356b96c4abf003d3804e159541275b06a5282136579bb03321816b96c4a87e0091602c70280050412892975b2a63850009040f2b2b5cb6255f801e7c02718356cc70280052400004bc163814002942c7028005085ac5b92afc00f3a01314fd0dd6c000025a0b1c0a001461358b7255f801e6c02624493adb58e140025608000050846ad0ca4ed802196e16b3ac36b96c4a87e0097c0b1c0a00144491431bad86d72d8950fc012e81638140029250a18ddd05b1ae4a87e009183ca04d56aadb59080012105943a4c7cd),
  (0x190d0483b2010876241a0fcacb77f2e2a0b29,0x35807669df8b2db0aec2aa3069d00cfb1e8d006784deb1ab49a0138d6e895a09e5a00f660b1100fc88bc7aaa359954a31d00093340d00f7114e3b20d008816b114e3b21a361630518fc0c0ad1ce468000025902c70a0012c810000250808f50244ec6604c4d844c00028e0b8a638140028502000049f012850000f6a012fef8e8337b48a8b653600005585946380a0015304c50157b84d171ba9c5c765360000551561118000571d4c70a001298100000a04088ad72d8957e007b1009c17edb579497b146647618e05000a782c7014002bc23165d17d8251ba2369b1),
  (0x799093534b5c3883834c8e939625344f8,0x6c64c00014212504c10004cc137d8aa3260000a62000014c4693040013104f56676323000056741ac5bd2afc00fd20112e49fa4c29170000a48025c7fdc9d3526080026c2f156f544437a0000132192b93f1934906c655b85cb3adb6db35cb6255f801f7c02dc61c7424b6db6cd62dc957e007dd00b6382893c6cec65800026424a00a8a6c64b69918a50278ada64029409e20302af519180002b3a0d62de957e007d70085536b026148ada64729409cc271e00013900509d37bd9d0d8d47fa6950613f001c960000149011714824899),
  (0x3247a12b3039db6b65682b343b2d302d8,0x1b6017a70c664e82a0000142104c7cddb6d6381400298b58b7255f801e12009a67655c4ecd0ce18989db00edac3a59d55b09694724a56b96c4a81f80292d8d72d89503f005185ae5b12a07e00a6235d061dd3636b96c4a81f80288907083b5b300000a48000053115620a89d6c6b96c4a81f8028889a1fdfacd80aab0593adb0a8d43e5b5b6cd86ad555b2274d802ae4a25b606030a4633a051405fef4),
  (0x88ad1f4996243448cadb9a35247f7b3a8,0x68000013a16a000004fe040003ef0106f546460000ace8358b7a55f801e56008000026c2b2c575660fe04e80000004f2040c16ea323000056741ac5bd2afc00f2500424e260498ef2085d9d000001f1808cd0c7028005341d1406d563230000571d46531400002960b5cb6255f801e3a009a719632638ca0015458e0280055106380a00151058e05000a482cce809ee1a98e05000a382d62dc957e0078c8026b99cdba1aadb49ccc3dd8d64b7c9d8c8c00015455352500000a0821992db831c05000aa2638140029c253b2c827663d628ce70e49),
  (0x1f1c0683f140e46c413b8ec7f0f40928b08e9,0x36d810aed599d129db358b7a55f801ea086ed599b469d6c078df73232db6c2ddb75c937d3ad800499a1adb6c5cee3f848d6db6c9dc7f0935b6558a308902f65b67c18b7347e00292c51ae3e0b06a75b661be662f9296d8105aea40d4e39d6b16e4abf003cdc0135cb6255f801e6e009b80ab6255e006a1c009c8298fe16ec81a0d62de957e0079a8021b61592357f20d003f88c164010fcc4340520a7aed06b105c5ea234728020a0001f880b43a6ebb004f2f97e44),
  (0x24a75af9ec52e12f339e2889628160d480419,0x3400c800a045c1714e1a0358b8a55f801ed600ae2a001ed600d29a47a8d01ac5c52afc00f69005715000f69004000093099000a0498647a9a19000a04885f062dcd1f800a22ab58b7254647f407c40ada6429407c40b5cb6254647f407c409900501f10200002220a04539d4b17c18b734c81f940a499000281496b16e4abf003de056d5000f7816b96c4abf003de040003de0432002811e1319903e93a30d72d8957e007b4080007b4086400502342630c944259000a04a435cb6254647f407ac0983c49e03675b58b7254647f407a40ada6429407a40b5cb6254647f407a409900501e9020000112178a31f46b6d62dc95191fd01e702b6990a501e702d72d895191fd01e70264014079c08000047110554b832680358b8a55f801e502b8a8007940d964ada0fee5801f10cd5f9066604c7400c506d435b00fce6da35b6db06939b69adb6d825910d0c25b6daa88325443e19),
  (0xb5188de392212182b01b0fc8668229113eac9,0x1b6df06b96c4abfc01190000465ac5b92afc00f5c056d5000f5c05ae5b12afc00f5c040003d7010c6ec1ceb521ceb2dac7b92afe008309b23fa1acd62dc957e007a6020d45725123586193483f04c9adb6319ed42e914a5b63336dc09736898f3a0001e209ac5b92afc00f2c04d62dc95191fd01e580ceca0d35cb6255f801e4809ae5b12a323fa03c90178795090d06359578d0b2340cd9a1d08226d26aa0ceeef254804f2a400005240cd9eb4e03f4fdc11d033b71167925fd116cda333a4aa50b598eb5cb6255f801fb026b96c4a8c8fe80fd817a140d6b16e4abf003f204d62dc95191fd01f902e2442920),
  (0x2a912fc763eac94c3d2290c7a6976abde5a99,0xd99eb112087860e89d898ec0a087860e959118d24c00089833930002260c64c0008982910002260ba4c0008982d62e4957e007e6026b1724a8c8fe80fcc05ce89bc033a6e100010381840007dc0a5b1e092681ac5b92afc00fa50040d4df8496ecb58ba255f801f4600ae8a001f4600e9a5ea9346e52711d62e8957e007d602ba28007d6030c05c3f3a81fcc7400546d6d9ecea5b6601ec59765ccbb9d06c26cfad9ecbae5b0acba27294aa11d16d63dc957f0041c1a519b3a86862e0db8008282f835cb6255fe008b0be0d72d895191ff408b09e5949a342dac7b92afe00818200008908c800a04485e1dc4126831706dc0040417c1ae5b12aff004713e0d72d895191ff408e2eece27665b6df06b96c4a8c8ffa04513200281145ac5b92a323fa03d9015b4c85280f6405ae5b12a323fa03d9013200a03d9013502c99299a29),
  (0x3138452311a0be06beac3a93ae15b968a2659,0xc7b9be001f42c58c6f80569e74d72d8957e007b0b58b7255f801e54026b16e4a8c8fe80f2a01708a1a0c67615e8d031ae0221926819bc3489d99673913935799d4415ac5b92afc00f16016b16e4abf003f04016b16e4a8c8fe80f160165aa2e81bf0a0001e780adaa001e24025b4c85280f12019f549e1906c200021d020001e6809c2b58b7255f801e1c02d62dc957e007de802d62dc95191fd01e1c03355d2e731c86800022502d72d8957e00785009ae5b12a323fa03c2805c62537c548111a2100010c818400079202628d2ad1895df2b0c4d10800085c0c20003c7010000131046400140988324b154cd86b59516b16e4abf003ed401019000140ace96e36e2bd3ee88a71d65111eaf0e6a1272d6ba4748f9416ac6782a169763b660687432687e3005eec43d1),
  (0x290f4823c72c88aeaa6d282a6a05ca64e4ac9,0x1b6db0f2e441eadfc69a8e80c6ae95d590e9340636d66715777e59a5981c13fece23b629ae5b12afc00f2816b96c4abf003d7804d72d895191fd01ebc02f0d3e0c5b9bf8008c82d72d8957e0078c0b58b7255f801eb4026b16e4a8c8fe80f5a01728a340032000a04d8594ed73a680358b9a55f801fbe00ae6a001fbe00aa6ce50c925ac5cd2afc00fdd005735000fdd004000029264000a052699ca1924e80358b9a55f801e9402b9a8007a500ea157c5596db58b7254647f407a300ada6429407a300b5cb6254647f407a3009900501e8c02000004e5e2fd1b3f469dd4f8316e6fe00234263dcdf000f70442bcc8c24d464f8316e6ff8009a2000022c304000f50443bb1cde994e5180004485b15b12afc00f30444b264376ca740000238c10003c4110de5afaf64d128316e6fe002289726b92afc00fe11176c23ca0d2),
  (0xbda4adef93aa9e36473b3e82583645438,0x3449f16b96c4abfe0092308b16f6f7001244ce6ee04fdf65240002529c56d649c957fc01296707b59cf362bf3a35cb6255f801f4c026b96c4a8c8fe80fa601717568d7c540004f41d14d62dc957e007d1009ac5b92a323fa03e8805bd094dec9a02daa001e05002064000a0531d4bd094decb58ba255f801e03002ba2800780c00e9aa37bd717e9d62e8957e007cb00ae8a001f2c03529adbafd0e74001285eba992deb0159c4530d030d3b60f7808dc48ce76604482d1b2a079d5494e0e5b12aff0044c12513d094ecca90000149335db1600e68a741936c38a0452db6d8032fe701a01ceb6db0adf44472052),
  (0x41a35969f4a0803e991589c7c60168e22b359,0x122814e928396c4abfe009682c54eac9277410000a4b68b6255f801f58087da634d13a06b16e4abf003c520056d5000f1480103200050298ea50f0eb58ba255f801e27002ba2800789c00e9a6662e64eb1744abf003f7805745000fde01978e0c64ce86a38456a352ffddb31ae5b12afc00fd2010000fd2010c2c67ac4e800a8448daa4897ec513ad8daa22175d9896c6df128000a48798904102ce8017b5a58cb1848abf32803a7494000116816b96c4abf003d1016b16e4abf003ed804d62dc95191fd01f6c032bc2d1a93e2d72d8957fc012c5ae5b12afc00f3c05ae5b12afc00fb20135cb6254647f407d900baf0b4),
  (0x3236a0c5d2615c80d453c172deddd3ac84bf9,0x1a0b7a8007f0ea337d2b521b49a0c5ba1e001f42f831c74002689f0638c83a281346732594af82f96468003d860f945ae5b12affc013983e516b96c4a8c8ffe81393ad394436b36623a0b7a8007909ea3e34ef1e4d3330d2880c9e433222dc98016987266e6bba6863998a464b29614573bf82adaa001e1200adaa001e3f002b6990a501e1200bab8e4a481a0001fe8080007838023200a03c1c0175c143b948357050000fec056d5000f050056d5000f1d8015b4c85280f05006401d86b678221a90b10a00008aa02d72d8957e007f202d62dc957e00781802d62dc957e0078e400b58b7254647f40781802f929b4306d9b8c46800012381000024f02f8d000123810000453016b96c4abf003f7016b16e4abf003c04016b16e4abf003c6e005ac5b92a323fa03c040144a6d0c1b66e313671935cb6255ff0049a06966f935cb6255ff0049a05ae5b12afc00fd405ae5b12afc00ffe0135cb6254647f407ff009c1d7c6f0b4652a2d62dc957e0078cc00adaa001e33002064000502b3a2b4bc182b5a8224e3a25715fbc4ff5e28e8000048e040000298c10003ef0154925a5e0c15ad411971),
  (0x4095c7e7e48c3ad4b53022102313e1d978eb9,0x35aad8ea000f7810000f78101e0ee7ab36d01400564c0920e1d8ca7663079241649c34e9b18ea000f4810000f48102634b2965b18b737c003ce056d5000f38102758506de9d8c1f263be8004f17c540004f18c9f063be8004f1d58ea000f2810000f28106aa0d36307c98b737fc004d17c56d55001346327c18b737fc004d15b414004d162dcdf000f1815b54003c604179f82128c1f363be8004e5f3500013964e8003c2044584e97fcceb5316e6f8007f820c171212684d00004d162e6df000fd0445b259ef994d00004e58b9b7c003ec1652ac967be67431a6a2acac9a08b60b72557e008a26496fc49feda516c96e4aafc0119320eecbe18831ce8c7500079820001e60800078d8023200a03c6c016a506868c5b9be001e20adaa001e20adaa001e320096d3214a03c64016ffd5248),
  (0x2d4beb957c354d7cef5b73ce967236b3eb1c9,0x1b6db0031c77cb857fd9938eadaa001e6809a0ad72d8957e007aa802d72d8957e007a2c00b5cb6254647f407aa802e96540d62dcdf000f2c058ea000f2c05ac5b92afc00f53005ac5b92afc00f448016b16e4a8c8fe80f530059b5b7a0db855b54003c9010000f2405ae5b12afc00f51005ae5b12afc00f438016b96c4a8c8fe80f5100530b37921ac5b9be001e380800023502c7500078e02d62dc957e007a7802d62dc957e007a1400b58b7254647f407a7802b2ae9bc6468358b7255f801e830026b96c4abf003d06004b6255e006f4c008001bd300264001409f0f28bde710a9a4d006b1734abf003d02005735000f4080154d1360257fabcb58b9a55f801e7f002b9a80079fc0080000524c800140a4d21360257fabce80358b9a55f801e8e00ae6a001e8e00c3ecf09ab3c44509140002b2f9460c71f4002b3ad62dc95191fd01e8a00ada6429407a2802d72d895191fd01e8a009900501e8a008000013c5e122c05a6b413cc7400c800281344395aa68278e4f54758b7254647f407a0802b6990a501e8200b5cb6254647f407a08026401407a0802000004e6032b54d94305eda8e800628d1322e18fc9b09280005117ca30639f400288aad62dc957e0079e802b6a80079e802d72d8957e0079e8020001e7a00800002620bc3960b43a2bc450928000525f28c18e7d000a480000526327c18e7d000a4b58b7255f801e7600adaa001e7600b5cb6255f801e7600800079d802000009f0d00e582d0e8af11d7c4a00028424ad62dc957e0079c8026b96c4abf003ce401000004e842631553f298462),
  (0x1785b1f97e4fda86163c725156454b8096b37c42a,0x1acd98e822bfb3e27d602ab16d827bfc0174d8846628bd1d63a8003eb01f16b057301552014cf035ae5b12afc00fd056d5000fa4040003e9016b96c4abf003dc4016b96c4abf003d4e005ae5b12a323fa03dc4017ce8a0d62dcdf000f9c056d5000f9c040003ec15b54003dbc015b54003d4a0056d3214a03dbc0182c475a1a4ac5b9be001f280b5cb6255f801f20b1d4001f280b58b7255f801eda00b58b7255f801ea3002d62dc95191fd01eda00bda182b091b28adb54004b184a2c5b9bfc004b163a8003e3010000f7040003e3010000f6b0040003d42004c80280f6b004de5509764d9ca2c5b9bfc00491931ca8004917ca2c5b9bfc004916b96c4abf003d415b54003e1010000f8405ae5b12afc00f69005ae5b12afc00f4f8016b96c4a8c8fe80f69004efde5a72d2a498ed400253280002530931da8004a58b737c003df015b54003df010000f3056d5000f670056d5000f4e8015b4c85280f6700627433732894e98ea000f74040003c410000f74040003d94010000f4d8013200a03d940139ec32fb2346b96c4abf003f856d5000f6c040003db016b96c4abf003d8c016b96c4abf003d32005ae5b12a323fa03d8c013714d2aff49b09c8000511558b737c003d9015b54003d9010000fa15b54003d84012da6429407b080276cda01195cbe72835cb6255bfc014994df06b96c4ab7f80292c5b9be001eb80b5cb6255f801ec2c750007ae02d62dc957e007af8026b16e4a8c8fe80f5f004e5a82b6030411d18b737c003d5016b96c4abf003c858ea000f5405ac5b92afc00f5d004d62dc95191fd01eba009c8252940b0045e91002b6255e006f84008001be100264000502b3a2f0077035be1cc7451b16e704083e51),
  (0x3ab25b294fe7a45f0e12b676293b7,0x1a047750d00a2b23ba8d0a50000048c19bf5e9a36ac0d37ebd600000a22c6aa96f813b6c6c26c24379c675b000012610030aae4916c64992ceb181c312124d33660dee5cdf92a586c0d3028018f5fceb30e2ee368d61a877147449a634c08004d10cab8a3a258da60400272295714744eb3616dd758c164),
  (0x63bd5be6fc2a58f152bb37be214c7,0x1aa812836ea5aa40000524a0080053106eabeb713a01601dbc4b6c0d8efe78ed469d3606c4bfb4e259b0000139180003f604212042433a18e0a0013613287ba3e9a151930a0013210cadd1f54931c0a0014932614002788a56e8fbad800009a2c0d100ed325b332614002722c137515675b038dfd2c926b0a80dcd7fb0b4b6c00011c400002920d34d07cbf87e75b660e92cadc3172db6c132714279793a11),
  (0x2d4179313c1c30509564bdc57c845c588,0x6b6d31cbf0935aadb1d2fd33f265b94e1163bd400292db196ecea830a9d09b6ad1ca296c60ad767556a34e827ca06803c3b34d906a6140c90e83b43770886800011881638a001188104aa450c40be5ca23452858ac8dad57e9ddb9de7134000009b098e0a001361000002720ca4a2a97610e19c64519180002b3a000026e08a80003cf0107ca29b479c2ec1f4b191000229023474343b88d8e1a8a6bd1cd308001344da574343b7fc9ed7c019d1cc5641c369641a66fd9e0f1d01cb311b79a6488d7ee44),
  (0xb0c59d081e1f4b80a185ac4d60bd7,0xa4e40009182d8b6077ec32d6d982dece5a6b1ea47e61d12d80000511d0519eb14d9db1b0f6c912bc629d6ce6d72d8954fc0122105667e8eb2db6069a5bd67fba7637ac722acc18e3e5cecc12d743049c808eb6c1f59d46d2b6c2f109a6b6b681400531d490d9b025b7a2e805001444668d17392ced86b3cae6bda75b66c0cf0d863565b66c0e97f7c44e9),
  (0x6672776589335a3f4578e58d6a2e65628,0x69b358b7255f801e5808cb08a1a710acd62dc957e00792025b0af468000093c0ada0a0027e0f8a3b0af4d05b40a00284225294be0398946460000ace8a8ba014005312fb9d54776736f6ed9f1054ec17402800a4bd346dfaad3a6cd854574e0cccb6c6c627407c47fb53adaacbcab9828009882176ba703b65b00000a48000050856d02800a1080000528573050013e114aae9c0ed9d6f55b40a00298ae60a0027429b964e73696db7402000a23a3ccc0051962f3b3482682b3ceb66b6828009e2c1cbcd13c74b6cd800009a218559b9142079),
  (0xe7aee4f73952af77657a6a686096a2488,0x31c1400272b73589507e009c800009cb5cb62541f802721b19a08dc6fce88ae28c9140023e0add262547e008f823bc0072a2c9a000027c2000026a0928c9140023a0add262547e008e823f390e20ca53a18c0002360ada02800aceb2250008d82b7458951f8023608d8cd046e34e74d990953718c23b33616a3307d68bef718e800009e31931d94002742db2250008a82cd8efdd5b2e7263b28004d16dbd63b5b76cfdb5398e28004441662e066df6dc39d6d9ae5b12afc00f6404711d92ff6935ce00011a16d8275b94fdfa472e700008b0b6d8532dca7efd239d931d500089083c27609efa4d498ea800471638a0011c4db03bbba3f2b57cb40001145b66b96c4abf003cf010e71fa03568311db62bc505ec60a7d31),
  (0x2a890423217a91ff30f7e96b39e60957158e9,0x6cd4c20004d11496d42f264952bdf67409b3f69ac04244715096c0524471509d638a0011b815b9ac4a8fc011b81b850bce674090d638a0011a815b9ac4a8fc011a81000046a05ae5b12a3f0046a0469bdbde3e91baf2b1c140026a0adcd62541f8026a0a8ac8940023302b7458951f80233022f535a5d9c76089a0000268c65800027431931d94002660c64b73589567e009983196000099831935cb62559f802660b2450008c40add262547e008c4086ef75a5be3e5498a72000026c2c7050009882b73589507e00988200002620b5cb62541f802620b2250008bc0add162547e008bc09368b39cf2d68b463ac7050009f0adcd62541f8027c3cad72d89507e009f0b2250008b40add162547e008b409b7dafa3de714c4d8c98eca0013a18c96e6b12acfc013a18cb00004e86326b96c4ab3f004e85922800456056e9312a3f0045604d35a942d46244a8b6db26140026c2b74d89507e009b0e87cf31772f8b5bee2e3b6c688c2a8eef25f39191d8c98eca0013c6325b9ac4ab3f004f18cb00004f18c9ae5b12acfc013c592280044a056e9312a3f0044a043fc7d86e9b39363263b28004d18c96e6b12acfc0134632c0001346326b96c4ab3f004d1648a00111815ba4c4a8fc0111811ed58c3fb5d022),
  (0xe6710f0d8d16b666c94bc7e714677,0x6db4c400094cc200094890f472719d013428d0250d0a6813020013c66100049411ac0bfd4c08004d19840012305b6e468e4ca32e3ddeb9bce9b04a1539d35b60947b4fa12d6c0254fe2833b057efe198f4e800b4c389358083cd7422274b602131805b3a77ce80565468250c8b2a68000013c58e0a0013c448b7fa),
  (0x54252c3f74393e3c97818f58549ec05a8,0x36e420004a439c13739a675b01539d1ad81699a649a6daa155b8386acb6e5362dcdc7800a4853bb198905a74db167beb7bca5b606b1826487c9ce8515a14623e2746800002460b1c280048c1000024b022b7bfd24d0c702800508400009240928b32d65d96819405000a634080024702565a772ab0969ca02800511366bdee94779ca028005275149635b2f9d55b000012210b635c950fc0122191c9fec8cd4a9329e0000525b000012c42d8d72543f004b1a164ff6466a75b000012440e2b67931172),
  (0x527b38606a2f573d3b4a6b4a79894b338,0xdd4c0000930b09f16c84b6da6000048c100000934088791cc6ced981538c41e74eb6d9b0000092408af6cbf596db362da140048e044eddd4c5d3a1b28c445ba3435b428009108c592c89268db1c5d98be56cb7ad81761397f74ed87b8c43ea8d8b4663adb946b16e4a87e009582c49aa3756c00004a841d9cb4d373800013466200049843ebf30e896dce00004e64c5cdac3800ae22caa5e96675b000012c40debdf926b6016e5390b2),
  (0x40b49c26f312a8ec7364c920b3d8e4d466919,0xd6cca0000484116d0a0024780c96a81a6aad9ae5b12a1f8025c20000264235cb62543f0048d012fcb0825480000a4ca980001496c0000278800012a116d0a0024580ccd36fe09d6c00002688000126106d0c39565b69ca10004e46b94b825ce74eb66b96c4a87e00962358b72543f004850156982649a6d9b25b12a1f8024886cb706dd596d9b35b92a1f80252176ec6621169d8470000950d296d0a002450250a35cb62543f004be05c56546c22c76a001261638500093098b734780090c0b1c2800486046b16e4a87e009740b1ea67a6c23800048840000910955b4280090408000120811ae5b12a1f8025b0260197e4a1163b5000962c70a0012c4c5b9a3c004bc100000a4b1c28004bc11ac5b92a1f8025902a09b980b3a422d72d8956fc01245ae5b12a1f8024898e140025a0800012d040000257022dc1bda6508adcd6255bf004a56e6b12a1f8025262dcd1e002560ada14004ac116d0a00255022776849a29d3e5622e21fd1a00002542b6850012704000093821bc41224),
  (0x240d4804434c99ed2418a1ca8e43c30582a69,0x36682b4b8ccd77a7de6d994e8325dc23a025992b30c4d423b049502e0190b9063b08e00012212538a90a4e0ac18d8456dca00258ada14004b12da1400494162dcd1e0024a08000123812da14004a50142a453611c00024880001244000048c1000024502c70a0012304000025180884d1a8456dca00252b685001292da1400484162dcd1e00242080001218116d0a0025080cccf28dd3610a22a0d4680000950800012f058e140025420d80b4dd4d800012d0417a53312db4d72d8950fc012b05b1c280048846b96c4a87e00932033109d5d819d8dae5b12a1f802520b12509d0e9d9d6d9ae5b12a1f8024e0b635cb62543f004950180ab9a21196d9b5cb62543f0049416358b72543f004930181a19b6d20a75b35cb62543f0048c11ae5b12a1f8024880b4b328),
  (0x1c22a023134970c6391c8c87022188b8442c9,0x6db63291439424ec2260001445512b1c0a00142128a270f5529c23e00014994f000029294f0000298ca6c7628005314a78000143044ad455dd66cc46b7b1d600000a4b1c0a001490971a3927756c94f00002942195b316a88b6d4a78000146116e31d44d25b024aa1d79675b3313111c3825b06982904f4ceccca063ae77ece808ccbb5b68325b06789d824940ea667400d5654d005893f992),
  (0xa22f4b572833557a4b482935595b2d3b8,0x3663814002926c70280052846381400298b14fd0dd6c30d489275b1800005084356865275b0d8e05000a6230a18bd680aacf4e4ec3610d797c99d21130000a1092a9414d5690a180005312b404000a308969f35b9404000a108d73222261430000a48d4f589275b000884f5b00e6e4e7c719d94f0000298ea065014d2d6c4a980001444d3acbc0589d857dbe758ceb6db04c50e5092),
  (0x372a36303054343a586ecbc6ba67355a8,0xc0435fd0fcca53a02bf5170960435fc892ced3adb00e87ff69a05410f5d425b5010002921b60a2e0b33a360314823065b60995439f4114e80b6a8007bd8025b1d834680b052daa001ef2009bb60646c9b0898000518594c70280052410000132406453c29ca0e39974a111800056761430000a10aaca0280051c1d433d0b067a0ff9850c000298eb1c05000acb280a00145047a90df8a0f9c4760000028608633c247ed48b88f8e7d176d498475b2a7ca12b8de57f114372),
  (0x32563729353952454a333a424c5d95538,0x69289142a9ce9a6d800009e203a3eac0496cd0eb24ebbb59b761aa2ef4e9b0ca2e06b493556c02bd668c65b6000014905538bbcc94eb6d9b22c4c54cc34b6db6cd996fdfcb5d69d3603a8ad0ac9adb059f06a71e96d831fc609a9af7f3a0c7050009f0f28aca9a0ab26140027424a65843baa4b1c0a0014964c28004d840000298a9610eee832614002642580cd492),
  (0x5772352a4f932f4c7e4e4e3c4162363d8,0x1ad89840009d0ea25a1356b5b130800136100000a2235c93c89d807d9577538ce80cfd55c258e0280056744aa67b86736c00002722d8d72541f80272c37f22ebed4e8342a8a1a14d650000026b021817fad981000988330400134812acb536c4266040027c2d90a095159d4c08004e86c275e9e676c090a5d08be4a75b6665514f4a4b25b666844c000292838ce54c8ce9b30aae5c9865b6614ac898822a9),
  (0x45373e7f3e3d45464f35ad673d36304d8,0x6cccd40c56c13b35e749400e2adf9b26b6036623f90bca5ad8358b72541f802742d3973f089b4e7606e26db72a4311d6c0e1d74d9c6526b6c0d37931ab741cb6da026fe6711c7811db6622781aac3a107663b4a2c51c1462cd00001361000002720b1c140027208000098a022b856380a001590000130c07450cfddeb60aa2aa702c4ecd81213ed41b3b00a13e12833a3958e0a0013e10a994),
  (0x158e27901a317d5e6e2f20d02431510cf8489,0xd008f51bb25b036d914489ed3a1ac5b92a0fc013a15b414004e85ae5b12a0fc013a1a56b1724a87e0090d00ae414004868074fa9a18e05000a22b73589503f0051155ac5cd2a0fc013615cc14004d845e893c112c7028005256e6b12a07e00a480000525ae5b12a07e00a4b58b9a541f802642b98280099094d12782275ae5b12a0fc013c400c605d5b40500159d6b1734a83f004d15cc14004d12d3b2f49d62dc9507e009cb60354148d0e67431c140026609298a0d3574d032614002620cc10004f1256c12e1865a064c28004f866080026896fe0a7b529c0435c9fdbbf42823a00d9a67126b6541932f499aad2d80000292c70280052429197a4cd569d36333862bdc7a88f2),
  (0x89b86094961a74ea8b2a134681e1d1f86e329,0x1a358b72543f004988056d0a0024c402d72d8950fc012620162050000f42801090146346146b16e4a83f004d1015b414004d1016b96c4a83f004d101441419a0c7028005115b9ac4a81f80288aad62e69507e0099e02b98280099e02bf06fb58e05000a4adcd62540fc014900000a4b5cb62540fc01496b1734a83f004cd015cc14004cd01a3c1bedd05b40a00282088ad62e69507e0099602b98280099603ec55a1aada02800ab0b29ae5b12a0fc0132404d599db680a002b3aba014005285ae650c4db40a0028c2d9ada02800ae21232be21259d2e8050014211b5c7f1c9ba01400531695eeca6ced86a2ee3f5a4cb8fef93a55b025464108d42260001496c21130000a6285b14da13a6c19b5ea3ca4b6c091f46aa99),
  (0x188ec36232715cb0501c8905639205a14cb79,0x1a0f6d5a39452d8c2add9d55a8d3a118943694118946a500004985991bbeb69aaa50000488599623b584a9200004b16c1a495219867400004916c263c7b1acb061e5b76f0cc53a6cad36d1ad8ed9340935833030c830365b3662145c2ec61d3ad62dc957e0078c400adaa001e31002d72d8957e0078c4008c402ad8957801b418008001b41800a2c02a121e81a0d62de957e0078bc00adea001e2f0028ce536c9068358b7a55f801e2d002b7a80078b400d680baefccf190),
  (0xaefebcf70cd3afb585ad484b60787,0xdb6600001490c5ffd0deb3adb1b225f8e504cb6600000fb8117f7bc67d4eb6000003ea04bc38324d0606f336d43b2d828d336d43b3adb0f8cea3695b627109a6b6b681400531d470d9b025b7a2e805001444cb1a2e7259db0b6795cd7b4e818000079408c3618d596c19b2645c36dfad3adb3c72fc24d6ab6ce77e99f932dca708b1dea001496d992ecea830a9),
  (0x9439628d82f1a96d56ac428b4a4a486d8,0x1b6e300008cc5ae5b12abf004642d4e9292453a6c182992203d0d348560000441014a757f4b234000048e056d050013705c52e42705f35c9aab64a6000026a094ad321d5072527115b40a00292dada050014c4d6d0500133045b40a0028c2b4d5494fc7cae0c75b66b68280098822da050014215a6589e1f8c120c5b36000027c20ce316d1dde23751d6d9b0b4c7931b4661818b6746b96c4aa7e009582000026c2338a9af321f87d4740d505b8487cbff2d8d6d050013c400002924c464c6a6cc8623adb18121d5072543116db00736801132fa063a3651d377cfce1e889ad80000990aa0bb43986ff0a862),
  (0x4e7068231d5d802f35242c33242a363d8,0x6831c140026609298a19a032614002620cc10004f10d6d95930a0013e19820009a26dab3da7b7239027400aca9ad566644a001190492843bae3260000a4b332450008b8245d9f5109d3304fc25e25b18c51f62c8d9d004a1354d6c06c82b5adb0d69b91f112654fcca33ad81c176da6b6c0d2fa17e25bd6c1250f291f59),
  (0x3d8f478234ebb6050aa79e5847c39ab08c3f9,0x6600000524b681400524d4a99e25959d366c3964e8c369660d298f48ca1fce8175e5a0d638a0011d815b9ac4a8fc011d81d850bad79686b1c50008e40adcd62547e008e40800023902d72d8951f80239022b5e5a34358b72541f8026a0ada0a0026a0b5cb62541f8026a0a8a000078f008c29d624d06381400288adcd62540fc0144556b1734a83f004cc15cc14004cc12f4ce81b4cb1c0a001495b9ac4a81f8029200001496b96c4a81f80292d62e69507e009882b9828009882a64ce81b4ce806ad72d89507e009f09c5c2eb474ada02800aceb58b9a541f802742b9828009d0ad313c8de979d80d72d89503f00524246483d50ab11d6d8e280045604a85ab81a4d718e5b638a001148100000524b681400524a25c0d26b8c73adb0524156e139911623c055cd6806031),
  (0x6b0e09c3ad1f65d9a226d8f4d8c27,0x68050543106a93580236f3fd1b0bb96c014abcff46c2ee74171283408c4a1a6c2163b5c491a229b0b04b325b26816d02800a62d40e131e1a74b61a2e805001444bd16904c533e7602e80500149698213aafdb4475b0541adfbd6929cb6d85008002921ac68c54242b023adb00aee2a03b5308b6cd9905bda9b76d87d98e833031c98493598a8cbb33c4b2b2),
  (0x34494f2f303139ea90382076742375718,0x366d86346d1f27416d02800a2254d855b02e8050014913d450f75b182e9480d6c6d16dee104ed984a9bb4067412f28a2b9ba29ac35cb62541f802742d72d89507e009e235cb62541f802660b6417100963400004d100001361000004c41387abe7eced80153f19e094e8134d1a6b0c6b96c4a83f004d856af0571e6586c6b96c4a83f004c8689782b8f33a189a67d35861ae5b12a0fc013456af0571d6586635cb62541f8027344bc15c759),
  (0x2167624a56c91b4b322a4826484f1e258,0x1a1c140e0d0820004050142000212809b61a1040008060284000423016c68b68280099c09c28b9aa86511400010f81b1573524000005084000029c2b681400508400010e8100000a48344f404b9546460000ace9b1519bddb00795892c274350458d0adb00000a709a0514adc3155b452742da050014c751b3ab6ba01400511d27a8a4eeac95913a0c129d7a),
  (0x605e638b9aca262231539d30309937358,0x3405ba2c4a9f80201024a42ab40b7458953f0043c1253cedd96e8312a7e0086823b39e493b08b00009a82a2adcd6254fc010b04268534426c0002660eacb35b9ac4abf8021208ccd0a84d80004c4100000a23a000014219adcd6255fc010704d55437015c8ff49d0161726b021a5546d2b3adc26c0002642a99fab6b1b6937438005268b74d8957f00428466b90ef13adb02f941125b606097d29b3a1add06254fc010c60b7358957f0043138acb4d6018f007970658c146c01e5c19),
  (0x693ab5783e1392e84e447d2f1d3330888,0x18e02800551d542cca733d64d113199684e53ac8c674c000056742dcd6254fc010e8154718ccb427161a8636e6b12a7e0086c0b0d98f67b41042270ea133b2f79aa8e8038d84580004cc13156e6b12a7e008540d8a18b361160001310400004c415b9ac4a9f802130200002720b1c1400272085b46380a0015211280cb5c7014002b3a250b6dde800004cc106380a00154606a56fc4ec0308dd8ed9d0282feef4041d42b489d807091a07d9d5b9ac4a9f80203024ac7050009908a154),
  (0x1e8f844331d8f082bc95c4db8dea7ad8b45e9,0x1adb60384c47cbd2db003571965635e74c1553d0d6c07214f1491ad803d7c3968d934d818db1f5e6b4b6d804c5693303d53ac72800413015b9ac4a9f8020980a60a3902af104daa641ac72800411015b9ac4a9f80208808000411016b96c4a9f80208808000106e01dccaedcf3e43400020d402d62dc950fc0129056d0a002520b5cb62543f004a419143266ca066e044680d62e4950fc012705720a0024e0ca00020cc026f0cb8ae6e78862680d62e4950fc012505720a0024a0ca00020c4027a10188d380915453a600002b3a1ac5b92a03f0054856d014005485ae5b12a03f005484940000f430041e691b4680074b5c71c05000acadcd625407e00ace85f88e5c7662da586891db41a3ed5912ab2d51c92c7636187c02fb18da420270d1),
  (0xa6fa8c56d01e226ae1fa29542edb7,0x6b600000990816e4e7db2d9b038a5cd07d9a75b000004d102dc9c5865b6cccce297341cda9d6d80e6f3364934cc6db5dd8e78ecb6d81ccc79959e6740358268d6d83c5e67b926b6d80b341a4596c6cce296f5c5be9d39459d434d1100046846f60768d368880022c23c726624d6daa0000890878c36426596d8000014901ea97f7edde9),
  (0x41532b373a4d70454a1d345e7d6ea14c8,0x6060b556bad5ba4e7400003c230013414705068094cff890d3036d0b0cd591a6c161dc6af0d26956c6d3badfa5ae2bca53c0000a4b63696b305dadfc14474d82d7778bbeb3c45b193632a08853b1e98e801f28341850533cc2436450000221021a6540e32c8d000024e0845000047c105ef31703526b7ab2800009f0878c2fb5efc2e5b00000a2200001421d000013a1025b4b9be9fc11d803ab9ca258a687b31),
  (0xa4e13a3b3538344341474843b13d37378,0x1aa81b35b12a0fc013a19820009d092a3aece31265498c9800029206cd6c4a83f004d866080026c2000014c54cbb38c499d0366e8fb179b48d1728338924588e806d682da294b008fbfb0a723a75b027f51b05935b660cb94a581a696d9b0a565296069a740000040411db54b46800000870ae02b5126815250e776562c32c0d72d89503f005316b96c4a81f802921a94bba2e6d4e8185bd55f2a0f4b00ac1d3b8d07ce830b557ca8352),
  (0x404653c3758a6d342a3f5537423635678,0x1a042000201809b61a04200020080c42ec694a000010f81b15b6a54d000004d85ae5b12a0fc01361000008740800009c82b0f7b5b35cb62541f802643aa871d76b709c0000278b5cb625407e00ac845c529af16766b96c4a83f004d1d0a294d7833b01571122f753a0396efd7a69b61285b828f992db00000298e83850bddacec68a9774f1da9db630156bb4954be758c337668ccb2db033bd5904f4e8d72d89507e009f0f284df834),
  (0x3e5c394286e64543746a4543424d46998,0x1b629586a937337ce85c0a0021a09a62528bf48680fc9894a2fd234c503736c195d9e4d544a52a729000131049eaed8b2da9088a53c0000a4a53c0000a624a7800014614c40004f8493c653e441308f31d019ef2d1055378310f61b6e57a0ede851d04a7800014440f3de4ab602b666294f000029214c7bc956c056ccc74067bc5d1fdd430c4ed86db3ec6c3df1474016ab3a12eea844d0c175c6848b14519316c4c31c79e99bf12a3a2828d72d8953f004150154140000f19c004e0),
  (0x4a891ae60c58a59f293b3746d0ad7,0x1b1c914c49c1244f02740144efd617a1ed6cab3ad8c0b313935b19a0d4eba49d8608517b58ceea6c38e5353800013446c26c30ad4e00004e46d8a58615ba6d936b3d34333044722496c330e9b40b4cb3a0b1ea34361c7a9a0d84d8617a),
  (0x816ac4e8129ce3dd022c748feb767,0x6865287506539cb268d4000026c20e538c0e1a5800002642d1a1625c62af38045e3ca06ef32133a8eb6c0af4c4d54f796db0374dfdfee2c2a23a180c46fa267a4d3600004987500bd3134a7be58c1b408000a226af4b5c01acd88e1590280ad031998e9b0096a365273f88b1801e0747195da318e8030a35c680000048205455cd02da050014a125a505e2a536000056745b40500154551491cd),
  (0x655594ea345e2364b3651f1358387,0xd8304aa6366675b0000257020c105c7a25b063762169ecec65800026424a003629a467800027880467beba8cf00004d1035ae40fa4ec60bf7e8d5fd54e804a0574d0c176192824b314b0c94127632c00013c7500002450200455348cf00004d1006cf73b519e00009c80a4f00009040eb902b13a0211c00025e0c9fbb4d007c8648d12c3312725334199),
  (0x56573744404f4d5371b083bfa42c7b408,0x1ad98661cf1e5dd0a769516d836a3932250c9b464971d6034be035ab21ad861cef0db021791ad8c37786d810bc9acc6c1ea08f51499688b31b1d32823d45265a23a6a0a5c0a002044023ec340000473012e0500101e012415b1a1452da0a0026f0230af0a0001e79800800040740119a15128b9828009b40cc40004cc12fd72a9200000a625b40a002989730500135819880009882a3d72e82a5b40a002889730500134819880009f0bc3e3d6cd8ee4cd64e8d42e60a0026503310001361784e5aa22db461e5c93e89),
  (0x7aa982c577674080a19facfa6c3e7,0xdb666776abfb9d4e81868c4ce9a06390fe6f25a064a812db39bb54fc4ca74c16c4abc00d22600106c51a60000446058e051a126b66d884af7bc4d966c066b6d1b263d4e83140bba86b008d1234848d60000232092800023c25119cd8ba935b13010013c417edca42a5e796cd4c04004d107b89ce737644476366cc7d236a8bf17858c75b00f6384a1c6e4),
  (0xa565ca2abfd07fb5d1f5168c1b607,0xca100005241bc989f93675b30000041b40110443125b318c4d9cf9059d6c0174534db626400049169ef7f75b6c00009040b660000832802172085274c08e0a35d28a280001e9b80080004184010e0a6b1cd00004d8750cbcecef58e68000264200001445a36b8ee193b66cc35953c3f6ceb39a00009a215fa2064b1841caa635f6758cccd65e7d358ccdd885de92d2e05001082016c72543ea59),
  (0x503d659acba358646d9e357d64405b888,0x363303d194e31d3c734c74882da0a2b7aba1a00002278082428e0abadeae8d00001134040850000091c080001214055bd5d34a800012281095455b12af0034aa80040001eae8008c0d774960a0040050c1a100012181a0800052630ec392c99d6c0000463016572ec8132db36c000087100a82b9764099d6db529400021bc0289b93a6f996f580000288800001461000086d008cef170265380d0c3c868b39d6d835cb62547e008b2023a4e8908296d8a00023b0214a86099df29cec0519b688dacd88e9ab000010c60137274d9b294d8000159d28400014441a3e778b81069),
  (0x1e4f8c283c564f581f29434a4c3a394e8,0xd00692a342544400110810b892a680000278ada0a00278a220008f82244f3d6802d00344ec60b96daad5bf4eb2da28008c82c1235ade9ac00008b82609e7f7e4b6c8880022a0b1c274cb967400c328681448d99234012a16033fa34526b0cc33fd6c81f59ce586669bdc8db1c536823648a83d5f31d18e80bb7bd55c5f9359b01f6bab332ecbe22),
  (0x5895782f7c543f4b617a9354635d7a3e8,0xd15252e60a0027c20bf6eaa4800005315b40a00298973050013a10a3dbae955b40a00288ae60a0026c2343ecd6c022dc99d09d3668880023b028c000229026d84f7acd2e60a0026883d9f6889db6cc0663f12a433a528000021820084d534f50b8140040bc016d6ec6358000051134b8140040b4016ec47884e6c00008bc085b1ae4a8fc0117813194b5f19d608880022d0246abf692cccb81400409c016e3d905933ac65c0a00204a00b8a5b7f4d6db316c6b92a3f0044e05660e8384b6cd99070a204599),
  (0x8e4f734447474c614341464e4c67208d8,0x69b91000233c0200000288ad967422c8a0238db09d18ebcec7dbc8c75a8942400117c0474388a84bb211681208156e335d298ec1d96d81503e3f351d0347127370b8164c58d83c318aa8bcf592a3a6a00001051004babba730a4d6008eb0b0db62de5b00532c2c36d8b79d318675895e348af935b601b2870fc949a622db602914387e4a4d311db852415a8156d1400449012e1a050a071a000022c402b6828009882228000121812c),
  (0x99323c281b988fa56d63403c6058326f8,0x69b0000220c0216e6b12a3f004760569c69144b668109906119db01d6957550669da85058650d038651a0c52da0a002650228500003ddb00137aea649a01730500131819880009883ac3ce9971ecb40b9828009840cc40004f840000288bdf9b1e25d3158166000009d08de5ff1238679d6a173050013d07d644ee7fa581a3fcb3faf3bbf383dd09f79edee23a0c000009a25bd16c02621e5980000272a368b601310f3a006f425623268dc880011a2011aa3755336b452),
  (0x7160351e5eb32f323a305c5b788179248,0x1a6c0d72d8951f8022d80981a9e92d8c8c0001591813effd0d2d9c60f787960374e8023829b1930000511546502fc3a5d464c00014900000a48000014212da050014210a3c3a5dd198f0e4d125a362956ee5ace36d9dfe96596d3ad80f05c3c25b318000201b002255774c33a016c4abc00d3ce00106c534000022180ada05001421128defaeb542000441015d00a00298aa5faea7993a840008fc0ae805001444f15df4559f157e1919),
  (0x3a90607570743b3323384d68935737338,0x19b0c1a8a2da28ced52da28008c100e84a00010bd0046b82644e72100045f80586c8948572cef405b9ac4a8fc0110405155b88a27602dcd62547e008fc0944dd71b663230000567750000085a802347b376c35506eb824e4ed80512954a19d1adc3f93b6022623f4ef33a0000119c0406155d94d150cab6255e006a0700082ecad82801001421a080009f0d040002930897c1ba6c17028008528030fdbeb67a0e66c10c64ecc3317446a19),
  (0x9b5f7e59598f55d863d3e2785335e2bc8,0xa49996e8b12a7e008309ccf63c806d690025923a15666b7f8c040bda51c648a1130000a4b3357d0f28a9db9fdf0fb1d198eca3afb874fde4dab166d19ac0ff2f26378aa6b4756d280086a803aa0280001fb10026500a706b60a3c0b5c0a860285dc34000116404000111a01000046a80400011410056d140046a8042e340000222c0250a2e147055ae68000044480400004c604b68280098c08000027502000026280aed0000139812da02800ab824ae2ad8957801a8a40020000f8c40047356323000056741702800864802948b77616d014005674ab88a24edb60c4b2a116674c000056763230000571d594b68a00231c02728000430c0134d1f7d8c96d314005515b4050015459b4b680a002b4251575e789),
  (0x420e51f5e539bc6a2b7f510703315a65c07a9,0x680b6255e006a5d0008001a9740021b146d280e2a1f21cd3400004d8611600013610000004d413b21cd422c00026426380a001595b9ac4a80fc0159d6b96c4a80fc015964140020502b7418953f0040a0515b6046133c74322a00101815ba2c4a9f80203027348e5efe6745ba2c4a9f8020102b73af11854ec388ba84d60e7403e3c3a12686381400288adcd62540fc0144556414002160add06254fc010b04bac7874258e05000a4adcd62540fc014900000a4b5cb62540fc01496414002120add06254fc0109054563c3a13a0c17e0ad3ec6598a3a0ad3ec67403d4e561268c7028005115b9ac4a81f80288aa17d539584b1c0a001495b9ac4a81f8029200001496b96c4a81f8029228ea9cac27454ccb7418953f004284eb5e40c5b2),
  (0x647a8897d369ad8a3c5030404f393b498,0xd6c64c28004d1296e8a6129a99b1d14002729c00009c86bb2a0458a7416d05001310422800020ab0023035889341525173050013e19900012b04bfcf3e6eba9524000029896d02800a625cc14004e86640004a4151dcf3e6eba9d06cb9828009b09f80b5747c795b9ac4a81f80292d72d89503f005246b940f88182447418b9828009e3320002460bf000a4c2bf2d1ae50120cc6f11d98c3749245c8c674e31d019f3e1fa64d3635134f9f0fd32d00000a2205272266c53b00550582dff39d1b00c062ec8ba5b318de55fa045ce911),
  (0x1b89c5e361b8e07a7f1f8fc58a47d494d43a9,0x60362ca57eec29d1b05b7f51ac6c1935fed35bd405806c512c6f40e33f6d1b38cc26a31b613b3ac6d5076e3494b2d8e536b96c4ab1f80292c1d2e66a03d3ad8c60cf8f6f774b633133003108134e805412a02468c7050009f0adcd62541f8027c3ca0bef6523f3268c7050009d0adcd62541f80274200002742d72d89507e009d083f37d4d39a5ac5b92a03f005656d01400565ae5b12a03f0056740003e8b001000082d40086333c365879c7014002a8eaa0b320541838c44c660889b448631),
  (0x3788423c524e4d477bbf72656b2949be8,0x1a007e8dad54b4a111800056740000107680119861e639de7198ee503905d8111d6d81f45d3fb252cf46cdaab997a6b785ce731b66d2e357f97d3211d86c70171abfaacf388ec2380004941514038da5024400048a0612c0002460c3d029a000026c308b00009b081220002430309600012105e3036b5516e6b12a7e0086e0271db51d89b7358953f0043501292a3798ce96e6b12a7e008660252546f2d9576b2f4a94e8084b0000963f8bdd340db20a0010b4056e8312a7e0085a0200004911d88f4992),
  (0x333972ac953f423e305a26615e513e818,0x18db08d58a72274662b48a4a4c29b4a3000013105800004dc124314d6f550000124817a8d72d8953f0041280495a6b12604ed96d0a0024702db0b680a002b8a9c3d0f59676c6c65b87a0fe4cedb36c14a1e83d633b66c66c87a0f32ceb36140392496374080013961fa09ba45b3a361da77a6b632e414004a411120098e4b632e4140049c165240131c9d00c728004088063f47a6aa1940beff72f25490000014215b40a0028420a3bfdcbc9),
  (0x6d4b4a6983aace5488314851692f3a278,0x129b00002b3a1502b37616908b11c00458721d479a9c263b1b061c7911b679c98e8b6850012240490506c0acfea3611600013a1a54c28000357a80042fea69509840009c40a640004ab0184d80004d8610f823549844c000292130800137814c80009520309b0000990d21f046e80426c000278c437cd097ac000026b02c7280041d80524956e320cec3bfd0c8a7a75ca0c8280041b8057343256000013281252ed5a300000a62c0000263022519ddd66c2ac55913b0cc1b87b43e0ce86c388ada),
  (0x599523342534a48e85884c3c3b3f655e8,0x35501296d02800a50a48e954994f0000292000000a625b40a0028c2a23a5d00507fb5b1b04ea9c0193a0011f0dac012d08fd2619d21130000a08222835cb6254fc010be011470739294d8000159d0a8850c00029c2643f7eef56758e02800564428600014a145e1aade2d329b00002b3a042860001461455803366d3aa8d4362c8239f97af38d5a9d29dd4f6239ab53a17cd160470356a73e80fe288e80645400213c021ea97b444cb22a00109a01696d46df8b69),
  (0x77995249013aadfa2e823adcc2b28a8530919,0x356d02800a225b9ac4a87e0090e02db2da0500146812da0500140819ba456b96c4a87e0090a02db0342ef746b96c4a87e0090603ad2b1c0a0014c4326ad1b00000a308b7358953f00401401494f17dd82a4d4593adb36b96c4a81f802989ae5b12a07e00a0c0b35332b7a638500096c0b5cb62540fc0144463940021fc02d62dc9503f00514149f67bb60029a58a4eca7800014a1a51ac5b92a07e00a082b68140050416b96c4a81f80282088a05954a980001461d5b40500154556b1744a81f8029c2ba014005385ab3c8b9d95300002842b680a002b3ad62e89503f0052857402800a5095f58ed5276006941da4ca6c0000ace809323fd276d93140024d02b74d8950fc012681175d005f3b3a0cc98a00125815ba6c4a87e0092c08bcbe4f59b262800492056e9b12a1f8024902532f93d),
  (0x718ef2f0a2581503683a17c624f45f0f47644e15a,0x6c22600014c750000255402d62dc9503f0050d015b40a0028680b5cb62540fc0143404d055b12af0035ae8004000d6ba0010000fd940046e95a0d62e89503f0050b015d00a0028580d0800095300c2860001446133093758ba2540fc01424057402800a1202850c00029336874b2747141905000812802b7418953f0040940158769a94d8000159d00000a2826380a0015456e6b12a03f0055155915000811802b7458953f00408c01a55ad8b1809a1826380a001595b9ac4a80fc0159d6b96c4a80fc0159645400204200add16254fc01021004b1a0caf5993603ab680a002b8ea6b96c4a81f80280808000407c011468251e6741b0ec98279f29d800005285b63bd00ebb46f3bd000007ea6002164c13cc54eb16e4a80fc01595b405001596b96c4a80fc0159d645400202e00add16254fc010170064682017671c05000aa3aa8164c0f5bf4ec6c37600dfe92e76d98639400202200b55d8037fa1b9d94f0000288aa4a6b96c4a87e0091603caa2a215ae5b12a7e0080780250ac30475b2529adb85001495b40a00292b6814005312dcd62543f00489015b40a002942c5b9a0f0014a100000a182b68140051e056e6b12a7e00806802b6814005060506ffd55a59),
  (0x331b4d0602c980844f30170c82b6dd15713a9,0x35b1b6cd1fa2f30f7c046f5244d6c6dbd4deb0c8e0b4c103907b15111a18c221e75bdfe7350fbe8ed80b98b352776b95ff8e478e98724f09d2099c744fde8b618976dab1f5ae281c666fc740df9968fc59c310d300bcd8e74190c22711adb03ad22e8b40483485d589ad829201868d21c8c792745b6c138d69be9c9b93feb667a3a01ca00af0358e5000819802b7358953f0040cc01330140000f38c0072e0156706b1ca0010310056e6b12a7e008188020001031005ae5b12a7e00818802000079c200200010ca8011c34638500095602b7358950fc012ac06b052c81414055b634638500095202b7358950fc012a404000095202d72d8950fc012a4040000255c020000480c016c),
  (0x1c4352f1241b4d8e736519c809a3e0f4ba399,0xd52b450d5529d0d1f06b96c4abfc011613e0d72d8957f8023609f06b96c4a8c8ffa046c11e8aa5424680000890800011904640050232095fd144a64d0f835cb6255fe008e27c1ae5b12aff0045c13e0d72d895191ff408b825d5766ddd4b2000281590000fe7400742ec1ceb633cedb7c1ae5b12aff0044c1000044c1000003da04c69ca547b72311d0f835cb6255fe0088827c1ae5b12a323fe8111047606a5921a000023c232002811e14a518d6b2341f06b96c4abfc011a13e0d72d895191ff408d0a3fe34885a4d00c800140a63abd005e8027e5a1b467e641d9d623b6c0000052466401407840985b164c4db17c18eb6c00008a200000ff0465b640df0a96d80127a7c8b33e7400001fc480088a1d3e0921a0c0d9cdc456c8),
  (0x5155b4867c393639365c63623d614a488,0x6cc066abd36ebe154e8c75f15000131044507b5d69a8494000298be250001461d59400007f820020f8b75250a280005117d0a00028420d9f6cd0b0acc28a0001497d0a0002988d17bfb68b4e9803ed7b64becb3016ebec7cbe9d30084af6c94196c025b46ab2dd3b09500009908940179af449acd09d00009e201b47d6616cb3427400026881bafc008f1e9db1872cae52a4fce9b6c00007f40b797953085935b6c6d8f6c162042d2d9b663be2c67f32b79),
  (0x2d76d29fcc837bb43231313b4e3043348,0x30da57bedcb309d00009e2d19000140ac9e9d5464e8464f835cb6255ff8027e0800009f820c80280fcc0501a73e113193e0d72d8957fe009e82000027a080c12b9806741193e0d72d895191ffd02760c64f835cb6255ff802760b835347c4a000298b50c800140a50a944190d7d0a0002888699000140accfc905c098c9f06b96c4a8c8ffe813504c800281350432f1858bd9d00251eecd44b40123e9f97b38dada37c3c69d5400250f761025480000a485e73a9342ce805aff8db196cc01f65d23186bb9d00015bbeb1b2),
  (0x3193d0a68251710a5f0c86444383fdc9b4829,0x36c3013d4ef43afbc4a4ff0f8e80ef9ee679db0d1ea44d6c98200124599ba11686bbb2aa9a2eb166cd822c61e46583130b88f568e8199e5f27294daa511a66c225f2a9a551e7f5f489a6d800003c58059506a6b488245077b62cdb136973aa38baa82d20d63a075c0d01bb068d0502e1a0000225808171b0950000988222832000a04d605614f35f28c1ae5b12affc013e18c9f06b96c4abff004f84464f835cb6254647ff409a40c64f835cb6255ff802690276ca848a0001597c4500015c77584e80004e842519000140a90a8f400f7484e80004d85a8c8000a05713d3ad749),
  (0x2b349b46403e1c4d6e577a36343436398,0x683063d71f4d07a83806a9928c8c000159d00000288b1c50008908a1e882933b6c6d86953c9bce94eb6c6c5db71428d96db03b5fcee0afd3a08d0a1a58a000078c0b45b428d3140000252080001e102cf542d375000009382329be27f49508000288ed0100092820de1e467e33b001560e1fc74eb604af522219606d6d19d9274eb6002bd31c665b680203ed455a9),
  (0x4f56554f235fa9fce07341413e4a94648,0x1acc15501f62971f8718b636c23ce9f31e8df0fd51d6db06688945d516c52516d826434f37c8b33c471d0a143261a000022302c7140022302263632c00013e1e518e2800442040000f14054539d329b1931d94002742c7050009d0800008f8231d4001e180b1c1400266098906cf519600009b0800009b09ac7140023a080001e0808000098823ac3e793b3d64dc70008d82a9ac343c8da0676c632fd4e4d380d3b198d1aa723a8da9db3046a9c7bd69a74000044c16094d84f4d1b1c5000888200007d40800009a23806cf92db69100023c2d99cd04dcf859),
  (0x7707af66aa16b0596f1fb8785f417,0x1b01b0d3c3d3ae67494000025c21b0a9a6d3400013c6620004a8586f82ddadb668000268cc4000930b0f723f6271817a5534c933ac03156fe9a3626aad592ccc70958a959d60db36b3a8da5600000fca016588ae049a6dea000009b098ed06a778cb6c00002888000026427ab6ca5ef8f4ecc36e4ed949e8a29d6626800026883f611cacca966c65cb4fc121573adb331fa00348864),
  (0x9f5a9ef9fde4b94e8eaac8f2e9b37,0x359866e96a49c62d64116db66c5f8772f559d1fe63ac68518ea000f1a011ae35800004960463a8003c5807452e6928000049204314772ad15a10000531a080012381068a00db420000a22c45a2cb49db06d9aea8c164e9a838621ad4a9c8a93b6c000046a0430a03e499d0348014792db6d866c663ee5aa33a2a000022f02061626b6650800029219e63c104eb6c017ff7792),
  (0x884f544555623d504ea05648499139538,0x36d9d08000292ca387000914088f58828275b000004a8403f06dc96d800011940406cd778eceb6000012f043385535b18e140025a0867064b5b66e610004ac1d6c7ab0f5c4edb318e43c967a67463850009382e286a2a35928000049411ca9454d6c7050009e231c280048c10c7050009d0a82bdacce68000268b46b5877a279a00009ca43c9646674063828004f15567e9adb63828004d1033200a03c7401888012d92db035d73babd8ce986485000962c4d33c34),
  (0x4d61748b695f3b745b588b529f4e365a8,0x1b003a3c191f10c4a131d188a31d4001f3c0235ab9746800004b8400009020206f443a23268c00009508c750007cb0092931315e06d2d1800012e810ac0ec0ca1db13ce00004b6040e700dea24f911c14df13460ea223adb39840012b81666fb6cbf4689e5b6c1b6dab2358c8b5c01cc74c70a00129819851a2c2634c531c28004a20400009440800002560a66b6a8000049e04128ee15b638140029231c280049a0431c0a0014c4740177418c702800511384b1adb18cbf58874275b54638500091c0838419a),
  (0x291487a5c2c13c627b7232e24b9682e8f47d9,0x6804a00020c26b4d9a649a0128000810dc70b0c99682a8bbb599902a61118000565098cca581a8e610001097cb31d62201a447418fa000fce01f8f5d0681d02b63d7435450a1570500003f180467459235646b1c280048c118e140024a8080001218118ea000fc201195d34f4e752680001210400002410200004930100003ef80551e161cd5c572c70a0012e118e140024880800012f0463a8003ee8065363b1400292491b983b8f084758e1400254231c280048f01000025a0824de27f7d908453a600002b3aa98e14002468080001234046b037831a2ccc61263b6d463a5000910b651c380048b0161a28eff44e67596a8edb6000088d008c1a3acb9ea2ef6aa3b6c70a00124436ca51d5d59cc83c351),
  (0x36573c4356513737424a89d13e3f584b8,0x680252b157de65a23000104815b2291bd0a76d81756843ab3e74000040a0405eb9a6804e00020302dce86f525a2700010081d2a465459d0335fc898a5d383d9bb89315fe74000085820180928d0000212081ca3262d342a4ac70280051112800083833ae89fb2529e000052653c0000a6329b1d8a0014913800082832d24a379d9d2ad830d05c542ca92d8ca1505c542ce802700010e136a0ab48994e00021434ca0ab4899),
  (0x547fd666a42f2424472433435a9430608,0x1a000007925000c4283d51a51400020480800003ed401285813d53400002660c22c0002660800040701000007d980200002630227aad542116000131059695a931b374000004f861118000548611180005585ab3a905274a81273cca4c7802168cc779715ccc22c000278a4e43489d1ce415099ca4ddce684b3a00008540806875d342a2527000109816750ebaa498e05000a4800005312700010881a3a875dd05478000092c18c7500078980272aa49759),
  (0x96fabe8db7ade563b60c4773ba417,0xd809c56f36fae2e9263ad80b5057119ff26b6d81a6b4bca8b4400c62db6c6db6d87f22763c3937fb71d6503200140948208a4e2685a3269b270000264219dc4d0b465b367000027887be864170a7400000f26e0010cb9f7ff3af3b06fdf9a3ba9d6cc801408320201c5c870449d268027d72e55ddb88b60ae6344534b910c74d805c6a8f095269b603b3eb964744d845b400000f2520010915f800be928639b02e11a55eaa011),
  (0x35ad29323431321fc571335c2d484f308,0xdb6018504df6ccdb4c100054a05b34100054a04000004dc1015387027601a9c1513a630a0c572aa6b6c0dc74259d6c33476d0c9276c0324f149d9d6c1b429a6cc8014087602c71901450272082a6401407f3802918459ad8c8005024f0200000524a63ae04e8db017d56b12d800001e53c0020e75f99d9d6d9406ca2a6800004c84055c5b7d6ca400009e21bd62f4c9d1b0087c2b92),
  (0x3d6b768d4135d940393536ba3ecb79518,0x66d8d3a9c62a23a76db26100026e0b46d538c27014e6d80c80280f0980140b037595ad73b4a000004cc131c64051409860247b50712d55b0253878da1aced87ab2feee0a7366400a040f8058e32028a04fa0434c80280f0580148d4ec8dc0539b601b04e7860173b00d2a6f4e3969d36c3af6709596c6ad2d70381d38000102a010c800502458080001e0100230aac604102fcef29c5885010b079a0000274308b00009d0800004d410000137810000027e09dc2a74c00005677500000266084a3a19fbb4c10004c416b54e4e49),
  (0x5234326333916c88567b50d380405eb38,0xd0064000a05316a2135eb40370d2424b270c6b2002c419d36c00000f18801732fcbff25b00c3c3a0be6741e15f0535cb6254640fe812dc0465858449a228b1400004da04192b4a7a1654e1000001490400004d604d254de8fbcd3bd541b2b352c095c597fcef41c2230000a90b3566f8bd4a35311de950d926f7108c92511dc2230000ace800002820d18e3221450282081b780608c0a03463b334c20004c2059b4677ff5517436662f577fb94c4002863a19400004f410989679dda96c2230000acb00000a10800009960215a1d8192063cb9),
  (0x2aaf8708d9123c5a2a34319d6a530180bc1c9,0xd844c00029434a062bb956800009e82a8c719005140aaa026380a00155407585a1a1b3b040ada9c95938e3200a28154404c7014002a880ad4e4989d6c7014002a780b66400a04318058e32028a04c604640014098c080001232010815391d2736c00001308132001409170083185656acce81993a180eb59b5c96249d8c9b838004f84663b2aaa56d9d5495b3200502164021900050272083200a03c8a00502166eb20005029264000a05316c000215c02000009b8200003c86004c663c224eb6c000215402000009a8200003c82004c60296a4b66400a0429804183c3e974675b60000078f400a06011dc4b66400a042780400f0f76b59d00e9d4),
  (0x47d6fb8f6bb35cc69bde5a61dd553e8d8,0xcdb6c66c66134d0133aa92b66400a0402401638c80a28132404064014079d400a0352bd64000a0524c800140a62d8000401c0163828004c7010000079cc0098cc41bc9d36d8e0a0013140400001e7100262e126325b31c640514098602183c1e722674d800040040163828004c1010000079b40098ada3f096cc8014087f008077e7b76ce8114c7050009f40b1d4001fc600b1c64051409f40a4aa6fe9a4a000004f8400004f60464001409ec08ca6feb4000009d098e0a0013c8163a8003f7c01638c80a2813c81252ee5c99530000288b43440f1d1467364a980001491c51564816d3a000004f131c140027302c750007ec802c719014502730245a63c928446000159d038709ef0cec061a546a58ef53a10a0c7050009b4098e32028a04da051694),
  (0x8e756d66b9463a73a257b07ab84b68338,0x680c8000a05510000f40a0015455984f6cd3b6db6600004af804205926fd0cb79d36c00000f498017334ba2224f4ed800003d220059ac9c32286f33a31d85000ace98e0a001338100001338104a70f470b59da0cd585a9e91ea4a70da5832b12f179c1947070009840b36eb0656217173088c0002b3a63828004fc1000013f04287a37d2cce00004e4ce36a7a2fa429d0c7050009d82c7050009ae02638c80a28135c052954d2a63828004e4100001390452c1d2aa930898000524c7050009b82000026e0800000a30d0e9574000009a82095b56fd666b26e0e001330550daa56e84e666b09d5b359),
  (0x1e0fe486a5c1d11f5785c4d11274a425c4a59,0xd0ecc7e697c0e11cc0598fca27f3e23ac7500078b4008b402ad8957801b8640020006e19000acc029900501eb300288400a9f281a0c7d00078ac00a280a6f8f6d06831f4001e290020001043004c80140821802f458426c86819000a04bb807b814e51b0164a46ea2943057e0a0001e2500231de17b1234e4d63828004d10c70500098202000026c263828004fd0163a8003c460058e32028a04fd011ac8255281f044539000002642000027f02000013ec040003c42004c8002813ec05339a7f97b4c3047431c140027d03a98e0a0013e4058ea000f0f801638c80a2813e4046b1a2a5dcf4822680000134400004f6040db191ebf60273163828004f20400004e4c7050009ea02c75000786c00b1c64051409ea029a36e486dc21f931dd145c2b3051900050279808e13fa15bec844d63828004ec10c7050009d4098e0a0013c404c7190145027880918d0724e89d0314e8c7614002b3b4a63828004e60400004e60428b03a362dee615c98a3acb088c0002ac20000138810363b5e0d0b42e5271),
  (0xf9dcead730be3ae38b4498ae9e417,0x34d999f05c8c8d4a04511ccf21ffe14b6667c172323528119748cf21ffe14e804f54343616e875d1a1b3143b94e924d0a894325999d06ca926381400292000014c4522ccce836741513283178c52c0000292000009b087015542e6bce86381400288aa1e505af9da5b319405000a4865c0554cbdd73ad8d80d5e55d98aaf2d9b0337f3cf791688e86c2a3b20560c9a1b627369ab6ba5a5431e33374de4f9),
  (0x108d85290e881684f9fb29484284fc128411a03ea,0x36c031e0576402539d6b16e4a8fc0111815b4500111816b96c4a8fc01118118505f0bd0d7c1ac5b92a323fe8110817c16d323528110817c1ae5b12a323fe8110817c0c8c0a0442041a6b22cb237531c14002742b73589507e009d0d2b58b8a547e008f82b88a0023e09754d645964d000009a28c9f0638c8fa2813618c9f05b9ac4a8c8ffe813618c9f0323c0a04d86327c1ae5b12a323ffa04d85f06b1724a8c8ffa047417c17232352811d047b7ee7770d29c98e0a0013215b9ac4a83f004c8400004c85ae5b12a0fc013216b1714a8fc011b0571140046c14d6e62b44a69d31c1400278adcd62541f80278ead72d89507e009e2d62e2951f802320ae228008c82b0f0ddc169348c9f0638c8fa281346327c16e6b12a323ffa04d18c9f0323c0a04d18c9f06b96c4a8c8ffe81345f06b1724a8c8ffa045c17c1723235281170575bf75e0e796db261400272b74d89507e009c85db305dd880a44743a56358b72547e008982389b8787329343000013616358b72547e008883acc18b1a388e53215b40500159d7c1ae5b12a323fe811e135cb62547e008f094e06b2ac8c023b6001e0b3aec6e0118e8019a97383a7008b74080013911ade328076bcd4c74361bbdd46766e4),
  (0x4af5fa45161e3f727d93592fa0407,0x3460af5b75b35b6dbad9e2509db61b16e3dee08b3a60369ea9a6c0b139f53a600002b3aa800b40071386db0d23f527cb3bd6362d47e9968676c605b6e2f14d3a002c6a34605da9c0424d1985c2ee8dd96c6aba85db6db5e42a7636260586bfa539de83160583e48839d8f59e058116a1b9),
  (0xaeea633a62574a403a28793d7e347a3e8,0x355192b358b7255f801e1402c70a0012305257076e92a4ca7800014918000053166b16e4abf003c18058e14002420a8ae0edd2746ab18e140025c25b7b78fd963662d4f3ab0bd3b29e0000531d4d8499526e195b40500159d12a5b706429db1b0ca75f700896fe7406696a6d417874b6da65946c12ef9d085012428d000022f02b68280099826280e531a68ab28175c1fa04a92000014212da050014210a2b83f409d1b0b32d6c1b2d61b6b96c4abf003e9012b635518ea70db2e0220f29a79),
  (0x4b250c86c3e9509a762a9046821704ed26d99,0xd6db6db36b96c4a83f004d172aea10ec2ac88b6db6d9b58b72541f80272c6ded2cf2afeb8c7402daa001e84025c7bb3cf99340a52daa001e7c024ca35d1cd4b1c05000ac80000518742ab30c57c273ad8559cdcb5d3e34e1a23b1acdbd3c315a13d4319d30000159d6c334e6fb1d533f98c76d86359cad9fd850f96a3a00345e70525e6f2a42f38292f379d00d05f868000112c058e14002560adcd62543f004ac1b141900501f3f00259c680001124058e14002520adcd62543f004a4100002520b5cb62543f004a4106401407cf400867d4d18e05000a22b73589503f005115416cf5df58e05000a4adcd62540fc014900000a4b5cb62540fc01490a33d77d),
  (0x3c3658734252c16e433b6c2851524e288,0x6db66668785938ce86d451187c4e9ad46c00004cc108fa551258e0280056400004c41d1427b24b676c3198e96cdaefe9d0c00004e8595930f2acb7525358b72541f8027209ae5b12a0fc01390404ee3bf11d3bd662500008a4091289034e533cecc6e36cb91d4e111c183a163d0c5473b66dd010004e5b36a15d8b63973a253619ea9a9a00009e26d88e8403ad9a00009a26d8d7248927600001390692add6259d36c4ad3f4),
  (0x851e9618a81c4c51545d1cc521e4541d42b0cc40a,0xd8c9f0638c8fa2813c58e0a0013c462dcd0f00131058e0a0013106327c1ac5b92a323ffa04c605ac5b92afc00fca016b16e4a83f004c605ac5b92a0fc01314058d6ea8c9f0323c0a04d100001344d5b414004f8400004f86327c1ae5b12a323ffa04c205ae5b12afc00fc6016b96c4a83f004c205ae5b12a0fc0130c0528ccec64f835cb6254647ff409cb5cb62541f8027231c1400274200002743193e064781409f82000013f0400004c1013ac3c813a1b358b7255f801f7c02d62dc9507e009e82634a29a155b414004c8400004c8448621ac0000292cd62dc957e007db00b58b72541f802720969d3904eb61800009a2c6e004e24b61ada0a00272c6dff883fb3ad8cadac5b92afc00faa016654d53556c000013216648593adb7480000a4d020004f161a2a719c4eb6000009a26da40667496c336b96c4a83f004da05c3d1c9c675b199aa73a6b63337b4fa12db7accab0f1b3cd9),
  (0x39901e7f0cc2452caf58245b87d3d18919c79,0x1eb358b7255f801e0a009c383cdc6766d87da8d178cba76327c0c8f02813c75296c58c9f0323c0a04fe040003c0401f85841586fca6c64f82da647a9409a2b6828009a25b414004d858b7343c004d8400004e418c9f05b4c8f52813e815b54003ff8056d050013e815b414004df017ac278489464f8191e050272000027200000990800009b82c705000990c64f8191e05027b020001ff402000027b02000026e80ccea74e44e8da8a5b54003fd8056d050013c813d6a69d34000009a200002660b1c140026887804093b2d8000098825b54003fb8056d050013a814d1ffcada33ad8d72d89507e009f0b6b96c4abf003fa8059a8f94e9ad9a800009d0b5b54003f9805a6b801a6d32d6c6b96c4a83f004d840000288b6b96c4abf003f88059297c27ee29d80000149000013216d92b45d60029ceb635cb62541f80278b32ee55ba66a5a6c0000134598ec2487d7c5cec00001396b6a8007e900b312c83d8b9c9cec64f8191e05026424a2da0a00266098b193e0d72d895191ffd026502d72d8957e007e700b5cb62541f8026502d72d89507e0098e02e47c734),
  (0x1a8e8844e429307a3162cb5aeaa4d8ec78789,0x6060ba3eb99ca7599b0a85d49d92cd9b363bb62a34b674000001fd1002ca224ac7014002b2b73589501f802b3a2e2620edb40500159d229e5f24edbd02f4180ab76732d177dc7553b19d0000511558e05000a70adcd62540fc014e1e505d0487a8ce8000292000014963814002942b73589503f00528400002942d72d89503f005284294121eeb1c0a0014615b9ac4a81f8028c2cad72d89503f00518456244d92d55b6d9405000a10add462540fc014214f4904c87676db280a0014c56ea312a07e00a62b796efc614eb6d9af22ffa1a9db626738f3ddfb9d06cd62dc957e007838026359cee92),
  (0x76322b3538fffebc813d3b8666bb5d7e8,0xdb000007fdc00800005184550b3e2759b035b2681ac1a4a84a293bd60306b4c359db30691e985ea9d000004f605ac5b92a07e00a70ada050014e16b96c4a81f8029c3ca68a2287b58e028005656e6b12a03f005675ac5d12a07e00a50ae8050014a1652e25cac44db40500159d6b1744a81f8028c2ba014005184882c9748ceb6d72d89501f802a8aa08ea2eef80ca76d86a8056be0af3b60b500a799a3e758ba2540fc01495d00a002930ece50dd9d8ce8000288aaca01981e0804a33a0000a480000524000028426381400284205181e0804eea638140029883402d234cb18e02800565a0000028422e8fb57aa9),
  (0x9969ab0c8a68af6cdf2ff6ed6aaf7,0x17402800a49e0b3a1eb3a008a0001ec6008a9fd4896cc613f98d606758cc0dd44feb6664a000119e016d0d70b27274a80253a359a880001490334bc0b09d6c08a1cb725b008591c4146ceb3094451aa9aaccd00000a62000014e116897eeb6c00001e008008000051411556d549db60662044c633acc5494529a5acd9d00800292222ab5dc4eb30416e1512),
  (0xa27c6e77686a3da0f75055783d825f298,0x1a0e55b40a002930330ad72d8957e007c28024485466a0000acb454000029424a2d67caee8000051856d014005645a69539319a80002b2d000002842a8b4bbec27636e8080014c5b33440be4fa66da02800ac80000511d252e7cc9d9b035b80c3062cec674000149069645d1400003c29001e85114cdd466a0000aa3aa800009ea02b680a002b8ea00000a6c08000028b808ce1884994000239402aef7c56d984580004f101477614f0ce80000014d040003dbc01176d2396ced80719eb48859a74000013ac056d02800a10928153fae92d2a5d00a002988fdcc297733ebb3737169),
  (0xa1fd259242aa59bb0f8e95110946d29146349,0xd8ce800029c2af2800009a500b1c0a00140815b9ac4a81f802810210a560a64014078ae0021c0ab1d19d000052840000292000014a10000134601638140029e0adcd62540fc014f04000029e0b5cb62540fc014f0400000a520264014078aa0020000140a01a0fb19d000051859400004d08058e05000a682b73589503f005341d15ae5b12a07e00a682067d51a5000050858e028005656e6b12a03f0056759405000a582b75189503f0052c1d4b9968bba128000443c013d3c7f498d2800028885ba8c4a81f8028e0e991312082634a0000a4d2000110b00419405000a282b75189503f005141a985dba4a0000265c02c70280050c15b9ac4a81f80286098ad72d89503f0050c11c828c72a8800014c58e028005656e6b12a03f0056759405000a082b75189503f00504154b99669b998000005116e7a78f6139405000a50add462540fc014a199b88f13a31c0a0014456e6b12a07e00a22a8170c67f58e05000a4adcd62540fc014900000a4b5cb62540fc014905218cfee86d9ac5b92afc00f8b0058e05000a628abe1968968db358b7255f801f1200b1c0a001444b0f225659db0ea71242ee9),
  (0x2b493c41444c164752354e5225adcfee8,0xd0247a16733b7a36cdc6e8153ee69d830624ef9386b9d5b414004f87943e68b68140050844a1b69517402800a622fe7afa82db6d02800a483395053740c800a04585b188126a890b630c659cee832002811c5b0205229a00001145b018c48d48933c4f811674740506b1704abf003eac015c14003eac0134478da1a000088d8020d62de957e007d4802b7a8007d4802f37d1835523400011190041ac5c12afc00fa7005705000fa70053815f53e000d3d1cc4),
  (0x9f96f75d7772293b505136338edfeb3c8,0xd8c9f05b7d4004e86327c3c0004e841b228b9465a5755b405001545730500136114d76bff0c94ce9193e1f8000aca748c9f05b7f5001598c9f05d3d4004c844fe33856609f9d5cc14004f11b19c2a27cfcea327c174f50013442fe338534b6b98c9f05d3d4004e47b5074ded5004740d07cd449a0d599d107cd44b4000014459a4204b64676db6d8cda0d20ea709d3a01984b38c9996dd5fdac0ada9d63828004f856e6b12a0fc013e1e505fa55358e0a0013a15b9ac4a83f004e8400004e85ae5b12a0fc013a107a5564005023e0b58b725407e00acada02800acb5cb625407e00ace84054bdd8e820d68db0e1c9),
  (0x951b192a735184be5186990906b4034cc6529,0x1193e0c77d0009cc64f82dcd6255ff80273193e1e000273193e0d72d8957fe009c81edc4ea4e945d142327c3c0004ee057128a6800004cc1000013b056d0500133042327c3c0004ea0622fd6a74c000056756d01400558594000004e605eda8d44e95d56d0140055104e24a978033aaada02800ac822f299dff69a400009b0bd1b45e33526f533040013211af147f89a9f819181408960264005022580b5cb625407e00ace81900501e53800aa8192a29a6ce600001e528008c576aed4c54f9460026376aed4414eadcd62541f80264201857d84f4d000004f108c9f0f00013081786b9f92f819181408820264005022080b1b1900501e4e800ea064a6d95b38d80003c9b00131bb4a2207a756d050013e1e506d5bb4),
  (0x4111e8698f2218c191471885c2ac501e49159101a,0x34000117041ac5bd2afc00f128015bd4003c4a00400011ec04c800a047b01787534000115041ac5c12afc00f118015c14003c46005f0c000479017c0c8c0a04790178779a9ca347c3f0001598cd40001599d2327c3f000159d7c0c8c0a04770132002811dc05ac5b92a03f005515b405001545ae5b12a03f00551543200a03cd30011150362c6827e180008ea0200008ea02d62dc9519007f40acada6400a502b2d72d89519007f40ac99000140ac80001e688009328d04386ce380a0015c7750000f0e8016538d03b66cce51a3e1f8000acc66a0000acce9193e1f8000aceb58b725407e00a909ae5b12a03f005484940001f0ec002ca164bd31994ec04e000116145eebfa75e4bcce51a3e1f8000acc66a0000acce9193e1f8000ace8d72d89501f802a8aa0000f86e001d42c97a53ba9d809c000238a2f75fd3ab47e6daa001e130025a4681db067e180008ce0200008ce02000007986002618d03b10ce8128299001408ca02f8680f8600023180be064605023180be358e0a0013215b9ac4a83f004c84943e156f9b193e0c77d0009e3193e0b7358957fe009e3193e1e000278c64f835cb6255ff802788464f8780009f40ce2f15ac7050009a2b73589507e009a20000268b5cb62541f802688000009ec0bd4d4d),
  (0x240b03a10034288c60d04c1949166e0b33140a,0x350f98000350fc7cc0003574700052d8000d00cba280008c000d2cdc0014e000d6fe8005b7080053228096fe8001ff88005f9c00340096fd80010026dbe0004c8a025bf60004009ff780013800db8f00143cc00d000bb8d00043d80a00d000bb8b0004092002a5b168068005dc480025b12af003411c0014d4b692035ac5b92afc00f168015b54003c5a005ae5b12afc00f16801168055b12af00341140010003411400137c016268014c9ffb2d3206b58b7255f801e2b002b6a80078ac00b5cb6255f801e2b0020001e2b002b6255e0068218002000682180020001e6e8009900501e6e80080007c4b000941f7e25520db141ac5bd2afc00f148015bd4003c52007f0533cf175d2af90d000046410d62e0957e00789c00ae0a001e27002f8600023e80be064605023e80ae24856b58b8088)]

private def bases : Array ℕ := #[
  0x800400004011020010060100808044972,
  0x20400140010020010060100c08044972,
  0x100000040400140010020010060100808044972,
  0x2000100000040400140010020010060100808044972,
  0x2000100100010020010060100808044972,
  0x10002000100100010021010060100808044972,
  0x4000000402000100100010020010060100808044972,
  0x10000020400100008010024040100c08044972,
  0x100008026020040100808044972,
  0x100040006020040100808044972,
  0x800100040006020040100808044972,
  0x4000400008001004002402004010080c044972,
  0x1000080000020010010040024020040100808044972,
  0x80040004020040100808044972,
  0x2000080080040004020040100808044972,
  0x8000000400100040000820040100c09180972,
  0x400000000000010040100c09180972,
  0x80002000000100010038010020080c08182972,
  0x80008000800000410018810020080c08180972,
  0x800100000020800000410018010020080c08180972,
  0x20008010010020080c08182972,
  0x200020008010010020080c08182972,
  0x400080008000001020008010011020080c08180972,
  0x20000000010020080c08180972,
  0x4002000400080000822010040100888180972,
  0x20001000020008000c0040802010040100888180972,
  0x4000800080040802010040100888180972,
  0x20002000200080000802010040100888180972,
  0x100040020000430120808180972,
  0x8000400800104040020000420120808180972,
  0x200004004000800004040020000460120808180972,
  0x800040030014010020180808182972,
  0x20004000200040030010010020180808182972,
  0x4000200040030810010020180808180972,
  0x1080008000004040030010010020180808180972,
  0x40004000100020020011010020180808182972,
  0x100020020010010020180808182972,
  0x8100020020010010020180808180972,
  0x80008000004080020010010060100809180972,
  0x400080008000100020008010011020100809180972,
  0x60008010010020100809180972,
  0x80000800200040042010010060100808182972,
  0x100000020200040042010010060100808180972,
  0x80000000400180002010010060100808182972,
  0x1000000000008400100002010010060100808180972,
  0x2000080010042010010020100808182972,
  0x4000020003000080010002010010020100808182972,
  0x8080010062010010020100808180972,
  0x4000020000008080010042010010020100808180972,
  0x20000008080010002010010020100808180972,
  0x8000800001008004002003006101040c100972,
  0x100008000010001008804002003004101040c100972,
  0x2008000000001008004002003004101040c100972,
  0x20080008000004080042020030051010408100972,
  0x80008000004080040020030041010408100972,
  0x8000020004020020010051010608100972,
  0x4000800001020020010051010c08100972,
  0x100004000810001020020010051010408100972,
  0x804000000804000800001020020010051010408100972,
  0x4000000804000800001020020010051010408100972,
  0x800000800020020020010041010408100972,
  0x4000800020020022010041010408100972,
  0x100000000004000800020020020010041010408100972,
  0x100004000200044040000230060010c08100972,
  0x1000800028040000234060010408100972,
  0x2000100000800800028040000230060010408100972,
  0x20004000800008040002230060010408100972,
  0x400020004000800008040002230060010408100972,
  0x10004000900008040000230060010408100972,
  0x200001100010004000800008040000230060010408100972,
  0x8000800003020010014060010408100972,
  0x4000800001020010214060010408100972,
  0x4000000004000800001020010014060010408100972,
  0x4000000084000800001020010014060010408100972,
  0x10000400000000000000004002001201006001040c100972,
  0x200010000800001104002001001006001040c100972,
  0x8000800001004002001401006001040c100972,
  0x2000800080000100c002001001006001040c100972,
  0x8000000040020010010060010408100972,
  0x2000000008000204040020012010060010408100972,
  0x8000204040020010010060010408100972,
  0x8000200080008000004040020010010060010c08100972,
  0x800080008000004040022010010060010408100972,
  0x10080008080004040020010010060010408100972,
  0x400010080008000004040020010010060010408100972,
  0x8000004040020010010060010408100972,
  0x2000100000080400080024014030040010c08100972,
  0x4000800080400080024014030040010408100972,
  0x8000400180020014030040010408100972,
  0x802000400080020014030040010c08102972,
  0x10000802000400080020014030040010408102972,
  0x4000000882000400080020014030040010408100972,
  0x100004000000082000400080020014030040010408100972,
  0x2000600080020010030040010408102972,
  0x4000000802000600080020010030040010409100972,
  0x4000000082000600080020010030040010408100972,
  0x200000010020001000400084020010030040010c08102972,
  0x20001000400080020010030040010409100972,
  0x1000000080020010030040010408100972,
  0x2000100000080100020020014010040010c08102972,
  0x800080100020024014010040010408102972,
  0x200000020000800080100020020014010040010408102972,
  0x1000080100020060010010040010c08102972,
  0x1000a0060010010040010408102972,
  0x400000100008010002002001001004001048c100972,
  0x100208010002002401001004001040c100972,
  0x200000100008010002002401001004001040c100972,
  0x200000100008010002002001001004001040c100972,
  0x200020001000000201000a0020014010040010408100972,
  0x2000100000020100020020014010040010408100972,
  0x2000100000020100020020010010040010408100972,
  0x200010000801000010280200201808008c4872,
  0x80000401000010200200201808008c4872,
  0x8000000800010180240401008008c4872,
  0x80008000400020002000100c0240401008008c4872,
  0x100040002000200010080240401008008c4872,
  0x80000201000010028200401008008c4872,
  0x1000000200800080400220200401008008c4872,
  0x800400020200401008008c4872,
  0x1000001000800800400020200401008008c4872,
  0x100000400400010040030000420100808984872,
  0x80000400040080040020000420180808984872,
  0x400040080040020000420100808984872,
  0x100000400400010040030002420100800984872,
  0x80000400040080040020002420180800984872,
  0x800400040080040020002420100800984872,
  0x1000040008000040120020020002030108800984872,
  0x4000024004000800004020020002060108800984872,
  0x4004000800004030020002020108800984872,
  0x80004004000840004020020002020108800984872,
  0x400840020420020002020180800984872,
  0x100008080800020420020002020100800984872,
  0x2000100000080800020420020002020100800984872,
  0x80000000800000420020002020100800984872,
  0x4004000800080008000810020080488884872,
  0x100000000000200020008004010028080408886872,
  0x8000100100008014030020080408886872,
  0x400040018024010020080408886872,
  0x10000800400040018004010020080408886872,
  0x200000008004010020080408886872,
  0x100000400200080008004010021080408884872,
  0x80004000204100408004010020080408884872,
  0x40000800080004000004000408004010020080408884872,
  0x10004000800010020000804008180480884872,
  0x40006000400040008000814008080480884872,
  0x800010000400100010020008804008080480884872,
  0x4001000100040008000804048080480884872,
  0x8000804008080480884872,
  0x20002000280008020008014028080400886872,
  0x2000280008020008014028080400884872,
  0x800008000200080009020008004028080400884872,
  0x40000800008000200080108020008004028080400886872,
  0x40000800008000200080108020008004028080400884872,
  0x8020008004028080400884872,
  0x200000400020002002002000820c008080400884872,
  0x400400020002102002000800c008080400884872,
  0x10000100400020002002002000800c008080400884872,
  0x4000040008000200080008010004804008080400884872,
  0x4000040008000200080088010004004008080400886872,
  0x80000880872,
  0x1000100100001010020040180900882872,
  0x4020001000100100001030020040180900882872,
  0x10020040180900882872,
  0x40040008000010200200080480c0900882872,
  0x80000008000808080010020012040080b00882872,
  0x80008000008080010020012040080b00882872,
  0x400080001001010040080b00882872,
  0x80004000400080041001010040080d00882872,
  0x3000080004000400180040001010040080d00882872,
  0x80040001010040080d00882872,
  0x8080040004010044080900882872,
  0x40008080040004010040080900882872,
  0x40010004000800040040004028018080100982872,
  0x40008400800040040004028010080100982872,
  0x2000100000400800140040004028010080100982872,
  0x100000400800040040004028010080100982872,
  0x2080020004000400082020024008010080100982872,
  0x2000020004000400082020024008010080100982872,
  0x800020004000440080020024008010080100982872,
  0x10001000800200040080100c0100982872,
  0x80002001000100080020004008050080100982872,
  0x8000050200200100300c0500882872,
  0x800040008000080200200100100c0500882872,
  0x800080008000000200200100100c0500882872,
  0x20040008001000028010080300c0100882872,
  0x4001400008010080700c0100882872,
  0x1000100000004001000008010080300c0100882872,
  0x4001000008010080300c0100882872,
  0x800080008000240440010080140c0100882872,
  0x200040009000200040010180140c0100882872,
  0x40008000200040090080140c0100882872,
  0x40000020040008000200040010080140c0100882872,
  0x8000210040010080100c0100882872,
  0x2000800080008000210040010080100c0100882872,
  0x1000040000040040008000010040010080500c0100882872,
  0x40000000040008000010040110080100c0100882872,
  0x800010000800c00200040020500a0500882872,
  0x10000100008000800800200040020500a0500882872,
  0x2000020004000800c00200040020100a0500882872,
  0x80000800020004000440c0020004002010080500882872,
  0x800000000800880210040020100a0100882872,
  0x800080000800080010040020500a0100882872,
  0x800080000400080010040020100a0100882872,
  0x8000084008001004002010080100882872,
  0x12010080100882872,
  0x800101060020002070108104880872,
  0x100000000000004000800001020020002070108104880872,
  0x80008000080001020020002050108104880872,
  0xc020002010108104880872,
  0x4000010004000100100048020002010108104880872,
  0x4000800400100008020002030108104880872,
  0x4000800400100008020002010108104880872,
  0x80008000008080044020030050008504880872,
  0x2000000000040020080044020030050008104880872,
  0x400040020080044020030054008104880872,
  0x80060020030050008104880872,
  0x4000400080040020030050008104880872,
  0x100000040020020020020010050008104980872,
  0x20000100008008020020810058008104880872,
  0x100000000000004000020002020020010054008504880872,
  0x1000080004000020102020020010054008504880872,
  0x2000001004040020006020020010054008104880872,
  0x2000001000040020102020020010054008104880872,
  0x1000040020002020020010054008104880872,
  0x400020002020020010050008504880872,
  0x20080008000008008020008012014008104880872,
  0x10002800200008001008030014008504880872,
  0x10000800200008001008030014008504880872,
  0x4000800080010028011030008104880872,
  0x8000c000800080010028011030008104880872,
  0x200200080008000100080010008011030008104880872,
  0x80004000200040010028010030008104980872,
  0x1000200040010008012030008104980872,
  0x8010000800200040010008010030008104880872,
  0x2000100000100200100014008030010008104880872,
  0x80004000400100010008030010008104880872,
  0x800080004000400100010008030010008104880872,
  0x80008000200020010028011010008104880872,
  0x200080008000100020010008011010008104880872,
  0x100000800200020010008018010008104880872,
  0x100020010008010010008104880872,
  0x80000010040200200200480a0300880872,
  0x800080000010040200200200480a0300880872,
  0x4000020004000800000040006020048020300880872,
  0x100004000000804000800010040006020048020300880872,
  0x800040040003030048020300880872,
  0x100004000000004000800010040003020048020300880872,
  0x8000020080040002030048020300880872,
  0x8000020080040002030048020300880872,
  0x8000840080042002020048020300880872,
  0x4000000808000840080040002020048020300880872,
  0x80008000040080040002020048020300880872,
  0x1000010000200020010180204400a0300880872,
  0x1000100010000200020010100204400a0300880872,
  0x20000100008000200020010100300400a0300880872,
  0x1000002000080010001200020010100200400a0300880872,
  0x20000100008000200020010300200400a0300880872,
  0x200020010100200400a0300880872,
  0x4000800010006010020040020b008c0872,
  0x80004000400100002010020040020b008c0872,
  0x80001000100000402010030040020b00880872,
  0x80008000040000402011020040020b00880872,
  0x1000010001000040020140300400203008c0872,
  0x800010001000840020100300400203008c0872,
  0x800010001000040020100300400203008c0872,
  0x1000010000040100006002010030040020300880872,
  0x40001000000400040100004002010230040020300880872,
  0x40000200000400040100004002010030040020300880872,
  0x2000800080000400040020100220400203008c0872,
  0x2000800080000400040030100280400203008c0872,
  0x800080000400040020100200400203008c0872,
  0x80008000040004042030020440020300880872,
  0x80008000040084002010020440020300880872,
  0x200000200080009000040004002010020440020300880872,
  0x1080008000040004042011020040020300880872,
  0x1080008000040004002010020040020300880872,
  0x400200204440a0100880872,
  0x20000010000400200800400200204440a0108880872,
  0x1000180800400200204440a0500880872,
  0x80800400200204440a0100880872,
  0x80008000000600240200440a0100880872,
  0x4080008001020600240200440a0500880872,
  0x80004040008001000600240200440a0100880872,
  0x4000800300240200440a0100880872,
  0x800080004000800300240200440a0101880872,
  0x800000004000800210240200440a0101880872,
  0x4020004000800200240200440a0101880872,
  0x8000400020004000800200240200440a0101880872,
  0x40000000820004000800200240200440a0100880872,
  0x8000a0002001000200300200440a0100880872,
  0x8000a0002001000200300200440a0100880872,
  0x10000200080002001000200300200440a0100880872,
  0x800040004000880600200200440a0100880872,
  0x10000800040004000800600200200440a0100880872,
  0x800040004000800600200200440a0100880872,
  0x80200010004000800200200200440a01008c0872,
  0x80200010004000880200200200440a0101880872,
  0x2000020001000c000800200200200440a0101880872,
  0x2000000010200010004000800200200200440a0100880872,
  0x8000008080020014018044020101880872,
  0x408000018080020014018044020101880872,
  0x8000008080060010018044020109880872,
  0x408000018080060010018044020101880872,
  0x100000040200080020010018044020109880872,
  0x100000040200080020010018044020109880872,
  0x202000100000080200080020010018044020101880872,
  0x80002000c0024010010044020509880872,
  0x1000001002000c0020010010044020509880872,
  0x40000010000402000c0020010010044020109880872,
  0x2000c0020010010044020109880872,
  0x1000000802000c0020010010044020501880872,
  0x1000100080020010010044020509880872,
  0x20000401000100080020010010044020109880872,
  0x4000000801000100080020010010044020101880872,
  0x100008000100080002011010444020900880872,
  0x800080008000100080002011010444020900880872,
  0x20000100200080002010012444020900880872,
  0x100004000100000800200080002010010444020900880872,
  0x2000100000000200080002010010444020900880872,
  0x10001000c0006010010044020d008c0872,
  0x200010001000c0002010010044020d008c0872,
  0x40000000010001000c0002010010044020900880872,
  0x1000040000000810001000c0002010010044020900880872,
  0x100000008200040002011012044020900880872,
  0x20001000200040002010012044020d00880872,
  0x4000020001000200040006010012044020900880872,
  0x400001001000200040002010012044020900880872,
  0x10000800200040002010010044020d008c0872,
  0x100008002000400020100100440209008c0872,
  0x8010000800200048402010010044020900880872,
  0x200000000010000800200040002010010044020900880872,
  0x4000100000a00200004002014010444020100880872,
  0x2000100000800200004002014010444020100880872,
  0x1001000200004002010012444020100880872,
  0x20009001000200004002010010444020100880872,
  0x4000008001000200004002010010444020100880872,
  0x20081000100004002014018044020100880872,
  0x401000100004002010018044020100880872,
  0x100004000000081000300004002010018044020100880872,
  0x200000008010001000100004002010018044020500880872,
  0x10001000108006002010018044020100880872,
  0x10000008010001000100006002010018044020100880872,
  0x8010001000108004002010018044020100880872,
  0x10001000100004002010018044020100880872,
  0x200100018001000040030100100440201008c0872,
  0x10001800100004002010010044020100880872,
  0x200000401010001800100004002010010044020100880872,
  0x2000080010001000040020100100440205008c0872,
  0x2000080010001000040020100100440201008c0872,
  0x40200008001000100004002010010044020100880872,
  0x40000000000001000040510140104040a0100880872,
  0x20000200010004000040100140104040a0100880872,
  0x20000800020002200040500100104040a0100880872,
  0x4000100020002200040100100104040a0100880872,
  0x4000100020002000040100100104040a0100880872,
  0x40000100020000200880100100160040a01008c0872,
  0x200010000200080100100160040a01008c0872,
  0x800080000010080100100160040a0100880872,
  0x800080008000404100100140040a0100880872,
  0x8000c0008000400100100140040a0100880872,
  0x200008000c0008000400100100140040a0100880872,
  0x4001000028000200020100100180040a0108880872,
  0x40001000048000200020100100180040a0108880872,
  0x20100100180040a0100880872,
  0x1000020000080020100300180040a0100880872,
  0x1000008000080020100100180040a0180880872,
  0x1000008000080020100140180040a0100880872,
  0x20001000008000080020100140180040a0100880872,
  0x10048080080020100100180040a0100880872,
  0x10068000080020100100180040a0100880872,
  0x20000010048000080020100100180040a0100880872,
  0x800020000010008000080020100100180040a0100880872,
  0x10008000404100300100040a0100880872,
  0x40000008020002001500100300100040a0100880872,
  0x800080008000500100302100040a0100880872,
  0x800080008000500100300100040a0100880872,
  0x800080008000c00120300100040a0100880872,
  0x4000800080008000c00100300100040a0100880872,
  0x1000011008001400100300100040a0100880872,
  0x1000010008001400100300100040a0100880872,
  0x200040008000400500300100040a0100880872,
  0x1000040000100040008000400100300100040a0100880872,
  0x20001000080009000404100100100040a0100880872,
  0x10000800040001000404100100100040a0100880872,
  0x800010000800040001000404100100100040a0100880872,
  0x20000800040005000500100100100040a0100880872,
  0x20000800040001000500100100100040a0100880872,
  0x20001000080009001400100100100040a0100880872,
  0x400080003001400100100100040a0100880872,
  0x400080003001400100100100040a0100880872,
  0x10000400080001001400100140100040a0100880872,
  0x80010000400080001001400100100100040a0100880872,
  0x1000020000800040809000400100100100040a0100880872,
  0x20000800040009000400100100100040a0100880872,
  0x400008000800040001000400100100100040a0100880872,
  0x100000040400120008010016004020101880872,
  0x400120008010014004020101880872,
  0x20001002000408020008010016004020101880872,
  0x4000108002000400020008010014004020101880872,
  0x200004000108002000400020008010014004020101880872,
  0x2000100008000018020008010018004020109880872,
  0x400080008000008020028010018004020109880872,
  0x10000400080008000008020008010018004020109880872,
  0x2000100008000010020008010018004020501880872,
  0x202000100008000018020008010018004020101880872,
  0x4000000004000200120028030010004020101880872,
  0x2000800020028030010004020101880872,
  0x800400120008030010004020101880872,
  0x20000800020000800400020008030010004020109880872,
  0x800000004000200020028010010004020109880872,
  0x20008010010004020101880872,
  0x80000000080000040100020008010014004020d00880872,
  0x40009000030020008010010004020d00880872,
  0x800000008000030020008010010004020d00880872,
  0x400080008000010020008010012004020d008c0872,
  0x80008000010020028010010004020d008c0872,
  0x80008000010020008010010004020d008c0872,
  0x10000400080008000010020008010010404020d00880872,
  0x1080008000010020008010012004020d00880872,
  0x1080008000010020008010012004020d00880872,
  0x8000001080008000010020008010010004020d00880872,
  0x400090000300200080100100040209008c0872,
  0x20001000080000300200080100120040209008c0872,
  0x1000080002200200080100100040209008c0872,
  0x400020001000000802200200080100100040209008c0872,
  0x100001000800080000200200080100140040209008c0872,
  0x8020020008011016004020900880872,
  0x80020020008011012004020900880872,
  0x100000080020020008011012004020900880872,
  0x40001000000c00200a0008011010004020900880872,
  0x20001000000400200a0008011010004020900880872,
  0x1000040000040020120008011010004020900880872,
  0x1000040000040820020008011010004020900880872,
  0x10040000040820020008011010004020900880872,
  0x800040000040020020008011010004020900880872,
  0x40000800040000040020020008011010004020900880872,
  0x200000000000400040020020008010010004020900880872,
  0x400040320020008010010004020900880872,
  0x10000004000c0220020008010010004020900880872,
  0x400010001004000c0020020008010010004020900880872,
  0x1000000400040020020008010010004020900880872,
  0x4000400020008012016004020100880872,
  0x800020004000400020008012014004020100880872,
  0x20008000030020008010016004020100880872,
  0x800008008000030020048010014004020100880872,
  0x4000080080000300a0008010014004020100880872,
  0x80008000010020008010016004020100880872,
  0x800001080008000010020008010014004020100880872,
  0x1000800080000100a0008014014004020100880872,
  0x1000800080000100a0048010014004020100880872,
  0x200001000800080000100a0008010014004020100880872,
  0x80c0030020008010010004020100880872,
  0x20100008080030020008011010004020100880872,
  0x100008080030020008010010004020100880872,
  0x10001000000c0030020028010010004020100880872,
  0x80001000100000080030020008010010004020100880872,
  0x80001000100000080030020008011010004020100880872,
  0x80001000100000080030020008010010004020100880872,
  0x200002200080088080010020008010010004020100880872,
  0x2000080008080010020008010010004020100880872,
  0x4020100880872]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let block := rowBlocks[i/16]?.getD (0,0)
  let bits := finiteRowWord block (i%16)
  decodeSubsetRow 21 i (bases[k]?.getD 0) bits

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 3 k E (witness i j)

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
private theorem page115 : Segment 14720 15 := by
  decide +kernel

private theorem allRows (i : Fin 14735) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append (append (append (append page0 (append page1 page2)) (append (append page3 page4) (append page5 page6))) (append (append page7 (append page8 page9)) (append (append page10 page11) (append page12 page13)))) (append (append (append page14 (append page15 page16)) (append (append page17 page18) (append page19 page20))) (append (append (append page21 page22) (append page23 page24)) (append (append page25 page26) (append page27 page28))))) (append (append (append (append page29 (append page30 page31)) (append (append page32 page33) (append page34 page35))) (append (append page36 (append page37 page38)) (append (append page39 page40) (append page41 page42)))) (append (append (append page43 (append page44 page45)) (append (append page46 page47) (append page48 page49))) (append (append (append page50 page51) (append page52 page53)) (append (append page54 page55) (append page56 page57)))))) (append (append (append (append (append page58 (append page59 page60)) (append (append page61 page62) (append page63 page64))) (append (append page65 (append page66 page67)) (append (append page68 page69) (append page70 page71)))) (append (append (append page72 (append page73 page74)) (append (append page75 page76) (append page77 page78))) (append (append (append page79 page80) (append page81 page82)) (append (append page83 page84) (append page85 page86))))) (append (append (append (append page87 (append page88 page89)) (append (append page90 page91) (append page92 page93))) (append (append page94 (append page95 page96)) (append (append page97 page98) (append page99 page100)))) (append (append (append page101 (append page102 page103)) (append (append page104 page105) (append page106 page107))) (append (append (append page108 page109) (append page110 page111)) (append (append page112 page113) (append page114 page115))))))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 3) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 14735) (root := 14734) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance3

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance3.complete G conn distance cap floor ordinary atA atB near
